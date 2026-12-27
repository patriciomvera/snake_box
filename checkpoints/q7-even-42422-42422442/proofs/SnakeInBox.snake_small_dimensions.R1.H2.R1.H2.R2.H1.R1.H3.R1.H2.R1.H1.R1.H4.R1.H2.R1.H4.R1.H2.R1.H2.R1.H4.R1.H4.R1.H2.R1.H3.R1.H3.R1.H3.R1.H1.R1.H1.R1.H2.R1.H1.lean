import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s29203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 3154468875) (lf 139646433230872) (lf 3154468875) (lf 3154468875)) (node (lf 112713566560397) (lf 140750105501756) (lf 112713566560397) (lf 112713566560397)) (lf 15772246187)) (node (node (lf 900799099506311300) (lf 3219847) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64324987412517) (lf 131953610063926) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724066449) (lf 93468018163726) (lf 114912724066449) (lf 114912724066449)) (lf 141303419363561)) (node (node (lf 5435957257) (lf 1134996726899245086) (lf 5435957257) (lf 5435957257)) (node (lf 8389107765) (lf 6641611579735509680158) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 7010528451209908797478) (lf 778333) (lf 778333)) (lf 8523833403)) (node (node (lf 8191210140077751713934) (lf 900799098364952592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 1144014369366425654) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 129755526299716) (lf 7047258181) (lf 7047258181)) (lf 3195139))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 7315365901) (lf 138549069316126) (lf 7315365901) (lf 7315365901)) (node (lf 8707854107422429315212) (lf 7231889363602151653384) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104396091621)) (node (node (lf 7453250302387237781643) (lf 13087408144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685058197) (lf 113262583201856) (lf 12685058197) (lf 12685058197)) (node (lf 102762974726248130400632900) (lf 7674611227969055965204) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443662515)) (node (node (lf 12013723795) (lf 131954482544752) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956079) (lf 9371765731446508404766) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827019) (lf 104465013653546) (lf 1827019) (lf 1827019)) (lf 139105067245805)) (node (node (lf 1351843) (lf 13825064984) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 8855365006862502707272) (lf 13893165191) (lf 13893165191)) (node (lf 7047274567) (lf 7010609522600271380530) (lf 7047274567) (lf 7047274567)) (lf 3375385))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 105015105904807) (lf 98967723868206) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125297806) (lf 1153055654153191432) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69826438094895)) (node (node (lf 25840603750407) (lf 12080930868) (lf 25840603750407) (lf 25840603750407)) (node (lf 12819292339) (lf 13690994764) (lf 12819292339) (lf 12819292339)) (node (lf 974919) (lf 1153051256911921172) (lf 974919) (lf 974919)) (lf 139104664461525)) (node (node (lf 954862087049461892) (lf 109960827043856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115691307167) (lf 9371729708147047514152) (lf 106115691307167) (lf 106115691307167)) (node (lf 8389369933) (lf 8560145027595900534826) (lf 8389369933) (lf 8389369933)) (lf 9445872513899808129212)) (node (node (lf 56628540203047) (lf 927833887449874456) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035271) (lf 14966439950) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500755017) (lf 1153029269363392572) (lf 66527500755017) (lf 66527500755017)) (lf 3359023))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 63225878470707) (lf 109963242962996) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535388905489) (lf 129751768203276) (lf 44535388905489) (lf 44535388905489)) (lf 9372026984762366017710)) (node (node (lf 96217938911367) (lf 1335392) (lf 96217938911367) (lf 96217938911367)) (node (lf 33539064487979) (lf 16107044960) (lf 33539064487979) (lf 33539064487979)) (node (lf 1630359) (lf 130852890460196) (lf 1630359) (lf 1630359)) (lf 17114783987)) (node (node (lf 1269787) (lf 9371702673355143708688) (lf 1269787) (lf 1269787)) (node (lf 17248559293) (lf 927837185984905262) (lf 17248559293) (lf 17248559293)) (node (lf 1990885) (lf 17181327410) (lf 1990885) (lf 1990885)) (lf 9445881521099734106334)) (node (node (lf 57727112241189) (lf 918839882200645656) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 14966734898) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 1153055658985029712) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 95668115193886) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114912724033677) (lf 140751649931332) (lf 114912724033677) (lf 114912724033677)) (lf 68726792478797)) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 64325524299797) (lf 12885426234) (lf 64325524299797) (lf 64325524299797)) (node (lf 941365585509941392) (lf 129751902421006) (lf 941365585509941392) (lf 941365585509941392)) (lf 132507057856721)) (node (node (lf 114908697043081) (lf 954870335466537012) (lf 114908697043081) (lf 114908697043081)) (node (lf 138551351550132) (lf 783713203023888414) (lf 138551351550132) (lf 138551351550132)) (node (lf 761883) (lf 103365233573926) (lf 761883) (lf 761883)) (lf 16980599019)) (node (node (lf 4362330129) (lf 8855364976076177129488) (lf 4362330129) (lf 4362330129)) (node (lf 8412634141899923931268) (lf 105561169854522) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 130855843250256) (lf 6778560549) (lf 6778560549)) (lf 3326211))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 34637770743847) (lf 100066832859176) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028331806735) (lf 114358336749576) (lf 61028331806735) (lf 61028331806735)) (lf 9298240007368016167116)) (node (node (lf 5167489029) (lf 107212048367632) (lf 5167489029) (lf 5167489029)) (node (lf 16443154581) (lf 12885884992) (lf 16443154581) (lf 16443154581)) (node (lf 134704738771141) (lf 127553281785876) (lf 134704738771141) (lf 134704738771141)) (lf 2007157)) (node (node (lf 46732801122323) (lf 819734300642705424) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823216705591) (lf 9371810767442782191646) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 129753781469226) (lf 2056403) (lf 2056403)) (lf 141304224719069)) (node (node (lf 3557105701) (lf 983064) (lf 3557105701) (lf 3557105701)) (node (lf 57729259987013) (lf 8855365009061525962828) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 8781505960878864318514) (lf 16040927463) (lf 16040927463)) (lf 3359007))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 131404458746027) (lf 109962840309806) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523156041) (lf 90169349013516) (lf 44535523156041) (lf 44535523156041)) (lf 132507192090831)) (node (node (lf 87420906365067) (lf 1335354) (lf 87420906365067) (lf 87420906365067)) (node (lf 16577388711) (lf 139651667968076) (lf 16577388711) (lf 16577388711)) (node (lf 1777875) (lf 93469494558756) (lf 1777875) (lf 1777875)) (lf 1135041812513980628)) (node (node (lf 3691192343) (lf 9664462864) (lf 3691192343) (lf 3691192343)) (node (lf 140200551833775) (lf 864783491727310888) (lf 140200551833775) (lf 140200551833775)) (node (lf 138553297895628) (lf 8560226092389193351210) (lf 138553297895628) (lf 138553297895628)) (lf 14093884496544902529118)) (node (node (lf 96218610196615) (lf 819750793317302296) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668971721) (lf 14161182740) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129453998121) (lf 1153035866433257532) (lf 62129453998121) (lf 62129453998121)) (lf 3375413))) (node (node (node (lf 40134926082057) (lf 3178869) (lf 40134926082057) (lf 40134926082057)) (node (lf 133602810945683) (lf 12080382004) (lf 133602810945683) (lf 133602810945683)) (node (lf 62128917192777) (lf 8707664920497642422284) (lf 62128917192777) (lf 62128917192777)) (lf 9372022478413690945710)) (node (node (lf 7600842263877932630150) (lf 16107724912) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665754) (lf 16107110512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288981) (lf 7231925407792333471780) (lf 6510288981) (lf 6510288981)) (lf 16577781943)) (node (node (lf 10671579275) (lf 6715425569931664982032) (lf 10671579275) (lf 10671579275)) (node (lf 1614019) (lf 9371810776238875213870) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 127555966140476) (lf 1990887) (lf 1990887)) (lf 9408965512754617893054)) (node (node (lf 92919941079177) (lf 1144019866924613656) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 14966833214) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1153055660998295662) (lf 7449976939) (lf 7449976939)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 2885984269) (lf 105563719991326) (lf 2885984269) (lf 2885984269)) (node (lf 130306960629957) (lf 78074452492296) (lf 130306960629957) (lf 130306960629957)) (lf 8389533805)) (node (node (lf 10403029131) (lf 3359103) (lf 10403029131) (lf 10403029131)) (node (lf 12685058227) (lf 14227767354) (lf 12685058227) (lf 12685058227)) (node (lf 696403) (lf 90169885884436) (lf 696403) (lf 696403)) (lf 1085498367919587536)) (node (node (lf 114358941237388) (lf 109964249595962) (lf 114358941237388) (lf 114358941237388)) (node (lf 35738356244535) (lf 7600869293167915466782) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 134151559610406) (lf 1007691) (lf 1007691)) (lf 68727329366077)) (node (node (lf 6509764625) (lf 11274616856) (lf 6509764625) (lf 6509764625)) (node (lf 5302198343) (lf 8855337980866691924032) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 134155988795496) (lf 15638241445) (lf 15638241445)) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3473751) (lf 9463472261) (lf 9463472261)) (node (lf 61027123585067) (lf 112161460944936) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929432590) (lf 6936777487219280986120) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1135037413930598604)) (node (node (lf 79174300680324) (lf 548888) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702322458773) (lf 113263120072776) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 6936777493816350752788) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867093)) (node (node (lf 10182836929063844724740) (lf 1134986279256260624) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307647519) (lf 927828391100006430) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056347) (lf 6936777505910978658346) (lf 2056347) (lf 2056347)) (lf 141304224522429)) (node (node (lf 810740302977712260) (lf 86865311154200) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 57729796874309) (lf 954876377143345230) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 7231979464182001549372) (lf 16577847527) (lf 16577847527)) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 11677728814) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412361) (lf 7010528436916257636364) (lf 53331750412361) (lf 53331750412361)) (lf 132507192058031)) (node (node (lf 96216999387271) (lf 12885450816) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282405033) (lf 13825409102) (lf 12282405033) (lf 12282405033)) (node (lf 1777815) (lf 8781415881189735350308) (lf 1777815) (lf 1777815)) (lf 9298262528114529304756)) (node (node (lf 10671546515) (lf 139647641436176) (lf 10671546515) (lf 10671546515)) (node (lf 1144019871287656622) (lf 9371846801737359360040) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 778271) (lf 1153049059365027882) (lf 778271) (lf 778271)) (lf 115457101795695841518534718)) (node (node (lf 127005875364007) (lf 100059450884120) (lf 127005875364007) (lf 127005875364007)) (node (lf 7969930299079227113608) (lf 14966620196) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404841) (lf 8781713131959281877052) (lf 132506789404841) (lf 132506789404841)) (lf 3359031))) (node (node (node (lf 92918464454791) (lf 3375481) (lf 92918464454791) (lf 92918464454791)) (node (lf 8929043885775664726162) (lf 139650057355316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 101553901283135817486237712) (lf 8707718963693170966540) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 62129856913489)) (node (node (lf 1140973581) (lf 16913031292) (lf 1140973581) (lf 1140973581)) (node (lf 4362575931) (lf 17046683768) (lf 4362575931) (lf 4362575931)) (node (lf 6510288969) (lf 9002857874867945439268) (lf 6510288969) (lf 6510288969)) (lf 1693419988264583256)) (node (node (lf 86441664369572064459407374) (lf 79171280125968) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 7527091336166825705524) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 17181409340) (lf 1925315) (lf 1925315)) (lf 141304224686273)) (node (node (lf 128104447402121) (lf 1080976068271767576) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947140) (lf 15839518828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040960235) (lf 3506497)))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 1204363) (lf 1204363)) (node (lf 7315218445) (lf 116558836432926) (lf 7315218445) (lf 7315218445)) (node (lf 8707854109071898132676) (lf 9002749773083725561864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 110016824881924623630630988)) (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460787) (lf 16912449594) (lf 134702859460787) (lf 134702859460787)) (node (lf 1990867) (lf 1153011674492731412) (lf 1990867) (lf 1990867)) (lf 1990771)) (node (node (lf 82814444134824463330082835) (lf 13087211578) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35738356211759) (lf 7379517371482252951582) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810643) (lf 8560226090190170095654) (lf 1810643) (lf 1810643)) (lf 14020088513050138345532)) (node (node (lf 303139) (lf 475160) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 918844281589432392) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 17181802604) (lf 16443547845) (lf 16443547845)) (lf 3293455))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 61027123585039) (lf 131952670539816) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405532717199) (lf 8560136001704948105224) (lf 131405532717199) (lf 131405532717199)) (lf 69826572574799)) (node (node (lf 112159850864772) (lf 11275624488) (lf 112159850864772) (lf 112159850864772)) (node (lf 65424633258023) (lf 13422755912) (lf 65424633258023) (lf 65424633258023)) (node (lf 778329) (lf 9002857866071852417044) (lf 778329) (lf 778329)) (lf 112434676543674628493180980)) (node (node (lf 117110136283269) (lf 98965710602256) (lf 117110136283269) (lf 117110136283269)) (node (lf 96114251527134608588390430) (lf 6715398561528040243240) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510321741) (lf 8560136020396645777450) (lf 6510321741) (lf 6510321741)) (lf 139104127525053)) (node (node (lf 1026919682161262724) (lf 783718697226534936) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135754527527676485877828) (lf 1135039055815114848) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 9002866895261339729980) (lf 15503777959) (lf 15503777959)) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 139649654702126) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412305) (lf 104463000387596) (lf 53331750412305) (lf 53331750412305)) (lf 140203773485231)) (node (node (lf 113811198713999) (lf 13826023502) (lf 113811198713999) (lf 113811198713999)) (node (lf 12215287976) (lf 131955623329876) (lf 12215287976) (lf 12215287976)) (node (lf 1827015) (lf 107763145932836) (lf 1827015) (lf 1827015)) (lf 8523817079)) (node (node (lf 12282159239) (lf 8855148803294062952464) (lf 12282159239) (lf 12282159239)) (node (lf 4362592317) (lf 7600878309163263246382) (lf 4362592317) (lf 4362592317)) (node (lf 12986944728738600517712) (lf 104465550524466) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358953199)) (node (node (lf 8486322021408760414342) (lf 105557411708952) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262142083443753096) (lf 14966636582) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 1153052359242137662) (lf 128108474212521) (lf 128108474212521)) (lf 3522871))) (node (node (node (lf 110510650499205) (lf 3473785) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538661834789) (lf 112162400469046) (lf 33538661834789) (lf 33538661834789)) (node (lf 132505178595529) (lf 9003074034455920082956) (lf 132505178595529) (lf 132505178595529)) (lf 1657386792527921232)) (node (node (lf 5435957263) (lf 954870333990141982) (lf 5435957263) (lf 5435957263)) (node (lf 8389107771) (lf 756691602709479454) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 1153049058962374692) (lf 5973286937) (lf 5973286937)) (lf 2056315)) (node (node (lf 999886538786652302) (lf 7527172381168909221904) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111747322053) (lf 7527172400960118521908) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 134153170223166) (lf 1597603) (lf 1597603)) (lf 1157564759124345024)) (node (node (lf 15637749897) (lf 116556286296088) (lf 15637749897) (lf 15637749897)) (node (lf 100344827939109294114897932) (lf 2097363) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16846282987) (lf 3195205))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 90119) (lf 90119)) (node (lf 7181131819) (lf 1135039055815114776) (lf 7181131819) (lf 7181131819)) (node (lf 130305886871693) (lf 1062972120357503038) (lf 130305886871693) (lf 130305886871693)) (lf 9224444023324234301610)) (node (node (lf 900812293645844612) (lf 3375485) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64324987412501) (lf 12214796342) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178579089) (lf 6936741461720796839950) (lf 132505178579089) (lf 132505178579089)) (lf 132507192074449)) (node (node (lf 79724190736521) (lf 1135014319085289502) (lf 79724190736521) (lf 79724190736521)) (node (lf 139101174472885) (lf 6715398556030482104350) (lf 139101174472885) (lf 139101174472885)) (node (lf 761939) (lf 8707628905994274553894) (lf 761939) (lf 761939)) (lf 8255266875)) (node (node (lf 2080579601) (lf 9371846788543219826704) (lf 2080579601) (lf 2080579601)) (node (lf 117111747289221) (lf 1144014369366736950) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 17181474884) (lf 7047258149) (lf 7047258149)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351139265865924644) (lf 139648580960286) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 8707854109071898083468) (lf 7674611221371986198536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507057823949)) (node (node (lf 1155085) (lf 878288798419763216) (lf 1155085) (lf 1155085)) (node (lf 16443220149) (lf 116561118134336) (lf 16443220149) (lf 16443220149)) (node (lf 102762089264516544363790356) (lf 1153014973027663892) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880243)) (node (node (lf 12013756563) (lf 138551552344184) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956063) (lf 864777994169171998) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 107763548586026) (lf 2056415) (lf 2056415)) (lf 139105067245757)) (node (node (lf 1368227) (lf 14227767320) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 8855392028460266979400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 8560136024794692288562) (lf 7047274535) (lf 7047274535)) (lf 3424537))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 96218744414351) (lf 100067235512366) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 78074720927756) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 110621361578709332567834670)) (node (node (lf 43433863667727) (lf 13087703092) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282388647) (lf 131955086458956) (lf 12282388647) (lf 12282388647)) (node (lf 581655) (lf 1153052356423565332) (lf 581655) (lf 581655)) (lf 139104664461493)) (node (node (lf 954862087049461892) (lf 112159850332176) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140200686117039) (lf 810740298346299432) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832804045) (lf 1153025969620500522) (lf 14832804045) (lf 14832804045)) (lf 9335178535360133824700)) (node (node (lf 88859811084653856798556166) (lf 92365419511832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 950363984509779982) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642341) (lf 8560226102284798001212) (lf 66528037642341) (lf 66528037642341)) (lf 3457327))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 22541666230281) (lf 22541666230281)) (node (lf 92487031319405306755432466) (lf 112162266251316) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62128917192781) (lf 130851279847436) (lf 62128917192781) (lf 62128917192781)) (lf 8855513644349823500462)) (node (node (lf 113811198697607) (lf 786499) (lf 113811198697607) (lf 113811198697607)) (node (lf 34638576115755) (lf 983136) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023575) (lf 134151425392676) (lf 2023575) (lf 2023575)) (lf 16577880247)) (node (node (lf 3959676955) (lf 6715398548333900709904) (lf 3959676955) (lf 3959676955)) (node (lf 140750441922748) (lf 95663954542638) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876163) (lf 104466221613116) (lf 1876163) (lf 1876163)) (lf 9445881521099733975230)) (node (node (lf 57727112241161) (lf 954868679756480536) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 14161510460) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110232232) (lf 9003074085033454960744) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 128654337392778) (lf 98966650126366) (lf 128654337392778) (lf 128654337392778)) (node (lf 130306960662733) (lf 140753864646772) (lf 130306960662733) (lf 130306960662733)) (lf 8389501035)) (node (node (lf 2885787659) (lf 3473789) (lf 2885787659) (lf 2885787659)) (node (lf 64324987297813) (lf 13422362682) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080978823360118928) (lf 17181032462) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 141303419347153)) (node (node (lf 79724123619464) (lf 107214464286772) (lf 79724123619464) (lf 79724123619464)) (node (lf 16913006781) (lf 9371729702649489375262) (lf 16913006781) (lf 16913006781)) (node (lf 680011) (lf 104464745218086) (lf 680011) (lf 680011)) (lf 17114816755)) (node (node (lf 6509813777) (lf 1080943082923098128) (lf 6509813777) (lf 6509813777)) (node (lf 8412670170696942895236) (lf 1144019866924613690) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 17181573200) (lf 15906709733) (lf 15906709733)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 25841409253391) (lf 11274764328) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 127552476479496) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1135039063399416036)) (node (node (lf 9887797105876965343236) (lf 1135014318145765392) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915996881045) (lf 138551351017536) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 129752305074196) (lf 121510330671253) (lf 121510330671253)) (lf 68727597867123)) (node (node (lf 46730922074117) (lf 79171279847440) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638576082975) (lf 900806793335734302) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728667) (lf 130853293113386) (lf 1728667) (lf 1728667)) (lf 141304224719037)) (node (node (lf 88255274414891845003001860) (lf 16912449560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 1080976068271931468) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1153025970157371442) (lf 16577798375) (lf 16577798375)) (lf 3408159))) (node (node (node (lf 4764803079) (lf 3457383) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 112161863598126) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412365) (lf 7010501415318493364236) (lf 53331750412365) (lf 53331750412365)) (lf 132507192090799)) (node (node (lf 96216999387275) (lf 1597498) (lf 96216999387275) (lf 96216999387275)) (node (lf 135802505322663) (lf 116562057658446) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827033) (lf 6567806592340562624548) (lf 1827033) (lf 1827033)) (lf 1135041812513980596)) (node (node (lf 3691175955) (lf 131951059927056) (lf 3691175955) (lf 3691175955)) (node (lf 140200551833759) (lf 92365419659304) (lf 140200551833759) (lf 140200551833759)) (node (lf 794719) (lf 8781587021274110623786) (lf 794719) (lf 794719)) (lf 14093884496544902398014)) (node (node (lf 127005338443943) (lf 95661404307480) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035209) (lf 14966489108) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 8707908141265799938108) (lf 66527500509225) (lf 66527500509225)) (lf 3424565))) (node (node (node (lf 79791760605864921497911300) (lf 3277173) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 133602945163411) (lf 131953475846196) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750363153) (lf 7010609501709550452748) (lf 53331750363153) (lf 53331750363153)) (lf 1974385)) (node (node (lf 7600842271574514024582) (lf 1335416) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 94905178124558541550600218) (lf 138554572243056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385289) (lf 9002812838871671652388) (lf 5973385289) (lf 5973385289)) (lf 1144050111280365750)) (node (node (lf 86871821664394) (lf 7527082309176361648144) (lf 86871821664394) (lf 86871821664394)) (node (lf 1630403) (lf 927837187193028654) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 129754989428796) (lf 1892547) (lf 1892547)) (lf 141304359002353)) (node (node (lf 128104447402149) (lf 109957605818392) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 14161576004) (lf 59928820162629) (lf 59928820162629)) (lf 7315742763) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 7315218469) (lf 109961766567966) (lf 7315218469) (lf 7315218469)) (node (lf 121509793800333) (lf 90169080578056) (lf 121509793800333) (lf 121509793800333)) (lf 7584194637)) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 12148170917) (lf 786490) (lf 12148170917) (lf 12148170917)) (node (lf 679955) (lf 6567779561946705330196) (lf 679955) (lf 679955)) (lf 1153054011731837136)) (node (node (lf 114358941237384) (lf 112163272884282) (lf 114358941237384) (lf 114358941237384)) (node (lf 35738356244527) (lf 810734800788160542) (lf 35738356244527) (lf 35738356244527)) (node (lf 614427) (lf 17181229094) (lf 614427) (lf 614427)) (lf 14020088513050675347548)) (node (node (lf 6510092313) (lf 11677319192) (lf 6510092313) (lf 6510092313)) (node (lf 6912811079) (lf 1080969471202164800) (lf 6912811079) (lf 6912811079)) (node (lf 16443613413) (lf 17181769832) (lf 16443613413) (lf 16443613413)) (lf 3293449))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810447) (lf 113260972589096) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644899552838074382) (lf 7010609499510527197192) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1135039063399366860)) (node (node (lf 918813498284261508) (lf 1597464) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857884217955877012) (lf 116561655005256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 7010564470111323176980) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727597867061)) (node (node (lf 10182981059645083369476) (lf 86871082516496) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 69823216672815) (lf 1080950779504492574) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956932425629850) (lf 7010564482205951082538) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 139104664527069)) (node (node (lf 1026919682362613922) (lf 1080950779503951896) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 44535120437257) (lf 8855392031758801862734) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 7674701321951836094524) (lf 16040911047) (lf 16040911047)) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 131953073193006) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434569) (lf 7231889365801174908940) (lf 62127843434569) (lf 62127843434569)) (lf 140203907735759)) (node (node (lf 113809185431687) (lf 13087801408) (lf 113809185431687) (lf 113809185431687)) (node (lf 12953510057) (lf 138552290541646) (lf 12953510057) (lf 12953510057)) (node (lf 1728711) (lf 97867541135396) (lf 1728711) (lf 1728711)) (lf 1135041811574325428)) (node (node (lf 12282159251) (lf 6198817656675055681552) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287656606) (lf 810743596881182766) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1827023) (lf 1153051258388316202) (lf 1827023) (lf 1827023)) (lf 141304358985975)) (node (node (lf 6715398561535624495238) (lf 918834384642424856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8560226109437932765320) (lf 950357388916310052) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 9003074060844199149628) (lf 128108608430249) (lf 128108608430249)) (lf 3408183))) (node (node (node (lf 110510650499207) (lf 3408249) (lf 110510650499207) (lf 110510650499207)) (node (lf 1089970077883973778) (lf 12214288438) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 114912858317001) (lf 1153029266142167052) (lf 114912858317001) (lf 114912858317001)) (lf 62129722695761)) (node (node (lf 44531361898509) (lf 17046986878) (lf 44531361898509) (lf 44531361898509)) (node (lf 68723839311931) (lf 139654889193596) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120967257) (lf 1153024869706203172) (lf 8120967257) (lf 8120967257)) (lf 13872496543863466164312)) (node (node (lf 87421577519247) (lf 7379562399781945344016) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681079912863791333380) (lf 8855256909476329340980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 127556100358206) (lf 1925283) (lf 1925283)) (lf 141304291885296)) (node (node (lf 11342749833) (lf 112158239719448) (lf 11342749833) (lf 11342749833)) (node (lf 100344237589254090412032012) (lf 15973736558) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16846266603) (lf 3522881)))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 1335435) (lf 1335435)) (node (lf 4093943821) (lf 10603986974) (lf 4093943821) (lf 4093943821)) (node (lf 8117504253868195217548) (lf 91268592222216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104396091627)) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 17046683706) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 91269397528596) (lf 1728659) (lf 1728659)) (lf 7852679219)) (node (node (lf 10134659219) (lf 112163273244748) (lf 10134659219) (lf 10134659219)) (node (lf 35738356211743) (lf 7527091324072197799966) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810635) (lf 1153055656166457382) (lf 1810635) (lf 1810635)) (lf 14020088509751603462204)) (node (node (lf 319523) (lf 12885426200) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 8855355999663247949896) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 134156391448686) (lf 16443547813) (lf 16443547813)) (lf 3424531))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594852390) (lf 11275272232) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131405532684431) (lf 1153024867827154952) (lf 131405532684431) (lf 131405532684431)) (lf 69826572574767)) (node (node (lf 1171471) (lf 13087604776) (lf 1171471) (lf 1171471)) (node (lf 11437512784544503578646) (lf 139651399532616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729159) (lf 1153024868632461332) (lf 729159) (lf 729159)) (lf 139104664576213)) (node (node (lf 98966046916740) (lf 100065222246416) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115691372719) (lf 783718698031890472) (lf 106115691372719) (lf 106115691372719)) (node (lf 8389402717) (lf 9002857878166480322602) (lf 8389402717) (lf 8389402717)) (lf 9445872513900345131228)) (node (node (lf 1368103) (lf 810740295393411096) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 14966390792) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 1153025970828460092) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3309935) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 100067638165556) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 107761535320076) (lf 62127843434513) (lf 62127843434513)) (lf 140203773452463)) (node (node (lf 96217938911371) (lf 14228414548) (lf 96217938911371) (lf 96217938911371)) (node (lf 12886393000) (lf 14228062292) (lf 12886393000) (lf 12886393000)) (node (lf 2023647) (lf 114360215797796) (lf 2023647) (lf 2023647)) (lf 8121147495)) (node (node (lf 1677910037) (lf 9297870661063897497616) (lf 1677910037) (lf 1677910037)) (node (lf 175926223028284) (lf 819750796135940142) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 107764085456946) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358953151)) (node (node (lf 8486322024707295297670) (lf 6442926104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302231115) (lf 14161362986) (lf 5302231115) (lf 5302231115)) (node (lf 132506789159081) (lf 1153055657777070142) (lf 132506789159081) (lf 132506789159081)) (lf 3359035))) (node (node (node (lf 110512261111941) (lf 3506553) (lf 110512261111941) (lf 110512261111941)) (node (lf 33538661834773) (lf 113261912113206) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858284177) (lf 1153055654421626892) (lf 114912858284177) (lf 114912858284177)) (lf 132507192107241)) (node (node (lf 1140957193) (lf 89620801650718) (lf 1140957193) (lf 1140957193)) (node (lf 4362575925) (lf 7084306415907579953182) (lf 4362575925) (lf 4362575925)) (node (lf 8120901657) (lf 1153055656032239652) (lf 8120901657) (lf 8120901657)) (lf 8523849851)) (node (node (lf 999903581552459926) (lf 7600959357463881646096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112713432342661) (lf 7600977391653600460852) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 17181425726) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304291786944)) (node (node (lf 1044928033423917192) (lf 131948912312344) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724082885) (lf 2097375) (lf 114912724082885) (lf 114912724082885)) (lf 16040943819) (lf 3227973))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95668988559498) (lf 139646433427480) (lf 95668988559498) (lf 95668988559498)) (node (lf 121510062301381) (lf 1071972722542493758) (lf 121510062301381) (lf 121510062301381)) (lf 1941613)) (node (node (lf 900812294115631238) (lf 3391869) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 33538661720085) (lf 138550679928886) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178546321) (lf 103363622961166) (lf 132505178546321) (lf 132505178546321)) (lf 141303419363537)) (node (node (lf 114908697059469) (lf 819754091852234787) (lf 114908697059469) (lf 114908697059469)) (node (lf 12886450356) (lf 783713200473751582) (lf 12886450356) (lf 12886450356)) (node (lf 761931) (lf 1153014974235623462) (lf 761931) (lf 761931)) (lf 17114833147)) (node (node (lf 4362330137) (lf 7600977371862391160848) (lf 4362330137) (lf 4362330137)) (node (lf 125908377182341) (lf 954868679756480570) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693637) (lf 127557308317776) (lf 7315693637) (lf 7315693637)) (lf 3293443))) (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (node (lf 1351139265865924620) (lf 95668786282536) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 61028331806791) (lf 103363220307976) (lf 61028331806791) (lf 61028331806791)) (lf 139104396091597)) (node (node (lf 5167489035) (lf 918841536031588368) (lf 5167489035) (lf 5167489035)) (node (lf 12148056213) (lf 12885688384) (lf 12148056213) (lf 12148056213)) (node (lf 102762974726248130400632852) (lf 103364025614356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846315699)) (node (node (lf 7748434236364146507923) (lf 9663873040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576148527) (lf 86867861520414) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826971) (lf 114360618450986) (lf 1826971) (lf 1826971)) (lf 139105067180221)) (node (node (lf 1400995) (lf 786456) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 1080973869248675912) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 9002857882564526833714) (lf 7449927719) (lf 7449927719)) (lf 3490073))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384971431) (lf 11677417518) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092016033906830) (lf 81373255860236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 110620845065368920025317422)) (node (node (lf 81605370723245044590043146) (lf 12215148598) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 12819292327) (lf 13691191372) (lf 12819292327) (lf 12819292327)) (node (lf 974871) (lf 1153055654958497812) (lf 974871) (lf 974871)) (lf 139104664330421)) (node (node (lf 116560313360516) (lf 113259361976336) (lf 116560313360516) (lf 116560313360516)) (node (lf 140200686117023) (lf 819747495050919976) (lf 140200686117023) (lf 140200686117023)) (node (lf 16980353237) (lf 8707746001783609655338) (lf 16980353237) (lf 16980353237)) (lf 9445872510601273245884)) (node (node (lf 88859811120682653817520134) (lf 1144006672784883736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455598217) (lf 950349691261059092) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 8707800054874742849596) (lf 66528037642313) (lf 66528037642313)) (lf 3522863))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617462112403) (lf 113261777895476) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750395921) (lf 134149814779916) (lf 53331750395921) (lf 53331750395921)) (lf 9372026984762365821102)) (node (node (lf 113811198828687) (lf 1597536) (lf 113811198828687) (lf 113811198828687)) (node (lf 94902964506261946789871642) (lf 16912449632) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9076798002143725928598) (lf 17181212708) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114783975)) (node (node (lf 3959644179) (lf 783705503892357136) (lf 3959644179) (lf 3959644179)) (node (lf 565315) (lf 1144009971319914542) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 107764756545596) (lf 1876131) (lf 1876131)) (lf 9445881521099197104318)) (node (node (lf 57727112224777) (lf 105561169854488) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 14966816828) (lf 13893197963) (lf 13893197963)) (node (lf 1080992018976014504) (lf 1153055660595642472) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3162431)))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 1335429) (lf 1335429)) (node (lf 1053937981793255562) (lf 100066161770526) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510062301325) (lf 76974940848136) (lf 121510062301325) (lf 121510062301325)) (lf 62129722662989)) (node (node (lf 2885804043) (lf 3506557) (lf 2885804043) (lf 2885804043)) (node (lf 11363716799950764785684) (lf 13690830906) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1080978823360086160) (lf 7010609502809062080526) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 141303419314385)) (node (node (lf 936828446616682632) (lf 1135014320561684532) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16912982196) (lf 810734798238023710) (lf 16912982196) (lf 16912982196)) (node (lf 1007699) (lf 127554489745446) (lf 1007699) (lf 1007699)) (lf 17114816747)) (node (node (lf 6510092319) (lf 1134986279256850448) (lf 6510092319) (lf 6510092319)) (node (lf 8412670172895966150788) (lf 139646433230906) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 129757942218856) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3408215) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 105564391079976) (lf 61026049810471) (lf 61026049810471)) (node (lf 100948774286038799349235726) (lf 129751499767816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1080994218402152652)) (node (node (lf 112709673787531) (lf 286744) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702859460773) (lf 139650862661696) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 134150351650836) (lf 134704470204565) (lf 134704470204565)) (lf 66528306159701)) (node (node (lf 46732801155093) (lf 1080943082922508304) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216705583) (lf 8855355976573503766558) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056395) (lf 134151828045866) (lf 2056395) (lf 2056395)) (lf 141304224653533)) (node (node (lf 99517145063557) (lf 17046683672) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874311) (lf 112158239883340) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1153049059901898802) (lf 15638257863) (lf 15638257863)) (lf 3490079))) (node (node (node (lf 2617368583) (lf 3178857) (lf 2617368583) (lf 2617368583)) (node (lf 105015105872015) (lf 113261375242286) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434573) (lf 91268860657676) (lf 62127843434573) (lf 62127843434573)) (lf 140203907735783)) (node (node (lf 113809185431691) (lf 12885426211) (lf 113809185431691) (lf 113809185431691)) (node (lf 9076653868811560468630) (lf 13825212494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 6936741473815424745508) (lf 1777863) (lf 1777863)) (lf 1135041812513849524)) (node (node (lf 3691241495) (lf 9664659472) (lf 3691241495) (lf 3691241495)) (node (lf 140200551768223) (lf 1144006672785031208) (lf 140200551768223) (lf 140200551768223)) (node (lf 778319) (lf 1153035865225297962) (lf 778319) (lf 778319)) (lf 14093884496544365527102)) (node (node (lf 127004935774343) (lf 864786790262095896) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906121) (lf 140751649538068) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 8781695117560772362300) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506485))) (node (node (node (lf 79791760605869320014209030) (lf 3309941) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 819754100241744018) (lf 12080578612) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 62127843385361) (lf 7231970430594467725324) (lf 62127843385361) (lf 62127843385361)) (lf 62129856946281)) (node (node (lf 1187857) (lf 983107) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 139654083887216) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 1153019372147982372) (lf 8120901717) (lf 8120901717)) (lf 13872496543863466164312)) (node (node (lf 1302559) (lf 819734300911386640) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 1080959575597514798) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 130854501072956) (lf 1892515) (lf 1892515)) (lf 141304359002305)) (node (node (lf 11342766217) (lf 109959216431128) (lf 11342766217) (lf 11342766217)) (node (lf 59928820162573) (lf 15571083368) (lf 59928820162573) (lf 59928820162573)) (lf 7449960491) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 1335431) (lf 1335431)) (node (lf 4093992973) (lf 112160789856286) (lf 4093992973) (lf 4093992973)) (node (lf 130305886822541) (lf 6936714436824497684488) (lf 130305886822541) (lf 130305886822541)) (lf 8389501029)) (node (node (lf 13624254603) (lf 3408255) (lf 13624254603) (lf 13624254603)) (node (lf 12148170901) (lf 16107044922) (lf 12148170901) (lf 12148170901)) (node (lf 1745107) (lf 6936714443421567451156) (lf 1745107) (lf 1745107)) (lf 1153054011731804368)) (node (node (lf 114358941221000) (lf 113260637044794) (lf 114358941221000) (lf 114358941221000)) (node (lf 35738356244511) (lf 8855247890182446678046) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 7010609516003201613862) (lf 1007643) (lf 1007643)) (lf 14020088513050675347516)) (node (node (lf 6510092305) (lf 12080021528) (lf 6510092305) (lf 6510092305)) (node (lf 5302181895) (lf 1144019866924875840) (lf 5302181895) (lf 5302181895)) (node (lf 15906676933) (lf 130857722298476) (lf 15906676933) (lf 15906676933)) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 34637770711055) (lf 116559507521576) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 7231970428395444469768) (lf 114912858300559) (lf 114912858300559)) (lf 1957999)) (node (node (lf 112159850864778) (lf 138551552344088) (lf 112159850864778) (lf 112159850864778)) (node (lf 1499191) (lf 13422559304) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 9002812830075578630164) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528305913909)) (node (node (lf 10182981059645284720644) (lf 92368640737296) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 69823216672799) (lf 1134993975838244894) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 9002812842170206535722) (lf 1810525) (lf 1810525)) (lf 139104664527037)) (node (node (lf 1026913085091496068) (lf 1134993975837704216) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259970569) (lf 1080977167783559246) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 8560145037491505184828) (lf 16040911015) (lf 16040911015)) (lf 3326245))) (node (node (node (lf 13355786375) (lf 3391851) (lf 13355786375) (lf 13355786375)) (node (lf 1071952929991475342) (lf 11677925422) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523123217) (lf 97865930522636) (lf 44535523123217) (lf 44535523123217)) (lf 140203907735727)) (node (node (lf 96217938927759) (lf 13423370312) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953493673) (lf 139651802185806) (lf 12953493673) (lf 12953493673)) (node (lf 2023635) (lf 103365099356196) (lf 2023635) (lf 2023635)) (lf 2023543)) (node (node (lf 10671546503) (lf 6420178585559972954128) (lf 10671546503) (lf 10671546503)) (node (lf 1144019871287591070) (lf 819750793585803310) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 2089183) (lf 1153055656434892842) (lf 2089183) (lf 2089183)) (lf 141304358985967)) (node (node (lf 8486322024707362447522) (lf 100063611633688) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8560262138234951729288) (lf 1004407181514620964) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 1153051259596275772) (lf 132506789388489) (lf 132506789388489)) (lf 3424567))) (node (node (node (lf 110512261111943) (lf 3424633) (lf 110512261111943) (lf 110512261111943)) (node (lf 1089971177395601554) (lf 105565330604086) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178595533) (lf 1153035863212032012) (lf 132505178595533) (lf 132505178595533)) (lf 1657386792662171728)) (node (node (lf 1140973577) (lf 17047249022) (lf 1140973577) (lf 1140973577)) (node (lf 4094124085) (lf 6420223629252828135454) (lf 4094124085) (lf 4094124085)) (node (lf 6510288921) (lf 1153025969217847332) (lf 6510288921) (lf 6510288921)) (lf 1693419988264484952)) (node (node (lf 105014032031887) (lf 864770299735310352) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115941660810297348) (lf 9371765743541136310324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 129755123646526) (lf 1990851) (lf 1990851)) (lf 1157564759124345024)) (node (node (lf 15637749925) (lf 1135019264605519896) (lf 15637749925) (lf 15637749925)) (node (lf 100344827885064449117683724) (lf 16376291444) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15906726091) (lf 3547567)))) (node (node (node (node (lf 1597579) (lf 3211601) (lf 1597579) (lf 1597579)) (node (lf 7315365925) (lf 131951999451166) (lf 7315365925) (lf 7315365925)) (node (lf 8707800064226900869260) (lf 93467615510536) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507057873101)) (node (node (lf 11476885643) (lf 3539327) (lf 11476885643) (lf 11476885643)) (node (lf 134702322573477) (lf 109964048269376) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 93468420816916) (lf 1744981) (lf 1744981)) (lf 16577896691)) (node (node (lf 10403094675) (lf 116561319755860) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956087) (lf 7600878300367170224158) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056413) (lf 97867943788586) (lf 2056413) (lf 2056413)) (lf 141304224768245)) (node (node (lf 352291) (lf 13422362648) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 7822347338732888768584) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 17181818990) (lf 15369543845) (lf 15369543845)) (lf 3195157))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 11142328842320922066958) (lf 138549740404776) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8781650092566125297862) (lf 8707718961494147710984) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856700463)) (node (node (lf 43433863553039) (lf 11678277678) (lf 43433863553039) (lf 43433863553039)) (node (lf 11437512780695877238806) (lf 113263388508236) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 974937) (lf 1153025968144105492) (lf 974937) (lf 974937)) (lf 139104664576181)) (node (node (lf 116558232961156) (lf 9664151568) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372703) (lf 7600842277067709333544) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 1153024870108856362) (lf 6241820749) (lf 6241820749)) (lf 9445872513900345131196)) (node (node (lf 30239724216359) (lf 92362869375000) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877768) (lf 14161117196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 7674728343549600366652) (lf 1908841) (lf 1908841)) (lf 3391789))) (node (node (node (lf 13356032135) (lf 3342703) (lf 13356032135) (lf 13356032135)) (node (lf 32439284441139) (lf 12080070708) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750395977) (lf 114358605185036) (lf 53331750395977) (lf 53331750395977)) (lf 140203773255855)) (node (node (lf 113810124955787) (lf 14228676692) (lf 113810124955787) (lf 113810124955787)) (node (lf 12886376616) (lf 138552693194836) (lf 12886376616) (lf 12886376616)) (node (lf 1826967) (lf 127554355527716) (lf 1826967) (lf 1826967)) (lf 8121147447)) (node (node (lf 1677893641) (lf 9371657637358869921808) (lf 1677893641) (lf 1677893641)) (node (lf 12953575613) (lf 9371765740242601426990) (lf 12953575613) (lf 12953575613)) (node (lf 1892581) (lf 127555295051826) (lf 1892581) (lf 1892581)) (lf 141304358887615)) (node (node (lf 1384489) (lf 139646432919576) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 14966669354) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110461640) (lf 1153049061109858372) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391803))) (node (node (node (lf 110512261177481) (lf 3539321) (lf 110512261177481) (lf 110512261177481)) (node (lf 64325524299827) (lf 116560447045686) (lf 64325524299827) (lf 64325524299827)) (node (lf 132505178595473) (lf 90169483231246) (lf 132505178595473) (lf 132505178595473)) (lf 141303419363565)) (node (node (lf 44531361882121) (lf 1080971123556745246) (lf 44531361882121) (lf 44531361882121)) (node (lf 68723839311925) (lf 756691605259616286) (lf 68723839311925) (lf 68723839311925)) (node (lf 14564368585) (lf 93469628776486) (lf 14564368585) (lf 14564368585)) (lf 8389615723)) (node (node (lf 999903581552459918) (lf 900799096754339856) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377215173) (lf 9298077846437966217268) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 114362363281476) (lf 7315726437) (lf 7315726437)) (lf 141304157569216)) (node (node (lf 1400875) (lf 8053850136) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 855787288863948860) (lf 130306155323595) (lf 130306155323595)) (lf 16040943787) (lf 3260741))))) (node (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 128654538793122) (lf 92369580261406) (lf 128654538793122) (lf 128654538793122)) (node (lf 130306155323589) (lf 140750642372676) (lf 130306155323589) (lf 130306155323589)) (lf 62129722712141)) (node (node (lf 900812294115631236) (lf 3416479) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64325524299813) (lf 139650191573046) (lf 64325524299813) (lf 64325524299813)) (node (lf 1080978823360118984) (lf 114358739402766) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 141303419347177)) (node (node (lf 114908697059465) (lf 819754092724666420) (lf 114908697059465) (lf 114908697059465)) (node (lf 138551351550132) (lf 7084333437505344225310) (lf 138551351550132) (lf 138551351550132)) (node (lf 1007709) (lf 97867675353126) (lf 1007709) (lf 1007709)) (lf 16980599027)) (node (node (lf 6509813785) (lf 8855355968876922372112) (lf 6509813785) (lf 6509813785)) (node (lf 8412670172896167502018) (lf 105559559241786) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 129756331606096) (lf 7852564549) (lf 7852564549)) (lf 3318163))) (node (node (node (lf 872488965) (lf 3490133) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 98967321215016) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 107761266884616) (lf 44535523106831) (lf 44535523106831)) (lf 139104127590605)) (node (node (lf 5167521805) (lf 1080971122617221136) (lf 5167521805) (lf 5167521805)) (node (lf 16443154597) (lf 131954281152576) (lf 16443154597) (lf 16443154597)) (node (lf 102762974708232082422267924) (lf 107762072190996) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 9224480056519836713138)) (node (node (lf 1220629) (lf 756683904919994384) (lf 1220629) (lf 1220629)) (node (lf 34638576148511) (lf 1144001175226892318) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 127554758180906) (lf 1728715) (lf 1728715)) (lf 141304224719085)) (node (node (lf 1466531) (lf 16107044888) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 927853679867445324) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118569510) (lf 1153024870645727282) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3522841))) (node (node (node (lf 1006706695) (lf 3228003) (lf 1006706695) (lf 1006706695)) (node (lf 105015105904783) (lf 105564793733166) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 1153002877862707212) (lf 1712209) (lf 1712209)) (lf 140203907735787)) (node (node (lf 81605370723245044590043142) (lf 13087719478) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 16577454263) (lf 138552156323916) (lf 16577454263) (lf 16577454263)) (node (lf 103367511432038938879508502) (lf 91270471270436) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 134705544077493)) (node (node (lf 2080579607) (lf 116557896908816) (lf 2080579607) (lf 2080579607)) (node (lf 105015642808479) (lf 9371765736944066543656) (lf 105015642808479) (lf 105015642808479)) (node (lf 16980353229) (lf 1153029268155433002) (lf 16980353229) (lf 16980353229)) (lf 2089087)) (node (node (lf 100617059377319) (lf 810743593928343576) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595131529) (lf 1004392886789505044) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 8781587031169715273788) (lf 66528037642281) (lf 66528037642281)) (lf 3309875))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 40134926016521) (lf 40134926016521)) (node (lf 133602945179827) (lf 116560312827956) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843418129) (lf 17181016076) (lf 62127843418129) (lf 62127843418129)) (lf 9372026984762097385646)) (node (node (lf 7600770206283894702214) (lf 16107462768) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 94905178124558541550665770) (lf 17046683744) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 6936777502612443775012) (lf 1777753) (lf 1777753)) (lf 17114783927)) (node (node (lf 10671579283) (lf 9371729694952907980816) (lf 10671579283) (lf 10671579283)) (node (lf 581699) (lf 864786792409727022) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 114361826410556) (lf 1925351) (lf 1925351)) (lf 9445881518900173848766)) (node (node (lf 11342766245) (lf 1135012667535654936) (lf 11342766245) (lf 11342766245)) (node (lf 8634004080183119200394) (lf 14161526846) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 1153055660864077932) (lf 1925227) (lf 1925227)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 4093992997) (lf 10603675678) (lf 4093992997) (lf 4093992997)) (node (lf 130306155323533) (lf 1152998479547695112) (lf 130306155323533) (lf 130306155323533)) (lf 68727060930637)) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 11363716799950764670996) (lf 13825065018) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1080978823225868432) (lf 8560226076996030562318) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1153054011731837160)) (node (node (lf 936828446616682632) (lf 109962102112314) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1564735) (lf 7527082316872943042590) (lf 1564735) (lf 1564735)) (node (lf 679963) (lf 129753513033766) (lf 679963) (lf 679963)) (lf 2072701)) (node (node (lf 4362280977) (lf 10603446296) (lf 4362280977) (lf 4362280977)) (node (lf 1630279) (lf 900825485033406528) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 130857453863016) (lf 15638241477) (lf 15638241477)) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3424599) (lf 4630683653) (lf 4630683653)) (node (lf 34637770743823) (lf 109962437656616) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465358) (lf 17180983304) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1135039063399416012)) (node (node (lf 112709673787525) (lf 1335320) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702859460757) (lf 112163608428616) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406084) (lf 17181081620) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727597867109)) (node (node (lf 46732801122309) (lf 79172890460176) (lf 46732801122309) (lf 46732801122309)) (node (lf 69823216705567) (lf 918821193455861790) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 17181261866) (lf 1663131) (lf 1663131)) (lf 141304224653501)) (node (node (lf 125906229469349) (lf 756691601501437976) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 1135019264605683788) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1153055656971763762) (lf 15638257831) (lf 15638257831)) (lf 3244321))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 116559910174766) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523155985) (lf 93467883945996) (lf 44535523155985) (lf 44535523155985)) (lf 132507192058063)) (node (node (lf 87420906365063) (lf 12886237248) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953510069) (lf 131955220676686) (lf 12953510069) (lf 12953510069)) (node (lf 2023641) (lf 7010528450110397169700) (lf 2023641) (lf 2023641)) (lf 1103514964915290292)) (node (node (lf 3691175943) (lf 138548129792016) (lf 3691175943) (lf 3691175943)) (node (lf 864796144030826654) (lf 9371810772940340330536) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1040479) (lf 8707908131370195288106) (lf 1040479) (lf 1040479)) (lf 14093884494345342271550)) (node (node (lf 100617059360903) (lf 98959939239960) (lf 100617059360903) (lf 100617059360903)) (node (lf 8560262142083443769540) (lf 14161313828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 1153049060572987452) (lf 132506789404873) (lf 132506789404873)) (lf 3522869))) (node (node (node (lf 79791760605869320014209028) (lf 3252619) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1089971177462849698) (lf 138550545711156) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 62128917192721) (lf 8560136003903971360780) (lf 62128917192721) (lf 62128917192721)) (lf 62129856946257)) (node (node (lf 9346855575561) (lf 1597560) (lf 9346855575561) (lf 9346855575561)) (node (lf 35738222026805) (lf 16912449656) (lf 35738222026805) (lf 35738222026805)) (node (lf 5973385241) (lf 7010609514903689986084) (lf 5973385241) (lf 5973385241)) (lf 1693419988264583272)) (node (node (lf 4228112399) (lf 9371765723749927010320) (lf 4228112399) (lf 4228112399)) (node (lf 1613893) (lf 1144009971320225838) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 134153036005436) (lf 1990891) (lf 1990891)) (lf 141304358904001)) (node (node (lf 15637749927) (lf 1144024264971190296) (lf 15637749927) (lf 15637749927)) (node (lf 59928551661581) (lf 15839420524) (lf 59928551661581) (lf 59928551661581)) (lf 109412288176133265261412394) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1597575) (lf 1597575)) (node (lf 7315365931) (lf 113260301500446) (lf 7315365931) (lf 7315365931)) (node (lf 130306960629901) (lf 7231862342004387381256) (lf 130306960629901) (lf 130306960629901)) (lf 8389501005)) (node (node (lf 10403045515) (lf 3441023) (lf 10403045515) (lf 10403045515)) (node (lf 16443154611) (lf 983098) (lf 16443154611) (lf 16443154611)) (node (lf 1728707) (lf 9002749779680795328532) (lf 1728707) (lf 1728707)) (lf 1153054011597586640)) (node (node (lf 3422724115) (lf 116561319460922) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956091) (lf 819741997492781086) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827037) (lf 1153025969352065062) (lf 1827037) (lf 1827037)) (lf 14020088513050675216444)) (node (node (lf 1297071879068254224) (lf 12214255640) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 98531217785703672605851654) (lf 7600977402648716738632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 134156257230956) (lf 15906676901) (lf 15906676901)) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 11275075624) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 7674692286165279014920) (lf 131405666967695) (lf 131405666967695)) (lf 62129856929871)) (node (node (lf 112159649513604) (lf 13087522846) (lf 112159649513604) (lf 112159649513604)) (node (lf 34638307680295) (lf 131954818023496) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 1153019371074240532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329169461)) (node (node (lf 117110136283283) (lf 95667175669776) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216607263) (lf 1144001175227203614) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321749) (lf 7010609518202224869418) (lf 6510321749) (lf 6510321749)) (lf 139104664395965)) (node (node (lf 8412526037914533249156) (lf 1144001175226662936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874249) (lf 116556286394452) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 8707718990081450033212) (lf 16577781927) (lf 16577781927)) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 138550143057966) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192783) (lf 103363488743436) (lf 62128917192783) (lf 62128917192783)) (lf 132507191861423)) (node (node (lf 113810124972175) (lf 13691805772) (lf 113810124972175) (lf 113810124972175)) (node (lf 12886393012) (lf 14227865684) (lf 12886393012) (lf 12886393012)) (node (lf 1728663) (lf 104464611000356) (lf 1728663) (lf 1728663)) (lf 8121147507)) (node (node (lf 12282224791) (lf 6715326490739862650896) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 7527091332868290822190) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 103366038880306) (lf 1826975) (lf 1826975)) (lf 141304358985919)) (node (node (lf 8486285992611741450374) (lf 1144014369366392856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8560262142083443769480) (lf 1098994318561935396) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388457) (lf 8560226103384309628990) (lf 132506789388457) (lf 132506789388457)) (lf 3506487))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (node (lf 114912858316945) (lf 1153049057351761932) (lf 114912858316945) (lf 114912858316945)) (lf 1657386792662138960)) (node (node (lf 44531361898505) (lf 918841536971112478) (lf 44531361898505) (lf 44531361898505)) (node (lf 68723570860085) (lf 6641584558137745408030) (lf 68723570860085) (lf 68723570860085)) (node (lf 8120901705) (lf 1153029267752779812) (lf 8120901705) (lf 8120901705)) (lf 1693419988130267224)) (node (node (lf 105014031999119) (lf 8855301925681393827856) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115943859833552900) (lf 98962489425972) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 130854635290686) (lf 1990819) (lf 1990819)) (lf 141304291885248)) (node (node (lf 128104447385737) (lf 116554675683352) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947084) (lf 16376389748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726059) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 7315169293) (lf 10604183582) (lf 7315169293) (lf 7315169293)) (node (lf 8707854109071898132620) (lf 6936741458422261956616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104127639757)) (node (node (lf 13624500363) (lf 10939924496) (lf 13624500363) (lf 13624500363)) (node (lf 12685058213) (lf 112163071557696) (lf 12685058213) (lf 12685058213)) (node (lf 64327135043605) (lf 6567806583544469602324) (lf 64327135043605) (lf 64327135043605)) (lf 16846332147)) (node (node (lf 12013707411) (lf 1135023667417153620) (lf 12013707411) (lf 12013707411)) (node (lf 35738356146207) (lf 819742000042917918) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810587) (lf 103365502009386) (lf 1810587) (lf 1810587)) (lf 141304224768237)) (node (node (lf 417827) (lf 13690830872) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 927851480844189768) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 17181868148) (lf 7449944167) (lf 7449944167)) (lf 3293461))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 139649252048936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191291231262545068174) (lf 8707745983091911983112) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69826438291503)) (node (node (lf 25840603750411) (lf 13087653934) (lf 25840603750411) (lf 25840603750411)) (node (lf 11437512784544503480342) (lf 116561923440716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 729111) (lf 1153049057888632852) (lf 729111) (lf 729111)) (lf 134706483601589)) (node (node (lf 116560313360530) (lf 105562780467216) (lf 116560313360530) (lf 116560313360530)) (node (lf 140200686117047) (lf 783718700582027304) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369941) (lf 7674701312056231444522) (lf 8389369941) (lf 8389369941)) (lf 9445872513900345000124)) (node (node (lf 30239724199943) (lf 918826688060915736) (lf 30239724199943) (lf 30239724199943)) (node (lf 99135754527527676485861384) (lf 14966423564) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642343) (lf 8560172059089269456956) (lf 66528037642343) (lf 66528037642343)) (lf 3457325))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439284424723) (lf 105565196386356) (lf 32439284424723) (lf 32439284424723)) (node (lf 62127843418185) (lf 127552744914956) (lf 62127843418185) (lf 62127843418185)) (lf 9372026984762366017742)) (node (node (lf 113811198697611) (lf 786467) (lf 113811198697611) (lf 113811198697611)) (node (lf 34638710399027) (lf 139652204838996) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023623) (lf 129753378816036) (lf 2023623) (lf 2023623)) (lf 8523800631)) (node (node (lf 10330573011789929414664) (lf 756683908678221840) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17248559295) (lf 864786790262194222) (lf 17248559295) (lf 17248559295)) (node (lf 1925349) (lf 129754318340146) (lf 1925349) (lf 1925349)) (lf 140204578824383)) (node (node (lf 22542605918217) (lf 900825483422728216) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 1004407181917274154) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461608) (lf 1153055658179723332) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440955))) (node (node (node (lf 756683911430455428) (lf 3187075) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 29140480991253) (lf 12214599734) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178579145) (lf 6936723447322287325198) (lf 132505178579145) (lf 132505178579145)) (lf 132507192107217)) (node (node (lf 5435957261) (lf 107212987891742) (lf 5435957261) (lf 5435957261)) (node (lf 8389140541) (lf 9371702681051725103134) (lf 8389140541) (lf 8389140541)) (node (lf 14564360392) (lf 6936741474914936373286) (lf 14564360392) (lf 14564360392)) (lf 8389615675)) (node (node (lf 999903581552427150) (lf 8855337954478412857360) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 117111478853765) (lf 100062001053750) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 127556503011396) (lf 7852597349) (lf 7852597349)) (lf 3162371)) (node (node (lf 3959808043) (lf 138546787385368) (lf 3959808043) (lf 3959808043)) (node (lf 130305886871749) (lf 1004407183125233724) (lf 130305886871749) (lf 130305886871749)) (lf 16846250155) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p29203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c2bd4f3d88ee106279dc5c70db21bd279cc51f0a621d0a404c87710113cde310861b0af53cd6382834d1e2d3cce15083049e631af43618e9e9e5f1bd443888919126153c448874a9d0b1c042a783290dbe1d2a3eece850fb93cb62aa86530ec21d9426f86e7069e03647624eb18aae0e6423d8eb09e571b7437a4e758aae0d2c73a4f298aae194c06b876109be3b12793c3db089613cc2a585cb06e20e441dc842d10262012792c0af0045128e24884a29e470f6c1fb43bd87220ef2790c67910ea21dc4304785800a20d43c24f1f8dea18e478acf1510f1209e42088269027224c4094f1d806202c278dc54f0db23c6a106c1a504193c261998f089e3718ec33b874f1d26217a78bc5551e2d3c6625f84bd057d3ab624a8eac9cf3125473c4f178ed619543b24f158cee218e43288629e27151c312873a9e2314cc39d8ec30c4a0f9a787c5470e753c362e386f4895f0df42574f0b8a8e1d023e2c7f50f893c260de82be9c1311e47044f0791321f0e43287c29df71bc4442cefb11093bc677886f0826f04e409b80229e0b17141de4f038a8a1d0a780c3dd0a653bfe32a877c9dfb1aec2bd4efb910e21ca77cc6ff0d663bde17b87169deb1b9c76bc5550eda3b5a779c4910d62129274cc51f0a2e3a62778ce1110e53a1e36c8e869ddf058c776c2bb1dd70ba43e98ee9910e1f72773c6fb1d193b9601880b28fa3224c3e84ee38cb23b72770ce9310e13b7e1c8882b912620ac2634edd8dc21b942bd47f38fea1fca76dc899102f219440b4ed98c4a120c20f4ed78e0a1d8a76ac6c50a8a1cfa769c6b30de13b4636e8df89d9f13dc766c5c50de93a762a783371d393b2e27884690ab13b2606b8e0a9d8f1c1c39f4ec588fa110a761c61b0e121cea760c59103653afe15d87d590ee1f523d1c8770f4539fe73f88909d7b15541a287630a6205ea75dc70d0e1615ea75cc03902763ade00c80b69d6b126438586a69d6708cc6b64eb181ae10fa259c4950a8612ca757c49509653ab61bc84ae9d5711dc1ee841a9d53162c3154ea7892a12ba41fc841107d3a9608f826c810f15541a686550ecd02160428007010d3a8e32c865b0af53a8637f82f30e2d3a7e323864d0af53a7631d874c9d37155c19e8e9982ae05ea74bc169019205e23ecc7f50fb13a5641b8e9391262242748c5470c4a1d02747c54f0dbe0c743a54e8d8a9e1b7c19a874a9d17221c442482390461c5c43b88889043097414648079042221c4034e8990ee208a743c54f0df639f43a588851d0b221c44a4e838b521d82706ce0d11091eb642087ac9d0320fc420887a9cff224c3f44e7d8df61c5a73dc16902f539e62a1837909611ede04982450ccd16e603587b710fe1e3a2dbc5b90b6e139273bc5fd0cc139d637387629c8f068c2dc8e4684e715bc2b9812304e539ae0d28e6a9ce700e405b47a590821e92738c093016139be01c8def016139b62c685de8877069421d4e6b8bee10ea734c7350b2618c205cc09d0a6502d605a80090171108e2da85fd0846076a733c5990d9539960ba834e9cc714cc6f78401016d39862c5862d1cbf159c2ef4e5d816e396e20184170a6539661cd83d69caf282c4ca818714d1395608f8e53807204ea728c5ab0af5393e1ce80229c9b069c1394e4b89fa1392724c58b0bbd391e02e81d89c8b17c4315479791021e5a3bfc77f0009390e12180570412159c0ed47818f020012720c5970c5538fe1ab82d690df17fc299485790de215a436c1a110d90e361b48415071938f60d0803f055606e2436c29f03711e9e20883ff0a651e3614f8e3a8e8b1e343d341338d7204cc3c3886c8e7b1cf428e874490d70da41c6485980ba13923fec36506ee1ae43fe885910d538ee0d0803b036138e602b81d69c6f166c0d082a7036518ce0d086329c6b21fc3db443b8126082a02cc36b00b210ec2d983a29c6717cc2fa85329c630da4021859d071138be3ae877a8f3f0da4021859d07151e1e3c3879e88470044104441d8846146c20e4e2d87c2107a715c1a1008616740da4de9807602c24c4c601013e082a423c6a104e51e0e3c188470ab518ce136826f001615840dc462f8c5e157c3194987833a013411581c28f53224c3d4497f8b5237fa4bdc58f0bb925e62ca873a88cf119c4c3897908be11244c4446788ce25e44bf844d12f5119e2338b9b089e2e82233c46708b62e5a4c3c46d08c211545d449859bd237924bcc985130e114c4bc4e298092168c0e14de99bce19b46f44e278af6193c3164e258996132404b809b0a65388e04c820d8bee0832710c87510ee1fb270fc8791017219440545e58d1a178e2f2855d0bc538262a98e089c3b091470dc5fd0cc5386670a865e9c2f380c0c083d982d2008a1e9c3d9099a0f4a70ac5fb0bf214ca709c8391c23221c4104e0f82d20282706c887107120661ed83f28f171e2c40c4e0b8aa60e641ee8473087d38261cc84429c0f0f7420c46678bfa0832332c6670ace1992702c6e706a9207604e820a8c8b1fe4440881c8bdb167c2f686449c0705440b381809c03093c0ed4dff8b1a17726fec61f0c4e15ea6fdc2f1152537e612e82ba9bef0524096815e9beb0d94234846306e537ce27d86f09b9719c43378dca8973124425c8501094937c60bd8167027537be04880950a6537b62b9855f007e06e26f5c11f04e1) (ReplayFast.packedGroup 6 0x21f2802c8270f99400e1948ed0a0030bdc4104fff89a205ea7fecdf31ff73b847424ff99d263a127fbcefb1df13afe74283290292097436f8ebe9feb1b74742832904ba3afe75f88969fe70e6423c83d69fe31b0c39e4fef8caa1d9a7f6c6550ec922464488836828b151c3128418827f0514005813e9fd73e842174fe98d621bc2408c4eb10213f9e31d874e9fcb02640114835813220d27f1c58b0e793f8607284449fbf17f412282089fbb17dc7204fdb8e020cb43a54fd9812608227ebc6571fab11d42204fd386da14ca7e8c06107a53f3e1d486f29f9b0dbc20d4fcb8ca610f277bc6b71ded3e0e1968f829f9302641044fc7807606e23c4c6d90de117662e985d90af500163c480049def1bfc77b4fc58ffe1ed27e1cd83093e32ba7e0c59507113efe36e86f29f7b02ec0bc4fbb874613927dcc6ed1f6f200443d488f8ad21b2a3f1c7e3111d3ed60fc868e8d3f1a7c3654fb3811e02c27d8c39908793ebe2e386f69d2f188474b4fad8c4a120c34b4fab8a5e107a7d4c39111013ca629b84e908ba0dc479440db81b60384011475180ae1d427d3c5cb1e553e9606b81129c0f11d470342658dbe09927d1c59d10d53e8640b883c9f3f17c43164f9d86de1aa47534f9b869605ea7cccef109493e5e0a4815e9f2b00f41c44f4d9e9a1c4a76dc42b1db61d227c9c08f01653e46271817a9edf11e47b74f8f8a7e04b435b84a49f1b14b42104f8b8c0a1a3a7c4c6e706961da27bfc6d91efd02060408f87802604ea7c2cf3f0a653e0e31d874c9f0313143784f7f8c721d227bec03901613dee6fe83df0831099e37182670d4d1926288874880f701ec1bf83d087c70f8c324843c9e9f1b6437d88031002225c444887b1e9d3de637d8f778db21d22746ce8d1dc237ca7bac0190275201e40384a0824b054c09247b18efe1ec27b9c7011ee31b643a544399c2a10e41f34f6f873210fa7b6c39108593dae416884e9ed3164c3154f6786de12827b2c07d0bb6045408983d3007a3d8e04780b69e9f1d2437687130c6a16f430286909c27384c2504f4b8e4a14ca412c17d09c614c43b4481186e2128c1f8881110493d163e88ed09e5b10bc76d874c9e53128c70888390ab13c2629e83711e96128a3c5c78b10cd3b161c88f049d3b05440114e438db2099637d874a824b09940924e298b320e22369c3dd08791b3636985610d9920be0a881248f0b1e144174e278dce1d8a70bc093016d38062fe820a9bef1ac46f94df1808616740dc48938e0a1d82443cf4f0ec122061ed842a90ff0f7421f48778c760ccc3a743fd87fa14ca43ac6fb1d39219601980370961015602a84e4901b0fc42158813101921762f88e2690ab14ec7a248539e523cb23fec5870ff9212e2ab8e169093155c6f848458dbe3c22421c4ef1bed21062a98ec4906b06947214423834a108a3fac1e31c511d460d18e0084c7067c13141c38336070a1b9c36506e50dd61b2837486ef0d941bb44a78922129a216c54d0859129624884a48943124425045598a9615623a5c54f0e9505c62a881708e9b153c3a647498a9e1d22219c54f0ea110c62a68432885f1534218442b8a9a10aa0d5c54d085d06660cc81aa8fc71fd43f147cf8fea1f3a400c841100120b6440882c8f0322043c047f991021fe23cec8810f39169e43285a69023219440847bf90ca1efa401c8771005046643b8118901f21dc43a47cb90ee1f2a2f7c8870bdd1f9e443880e8f7b221c3de47db91261f6a3e0c8930f811e263f3878890671f9c42e48318fce214a3ffc7e70ffd1e6641a87988f2720d43c9455b90fe156a1cbc87f072d1dfe43f877e8fcb21fc3f245ef90aa17ba2d3c84b0b4d156e421855a905f21242ad482d908a156a263c831098d200e41784c6900320cc263479b905a131a1cbc801072d1e26401839682331e6c08c40058f1200120e2c5a303360712765c54b1d953d8600c8e4c9d5b13f42a18eac8e9f153c3a74df38dba37ca257c545095d3a0e2aa8e829e2f1c1478b4e7b8aae39ea752c1a71d4938e60d18e388f6f06943db4e23834a388a423c1a7108d38762da8e1c8ccf069433341b9834206e20dbc1a1036d0e1e1b4838687170da41c546a789321a9a40ec1a51039049624d8124836706840d941b5834206d20d8c1a1036107660d181d883b7068c0ed4205834a08120ebc1a303ad07560d181d483a7068c0e944b7892a12da258c495096112d624a84b487cf0db41f3438986d20e2221fc553087d0e8e1b583a2840f0694103420b834a082a104c1a5041111062a98440887b154c21e44438aa6110a222c55308891da62aa87688ec315543b047658aaa1d9213ac1a704e909c60d3827084db069c136426f834e09ba6f5c1a71bd505fe2ab817e82f3155c0bc417b8aae05ea3b1c5550ec51d9e2aa87669deb0cfc77a4eb58dc23ad24c4c1a51311380e2ab8e028303155c0c04f5f873211ec1eb4f5d87b60fc20bec55702f93d6e77086f09eb300c403f4f5789020f427aac5690bbd3d4e29d86fb0db23d127a8c149057d12be24a86c1095d3a0e3728e829e9f1b0435d8e9e9d2f186c76e4bf58aae3a5a42bc49f17e91fee42b87fa9e9b209c4464f4b900e0ee27a4c0c9019e008a7a2c4f31e893d1e36e86f09e8b3bec38b4e219c420d6a7a1c4690ced3b060d08ec09e8339fc1ad4f3f8e12)) (q (ReplayFast.packedGroup 6 0x12e441c883b1c223a2c40785510d6237dc37884a1094a1bdc482890716e61b5c36d86d902562dd43b785a106e20ec45b88de1090606444b445a18b021734426884f0ab61fe437e83730c121c4a2a8c121000a0b5453744b98242001416a84b914dd140603e81128973001416a84b914d5131603e8fa489731ac425384f50a6e0b5400282d30972128470888731be6296a25cc6b105aa0484366900b0a02402466284c50971140635884a709ea14dc2ac82d502421b3400281dd0256056c0ae84b91bca31042c083b103da07cc68d8cfb0b4606642e688310f6912e635884a7032213d429b85590922152c00282d50ede0dbc2238a71127202fc7a783a714c1129e16a80051329048600282d502422652219c7011121048600282d5024229a21d7c52d08310ea626884e107a9048616a800514da0b54090800514cd048600282d505a6296c0a484f5000a0b540908a7103220ea21d5c3a101a610fa1d4c6dd0a6e12442a5800505aa24e452e83291d0a1c0444b8891101e1f5440184470dea0afc2de83ad0376298403e83d3022a07ec2ce803d0371048609087050eda3b5c3b284e3025f29740c38191141624e473d90470cce40d45204121868a012e0c38a0a800b012c1d5812f02421d1416980050d6a14dc09684a51d1222241d48a851df229ca1d4c537094a38444398df2800b012c1d5812f02421d1400282d30d6a14dc09684a51c2221cc2538df320321b5476b8a86825f04841d5804b0e8a0b4c1d783a90eda26640978996875314dc1d443af800a0eac0258745075e2664169899704ba0b540978ed70dc209bc6b043af82420eac29b804b0e8a0b4c1d4c999132e0ebc4d5412983162492002c30f02420eac02586b50e8a0b4c219800502522664097d00f0d6a1bc44388e931d0a26b2094d00f13ae27443808f5a800b0b4c090804b0e8a0eac21985370a960d141a18004818315bc36740bf80fa40ba002c6b5092226644c788ad1162265c4c9903920aa053436e87d30fae1f4406080c3017e38444008871094a12847df812f02520ea42d0800488670c3c29b86b5025a061c252881f0fa210cc1a2904b141a3b4450744338d6a04b42538433150d129e36c901888671ad409686dd20310eae025812105a60eac53e89a30292061c50c834515223fd456f43ab85a6012c1d5812105aa29f44d181870322052450c8947072e10cc56f8ed709c62a441368e7b208e09741028d33149d10ce7fa8a908757048456e804b0e8a0b4c1d543af8dba3fda1d5c53b14fa1b747fb8a9080972b6c090900b05aa0b4c0ee904f13520ebc5778a83152e061c50f825d0a6e13a42a58191129a012c1cb826d19660c941948a5515e2411c2718ed6872f059c0a8817a809709740a488ed09220c3c1a0834514aa2bc436f870105761f4c3eb87d51c221e9440088970946210c219804b00520eac035863f0c820e5c3c743af93520b4c541904f024213a435b8f8f10521f3c8008a96851b1b7c15d412195c62b5c1698745134a048409686b5152629fc50d904b0dba154481c905503060ebc3e980bb12922ad4708807d0792044c2408ac082430b4c53f8a93134a04b435a900b05aa04843668cac8243269436e812d0e8a402c16a82d3051a048435a85351f310a3612e81490dba04b435a849105da0d74379828d0b7a1f243e688210fa21e94413850120063e5c25c84a710563b5c0308ab506de0e3c26783d48243048482b482f82ce20ba090c26f04da048435286a10e7e0d7c0b3817aa0af097417a8cb09dd7058c17b86ff1dd54156193814d2072058c3eb87ad02e1401637888850e35400e53f8ae720062a4a410c4a5200a2082829c5cd10a301ac3c988509ecb12147b2505182ce14ca827cadb025a26a274ec1551d39413606a817c9dd709741938eeb207137966f2815d03f23102825c149028e2832824c6dd0db22a1a823c34101aa05fa803c4cf09a23af27dbcfb70de91bce37990070519411628f851d068a3e44821c3450ec53b7e2a68edea0831954347503f8dfe183c38c503d81ca05f281cc14d207140ee2b7862ca0730c9c768495b8322256a81bc53b1fed40d61928d4383fe350a819c70d0ed1092e1258204a063185c38c4d33864a07fc699502f8bb612141e94ff78d663fda816c6b320570bdc7a95029a05240ac68f821b189d40ae107821118ad40a666a8c49042a3322813c20f042635aa812cd6f18ca08546965023807e40862cd81b89f9f3764581cb03066e0cb458b4b0396060cbc5aa4dd993ee0ca419a8b04961b18ec6ec49f786620c941998b26939f273c0c38b0c8e8b13cc4fb43af892212e440f88291c2220ac3a2887302be0ebc3794fb981b2044a4eac6df13a91e8677086f48973124425c84a71f72057c3d08745105621f47e74fb987560ed47dc4bb79d2a15624fbc4ed09f627da1e4c53d09490f061e483c109c92cce2d685ab09c927ee29b84a490430bd441049f993f213d45db498b93f6262c5994fe38b1a3f8a80fc20f1a5d3f467e8815e912322442ac501d8b2e06e24edc07d03f525c659289db030625c24c5c1831315406e06b8178a03314dc7cc50178d66405637d8f5b9eb61d2a809c83f0ab140463788e819d021562807c6d90dba275a6f5c6a11bd540360048208a0170b5409f47d98fb22272804c4ed0d6214fc7cc50078f9e) (ReplayFast.packedGroup 6 0x3f662fe8fd8a0c335a462f821b19b9417e2a386270e814176019808282df05bc504505b8b2e1cf282cc009003204f282bc4f308c6404282ac1e119a9413e33d8e48a097007400780b6a073348466b820f1ac5402666b8d75043a358a801c0351a83165c0da4d3983c2335a16fcd4105c60b7c69c4d419b6a0b846a04971a01225c27ffc59b03653e9600282d896232c443b683629daf010416c4979801a02c2414c5fd08751f3e2a286c112f23a9a147c8290f9e0a3a682c1ff19912c4658883031dea0b62662cce504fe0a046624b7983523392588cb1116f23b5c26a876d0e0a1d9477a8555000a151478a8d0514e53c564c485fd1dc720742994d059af62c561718d2e9627151426781a10de606e42af85631dc52c467ff80411ffe3e945bc8ed706061db438287650c6a1b9436a84e31dea400c32a865d0cb235ec15b8a5d064e0b8c6828af716222c5458985c708ae3c52682ce7b02fe082c3a88d049e2b13cc78a86f49d033a0437a500383aa400a817cd0f0426331a80ccb5303fe2dda807c5fd040d402e67281a91455402649e818b141d3ffe7ff8b7904ba3b5c271876d0e0a1d9477a8999030e283c0bf8751200735ec15b8d129fff2de412e8a929dc715143828edd0d823b8c39d4ff383c6331a7d2cef506063e945bc4fbf830e26a27d2ca83152e09745364b799dea0c0c3b68b791ac13e6673d80229f2f34746af821319a53dae00c81429ab335641148d069eb737bc3eb80b09dc7133c5ba8ea70b2a3b8a7a4cc550422334a771c01f00423b72744c597036539e601c81428ea316d43a845ab8b561baa4eac747201e2752020c2d500822652603c5450c421b0439d47a589c205440aa8c07087d01063d281910081386e29c85589bdb0d1437e4de58a72118c2ac4de18a7211742ac4c0781ba008a5b9c03d1f25296e3548eac80830b54020893892ff1a5c21b868e8db73dac2e646d7834606840fd412f807e12da03dc51f1ffe12d2020cde105aa282c603800505aa0b4c1a28397025e134427084e302aa3b5c03d86db12fe3a2400780770dae1bcc0fd81db1cf2157434f8eaf00823a9a379c03f008612c236dc4d109c2138c03d8155180e0d1400282d50a3a147c2a190450ed205f43b780d501ae1b6c37988c10df91bce2b585710cc51b6e1698e7900ee37946f683a9090d01ee6038345000a07d436d851d0a3e41143b4817d06c21dbc2d480d501ae386c331855f0ae615c42ee86fd00f6041481446db980e0d1476b8397000a0b544bf8e890db616341c28ea68db7001400786d7068a3b5c16a86f3008200e475386db0d961a7c06b85690ade410c3b4876f0cc51bce1a28ed71d5e12c437986cb06fe1dbc2b485dc92ff1594006857702761b2c757412f980e0d1452d87a5000a0b545b981f9025e2304744412f868a05fc06b817b0a6204bc1c1803d06fe0454243876f0d061d92097c34502fe035c0bd85310a3e411c24a897f0072045477184cf0dc23a9c2c686cb0eda04bc3b24ee3868a05ec29885551d7a1da41e0876f0b521774768c55f0cc525fe1a2817b0a62147c25b84b1099e13f475e87690ede25fa5b9c2d3180e0d14823817b0a6205fc0678e7901ae14bc28f800505aa230474480771bca37b40fd8105007e12c426784fd1d7a3b5c3b7848716e61082744c8c30df939e60ed86e50b6a1da26f2c00505a601dc0218383007a0dfc0fd811503b6121c326876f0ec9296e16a82d314b5301e16a82d314b60b5453681490f4a13d400282d50dba29c46f288971136203c3ea883f0de21bd435485bd14ba0ca415f81bb180e156429d853914de298c7568a610b8a29ac3b88fac980f16f416a88c31182378450587a5088e37b437e835f180e044408a80d700fa29942288a60980f111c2de854b1cf201f45308469075a0ec422e8a6b1006301c53184150d2d39e622381fb0226048406b869714ca115c5354ded80ee07ec01d81149bcb0b547428a5c8f931d043e4873e857b066c0cf82bc96fb18443098b7c9bc31e9416a8187132932ce27e8ff28a17142c2154cad82fe14bc270844498831a845bdc5930d952dd67538b751d5d2de613786a50d461d8a5bac04102752dce2cb862b0c5e15bc6f68543080e1b2c25b4b71839616ea587c4851c61275e37d89d18de23b843a4496b8b6e076a245c48d109e122a4b4ce03120e0604425852f074210fa483c4e102aa10fc482c3e5004523b6221844109c2221e2978180909f13f473c484d89fa0f5a400c5670bb91b5e1a080d5208e05f440086d690871dbc410c34506c52006268851f0faf00e401e84b08dfb0e5c37e47cd983a057464e47c98e0a3a5c44347b5839209423d2c2d514d11bf67a483d88de741148218ed709623abc38583850d951b6e085807707b30e5c0bf817d02aa0f6236bc397208e03540aa817d021605a403b80228c133b743b345a181960344011455180ee01c4011412180764072002c00505aa048453444c58dfe1c5a25cc08f01d1048616a8005024229b2253c7631dc61d92090c121000a0b5453785510a6e12e4253800505aa0b4c262883b101e37dc52d44c5894e06440c384f5000a0b542ac8ecb088e118c22b84c514ca29847058a0b01ae24e2262cb0f12d62dec2628b788aa3001416a8a668973001416a8a67094e13d416a81210d9a001416981dd0a6e))) (q (q (ReplayFast.packedGroup 6 0x110a84bc2f106b542462978178a113063c0c9894893af1b644eb503f8a8240fa7d7c4fb1f5d3b362788ecc8137146c04d4f0989d63c225cdcb9717352e6622b8b9890ef1b7c43b4dd982a205e24fcc74513f12c0e58187471bb1124e27d8f2a8233124c08c45158a6e1452839c6fb1d1d413e2d4904ea0af0f948445023812641ca7cdc1571f353e3e2778f8e8847091421146a38d4615bc2b486630d4a1da2809c2b1204512be27e84ae9ff71c0418b8f70920b110c22083a112093d367658469107a218c33c4efb8dca1b8475d8e9f0ec9392e24a8e4a9de31ac477884a09d2b11441c8842a887314cc04dc09b0871378e36c8efb1cf920361ed880c9a1b0bcc81f490d888a121a484cd0d12121ac44864d0d8d6a1acc48f44a58d6e1292411d0131119129641184a498072254745871297ff18446f142e78d620b9a5fbc66108892fce298874097e31b7429c905697db23940c388b297d31a240848c1b20c9109e213882a97c3003c00e80b1016e0516241836906da05125ecc47d17b12f7e1b4836d0a8e18942104bd986da0dac7e54bd1983630ac66e81df1a191c6e06683e5087d1456274855885cf14fc7a684a485cb0b9c28a82e48e2b1c54283871a9783184433a424b8132092a57ece951d092bee3b8848c93ef13ec7fd8f2a92bf2f745f9823317810d665f28bd1041e2f72073c0e712be00aa073c02b13ee425c57d82cf17f60d7c8638b2117d2039c57e825906b12eee00880b093ef00ac1678b21218e07745dd8bd917da16bc0ec89f7000e00440594bd983ba00c4029807e97772c8486381dd005613642658bbb0062042402981f103b215742b385b501060f3c20a862d0c621dc434a4bbb83ba2fb42d781d900ae044c3448e4896432f945e8821d17e127de2d7858b1c921054856438d807a16541c649af8ca2192c2bd4971880e38c23fac2f912e10d662aa8557135e42441ac89f706562e0226dc007001203aa1acc5550aae42444fb89af164104a60c38128805700ac84e4353812608320cdc19b0fe90c560e4805e84c704240584131834a082c2b8802280570d5c2ab855504c60d4c5fd8777062a0b141aa81310056148c26c84db0a2e0d643a182671cd619f434386250c42186c12a85bb2096023c2bd89b7801a02da1acc3570aaa2fec3bb81310e4e26dc5f243158aaa0d5c3bd8bfa84c7098c18a81dd00560d645dd8c031cd62f7c1078bd5179700ec6a04bbb842e08745ef8bd50126082c01d8a018abe06d21acc35904c526de291851717e21d0c10e909a84c704c41318bfe862b0d5c18a49b1812608123e3c5910f0f00ec0da41318262098e2aa82630f0e06341918a008f0f15542ab89b1062e26da131c5550aae064c0c28b25062e2cda098cbe906ae15542ab8353058a0b448648bfb0546145c26582a11d5e0a7c01583570a4215543bd908f15f62f445ec8bf10d1a077c1098bbb17ba00c48438093083202da015c2770aae432c5df90c505260a941538be517962f845fb82f10056045c34d82630f8e1e1c85a8130a1970d5c2aa829f177e2f4410f8bf121932fec3978776a18f2efc862cbd104362f92854c59103ee1ece01a81b483e307c4854479380d61e4c3d950c38ace18b2860c18b154942fe2d790b6a17b29f4548832915bd42ee45988b7030e239285cc5b503b142de3438e48a16b064c859c185143542c6552818713352fb65e88bbb03ca2fb2857c5af03b142b626c84cb0b5e1a241e885e0a1570a4416650a98b5e429e02981d8a14b061c4d350a3943a269c0c38ae0a14326ac84fca21030e2b9284ec557133628440c38aa4a1370a9c5e8509980ae074a5c5c3371715425e5ec8bbb03be2f42848c5550aae26bc585909116b942565288b4f9326061c5044b4980a6075a58bc5af03ad2bee5e88bed03c22f6257acaf5167e061c4dc4389806e0e2218dca1b032a24ca0c4c189031a252218acbe915f60b442ab831506460c7418b8b16862b15542ab831b17020c54590431b8aaa155c188831b164d2bee2aa8557169215542ab909515f60cbc5a750958aaa155c18a831715fd424e2da81d681cf154c2ab808f0206039a2cfc59f0b9942461938b649f9f2cec5a0832f15e92d265a48af906462d3257ec5a90aa615542f8867b0cbd26be2aa85571f9d257e16a908e92a71734418c8310f75039e02780e6924f249c57e89af0322254a493c95f030e062c493495f9386060c4af508f8aae366e51b8a07030e26426bcc5b51c7108c66bc8d2d0462366a3ffc099048608221e2c3c51c611e5603587ff0f2941361a0904c975319043a64ba18062040c7c94b9b97422e6c2288ba8972f118c5cb4b99889a114c5cc4b9788ae11a45cb4ba1889611745d0508d8c9e0e7c21e508b87021062844c0dd1c1d3e162a38f84a10f0f1c2c780370715421627884510ab1420e2788f838a7615625b0c7011f052d665ac8e8516c142060ab833d02fd41fe44c889b102e20fc21584bb0ab141f62788469112141ee62b8cd5043e35aa83cc0370b1e0f1c1c450778bee41d62cb862ca0e700ec05b507195c63efe7df8a1e93a31b644e8506f90c620f2836c5450a8e21aa6acc1a50346069c6ac8d1ca0d70e942ee4ff38b2a166439e4c1b9fe607940f08c1a9fe73fcc609506999ca086c633506799c6086c63250659ad2418e66e820f1a4d) (ReplayFast.packedGroup 6 0x39f28edc62508fe10628ecc6530ef9475e06c91d588ee474e1ee8440a3a314dc250516f87ba45bc222518d8dfe18448c64fd587ba3f52780c5531e013f5e1c184b081c70f747eb40df81be038a8e7c3dd08e63ec28e6c6e7067e1d9a7e5c3dd08ea3f2a8e5c5cf07a53b662a38ed89e9b17147a651c9a36a225288dc5392235471e75a8e9ea38b1c0479751c38b8e3caa8e0c63915413a46382876b1d213cc6382876b233e3cc43b0442d814610b28dfc00d003e04ea429c70510a546f66f780b69ef7151c240807d1d5a0de435d83d30ba63dec2ec51bb9d5e12dc27e8e30a3730dbc7ae4efb9df61d8a8dbc383096d46d677482eaa16345a4858411f823e00fc0a148338dba3b3a3ddc8330f753d0e2e28f429c5312c47148eaea3671a2c0894f2f8db23cba8d8c03f036146be13391ad9bfa1d0a8d5c1a703460b328d4c5c722b910b608581150176111c21651a78ed6195431284830d251d461688750a34b0bec53451a38902408a8d0c5c70ced426e1cc909aa19701cc0ac90ca9e071b14781519f8ed61c14789519d81b2195c42043b98772387e70f8ece87770e4422483baa337015c0ec51998b2a164c7534f478d663d1a8cbc63d0f15465601c813ca3270a841518eae9f6f16543154bb389f61b747db4ba3909e0aa4756487f88ee21fa5b4c32b16d124562b3862a921f243c2288914973b2e74234845117652e765d1845717393f3641f88270ab212842238fcca32317dc40e4dd3860218446e9518f8ae618aa8bcc30122f1463617c8718894b14fc252518b89020de420d518980ee042a8c3c6bf04cd461608881150196013c011518385e62a4a7d3c4f71f4d46062e2899c940300ec0498a0104113a863588ea0a2ff120c20e4eff8dce0d2477f46c78d8e0e061c084b6a2fb1afc353517b87ba11dc20f4fe989da3fa28bcc6110e2945de03e8114a2eb0dfc43287d70de601127d4c4491f5145ce75191529de714fc779517188a619da8b7c4d30a6545b61bc84fd1c9e01cc1e8516b89ee17141c884911f6d45a60c2818d1349455e8ab8888a2cf07cc71d5165811e04528b1c53b202313cc80851618caa454a3c5c6770f1610ba733c4b11cce3aba8afc4850d2d3e0625f8f8096db016427246f78b8a13dc40786f709823b3a5b5cb6d0ca619545b54b6d976a19745b648538ed6214a8aece211e55401636e90049cff39fc84b4cf58a823a8265ecdab197a09fc67a515b8d861af42bd4f079e0e08fa8acc60510593a0e74185dc838f071c0fd5157901e45562e386ee9f03203c7c04f9d8b8a124a727c36b1c9d1e5e3cb87908def203c40486f71f3a0ee28a9c6e706921da28a8c6e706923fba1f8c36f07e1453e2ed8690894b04b4252514d8b1617728a5c65504a940c62a090308b73066c02485b8a2931ac438b51478d861af47514eff8ec63bfc3b451018dfe15048804437822a10dc085488f8aba223a8a2c5b703b1450e2b2856d0bb92cce59985dc97ef15ac1b5857106da2fda8a0c5650ada177a7d1c0431f4544ee2e3913aa27f171c6c9513d8cfe1d827f9cff3070d44ee36c8701065e3cba72fc55f1cbd44e6152803f036d44de1238e22a26b00fc80e4f7183fe184c69447a18db23dc42e387a0a267184c0538c60a2631dcc1b1512f813e082281dc561207544b64c4853287f317dc10543f587ea14141fc512ba2560cbc1938b82a2572e3419a8b7e9de713b477951298abe15bc3655127809e01fa873c6d90df6439a601c6fb1805389e19f8e26a24b157c2b786c89807300c7215123899614ca890c5551312024c299870d0415447e0e38250a23b164c2ca84b6a2370f6c225864120fe1d3a1cec39d07ad44662fb8206a22f112c70d50e7a1ce1bc288ac61706021c52889c59b036d4446888832f066e2d8a888cb8d06562dba80bc6d9202d443e2c986c8a21b0e84222498d83062632885c0d90881392e2a983991c95442619f876f06c5441e04c825881c7038c0114f8b8b7a3e2a7e8c36f093e3f42882c1ff1a5d34f617a81ff1a79440681882f903fe4402881c32d112140c637f9030a2031f8c17550ff865e3dca818c2f92061240e23c8902a1fb0d1406b817ca1f71bec44850f987321c6a709c45d06e2384c2ac50f78b361b2a87ac441088a0e6424750f39baa0d7c6db40c18abe0302878c343162143be0ff82eaa1db166c3a150eb910a1bba3f7c3130c7a0d6c33b88630fdd3c8617e86b30e2d20b679086f48c1b393416646078c1a181c41650e989f61bd2873c8850e2543962e885d71d75438e66f90271a514386105855f0371437e45b818d11c90c6e0c4831aa1bb43746c986891b314376346868b1b19436e0fa83c30089432e06881cf21950f266718d97042634b2147c28f07914366632849f1889435e6c082191a4543562af85670bc1434e6b28cd9043a360218ac0d1073a0c52868ce890366166c39d50cf9312095c32b864b07cd43366b28d6f093e3292865c39d00bd432644a8ee905d13c7e46d88dd0045201e46388c5004501be36c8f1e80db201c1dc400180da000403746ef8dde12f437b49038cae3ec2173c4ed05cd2406480890300454316382834d0ec50efe22f83bea16b1b6438086391db50efe29e837109f63b3c2e2887310f2384440584a302ba0efa856c31706222a1a84ec157068e05fa84dc0d90cba)) (q (ReplayFast.packedGroup 6 0x416e153905b03691e8652c8a53144a1c043d05255867a0d0452152538682294202dc55701aa413482392530a5605a426884e300b6159c2da820b04ad494e06a904d04a209640b48e00a49b171c9265251806a020a927c1a5034603541a08250a49b115c740524b82fa05fc1ec851f09a201dc00287d7021549267a08b609bf31b7c6fc8e84a48f0ccc88d524582f214bc75850999132205c7d450518b8a3cba071c0e501c5099e35e8266a00b14bc20c4fbb801206e277fc34b02ae05ec2988efe9bf31f640a48df89d6f13b43589004885b00e475b813c87770eec030842c8de71bcc810485990b23eea036c4eb06e211241c8806ca087126c82842ad855a3ffa422c149108902060198080883f120420f4d019a1232141158d1e85c306f41928d0105c23452043c3451fda021c2988f9083ab05fc0be84e30a62410a0e9c1d52132074c2b5800707b13f4e00e802102d63f4a777c4791f61398e7448fff0e79386612e8eee8f93151438287c8930f162c33d862a8eff00f473145cd8a661c1470c419d8b4617344188986811b067404680470efd490e0f189538b460ed401485850f72066c30989528ff7150c09746198ff61862920c9390d66253a91fc56f0c6121a615686ca840721a4101855a8d370ab48104133893e00bc08b869b050604ca3fec49f005e1a6c14187fca47b036c42550ef85e243ba796c3911e5904be021812ea4771a8c72652399f3614c47c4523781aa427240cce9d09c910b61c883db085a2062796c6411e593c663ea8f18a46b13cc80ac6b10db24052133c70704cd19268428641106e204c74986491d2948ce06a86fd0fae21940855231827245d2917c53102f1465e2a28532a2df151c8b7518b8642446a8b6c5fb07cd45467c0852f0a3e1204427918b023a47a4056916d026d3e06297851f09020dec057841a95ff3e04195832d15fd3e0657c833716993d165128a3d065a2c4451f474f8db21d3a790c54306f21062771c34d01ca1da42968531088a13840c04e878a7e1ac47434d778ede4542485c0db048e0e5a3efc0570486074a25fc9890bee3b8a037c45b00dd0bf624c8e4c817b02f48cb42e98dfe1acc17e825d0dba0ba42848f211fee220c25f8f4485d31b741748eed1f021f7a47ed16911f92426484890a9ae735cc6bb866d1ae903c607a80f11819374610c8cc8922b157448a4dcda24a3da2485c91d12161adc4914dcb8346069412a4dc7982203ec6214b5585c608a415b8b549b8b371c6e58dc30cda37126e3cdc71b9a19cc6e8502799aa409c68f522d81ae4202915c16902f13fc63108ff0a15f07bc857522990263a4c44084c10e91489e19691c50fba3f6a912c4f108ba40c4706ce0d1c354326380832904ba432474251c58dfe0be487750c186ba0d846bd508d9cea075e2988f9a80bb01740eb4e7f862e391e73f8e849c0f3b7444943e388ea381c1f1908d19e3188c2bd4ceb82ae05ea673c32d238932e66f586e71af20b32183c705060d32d688e84b71d5e105427e8f949963090c2d78e38870f0f0c1c34c978b5e016e72381d900b61392649c3c724390c6e058809102f1062618d8189218224fa18dc31b14210a16649828519620a1c13c8cb49927324c64b8cf10506339a64bc27b051233aa649cc93192a09f464b4cb1850a32c41408cb8850b0a2c142827f1b49488e00481b48b07160c0cc522182ae37ac90fc531030148762c785e0a07b0d0481e521b868a2c4290cc6df029a058c17a870104ba3bb290bc04f097148560b3817899e7039484e4cbb997633cc64c827b19d933ce1428279196d32ee6798cbb04fe369a909cc3b076a3702908c5991f29483e009801901d1483612e8a7ea41704740b552098a6e14e455f4abd88c6115c55e52078dba40da740c4f31d01458e3599162a40b223441f8514a4072224900c80f1fd147fe01a81b78b2206da8fec0990409050e24d849502853d2e39c8f4aa3f7364c3388d8aa3f31a8413751f78e0a1dac73a4efd8a8a301c77e873aa3e3011c01380ef00d51fe62be85a3076e19cc2e647b98b02066c1b987f90f7141ee83d91f0a20f081c883820aa2eb13f48ba51f58bfe082a217c8131d2610ba889c2a7222547ce02981e9010541ee8f98c61043641ea8f9c21d043e315a8f8ccdf1892088483d4fbb8b6e3eea8f7c6df057d47b62ff8206a3d71514382873aa3d3047409d4ed79dae0b5a6f5c6e70ed110be21781ab09821922688c4e102f1341e2c585e09937195c8eb4b93850a0a1c13c8c9b1a2237ac683424d858a09340f381d2971f03b44b98b8f08da2e4a81bc4f3206d45ce75d9172a3cf14ec8c64fa59f4a0b5a18ac07d0629026e297809a9fdb0d0c7f649fb89d227ea8e8c4e923a137660b38dd8a25f18048974f4f8a9e3d3a788cfd31e213d6e24a8f5a920f05444834d0d8a8234327dbcfb70835479634a84070d1d180e1ef8602a3c71a34343841c8da3166c36851e18b261b421c0d021070206e28efc36d06d210828eec6fb0e3146be32e91d6a21b0e7c21f50f987ba44327f6c76f1fd90d263738349235645ca84dc47b21353be623d90f887c317541f045cf8a763be21f0c5cf0af502861f080a09fab46bc35e857b0d8646ba7e9c4971fa52e4610a8d2e92ef194c7ea497392ee25cc2378b90a27b1a2c89e497788d611a44bb4e7d8a76) (ReplayFast.packedGroup 6 0x16d43a88e38836f07d40db5291806a07cc0d851238546448a3dcc3b50f71448e24c8495252119162f8866280ff00c426984c9010601fc08483ce88e31324891437386e619142385293a5264a54627821718ad4a5611082191a3d4a4e6308d29042a35aa330c55d0abe1982948c58d0d9d3816702834e9ca31b8c728528f954a496684489a521b306544924f79a1b2316a5dbc53b09e62edc7bc4375876a0dd23dcc0290f71486619392189e632f7c7984ef18a7e3bc22c3c48124b104ce2c3813280db14f403640878ede021a0eac34503a9384e29c8e12930f17c44c351f3806a47ca5fbcbf70289026e293809a9bf300d46fc4bd997b205123ffc2431c72159c3ff4fd58a8e3f527e6c4e91f993f462778fd0a1b707e486d4ef189da3bc21c0c54307013b4e27d8ed2a3b7151c8ed42ab855600fc09d528d8ace076a945c0311f65098e018809304c54a2601f82a50361213601e838d082a21347e04d79849e35e214cc2990246211a943c2731c294a164a7819115c94a0e57089a722eb06444a54fd794d226540c889389f8709fc1418cfa994f150c7eb41739f86367a022c98902e607741b0835d08ce038410291f50416157c2b3856f0bee17f412c8d5b194e00c45e880450bbd356e14f83a2994f0d74233820b0bee0d84375cce51b32087c633461981aa47f2070c1a5072e119c0988205002e03841ec45e78aae14cc26b817a8953151c18644898bee39a2233c1a50012007404c83d8874706cc0d8855f0012082a1bbd1fd040a05a40be417393120d741cb9283049647f404c80e501c203548fa820b0262159c2b785e70bee4a140b9837704ee0c321bbc041250905ce1cb83031c9a0d84588870f004a155c02082d3000a1bac24e84950a8a14cc39d917502e60e8c27284a908ce19ac347869303ea12241f4854906ee33646ad827f194d0dde2c2861906ed15266af8cdf04fe32aa233d175091610642338d8a8797135c29943c1a1aa1a3a022cfed01aa1a4c3478557008a134426b815702e614cc2f082d9078611fc18182a3096a1522022c55702f614ac2f083c107960f0c23f86eb016a0b3c0d98044a50b4a0c8fe80d524fd4a0e1ae855702fa147c295853102d23c54940c259040949fe49a8991032228da937cc4d18c608dc6214c899a1e365411b8c88a4cf035412c5229807e0e5c09d4f8ba16228444c7819314353d562b08f549dc719747714f098d62275a158cea7056212c2440c13b096d20460de8d1a828b051446544c190223e2c78444bd889614e425e84c10ab23e8444050b580c216f41de507f8a720f6c83f92290e9220dc25e855891b319fc33e8d8a8b9317241de414591de239446c926b028a23a485a88f108ae13cc29d855910723a2c2e788c31076203c0078021003a005c9338807238622ee16a88baa4cf239446c926b028a23a485a88f108ae13cc29d855910723a2c2e782cf118542d622b84f324fe20dc2ac85150a6a141446e926711ea42d41c8926f11a949fe749927911ea49f690d90baa4cf155493352798e023dfa0a2c14511c9499e90d9266a4df13f4881c54506d2003c01084b124de3a9a0a2c1450a7214ec46b88f117bf2f845ef4145916649ac46c81450322228276dc6d922050516459800f0042007400b81450daa1b7436c880711ea0cfc3b787630a623e6c931414591663b6c46a8145117e42ec24284f306d2003c010836b003a005c93c9237208e49f440384d111ea0ca41e785bd1e5d051645983691db6235424284f306d642ec93e88f52206339c196844b0b7a235c1e7814509fa23c480a88dca4fb12141b4836d06d61dbc1a29045200e07541e883cf020616f420d8e810896235a76dcedb11ea114484288391d16061c45b921b11e2173c74080410b9622ea76dc451072213cc0078021003a005c38081871db6224445b88bf065248dc4034edb8db21c0488186410a0a3b6a93dc70106522242881c4f30e02440a93cc7010dfe23d490d88f0a4ef00142f05275837a33f2939c2f5204d22a60ca88a89d9b1b7476650dfa1be234a938c6b11e3d2ece0a48bb2a4df1b1409d526d862e3a1a935c8e511a6064c45948b5832622d2451c18d032a228a877c31321dd49a61a680d504ad23fe0c688fea4cf1c147e9522186964882932c34b1cea055c90f4e1389d2384a931c187116d495692a8cd6a4c314c439d525f832a251a92ec7010c721d328ffc1f723fd4966057925780f2045292acc59042234825f9c51f17e5494e5b78313171948d6297817aa40b151475352038012002c0b551139c663aa277bc03f055606c26fcc1f3222520ae29d92051ded20160c889468f43480c389479b9492292c1b88a4e898f1e841a08a511326064449b43bb8a9a11241c884910a7a0dc43cd882b098e1f9c402881707751e86929834113261e841a08a41068a0d0452c834124aa0c3c6fc8a448f430d741a08a550682495c52b834113260d0492b834509e6495436e830f24b2390c44b880f0de21aa429d86fb1122111c79785bd0faa48d413b804106be052415f87a1149e289434a86970b9607842f88a4919ca3ab492dc5970c6149661a0834514b1495e13b925506820d14187835f0082295427986dd0f423fc44c98a4514b228940a487011d0a3cbc44b85cb0faa292415f81e303c23394617807903691e8627987a11489)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc41b182d306063bd484082c9256601fc435c77106c62c54505407f8e721cd439286250c4219fc33d811102263ae40188cb510d602dc0088091012a020c03f84710a6613641e74b1587822c52959ce3b0362473601a810a962b39745bc8afe85931dc41b182d307820c0c12886570ca2068c16182c9028a4a848e68a0b1cba3e5c58a900aa55b4acc51151cd9c76473408552a18e6a1c9495043c1878210ec4148e6b25590f0695e92b902224aec242800907f2082c32583c0a57b026412583f9255a082a95dd2b90222042c24280830022014c105864b04b14ae64d8820523fa044408580110012121404152b78a8a0c0c3eb86f316ea1cd410f52a988fa10fa881c0d5208e493c02d84d1000a440c92552199436486453f52a18d4e3cda520cf3f1df9282e95492a114820c0c505832f21814aa6954830314e14ad60498130a567061c4d652b1a2222c92957c0db07b1462691b805b01aa46221fac45f06e20fd2956c6930d1e121486a520386061bcc26584950e4640849018532a5530d745884a4186ba29041818fd7246e3b5a520d2a106064aa41bb8a41255707fc1968d20a5530c0c90d8a70863700c4945831aa54f1b647ed52a5840a47f48e4c09d02f13f6e38081ff065a47247ed52a186062972379c5451be21bcc902529d8a8a12da8e6c03503d206c28aacc45043232aa790c207040a157c7dd4dd18de63a9a624cce51a5e0844633421f9e42312410f8dd0989331241098c4e9cbb455466b41238016048c72e51b5866e29128ccc019001602c28aacd75042634827b5c0091ed53d862af85611ec2082a884c5911c7943de365820aa187166c7e340b981720812845c32d065e2822820c32f1af53f3e01a81b0969b09bc136856f0032082a5a3c5170a461cea5a2c2131955177e2c885de968348e46bc817e8e171c2c34e8768967711bc4114aff95fe3f3a59ccb4516722cec1948b40968b2d141968325168d2d165a28333169940063b786930d2e1934649410d8a5e147c057847701ae106c01b810c9397061c4e54f3d87ba3cf27fbc6d909e6404428389d09eeb06a4669ccc919a6312410c8f210e6a338c5ba8283027e3242790ccdf1a5208446304eeda1e2081a775cdef1ce5399e04c80e89c7f269423189a69c1b2a7c5608193133d376e2ae90c2845b078c11685b9804e16e2134c2690d4d271e0c389c69b8b151c20d49fd8b2e38f24fcc9f90e8a13a427789fc9b73090c0854c318a5a14748454c1f9866307c1718c308c131c2c3868ea30c11129627784a49b530c945844da59b8a4a0a6bbc6b320e134ce0d181a504a52fc6385870d1d3e18223e9d1b50fa5223e2318e0d207d1b2e0048f748187030c36589988df31acc8ab85ce8d971b2c69986f9018626943e5c997240e26a2365c6cb018614c419f8f9b131e1f2c4d3876f1aee264c1958d7a8f97030c4d286cb0df234cc4d486b30b9e222440791550e2f0b4c4c846f981862652365ce3f0a6234cc5448a5f15521c5c5524599830e28320ebc1911279030e061859914d1030e2cc8d330e1614743e580c315c62a4c35982f70d96075c1378a7f04ba36947d246cb8d9616640618ae3152634cc29886f9111e3e6c53f488f85ee13ec0a4825d0dba0c947fb85091dd91b2e38587050d96164c2c68d330b321f2c0618ae309f61acc52881d714fe2fc4570888f1e8d2fc63b7904081871f2c2cc8d3315c6286c54981471dd629fc0618ae105a628dc2e386b30dde223e4398e8b22f11eae0c1894881872a4c0b1876f1aee4734528865306562b3406181710f563ba48e248659bb60d846dc47cb8b3238fc55245999a6638fc298859915522a2452f8717a40e29d47cd8f8a8b33166402581d71dae16666d484f51a661c2c38285310a5a147438b81870f963c841a2919902f60e5c44786cb21ee16642c6859309a2138c0aa8e6702761f5c432842107522fc43b78fef03b607ec16c4bf18d6640045398a9517e22a32800d2070b9e2a0453c8a771112118c37b4f21941a481c50747cb9a661acc29d870d0e0a14c42968f9b141e173c4468889107e203c2ac86ef088e1f2c50e85c51bca284c7908a148f971c1418691088e2f1c5c2988f9b20e11c5e6998a9705ee36a429d870b0e0a14c437c851d1506061c50f834523321aa40bd84d11cce049c80087cb11121c5a8ccc5310a3a05ec1cb84d116e936961a28da506c20e5c8038b749b533e942988da9030e3e6c5054da99a6614c46d48187253936a627a85310df20bdc25281871f362862699c705135636a4699509f830e28826d4cae50e0a14c40c38f9b144134ce950870515322a1412e89ab0e1609bc84f8e3f155614c45728187144234cc3aa876f15d64a140be904d01ae295c56983250c7a36a27e4d199254934ce38292a1153226ac5428ae5030e288412e870b04de427c71f8aab0e1a14c494281d5209a3f246998a56a13f1c144d58e3f15560d1484f52a58d1e4a8e2c7858d1d4d3c867908f691d594a863828a6ea53f290c12e8a449c7f14c471f8f9b06ae3e2a94ecf9b141d368e16f8da2a537342411b8d6c9f6f3edc317529983c635a294bc15701aa060217ec49b05f94a36008928ca52b091c8fe43878b1e0e1a71cc1b500120fe224bc1a50932125c2fb85970af51d462f885930e4e18aa127c24f0ea12d260f48b488ea3) (ReplayFast.packedGroup 6 0x43c44d68afd1c350e1e4cc8013132e282c12e8303169a21744cf847d13420f6c242899d072216f4223877113460e1c260806d06e20a2c3748ce892bf027c42e886b078212144ce84f1088e004c4cb8eed135a1b7c4cf853924f62662435c85d0ee21a4c12581110226054e049815290bb1dc4241862513121a4c4148ed88d4f10f41258657225e10fa1e0c3c10ee20d8c04f86a70d26092c1248fd902211a9e3b884850d4e024c105855f0ace1c242fe87410d1e151493b46a78ee21cf483d82a71cc607d46fc868f0496042a04fc6250c3639ac1058099013e044424286a7000a0b542a283790e42192a1e0c85d078239ac1fc868910b3026408843c186ba1dc41e087710d061214241835d1622282c4c4801306061c8c39b8fa50c960814881885890bb0d740d2877110ba1cd439186830d1e11f42fe900f0ca221ac0a28efd000921763b8835d078321741e0486b8bfa092c414820b00124aea42ec35d1622282c0098771000a1514761881d040e413442cc859030e4ab475f8a0e90b329cc543904114191ba61ae89890606004c3b88f21074607d488180051f5a15149018ec321ee46ea353c20b1cd6004400480990106042a341c693049620a4088464f834a08e4807464b8012027436584711c5118369568ae68bc344648f687408b1b1a4c2d4869689bb151438386bb0e7d10e6684820f19f90f861b592a902890f368348d7086f31b2c00c80090a8a2dd494e84fd1f810b2675c8cb484f313fc42c42398cae05144d74233803626da0f0d2b122222c241968b3683a3303462681e318bd03465f28bbf042a2f72009c01306ba03420b7c019001602da0a9c031016d03463b882d300260b1416082cf02a60cec19e92b901a205bc8138f9703a208cc939827903c22d8a119cb532032078410e8d2883a308cc7cb902724e609e40f081d082df4ae43b8816f16f22bd411c8b4b05ea340211cc239030e34f44de42399a7a2be20f0cc7d199208ac66341d193962c120b7d2b903a208cc5a9901916ee341467e8c811a3e078411b90630cf634aa0a9c01302a64a5419e835d05820b4c0b74233939e44144e38b0083a326ec5a1818715ed05be3b8816f0c4a40a475c8cbb1cad05be3b88e5724e6402a0acc13f237e29020a9c77101a1041e7448ec103661a3c4bf855d0abe19a2068c35d059e0b4c731407f892a465a009c77106c60c0c16983c1002601fc34786931d820344082821e81a31dc416983630606004c03f868f1d820f0477a908104ae21aa03fc0130ee20d8c16983c106063bd439c87350e4a1894744807f2102095c50580d1020e2bfc0d4816f18f9041e3b88363141649545f38107211e06a45ea41078ee2054a068c77106c6282c12b80d124aa257c08381539bde02dc005803102d6044c23e8f10820f2f6c60282331785034657f81a919c208e463e407f8ee20d8c392873500260b4c1e0815300fe032c06c80d104a605140d181d102b23cda03fc77106c60b4c1818e89078218940a98f6324aa282c39a87390e1e041c3448115009e020c83c807f079a06a490283e1072e48b406481450046069c66941078ee20d8c505815305a60c0c74487250e72004c1e0870f0d2a11f40828107028a495403f8bd103460b0c02b86fd01d600647128f7482a71dc41698013078210e40a981d10b5e1a54082836305a60c0c744870f141649545bc807e82a710e4005877106c60b4c1818e890e6a1ce400983c104a60b24268815716ea054c8388a0b03520de221cc00f001a1dc41b187250e6a3cdc37186a70586004c3b8836305a60f0412983031d12054c5bc8a0a82a70b4c3878d7b00ff3d1451540138ee20d8c181807f0026195c32880cb01a205140a987350e4a189433f8439237e3ae479b81150066056221cc60d0ee20d8c16980130ca201fc0658657028a054c1818e890c4a45b433f86210e4a1cd439c80d114160e241f081a9211e10e40ac88b91e6d05662bb86e302b2008a21cc00d00163cdc0b584991e950f861bc9070871332d4757929d022a13f41c4437984d61ad467d41538026195c306877106c6282c03f80bb05a60f0418181531f5a1a5c8af8105043e37c47ff8ef720e24a7413586b51a5a455409689a5133e26444d08f27133909ae4d18a19030e2b5a0a9c0130c1a1dc41b18a0b00fe0b4c1e083031d8241c40a987370a8a0f2435a8ce5035228d20a9d07105a60c0c760821f0d06195c0a280cb0ca2192c505877102a614b4391870707921ad41358eb9016e002c7268f9705020a0c64c426b883248741bc88db07c1054e08186830cae051406586510c9635e439d91230b1a178421c80af09ba007c0a98e51135e09ac16644dd8b4204ec2bb884f0d9d10e68b680b7001600f40b58471087213641e840138c1a01fc3b882d306c60c0c77a801308fa033426e886b1d821a5a26ec64f0aa61ce439a87250c4a18847e984dd02d610e426a82fd2542135c8d544dd803e2174371815984d61a9a009cef50ee20b4c30686e900fe35e41b183030cd215742d481b31f5a21ac39c872502b20b24009801901d5056626b84dd02b210e404b80ea8dd31dc41b183030abe186c0d9886a8c1b1dc4169807f1af20d8c1e083031dea155c1cb8e9b1d32055c91b922d0a56051416486690ae64a1c76180c10dfa0b3426792b6859315a4374860c80ff)) (q (ReplayFast.packedGroup 6 0x2b2c3248ab28d87268c53e826b0fc620143b783450d860ddc81a8a4e8fc729f45bb8add15b6236c46e8adf217a09940c88897128e203c3ea8005146a21147d38a4f0fc62aca5bbc9a316eb004c4024b538efa39d25a5c6df1fb52d0e28e852d08351f8e1a08af48d87120c64d8145249e1bf406a8952867f1b9c19f876f0ec60b3c0614603a31a1f8c8e244d5a33e1af436187050aaa2f7c31285471e623bec74f84d51dba38141ef86030a6605a4102497781ae25da59bc2d514692c5644b880f2386001451a4b098c3a33c2580c2131b312bfe1e683530dd12bf6222814495f311fc8a7442f88ae10ba13cc52b04f12bde0568f2495eb161c37e4a4183262a8a443c0e5110e43d24e8c655069a1d92256c4531c3e12b24e7cf87010526be19e86fc8b9338c4158458d865e4972256c4f900d2172209dc1a703420a1200ac0d708fa254c23e80d707c2163435d8015027606940d089af034e12b24d7c67d0c9d254e0898031022123ee1f08551022521761d583dd12fd210632986ba802b00541824807832622ba00ac0d707c211f408981110062163435d865300291aee06b847d088221042978d108b1b035c011890721220eaa00ad22d08fa035c0888113006200544608807115e23cc75f88c8895b068465d88c0871305bc73c42838872077c11642318dba3a020f0d0671add074673586e882b332441448ce2820f471c703409f9a4a336c1078d6680db06a464c8fc319d900b65e28bd305062f5a009c09f005a01b4083821f0c4a186c7348a0b0606004c3b881591d4a07440f0823104223392118cce5050231920f0cce5050234b20e8cf491a39056604f8303005a01b4083821f0c4a186c7348159000a0de424a835d1eca1c9439c86211416004c3b88eaf253a0e2426584d11f8211f433f800b1e2209b40b5904703a23d2425641d183a208c494f41d185020a0c648410782b2027c181810703a2189439c82c9000907463b88013013e0c0c08381d102b2282c016806d07923e5c14082831922001475c803909063c4c09d858d18622172083c09f17c20564505802d060601b400987710d521cd48fc81071f2e00141ae86c10d762c4472e895309063eb4057884f0d2607e40f78635022607844e7865701aa41c447d92ad09e63fdc4e88701121d23ee89588fa83c31bf44d781e092a701b4016809f0e6a282c181801323f23e5c083835d1cba2c440ac80050d761b0424a87370e462f843b88f65046605bc90884b1099637bc4a981050d2e1a4c0f789af139f339413f8c9d16aa40ba4a9d24b02d614cc86781e183c22c0c956485d97c2007c0b78f3f1e2507460e8826e895b332c69a828b193d074613687070032002c78980b682b3027c181801305b1041e04f87370e462f841818771027e3ae42568c07090610642c683df02b100b604f830300da004c3b88df10c66217401682ad1d8206c474492b31dee00d43478d7906ba2c440838227141607446968d1d050632720e8d155139e29046068c4d18b6317c0e88952948331e41418c68939f08646af82831b2d00b604f8303000a1dc40fa8fad1482079c0f981dd10ba37c4036866b01da273c0164a418a8a186c80e8e69025d00b662790d7005a34a46938c1d19fa16141da8386939f027c1ae800503ce07d442e8303002618cc6f881a10ee2273c94e87350b361aec34782391482313462a8b5518b1290610c8d751a1e2d546af49cf90ba027c3b889fd18ce08646cc485d813e0c0c6f887711c763f1c86185911f5a3ae44af409f8ee2027c42e803b138e3fc44e5c2d50369271e80e90210e7926ee5e582d5024125fe0038011016d0e1e02485a320a508b6612820f1839027e0369029013e25fc2cd89bb037200d4007822d03420e1c3b8861b022a00140f3867f09ba1bcc2bd89bd899a133c2dd49bb85aa08b24bfc22d12fe26de16a8df092ff1dc439e897f054a44d24bfc22d12bf4a7400243e186da0f82116c7711cc63fc40da8035045a0a9c39e867f022909366938c5f042a35a2116c7711cc63fc40da8035000e08b41b1824d021508b63b883871cc63fc40da80351c561dc403680ed1a5e319c11682151ac908b610a8c251ada34246b483b504590e1e1c3885d2152180408a486b8472094a42ec06d0ee21ba66b8901f19c910f61b5836d087a05121c3c06d0d120e1c300864fa04e193c66f82171991193e813821d21c518060fa87c6870f1a2404fd29300db027c3b8806d06063fc416a873d0d7a4ae495e864f0d261a3c24290d5070d01b60098fa50a8a004c3b8806d0bc2180416c86830dd24a54124809f1f6a042a374c77100da0d8a341c0931cd6192e8fa87408c031dc403686c5013e1cf2260d12b163e2c941948b3687830bd4549406d8782186400983031dae0d74588806d09810f061ae83031312151442e80130ee20f0439a87230d761b04341864f05b21214347864b03de4a021e0c35d16221dc42a2806d00263b0c40e8207041641341e0804109832a4c90c8ae687830024049809925750e1e105843b002200241b18111021609242428fb5010501b61e0885d0ee2267c4af87090c3617f4435868f090a11f42de899d13420e1c39e87410d52151403689a2870f0f044af861b10d612144ce84f1088e1dc42fe868f0c021c2442e899f0a72004c4cb830313320e1c2a2864b040a) (ReplayFast.packedGroup 6 0x155c40c45a59d3a06021c0c00505aa0e020e1c5a50385386601d8043084105360a68e18959f2b3c2288ae095fb0dac57e4fc183e62f2a418c1d107991e5e2cb80ab806a3f02044c027011247c43cb80aa8ff307d42f1419b833620c43fc4fc183e606d27dac09907f13eb68378de49f3719fc7cf459f8cda167a7cac5951f2913ae2fb86e880cb24d44c88065145d0eee27583ba9f0f07fc4c94f7f948e07fc5444be1869a19545f04f758062449a7a2d1c115592e9e5d390ad15360c745394ba795122ab41948a7486332e9c18c8a450622290a5d3ca89148e0c9453a4b9f9e8a2e7c189832115352e7e522831714b12e669098dce86330c4c18c8a72971b3d2c31c863b14992e0e5cc8b9f08be2e9a5b7cb8d17060c945b749eb80d225f2495c92b00ce27aa7b6d18113513d6e1b88a8a9e972bb452c863d15a93d2613985329e8b291c544832d15593cc68588a1a9e5b2aa43588aa29e4f1ac48754f118a8247725dcc9930c7626b2437d12f10dd2ebe7888bb90c262eba792c5610ade18aa78dc46707f12d166488b4519393c4e3a191f50c9d3c46308861717553bf620e841b0a5e33a277dc6fb09493bde505830c9407158491f49f5866609924f8c9f51406185c4f849f58c22184c4fa4ee3a1720942770cd090452347a6d3c6710925137626e826f1b4d32b61a0903d01ca32b25fbc03d083125e60ab834b0dce42aa4b6c0c322c1259690585328f771b647f38ee12385190e0a280d707c22fda259c96512d9070e0e187bb0c85006e00d8978885f02d42a18f5a837f12cc718414f837e053a15fc639085d053e0a782be9db304e42a191b69d8b072c4354ebd85a22d0205ec45b0b8a02f24e2c06500ce271274fc44b20fd383e74f81b0920b10f44824581815a383a1bac58106e9016e1a0805a9d4314fc7504eb789da40523fcc1e30ff1214e009885284730dac11c4eb382064a2a3a8c67d0ea12a8e1358aa28137148404d4eab854a48a270cc3271c313a961878f4487c70f741f14ea38a6e3f3274fc29f20b539e629f8eb6972709dc5c9405ba46e016a665cccb24a521a62cd886883a7068c0e9490b834a242a728c55322dd0ba618882e89c5b393c1eb42af909e0abc756496586220c644b24e29869a129a713c0d519d648ca712d2a30bb9016602c817e9c1f120c7164d3587b634d211cc5630aea08e2704c65524d1381e75d87688f931dac3e4460986d60db457e44a78c12129a702c635037608ea69ec14508fa10f269ac4491ed9344631e917086ff0dfc25a471b88ae362a00ac71b002934163209099175112f632084bd231533c621f814486fb0df425a46758c1e19d2675c1a3034a0942674ce330c55334e26881788b4305142d04b81a42a00525aeccd317020c4c5ae4cd386320c445b2423984720db47f0814499970c8418b8b629977042c70780770aa23a7490a45b78a8e3aaa02ec4e50b6e01721a3c34719d52726190831d1391327e3298e089903151c382905f0e821cfc30f91471c0d31f60ff8d1e98f3488c1044c69869a31941cb8145255d31961a68ee301ca138c0bf4c318e5e1df257ac6e706961d9e3b38af50ed130166428eb31a3d2fc694d8c8497cf0d3412c4be18ece1d94271921e97bf0d3412b4bdd89ae37ba5ebc66704964722331c5690cc52f5632e81451d4525b64b6831312c52f4e28f81788cc715bc3314bc58dfe0baa5e1c0d723a92efe06b887e973b035c0bf4b758c7a3a5233ac4630ce923b6329847d01ae23b259bc0cf00bd2bd6382877c95bb055c94b80d521963e04425450b8a9a1b742e284531d9e0e444388bb31026142a533c4fb00ca3b1205ec391017923762e38f1a910f459408948058dbe491a361c0c31c4d09ae5488ad711ba09ac4d18b7515b909ae56b88dd13f21b0c55f8add15b62b646f288371d2609ac4028adf14321c0436c8e851ee62d847bf8f7714fa0c3c5278acb0c6a2bd40ab888684d7486c13548dd93f21b0c55f8ad711ba2a4456d8b3714ce0bdc359888f1ea62b643b78ade966f2a444d18ad70d862afc4fc82cf14fa061c50c8b9d15b61b743618abf0a822b642318e810b8e2cda57ac6c3157e48b491b8acb149e0cb488d48dd95ae27e44d18a9115b62bd453382f70d66481c81b8f5304d629f436a88dd15bd2bd63618abf15ea2b641678a7d030e28645ced031157e220c4468e93107e3a1488b819115be2b2c420894695eb1b0c55f8de51076203c1678a7d23862cda520c6711ad123760ab8ebc91b72fc477d480595be43fc56d46c387d22b5c55f86c315211f8e3f990968d87268c1358a410fc629f440286c315b2236c46e921b068a2b7429d8adb0dba06444a38ded15ea3a04234845715662b2c58acf8121f92bd646d88dd0b8a2bd455947e38fc609ac3618ad9100a3bd456e88db11ba055c58a8ded1f36411c840922d1f02293c05d8acb173a2acc31e83911fd6420a58ac9470322268a402c9a3100a2c54520826b02ae2b7c38086c315b2236c46e833d208e420491686fd02f6293c05d8acb1f020cb422b8f2d15652c5627a8adf0d862b6453e819315462b6c58a8e8496ef3fec44e87f3062e425a3f1caa30326268a361c9a31482268c36181871432055c3f18adf0dce1dbc75e47e38d862ddc56e89a3030e286429d8adb0db2201419e88db11ba48dc9168af5149e))) (q (q (ReplayFast.packedGroup 6 0x24fa411c7e11a5d2046611815d19411f8680792a509c6402a36ac53b23ce115c4114087810e0c2a253c53b1676479a173c98104d5075635486b11db209aa043c6d5010e28844d5834515324a148228a5706ee07fc83f82cf1509021e36a82ed03aa26944d4898f133213cc17389a70ede0d144cc8087211a264c7f59035132d0b9e29d91e7111e22344cf883f0ab23b2c2378457133a249411ecec91341075636a823d0ede0b9c47588ef143e2a5c571834511b615740c88087211a07541bb894d14aa2a0c06781ff03b60b5493a8a3a85cf08f43b786d505ce1f8416784a714e6283c1a280871f92291416a82a304d628ac0e986b11021129e1678bd90ede0bb4253894b068a3f241bb82d505460a4413581d30d62346c6aa886516aa36ba4a5c2cf141228343f2c32521811f863b78191127a24cc1a28087211a0ddc49b903512750b9e11e876f0daa2a4c50d8345010e4234528837714fe07fc83f423d8daa0bb411e8a93141e2a5c46488cb152a14ec3088191127a37b47a68a8b05ce1aa4358826b0b8704e41bfc4fd06fd0b9e27a8715111a20fc6f28587151908f636a82ed047a23ac4778ae9143e2b8c8f384f50a762234447883f158a06442ac8ecb129a115c55c8ded162a2b4211ec6ff0daa155417684fb0fc214ec0c8823d05ce239c4748a1d1bda0d148228a5306ee07fc5ed85c304d604e43f28719111a20fc2ac8447129618bc1b08d52929704e42a180af0d8e0e0c77e47e58c0a185c5618543015e329c1c1842109a248d22e1c53b09f61ac48a4888d107e209c6e385590942111c1d88ab700f23c9a173c191047a14ec27d82770e8e0bb430891e7111e2234445883f0f7e1564765844708ae1f94173826b06720d141bb85c303fe08940518d290c5e044415780d71561170e5248a4a8673409c50a42e789f614ec8f3888d107e156444587bf1112203c41386110dfe0bb435882e7067212847d7812b03fe371c11185c303323f146fa47e5a08a28548d78a16867314ec27d835705da37dc35882e7094204ac6e385c31bea43043fb87e5067108f629d84fb05da252c49991e7111e220c446888912861f0441f880f0ab23b2c22b8941128a0abc6328e0b239e09ac49b80bb0c6a37dc0ff823d127606ec4bc47e191c2239450d83450fc237b40049045040a39e23f0c34515c2184437f87e106ee39e652881ff20fe0b3c53f47e192920d1457088e511c240bc6328acd08b61f8456b813909160d846c547e185da371c73c85c714fe0b4451b46d585da420c4d289a9116626ac4cc853b02c61bfc85589a70ede04a425389930656471488087e10fb6267c41f88830906260438c826b0c0a0abc349899d0ca642144d044a78ede0d0c7f784a70da942ae0b184f30a76479c4478883111a267c09487db107e156422b89a1235e264c84cc32b23894246157826aa107420c0c38a92a107061c8418a5106564302841c18706c20d0c167908314fd1b5636a888504d5423e06b8bbf09c205fa841c3271af541fe1928d20a08b0b5402d44a78caa0d0c69984a6a00f08bc6974fc9a08a401c8c944a78ede19547f683431fde129c28e8fc886fb13f41be46c78a861b1a406c835008914f61b8853d101941e639a8d989fd7403c7f55069a0d20194033899ca0d3018c03250678df61c0454c480d87222032442c6b10a7e3fa444284c49e8b3d145535053a0a62aa2596c6110c2e2cb282dc70105d5414e5568de3154541062e28a7696ef2ddc4cc503d86c21dd2782c4f71e0940de57b841c9ecf0e3c2154f278a7e26046e3888d0b7a209c7b383d29b8f3c9c4c040f181e2371a583c32f065a2c1a400c55f100127862a6916a93bf278415789dea05f0e5c9575027855e284a7a8c6dd1ea1292652782af1491407e4bc815706963af27c7c9391f1e251a80cc63908b62f02788c60f1e21310e19a901693db268c936899893cf03f462149e393d2279c74389e2930314fc8a4492f925e018c03389ec925f2604034892e96a327145a84de38a7e1ac42768de2972f30d45cb4bab8aba2eaa7e4c4cf1f912ed60bf8188829b1b7c380814c9757159c318437580520dd25d2c103242d2e6e5cd8ba5175611245da4e97806a04526e1d19902d536f65bd8284986f496474b899a972f370c61b83b51b792e0e5cb8b82a02b07cc08a4fd39fa6315a806c625200b004c05a4cf186d60db46784d378b1634da7e9cc8501e6359a4e7c033139d3b960498ee49d2f06449474e35984a315c07e8d669a6f3b7471a4cef803637f405a4c6b9d2e224a108ccef1a6e08446354dbf9b7e34227e6c3430ec92eee66a8c2503ca35a20e2c1c518492e561968b948bd3001c5dd41c3846e17a40e14fab812637a271ad0e50ec103d607a8c24838b3f346b340f581ea3212041c7051e15015671a81c480a3020c02880549f1b147c8024dbf9fa6335267fc1b30362157c8064c8d8a3a3e32641c51f1f5526ce1a68188891b123487c848e925b24b40c589b295fb15d41b68bd515f930e602b8e66986b30e46df83b7186931fe63f8c8c98730ec41d98c3898ff33fc63f8229190533fe11a822f19fd32366468d15045634da805d1ed0ec13fae8f68764947b28f47f58a569fe3127c1354feb837a2a127f3caab1fc3064c4d54fd383be30927e6c0f719093f0e008800901053cb67968aaa9033) (ReplayFast.packedGroup 6 0x1f424088108b1b0f7423b917b07562bda083cc070a8a3b0c08343cb8e0a155c4c487e1254a081404e87310795093e071808706063e2c3a3835106ee2e7c5448a4714ea40d4397829f1cb9038e04383031f16055c0718aad24720d2c4bc824f02fd060e04383031335038e043830310ca3e2c0ab8a8905da1d1c3808b9f148e3dfc55486d91fb605840bc80bb01ae05c4550408781c62b94043818301c62bca0c1c18301c63f820c1c0e31556060c0718aab01c62a644ef8a568307038c55c90451632038e04380e315ce0c2c071818316aa038c5498ae3134a238447289df14a2131c1678a7f1ffa3a1444a8e8b20622b040ea902e8307060c0718a93059e4304194832f163d060e82280e305da2b8c4d28a9314a21b647ed81611d36060a1c7c485028e4612071c38f01c62b421c7c38f010e038c54d438f871e0d5c185438f81c62a240718929071e038c29d8087208a190c54b8a450db21634539833321810ce619c8a2a8b1b232419e922d135e3a6454792310c922a2a1c7c0e305da0e3c5c28de317110e3e071826b05da378c54b433984ee0102071c33901c6021c956433986160ce40718087208a0cee4d6819112a10ce6185833901c6021c52c87e5150d0ce6167830a81c7038c18542e7862e2c1a0b8c6411e0e2ea20a3c48524ad038e37f853b028e0bb416780e305ce13d40c38a0d1d0a225444d89331d1620fc8188a150672326c50b817104d6260450f4339941a3a1444b87d51412211416a8d9a85cf1bfc29d82ed131e265c0b18ee7169604a444a889b13263a2c41f9031133e326c4d09085133a0abc17389a881c70b3c0a380e3067241140c883411276227c4a688a11d0a40bc7fe889503aa3a2c81889428673051c16780e303070d8413b829f00820d740e983772556290c52a8a25065227dc69c8d1681c714ec4cb8e85112a226c745883f2062267c0c1904501c624944d08459210a1454848899c8307265c74288951d1640c44cf82ed1cfa1aa444d883f116622bc37f853b13262d2c0b089a909e63b6c4c081d5088e09ac1578a21133a268423583dd0f4a406c4924171a10a445c19c41478e922b940a380870e922b9a08cc25f0231051e3a48b1b1e62051c3a48ae0828f1d245498b1b0df6153c3a482ed0fba269450d8ae3028e0cec19781630db213ec87f81831106225c44d89491e2246344c087ad1582140c1358171055e200c05d8ab5071e0e4443f8acc8677286c0b1832f028e0bb43d487db1d26416c742858d0e9a060c0fe8a7f0c6a252419d8257017603640b88b308fbb286c52888750fba308a58dc74915262c6c3a48aa5134a2b8437d82ed062e2b8c27d8e871ff6414456b8895156a3a2c1578f1115812c6e3a48ae10e922a4c3a482ed0c222d6457188e111ca25245ab84c714a22c6c817903f0e2a07545604b59a08a277c5284b578c222d8431d81ff065a225444c87bd0f86218c112823f01e62f0258dc88311163a4c4318e85203229fc6798acc8e931d247f387491572021c3a48af3153226ac94289df208a295a58cd2851355277e19690c09123111c448474993be1d244d389e583262a9a3a4c9df152a277c941874913c648dc0ab92a514a60cf44f2832d1a86021c81e4ac5958a24da502d237245a29324efc74913be2a0c1678a8893bf279450282ed0df60c5c0c9853b13521b64279907d111e277a502c749059e2812562c0e5128928164cd808713ca1bec3a4853b05da13d444790531f1606445548a9f127e1b641579237153a2e7c83e49e5810e2bb404389dd010e2a6c3a48087155a4ab40ab833d135a13d40c8817f12a2035c36a8ad48e931d244f28a0514e61bec1768e8f063a3d02541c193133128160438a9b13cb1d246fa8749010e27744f289ed8326265a4f2c3170a761bfc0c986df1d0a41f444a8e8b1a1a277e1ab82ed1352267470682af13d927760c989ac9253075c4cc474992522a540438748925324a404392ad13ba277c4f1cac5134d277e27986ff0a760bb444789e50daa479c441888d1d2620fc87f8f771d962c6c58e8635239e2c624eeca831d0a225474591e715d124a60438929152a1d2629d82ed13be277437d8a970db213cc30891dd110622344448e93107e203c3a485590ce21bd24efca9b152e29cc37d84f50a760bb436f861123ba220c44688891d2620fc40787491b4e1562494ce0b010e277c5408a7505aa2a1c4f18a8309e6129c49449e38dfe0bb402d8a830db213cc44791e70daa220c7498b610e922d645ab86351785277e705808713be0b544d389e313cb3a1444a8e8b23cd278e50284f31d79277e5538e0b0dfe021c29d82ed155a0ca436f8e8520fa2254745903f010e0bb44f289df13c5382e0438e0b09ea389c5408a8723ce22245148a83101e3cea713c4f51c4e39e402d8ebd0fca294a75ed1e711062224749880f1d0a2bc48e18a3e9cf34a0c27a91e7094e220c7fc89509c4f2a9c5568aa9145a171c4fb4e0b85aa0c2a6fbc191127d141e284850721dd37d60c989a69b8f064c4d44d539956360424f8d96909706947f2884a96ab2d544d24d1b8eba05f2650c51f09a2389a611c16321312d563d58a1a967704a458ac98f126706444994ad19332061c5074ac5830e287255cd09f1355292623485c51d01288688b9085133e3ab44ce494b82ae3af44bc4865986e)) (q (ReplayFast.packedGroup 6 0xcdc4ab45b9935206444a640e3932e264c4d489a70666038a2cfc6d91da5163636c86fb0d621e82132c84506661f641324583908a0ccc3ea88971c8514f622b846f128904a629e81290f56269229ecb151435144e29e84f3030e144a29ecae714fe269457284fb1885144e4d68997188626aa288cd77157106fe14d81bf096914260a280d90a11143e3b786c28197032c088450d8a8e46b2284c56315f90a46148877d1ae1141e717908e8a07035c9224501a0de3d0a27cc341205d13be298851f21a23ffc74483610e8513563368d88895301fc060446d9c063932224c6e90d060f3200ac47d089213840a880148893035c5fa8b808873151c5df84d31e01109e1a09047194241321f8c1cb048a381a1e5c0911b850eee3b58c6a811303bc044438799e2241a0b2ccf112d104660b28118870b112429e434997062e6a186c0ed186d0c260438ef6860f15f42cf430590ba17a2054c34b01510c0e1218c3885d7040c7ba42e5810e3c0a15dc08709510ae60438e4c8567021c18342af810e3b52151c08705650a86043830c853f021c1824291810e0c2213cc4151f2908e62bc823881cf021c073426786824622091c019024509861af8eaa84bf021c7ea41e383c60e1a111c0872565073e2368a66830b10e4663418383c616e206dc0e5028a036a0a7d02907f241ea083c3330f75038e27987ba814b171c2798f2e810f021c07189a506062a9485980a5010e060c79a876b010e038c5498a5103fe060c1e58d2e814b021c07189a50306041c5608a9306062a941768ae10c262b8c27d80a514a20d340a78a7f06221b748d4835b146e1fa43f687d1101e3d448748f9d037616f455a928f01aa01f412881fb20ee35d20a7c183069a252a054c15716810296043830301c62a9457184fb15c2041c56086131526238c46f82ed04ee0c4c0ff835b0fd21fac3f687c10fa21f6c3de880f05ca089411180a50152061453f86dd2352053c249825f0f62160a0c2c08701c62a4c0ff8303154a0c4c0c1870512f238147c44107810e038c18188e1020e060c382876b09aa27448d381888307021c0718a9306062a941768ae7062e060c5714107820e021c18180e3251d041e04383031f16021c07189a506062a945708a9305da2b8c27d810714fe0c4436e91a9212e28dc3f487ed0fa2203c7a88f9d21d20a7c0dd8ab50b7a276a083c107030a0d348d780e311c2239456e81ce830b038c0438ae706064a3c043830301c62a945498107134a061450d8e7f246e29fa083c0870606038c94780e3020e2b8211dc547131244641304107810e038c4d282ed06062a945498a5104ce2b9c38281ff0626151c47088e51f160f2c80f8bdb14fe05240868acd0c7a0a4455a8481055e2b5c24884ef04f20b9484b87e90476352c0838d3e847715343e0823b047e0ae42134279810e038c1768303154a09e4549429181c6021c1818a51159a18f42a68aa502922a4c0ff831305da13e4229839105220b9415182eb0a1e144c15042a38a9a143428882a18856205440d88030f8a0ae411d4291810e038c1768303154a2a4c528827986263ba43f5835a821b0f7423b83ab1e0205a40b3810d0045099e1899248839f0d342aa86e7068e055c4bc81cf04f10986103820513620274210855f001201fc1c5424f89d213d44d1420383fe29520e7c0870e0a454c32e81450dce1d8c3958267072e055c4bc82a123560d240e78f99070a4a72071c0e3010e0c0c7c540e3810e038c1278f350406064c0ca82ed124a26644d69237062e1c044cb8f411d1d093e1018193032a155c071808706060bb44928999134e22bc06a9237132e0c4412789ad0e0a31a41a689a902fe05f427984d709c6147c8d490c50ece26446188f15035a3972127c20303262ddc4d44203810e0c0c432808701c6035491b824f1e6a021c1818a75155a1b7c5448701174e038c46688d10e1e0bb413b899b09ea05245548f731ffa3cbc44a8897113615fc77487d5107e47bc15d85a304c2080c2ac8291088e2a7428082da8407142429b905b04061ae2148c99b09ea1564842845d1542326c706424f810e0c0c55380870606038c91b8a7501aa2a24467899b09ea2aa436e824f153a0a445568c6918ca0d3403c8aa102fe05f422b851f1f0248c454f92090c2637941ed8e81107216f43f383f107510a464cd84f513ee3a142e3889b145a20fc2808de509023832127c6dd029213d47ce85c508d221c44fb8e81155a140c6328edf154108f6380889083073d047fd41078eba3532071c08706060bb47c580e3032649644cc8993115e0c4c4d484f3020e265c1ad87e90fda1fc43ed8e93101e20fc2838ffb1e5615644d6818310a61dac26a89a1222e267a0c1cf8b134e38fc7b68457047a3832083c087135226644c983131f0e0bb40ab92a5020e47dc4d687010db23f6c0b081790176035c0b889a0820f055c4cc8313134e041c4d6834b1a41041e38083130c762d8444a88991dd21f0c877823f02c23ef2071c08706062194071824f03062ab446988cf155229d438281490dba1634429876b09aa2a8454f829105460b6c7b28a9d0776041c551458d810e0c0c7c580e3049e060c55683cb1efe291c4118087060627945548a75151221947c58c310e623ccc14882db105e16347b88a9e8b1b233c469858d1542115c31e850b153a) (ReplayFast.packedGroup 6 0x1f2e61683b51b011f1631887aa8f7f13c46f047bb843a33923d6c8a111d244cc46b47ab801e158c949886d043d1e965c88c668e2f477c20d84750c551b0e6b88d2f042e3662191c3df1c66106218fc31f160a2d941918b5e863f1b0c18f8b8a8d872c9c1908b228c771acc42a44a18db238444398fe8874f111c35884911de612840ad83a71e9d180e36c92011075173e29d90fa8b7347643bb44ef95c2184c56044d585ea0bec54442bfa3f636720b8c1711b0a36343378d8e82e305c433986711b2905c626a8d86814b085464e849f1a45005600a82cf05a6029453789ab15de2a6417a8171067a055c9428e9b02fe0e5c916923702c214c43d68a57254e2bca0b8c0151572029677a82d3059e029419e815702f605fc27780bb0b9e16e491b8171147228ac51f81bd144905c6169833d02ae05fc2dc923702e20b4c19e815702fe16e491b922d0cca186405d82cf0c060afc5388a591e9606a40ff8cd0857f48dc19e815702f6058416787cb0db2294c15f8fda8c072bc452a81bd15d116e6494927f00de16e22e7c0130ee23f5c5bc927e857f2a5417a8a6a82e30b4c54d8a97148a2a540eb817101764202052c2d31dea4ab46cd907102522b4436c84f300261c044f180a50f8a206c3dd832f10e221ec749883f24f23ddc6f28a170c6a475c50a41bd8c7607fc5b0832d1e0d05c6916801502e20afc4d0899908ae06f20b8ca2b1d4a28cc38081ff02e10afe91686d9103621c43e582bf151d129e2a284952052193c1ac80ad0e4e1c7c2018965196902964f18d9b014a41c219fcd7f1952127c6c842f784423662112c2151a41080e66b8cc90452331a00ac225002a09ac387833f067a48dc1bb82a1094e0b3c17b889f0d9a1c5c6f187a5040634ea253c2cf067a055c0bd8531072e420491b922d000a1eb219fc4a7067e173a253c2cf0d850cee2d08256844b0cec19f8b3b02ae0cf400a826b09d224a49418e9902f605fc17c86d50c22129c8f3852f111e2b144a6888d1116250c0ff86b10f7e3a8c051822486770b3c38782a106762cec0ab833d002a09ac17b889f0e2e39f44468fd71252209c74c817b1df620ac3f591d10a5e111c232846b08b20dbc4cf899d13421064777867d1ae10cee59d8157067a005413584e90a7624a419d928302f605fc36a84a702c22b1419686028e2f1ac435b8a6c8a1f41ec18dc9b10c9d0056167801483671bec74f401585a6005438782a103623a241d1804b80764a4a00ac2d30366143c387889f0fd2012c19e82a10a760ad418d8015246e42041b183772052193c5d286050d0e220c5dd88890e2e28ec51387ed147d0c6e38782a1063641ec32780b50bd2466404985430262082c7be8383225212da18dc70f0366143c3d5889f0fd2012c1508157067a155c74d83631e3614c4345867d0d0e40a4217809f063602d4266845917761b4c519404b8e1e012c7df489f86020be452e489181322042441d1dd0e2a2bc43598a70910337c4241917f0d2e175c7e346c3a0e24ab43d086c290ff086469747a186021e822b0d07b1ce2193a0d9c2cf05a6173c0ab833d0e1e0a8444086e701520e5c1668e4d0ac23c940d9887e91031c3c150833d2261173e16785ce837f0a740df487f8c9e41ec04989b1041647d432c91528b9f0b4c2e74875825e2202437cdf11ba11f963088f4c8fbb2d444b047bba1161f94507414d94fe286c0a68ae68f631ec43b38a728df33b2c6f28aae81c7038c0c387dc864f1eec54383271445173e3618ad10df2061c50f85cf140d1be64d389a90df2264242ec4f51f0510ce54a84631519099629d86df04ca10cc51c8469145d168606c85a085ef2a6c4d682f714e1208e0c389f2866f47e4763826e86630cdc198481b89f63c32083c5c7020e339c5bf481994b6284a3ecc98b125a061c3ec481587d6300a3d4c7a91531204643782088d0719cc6b4439d9816302424f8bcc80eb01d41ce43378d0625541998336866325bc4ae833112cd1f065438a9b0f8229c23f6c80f0b3d1fae7c789248fd31e94549432b86562c941958b6306622dfa3f2c32f236909161218245244106f619688dc820f06f443b8333020e3c6444b47dd94122874506810714451a0e19a83368b6714a479f85b31031197619790168317062c32e8682831724c40c589fe85ef1bfc17b47d9832225622ccc537202112962cc81871d7e288a17bc2f709491f2e84080bb09e61b642e386f519ce21c415f8a048f8b263c4d484f322750cae3e28b1f06562d6a3e2c3271b511d363a68a3685c3069445e82e11ab11eb6287923b1971012e55c87ad00960bdc3598f532559173e2e786b322ae278a3e0d20715e11c5e38b8a2881cb03943dec2d51321039638b89ab134a26543e5899880df4a0c2e387bd1292269457384fb19ce01bc52880e515991ef62e380bb067613cc38086d919ce1bd44388e93057e3ddc5628191177203944d041d79332075c54947bb865e0ca450647b18ece290c1968a868f5b26b481689948f5725444a6893d248240ac49c47a995e62a145378ebf13551e9654b8a99153629743d0c6b31ea51d9e3b3832506662a6a3b3ca45065229623a6cae715ca29fc528826513491d2639383628e6310fc220839f1ced1b0e025899489db13b478446b99726331a341c98d166919760c3895a8317062c4da433792c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6f613f8cae818310ec0498087037a132c28b80b70fae03020dec2a1001e024c21d89b1131202d40b781bd02d6016c2138004837b021c254416386c200b4375412d80da1c8c150406d805a021c150836100da04b42a2873b0d9647d2096c06d010e04fa036c361005a01b4150835d16220d840b185451d5e1cec26891f51cf604b41698cbd06da13020b1c2a106ba0d84002812d23ea1cec28f81631d36366a0b1c2a106c20d74002812d23ea1cec28f8d9b101a05f2096c4671b3500b6043862f06c21c9439c8735141609bc0b185f720ee46444c483f90c5a11c47b087cf04d63dac00289a5025a06f45e3802d097d058e11e826f0c5e282c4d28163037b06a451b4163810e08f474481bd02c618bc50587350e720d841768c49059209ac4fc812d051e1ad4838423d837a09bc31787350e72021c1ae800505a62c4411e82c9098249520dec26f0c5e01be90d8a0b15c22a4c4d28ae71d7e29fc84080bb15c606f452882d3246e01bc51b426f810e0da413780051d1109be1b4826b010e005431787350e721c941b08ddb04de17dc88c83f90c5a3bb400880991ed616541ae800503b2096432f839d0aa612fa137c36b06d2021c81d801504de18bc5058361016a0e241ae800516220db402d87b119790db6568832719790dae1b08c4886d318bc39c8735047a021c1b0837905920fe4624423d93fa46ea0b1c62f14160d8481d808705da2b04546801504de29e412e823d044e43c45648329219236ac0b184c7142908f65469119047a292a192d0d718a50b8e6a28d4f0f72340a140cca91aba1ff46bf413b8276233c40388e084cb1b9c0d181a70696055c166423d83fe3472109c1a5034240a209dc13b06c204ec11e8a0b034a06841328ce51a5e0a0410990791b3d09960d38d60847b0a8409dc1a50342193c11e88c10aee2dec8df813a847b08f40d281a106be1ba211ec8c911820bd40d281a1034e193c11e8d31199a0a043a48d3a847b06940d0823d05c640e211ec1a71aad08e600785f10b623cfc2bd869d0e7d05162ae8ed08263003c06786fd00460b0441740ff8a3a0eba059ce89009606c2010c01d0292064c4f19283154e486c5768e851fea225c53587d505aa28e402d884514a500764f1800f002a2a045748aeb240e29ac00e83250dfe0be415086dd09e6239c4d3888510aa09ac3549283004207547568ded15da0104132402195d618bc561861721e5007652990a5143a269c16a805b22e9005e17a90c8801f003c93588e517da22dc3f4801c801f49ac47288f1002a23bc27985710ac6231c00780170c62235c01088e91bca20ec4078f47238622ec4614021828a111423e801d914206444594017802e05141b4836d0ae2158c010400f828a003c1b5801d209602c45df86a68043150c38b40178166234c00b88bf01fe23940a2836b233a08e44514017847a02cc47281310a12008400b83e08263142423c88e5028a04c48b488f7032a229406b83e0826314244728501028a0db40988d3d1dde10f4358925e887b239423984f3087a111c2ac88391d1633d44888e13122d04c628481450ca602cc11e85b90c6a140447284730aea158c3648369026223d46ef8bb706422052284c8e50a0213cc23c85090c6a15ac46b88e91f5a19d22b5c8e5047a22d2284c8e5047a02cc3048509002e00860ca88aa802f05140078021003a005c06b90b112011426304843d016608f43be856308f215c431485010aea1b240a2856b0a12035c23d85dd11fa42c44c286b111f1142611e80b311ca11cc280877d0ac611e42b886290aea1b2492f84f3087a111c2ac88391d161ac47508de71226183c0ca88a68a0311e4472823d123a248c48d84e90a0224846f288391d16343448c450191ca22a40a283e101ae23fa23cc8ef028a03fc23a843d0c6a0dac7e5823d001e008400e801711e23c7c27688f488e708f429b853b123d03fe07f8131847a003c010801d002e23c493888ee81ff02cc11e877d047a15d42b186c91b3d02ce472850101fe02cc30888e8816715c411e80ff0ac618ac2ba86c91b2e02cc2b8801d0af208f407f85630c5604c43b985090412003c48480871396193a098c5750ac608f43648571003a379c484808704161b0a059c5710ac608f407f862b0a02003c00e80b3016214ec0a28369083a11cc47788e90fca2352059c0ff003a003c05985710ac608f431587ac81ff14042b1823d028a003c2b8802106d6007400b864301fe3f2c09840ff8ac608f40a2800f06da15c400e86f91206082407f80b30f8903fe0a2836d0df23bbc31a8f6f08f20da400788f511de3ecc4508bb7083a03fc33e8c668df3235400a826b11ea228437c88c68c8705141b58bd9233a190c353d2631165140611e88f0888b05141b6836b0d4e1eaa098c0b30c6204c211ed0bb088a08f413588f50fd2003c00e80b111ca005446388a10a020da41b6844708ca371446b47e9828a003c2b8802106d600742b18017177e004c825862d026304c43d546f988d6140628a88371d263a14465423d91ca11140a2800f0042007400b88f511de3c7c46986d909e614dc0ca88a101ae190c91b8cf1174e08f44654445801e008400e801724fa3c7c47288d30a6e1fa447784f3028a0db41b5819511422efc06b8bd91d62111447486f911aa18d428047e9a4fa437a3d2c7a51ae1) (ReplayFast.packedGroup 6 0x2d41a0839706c2021c2b285631c9a211c3838f0e8acb0dac2a9805b016a0aec043813b09f200e401e8e3b06c21cd465a821f843e09aa2b1c36b0aa6021c09d84f9007238ec1b08a0b168a3e5c13f8ce48aa7021c09d89b10876024c27c805b0ace3df4003855300890dae043836b1c563a2411ed1b11ffe0e8c94e826b047a354a1b5c36106d6154437545538ffe42040ec45519e3613ee1a0911888474664729419980b6143c095ccff016504363c9819881bf108c0f7868e803b056c00e80df021a2b9437d812b134a286c27d82d5146e154453f83351d1a3adc79786a904d6172c7568ab48aa30b3c09540df8256411416782d50e99003e00780de8a9f003c2d9450d801e143227cc00f09f1145e0079172871f003c1c74513801e212a1f8c00f07e1109e00784268a13003c6774501801e34da1ddc00f077513b600785a4898f003c71444c5801e48f2257c00f197512a60078c808943003c57b4493801e471a23cc00f161111ce00788da888b003c79b443d801e154221bc00f0f911096007915087c7003c8ad43e1801e3a721ecc00f12150eb600783e2874f003c6f6425f801e097a1c9c00f228d0dce0078f7a86cf003c8724339801e3e12199c00f0df90b8600783d8857b003c2ec41d5801e3cfa09bc00f026d074e0078edc8383003c75d4197801e37f20b6c00f0af5008e0078022825704ac08689a514d23afc549412b934a29a4007810d15ca04ec359859f060229fc4398e8b0e2a45e43028ae1090604ac50d89af1d3602bc641412b89f61974549401d82b6007400a87a9021a00543d08ed6803b003c00a812b09e6056c0869045003a423c0b68a85118a290c53d86fd0c8207544eb416d801e04ac043815b021a007400a904505aa074c84784f30db205b40cb85cf1c863adc44b826b101e2e8c3c481d50dfa22e4170890e832f04ac00a90450f6105b652b8a3d0666342a00ec16d208a005436c830f20ce1d2c44b87d5003a2a147a882d51479007600786d9061e419c3a588951d16131c0b680150a76065c4628a7305f2489c8f3801d1302131438c816104d61aa40ea86050a863ab42c08a771d3a19240bc80d714f5065e18786d909e6173c29d874b112e1f5440788951d16021c2a78149057a37cc2498f51108a1abc35585a3032e0be419c41978e32182c308819710060d9c1d686da832f0d7c600416da08a00540b686d906ae03b44cb88ad135622c437d853b032e1ebc4c989f5112a2264745899905f22604262871904d61aa435786ab0c163ab43c1899d0c7e0e4c0e085c10b4d04ae0ad810d025600541b98995132e26ac4c78ee7112e203c1d386a90d6209ac756899d1f4e1ef21d3c015132e263c7738897101e1b6427986f086e7144c4c7412b82b60dcc72b815b157214ec08686d9030e04ac4f18611149216345098ba304d504ae0ad810d1572061c1d3866b025609ac16a8d9b0b062d3c64d8a1707c2203c6f98fa710310f8629d883b210a2e8c50943a7802a28321b9c10d028f1e8455c410d95e62b9c4d68187001e0dcc04380150a7623cc5119049028e2a6c37f82f9110a215413586a903aa12542a18ead157629245768483074e114456a810d01ae0e1c91743a786be37220a3c00f002a4124479853b05aa1bf48478a3f03aa02bc56a9011249a1144576814715750dce00a87c082b72b245638ac1133e0f840c38ac3142a04ac135800f002a1b6437d8437084e29e45258583008228c2095c6b1092214ec27d80ed0c06128442e89fb23a20e9c223812b02b63d3c276858d084a18541b94437860218ea1f0c66b0ee60f843088ac687c32b1c335862f005a375417c8a8c879315948c743af991a43421cece5f04150e266b48cdd043a36321b6cd8d1ad2088462f4369801e40da192c2171a4509be5d58d06843f09bc10f41f18226429c0f88bab0d2105660ac8cd485fb15742af820b00220762176c4e109a23d5a164c30105f62aaa15cc2e716d22ca215ad25910c90aae4b98b8f12e90a3e5f58857179109be0fe8c49196a05cc135422998f631cc24f8c46843f3554651849f1a8d060e2a18b7b096d030617e8f4880db0be458c402d845201b414791091c7a060c10f802d010e3ae409f82ab05720ad41ae836103e60e5c094810b022a030425791eb090e036421b826f15c213046b9426fa55a278c0c387b1161a2822060c06d051e0aac060835d072e09bc5d742b9830603041698a810c2629e2147c183000a087c043806d1be24a74150426f830e2cb484f4183810e01b48d88fcf06c2060c03680870f1a46c410f80c11be200b4137826b1ab608f2137d29d13e108f611e8d2d064a127c64e423d84323de2114c2290181087e060821f0453267c30989a6843f01b4060802d037b021c86190130d3600d40de915502c61f320dec69b006a404c04390c302c605743e682191819060e657815d185d058e15681e7000a1a6c00580092026021c4c4820b23ea011489487370de605ac238412da1ae35d46878c2d1b1a08a407d83b5030503861bb826701c101b60368087141629ac5be80c1805a0d846cc406d825a03040b1806d005a021c150816f06c2393442386a50e7615141c48b4505160f22096c36119c903060b1806d087615bc0b782b880db00b4036821f00da00b404383611f2e339475c81bc80db01b409680c102c5)) (q (ReplayFast.packedGroup 6 0xdac4e3803b0f4904de191802104720cf41b583df010e0dcc2cb87a51ae202bc09b840f05e21c6c5474373810e1b0a19ec23907be0cf40438dfb1ae10cf61ef8239067a099c14f433da34a35c211cc267154a099c556841f0472151c13383df064606846f8833d06e602bc14f89c686e716dc1b98aa88473099c5568239083f1c04544423984ce2aa41b5854707be0c8c0d0841f035a06bc1b9847701ae474c1ee8bbf0756133426f813720ae153a09bcbbf099a0f7475884770756021c0d080ad0472128409b879e86e713cc55680211e8a2a847bb84571132226c40b883f0a2a1564551850506e63a5454e42398a8e068423b80d723a60f745df83ab1e7a08e4266854f8a9e15c220fc5471c5628b420f85b717963cf220fcaad00423d145508f7708ae226443191a086d7099c14f854707be0c8c2ec85dd0a5a1c2421d836b0012107c39e8597036a17846e284810ad641640fa817304f6364a2b5c5dd0bc2151c2b580d50a62334c07045e18bba0f7c2a3856b01aa1764384843b083e1cf42038110883f14b42a387210d8a108420f879e8bbb0f7c2a385570e822fe425f45d9938e00241b5456b8a8e0f7c2f080871e41099e191856b0342099c1ef86650b8300845c68d9c8b4f0b540dc456b8342099c191847701ae0f745df83ab0e623764050856b09c22f4a133c34109f2087c13343df87be169c19180e30ee5169e1ef85a586c201522cfc59f159a114c55a459f88d2115c558457b9a3a357c10c8c548aef0f840bc4125824a0d421efc3230ef50ce62b383df067115962a38e2b036a1e3407f90ec814302b40b480a08647120c1918565015a04422b2c48303420c8c2b283e102220da40bc8bcb1c563e321b4c483022202b41b44565807600d408743699bb223ea191c3690646105c241901506460da420b859709061ecc08a43698646150c2418369082638ac8bb879e86d3159424180cf0342158c1b445658646147c2418df1083a3f1c71d855f0b22169c34843238aca15dc0058d4102ce126c06b80d5090606842ab8e2b036a0c8c2ae85910d221a5c2d283328aef120c0d080cf0942032474b80228acb15dc2b2848303ea1a422b2c0c9019e06842b284830af615dc2cf852f0b4d16e64ee8ae68b67064c4ce45b1832626822d3c0d701aa033c24181a11be2220420e83691f8e05442ae817b0b4b1d74334459f890610666f884188af7032406785fb0bf215c22bcc993032629422a9c55315120be45554577890615dc0908e97203915de06480cf034215960d685648aeb1ddc3d245718aae410c2b5c1a100461284021841a8acb158c0114137834204dc0df882e8ac70a94149882e8aa70bfc1788a9889d30d9c34744b5942a2b040c6c18d153d0a3644b87d5051900862528ae1134e00545408ae900422a52252c3e7154d12761798d7087cf37d457043c1884e001218ed10704a50a3618e828c875f14cc71983e6860312d411e42f5a456008a13dcad915b61714559426197b62f8c1078bce83233c4c049864e829b0e24207906081cb34546198db11b6a490c6db40e1856221ba02ac1f503e6079c0ee82d5000a010416982f51be218cc13d8d5701c201549068a9280ab03946b4835f093a015468a8c331b6201241ba8029076a06443ca4055893a30946b28d0906ea012415b80550fed0386319827b06be0384838863304f60d7c07086f309fa1db43b8814d04c1038637984fd09a215143b88df102fe05ec1cb852f10ea430c393929308420384125848f1b4905360a68327094a36d47b689a684c318cc13d826115a22a4a130c70f04c10bd60fa82d5000a0104169863304f60bd41808a9707822b44130c2611be22a643b886f3253a13f4861872706da2a2c2e28a9484f735c417a830109d22a644e3854500120dac01d83af04f6327410a8c4489d3404c89a873d153112e624f8c90884741c42e390a2875f315410a8d1c86d70fe432542bb842e3482140c2bb1b1908f6083826a81c738dc03792891c564a7413580e3047a06d42af85970876041a11ec0e300de4a24715929d04d6002401d83f9020f43346a982211ef1038e9448e2b253a0dac588806f047a0a040088009036a383c2ae85970b221dc44fc81d91e724a4c047817d04a2366c83890a30cc242540718d73020e2dba140c36b00de4a2471581a10e1e0ebc39e877101664a4c149803b0f8e37a405b833307d2366c83890a30b8e0a046c843af80de4a24715929d04d62f2c052436b80de4a24715835f1cc6383c153800900764a7439e826b07f2029681290cd014a3de2071c26b0252004c95684e901c641c211ec23d059e3a2211ece3700de3ce474d823c8577085c693423d859e395c13b8e2b1d1238ec11e406f80de04a4043836100de282c0098d9b005a06a415d8ce5067b38ac7448e3b075d087e057833280df0dac1d682bb0ac6154c0438e3b243604ec1b0806f067a0d741cb84a1084612e439a8cb5082a087a25cc7b11cb90eb6802802c867b021c09d80070bd20d74199406f8ac60dac00a9081067a015c8498b1700de0d84806868e867b159474d851f21020cf40ab856306d6021c09d82cd09be1b8c2b58013016a17a47d984b9007a0eb22b5c01500dd15961b590811d663a6c0b385310a3e021c00a8e3b06c2393442382c30ad21cec8068e4917a228da2b1c36b00b6) (ReplayFast.packedGroup 6 0x1dbc33e868b0ee21a1c6cd90650c6640a4119816f1ec607c419d81850f6234e2325c63b0c5e192638f91bc8c87129c72b463b8e5a105c31744a786c240a413b83590c5218ec0b783e9094e048c38f8642894f18a41b090290c7605bc1f4801904ee09841ac8285241604fc72d84a70c87030c0cf463b84ee0d848148e53050a0d8481482771ca618a431d8cb5000a18fe6cd81598352056231dc72d082e280c726463387d2067a314c3610c9d18562118d9a8c1f184429d8f4d1425062e3fa818a88b747b43b4420d8c1e14f422d8acc80f701ec25b4181a25e08340c0460f8a7a2522305c0e31fb918268fa85328c07165c89c45fb9406443a2f5c5f724b50d5e814835715463e8c0029289014902e689791ed0171178648a914c8b1b163437445d981263c722dbc40f016908361068009203916d688c850e85ef35c417b8c668b5302cc814457b8af6297a16cc57b05b2297a2d1c44b1eb9163636181210f490b6602082d9002a29a22c2c6e91f8e1e921c2c605070915ee2bd899488df118c237846908ae298c49c8a611d922992282c85f10ce204c41f8b750a0a3b2a2bdc19314d115b65fa8dd9087915ae03b8332855b068c15643398abe0ce22b4c1b1205114fe103864e85c715b4171414b8a7e163202bc1a300ad04660a581188a0300ec20a80b68247126c09144a9810e12a226dcf5b1521132e01e80b088eb08b4609443597b62f8c10b8bee883704f4151433181da41a218fce2b1a821072185d2931bd2193a171c5690aba3b12156d20f00ad03de5e78be3043a2fba050c0a1185203dc6084299838e0b5a10cc2191b0d0286050831e837b30b40de8c128433087466d41bd843a30920b1c2750545015e0478057004504b614f8007855a07d40f380e9000e1a6c01a80871be2430c2cd81a10d5200141ae82d3092a0a8439187370de62c440b184cb09a211c40bd812920e2004c0858115005a10d422383e90672136c18e82270c6a08044d284c1037a30f4638812d05c508067fb92ac833f007483840e98e6a0a82003c69b006a002400380871be2430c156851f0a5e14c40cf8735232221a434e8a031e4a106c89e868b0cfe120c23a830b010e37c41ae81e705a6001412980e101d21344078817f066235ea0cfc29f0d36147c2978e190532058c15681e705a607d41ae869b006a021c6f890c32026067c2bd90d70a0208641008d208a0304b46944201843233f41f787cd056e274a0cfc69b006a30348098c45004a002415680871be2316c1b28c610b0a15ac2b786990d4231540cf811703ea079c62f8c4d0a0201242d182270412313c2f582010f0915ae434872b18cd14061538df91be230349218c5a89db092c0884465a00e322a227cabf128e11942278bb083672ab45558a9f154a06cc55044d58cfa3e243bb40f781e63032050c0f701410c7e4f38c8685cf19ec343850085730c7c15c82e7062645a458543df81de1cd439783de889b030c73a440b8b4206221fec40b07f90c2616182c104a5095e1848256859b1b9c16643df998a33b41ef8dae883f16a42d7825287bf0a2c65b439388ca11744a04373957a2b042268acc86d7021c5a64309858a095215dc4811f8506066f8842081df03bc043830914bd03be1ab829e8143321c0778c5c810704dc19180a101061d543ae900f053e060419e8b53063208e20c0c13701061d7419180a103020a7c3ac81a106e6198c1b585b7203a065c00585b51c9a0aec16682d686d704dc041875d030205fc15dc15705ad0606050900f010e04dc041875d034206040d683328473358c15d8d74830304dc041875d0142060420f8e2b0646165c19e8727179606d42a38373025e00fc0528a3515962a8c56d8a9115b2293c22b85c705e21fba041c1370646020c19e85470e0a0a7c39f82a704710ace21e87b284bf0f8459b802284730a7c6b8822389aa297c1788a5c8107028409b83230446020c043830b0566151c1b9873b0ec6198c2cd8b130d9d020e09b80830446028409b85b70aa6499418c8dba844704dc3af829f1e1608e2050c0a1026e196432d834d01aa0c8c0d085570446165c19e8e8917aa07040da854704be126400384bf1dc5088e11181370cb20d3406a81a1072602b4057836a872704dc1a6929308ce082a111c0a101aa088a050c29f0342035409b834d0cb2380c19180a1067a0e4c21d91cd026e068406a834d05c106061918181053e13b4050877d07bd0e4e94987b50941028609b87050a8e196c0d080a10e86166c1c981b9218638644c49292814304dc3828547069a035470181a10aae165c0cb84c709321c9c75a80a104da12fc88f40a1826e1c142a3834d01aa380c0d08557035a12fc05087b5004513b62b582da86d713b428f852f026e0d3406a81a106d515ae91b8181853e06021b5ce1905c1060609b832303420604331836b0ad61d74528854f0bb2092c2db81970b6a17767708d628bb3403c6428d63045e347a2dbc24b083d15ae6b8854f9bf62a9224ecae523062a921b5c36b07bd107e0d0821f25250dae191877c830304dc23b80d707ba2efc1d584e106e60f7c3aa875d0302147c1b543df95ca2a9424e8a9286e70f7423b83ab026e151c382843906d705a42b84317862e2a4a19ec5971c89099e75889a0826f0f7c09b8267061608e62a98d70826f099c14f83df026e))) (q (q (ReplayFast.packedGroup 6 0x13e46bd84c1064e2b42006c1a7001a007c20d420f841e084213bc1a1034a193a0efc40f0c5d04360f490a68093021c13b90d319be343c1d981df19be343c2c480490219111683d856117ee02d210cc2191acd07460e88c5c86631d0c39f84450ef5052e36f86b102963bc41f5849680cb0cc4492894100d2019228cc7dd0a32260c03189ee801f003c48245198fba27140348924814f24fc0538a9e8a23138c5da44c98076159224bc6d90b310de601d84ea86eb35946128d690f7234221b2cbbd17c6086c5e741438a7e02362fe85f10c9d00be1b2802f06ea02343fb41418282010c2ce84eb092a0de47d1414182820a940a143d5977a2f8c1108bee82870504153814283731a2483b414382820a3c0a1849515460bc45484143810e2f8a0a0d2910992134c1ea859107a2050c0a081b921b63b020a0c03b09a613240a081b707a9050626984c923fe0f3c08480b5092a126c2888481092e146401d90c302820a3c13582b48a33125c288852709a614642648421203a44d4744803521b60f5224bc52709a6146426486290842165c24b80ab07a9125e04385970ae22f6c24b85d31c7118a6288840f010e12047d584348b4f2f6c2b8cbbd042a2f8a288c4d309920f44253d0a9079d0de629585290a4e135c28c82b51f1612045fa8179019e15c20a1c03f0285083e1bc8ccf0436083a244c1cb220d0e4e0ea84be86f3084410a820e86af2b040538948841f0844628820f189509c688c83f901322f82137c1d10ce235b410d8ce083a3359c10d8cda825f09bc31781d1025e09c434581a522320fe4004809909f20444094427184e209bc1504271825e17dc13786310b2e09c2137c12f04de00b41ab812f0bee09bc316858b20ee00b40e8906106f2154430a4379a18e1c7c3968005092a12fa1abd07704e10d26233812884df04bc2fb820b04de002431084eb0ee209c60e883cc84df021c244806f06f20012097c26f094e04ba137c4a703a209c42cb805509d63a2471b826f0b860d5a137c4a706920744137868b0f4909be13884a700aa165c3d981d1022a09bc03683931acd09be13884a700aa09bc2cb87b31c5607440368d671c6a30d44be439387262abc235894284e3129c138406d80da075a275c9cb0371129e1a484eb094e186c15044eb86c2074462444df8a2241c43598ae4894f39a404389fd0b2e3a246f8895f0c610d26016862f025f074481487a50b2e038c39687270b4e40a40978043007e0294135427183a240a211bc05501c507460e88031016a054c119823713760d7c1998184846f07440a9823703e326ec37441d1846e25fc05a89bb03a240345d58a0303e209c42c986310bee17cc2f88b7b059e076425388430ede0d243b08d9b016e133c26f8bd117d200f41e8826e894f07448068bab12fe07c45018271016a08dc11989bb0b2618c42fb85f116f60b3c0ec82a90dd20d7c85b8185045a21ac5e886bb135a27044e189bf13aa26e459c911a84e3074405a89bb046e09c401c8f631c2e46cc37443499376210c6cd8be9110d09c60e8900d140626ec11b816f094d078e1db81e283e3280c4dd823702de0b5402082d31d7209c46de41d1937608dc31781d105aa001475c8545223a32d4316872709d507467358237137609841ac8e61016a07440828ddb0c5e25fc0f8842d00721514325844883e3419411681f1210218520f8c1d917a226420e8cddb1c9218bc11b80b503a20d241b189bb0e4e044c7dc80d706a607c20e8c9bb046e0d7c0e84349937602d411b81131ec600f41e983491cd6027a2fdc2851cad129e25382cf02c5129e16c8e4d05091096151828505b110661af8396845b08b420c8c9102ba304a116c425045a05746524425992a057460a433ba19a0cec20cc20f0f990cee648815d1832127c60b4237875a0a82101c2371ea1062e80e8418830b18a40c5872704061dbc0c2833b17560fa40cfc19f0251061631482030d0e1dbc0c5872706c21b342fd863305aa061219dc3610c52080c3b7818b0e4e098481483590676109435f84a70c860fa423c801d11d5190e314836106b240a4130818b0e4e080c19d84250ede164c35486050c6238cc29a86430cb22b9c5728c0320e1196616784c08c8718a40c5872706c20d64130833b0b2618c471985350d52181483884f30c86439c55c46438406107e3b792ac82b7056c20f44a7816a1afc00d8478884b164c5bd869f1cb6280a19dc33b025106160c2892686770cec1b09029012205bc0b5441f975a208c597433b84061dbc314818b0e4e18ca101c6290316164c393836104c240a41ac83c90c5e2454141833b040637fc2128dcc84070d84814862903161c9c317840f013e1d44832820321450cee1b090290c52062c393862f081e027c7b485f3122a18ec3a8826106b239bc6e6884f1bfe41943ec82038ce234ac1018d6c850718ec7198ce90c5a1c7c72d4203841e33820c5c1f1025106160ee90652052062c5dd90551eb2014c0c241f186c218a4253864303e20a8c1af80410676366c30a90651c92178c72f8e61083e425475481a720520d6438f8123217e1284039828304050cee3b787710c660d8431487710c8607c416782a32052280c0b7827483e30d7c1b090290072190c13083590c520b540f8863b0c9602b49058e5b0e3e444c30a906483e30d8416782d50c52) (ReplayFast.packedGroup 6 0xd8400d9029046e006c1b090290b2e03440ad812f0a861254674833d0a621dcc1a28769099e0a9465384ea82b70d8400d812f0ede1dc4311815b2052061427582a70ff5061681480550b51056e09783e90aa2067a00dc01b02b6075c010415b830a006c735812f081e06641b0876d068a0f244dd815b013d075e0c28557003639ac097840f082e0d843b9871f0e4e075c1068495196a3ab419d8334841b1c9c38f81851cd609ac1bb820d08324652106c557025e103c20b841503320d841478def041a04dc151828514d108361b08de9041a027a1bbc26b0e4e1c7c0c285571cd604bc20b841503320d841bb828f074e37bc6f48f1d045a26920ebc01b0ee61c9c38f81850aae39ac097840f082e10540cc836103ae0cec1358377051e37bc1d38de9013e0a8c142846e874f04dc1d58383854604ea1bbc039232a4164058816708710cee2ab8417082a125465a8ea71cde13345df41d7830a006c3b987270e3e155c735812f081e105c1b081d7092a32d475683359cde167c09b809e83af00547d281851cd604bc20783611376027c006853d06be087a0c2ce6b137606120c3d0a103ae2b440c386d51341075e1b08a5100960be463e401b825e0fa43b78771033e1dc43b78e6b025e103c1f4819906c20d7c4dd809f02b6006c31488ea82b7087c0eb806d066a00e4018822d02b6307a19acfb305c10aee15185fa853b1dbc314429b827e3ab44e74297825e262414b8fdd0c161c9c14d840705aa44d44af429b825e26dc6e242978b2e1a2c08a80350f660b5480e411f8536047a14ac3a7026d08966b1822518b1066600e8293003a04bc0cc8e89203a09ce3fd80048333404c350829d0e4e1b446f88182803b0d8400e819904e641ea0ccc01d033209ce39382971881066600e86a1034e0d843278b2101ee024c14b8199131210ec8fa8273028d08763398d6a8333007414b86a102de3932031c92b00c627aa0a3c55f0a660ce42a186c8803b007409781470a8612541b08199030a08748c8841507fe101c8638533025221648fa421d8a8612dc14a86cb07f1066609785430332464427d817d02f60ddc1ec84d107063a9a0ccc12f0a8640a465a82951ca9051e00e8147033239ac0c24199828e0d7c1cb9195000a007409781a7043e17a47ac841504d606641b0806d219906660a38397232a007409781a7043e103c20a8403082e09ac1b0871f0bce464423a809f0676056e0808924828f0074097836120520d7c002804987f20264233812902220aec08540258a3e12fa00ec1a7028e0a5416a836106be41ec1e8821d03320074199803d00f500761b081bd06be0b3c16a83d101da193c83d80931b36007405b897f004a00f42e1929d21420cd42f185e5215e1dbc10c815b0c2e012200ec2d506c2366c838864f20f6024c1f4854317463c4c850801d066a1dbc2f1419985aa193c83d80930062098c0a9833307d2150c5d190711e2612dc00e90010c2a066210ec26b0a1e0d840ac90710d620874850415982b2365a10ec3610c9e41ec04981910a8e02dc01e90d31aa643340ac821d0971143e1b090450a1d0f461b0864f20f6024c2b0812924fe00f403d826b07a23c4c58c8d53219a1c440ac43d1a0f6193c0498f1d037a158401e8129016a147c206817b04321344270810107a224940348940866b06f41c48bbb03ca337c3888ce281832624060843a82b3338c10e8d6e828f0d8483d8e55028e056409441998bc60e220acc1471fae0d8483d81470ac200f41af807b000a49fc1b08158828f0d841af864f20f6024c32f81471e260cd41cb819905a609b219ac665066a428495687a120e1051e1b0865f0a3e19843328335255a00547d290710a8a051a19ac3610cca0d7c8048ae714360cd431f8a7e8ccb0d843b6876f2142137c6e990a28c7f0d84169863e8cc34134287465f8082066472b465d89da1a4232dc2090cce40ca196c32d13922d7232cc1930b72264c4d08805132d192e3ac8b6c8c8718d47b3463387ca008a318ca93062629422e7c9ed14fd161e0418deb026d160e6658b67172a2e1a0a5c66d18c5012e0eb814b1526012c2c185871529160e87882a10b05161e0a5804b21e22a6454b80150a7629cc36e8a491516426c5478457249a458c0208a2a8097052c54b88c90b9e1dbc3b68a9505422a6454986110a763d34545835f15a20ddc1998587025e012c28745cf82962a4c2e7921b15a1173e0a58a9305422084568458390862b42219c625025d0f0603782a08297075c1e08631151a2a4c54b84f31536005453986df00262a644cc814b030e09ac50784270ece29142e7858308ba28ac7b28a8a87832a4c54b8a9b002a29cc36f88c9152a18cc49e899915a20f041d58a8f0c72115c2858ff715161aa4756826b0a6e49340028a2a87832a54279801514e61b7c54684330a72379474088370b8e3a4c515887707822912319c0ed03ad18c654b83e903ae18a6009801c87570f7423b80d70756376425081108773171427b83b8836f00ec0db42cd86960b322e9c1d30ed1166650d846314290b360ab82cc86c30d8414f42c9859215ea2c4c0ef04d61adc35a8aee865b27344ec832d13d115c609690c3252515960b88020892f1ee4689441b887641ea154c007053d08461ec8dd8800f0a843958735055204ec1ae90f1000e01bc37582d30072)) (q (ReplayFast.packedGroup 6 0x4b4744829f04e604ba040c087056a4664729808101c603a413683df054103a616983c0810302d43c6803b070100ce003808702760d84077808100620a7c1ae8d7b1d660b8423280330352052c6cd4033853e020408d80e306c200cc074812f082a33dc64c8417196a3fc467d40e3800e0d840718d2e8237021c8b34081800e0d8404380808067001c1b08087006602069488c488067021c0ad82d71f16394c08d813f006647a41a38dd91092040c5d282c71c9602020adc0871ca6001c1b0835d1d6637646bd846502b60aa484a415b9d66001c1b0808706ba35ec2328e531bb23ae414d814b83da094484a4147800e0d8462440e5810e407406f40e386c22c0467240df800e0d846cc887f18cd031e125817f04922f5a022c0e31b25001e14f8087000e001403786cd0b120d846cf400786c22fec003812f0a86125425f87250541001e1b082a107820d740028545000e00b400980450e760d248fa404586c2001c15083ad025a1baa003c2a1078200142a282d306d626241b0808702520394049843b105226c48fa85671e1e001c4278147081212c423880c70026037c02283ca818f37fc0638020828f1a4c6ff856481cb021c150854501ca04a64c48df11c32108404990e081cb0d8437540c786c203bc06380e31b5a09fc67c40e39b3219b46ce40c79982330c3368cbe818b4464107407b9ace29046b6406d8b26018e2fb862a80b3410454040498ed61cf2020c51f24c1007602c84e48037262430440178092005c02085d9003a005c024801b06c2018a020c01d002e01241b0801b0082018e83d87b30b36157c7159289047a0df47e1820a80830d7c00b8031003a01241b0801b04ee0ccc0204003818a000c063404182b60d840a983e91b36024c838829d08460e741c4401d802e0d8400d827706be010416981ed03e607e4804801d20f60e24018806300da01f40848333043241c410e86730b8a1ae46af82b714ed01b600b8361003607cc83d80310ac1018e00b8361003607cc83d80310ac2005c1b0801b03e641ec018835f009209dc1998153214641c41f4829c80b719b46b68221029501566448bf1044249ba00bc06300b60d8400d8055000a010400b815909be41ec2a28190802f0d8402480551312005c02d8041000a16f40368063003641ec0498b2100f61dc48fa807f087605ac9058801109e05ba03dc6a920e2428437788731d1645e488a829d2145005e03d806d00c6016c02483610036015483d8093003a071c02081fb06be001416a8fdf039620d40899071088e005c24181871ce6152200bc361003a2624804907b01262c8413b90a323ea10ec2b7801702b20aec26f850d1ce5005e83886a922521db403f84c102c205ac956820115a205bc00b832f0c72475c58e407b80920d8402a85b480db04a4031c05b00920d8400d805520f6024c13b85b5068213e44c4800505aa00e401e807b084e02d4700843b0a86213c656912915f6111202dc04906c2006c02a907b003a09dc07285b509f200e421283610092015400d907b012647d41b080e50092015400d907b012616d413b84f90072262402d80f7164206f4700843b195a15bc05a81470a3e11141b08b2120f649fc031877101c64a0a031d12509161aa43b78771224a10bc93f806d163213f449780631ea61462072cd9b003601541b081bd03ca039407190a281cb04a40f2801b009201541b0907b01261dc43b78567003a0d8483881872142067c2a083e912fe39cc15d86a922520394167888903b2203c60d86ee83cb006c024805506c2106a072c7130df61832071c08d1cbe0e240f28cdf0cda338202ac0e306c201541af804906c2006c13b8e2b1c6e4a2403d823d2046087c7d540e386be012400d8361046e16940718e2b1c6e4a240ad823d060212dc26781292142147408581150132092c2f2814d0ffe1da410283a3044e0b3c025832701c9056e71b80e30c0238ec811815b07d209ac0cf8d9b20e242843b784230d622ffc85142378092006c1b08055049a38ac71b928907a608dc1be823d23463eaa11bd2891c6e38ac1bc823709d509360fa86010b2238ac71b9289036a08de083837f04d508361108c0c840f0814946820683c3349410b8d6683af085c64e41b1811e3ecc0678022830f1dc414e8617214106163418d6680930d8400d92930c9e18040c282d500920a046b4418580aa02ca0adc379054a1b1a0a6c2f9009502966b78d97042e34b2024c36100364a4c327803b03620d7c11c82cf0f0e157413b80490022023c0ec82e104a218541958b03083d01261b092930c9e00ec13b830b016e0a541f49071053a185200dc361003605341358005009240a42cb91391c5638dc0524049825e0534002835f003601220a6c15b025e150c00d8361030a17dc4c4818703ae3da47db8ea903c205342a884df0c2a0b5472b41d780360d840c390c7025e06142a184950e3e12fa0c3c12f030a056c2a1849500360a5c7ee81290e3e155c25f418582b6006c09783612052165c0c2901d0ff61c9c894862a830b006c1b090290b2e06140948187022a00d427541999a4a085462e4187825e006c1b09029030a04a40ad8543092a101c24084770562133c273818705aa038a0c3d07121460d84814859701a204bc1f48ce9067a067c85085e10a621da412683430b8a061c3078b2a830b) (ReplayFast.packedGroup 6 0xb5e0028e9085ab00147f942d3800a434a167c005218d0b1e00283588583001459042bb800a418215bc00520c90ac600282de855b001480442a9800a14fa150c00520bd0a7e0028fe2853b0014637429b800a36d214bc00518d90a560028db0851f00146e0427f800a3592139c0050e8509b6002873c84d700143a0425f800a35b2126c005194909260028be2847b00145f24237800a358a11ac0051b6508be0028da0843f00145fe421d800a355a107c0051ad108360028d6e840b001466a4201800a359a0f8c00518ad07a60028c2483cb001468f41e3800a32120ecc0051b91075e0028dce839b001461d41c3800a36ea0dbc0051c823f742f985f501a2169c299419f800a067c65241a9985a085c60e419f83ae32aa0cec20d18590536002810d0c260dd2091cd87000a359c1108c5c802f00141ea4015802e0052071c00506d90056002812304ee0bdc361843b0abe159c2b7801501c6408c025c1870f76366200ac187029a00140ce81230d860bdc4d8843b0bfe17f47e6804b15ca2bcc00a8a85065240241a090a0833b001409186c305ee10ec2af83788247001400b81231cd60fe41e680090b2e13aa091c005002e07c43d240e7800a151c0ea80e30d7a1cfa071c00503aa065c785401f800a06dc006c0330c4e06a40cf82b501be1c9c38f801f03a2103c20a80af015a039c0718ead07a601cc006802281c706a401980df03a20ad40718f8a81cf039c24d81230505038e207809f01c6141c5e1413d8936059c141409f800a027a071c59f0949007e002803301be1c7c39382b50352067c073902904c2070c07180af1cb6007c09184a1027a178c8a6843d039a16b412f8f8a827b1c9c057801f0e3e048c2508305082a187c756919500e60a8c176877b027a413c16d8af502d504f60398e4f057a07bc168831504be0d3c351412381ce047409182a2803f007c8a1819d174604f20e8c0052051071e1ee910c833f037c0198625033d070e0029029081e193a0d4c0050c4a193a0cfc1a9033e1dea0dbc0170dd106a600b80de833f00140cf876d0dd1067e00287052052193c0718261033e037c393857b0aaa396c0b5800502460474142419f800a40a432782610aaa1c1472d840f1d2204ec0b382d706963e2473a857b0e4e0ad40578e5305ba06c40b28285223e198c2364057872e068c02b82e0833b069c1c1419b82123b920c8c0051061056e6c5812f9b060ecc617408983aa07043bb40278cd6002c32a864d0ca604bc0ee819f0d021a143ae81911fb200140868d691ace358c62b83ed004e32147e9815b1a122d2461283b70111056e11a8936804f0014086857d18ae359c181815b1a12309471a802703c50646002819f0eba1a14340812f0ca61954005866b021a4a4c01d8d691ace15f40ce82ad02b60644684819b184906760028d1f1ac6359c0ee8c85045e24dc0e281e91a12067422a846b16d5067e32a800505ee3f64361412f8ca61954097819f1af2056c0028d711a1230943409298833f001432a800b030e1a143ae8c851ace358c0cf8d09046a03e449b419f800a19543268d63190a2d2484981c5002224dc11786671a3d061e0028d70825f00146b886530c9a195400586850eba04bc6bc8187140228940c8c0050bb9061e002815b1c6a24d20adc005009e2e947339292825f001449a8fd3038a28045a48d01167a2cfc22c8d668017001483d800b025d01360028dbe8017001483d864f0126013407b91f51fda002c4d98655012647d48a9855504b21da426784e30bd24512005c0050caa193c83d809323ea454c005804d0aaa1f7c1238f170ed2133c2179125063901360028555005a04fc32a864f0126013412182471e2e002c8fa870b0ed2133c0a385d7085e1b220a3ceb303f50136002813f0c9e19543a3810d028e09046b68005190a00140ee866b1a1201340e1414b800a09dc3ab84e8828f001409f82770caa051c2748764828f1dbc09f8655028e1da4298817d0311051e3b78510827f04bc0164049800a0122097c005063504b600b8774805f127c017411b802e1292086c0051ad503be01a810d03d215740da40e99c460442072c00503a1038e002809301220d641308e5a81bf001437440c1802e1df204bc005093209840d285f702d9021e002854500fe11c4015886f06b10206312803b016e02442198121005602d45e581a10c4205042ed80bf00fa1214836884d0efe0e6c0ea406f800a1a2c6b84065800a40e2022c24b0225010600287770dd1006e00287790dd1004e002877d0dd1002e002864f000a00b405a91990016024c7be80b1084a00f4020801b1f1a06241a380128037001401680931e3a06f407b8b211efa10948cc80b5081a11fc00d853100260304168806480371034049801a808326c4016c00520f5002e002907b000a158400280330126005c0058039084a00b41b14033800a193a016c2c1002709d42b7820a800f3e843df4005853e0204019800706c2021c1508013005a001406f8bf917f6042c08a8c490e4a0ff480e8097001605ac90d8136800b0a840408013005a151c0378087015e010407184030e6a10543928005240a12dc8f48470808302041508013005a02bc2a3808702760d8486181211f8e37c40db8295168e010439d8f3d0aba14a429690a30b9a0112040c081028e020404380e501be)))) (q (q (q (ReplayFast.packedGroup 6 0x5400e834b02ae045c5ce893e803b00541368059003a0f64217842303ae09ec10f8a7f15ea055c27f855502fe10640bd421f95c2171427b821e84f7108c1ec826d003a2b842e281d715ae13dc02c834b069a1d7453f8a510dba3cac43c88631a222b344d29089077e2f0c560401d83ae108c02c826d003a0d2c1a6875d1bea0f6414f883b101e09ea14fc469032a1efc28a8947157e293c5e18437159509ee1ec85c509ee3cac53e8a430a6e10dc7a68a7b0c26065453c8bc31275007621782f1003909761688416803b108c13683d9003a17146fa401d802a09b421783d904ba08dc1898df508d2064c13d8515107a218c00e8a4315ea18d433b401d802a09b40eb825d0326155427f8997068e055c3738af50a56007213dc1d7134509761ec8423047713dc217821f86223cac3f1887c83af0f64217826d0846075c11d825d043e09ec2348545092a1c142aa829f06260a847a186790c6a18143b48273099e138c3608b33041d0a86234886103261bdc268817f24b203544c9429f87b2108c11d825d043e08dc13dc30f069627b47108ecc843f09740eb83d9084613dc217821f0c6209ec1a5915d14fd09ee21783d90846075c12e821f0c6208da10fc34d18ca0eac5669237134a15341c88a7f0622087c5d9425d85e210ba11dc26d07cd075e211826d07b217141f34059802a09b4382842f07b239d411d8545055e0a7c2bd833704ba108c17781d700b20cea12ec01514ea0e74554825d0b8a36b211dc015051e09b421783d904760b542e2827b05420fa456142a191ce1c1415084c70836294a16ac29f05e2075a11dc01504da0a7c382842f0aaa0f641ce85c503ae0b541d3822309520fbc11d81ff1aa10b561ec82d507a2377416bc37115450a7e382829f1d05016612e8058851f108c554426d9e6a10bc3b582d702760b54136828f0f363cd43b5841a82771dac38282af02760b7a136c439085e0f64180826d05e22a8a180c2d7085e0bc41e8426d85e200541118015119e1dac18086350c9a191c32983e3086a0e141364301802a1dac46783710776224c024830109c61aa48e8881f102605e405d8d351542214c15a4439802a0f6421782d70ed6238416f82d5154a238416f82d715821dac56b837105e20a3a21bc5c50a0a344221ac015154110ce00a899a885f10bc54940278cfa009a217c01515062a22156ca830caa0d3417f853b07b21bfc217908510723a2c38c86050866488412c8bdf24b210d40c9899706220ab221ac323204647cc6dc443381aa064c86c442f98ca16c2213c1f324a1109611b875d030d108e6e38ae287d30bc41f444218a26002432d441b8fc244121ecc41b07b10a3683981490519107e00a8e751f121df426a8026883716cc55a44198a56192a20bc417146e064c4c84417802a28b21f4c3a507d20dc416a828e881b035408944038d0e1a2402343ff840207a41d9827e853b0ed414e43fd8656041418143ef802a291a148c01505210fb6018803500590f7e00a8aaa87b3005454e4271802a00b40e882cf06ca0c1c0128271097e1cb43bb427184e219f488c834d1f221da2183c01503a200b42fb8365059e084c28e80b90416002418a871f18d21dda15bc68b03bd087604f82b7076e0dd20ecc0150c5e2eac0e880b512fe01040ed8e091f150736016843b0065045e00a830c808f0a3c0e683b303b100be0f281e901da083c086869104be12140828e3103c609fc0238029076a0c1c0ee8e3b1c6e0a4c944820d043a093408b802e860f214418343cd805a0f3418143d5802a383401683e907da0e24587812287a3005454f43cd822a42a432e43cb88c611a455743c1802a13bc2a7810c875b167c5678ab68757005415a4317802a0c5c552435d802a0b6a0c1c015154a0c5c5498ffb113a1fcc6fd835a82530054858406d80da04a471b406d862a0744016872700d904a6153812883030054362877d06363f7417b4129802a404c6f890210012060c0c0854306ba04a43be435d87f20bda0c0d0131be2060c810803507d21b342a38181044e0d740fa81e71b0630bc24b8d9286bb404c6f881830d9a151c094c7270251060e1ae83030e4e3c940c191e0874f00540d081a500190e8e00a854e873b0054553439b802a3e2a1c4c3ef044209fa1b0c36100950e0e0c8804a870338ac9448e37020d0dfe10a8d2a800b00145f8407b800a01ea1bec005172d0616002818486f3001420d4055800a015217bc00505ed031600280c483c300140f0405b800a016a052c00501490dde00285a682b300140ac4277800a09da0a1c00502850dd6002847486cb00141b240f7800a03da137c00504dd08b6002822c86db00146d14331800a0cc2068c00501a10dae0028424811b00140464363800a10d20e2c005038906f600281bc86c3001457f430b800a0c2a1afc0050b090d76002858c84c300141304359800a2e62112c005044908660028218820f00140834239800a08e21a7c00508910d260028574825700140954345800a0e22059c0050165084e002821286870014361414f800a053a19bc005066d0d0600285608677001426e4335800a2eea197c00518fd0cae0028c0481eb001407a4329800a4332193c0051e710c6e00287a4862b00141e64305800a15a2181c00525250c060028bf285db001468042df800a10da142c0050509) (ReplayFast.packedGroup 6 0x1ae00a88371d2601ac002808a80d7005441b8e9300d6022e09c8e85151101ae00a899b0dba13cc41d880f0dea16f46f986a90f4620e43f38149056a01ac1ce8841090a04ec024919f086a2a8c30283d11fa2168a035c01513361b74279883b101e1bd42de8df30afe20e415a881b0b7e105c03e806b086a140c2688f5e80d7005415a841700fa1c1435487e71336052436e830d09e6152c22b8147154612443568803072a01ac0ae849f011638342408c288117184c2d1406b802a0e943d18e110fce052446688d102be128c7e88029090201ac1e8878f0f222a241ed855b0c0e046438186370bde0fdc0458780828f151427e8ead04e648141e886052371050e00a88ce827f00545084139802a2ab206dc21d018b0f4c1ec4055802a1df418d82f71fba0c52029cc9f0009009e1ee800d9f620f62002c015001a10bc1ec8053000a105c013842309ee172c02a849d14fe0c448ae4055802a003401383d900a600742178055150a0bcc156853b06320d6c0ca87f1127620fc420908514f501560138423000a105c1ec85cb0475009e00a8005082e014c00e800d07b20f7c53a800b0a7601a42e5823108d6114422e893f086a25dc1e8400b802a2a92002c01500a6003421780050af601a400583df14ea481c552400b802a00142bd805300d20034217800b15ca0ba453f400b9fc20ba40614005802a00342a98027069a0c3c0298059001605dc212832b040e0012005c069004e0d341878053003a0f6402a81bb03ce07b40f7800b010a09e410381d0810b0d64345837c80170054029801d001a10bc1ec81430066002c016869103fa0414241817902c2030c04283df018a266a042c0151c1a021457289a5018b1bfc3e98f50810b1efc0c9883713561f6c5e24055885e009c1a68059003a02140d081ad035e0a4c15381f503fe124c02a911903c90156348805505da0ff47d9830280ab26c494a8054810b009c1a68085027d030e00a85cf14e90216013834d00b200741b091190d0e0bb40a381d0804f014c00e800d0aaa009c0428655072e05ec699852b0a621da4370827501860964933825301b606b4012800a818719540bd85310ed21b8426787650a3e34cc1cb81e70392131413887d700720dac88791250399021600a8053063208da02cc57907dd009e00a8053003a10bc27084e300b20c640e180270ed2030c38681a70342069413b822f010a1a1c158402787b2191c342867d0d02009c11a82a905360c8c1d88e310529030e3b4870d06ce0a6c04281af03ce16ec0e0408587b20aa4345823507620a5413c80c480b3138c270801d001a0f6432a8d331fde1da4386836716e207040d7805900120c74138820b039a07b415b821c80b319540a8815501b6008c5ef809304e1014e06182d1002a105c1ec842f001a007403480590dce0d2c0ab816900a6013477f80851f86196c0e8810302fd014e0b4805321aa16bc6838033048a0aa2029c01502d2105c09c83d9085e003400e806900b21b9c1a58157066a014c82e82c3105e3bfc210836c82d3030c05482930599030e09c83d9085e003400e806900b2030c2268f890d02083a09cc01507b210bc006801d04ca01a402c834b0b7a172c20b82d1018625b42268f89083e1354342856b02860df42c38e30817b11e405a4059802a0b2402c85cb04b901a600a828e80b3005424e84f105920d2c02c83df017a3e0c41d880901ba10d41de82d1082e01a44cd40dd8ca648e205ec01508d6114449f88ed086901661a582f300b211ac228894f11da2b4a02cc34b2472423432a86850d02295c1898dd6803b0054006842f003a01641798fe10939007600e8059801a0a4200ec00d07be0be4217400d802a007409c83ef07b20164554826d073a15540e7893f017a10d406e800d225e05a428f852b017105a6382817d0eba394487a400d802a037400e826d073a04e41f7805915520f640e7893f017a10d415581d70b8a1c142aa800d02d2181468d8e51091e43d4221851b0a4e133427083a1073e09cc4b58dff1a9234641158c8e82d3005400e826d073a2aa41ec81cf0556075c53a86dd09ee1714416400d802a037400e826d073a04e41f78aa907b2073c49f80bd086a0aac0eb8a750dba13dc2e2816702d2456400a852f0a3e0f6427b85c5064e1aa4376887910c619dc31a844121ea12341d3800d1c32008a06ec01504da00741ce8aa907b2171409c81d7039e0fbc49f80bd086a0aac10f887910c619e430280dd23fa0c2a10fc015073a087c1ec41cf803a04e41f781d704da073c21a801507b20e7455485c504f621e44318d1084f700541ec839d1552087e4198a74839f005400e8aa903ae29d436e83d904da0e74767801d0272087c43d883f039d087e00a8bc30106403c00641cf802a0f641e887bf154904e600a801d1552075c53a86dd07b209b41ce8c65086a04e420b84ad133504e600a801d1552075c53a86dd07b209b41ce8e1f002a09b46328139003a24fc1ec843515520e740e7899a827300541ec801d18ca10d41c8826d075a0d3455481d714ea1b741ce870501aa266c1cb8ceb1f3a052428583b910f2278431a836f10162a8c3b492671e0a151426784e30dca072403084b11c4a131409c803f0531075e00a826d15ea007455483d9073a17140eb83ad086a0e4431a834b02ae05fc05d878a83af)) (q (ReplayFast.packedGroup 6 0x184c03a807f01060e6a03fc00303f6041481182ed149605a4128407583a6097a017c07500fe02a43428483000607ec3459023005d02a603f80a903f6000a054c075035e03d403f803b1f261024054402583d20094107409b81f607c203fc0750d1600b408680e300fe0f640f483b50756120c1ea8e31052d01fe24283aa80eb03f408a81cb0086000c0fd81cb00ea221c280407582261a4431a800303f6072c7188fa309fa0f5c26c80751cb232cc09d86d7007a023c04d8e2d02aa03ac19981750eba19a42fc8e1500fe12ac0d68131105e096c06185b902c21964572828d134903f60e581af038a03f45b98043039503f60f4820101fa07c207cc02d226e0742078c10b01e206ba059c2010cde097a02ec68d07fd0146008808f0385000e1d5841700060142026c1c30735000e02e800307da00ec19a804d00661a34658895280a3000c07c810312fe09dc02e80b71ec6024c01980b306c61f1c015839b0386134427084e300a20424342802e80a3221c1e78050820738ac01e81019c2e00ca07cc05d00060eac05680af09060e6c0218f8d0646105c13b803307c205e475987ff009902a60f4827f0202080423f868d07b20ed4107405d8756105c01081ed073645042f1805d0062040c03980f9038501763e3841700060174268814b052201342d780a91cda466c193817880bb017407cc15706b9017620b82491eaa000c019804d196201740bf82cb0eb616aa02ec557192e055c91b805c8007000c07c4025876a09fa001c00303d6092411e81ef1796162c1418531004a007c00941ef8042105c0f6c20f0b8e01a20f5cbcb000600c40f2ce17016e18ec31782c704c21c7c6f74135800a052a014c20d04fe00a4126832902ba0a2c09a41e3840204040f440f9979603e420b90bf009903e65e581e280072f2c343800301f2040c0f1c335082d03e600181af01f2040417581e881f31a2c10040038cfa1a1c3458201041e39ac0f180f904be10a433581e5065617b442d87990252000a0ebc201041e0ec413f4085880602120e9c66d041d073e13f83251b01072e1e9837d07b1072624283d8827f04a409f41c39bb20bd20e0c43508ae002a0dfc39907b106be92c81ae801b111c22f800c80bf00141ae80211eca017c05f40f398ce23640798c8a8037172c1404015802a006a020c0150081004e00a8012810f005404341bb802a12d20c6c015031906ce00a8330814f005405341af802a24fa0d6c0150365069e00a8222824b0054092418f802a3cb2041c0150105062600a855282fb005415c417b802a3cc20bbc0151efd05b600a8b9e82d300547174161802a3832015c0150055054600a8a74829f005416e414b802a1dea0a4c01506a9051e00a83508163068c0d0809997a207ec20b408981560742021c0150086189420a805f011214c4292852b004a0d22021c01500be02242988099190600b423f8df10b3a010c1c582e50eee0bda04cc0890a4a14ac28f8409016200cc0a3809902921a441cd80b9039a159c649840c829300cc0488e00813300540448147007a02647c5836902ea0cca0a3c0890122132a058c089007a02c4191839a823300543bb40b1812202c202fc0890a4a14ac28f809900be38ac08c803301720054298916105b5046604c805f1c56022420a861d103a074204cc277082a084a02fc05f0c3a191c57c80050735017e02f862302c1017e044881d00be0c6c20a834280bf022440e8099082a00cc6f8805f0caa1d7411c82d10197005418c405f802a022440e8099082a00cc6f88091081200f40e985310d222be43b481f703d617443cf816d0d7e45f48c38269037e008c26684d100be05d42058e6481330c0c0e882e70cfa37c420380890a3e0a9405581e705260a9c75a8479137a053c757879e8113005408c80cb0292165430e8625013219f410981471be2054404487770eae052c11282e305a20c620a5c7570ea644641f89106828f005408c81490132084c33e86250c3a1654065814703a202243bb814b2231055606a839a8297072c3ab91068133052404c814b02a300546f8813b00561e9a0a5c0990232051a04cc149032200540a486250b2a101c065811903420eac0a591e503ee0d9c1a4810f013247d20a5c0150342052c2768348829f26f472c4149802a032c08c814f1be204ec015815108fe10141fd853302920bda0a5c75f08e505263cf859d1be21a343428303002a0684044814b029247b40e589bd054a3aba0a5c5ff02961d4c244845a82a304641e683aa829f046401640cb823238ac06584070059032e71581190196051e167802d06ca1e9a065c0cb023238ac00a83070311032e0658e2b0232074429185290a3a224408840cb8232032c715814f0233104c20a8119028e16040a88e2b02a9054620a81510abe05862ce81cc82a3051c20984150b0204640a88155a3ea00ca0a8c015082a051c13b84130b020464204832302a21a5c34880890eaa19448fa8355057208e20a8c27723ea05420a4c0150e3a1dda0a3c1471f56051c715859d0342046420a814902a300542e880890685052600a81471c5616746f881a10232105420486970d2202243aa865105a20d4411c8583065a37dc0c784b2828f105401e83408233105408c80f7027712540a0879e8233005420a8401082614cc0158df10581022e1e882d707b1) (ReplayFast.packedGroup 6 0x1a42a28547090a0f6406c809f15be3fec54840d995923fec546409f9e52384c09386a9013d017e05e805f02f501263b5804918ea19fc1dd405f80d219ac0c18ae723ee017a05ec0bd18ce151c39683c0817b0e6c01085450a8e14d428d824f0ab220e43f3819302c2268c30983f507ee0f641ed8266813f15142a3809f0e5a00b47d18106813f0c547d18228811b023457240979db601a2046cfe107bd019610d8cd8805f0bec017403982fa0524032401583e60d72009c1d10066004c7598001002a186c0c44015806607440098eb3017a041404f800101b215bc2b98567004204ac0c440138066157c2b38097002a15542f9808d0ade15cc0e88bdf0072037c31d82831bde05ac07e80128073023412a856f0ae6159c01984790c3600e200ac0bd006617d4046856f0ae6159c080811d0042442c0198015013e04ae0cb8372823b047401941018066040408ec61b0081040601985f30ade15cc2b3810101be042e0e880330e4e18ec0d9410183a2077c01940fd832e05ba01cc03903b200ca07bc1e501bd02f601981d1017a15bc2b38509002502f62b785730ace02f201cc08d03a200e4759825680730234184825701ee00e207dc1a7000100e60e8808f006617cc00081a700560a8c01c849b023a396c73940f7806600040c4872701bd00e601c8573011e16847be40f59bb20e6a076c3e1018d030e01081290b31019e019802d012609dc03381bd07da054c1318eb30186010c075cf8d0aee0e6a061c02d00ce06f401982630042030c0b8808d06f1039e2e28068818700b403381bd0066098c10c8eb302a6039c016803300ce06f413181531f1a00b40198067037a054c07b80c301d6151c89040e780420f1c2cf81c712f5019e030800100ce0622061c0c10095019e0308033005a024c70080c300ce039c05b803d05a603b410c869107660f642ed835c81db018401680330126039c05b803d05a602d4061848507b20ed41a2868d0095039e0308033018607342b3855f131203dc13b802b0086039c19c8f8d05a6476c34683d9076a0d12033c0610066030c4c481cd01ee09dc01582d1082e03b402183391f1a476c24183d900ce06ba076c02d016a00cc4d892370735030e06180eb8296012a061c1cd0abe15bc2b3802d006626c413b851700d2024c70091f505ca03ac2de880101da0eac00083a30226111c24092090462030a076c243048e0e6c93383aa81d707342af856f0ace00b401989b104ee145c0498e01013220d4120876909c605fc1cd40e989a6050448640b386a603a2054c3b5039d029e1db83b1187e085c610408780862d0a037c4e109a238ac253406d8f963632023cd7d076a3612012c0fb035d00060368025000200f420a8595071a02d411980b71c2e024404a805d008e221a02ec62f1bb60754043404780de0092000c06d004a011c02e81870002068401d8597024200ac1cd80858c7604f40d88113081e077c4bf80b70e3e2f740e1400180da009402e81870006021439380010396103c0b7903b03ca00e405382d102c5029e16c8e4d050900a6162817e800300940368e6b004a01740c380850e4e1c7c036863b008e000c1ba8261058e007c6ed8eeb045a45340ee80ed074a00043c8879d00520812042c05d052101d601d8887016d0176023802500da02141ec8485239601d405f81cb216e0e0a023c1af03c600942db806c804b00941d540458a4200ac0c54025821a00bc0128021030a02cc02280a700d90096017806d004a010c02e8047070601d41ec405d805e0094021806d000602fc02e4025805e01b401280a90d261a442ed8002815302a4019802f008902a6012802f00da01d47b28e2a80eb072c05f87c6805f00bc2418485004b01b403a802500ff0e0c811834280eb00f47188100805f01fc010807500da061c00181e7005d01fe036810d0042184c03f80a90902061c09a839a815302dc04980a78c0200ca03fc06d007602bc01c81bd133e057412640758066043403680750f6e00bc0c3405d87fe0f62012c3d900ba00941ec406d80fe029c08681e9015203ac1ec80f505ee01b48bf83d50d1a0a7414b406d814e0bdc054810d0042184407e8c8d00da042c0968ae5014e043430880eb000a2ae2085c54704e503f6053810d00fe008430980f501d6121c27780f101ae042a075c07f022a01fc242802100fe11ec24280a9014e00b4181810d01d603f40958ec1044e01d470e814c81fb03ac03f847b090a02a4053802d060604340fa81e700ea05342fe8227041205147dd40eb814e0434309807f090200b418180eb157e03c4125807503ea03f2085c18d142903f60538381005903ae053810d0c26184403f8485090202a401684fd0302481456340a9814e0434181807f015203d424283c3004201d412580f08153029c0168e3100fe0e6c0028136814f029c0e880f501d625c407583d901520092075c0f1014e034407a807f090a07442cb84810c5a0ddc31780eb1c66061c7cd839b0206052a054c0f5014e074403f868901fa02a42b381f50bbd040e06a81752472032c11240fd81ea1a2405387f903a103d608a807e81d71cb40c340a98b161a24240862c814f3ed4078409b8a8e47d41394083832a029a03fc1e9013606ba017c02f0042092411e802f000607ec01d807f021a0adc207863b0c9101fe017800303f6))) (q (q (ReplayFast.packedGroup 6 0x4600280ad001209dc006801723ea004413580fb087a069c0014017800a002400680330ae237c413980ff034e04240004011800a02bc006849b001202b404d9021058202e4108839a8013001400880ad07f2004400280091f82007a008c005001200c405b8e171f82003416382611bde1c7c06f4009800a0044735800880230e9c1194009800a005c13c80090022189405b803b07061a1c34580da8023001400b827907b20044207815b002e0f640108011003e01a42e28005015e003420780450242189c13c8727010a0a940948cb51432180419f40118042002400b8001000a02dc6ed803b07b201a48a685c520c500260028009015a004407b8005015a00444438091011e025400681210b2e00ac83a8f9b01d238ca008c887000a023c05680090022005c13c8001001a1884345835f01be360c00c8005015a022c17884db02c100662e484d10099005e0028017082a0e3401e8595046602dc70b80950122221c242805c802f00147358017000a006438487070e3e037c0d082bd1795006600b80050c0200340008005058e098400f8eeb045a10cc1788998802f003400280b107a60ea4082840f090a25fc6ed801706a6006c00c809903b600a41cd401b8a621c140ea81790b2e00e200bc00507a6103c2428ddb075202c473580170e3e07542cb80de802f001420784851bb640ec00680170033050400d4017800a121408280b101be0e6c0bf834d021500160028303002e0094006839b0aae0064139859b225a084c04e81670c320acc07840198736001417b8303004a084c006870523da47d438e81370c32004400c8bf5022203c426883c501c2416408389a3003a0e3c213401d8782064c5514005804a001401f8625090200741cd403f800a00fc0128597001a3e6c0248485028218b483b87090bea0344299839b009601f43d9404b81e205d4081816d04490126002803f073600942cb821300921a2c3169077090e17d406b84af0f6603c2024d1190635001601f80250b2e084c0068115022202cc01a87b300fa034418d837707361c7c06b80c9066600140ba8137075d00fe1cd80250b2e084c006855701aa48dc08880f101de42a401a87b318d215b409b84d709c2138c7cd85bb07260952012c365059e00b40e8800d097e1c7c1a7401d803a04da00dc03b024200ac8de400d8a8e009402d803f0756146c00d8303088e1974088800d0041006e02d8547004a012c2a28fa3007e01241f683ab0342111c05b801b07b201f403780510735006e2a3805b00fe012c81180250a8a3e8c01f804900d207cc20b801b00050126223800107a60f640369023014e0a0201fc3ab00b615142a3804b1f460094854803f07b20124036c00100da0ecc0ce406d98b608846c04049a152111c03a403f80960eac2a285471f46009428d803f017e00841b98eb1018500fe02590a90002164402d85450a8e3e8c012870f0f8e06d417b803f0e52041c0248abf18b60fac630405b8a8a151c02580250a361cb4399805b035e02d403683d9035e3e8c223831b20ee020434a8eef0bb6180c0b9844e81030c6c12580f280db11ac2308ac080b7012c396802500b601b40f9831b088e3ed4087406d80961cb402d85971c720c6a02dc04b0b2e1cb42a285471f46009428d803b17963d8c02d808107b207cc097405b888e00847cf844106e5012e01284470a8e146c02d802d009609dc0338033016a05bc4bf81530126008c08981bd007a0b4c00683b302360f6405f814e80b71cb40c8402f87b20f2c22f8ac0801b0dcc12580d7001a06ea012c02f0146027c01685450a8e00bc04f80a30e1e0bdc01280830e520fb4854802101460c0c7d181a101c601b41c4805b03762afc0769059020d01b67d1806d0219020e01780a3013e0bdc39485450a8e3e8c3878001044201b66cb8049023e357c13e82a505b101261108d971b0232ac144813305b20a4c6af4025805e028c04f82f70a8a151c7d180490d1a01a404180010442067403680248107028c041848507aa0f6486e85cb03e6105a041c1af01060d5a04fc02f01461cb4054809f0f2e0c52054c72d005e028c2a285471f460c5204fc02f0e5a028c18a802f0e5a012405185471b06027c0dc831a813f00bc39680490146151c18d8c2f1b2641dc1da802587b212140124049815600bc0518122805f151c0178049013e02a4052802f0092027c05480ab8e5a362a054c547016a151428f8109020a05e4216843301521cb4735838d1b06037c0458601075102a6000854700fe1ca40549023035205740cf40a9800206f40ac806702ba0b641438c90814b086481180a8813f00bc09f4049875601242a28547005a3e8c62d80a50042048c017853501562a8c1e8800b013e14541ec883908f61f9c79184348157184c1e840a58a8a0eac0248123090a00bc2a3808a80930eac2a285470e5a31d418d831503723e8c83b859718ee31cc24283d9076a02ac607402f875601242a2802f0e5a1ccc1c6818705f60bc416c80a5054a05cc54840a59cd6037a017c547014a08640338033033600bc16c40a58a8a151c7d190230686073c39480a501520424017800105b20bc4152819f093e2a42054c1e11b0d017e08484850d1a00040d483d901520a02024c0bd0426017c3b580490e660bda02fc5350a8a02f4034874500be156441b8e9318ba) (ReplayFast.packedGroup 6 0xf440058539002e028c21a802107b6445c7409011106e20e42de88130fce0fcc1fb836f0e220314066803680673a14217401780020f44002808d0016005c0579225085d005e005809f002e0084041839a800f001c69a400d80d204fc2178157001a04e405a83ef001600041e885391db6008422e808302f214bc22380a4801b000409f908d247200cc005800d00120084039403d812602fa010c001004100a6002802901190076041801c8073264c25e89ac80430f442258434802f0004002801701ca17ac091400f801e008201bc0b3004100ce06e8020804f19ac02a401d80a6008200dc66b00b5004e3b5802080231a2c010400d8d0a0082004c67d0041000608b80050002025402e829080030034008801b0002004c0a5800901aa0072004c01b0022052c00480d8803b035c2e086d3073e41aa006c009083a004400d8001001a052c18d40118022006e0048043083a188c00980a122320222008c0090736155410980130022027c050808b010200dc01183e10032126c0b380c701f2104403a40118012000420e8011001a0742008c009004210741cd80010026006c041806d0021006e004809e8033013c0408397004500362fb80c300ca033c0064011808e11a42298acc8003002400980010086107400881d11c46027a008c0010012010c20e861d0c46004c008831b23c6011404d803b063d0046711801918f10006002808d0012004c01080010022006c03d802705fe034c6318d8f042a09bc0618d2a8037004c00480010022012c322806d0be202dc0e8807904110046004841d005a0c0c05e8e2b04960062000c021000a02343088001083a0c0c091810d0066006c12582ff00bd00060108005011a162c0248063004e074485480010052034c1bf8c628013002400e8051007a00e43c380110191014600e8009000a023400980210c2201446c38049004e011a028c01d002600840268005011a1844004807d00be199c02481771a510136002808d00520bfc01d80b0808f001404682011b120bfc069401d803a0174100401d801201f404c801d0086011c04e90a9002209dc07540479d6602aa00ec021000a02343088009003a0bfc086858b009641aa00ec0d1004100260048021000a0234308801d008e10540738d8c808f007402e81d68013010c0048eb30086004c03e804d00120264023805d00e20e6c6ec802303460bb445e404d86a6199c3484047808e002200ec01d0086026c01d804781b6010602e8002803b026400e8051082a00240238eb3005e013200ec02100ba0072009c39b0026019c04780ab00e201dc04f8005011e01f46ec92b50046068c0d0914b0081004e002801300420154060807d01ae0174700801d00da037a033c417011e01a4009800500ce021c08c86970706036c5e5801a810f19545ef834d24422f9c05e8dcb0bee0bf421d80870ba5036e34b90030705019e0028021018244fa009c067002642a4055405f801611a401381c08027162c008805f00c6004a033c0db01c2019c0fc80fa81c307d406dc0db0f8e032603381a70191036e20e8e2b0059036617b806d06290036072800d07620aea022c03f008a0312042c3a1010a10fa06bc2bf0d2a008200cc03b003103562ca858f0179034e1f7863d08690346234800a818f0c0c0638811080a150c05090870179033e2ca805e819b00ec00140c980060e0a061c59700c5003e32b800e808f13442708046817f020c04e40938126008205ec1710d22008205cc74f00d102de1ee80a4816b023c84e40b38d2a190c02340a7811e029c1a688248163000c0c3409b81360312057c09b004102b632b80208157017400040a9800a0232053c34d011e05fa052c1bf087d028608a81ae813f04440d7409d822606ba01fc03f035d026e0e481ae807700ec0d7402f805e06ba04cc0af035d025624181ae812711f40d74091821206ba03bc077035d023e06a81ae80e301c40d7408b819e06ba042c0d3035d020e06b81ae810303240d7407d815a06ba03cc0cd035d01d600281b680e702940914055800a0152037c1670249018e002806280db001419e4065800a3aa202fc0050c550176002818880b700143174051800a0f22025c005122901260028986808f0f3c1ec404586f60f6201fc07907b100f62ed83d8807701f41ec40398baa0f62019c3c707b100be03983d8805713f41ec402985fe0002012c66b0181007e0a38164803b0614086401b8142006608781ae802f066410040118d0e0e0a002c005075500261e983d9001200440238c2880230ec41db8c2680130f4c00483d8801b09fc0328c5a8013361461583b31afd00160028009002e00cc00d81090002069c15280050012005c00d810900020064019803b00220d8c00681a7005646f438e91bb003a1c140a5401d8022002400b80331f46006c00c805f0009006e0028009002e00cc01d8011016e3d8c4bf8277110e029400d8021003a00cc01d80b703e63f0a00ecf6500de013200dc02f1df20dca00cc011001201fc00240178012001400881532046000403381a68023002400280ad0022019c00d80050032120c010848107b200240088067002e000403485c50c020a0200cc017001200140578277022600640d8839a80370a9c04d40198012004403385630735005e004801100ce0014056827702123acc26480f50879)) (q (ReplayFast.packedGroup 4 0x1404686fb1a0a02bc026809e801b024c01e809f00620e1c00681790a5e0212007c17b000f00040038160801b0e1c0e140078736001c006800f011e3764049803d015a027c0188dcb12090036005800d002e024c041803d1bb200c400e87bf106e064c74985b9115e264c48283210c6a02e200ec0830126002c052852f07ca201c2bb4017800e003a006c007001a020c007c5b100150036003809f01262b5404f8093149a111c29c8097085d001e00380bb001a027c05787bf106e3a4c005842f00d23fec2dc400d8016001c05d800d012200a2006c44b001a02746c5803b0081001e225800b000e02bc0c9839b0072023c643400d89e2027c051802a80170e6c000800b086613d4006815107a2003c2238093015e386c21a883707b6001c1c887d110263a4c2158635006604e405380690196080c1f7400f8002002c21984f5002e028c0a183d1001a00840158435010600f400e8dd90062003c00f402b8f7e20ec40488390fce20dc409845d0a720f6c0038fa907ee02ec31a8605013a42d405e40218002002c21984f507a214e40068151005e10d488b883b101e01a403580211be600ac0c740218002002c01783d1086613d421a91170a7200340a8802100d60232017c0170286020c01e80a51bb200c401786328043000400681510dba) (q (ReplayFast.packedGroup 3 0x1d74001809f00220054016400380022e8401880031bb201c402c92b50655001e000842f00160014009808d05e600340038ba100620b8402b81a519d60cbc45e4007801a00141098007006a00641704007805a07442fb800908ce029c1044005800e05ec000800715822b9c00280bb0016020c0478acd14a20f6c19086410172225c44c87a3102e1f0c0d584311a6a111c26184bb009a020c5668ae7011e294432083210116020447080bb0142018401d803f134a0064011823f02be07f4093806f060900160038ae7000e002c0078317000a42742178e4714fd0036014800a800b000400588e1001a2b3418b8ac114a2) (ReplayFast.packedGroup 2 0x2a43878007000a000c000807e8007009c00140078002006c0014005804a000e08b839b001610bc00182f30151000e0c3800d001210bc002801300160234179800706960d343ae8003002a03e2004c00d085e0014009800b011a0bcc003834b069a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29203 : (runProg 6 (evenMask 217) (s29203,get4 s29203 0) p29203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h24 h64 h76 h78 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1045 22),(R (R Z5050 u76 76) u112 112),(R u22 Z1045 22),(R u22 Z1045 22)⟩,⟨Z1976,(R Z6597 u64 64),Z1976,Z1976⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z189 u76 76),Z3868,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1316,(R (R Z5134 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2088,(R (R Z7095 u24 24) u88 88),Z2088,Z2088⟩,Z2871⟩,⟨⟨(R u16 Z371 16),Z4246,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u22 Z1537 22),Z5222,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u45 Z2297 45),Z7493,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u45 Z3121 45)⟩,⟨⟨Z776,(R Z4873 u124 124),Z776,Z776⟩,⟨Z1774,(R Z5662 u93 93),Z1774,Z1774⟩,⟨(R u49 Z2525 49),(R (R Z7669 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1115 22),(R (R Z5071 u14 14) u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1994,Z6811,Z1994,Z1994⟩,Z2771⟩,⟨⟨Z244,(R (R Z3980 u14 14) u78 78),Z244,Z244⟩,⟨(R u92 Z1345 92),(R (R Z5150 u14 14) u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2176,Z7221,Z2176,Z2176⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z446 65),(R Z4712 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1581,Z5257,Z1581,Z1581⟩,⟨(R u109 Z2319 109),(R (R Z7570 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3189⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4914 u14 14) u76 76) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),Z5798,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2578 49),Z7697,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1185,(R (R Z5102 u14 14) u78 78),Z1185,Z1185⟩,⟨Z2046,(R Z6883 u64 64),Z2046,Z2046⟩,Z2807⟩,⟨⟨Z317,(R (R Z4138 u14 14) u78 78),Z317,Z317⟩,⟨(R u92 Z1387 92),(R (R (R Z5167 u14 14) u78 78) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2222 43),(R Z7289 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2989⟩,⟨⟨(R Z509 u76 76),(R (R Z4759 u14 14) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1606,Z5339,Z1606,Z1606⟩,⟨(R u45 Z2337 45),Z7607,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3208⟩,⟨⟨Z954,(R Z4945 u76 76),Z954,Z954⟩,⟨Z1869,(R (R Z6124 u24 24) u88 88),Z1869,Z1869⟩,⟨Z2636,(R Z7781 u64 64),Z2636,Z2636⟩,Z3536⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨Z1267,(R (R Z5118 u14 14) u78 78),Z1267,Z1267⟩,⟨Z2062,(R (R Z6978 u24 24) u88 88),Z2062,Z2062⟩,Z2835⟩,⟨⟨Z343,(R (R (R Z4170 u14 14) u78 78) u112 112),Z343,Z343⟩,⟨Z1471,(R (R (R Z5183 u14 14) u78 78) u112 112),Z1471,Z1471⟩,⟨(R u107 Z2239 107),(R (R Z7431 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z618,Z4798,Z618,Z618⟩,⟨(R u92 Z1664 92),(R Z5535 u93 93),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u113 Z2508 113),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3258⟩,⟨⟨Z993,(R Z5013 u76 76),Z993,Z993⟩,⟨(R u109 Z1925 109),(R (R Z6452 u24 24) u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2678 u124 124),(R Z7842 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1091 u86 86),(R (R Z5059 u14 14) u78 78),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1982,(R Z6650 u64 64),Z1982,Z1982⟩,Z2742⟩,⟨⟨(R u1 Z195 1),Z3876,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1326,(R (R (R Z5138 u14 14) u78 78) u93 93),Z1326,Z1326⟩,⟨(R Z2097 u112 112),(R (R Z7114 u24 24) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2878⟩,⟨⟨Z392,Z4448,Z392,Z392⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5230 u112 112),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2301 45),(R (R Z7503 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u16 Z785 16),Z4885,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1780,(R (R Z5714 u93 93) u124 124),Z1780,Z1780⟩,⟨(R u49 Z2532 49),(R (R Z7675 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1159,(R (R Z5076 u14 14) u78 78),Z1159,Z1159⟩,⟨Z2006,(R (R Z6823 u24 24) u88 88),Z2006,Z2006⟩,Z2781⟩,⟨⟨(R u22 Z266 22),(R Z4040 u124 124),(R u22 Z266 22),(R u22 Z266 22)⟩,⟨(R u92 Z1349 92),(R (R (R Z5154 u14 14) u78 78) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2195,(R (R Z7233 u24 24) u88 88),Z2195,Z2195⟩,Z2946⟩,⟨⟨Z469,(R Z4739 u76 76),Z469,Z469⟩,⟨Z1585,Z5276,Z1585,Z1585⟩,⟨(R u109 Z2323 109),(R (R Z7574 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3196⟩,⟨⟨(R u22 Z894 22),(R (R (R (R Z4918 u14 14) u76 76) u78 78) u124 124),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1840,Z5819,Z1840,Z1840⟩,⟨(R u113 Z2602 113),Z7709,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1189,(R (R Z5106 u14 14) u78 78),Z1189,Z1189⟩,⟨Z2050,(R (R Z6934 u24 24) u88 88),Z2050,Z2050⟩,Z2816⟩,⟨⟨Z328,(R (R (R Z4146 u14 14) u78 78) u93 93),Z328,Z328⟩,⟨(R u92 Z1395 92),(R (R Z5171 u14 14) u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2226 107),(R (R Z7411 u24 24) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1616,(R Z5363 u93 93),Z1616,Z1616⟩,⟨(R (R Z2381 u78 78) u112 112),Z7618,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R Z3232 u64 64)⟩,⟨⟨Z968,(R Z4967 u76 76),Z968,Z968⟩,⟨Z1880,(R (R Z6186 u24 24) u88 88),Z1880,Z1880⟩,⟨Z2647,(R Z7786 u64 64),Z2647,Z2647⟩,Z3563⟩⟩,⟨⟨⟨Z161,Z3842,Z161,Z161⟩,⟨Z1290,(R (R (R Z5122 u14 14) u78 78) u112 112),Z1290,Z1290⟩,⟨Z2066,Z6988,Z2066,Z2066⟩,Z2839⟩,⟨⟨Z349,(R (R Z4176 u14 14) u78 78),Z349,Z349⟩,⟨Z1489,(R (R (R Z5187 u14 14) u78 78) u124 124),Z1489,Z1489⟩,⟨(R u43 Z2243 43),Z7437,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u109 Z659 109),Z4826,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5550,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7655 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3263⟩,⟨⟨Z1018,(R Z5020 u76 76),Z1018,Z1018⟩,⟨Z1943,(R (R Z6464 u24 24) u88 88),Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R Z7852 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1101 22),(R (R Z5063 u14 14) u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1986,(R (R Z6736 u24 24) u88 88),Z1986,Z1986⟩,(R u22 Z2749 22)⟩,⟨⟨(R u65 Z225 65),Z3880,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1334 92),(R (R (R Z5142 u14 14) u78 78) u93 93),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7190 u24 24) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2889 u88 88)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4520 u93 93),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1573,Z5240,Z1573,Z1573⟩,⟨(R u45 Z2309 45),(R (R Z7510 u24 24) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3176⟩,⟨⟨(R u16 Z795 16),(R (R (R Z4905 u14 14) u76 76) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u43 Z1789 43),Z5757,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R (R Z7680 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3721,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1163,(R (R Z5080 u14 14) u78 78),Z1163,Z1163⟩,⟨Z2021,Z6830,Z2021,Z2021⟩,(R Z2785 u86 86)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z4051 u14 14) u76 76) u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1353,(R (R Z5158 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2203,Z7239,Z2203,Z2203⟩,Z2958⟩,⟨⟨(R Z480 u14 14),(R Z4749 u76 76),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1589,(R Z5293 u112 112),Z1589,Z1589⟩,⟨(R u109 Z2327 109),Z7579,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3200⟩,⟨⟨(R Z930 u86 86),(R (R Z4926 u76 76) u93 93),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1849,(R Z5838 u112 112),Z1849,Z1849⟩,⟨(R u113 Z2612 113),Z7769,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z5110 u14 14) u78 78) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2054,Z6963,Z2054,Z2054⟩,Z2820⟩,⟨⟨Z332,(R (R Z4151 u14 14) u78 78),Z332,Z332⟩,⟨(R u92 Z1441 92),(R (R (R Z5175 u14 14) u78 78) u124 124),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2230 107),Z7420,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2997⟩,⟨⟨(R u107 Z551 107),(R (R Z4767 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1620 u93 93),Z5389,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7626 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3237⟩,⟨⟨Z980,(R (R Z4991 u76 76) u93 93),Z980,Z980⟩,⟨Z1885,(R (R Z6304 u24 24) u88 88),Z1885,Z1885⟩,⟨Z2661,Z7791,Z2661,Z2661⟩,Z3572⟩⟩,⟨⟨⟨Z173,Z3858,Z173,Z173⟩,⟨Z1304,(R (R Z5126 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2072,Z7012,Z2072,Z2072⟩,Z2846⟩,⟨⟨(R u16 Z355 16),(R (R Z4184 u14 14) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u22 Z1521 22),(R (R (R Z5191 u14 14) u78 78) u124 124),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u43 Z2247 43),Z7459,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z750,(R (R Z4854 u93 93) u112 112),Z750,Z750⟩,⟨Z1742,Z5590,Z1742,Z1742⟩,⟨(R u113 Z2516 113),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3305⟩,⟨⟨Z1025,(R Z5032 u76 76),Z1025,Z1025⟩,⟨Z1964,(R (R Z6480 u24 24) u88 88),Z1964,Z1964⟩,(R u113 Z2708 113),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1105 22),(R (R Z5067 u14 14) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1990,Z6791,Z1990,Z1990⟩,Z2755⟩,⟨⟨(R u65 Z232 65),Z3884,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1340,(R (R (R Z5146 u14 14) u78 78) u93 93),Z1340,Z1340⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7201 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2893⟩,⟨⟨Z429,(R (R Z4544 u93 93) u124 124),Z429,Z429⟩,⟨Z1577,Z5249,Z1577,Z1577⟩,⟨(R u109 Z2314 109),Z7552,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z4910 u14 14) u76 76) u78 78) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),(R Z5791 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1168,(R (R Z5084 u14 14) u78 78),Z1168,Z1168⟩,⟨Z2038,Z6851,Z2038,Z2038⟩,Z2795⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z4126 u14 14) u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1375,(R (R (R Z5162 u14 14) u78 78) u124 124),Z1375,Z1375⟩,⟨(R u43 Z2211 43),Z7263,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2971⟩,⟨⟨Z505,(R (R Z4755 u14 14) u78 78),Z505,Z505⟩,⟨Z1597,Z5328,Z1597,Z1597⟩,⟨(R u45 Z2331 45),Z7600,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3204⟩,⟨⟨(R Z934 u86 86),(R Z4938 u76 76),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1858,(R Z5864 u112 112),Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z7774,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u88 88),(R (R Z5114 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2058,(R (R Z6974 u24 24) u88 88),Z2058,Z2058⟩,Z2828⟩,⟨⟨Z336,(R (R Z4164 u14 14) u78 78),Z336,Z336⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R Z5179 u14 14) u78 78),(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R u92 (R Z1463 u76 76) 92) u124 124)⟩,⟨(R u107 Z2235 107),(R (R Z7427 u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u107 Z558 107),Z4780,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u16 Z1628 16),Z5525,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2456 u64 64),(R (R Z7635 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3242⟩,⟨⟨Z986,(R (R Z5002 u76 76) u93 93),Z986,Z986⟩,⟨Z1889,(R (R Z6356 u24 24) u88 88),Z1889,Z1889⟩,⟨Z2670,(R Z7816 u64 64),Z2670,Z2670⟩,Z3579⟩⟩,⟨⟨⟨Z180,Z3862,Z180,Z180⟩,⟨Z1312,(R (R Z5130 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2081,Z7032,Z2081,Z2081⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u16 Z362 16),Z4232,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u22 Z1528 22),(R Z5197 u93 93),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u43 Z2251 43),(R Z7482 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3105⟩,⟨⟨(R Z772 u80 80),Z4868,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1768,Z5617,Z1768,Z1768⟩,⟨(R u113 Z2520 113),(R (R Z7665 u24 24) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R Z3314 u112 112)⟩,⟨⟨(R u92 Z1035 92),(R (R Z5044 u76 76) u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1969,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1969,Z1969⟩,(R u113 Z2718 113),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u22 Z1051 22),(R Z5052 u76 76),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1979,Z6616,Z1979,Z1979⟩,Z2731⟩,⟨⟨(R Z191 u76 76),Z3873,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1317,(R (R (R Z5135 u14 14) u78 78) u124 124),Z1317,Z1317⟩,⟨Z2091,Z7098,Z2091,Z2091⟩,Z2872⟩,⟨⟨Z380,Z4248,Z380,Z380⟩,⟨Z1558,Z5223,Z1558,Z1558⟩,⟨(R u45 Z2298 45),Z7497,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u16 Z782 16),Z4875,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1775,(R Z5701 u112 112),Z1775,Z1775⟩,⟨(R u49 Z2526 49),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u22 Z1117 22) u24 24),(R (R Z5072 u14 14) u78 78),(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,⟨Z1995,Z6812,Z1995,Z1995⟩,Z2772⟩,⟨⟨Z247,Z3984,Z247,Z247⟩,⟨(R u92 Z1346 92),(R (R Z5151 u14 14) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2177,(R Z7226 u64 64),Z2177,Z2177⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z449 65),(R Z4724 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1582,(R Z5258 u93 93),Z1582,Z1582⟩,⟨(R u109 Z2320 109),(R (R Z7571 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3191⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4915 u14 14) u76 76) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z5803,Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z7700,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1186,(R (R Z5103 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2047,(R (R Z6889 u24 24) u88 88),Z2047,Z2047⟩,Z2809⟩,⟨⟨Z320,(R (R Z4140 u14 14) u78 78),Z320,Z320⟩,⟨(R u92 Z1388 92),(R (R Z5168 u14 14) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2223 43),(R Z7291 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2990⟩,⟨⟨(R Z510 u78 78),(R (R Z4760 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1607,(R Z5347 u112 112),Z1607,Z1607⟩,⟨(R u109 Z2360 109),(R Z7611 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3209⟩,⟨⟨Z959,(R (R Z4947 u76 76) u112 112),Z959,Z959⟩,⟨Z1875,Z6138,Z1875,Z1875⟩,⟨Z2639,Z7782,Z2639,Z2639⟩,Z3540⟩⟩,⟨⟨⟨Z158,Z3829,Z158,Z158⟩,⟨Z1279,(R (R Z5119 u14 14) u78 78),Z1279,Z1279⟩,⟨Z2063,(R (R Z6979 u24 24) u88 88),Z2063,Z2063⟩,Z2836⟩,⟨⟨Z345,(R (R (R Z4171 u14 14) u78 78) u112 112),Z345,Z345⟩,⟨Z1477,(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),Z1477,Z1477⟩,⟨(R u107 Z2240 107),(R (R Z7432 u24 24) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u45 Z634 45),Z4814,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z5537 u93 93) u112 112),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R (R Z7652 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3260⟩,⟨⟨Z999,(R Z5015 u76 76),Z999,Z999⟩,⟨(R u109 Z1930 109),(R (R Z6458 u24 24) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2679 u124 124),Z7844,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R Z5060 u14 14) u78 78),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1983,(R Z6710 u64 64),Z1983,Z1983⟩,(R u22 Z2743 22)⟩,⟨⟨(R u1 Z200 1),Z3877,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1327,(R (R (R Z5139 u14 14) u78 78) u93 93),Z1327,Z1327⟩,⟨(R Z2099 u112 112),(R (R (R Z7117 u24 24) u64 64) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2880⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4460 u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5234,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2306 45),(R (R Z7504 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z786 16),(R Z4894 u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1781,(R Z5716 u93 93),Z1781,Z1781⟩,⟨(R u113 Z2549 113),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1160,(R (R (R Z5077 u14 14) u78 78) u93 93),Z1160,Z1160⟩,⟨Z2017,(R (R Z6824 u24 24) u88 88),Z2017,Z2017⟩,(R Z2782 u86 86)⟩,⟨⟨(R Z269 u14 14),Z4044,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1350,(R (R Z5155 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2199,(R (R Z7234 u24 24) u88 88),Z2199,Z2199⟩,Z2947⟩,⟨⟨Z474,(R (R Z4746 u76 76) u112 112),Z474,Z474⟩,⟨Z1586,(R Z5280 u112 112),Z1586,Z1586⟩,⟨(R u109 Z2324 109),(R (R Z7575 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3197⟩,⟨⟨Z907,(R (R (R Z4919 u14 14) u76 76) u78 78),Z907,Z907⟩,⟨Z1841,(R Z5828 u112 112),Z1841,Z1841⟩,⟨(R u113 Z2603 113),(R Z7711 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3789,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1190,(R (R Z5107 u14 14) u78 78),Z1190,Z1190⟩,⟨Z2051,Z6938,Z2051,Z2051⟩,Z2817⟩,⟨⟨Z329,(R (R (R Z4148 u14 14) u78 78) u93 93),Z329,Z329⟩,⟨Z1404,(R (R Z5172 u14 14) u78 78),Z1404,Z1404⟩,⟨(R u107 Z2227 107),Z7412,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u43 Z528 43),(R (R Z4764 u14 14) u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1617,(R (R Z5368 u93 93) u112 112),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7620,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z969,(R (R Z4968 u76 76) u93 93),Z969,Z969⟩,⟨Z1882,(R (R Z6188 u24 24) u88 88),Z1882,Z1882⟩,⟨Z2648,Z7787,Z2648,Z2648⟩,Z3566⟩⟩,⟨⟨⟨Z164,Z3847,Z164,Z164⟩,⟨Z1296,(R (R Z5123 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2067,Z7001,Z2067,Z2067⟩,Z2840⟩,⟨⟨Z352,(R (R (R Z4178 u14 14) u78 78) u124 124),Z352,Z352⟩,⟨Z1490,(R (R Z5188 u14 14) u78 78),Z1490,Z1490⟩,⟨(R u43 Z2244 43),Z7442,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3047 u124 124)⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4830,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5567 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7656 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3292⟩,⟨⟨Z1019,(R (R Z5024 u76 76) u112 112),Z1019,Z1019⟩,⟨Z1955,(R (R Z6466 u24 24) u88 88),Z1955,Z1955⟩,(R u49 Z2688 49),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1102 22),(R (R Z5064 u14 14) u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1987,(R (R Z6781 u24 24) u88 88),Z1987,Z1987⟩,(R u22 Z2750 22)⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1335 92),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7191,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z2890 u88 88)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4524 u93 93),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1574,(R Z5242 u112 112),Z1574,Z1574⟩,⟨(R u45 Z2310 45),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 Z796 16),(R (R (R Z4907 u14 14) u76 76) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u43 Z1792 43),(R Z5779 u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2553 113),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1164,(R (R Z5081 u14 14) u78 78),Z1164,Z1164⟩,⟨Z2022,Z6848,Z2022,Z2022⟩,(R Z2786 u86 86)⟩,⟨⟨(R Z296 u86 86),(R (R (R Z4052 u14 14) u76 76) u78 78),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1358,(R (R Z5159 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2204,Z7240,Z2204,Z2204⟩,Z2959⟩,⟨⟨(R Z484 u14 14),(R (R Z4751 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1590,(R Z5303 u112 112),Z1590,Z1590⟩,⟨(R u109 Z2328 109),Z7580,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3201⟩,⟨⟨(R Z931 u86 86),(R Z4933 u76 76),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1850,Z5839,Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z7770,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),(R (R Z5111 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2055,Z6964,Z2055,Z2055⟩,Z2821⟩,⟨⟨Z333,(R (R Z4152 u14 14) u78 78),Z333,Z333⟩,⟨(R u92 Z1444 92),(R (R Z5176 u14 14) u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2232 107),(R (R Z7423 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u107 Z554 107),Z4768,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1621 u93 93),(R Z5516 u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7629 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3238⟩,⟨⟨Z983,(R Z4994 u76 76),Z983,Z983⟩,⟨Z1886,Z6306,Z1886,Z1886⟩,⟨Z2664,Z7792,Z2664,Z2664⟩,Z3574⟩⟩,⟨⟨⟨Z174,Z3859,Z174,Z174⟩,⟨(R Z1305 u93 93),(R (R (R Z5127 u14 14) u78 78) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2076,(R Z7021 u64 64),Z2076,Z2076⟩,Z2852⟩,⟨⟨Z357,(R (R Z4186 u14 14) u78 78),Z357,Z357⟩,⟨Z1523,(R (R Z5192 u14 14) u78 78),Z1523,Z1523⟩,⟨(R u43 Z2248 43),(R Z7460 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3076 u28 28)⟩,⟨⟨Z761,Z4859,Z761,Z761⟩,⟨Z1754,Z5594,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R (R Z7662 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u92 Z1029 92),(R (R Z5033 u76 76) u124 124),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1965,(R (R Z6484 u24 24) u88 88),Z1965,Z1965⟩,(R u113 Z2712 113),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1112 22),(R (R (R Z5068 u14 14) u78 78) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1991,(R (R Z6794 u24 24) u88 88),Z1991,Z1991⟩,Z2762⟩,⟨⟨(R u65 Z233 65),Z3885,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,(R (R (R Z5147 u14 14) u78 78) u93 93),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7203 u24 24) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z434 65),(R Z4640 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1578,Z5250,Z1578,Z1578⟩,⟨(R u109 Z2315 109),(R Z7566 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4911 u14 14) u76 76) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),Z5792,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R (R Z7685 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1170 u24 24),(R (R (R Z5085 u14 14) u78 78) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2041,(R Z6855 u64 64),Z2041,Z2041⟩,Z2796⟩,⟨⟨Z300,(R (R Z4128 u14 14) u78 78),Z300,Z300⟩,⟨(R Z1383 u28 28),(R (R Z5164 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2212 43),(R Z7264 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2978⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4756 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1603,(R Z5329 u93 93),Z1603,Z1603⟩,⟨(R u45 Z2332 45),Z7603,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3205⟩,⟨⟨Z936,(R Z4939 u76 76),Z936,Z936⟩,⟨Z1859,(R (R Z5984 u24 24) u88 88),Z1859,Z1859⟩,⟨Z2626,(R Z7775 u64 64),Z2626,Z2626⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R (R Z5115 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2059,(R (R Z6975 u24 24) u88 88),Z2059,Z2059⟩,Z2831⟩,⟨⟨Z340,(R (R Z4166 u14 14) u78 78),Z340,Z340⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R (R Z5180 u14 14) u78 78) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124)⟩,⟨(R u107 Z2236 107),(R (R Z7428 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u16 Z566 16),Z4782,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R Z5527 u112 112),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7636 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3244⟩,⟨⟨Z988,(R (R (R Z5007 u76 76) u93 93) u112 112),Z988,Z988⟩,⟨(R u45 Z1892 45),(R (R Z6402 u24 24) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2673,(R Z7817 u64 64),Z2673,Z2673⟩,Z3589⟩⟩,⟨⟨⟨Z183,Z3863,Z183,Z183⟩,⟨Z1313,(R (R Z5131 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2082,(R Z7036 u64 64),Z2082,Z2082⟩,Z2867⟩,⟨⟨(R u16 Z364 16),(R Z4234 u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u22 Z1530 22),Z5198,(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u43 Z2252 43),(R Z7488 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z773 u80 80),Z4869,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1770,Z5625,Z1770,Z1770⟩,⟨(R u113 Z2521 113),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R Z1038 u88 88),(R (R Z5047 u76 76) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1970,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1970,Z1970⟩,(R u113 Z2719 113),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1089 u86 86) u93 93),(R (R Z5055 u76 76) u124 124),(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨Z1980,Z6618,Z1980,Z1980⟩,Z2734⟩,⟨⟨(R Z192 u76 76),Z3874,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1324,(R (R Z5136 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2094,(R (R Z7109 u24 24) u88 88),Z2094,Z2094⟩,Z2874⟩,⟨⟨Z383,Z4421,Z383,Z383⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R Z5224 u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2299 45),(R Z7500 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u16 Z783 16),Z4876,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1777,(R Z5711 u93 93),Z1777,Z1777⟩,⟨(R u49 Z2528 49),(R (R Z7673 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3325⟩⟩,⟨⟨⟨Z35,Z3712,Z35,Z35⟩,⟨(R (R u22 Z1119 22) u24 24),(R (R Z5074 u14 14) u78 78),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z2002,(R (R Z6820 u24 24) u88 88),Z2002,Z2002⟩,Z2774⟩,⟨⟨(R u22 Z257 22),Z4020,(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R u92 Z1347 92),(R (R (R Z5152 u14 14) u78 78) u112 112),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2178,(R (R Z7229 u24 24) u88 88),Z2178,Z2178⟩,(R u113 Z2937 113)⟩,⟨⟨Z455,(R (R (R Z4733 u14 14) u76 76) u78 78),Z455,Z455⟩,⟨Z1583,(R (R Z5263 u93 93) u112 112),Z1583,Z1583⟩,⟨(R u109 Z2321 109),(R (R Z7572 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3193⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z4916 u14 14) u76 76) u78 78) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,(R Z5807 u112 112),Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z7703,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3437⟩⟩,⟨⟨⟨Z87,Z3767,Z87,Z87⟩,⟨Z1187,(R (R (R Z5104 u14 14) u78 78) u93 93),Z1187,Z1187⟩,⟨Z2048,(R (R Z6905 u24 24) u88 88),Z2048,Z2048⟩,Z2810⟩,⟨⟨Z324,(R (R Z4142 u14 14) u78 78),Z324,Z324⟩,⟨(R u92 Z1391 92),(R (R (R Z5169 u14 14) u78 78) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2224 43),(R Z7292 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2991⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4761 u14 14) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1608,(R Z5352 u93 93),Z1608,Z1608⟩,⟨(R u109 Z2361 109),Z7614,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3210⟩,⟨⟨Z960,(R Z4951 u76 76),Z960,Z960⟩,⟨Z1876,Z6174,Z1876,Z1876⟩,⟨Z2645,Z7783,Z2645,Z2645⟩,Z3543⟩⟩,⟨⟨⟨Z159,Z3830,Z159,Z159⟩,⟨Z1283,(R (R Z5120 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2064,(R (R Z6980 u24 24) u88 88),Z2064,Z2064⟩,Z2837⟩,⟨⟨Z346,(R (R (R Z4172 u14 14) u78 78) u112 112),Z346,Z346⟩,⟨Z1487,(R (R (R Z5185 u14 14) u78 78) u112 112),Z1487,Z1487⟩,⟨(R u107 Z2241 107),(R (R (R Z7433 u24 24) u64 64) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u45 Z637 45),(R Z4815 u93 93),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5541 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3261⟩,⟨⟨Z1005,(R (R Z5018 u76 76) u124 124),Z1005,Z1005⟩,⟨(R u109 Z1931 109),(R (R Z6460 u24 24) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2680 u124 124),(R Z7848 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1094 u93 93),(R (R Z5061 u14 14) u78 78),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1984,(R (R Z6719 u24 24) u88 88),Z1984,Z1984⟩,Z2746⟩,⟨⟨(R u1 Z206 1),Z3878,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1330 u28 28),(R (R (R Z5140 u14 14) u78 78) u93 93),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2100 u112 112),Z7137,(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2883⟩,⟨⟨(R Z401 u80 80),Z4464,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R Z5236 u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2307 45),(R (R Z7507 u24 24) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z787 16),(R Z4896 u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1782,(R (R Z5746 u93 93) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2550 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1161,(R (R Z5078 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2018,(R (R Z6825 u24 24) u88 88),Z2018,Z2018⟩,(R Z2783 u86 86)⟩,⟨⟨Z277,(R (R (R Z4049 u14 14) u76 76) u78 78),Z277,Z277⟩,⟨Z1351,(R (R Z5156 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2201,(R (R Z7236 u24 24) u88 88),Z2201,Z2201⟩,Z2949⟩,⟨⟨Z475,(R Z4747 u76 76),Z475,Z475⟩,⟨Z1587,Z5288,Z1587,Z1587⟩,⟨(R u109 Z2325 109),(R (R Z7576 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3198⟩,⟨⟨Z923,(R (R (R Z4920 u14 14) u76 76) u78 78),Z923,Z923⟩,⟨Z1843,(R (R Z5829 u112 112) u124 124),Z1843,Z1843⟩,⟨(R u113 Z2604 113),(R Z7726 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1191,(R (R Z5108 u14 14) u78 78),Z1191,Z1191⟩,⟨Z2052,(R (R Z6947 u24 24) u88 88),Z2052,Z2052⟩,Z2818⟩,⟨⟨Z330,(R (R Z4149 u14 14) u78 78),Z330,Z330⟩,⟨Z1412,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1412,Z1412⟩,⟨(R u107 Z2228 107),Z7414,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1618,(R Z5372 u93 93),Z1618,Z1618⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7622 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z972,(R Z4969 u76 76),Z972,Z972⟩,⟨Z1883,(R Z6230 u64 64),Z1883,Z1883⟩,⟨Z2651,Z7788,Z2651,Z2651⟩,Z3569⟩⟩,⟨⟨⟨Z166,Z3848,Z166,Z166⟩,⟨(R Z1301 u93 93),(R (R (R Z5124 u14 14) u78 78) u124 124),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2068,Z7002,Z2068,Z2068⟩,Z2841⟩,⟨⟨Z353,(R (R (R Z4179 u14 14) u78 78) u124 124),Z353,Z353⟩,⟨Z1519,(R (R Z5189 u14 14) u78 78),Z1519,Z1519⟩,⟨(R u43 Z2245 43),(R Z7443 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3073 u64 64)⟩,⟨⟨Z724,(R Z4838 u93 93),Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5577 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z7657 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3294⟩,⟨⟨(R u92 Z1023 92),(R (R Z5026 u76 76) u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1959,(R (R Z6476 u24 24) u88 88),Z1959,Z1959⟩,(R u49 Z2694 49),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1103 22),(R (R Z5065 u14 14) u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1988,Z6784,Z1988,Z1988⟩,(R u22 Z2752 22)⟩,⟨⟨(R u65 Z227 65),Z3882,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1336 92),(R (R (R Z5144 u14 14) u78 78) u93 93),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7193,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2891 u88 88)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4526 u93 93),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1575,Z5243,Z1575,Z1575⟩,⟨(R u45 Z2311 45),Z7531,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 Z797 16),(R (R (R Z4908 u14 14) u76 76) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u43 Z1802 43),(R Z5782 u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2554 113),(R (R Z7682 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1165,(R (R Z5082 u14 14) u78 78),Z1165,Z1165⟩,⟨Z2026,Z6849,Z2026,Z2026⟩,Z2787⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4116 u76 76),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1360,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1360,Z1360⟩,⟨Z2205,Z7246,Z2205,Z2205⟩,Z2962⟩,⟨⟨(R Z485 u14 14),(R (R Z4752 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1591,(R Z5305 u112 112),Z1591,Z1591⟩,⟨Z2329,Z7586,Z2329,Z2329⟩,Z3202⟩,⟨⟨(R Z932 u86 86),(R Z4935 u76 76),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1853,(R Z5843 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z7771,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3803,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5112 u14 14) u78 78) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2056,(R (R Z6971 u24 24) u88 88),Z2056,Z2056⟩,Z2822⟩,⟨⟨Z334,(R (R Z4156 u14 14) u78 78),Z334,Z334⟩,⟨(R u92 Z1450 92),(R (R Z5177 u14 14) u78 78),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u107 Z2233 107),(R (R Z7425 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2999⟩,⟨⟨(R u107 Z556 107),Z4770,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1622 u93 93),(R Z5521 u93 93),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7632 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3239⟩,⟨⟨Z984,(R (R Z4999 u76 76) u124 124),Z984,Z984⟩,⟨Z1887,Z6320,Z1887,Z1887⟩,⟨Z2666,(R Z7793 u64 64),Z2666,Z2666⟩,Z3575⟩⟩,⟨⟨⟨Z177,Z3860,Z177,Z177⟩,⟨(R Z1306 u93 93),(R (R Z5128 u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2078,(R Z7026 u64 64),Z2078,Z2078⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u16 Z358 16),(R (R Z4188 u14 14) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u22 Z1524 22),Z5194,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u43 Z2249 43),(R Z7467 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z764,(R Z4863 u112 112),Z764,Z764⟩,⟨Z1755,Z5597,Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R (R Z7663 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u92 Z1030 92),(R Z5034 u76 76),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1966,(R (R Z6486 u24 24) u88 88),Z1966,Z1966⟩,(R u113 Z2713 113),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3690,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1113 22),(R (R Z5069 u14 14) u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1992,(R (R Z6806 u24 24) u88 88),Z1992,Z1992⟩,Z2763⟩,⟨⟨(R u65 Z237 65),Z3886,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1342,(R (R Z5148 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2155,(R (R Z7215 u24 24) u88 88),Z2155,Z2155⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z437 65),(R Z4684 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1579,Z5251,Z1579,Z1579⟩,⟨(R u109 Z2316 109),(R (R Z7567 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3185⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4912 u14 14) u76 76) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),Z5796,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1171 u24 24),(R (R Z5086 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2043,Z6859,Z2043,Z2043⟩,Z2797⟩,⟨⟨Z310,(R (R Z4134 u14 14) u78 78),Z310,Z310⟩,⟨(R Z1384 u28 28),(R (R Z5165 u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2213 43),(R Z7271 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2979⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4757 u14 14) u78 78) u93 93),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1604,Z5333,Z1604,Z1604⟩,⟨(R u45 Z2334 45),(R Z7604 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3206⟩,⟨⟨Z941,(R (R Z4941 u76 76) u93 93),Z941,Z941⟩,⟨Z1862,(R (R Z6054 u24 24) u88 88),Z1862,Z1862⟩,⟨Z2628,Z7776,Z2628,Z2628⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1255,(R (R (R Z5116 u14 14) u78 78) u93 93),Z1255,Z1255⟩,⟨Z2060,(R (R Z6976 u24 24) u88 88),Z2060,Z2060⟩,Z2833⟩,⟨⟨Z341,(R (R Z4168 u14 14) u78 78),Z341,Z341⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R Z5181 u14 14) u78 78),(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R u92 (R Z1465 u76 76) 92) u124 124)⟩,⟨(R u107 Z2237 107),(R (R Z7429 u24 24) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u16 Z576 16),Z4783,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1652 92),Z5531,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2506 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3246⟩,⟨⟨Z989,(R (R Z5011 u76 76) u93 93),Z989,Z989⟩,⟨(R u109 Z1918 109),(R (R Z6404 u24 24) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2675 u124 124),(R Z7826 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3591⟩⟩,⟨⟨⟨Z186,Z3864,Z186,Z186⟩,⟨Z1314,(R (R Z5132 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2085,(R (R Z7070 u24 24) u88 88),Z2085,Z2085⟩,Z2868⟩,⟨⟨Z366,Z4240,Z366,Z366⟩,⟨Z1532,(R Z5203 u112 112),Z1532,Z1532⟩,⟨(R u107 Z2270 107),(R (R Z7489 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z774 u80 80),(R Z4871 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1771,Z5630,Z1771,Z1771⟩,⟨(R u49 Z2523 49),(R (R Z7667 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨Z1042,(R (R (R Z5048 u76 76) u112 112) u124 124),Z1042,Z1042⟩,⟨Z1972,Z6569,Z1972,Z1972⟩,(R u113 Z2720 113),Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1090 u86 86) u93 93),(R (R Z5057 u14 14) u78 78),(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨Z1981,(R Z6649 u64 64),Z1981,Z1981⟩,Z2737⟩,⟨⟨(R Z193 u76 76),Z3875,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1325,(R (R Z5137 u14 14) u78 78),Z1325,Z1325⟩,⟨(R Z2096 u112 112),(R (R Z7112 u24 24) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2877⟩,⟨⟨Z386,Z4423,Z386,Z386⟩,⟨(R (R Z1567 u86 86) u93 93),Z5225,(R (R Z1567 u86 86) u93 93),(R (R Z1567 u86 86) u93 93)⟩,⟨(R u45 Z2300 45),(R (R Z7501 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u16 Z784 16),Z4879,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1778,(R (R Z5712 u93 93) u112 112),Z1778,Z1778⟩,⟨(R u49 Z2530 49),(R (R Z7674 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,(R (R Z5075 u14 14) u78 78),Z1148,Z1148⟩,⟨Z2003,(R (R Z6822 u24 24) u88 88),Z2003,Z2003⟩,Z2777⟩,⟨⟨(R u22 Z263 22),Z4036,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u92 Z1348 92),(R (R Z5153 u14 14) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2179,(R (R Z7231 u24 24) u88 88),Z2179,Z2179⟩,Z2942⟩,⟨⟨Z459,(R Z4735 u76 76),Z459,Z459⟩,⟨Z1584,(R Z5267 u93 93),Z1584,Z1584⟩,⟨(R u109 Z2322 109),(R (R Z7573 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3195⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4917 u14 14) u76 76) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1838,(R Z5818 u112 112),Z1838,Z1838⟩,⟨Z2600,(R Z7704 u64 64),Z2600,Z2600⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1188,(R (R Z5105 u14 14) u78 78),Z1188,Z1188⟩,⟨Z2049,(R Z6916 u64 64),Z2049,Z2049⟩,Z2815⟩,⟨⟨Z325,(R (R Z4144 u14 14) u78 78),Z325,Z325⟩,⟨(R u92 Z1393 92),(R (R Z5170 u14 14) u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2225 43),(R (R Z7399 u24 24) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2992⟩,⟨⟨(R u43 Z519 43),(R (R Z4762 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1615,Z5362,Z1615,Z1615⟩,⟨(R u109 Z2363 109),(R Z7617 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3211⟩,⟨⟨Z967,(R Z4966 u76 76),Z967,Z967⟩,⟨Z1879,Z6176,Z1879,Z1879⟩,⟨Z2646,Z7784,Z2646,Z2646⟩,Z3560⟩⟩,⟨⟨⟨Z160,Z3831,Z160,Z160⟩,⟨Z1284,(R (R Z5121 u14 14) u78 78),Z1284,Z1284⟩,⟨Z2065,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2065,Z2065⟩,Z2838⟩,⟨⟨Z348,(R (R Z4174 u14 14) u78 78),Z348,Z348⟩,⟨Z1488,(R (R (R Z5186 u14 14) u78 78) u112 112),Z1488,Z1488⟩,⟨Z2242,Z7435,Z2242,Z2242⟩,(R u107 Z3044 107)⟩,⟨⟨(R u109 Z657 109),Z4825,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5546 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3262⟩,⟨⟨(R u92 Z1017 92),(R Z5019 u76 76),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1939,(R (R Z6462 u24 24) u88 88),Z1939,Z1939⟩,⟨Z2681,(R Z7851 u64 64),Z2681,Z2681⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1100 22),(R (R (R Z5062 u14 14) u78 78) u93 93),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1985,(R Z6730 u64 64),Z1985,Z1985⟩,Z2748⟩,⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1333 u28 28),(R (R (R Z5141 u14 14) u78 78) u93 93),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2101 u112 112),Z7158,(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R Z2888 u88 88)⟩,⟨⟨(R Z402 u88 88),(R Z4518 u93 93),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1572,Z5239,Z1572,Z1572⟩,⟨(R u45 Z2308 45),(R (R Z7508 u24 24) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3158⟩,⟨⟨(R u16 Z794 16),(R (R (R Z4904 u14 14) u76 76) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1784,(R Z5756 u112 112),Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R (R Z7679 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1162,(R (R Z5079 u14 14) u78 78),Z1162,Z1162⟩,⟨Z2020,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2020,Z2020⟩,(R Z2784 u86 86)⟩,⟨⟨Z286,(R (R (R Z4050 u14 14) u76 76) u78 78),Z286,Z286⟩,⟨Z1352,(R (R Z5157 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2202,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2202,Z2202⟩,Z2957⟩,⟨⟨Z479,(R (R Z4748 u76 76) u124 124),Z479,Z479⟩,⟨Z1588,(R Z5289 u124 124),Z1588,Z1588⟩,⟨(R u109 Z2326 109),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3199⟩,⟨⟨Z924,(R Z4921 u76 76),Z924,Z924⟩,⟨Z1847,(R Z5830 u112 112),Z1847,Z1847⟩,⟨(R u113 Z2605 113),(R Z7732 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,(R (R Z5109 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2053,(R (R Z6959 u24 24) u88 88),Z2053,Z2053⟩,Z2819⟩,⟨⟨Z331,(R (R Z4150 u14 14) u78 78),Z331,Z331⟩,⟨(R u92 Z1440 92),(R (R Z5174 u14 14) u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2229 107),Z7415,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u43 Z532 43),(R (R Z4766 u14 14) u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1619 u93 93),Z5381,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7623,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z979,(R (R Z4980 u76 76) u93 93),Z979,Z979⟩,⟨Z1884,(R (R Z6302 u24 24) u88 88),Z1884,Z1884⟩,⟨Z2660,(R Z7790 u64 64),Z2660,Z2660⟩,Z3570⟩⟩,⟨⟨⟨Z167,Z3854,Z167,Z167⟩,⟨(R Z1302 u93 93),(R (R Z5125 u14 14) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2069,Z7004,Z2069,Z2069⟩,Z2843⟩,⟨⟨Z354,(R (R (R Z4180 u14 14) u78 78) u124 124),Z354,Z354⟩,⟨Z1520,(R (R (R Z5190 u14 14) u78 78) u124 124),Z1520,Z1520⟩,⟨(R u43 Z2246 43),Z7453,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u16 Z732 16),Z4848,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1731,(R Z5580 u112 112),Z1731,Z1731⟩,⟨(R u113 Z2515 113),(R (R Z7658 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3299⟩,⟨⟨(R u92 Z1024 92),(R Z5028 u76 76),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1962,(R (R Z6478 u24 24) u88 88),Z1962,Z1962⟩,Z2705,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1104 22),(R (R Z5066 u14 14) u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1989,Z6786,Z1989,Z1989⟩,(R u22 Z2754 22)⟩,⟨⟨(R u65 Z231 65),Z3883,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u92 Z1337 92),(R (R (R (R Z5145 u14 14) u78 78) u93 93) u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7200,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2892 u88 88)⟩,⟨⟨(R u1 Z414 1),(R Z4532 u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1576,(R Z5247 u93 93),Z1576,Z1576⟩,⟨(R u109 Z2313 109),(R Z7545 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R (R Z4909 u14 14) u76 76) u78 78),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1807,Z5789,Z1807,Z1807⟩,⟨(R u113 Z2555 113),(R (R Z7683 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R (R (R Z5083 u14 14) u78 78) u112 112),Z1167,Z1167⟩,⟨Z2032,Z6850,Z2032,Z2032⟩,Z2790⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4124 u14 14) u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1371,(R (R Z5161 u14 14) u78 78),Z1371,Z1371⟩,⟨Z2206,(R Z7247 u64 64),Z2206,Z2206⟩,Z2965⟩,⟨⟨Z495,(R (R Z4754 u14 14) u78 78),Z495,Z495⟩,⟨Z1592,(R Z5306 u112 112),Z1592,Z1592⟩,⟨(R u45 Z2330 45),Z7597,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3203⟩,⟨⟨Z933,(R Z4936 u76 76),Z933,Z933⟩,⟨Z1856,(R (R Z5854 u112 112) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z7772,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u88 88),(R (R Z5113 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2057,(R (R Z6973 u24 24) u88 88),Z2057,Z2057⟩,Z2823⟩,⟨⟨Z335,(R (R Z4160 u14 14) u78 78),Z335,Z335⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R (R Z5178 u14 14) u78 78) u112 112),(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,⟨(R u107 Z2234 107),(R (R Z7426 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u107 Z557 107),Z4772,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1625,Z5524,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7634 u24 24) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3241⟩,⟨⟨Z985,(R Z5001 u76 76),Z985,Z985⟩,⟨Z1888,Z6342,Z1888,Z1888⟩,⟨Z2667,Z7803,Z2667,Z2667⟩,Z3578⟩⟩,⟨⟨⟨Z179,Z3861,Z179,Z179⟩,⟨Z1307,(R (R Z5129 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2079,(R Z7030 u64 64),Z2079,Z2079⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z360,Z4224,Z360,Z360⟩,⟨Z1526,Z5195,Z1526,Z1526⟩,⟨(R u43 Z2250 43),(R Z7473 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z767,Z4864,Z767,Z767⟩,⟨Z1756,(R (R Z5603 u93 93) u112 112),Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R (R Z7664 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨Z1031,(R (R Z5042 u76 76) u112 112),Z1031,Z1031⟩,⟨Z1967,(R (R Z6488 u24 24) u88 88),Z1967,Z1967⟩,(R u113 Z2714 113),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1114 22),(R (R (R Z5070 u14 14) u78 78) u124 124),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1993,Z6809,Z1993,Z1993⟩,Z2768⟩,⟨⟨(R u65 Z239 65),(R (R Z3978 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1344 92),(R (R Z5149 u14 14) u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2175,Z7216,Z2175,Z2175⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z440 65),Z4688,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1580,(R Z5253 u112 112),Z1580,Z1580⟩,⟨(R u109 Z2317 109),(R (R Z7569 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3186⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4913 u14 14) u76 76) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),(R Z5797 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1172 u24 24),(R (R Z5087 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2044,Z6865,Z2044,Z2044⟩,Z2805⟩,⟨⟨Z314,(R (R Z4136 u14 14) u78 78),Z314,Z314⟩,⟨(R Z1385 u28 28),(R (R Z5166 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2214 43),(R Z7286 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2982⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4758 u14 14) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1605,(R Z5335 u112 112),Z1605,Z1605⟩,⟨(R u45 Z2335 45),Z7606,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3207⟩,⟨⟨Z953,(R Z4944 u76 76),Z953,Z953⟩,⟨Z1863,(R (R Z6056 u24 24) u88 88),Z1863,Z1863⟩,⟨Z2633,Z7777,Z2633,Z2633⟩,Z3531⟩⟩,⟨⟨⟨Z139,Z3826,Z139,Z139⟩,⟨Z1266,(R (R Z5117 u14 14) u78 78),Z1266,Z1266⟩,⟨Z2061,(R (R Z6977 u24 24) u88 88),Z2061,Z2061⟩,Z2834⟩,⟨⟨Z342,(R (R (R Z4169 u14 14) u78 78) u112 112),Z342,Z342⟩,⟨Z1467,(R (R Z5182 u14 14) u78 78),Z1467,Z1467⟩,⟨(R u107 Z2238 107),(R (R Z7430 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z589 u28 28),(R Z4794 u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1658 92),(R Z5532 u93 93),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2507 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3252⟩,⟨⟨Z992,(R Z5012 u76 76),Z992,Z992⟩,⟨(R u109 Z1924 109),Z6420,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2676 u124 124),(R Z7832 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3593⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3866,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1315,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1315,Z1315⟩,⟨Z2087,Z7086,Z2087,Z2087⟩,Z2869⟩,⟨⟨(R u16 Z368 16),(R Z4244 u124 124),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u22 Z1534 22),Z5207,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),Z7492,(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z775 u80 80),Z4872,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1772,(R (R Z5658 u93 93) u112 112),Z1772,Z1772⟩,⟨(R u49 Z2524 49),(R (R Z7668 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3317⟩,⟨⟨(R u22 Z1044 22),(R (R Z5049 u76 76) u112 112),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1975,Z6572,Z1975,Z1975⟩,(R u113 Z2725 113),Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29203 ok29203)
