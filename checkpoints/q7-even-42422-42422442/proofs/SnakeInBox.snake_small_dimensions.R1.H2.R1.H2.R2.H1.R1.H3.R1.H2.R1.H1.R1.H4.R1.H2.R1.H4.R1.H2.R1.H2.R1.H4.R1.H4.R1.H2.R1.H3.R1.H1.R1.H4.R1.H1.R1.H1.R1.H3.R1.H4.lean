import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s24220 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6346364587667236257808) (lf 57349) (lf 57349)) (node (lf 11342766245) (lf 9371783751342576058408) (lf 11342766245) (lf 11342766245)) (node (lf 7449731087) (lf 7010402333927667777544) (lf 7449731087) (lf 7449731087)) (lf 17114783927)) (node (node (lf 110512261243017) (lf 7600959357463881646096) (lf 110512261243017) (lf 110512261243017)) (node (lf 1974441) (lf 123157516910646) (lf 1974441) (lf 1974441)) (node (lf 1777753) (lf 107756703416332) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 14295441557) (lf 7084369463003828371480) (lf 14295441557) (lf 14295441557)) (node (lf 1126004372998013082) (lf 7822347328837284118582) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315726437) (lf 765702100633337892) (lf 7315726437) (lf 7315726437)) (lf 3539297)) (node (node (lf 8191210140627843104918) (lf 112160789856286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 918844283200045128) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175177957) (lf 140749836877880) (lf 16175177957) (lf 16175177957)) (lf 1008898686447255592))) (node (node (node (lf 1335443) (lf 711647914015047696) (lf 1335443) (lf 1335443)) (node (lf 10994736881380184383522) (lf 8265069178910537269288) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 6510190665) (lf 1153014972222357512) (lf 6510190665) (lf 6510190665)) (lf 2056379)) (node (node (lf 9887652990688889487364) (lf 6198817661073102192664) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 837769598262853778) (lf 116561118134336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 761883) (lf 738668408241160206) (lf 761883) (lf 761883)) (lf 3440927)) (node (node (lf 12282224791) (lf 7527136356769936703512) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405495) (lf 8265042167208377647162) (lf 106115691405495) (lf 106115691405495)) (node (lf 16443547813) (lf 1098968476816998436) (lf 16443547813) (lf 16443547813)) (lf 3408249)) (node (node (lf 15101075617) (lf 8264979101420431556638) (lf 15101075617) (lf 15101075617)) (node (lf 15503794375) (lf 9371954907919625748556) (lf 15503794375) (lf 15503794375)) (node (lf 140203907735787) (lf 140753326932028) (lf 140203907735787) (lf 140203907735787)) (lf 12886237248))) (node (node (node (lf 13221666949) (lf 7600833256674315042832) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 139649520484396) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 828740400519954444) (lf 1744981) (lf 1744981)) (lf 14093884496544365527102)) (node (node (lf 9731956871) (lf 6862945483724127797272) (lf 9731956871) (lf 9731956871)) (node (lf 9076626847213796245654) (lf 13691191372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 140747420958740) (lf 6241820749) (lf 6241820749)) (lf 3326251)) (node (node (lf 119309428007049) (lf 9371864807339775852568) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325175) (lf 8855446063959214129210) (lf 17114325175) (lf 17114325175)) (node (lf 62129453998121) (lf 1153022670817132582) (lf 62129453998121) (lf 62129453998121)) (lf 878288798419763216)) (node (node (lf 10773348921001831055364) (lf 8855355976573503766558) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107668906181) (lf 14965768204) (lf 128107668906181) (lf 128107668906181)) (lf 7584211053) (lf 17047249022))) (node (node (node (lf 40133852274697) (lf 7379517363785671557136) (lf 40133852274697) (lf 40133852274697)) (node (lf 1564815) (lf 8855364991469339918380) (lf 1564815) (lf 1564815)) (node (lf 103367511432038938879508502) (lf 1062939679260966924) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17248952545)) (node (node (lf 88520417992841) (lf 7822194189957278826520) (lf 88520417992841) (lf 88520417992841)) (node (lf 106115288604825) (lf 17046683768) (lf 106115288604825) (lf 106115288604825)) (node (lf 106994141370981130044981282) (lf 104464342564924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342661)) (node (node (lf 12550660251) (lf 8264898036627138740254) (lf 12550660251) (lf 12550660251)) (node (lf 141300197695649) (lf 918839885153534016) (lf 141300197695649) (lf 141300197695649)) (node (lf 109412288176133265261412394) (lf 1062942977796046890) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 900827138058944536)) (node (node (lf 12282290311) (lf 105564391079976) (lf 12282290311) (lf 12282290311)) (node (lf 13893197963) (lf 140752455139384) (lf 13893197963) (lf 13893197963)) (lf 16846315699) (lf 1008918477656555596)))) (node (node (node (node (lf 1106053) (lf 8264825971336519286800) (lf 1106053) (lf 1106053)) (node (lf 11342766217) (lf 8855301938875533361192) (lf 11342766217) (lf 11342766217)) (node (lf 1071978770998018190) (lf 6789140484234552836104) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 66528305946681)) (node (node (lf 7379454317793767399558) (lf 7600977371862391160848) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12953428137) (lf 105565599039546) (lf 12953428137) (lf 12953428137)) (node (lf 8120967257) (lf 17180360716) (lf 8120967257) (lf 8120967257)) (lf 3162383)) (node (node (lf 1237015) (lf 7822239225953552613400) (lf 1237015) (lf 1237015)) (node (lf 173726931304492) (lf 9371900852629469298742) (lf 173726931304492) (lf 173726931304492)) (node (lf 7315693637) (lf 8781415881189735350308) (lf 7315693637) (lf 7315693637)) (lf 3309929)) (node (node (lf 10805829777) (lf 131951999451166) (lf 10805829777) (lf 10805829777)) (node (lf 117111478853765) (lf 927851482454802504) (lf 117111478853765) (lf 117111478853765)) (node (lf 132507057627309) (lf 1153025970560024632) (lf 132507057627309) (lf 132507057627309)) (lf 11543273516))) (node (node (node (lf 1409359877) (lf 7084306408210998558736) (lf 1409359877) (lf 1409359877)) (node (lf 12550774955) (lf 9371954888128416448552) (lf 12550774955) (lf 12550774955)) (node (lf 6510190609) (lf 1044909887320457224) (lf 6510190609) (lf 6510190609)) (lf 16846315707)) (node (node (lf 9887797121270128132100) (lf 6862900447727854010392) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1499191) (lf 139650862661696) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 765690006005432334) (lf 1827019) (lf 1827019)) (lf 3227941)) (node (node (lf 10330428896601853558792) (lf 9371810764144247308312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691372703) (lf 7600977394952135344186) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047274535) (lf 8560172045895129923620) (lf 7047274535) (lf 7047274535)) (lf 3539321)) (node (node (lf 303139) (lf 7379562407478526738462) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 8855446074954330406990) (lf 15503777927) (lf 15503777927)) (lf 140203907735759) (lf 13691543628))) (node (node (node (lf 2617319431) (lf 100065222246416) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723149) (lf 819749698234925100) (lf 59927477723149) (lf 59927477723149)) (node (lf 102762974726248130400632852) (lf 90170691190796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141304358887615)) (node (node (lf 10671480971) (lf 7600815246673852039192) (lf 10671480971) (lf 10671480971)) (node (lf 35737953558569) (lf 131955220676686) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843423) (lf 91270203015206) (lf 1843423) (lf 1843423)) (lf 3506487)) (node (node (lf 7969822186296669536392) (lf 927825094175735832) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581121) (lf 9372026955618059157562) (lf 1581121) (lf 1581121)) (node (lf 128108608430249) (lf 1071947978161750054) (lf 128108608430249) (lf 128108608430249)) (lf 13087408144)) (node (node (lf 8412490009117514285188) (lf 927828392710619166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 972888033719779464) (lf 122605076447246) (lf 972888033719779464) (lf 972888033719779464)) (lf 141303419363565) (lf 918836589504331834))) (node (node (node (lf 79791760605864921497911300) (lf 7527109330774125920272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819193999) (lf 8855446056262632734764) (lf 12819193999) (lf 12819193999)) (node (lf 2023641) (lf 801734195516096524) (lf 2023641) (lf 2023641)) (lf 3162371)) (node (node (lf 87970662170760) (lf 9371720692151699734552) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717040758936) (lf 7822257256844736544822) (lf 101717040758936) (lf 101717040758936)) (node (lf 1876163) (lf 1044939577892864062) (lf 1876163) (lf 1876163)) (lf 3391829)) (node (node (lf 10738679956) (lf 7379472335485979164702) (lf 10738679956) (lf 10738679956)) (node (lf 581699) (lf 8855365002464456196160) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 8560172049193664806954) (lf 15906726059) (lf 15906726059)) (lf 1144021517937393688)) (node (node (lf 8486322021408760414342) (lf 116559507521576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5167996997) (lf 130856849883196) (lf 5167996997) (lf 5167996997)) (lf 66528306045013) (lf 1008919579315667022)))) (node (node (node (node (lf 1597573) (lf 86871082516496) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 900812292504485928) (lf 15637749925) (lf 15637749925)) (node (lf 7583948877) (lf 8781388844198808289288) (lf 7583948877) (lf 7583948877)) (lf 13872496543862660726840)) (node (node (lf 2885787659) (lf 918813496874467344) (lf 2885787659) (lf 2885787659)) (node (lf 16174653585) (lf 116560715481146) (lf 16174653585) (lf 16174653585)) (node (lf 8120901657) (lf 140750239547404) (lf 8120901657) (lf 8120901657)) (lf 3326223)) (node (node (lf 3691241495) (lf 7379535382582227583000) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956091) (lf 9372026953419035902006) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906709733) (lf 8560090981101837107236) (lf 15906709733) (lf 15906709733)) (lf 3244397)) (node (node (lf 106113677910161) (lf 7084369466302363254814) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172896167502018) (lf 8855446071655795523656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906480301) (lf 1044942872669356092) (lf 15906480301) (lf 15906480301)) (lf 878304193461829676))) (node (node (node (lf 2483134469) (lf 8264898028930557345808) (lf 2483134469) (lf 2483134469)) (node (lf 15772115115) (lf 105564659515436) (lf 15772115115) (lf 15772115115)) (node (lf 7583899665) (lf 1153025967338799112) (lf 7583899665) (lf 7583899665)) (lf 17248985325)) (node (node (lf 43432789794827) (lf 7600770210677578252312) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104703966975552176150) (lf 123158724870216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056403) (lf 1044913185855340558) (lf 2056403) (lf 2056403)) (lf 3211559)) (node (node (lf 10330573028832560971784) (lf 8265042148516679974936) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200686117023) (lf 7822347331036307374138) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638257863) (lf 8781713118765142343716) (lf 15638257863) (lf 15638257863)) (lf 3359103)) (node (node (lf 1351843) (lf 864777997927317534) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 1144027563506466894) (lf 57729259986953) (lf 57729259986953)) (lf 17114718443) (lf 14228414548))) (node (node (node (lf 10134560903) (lf 112159850332176) (lf 10134560903) (lf 10134560903)) (node (lf 129753983303844) (lf 7822257251347178405932) (lf 129753983303844) (lf 129753983303844)) (node (lf 1098997070630109380) (lf 17181179916) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9445881518900173848766)) (node (node (lf 13892706439) (lf 756688308335345688) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136297) (lf 131955623329876) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 1062942981286101034) (lf 1843297) (lf 1843297)) (lf 3440961)) (node (node (lf 2080595979) (lf 8855446045267516456984) (lf 2080595979) (lf 2080595979)) (node (lf 175926223011896) (lf 7822320312737077985344) (lf 175926223011896) (lf 175926223011896)) (node (lf 1080992019110461608) (lf 801734196187250730) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 1008913528579162128)) (node (node (lf 10847144912192706764834) (lf 9371900839435329765406) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1044953874296242312) (lf 116009483075620) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 17248952559) (lf 918841539252813888))) (node (node (node (lf 110511187370119) (lf 7527136352371890192400) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583311) (lf 9372026947921477763116) (lf 16040583311) (lf 16040583311)) (node (lf 1728663) (lf 1044928579017981964) (lf 1728663) (lf 1728663)) (lf 3350935)) (node (node (lf 12013707411) (lf 109961363914776) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399027) (lf 9371783759039157452854) (lf 34638710399027) (lf 34638710399027)) (node (lf 1892547) (lf 140753058922600) (lf 1892547) (lf 1892547)) (lf 3391835)) (node (node (lf 1310868) (lf 8264916051025648255006) (lf 1310868) (lf 1310868)) (node (lf 1613893) (lf 954868682172563520) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 1062947375842558002) (lf 15772246187) (lf 15772246187)) (lf 10940039198)) (node (node (lf 57727112241189) (lf 139649252048936) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 17181696060) (lf 59928551661581) (lf 59928551661581)) (lf 134706416615636) (lf 1080987068958376032)))) (node (node (node (node (lf 1597575) (lf 7379409277394614468624) (lf 1597575) (lf 1597575)) (node (lf 12416524425) (lf 8265060171711282511912) (lf 12416524425) (lf 12416524425)) (node (lf 5302198289) (lf 1153012773199069192) (lf 5302198289) (lf 5302198289)) (lf 8523833403)) (node (node (lf 11476885643) (lf 954842293893496848) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 139650460008506) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 140753326931980) (lf 15101272265) (lf 15101272265)) (lf 3424537)) (node (node (lf 12282175639) (lf 8855274908481676066840) (lf 12282175639) (lf 12282175639)) (node (lf 34638576148511) (lf 8855301948771138011194) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443613413) (lf 882795691481989156) (lf 16443613413) (lf 16443613413)) (lf 3342703)) (node (node (lf 12953329817) (lf 7084387480700872769566) (lf 12953329817) (lf 12953329817)) (node (lf 8412670172895966150788) (lf 8855365009061525962828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826572574799) (lf 1071984262045827132) (lf 69826572574799) (lf 69826572574799)) (lf 1144021519279570988))) (node (node (node (lf 10000343173) (lf 94567664025616) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 116559775957036) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745107) (lf 8781695088973470040072) (lf 1745107) (lf 1745107)) (lf 16779215084)) (node (node (lf 87420906365067) (lf 711652312061558808) (lf 87420906365067) (lf 87420906365067)) (node (lf 135801968418983) (lf 113263388508236) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056347) (lf 8560145012202737745934) (lf 2056347) (lf 2056347)) (lf 3162411)) (node (node (lf 88520954912905) (lf 7600977376260437671960) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819325087) (lf 9371873833230728282170) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266164902) (lf 765703200144965670) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506559)) (node (node (lf 1351717) (lf 900806794946347038) (lf 1351717) (lf 1351717)) (node (lf 7047028745) (lf 1144037459111116896) (lf 7047028745) (lf 7047028745)) (lf 17114718415) (lf 16107724912))) (node (node (node (lf 13356032135) (lf 131951059927056) (lf 13356032135) (lf 13356032135)) (node (lf 1958059) (lf 8855337969871575646252) (lf 1958059) (lf 1958059)) (node (lf 974937) (lf 90163980304396) (lf 974937) (lf 974937)) (lf 17249067201)) (node (node (lf 9346855575561) (lf 6862963498122637312024) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023577) (lf 15033368672) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709958062240) (lf 855785095008075832) (lf 123709958062240) (lf 123709958062240)) (lf 3178821)) (node (node (lf 1269899) (lf 1143997876692516888) (lf 1269899) (lf 1269899)) (node (lf 17248559295) (lf 7600977398250670227520) (lf 17248559295) (lf 17248559295)) (node (lf 1080992018976014504) (lf 1153022671085568042) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 774708756306296856)) (node (node (lf 12282306727) (lf 9372026940224896368670) (lf 12282306727) (lf 12282306727)) (node (lf 13893214411) (lf 122606687060006) (lf 13893214411) (lf 13893214411)) (lf 1153054011731837160) (lf 1008916280780783688))) (node (node (node (lf 110512261111941) (lf 8855301925681393827856) (lf 110512261111941) (lf 110512261111941)) (node (lf 1417361) (lf 109963377180726) (lf 1417361) (lf 1417361)) (node (lf 2023623) (lf 97860561813516) (lf 2023623) (lf 2023623)) (lf 3227913)) (node (node (lf 1243039678052057092) (lf 123155503644696) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 32439015923739) (lf 9371810780636921724982) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925283) (lf 8781397866791225835556) (lf 1925283) (lf 1925283)) (lf 3408225)) (node (node (lf 10551960982613777399822) (lf 100066161770526) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926090784102505085681668) (lf 7600977402648716738632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132507057873101) (lf 855785088431390776) (lf 132507057873101) (lf 132507057873101)) (lf 1080971123556745246)) (node (node (lf 31338833158153) (lf 7527109343968265453608) (lf 31338833158153) (lf 31338833158153)) (node (lf 15839371466) (lf 855758700151930888) (lf 15839371466) (lf 15839371466)) (lf 8523800631) (lf 131954482544752))))) (node (node (node (node (node (lf 90117) (lf 83572547584016) (lf 90117) (lf 90117)) (node (lf 101716168335525) (lf 7379562412976084877352) (lf 101716168335525) (lf 101716168335525)) (node (lf 1071978770998051014) (lf 1152999579059339272) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16577781943)) (node (node (lf 6198790635083801870468) (lf 8265042144118633463824) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1581201) (lf 131953610063926) (lf 1581201) (lf 1581201)) (node (lf 6510288981) (lf 127550328635404) (lf 6510288981) (lf 6510288981)) (lf 3244301)) (node (node (lf 117108257235077) (lf 7379517368183718068248) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126002723126591642) (lf 8265069186607118663734) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852597349) (lf 7010528450110397169700) (lf 7852597349) (lf 7852597349)) (lf 3195235)) (node (node (lf 8191210140627843104910) (lf 113260301500446) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840344261) (lf 7822347338732888768584) (lf 125907840344261) (lf 125907840344261)) (node (lf 132507057823949) (lf 8560145035292481929272) (lf 132507057823949) (lf 132507057823949)) (lf 1008913530189774888))) (node (node (node (lf 1597587) (lf 9371657637358869921808) (lf 1597587) (lf 1597587)) (node (lf 10994736873683535806474) (lf 8855364989270316662824) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7583932489) (lf 828737102253850632) (lf 7583932489) (lf 7583932489)) (lf 17114816755)) (node (node (lf 9887797105876965343236) (lf 6346391613663047041048) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1089971177395601554) (lf 123158187999296) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1007699) (lf 8707601871202370748430) (lf 1007699) (lf 1007699)) (lf 3490079)) (node (node (lf 12282159239) (lf 7600923333064909127704) (lf 12282159239) (lf 12282159239)) (node (lf 12953575611) (lf 8855337977568157040698) (lf 12953575611) (lf 12953575611)) (node (lf 15369543845) (lf 140748494700580) (lf 15369543845) (lf 15369543845)) (lf 3424633)) (node (node (lf 123705863905425) (lf 8855274911780210950174) (lf 123705863905425) (lf 123705863905425)) (node (lf 13490512007) (lf 8855392031758801862734) (lf 13490512007) (lf 13490512007)) (node (lf 132507192090831) (lf 140753461166140) (lf 132507192090831) (lf 132507192090831)) (lf 13087801408))) (node (node (node (lf 13221798021) (lf 8855211853688846254096) (lf 13221798021) (lf 13221798021)) (node (lf 33538124849165) (lf 6863008545114027376684) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135043605) (lf 78069352218636) (lf 64327135043605) (lf 64327135043605)) (lf 14093884494345342271550)) (node (node (lf 113809185431687) (lf 7084306412609045069848) (lf 113809185431687) (lf 113809185431687)) (node (lf 9076653869361651826838) (lf 139651667968076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 765702107344224292) (lf 794719) (lf 794719)) (lf 3195187)) (node (node (lf 6789122479188201341064) (lf 7822347312344609701912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200551833759) (lf 1008908579166224442) (lf 140200551833759) (lf 140200551833759)) (node (lf 66527500509225) (lf 882796790993616934) (lf 66527500509225) (lf 66527500509225)) (lf 9663963152)) (node (node (lf 10773348923200854310916) (lf 918821193455861790) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119310502109321) (lf 122608297689100) (lf 119310502109321) (lf 119310502109321)) (lf 7584211049) (lf 918841538581725238))) (node (node (node (lf 40134926016521) (lf 9371765723749927010320) (lf 40134926016521) (lf 40134926016521)) (node (lf 1958079) (lf 8855392013067104190508) (lf 1958079) (lf 1958079)) (node (lf 1777875) (lf 1071946878649925644) (lf 1777875) (lf 1777875)) (lf 17248952513)) (node (node (lf 9731956873) (lf 8264916047727113371672) (lf 9731956873) (lf 9731956873)) (node (lf 864792845495894168) (lf 7084387493895012302902) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1892581) (lf 127554087092284) (lf 1892581) (lf 1892581)) (lf 3211601)) (node (node (lf 12550627475) (lf 94568603549726) (lf 12550627475) (lf 12550627475)) (node (lf 17248559265) (lf 9371864829330008408128) (lf 17248559265) (lf 17248559265)) (node (lf 16040960235) (lf 1071950177185005610) (lf 16040960235) (lf 16040960235)) (lf 1080953530968047640)) (node (node (lf 15503646887) (lf 109962437656616) (lf 15503646887) (lf 15503646887)) (node (lf 15772246155) (lf 129756532932668) (lf 15772246155) (lf 15772246155)) (lf 9224480056519836713138) (lf 1008918479804039244)))) (node (node (node (node (lf 1138821) (lf 684626316250775568) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 864783495485456424) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092016033906830) (lf 738665109706276872) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13872496543863466164312)) (node (node (lf 7379454317793767399556) (lf 7822338300747308433424) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611218065) (lf 109963645616186) (lf 11611218065) (lf 11611218065)) (node (lf 6510288921) (lf 1044939574134423564) (lf 6510288921) (lf 6510288921)) (lf 3211535)) (node (node (lf 2080579607) (lf 8264961083723387158552) (lf 2080579607) (lf 2080579607)) (node (lf 1564735) (lf 8855446061760190873654) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 1153014974101405732) (lf 7315693605) (lf 7315693605)) (lf 3342697)) (node (node (lf 12953329823) (lf 10604183582) (lf 12953329823) (lf 12953329823)) (node (lf 125907571875973) (lf 8265096218100487585864) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676941) (lf 1153049060304551992) (lf 15906676941) (lf 15906676941)) (lf 13087637548))) (node (node (node (lf 2483101701) (lf 7379454313390888255504) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 9372026945722454507560) (lf 11611234443) (lf 11611234443)) (node (lf 7583932433) (lf 1062924286098374664) (lf 7583932433) (lf 7583932433)) (lf 16846250171)) (node (node (lf 9887797121270329483268) (lf 7084261376612771282968) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34638441930791) (lf 112163608428616) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056415) (lf 828740400788733966) (lf 2056415) (lf 2056415)) (lf 3309861)) (node (node (lf 10330573011789929414664) (lf 7527172385566955733016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117047) (lf 8265060181606887161914) (lf 140200686117047) (lf 140200686117047)) (node (lf 7449927719) (lf 8707908128071660404772) (lf 7449927719) (lf 7449927719)) (lf 3187075)) (node (node (lf 319523) (lf 7600923336363444011038) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 1008919574282502222) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114734831) (lf 13691805772))) (node (node (node (lf 2617368583) (lf 102264245534736) (lf 2617368583) (lf 2617368583)) (node (lf 11611234469) (lf 9371765739143089799212) (lf 11611234469) (lf 11611234469)) (node (lf 134704738771141) (lf 93469226123276) (lf 134704738771141) (lf 134704738771141)) (lf 9445881521099734106334)) (node (node (lf 113810124955787) (lf 7822176175558769311768) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737953558553) (lf 13825409102) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 801734202898137130) (lf 1827023) (lf 1827023)) (lf 3178813)) (node (node (lf 7969822190145161576584) (lf 9371873814539030609944) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1441187619047702584) (lf 1144016568390189114) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 128108474212521) (lf 140748628918310) (lf 128108474212521) (lf 128108474212521)) (lf 878301992559493136)) (node (node (lf 1026913085091496068) (lf 9371873817837565493278) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1044945627757707400) (lf 1004407180038225934) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16175194349) (lf 102265521111098))) (node (node (node (lf 84122371432583) (lf 8264979093723850162192) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040583339) (lf 1008900882584829996) (lf 16040583339) (lf 16040583339)) (node (lf 1777815) (lf 828755793682972684) (lf 1777815) (lf 1777815)) (lf 3252619)) (node (node (lf 3422724115) (lf 100065759117336) (lf 3422724115) (lf 3422724115)) (node (lf 864792845495894168) (lf 8264979114614571089974) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1876131) (lf 140750240350270) (lf 1876131) (lf 1876131)) (lf 3359063)) (node (node (lf 10738679956) (lf 7527046288075924013086) (lf 10738679956) (lf 10738679956)) (node (lf 1614019) (lf 927847084408291392) (lf 1614019) (lf 1614019)) (node (lf 16846282987) (lf 8707908131370195288106) (lf 16846282987) (lf 16846282987)) (lf 756694358199435294)) (node (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (node (lf 7315497029) (lf 17180549180) (lf 7315497029) (lf 7315497029)) (lf 1675403390463279188) (lf 113260637388878)))) (node (node (node (node (lf 1138823) (lf 6715326490739862650896) (lf 1138823) (lf 1138823)) (node (lf 101716168319113) (lf 9371846801737359360040) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302231057) (lf 1153011673687425032) (lf 5302231057) (lf 5302231057)) (lf 13872496542763149099064)) (node (node (lf 2885804043) (lf 8265069165716397735952) (lf 2885804043) (lf 2885804043)) (node (lf 16174620817) (lf 123157785346106) (lf 16174620817) (lf 16174620817)) (node (lf 15101272277) (lf 1062977062656868364) (lf 15101272277) (lf 15101272277)) (lf 3293461)) (node (node (lf 10268893331) (lf 7527109335172172431384) (lf 10268893331) (lf 10268893331)) (node (lf 35738356211743) (lf 7379562422871689527354) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443580645) (lf 828752495416639524) (lf 16443580645) (lf 16443580645)) (lf 3309933)) (node (node (lf 123705863954577) (lf 8264961087021922041886) (lf 123705863954577) (lf 123705863954577)) (node (lf 7822338331541218279556) (lf 1080973869785677896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8855504637150434525356) (lf 1062957271447273532) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 918828892922937388))) (node (node (node (lf 4630618117) (lf 8855193839290336739344) (lf 4630618117) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 109962706092076) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7584096273) (lf 8707745983091911983112) (lf 7584096273) (lf 7584096273)) (lf 140754267570412)) (node (node (lf 43432789794823) (lf 7822131139562495524888) (lf 43432789794823) (lf 43432789794823)) (node (lf 93696104730989123407757334) (lf 131954818023496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 1062927584633257998) (lf 1728667) (lf 1728667)) (lf 3227943)) (node (node (lf 88520954929301) (lf 8855337958876459368472) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819325111) (lf 8265069188806141919290) (lf 12819325111) (lf 12819325111)) (node (lf 15638257831) (lf 1153051257985663012) (lf 15638257831) (lf 15638257831)) (lf 3383707)) (node (node (lf 1368227) (lf 9371810767442782191646) (lf 1368227) (lf 1368227)) (node (lf 7047028805) (lf 1080980466855444564) (lf 7047028805) (lf 7047028805)) (lf 140203773452495) (lf 15033720928))) (node (node (node (lf 11208302727) (lf 113259361976336) (lf 11208302727) (lf 11208302727)) (node (lf 1400999) (lf 8264979109117012951084) (lf 1400999) (lf 1400999)) (node (lf 972894631594852500) (lf 765702099425329164) (lf 972894631594852500) (lf 972894631594852500)) (lf 9408965512754617893054)) (node (node (lf 13892837519) (lf 9371702677753190219800) (lf 13892837519) (lf 13892837519)) (node (lf 66524279136281) (lf 14228062292) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401457348696) (lf 97867272781874) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506497)) (node (node (lf 3959676955) (lf 1008889887468552216) (lf 3959676955) (lf 3959676955)) (node (lf 106115691389089) (lf 8855337980866691924032) (lf 106115691389089) (lf 106115691389089)) (node (lf 8855486620552901755048) (lf 8560090984400371990570) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 1080971122617221136)) (node (node (lf 10847144904496058220550) (lf 1008893186003435550) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 122606552842276) (lf 1663051) (lf 1663051)) (lf 16175177961) (lf 954868685058244672))) (node (node (node (lf 110512261111943) (lf 7600923328666862616592) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071961176328683662) (lf 1144008871808794668) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1827015) (lf 1062942977795899404) (lf 1827015) (lf 1827015)) (lf 3547567)) (node (node (lf 12013723795) (lf 112160387203096) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399019) (lf 7527136373262611120182) (lf 34638710399019) (lf 34638710399019)) (node (lf 1892515) (lf 140753461575790) (lf 1892515) (lf 1892515)) (lf 3490139)) (node (node (lf 1302559) (lf 8855211861385427648542) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1008911877701107776) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129722712141) (lf 140749434224690) (lf 62129722712141) (lf 62129722712141)) (lf 13087522846)) (node (node (lf 31338833174537) (lf 7084369471799921393704) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886871749) (lf 140753462091886) (lf 130305886871749) (lf 130305886871749)) (lf 2023543) (lf 123156242038880)))) (node (node (node (node (lf 1204363) (lf 7526983229984559317008) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 8855355982071061905448) (lf 15637881001) (lf 15637881001)) (node (lf 7584096335) (lf 765686707470549000) (lf 7584096335) (lf 7584096335)) (lf 2089211)) (node (node (lf 13624500363) (lf 8855446040869469945872) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357025861650) (lf 109964048269376) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15101272217) (lf 140753863868428) (lf 15101272217) (lf 15101272217)) (lf 3490073)) (node (node (lf 10671546515) (lf 837753101628162072) (lf 10671546515) (lf 10671546515)) (node (lf 69823216705591) (lf 864793391090106426) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676933) (lf 1044925280483246116) (lf 15906676933) (lf 15906676933)) (lf 3309941)) (node (node (lf 15100813465) (lf 7379535385880762466334) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 927853681478058060) (lf 1630279) (lf 1630279)) (node (lf 69826438324303) (lf 140753058463804) (lf 69826438324303) (lf 69826438324303)) (lf 12215148598))) (node (node (node (lf 11074084997) (lf 6715389541134645952528) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 123156845821996) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728707) (lf 1153049057083326472) (lf 1728707) (lf 1728707)) (lf 17181868268)) (node (node (lf 9731956875) (lf 9371657641756916432920) (lf 9731956875) (lf 9731956875)) (node (lf 7010591510958326464662) (lf 116561923440716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021966727823514) (lf 8781695092272004923406) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3195179)) (node (node (lf 101715631349909) (lf 8265060162915189489688) (lf 101715631349909) (lf 101715631349909)) (node (lf 17114325179) (lf 8855392020763685584954) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 801731997163995174) (lf 1908841) (lf 1908841)) (lf 3539327)) (node (node (lf 55528357437477) (lf 9371846796239801221150) (lf 55528357437477) (lf 55528357437477)) (node (lf 128106595147973) (lf 116007604027400) (lf 128106595147973) (lf 128106595147973)) (lf 9372026984762366017742) (lf 1335416))) (node (node (node (lf 7305658333200028598407) (lf 9664659472) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564839) (lf 900814491527741484) (lf 1564839) (lf 1564839)) (node (lf 729111) (lf 855774093314916364) (lf 729111) (lf 729111)) (lf 141304358904033)) (node (node (lf 1140973581) (lf 7379472332187444281368) (lf 1140973581) (lf 1140973581)) (node (lf 66524279021593) (lf 139653010145376) (lf 66524279021593) (lf 66524279021593)) (node (lf 1153045214564909216) (lf 1044936279357980728) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3195205)) (node (node (lf 1532059) (lf 92369580261406) (lf 1532059) (lf 1532059)) (node (lf 141300197744801) (lf 7822338327135587500096) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449976939) (lf 855777391849996330) (lf 7449976939) (lf 7449976939)) (lf 10939990040)) (node (node (lf 11342766215) (lf 94569274638376) (lf 11342766215) (lf 11342766215)) (node (lf 15772262603) (lf 122606955495466) (lf 15772262603) (lf 15772262603)) (lf 7852679219) (lf 1080973874818842696))) (node (node (node (lf 92919001391241) (lf 864770301345923088) (lf 92919001391241) (lf 92919001391241)) (node (lf 1974445) (lf 112162400469046) (lf 1974445) (lf 1974445)) (node (lf 1630359) (lf 101159096745996) (lf 1630359) (lf 1630359)) (lf 3293449)) (node (node (lf 10268876947) (lf 131951596797976) (lf 10268876947) (lf 10268876947)) (node (lf 855786745484361882) (lf 7822320307239519846454) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990851) (lf 1153012775078117412) (lf 1990851) (lf 1990851)) (lf 3440993)) (node (node (lf 10551960982613777367054) (lf 102265185058846) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681079912863791333380) (lf 7822338331533634011208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726093) (lf 882806686598266936) (lf 15906726093) (lf 15906726093)) (lf 89620801847326)) (node (node (lf 57728185999397) (lf 8264979106917989695528) (lf 57728185999397) (lf 57728185999397)) (node (lf 129756131049668) (lf 882780298318807048) (lf 129756131049668) (lf 129756131049668)) (lf 17114783987) (lf 1144046259834699888))))) (node (node (node (node (node (lf 90119) (lf 7084234350616960499728) (lf 90119) (lf 90119)) (node (lf 92919941079177) (lf 7527136365566029725736) (lf 92919941079177) (lf 92919941079177)) (node (lf 999912930287337614) (lf 87970057519112) (lf 999912930287337614) (lf 999912930287337614)) (lf 1144050111280365750)) (node (node (lf 7379382255801213173892) (lf 8855337954478412857360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1974465) (lf 12214796342) (lf 1974465) (lf 1974465)) (node (lf 8120901717) (lf 129749620326412) (lf 8120901717) (lf 8120901717)) (lf 3293453)) (node (node (lf 14295408773) (lf 7527091320773662916632) (lf 14295408773) (lf 14295408773)) (node (lf 9224227823600260169882) (lf 927841586850152502) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 8560054952304818077732) (lf 7047258181) (lf 7047258181)) (lf 3309923)) (node (node (lf 8191210140077751713934) (lf 116558836432926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 8265069196502723313736) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175177933) (lf 8707718987882426777656) (lf 16175177933) (lf 16175177933)) (lf 11543085091))) (node (node (node (lf 7158066364012550996100) (lf 92368640737296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 9371873823335123632168) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5167980561) (lf 1153022668803866632) (lf 5167980561) (lf 5167980561)) (lf 17114816747)) (node (node (lf 81000834017446539126980612) (lf 86871619387416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1089973376418857106) (lf 131954281152576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1007643) (lf 747675607495917582) (lf 1007643) (lf 1007643)) (lf 3522847)) (node (node (lf 6715326495144419672198) (lf 8855301930079440338968) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200686117051) (lf 900822188109135930) (lf 140200686117051) (lf 140200686117051)) (node (lf 7449944167) (lf 8707718976887310499876) (lf 7449944167) (lf 7449944167)) (lf 3449251)) (node (node (lf 123708011454617) (lf 837756400163045406) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503843527) (lf 954876378753957966) (lf 15503843527) (lf 15503843527)) (node (lf 140203907735783) (lf 140753863868476) (lf 140203907735783) (lf 140203907735783)) (lf 13423108168))) (node (node (node (lf 882795696851320965) (lf 774698308798349328) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 59927477723173) (lf 7379517379178834346028) (lf 59927477723173) (lf 59927477723173)) (node (lf 102762974726248130400632900) (lf 855761998686830604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304358985975)) (node (node (lf 10671497359) (lf 7379454317788934766616) (lf 10671497359) (lf 10671497359)) (node (lf 9076653868811560468630) (lf 116562057658446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1040479) (lf 90170691387428) (lf 1040479) (lf 1040479)) (lf 3359031)) (node (node (lf 7969714099905612644488) (lf 8265069170114444247064) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325151) (lf 9371954898024021098554) (lf 17114325151) (lf 17114325151)) (node (lf 108807456308923179341512744) (lf 1044926379994873894) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 10939924496)) (node (node (lf 774711505958748292) (lf 9371864810638310735902) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128106595131529) (lf 17181696012) (lf 128106595131529) (lf 128106595131529)) (lf 7584194665) (lf 927841589735833654))) (node (node (node (lf 40134926082057) (lf 7084387473004291375120) (lf 40134926082057) (lf 40134926082057)) (node (lf 1958031) (lf 954857687056285740) (lf 1958031) (lf 1958031)) (node (lf 1827033) (lf 140748494503948) (lf 1827033) (lf 1827033)) (lf 17248821441)) (node (node (lf 10805715087) (lf 8855211858086892765208) (lf 10805715087) (lf 10805715087)) (node (lf 105565532897448) (lf 7379535399074901999670) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925349) (lf 129753110380604) (lf 1925349) (lf 1925349)) (lf 3244369)) (node (node (lf 12550627467) (lf 6715389548831227346974) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 7822347334334842257472) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846266603) (lf 140748897353770) (lf 16846266603) (lf 16846266603)) (lf 1080971123154092056)) (node (node (lf 15503515783) (lf 112161460944936) (lf 15503515783) (lf 15503515783)) (node (lf 8634004080183119200394) (lf 129757338239036) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2007157) (lf 1080976073842098252)))) (node (node (node (node (lf 1204357) (lf 6198817656675055681552) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 7527172394363048755240) (lf 12416524453) (lf 12416524453)) (node (lf 5302231113) (lf 7231862342004387381256) (lf 5302231113) (lf 5302231113)) (lf 13872496543863466164280)) (node (node (lf 1138699) (lf 8265060158517142978576) (lf 1138699) (lf 1138699)) (node (lf 16174653609) (lf 112162668904506) (lf 16174653609) (lf 16174653609)) (node (lf 8120901705) (lf 1062953972912341004) (lf 8120901705) (lf 8120901705)) (lf 3244303)) (node (node (lf 3691192343) (lf 8855256894083166552088) (lf 3691192343) (lf 3691192343)) (node (lf 35738356244535) (lf 1008906380142968886) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852564549) (lf 801730897652367396) (lf 7852564549) (lf 7852564549)) (lf 3391851)) (node (node (lf 15100813471) (lf 139648580960286) (lf 15100813471) (lf 15100813471)) (node (lf 125908377247941) (lf 8855392028460266979400) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676909) (lf 1062953972912341052) (lf 15906676909) (lf 15906676909)) (lf 878301994438541356))) (node (node (node (lf 4630585349) (lf 7527028265980833103888) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 100067101294636) (lf 15772000427) (lf 15772000427)) (node (lf 7584096329) (lf 1071931485487333384) (lf 7584096329) (lf 7584096329)) (lf 17249034477)) (node (node (lf 1171471) (lf 7379409281792660979736) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 113263120072776) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826971) (lf 855761998687207438) (lf 1826971) (lf 1826971)) (lf 3326245)) (node (node (lf 10330573028832560988180) (lf 7600959361861928157208) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575583) (lf 918836586618650682) (lf 12953575583) (lf 12953575583)) (node (lf 16040927463) (lf 8781695104366632828964) (lf 16040927463) (lf 16040927463)) (lf 3219847)) (node (node (lf 352291) (lf 8265006123018195828766) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 9371954909019137376334) (lf 1646665) (lf 1646665)) (lf 16175194319) (lf 13825761358))) (node (node (node (lf 4765048839) (lf 105562780467216) (lf 4765048839) (lf 4765048839)) (node (lf 15906218155) (lf 7379535393577343860780) (lf 15906218155) (lf 15906218155)) (node (lf 134704738771093) (lf 10737909772) (lf 134704738771093) (lf 134704738771093)) (lf 9445881521099733975230)) (node (node (lf 13892706443) (lf 8264898033328603856920) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023607) (lf 139651802185806) (lf 66524816023607) (lf 66524816023607)) (node (lf 2089183) (lf 93469226270762) (lf 2089183) (lf 2089183)) (lf 3350935)) (node (node (lf 7969822190145161560200) (lf 8855392002071987912728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 175926223028284) (lf 7527172407557188288576) (lf 175926223028284) (lf 175926223028284)) (node (lf 132506789159081) (lf 8707908129171172032550) (lf 132506789159081) (lf 132506789159081)) (lf 918823943845543952)) (node (node (lf 1026915284114751620) (lf 8855392005370522796062) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560262138234951729288) (lf 1071979316391034894) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 141303419363561) (lf 900825489529700416))) (node (node (node (lf 110510650499207) (lf 9371783738148436525072) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040419471) (lf 9371954890327439704108) (lf 16040419471) (lf 16040419471)) (node (lf 1728711) (lf 93462515236876) (lf 1728711) (lf 1728711)) (lf 3293443)) (node (node (lf 10134659219) (lf 102264782405656) (lf 10134659219) (lf 10134659219)) (node (lf 105565532782744) (lf 8855274924974350483510) (lf 105565532782744) (lf 105565532782744)) (node (lf 1925351) (lf 140750643003460) (lf 1925351) (lf 1925351)) (lf 3424599)) (node (node (lf 1310874) (lf 7600833264370896437278) (lf 1310874) (lf 1310874)) (node (lf 1630403) (lf 9371873836529263165504) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 1153051258388316202) (lf 16040943819) (lf 16040943819)) (lf 774708756708950046)) (node (node (lf 31338833174565) (lf 131952670539816) (lf 31338833174565) (lf 31338833174565)) (node (lf 5167947789) (lf 17181597756) (lf 5167947789) (lf 5167947789)) (lf 16443662549) (lf 113262784872526)))) (node (node (node (node (lf 1204359) (lf 6862900443329807499280) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 7600977385056530694184) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510207049) (lf 747672308961034248) (lf 6510207049) (lf 6510207049)) (lf 2056315)) (node (node (lf 11476787339) (lf 8855364976076177129488) (lf 11476787339) (lf 11476787339)) (node (lf 16174817425) (lf 131953878499386) (lf 16174817425) (lf 16174817425)) (node (lf 14564368585) (lf 140753058463756) (lf 14564368585) (lf 14564368585)) (lf 3375385)) (node (node (lf 10671562903) (lf 7600896311467144855576) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956087) (lf 7527136375461634375738) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638241477) (lf 1153022670682914852) (lf 15638241477) (lf 15638241477)) (lf 3342701)) (node (node (lf 123708011454623) (lf 819742001653530654) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412634141899923931268) (lf 1144024264971583560) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 140750642249788) (lf 1957999) (lf 1957999)) (lf 1080958479508570156))) (node (node (node (lf 4630683653) (lf 756683910288834576) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 112161729380396) (lf 1417261) (lf 1417261)) (node (lf 12396716463577138528272) (lf 1153029265873731592) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 17181917428)) (node (node (lf 9961376916589078724614) (lf 8264852997332330070040) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 105015777091763) (lf 13422755912) (lf 105015777091763) (lf 105015777091763)) (node (lf 2056395) (lf 1071934784022216718) (lf 2056395) (lf 2056395)) (lf 3309863)) (node (node (lf 101715094462613) (lf 900803496411463704) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911309471) (lf 8855364999165921312826) (lf 105015911309471) (lf 105015911309471)) (node (lf 16577781927) (lf 1153055656032239652) (lf 16577781927) (lf 16577781927)) (lf 3408255)) (node (node (lf 1400995) (lf 7527172388865490616350) (lf 1400995) (lf 1400995)) (node (lf 4899512329) (lf 9372026969911710318676) (lf 4899512329) (lf 4899512329)) (lf 17114718439) (lf 15033983072))) (node (node (node (lf 13355786375) (lf 116557896908816) (lf 13355786375) (lf 13355786375)) (node (lf 1564843) (lf 8855274919476792344620) (lf 1564843) (lf 1564843)) (node (lf 1098997070630109332) (lf 801730896981164044) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 17249067249)) (node (node (lf 7600770206283894702214) (lf 94568200896536) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737953443865) (lf 139652204838996) (lf 35737953443865) (lf 35737953443865)) (node (lf 141302345441441) (lf 855781796473192498) (lf 141302345441441) (lf 141302345441441)) (lf 3522881)) (node (node (lf 1302683) (lf 9371954879332323426328) (lf 1302683) (lf 1302683)) (node (lf 141300197744825) (lf 900825486644019264) (lf 141300197744825) (lf 141300197744825)) (node (lf 1049465172316979368) (lf 1153019372550635562) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 1144021517400522768)) (node (node (lf 88859811120682653817520134) (lf 9371954882630858309662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302231115) (lf 140752454975524) (lf 5302231115) (lf 5302231115)) (lf 17248952557) (lf 954870336271843392))) (node (node (node (lf 84122371432581) (lf 7822284257551779889168) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417385) (lf 102266795671606) (lf 1417385) (lf 1417385)) (node (lf 2023647) (lf 1071950177184858124) (lf 2023647) (lf 2023647)) (lf 3178761)) (node (node (lf 1220629) (lf 113259898847256) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 7600923349557583544374) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 140753864228980) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 10551960965571011592206) (lf 774706005379743774) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55531042086981) (lf 9372026958916594040896) (lf 55531042086981) (lf 55531042086981)) (node (lf 110016382146554406048989228) (lf 8560145031993947045938) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 900827138461597726)) (node (node (lf 57728185999399) (lf 8264961092519480180776) (lf 57728185999399) (lf 57728185999399)) (node (lf 129756131049668) (lf 828737101985054728) (lf 129756131049668) (lf 129756131049668)) (lf 8523817079) (lf 123158389522528)))) (node (node (node (node (lf 1335435) (lf 8264852992934283558928) (lf 1335435) (lf 1335435)) (node (lf 15637749897) (lf 918826691014000680) (lf 15637749897) (lf 15637749897)) (node (lf 6510206993) (lf 7231889363602151653384) (lf 6510206993) (lf 6510206993)) (lf 2056435)) (node (node (lf 909820593553129611) (lf 1008885489422041104) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 102816619585683) (lf 112163071557696) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564270233) (lf 1044923084010487822) (lf 14564270233) (lf 14564270233)) (lf 3522841)) (node (node (lf 12282159251) (lf 9371783742546483036184) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705567) (lf 9371810782835944980538) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906676901) (lf 1062939679261163556) (lf 15906676901) (lf 15906676901)) (lf 3252619)) (node (node (lf 12953329809) (lf 7527109338470707314718) (lf 12953329809) (lf 12953329809)) (node (lf 5302198343) (lf 8855446073854818779212) (lf 5302198343) (lf 5302198343)) (node (lf 69826438291535) (lf 1071986461069115452) (lf 69826438291535) (lf 69826438291535)) (lf 12483584058))) (node (node (node (lf 13221568645) (lf 6862963493724590800912) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898317) (lf 131952938975276) (lf 33538124898317) (lf 33538124898317)) (node (lf 1990867) (lf 738668406630367244) (lf 1990867) (lf 1990867)) (lf 2089087)) (node (node (lf 113809185431691) (lf 92369177608216) (lf 113809185431691) (lf 113809185431691)) (node (lf 9076653869361651925158) (lf 123158993305676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 1153049057485979662) (lf 6510321749) (lf 6510321749)) (lf 3244331)) (node (node (lf 119307817394325) (lf 8855355973274968883224) (lf 119307817394325) (lf 119307817394325)) (node (lf 140200551866527) (lf 954865383637680186) (lf 140200551866527) (lf 140200551866527)) (node (lf 66528037642313) (lf 7010564480006927826982) (lf 66528037642313) (lf 66528037642313)) (lf 878285499884830736)) (node (node (lf 10773096719422698307588) (lf 7600977379558972555294) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 110514274869385) (lf 122604673794056) (lf 110514274869385) (lf 110514274869385)) (lf 1974385) (lf 1597560))) (node (node (node (lf 1122313) (lf 139647641436176) (lf 1122313) (lf 1122313)) (node (lf 1368207) (lf 8855355984270085161004) (lf 1368207) (lf 1368207)) (node (lf 778263) (lf 882795691481792524) (lf 778263) (lf 778263)) (lf 141304358904001)) (node (node (lf 1140973577) (lf 7527046284777389129752) (lf 1140973577) (lf 1140973577)) (node (lf 106115288719513) (lf 16107110512) (lf 106115288719513) (lf 106115288719513)) (node (lf 140752589668512) (lf 1071957877122252856) (lf 140752589668512) (lf 140752589668512)) (lf 3227973)) (node (node (lf 10671579283) (lf 7379454321087469649950) (lf 10671579283) (lf 10671579283)) (node (lf 12953526433) (lf 8265060184905422045248) (lf 12953526433) (lf 12953526433)) (node (lf 7315742763) (lf 882798990016872490) (lf 7315742763) (lf 7315742763)) (lf 864780748853870616)) (node (node (lf 100616656707719) (lf 100066832859176) (lf 100616656707719) (lf 100616656707719)) (node (lf 13758980235) (lf 116010825252920) (lf 13758980235) (lf 13758980235)) (lf 16577896691) (lf 109964249989192))) (node (node (node (lf 110511187435657) (lf 9371810759746200797200) (lf 110511187435657) (lf 110511187435657)) (node (lf 1581225) (lf 113261912113206) (lf 1581225) (lf 1581225)) (node (lf 2023575) (lf 140749836845068) (lf 2023575) (lf 2023575)) (lf 3326217)) (node (node (lf 14295408787) (lf 10201530392) (lf 14295408787) (lf 14295408787)) (node (lf 1126004372998078634) (lf 900819989085880374) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990819) (lf 6567806592340562624548) (lf 1990819) (lf 1990819)) (lf 3490145)) (node (node (lf 88521357582479) (lf 105563719991326) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681115941660810297348) (lf 8265060189303468556360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726061) (lf 1044936275599523896) (lf 15906726061) (lf 15906726061)) (lf 107212987891742)) (node (node (lf 57727112224777) (lf 8855274917277769089064) (lf 57727112224777) (lf 57727112224777)) (node (lf 15839371460) (lf 140746615259144) (lf 15839371460) (lf 15839371460)) (lf 16577880247) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7526956208386795044880) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 7600923341861002149928) (lf 12416524455) (lf 12416524455)) (node (lf 1071978770998050958) (lf 140748226887688) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 66528306077753)) (node (node (lf 7379454313395251101828) (lf 900799098364952592) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1974417) (lf 139650191573046) (lf 1974417) (lf 1974417)) (node (lf 5973385241) (lf 130849266171916) (lf 5973385241) (lf 5973385241)) (lf 3326221)) (node (node (lf 954846693886673028) (lf 7600878297068635340824) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738222026797) (lf 9371873831031705026614) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258149) (lf 8707628904894762926116) (lf 7047258149) (lf 7047258149)) (lf 3178857)) (node (node (lf 10805829785) (lf 123155906297886) (lf 10805829785) (lf 10805829785)) (node (lf 125908377215173) (lf 8855365006862502707272) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177901) (lf 8781505964177399201848) (lf 16175177901) (lf 16175177901)) (lf 11544059948))) (node (node (node (lf 872488965) (lf 6862945479326081286160) (lf 872488965) (lf 872488965)) (node (lf 10994736881380117200906) (lf 8855446054063609479208) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7584096333) (lf 882780298319200264) (lf 7584096333) (lf 7584096333)) (lf 17114816699)) (node (node (lf 9887797121270329483274) (lf 6715326495137909162008) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8929061901273685835922) (lf 12885884992) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608356753915930) (lf 7010510423617259749390) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178789)) (node (node (lf 1253401) (lf 864774699392434200) (lf 1253401) (lf 1253401)) (node (lf 12953575607) (lf 9371846811632964010042) (lf 12953575607) (lf 12953575607)) (node (lf 7047274567) (lf 1153025969217847332) (lf 7047274567) (lf 7047274567)) (lf 3506553)) (node (node (lf 8265006124671624741008) (lf 9371783745845017919518) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13893165191) (lf 9371900865823608832078) (lf 13893165191) (lf 13893165191)) (lf 132507192058063) (lf 13423370312))) (node (node (node (lf 1006706695) (lf 9371720687753653223440) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 8855256905078282829868) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762089264516544363790356) (lf 1062927584632881164) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141304358985967)) (node (node (lf 13892722831) (lf 7527028270378879615000) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 123159127523406) (lf 1515577) (lf 1515577)) (node (lf 778271) (lf 1062939682751217700) (lf 778271) (lf 778271)) (lf 3424567)) (node (node (lf 7969822190145161576596) (lf 8855364980474223640600) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9371810785588751548574) (lf 1080966173204283450) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 132506789404873) (lf 1062940778772791334) (lf 132506789404873) (lf 132506789404873)) (lf 9664225296)) (node (node (lf 1026915284316102818) (lf 8265069173412979130398) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1044953874296258756) (lf 116008006680590) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132507192107241) (lf 1008913531129298998))) (node (node (node (lf 79791760533807327459983364) (lf 7379535378184181071888) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040419495) (lf 9371900847131911159852) (lf 16040419495) (lf 16040419495)) (node (lf 1777863) (lf 91263491948556) (lf 1777863) (lf 1777863)) (lf 1157564758318907584)) (node (node (lf 10805715081) (lf 774702706844860440) (lf 10805715081) (lf 10805715081)) (node (lf 105565532897432) (lf 7527109351664846848054) (lf 105565532897432) (lf 105565532897432)) (node (lf 1990885) (lf 17181179964) (lf 1990885) (lf 1990885)) (lf 3375445)) (node (node (lf 10805797013) (lf 6862963501421172195358) (lf 10805797013) (lf 10805797013)) (node (lf 565315) (lf 8265069192104676802624) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 1153025969620500522) (lf 15906726091) (lf 15906726091)) (lf 107212585238552)) (node (node (lf 127005875298439) (lf 113260972589096) (lf 127005875298439) (lf 127005875298439)) (node (lf 1679437) (lf 130856044576828) (lf 1679437) (lf 1679437)) (lf 66528306159701) (lf 1008919577168183374)))) (node (node (node (node (lf 1335429) (lf 6346391609265000529936) (lf 1335429) (lf 1335429)) (node (lf 11342749833) (lf 8855337967672552390696) (lf 11342749833) (lf 11342749833)) (node (lf 6510207053) (lf 8560027915313891016712) (lf 6510207053) (lf 6510207053)) (lf 13872496543863466033208)) (node (node (lf 1006739467) (lf 8855355968876922372112) (lf 1006739467) (lf 1006739467)) (node (lf 16174817453) (lf 113262180548666) (lf 16174817453) (lf 16174817453)) (node (lf 5973286937) (lf 1071961172301299724) (lf 5973286937) (lf 5973286937)) (lf 3293455)) (node (node (lf 2080563219) (lf 819738703118647320) (lf 2080563219) (lf 2080563219)) (node (lf 35738356244511) (lf 9371954895824997842998) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778560549) (lf 7010564478907416199204) (lf 6778560549) (lf 6778560549)) (lf 3178861)) (node (node (lf 123705863954585) (lf 6863008537417445982238) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747289221) (lf 9371900862525073948744) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307497500845) (lf 140750239547452) (lf 130307497500845) (lf 130307497500845)) (lf 837764099630121004))) (node (node (node (lf 1409392645) (lf 7600815242275805528080) (lf 1409392645) (lf 1409392645)) (node (lf 12550758539) (lf 102266124582956) (lf 12550758539) (lf 12550758539)) (node (lf 6510157841) (lf 140746615652360) (lf 6510157841) (lf 6510157841)) (lf 16846332141)) (node (node (lf 43432789811215) (lf 7526983234382605828120) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407855638) (lf 116561655005256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 882783596854083598) (lf 1728715) (lf 1728715)) (lf 3162407)) (node (node (lf 10330573028832560988168) (lf 7822320290746845429784) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114341567) (lf 9371864826031473524794) (lf 17114341567) (lf 17114341567)) (node (lf 16577798375) (lf 1153049058962374692) (lf 16577798375) (lf 16577798375)) (lf 3416479)) (node (node (lf 417827) (lf 8855301933377975222302) (lf 417827) (lf 417827)) (node (lf 4899528773) (lf 1080977168320561230) (lf 4899528773) (lf 4899528773)) (lf 140203773485263) (lf 13826023502))) (node (node (node (lf 9597689991) (lf 109960827043856) (lf 9597689991) (lf 9597689991)) (node (lf 15906218149) (lf 7600896322462261133356) (lf 15906218149) (lf 15906218149)) (node (lf 134704470204565) (lf 129753110380556) (lf 134704470204565) (lf 134704470204565)) (lf 9445881521099197104318)) (node (node (lf 10671480967) (lf 8855193843688383250456) (lf 10671480967) (lf 10671480967)) (node (lf 31339772715033) (lf 123159530176596) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826975) (lf 855777398426681386) (lf 1826975) (lf 1826975)) (lf 3375425)) (node (node (lf 1269787) (lf 9371900836136794882072) (lf 1269787) (lf 1269787)) (node (lf 175926223028280) (lf 7600959383852160712768) (lf 175926223028280) (lf 175926223028280)) (node (lf 1080992019110461640) (lf 8781695105466144456742) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 918841536031588368)) (node (node (lf 10846928731713944436742) (lf 954849990474891294) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1044953874296258696) (lf 17181597856) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16175194345) (lf 900827140743299136))) (node (node (node (lf 92919001325703) (lf 7379562399781945344016) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040386703) (lf 1080958476622889004) (lf 16040386703) (lf 16040386703)) (node (lf 2023635) (lf 855777391849848844) (lf 2023635) (lf 2023635)) (lf 3318163)) (node (node (lf 10403094675) (lf 105563317338136) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 837769594302578742) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 1071984265401319528) (lf 1990887) (lf 1990887)) (lf 3490135)) (node (node (lf 1261716) (lf 7822194193255813709854) (lf 1261716) (lf 1261716)) (node (lf 1663171) (lf 8855392024062220468288) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 1044932977064640562) (lf 16040943787) (lf 16040943787)) (lf 878296495940796446)) (node (node (lf 22542605918217) (lf 11275272232) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315496973) (lf 17180647484) (lf 7315496973) (lf 7315496973)) (lf 16443547861) (lf 1144027565989544014)))) (node (node (node (node (lf 1335431) (lf 7084261372214724771856) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 7822338313941447966760) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583948873) (lf 8781397851398063046664) (lf 7583948873) (lf 7583948873)) (lf 8523833459)) (node (node (lf 13624270987) (lf 927820696129224720) (lf 13624270987) (lf 13624270987)) (node (lf 1080969475229286544) (lf 12483231802) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 14564368537) (lf 1071986461069115404) (lf 14564368537) (lf 14564368537)) (lf 3408153)) (node (node (lf 10268893319) (lf 8264979098121896673304) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956063) (lf 7600923351756606799930) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638241445) (lf 855774093315112996) (lf 15638241445) (lf 15638241445)) (lf 3162479)) (node (node (lf 10805780625) (lf 9371765731446508404766) (lf 10805780625) (lf 10805780625)) (node (lf 8412670170696942895236) (lf 8265069198701746569292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574827) (lf 1062977062656868412) (lf 69826572574827) (lf 69826572574827)) (lf 94568939716652))) (node (node (node (lf 4630814725) (lf 9371702673355143708688) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 113261241024556) (lf 33538124898341) (lf 33538124898341)) (node (lf 696403) (lf 8707908112678497615880) (lf 696403) (lf 696403)) (lf 17181917420)) (node (node (lf 9961593089371192508422) (lf 8855148807692109463576) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101717107957927) (lf 139651399532616) (lf 101717107957927) (lf 101717107957927)) (node (lf 1663131) (lf 140747018305550) (lf 1663131) (lf 1663131)) (lf 3326247)) (node (node (lf 88520954929289) (lf 9371846792941266337816) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551866551) (lf 927843785873408058) (lf 140200551866551) (lf 140200551866551)) (node (lf 15503777959) (lf 6567806593440074252326) (lf 15503777959) (lf 15503777959)) (lf 3441023)) (node (node (lf 1466531) (lf 8855337962174994251806) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 9372026976508780085344) (lf 57729259970569) (lf 57729259970569)) (lf 16040911055) (lf 16107462768))) (node (node (node (lf 10134610055) (lf 123154966773776) (lf 10134610055) (lf 10134610055)) (node (lf 1400975) (lf 837764096744439852) (lf 1400975) (lf 1400975)) (node (lf 1098995421161226388) (lf 828752495148040204) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249067233)) (node (node (lf 1187857) (lf 6715389545532692463640) (lf 1187857) (lf 1187857)) (node (lf 66524816023593) (lf 131956428636256) (lf 66524816023593) (lf 66524816023593)) (node (lf 140752589668568) (lf 101165807665208) (lf 140752589668568) (lf 140752589668568)) (lf 3547567)) (node (node (lf 1269907) (lf 9372026936926361485336) (lf 1269907) (lf 1269907)) (node (lf 12953575585) (lf 9371846814931498893376) (lf 12953575585) (lf 12953575585)) (node (lf 1080992019110232232) (lf 828755793951522858) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 878288798956634136)) (node (node (lf 10847144912192639614982) (lf 1080950780041494558) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7181279307) (lf 116009617293350) (lf 7181279307) (lf 7181279307)) (lf 17248952553) (lf 1080969474624847936))) (node (node (node (lf 110510650499205) (lf 8265006115321614434320) (lf 110510650499205) (lf 110510650499205)) (node (lf 1581229) (lf 105565330604086) (lf 1581229) (lf 1581229)) (node (lf 1826967) (lf 140748897206284) (lf 1826967) (lf 1826967)) (lf 3211529)) (node (node (lf 46730922074131) (lf 116558433779736) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638576115755) (lf 864791192066850870) (lf 34638576115755) (lf 34638576115755)) (node (lf 1925315) (lf 747687702123823140) (lf 1925315) (lf 1925315)) (lf 3375457)) (node (node (lf 10551960982613777399830) (lf 9371720695450234617886) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412128261) (lf 1144019866925072448) (lf 46734412128261) (lf 46734412128261)) (node (lf 16175177963) (lf 1153025970157371442) (lf 16175177963) (lf 16175177963)) (lf 1008913529518686238)) (node (node (lf 57727112241161) (lf 819747499211669544) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758972100) (lf 74770817318920) (lf 13758972100) (lf 13758972100)) (lf 8121147447) (lf 1144037463741677664)))) (node (node (node (node (lf 1597579) (lf 8855148803294062952464) (lf 1597579) (lf 1597579)) (node (lf 10994520700901422022666) (lf 9371864816135868874792) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7583948817) (lf 8560054936911655288840) (lf 7583948817) (lf 7583948817)) (lf 2056427)) (node (node (lf 42334217707533) (lf 9371954874934276915216) (lf 42334217707533) (lf 42334217707533)) (node (lf 133603213631667) (lf 113262583201856) (lf 133603213631667) (lf 133603213631667)) (node (lf 1007709) (lf 6272631653468280750094) (lf 1007709) (lf 1007709)) (lf 3359007)) (node (node (lf 10671546503) (lf 7379562404179991855128) (lf 10671546503) (lf 10671546503)) (node (lf 69823216672799) (lf 7600959380553625829434) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443547845) (lf 1071946878650122276) (lf 16443547845) (lf 16443547845)) (lf 3375481)) (node (node (lf 15100813457) (lf 7822257243650597011486) (lf 15100813457) (lf 15100813457)) (node (lf 13893181639) (lf 1008918474770874444) (lf 13893181639) (lf 13893181639)) (node (lf 13503521126143666995278) (lf 1099008059235991612) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 13087752250))) (node (node (node (lf 11074183301) (lf 7527046280379342618640) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723179) (lf 11543707692) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728659) (lf 765690004797243404) (lf 1728659) (lf 1728659)) (lf 14093884496544902398014)) (node (node (lf 87420906365063) (lf 6715371531134182948888) (lf 87420906365063) (lf 87420906365063)) (node (lf 9076653869361651925142) (lf 131955086458956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 1062930883168141332) (lf 6510321741) (lf 6510321741)) (lf 3309867)) (node (node (lf 101715631349897) (lf 918817894920978456) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819292319) (lf 9371900854828492554298) (lf 12819292319) (lf 12819292319)) (node (lf 66528037642281) (lf 828753594928267302) (lf 66528037642281) (lf 66528037642281)) (lf 734173610343907344)) (node (node (lf 88255274378863047984037892) (lf 8265060166213724373022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 14160461836) (lf 128106595147913) (lf 128106595147913)) (lf 62129856946281) (lf 17046986878))) (node (node (node (lf 22541666230281) (lf 6863008529720864587792) (lf 22541666230281) (lf 22541666230281)) (node (lf 1958055) (lf 918828890037256236) (lf 1958055) (lf 1958055)) (node (lf 974871) (lf 1044925280483049484) (lf 974871) (lf 974871)) (lf 141304358772929)) (node (node (lf 1140957193) (lf 7600833261072361553944) (lf 1140957193) (lf 1140957193)) (node (lf 101717107875993) (lf 139654083887216) (lf 101717107875993) (lf 101717107875993)) (node (lf 876647) (lf 140749837697080) (lf 876647) (lf 876647)) (lf 3293509)) (node (node (lf 10671579275) (lf 7600815249972386922526) (lf 10671579275) (lf 10671579275)) (node (lf 17248559289) (lf 8855355995265201438784) (lf 17248559289) (lf 17248559289)) (node (lf 7449960491) (lf 1044928579018129450) (lf 7449960491) (lf 7449960491)) (lf 878307490654584856)) (node (node (lf 127005875314855) (lf 102265856147496) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772278987) (lf 140751649833016) (lf 15772278987) (lf 15772278987)) (lf 16443662515) (lf 1144024269602144328))) (node (node (node (lf 110512261177481) (lf 7527172381168909221904) (lf 110512261177481) (lf 110512261177481)) (node (lf 1384593) (lf 116560447045686) (lf 1384593) (lf 1384593)) (node (lf 9076798002143725928598) (lf 104457765879820) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3178765)) (node (node (lf 10268876933) (lf 139648178307096) (lf 10268876933) (lf 10268876933)) (node (lf 1126004372998078618) (lf 8265060179407863906358) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8929278100447367282850) (lf 6789167521225479897124) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795)) (node (node (lf 8191075032088930599054) (lf 109961766567966) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115943859833552900) (lf 8855355999663247949896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307900154029) (lf 1062950674377441336) (lf 130307900154029) (lf 130307900154029)) (lf 11275624488)) (node (node (lf 57728185999369) (lf 837761897721184296) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 639585917903945736) (lf 1695823) (lf 1695823)) (lf 17114783975) (lf 6198790635077291409424))))))
set_option maxRecDepth 524288 in
private def p24220 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18fa15ec12d0d36183a15dc2bb08fa0af234bc10b0d2d1b8e37181769df3180476d4ef78202046424b81469db7133432c8eda9d03133c7404e5d866e397277ac5f5062239f2779c1771de3399c1a74eef898a17d418886190c7e39941a64eed80fa379a775c07500d6009270ec4391c393ba639986c49dcf05540b64ee58b623b82771ce910e3d1bae39986eb08c13b862fd85ff09fd3a162528e848daf179430744d78992126426b46d58dae1b52744c6951d1204b276fc2e519bd3b762c283f89db7186c3264ed980c204ba76bc4c30bee186418d863f1d26134a76ac66509b536ee267833d1b753b4e32b84da9da3123429e86109d9313240c68ec89d0737bc741417f82aa05fa767c43d09753a0e19982ff06020a7c7414ecd8a66154a765cde902d93b26090833f1b5d3b1e06480249d8b0c9c1b24ec38c3a18d274cc0c71bb91bf636786d30e661bfc34f86fd1d3205da73fce7f02161c040bb86a58dae1a92760c4b90c691b1e39286c69d7f1bec34cc7250d313af673481769d77188431a4eb985320bfa75bc6cf0da61ccc37f869f0dfa05dc25084d29d6b0c5473d8e8a9ccb39943984331899a0cc46d7432986521a7a759c6250c4613fa74ac43d0c46178a351c6a31d2a0d32758c4cd0c4e0cf4329445588721152757c38108a13ab61ec83f69d57044473a4ea982423a72753c43908a13a9637f86fc9d47158c2e38e549d4337140964e9f821639d274ec1891b5d022e26683450b561942044c0890012022a74dc4cd068a19326f6c52d0a2237b274cc45b09a53a5e2d885b509fd39ce2d5864a8b4316842d284fe82bf13140af43298e661bda0bfc4cf065204840c0415f89a61bdc399869f0e6239ca05fc11f017d02e60af80b902fd1a5e24384370d2d3a5637f86d29d271bdc748c7330e613a3e3108e8d8b0a18da745c4c50bf20c5431f4e8981ea05aa743c10102d53a1626285f9063e18fa741c23109fd3a0619a81211b7539fe24584d29cfb18fc73dc7310e661b3c1a54e7981fe03ec0124e77873e0f3a73ac4c7061e054c0bb4de5886e120c22486e99bca36c234bc449025a1ba439786969ce705dc22f863e9ce30cec3264e6f8a5a192a736c6ff0d4539ae37e86ff0e4d39a61a58e678d3e399639986ce9c23046430082be87c70f8c25d41bf8992384201bc037037d398e24a84529cc30e0422946af85b21244097467580d21abc39586749cbf14dc29a847e9cbb189c72dc6010c9901660d9853700b11a6e39386ff0d35396628885509caf144c2a84e558a22164a729c44f0be107060d481c083a30aac29581d09ca3026425d4e4f8ba61444299820b0aa11c560db87149c9b157c7254df788ce11a46fb4e4b8126088a0e8c1a903da0742724c1b70bbe0a8a723c1b70bc20a8a36fc6f50dbd1a9e70986a6838706a40e14e45836e139c1514e4385ce0ba613e82e89c830e8c0124e3f812202a271ec49508fd37b62e3855280b301640f44165808237b20b1c16502c6009271dc32305f51a0639686808e371af43358e0e8cd319a4003437f86ce1434221837e8d3b0fcc25d4673825e19be339869c8bd712d41fc40f98bd603e4337871a839706c428b81ca9c7306c40e5439986d60e6271bc521038f06c40e3471581e23862338c6710e29384e39586ae844b02441f88e13044938d60d880430a46072a359c52d0aa119ae33586b28443157411045658aca159c25d41e789fe00940f384ff004a180c09182c29c671ac435dc72d0d7538c60ad82fe839b06c40e64e2f8d7219fa716c36b0086148c1ca4e2b86d6010c29183968d2706ac0e8466f8cde1a4a714c1b10a2e071a35cc72b0d711b0e358872d0d85389e1ee83f89c4b00541d18107093a0f3a711cde902dd38860548e1f8e261a1637a86849c3b125422a4e1b8d061b7638e86dc9c33177c15241c58362071270bc1b10086148c0e446a98e3a1aa270ac571013608ca709c5750d721cac3874e1189261362707c1ad0096074a706c7330d3d382e28d86329c13177c2f848bf85ae0b3416c88be9c0f0b4416d89009c0b06dc0ab815b0549380e024852903a53806232846302b237fe04d84ba9bfb17d43088dfb869e37e639187250da137de26484d50c9612d420145598992126426c40bf817e37d22abc55909c6155a6fac15502fd37ce2658dd69be30f041dd847e8ad715ac2dd4def8c5618a427f43d182ba06140af802487970f4423383ca9bdb0dac227851f073115b60d88523039915ae2b6856b097537ae24e81489bd3055c0ac80249bcf12740a54de58df2378e39786e89bc3057c04e4ddf87c2102a22ec45f08ba18fa6eec4cb073e0f642024ddb8c42376611483009baf0e7c2044dd58c4e193a6e9c4c909ad374631086389b9f0f641fa4dcd899a180431386531b9709b41804dc9898e124408582d902f6371e0978dc58d3e1ccc34a4dc3898e054c30c81790dc718fc0a6c6a30dfe1ce20a1c14d08d6050a17ec6db0e5a1b8a17dc2fd09720bea0aec11b02ba06126e0c5130a9d36fe2bd858b09fd36f62be858d09fd36ee0b081809b7302041e647bd8f7a1eec27f4db789220b4c3074db5862636aa6d9c5c30b82365a6d8c4c3090612f42694daf82aa06026d6c8fd154e0b2c5424dab822205da6d4c0f10545369e0d481be98bb3174018802b17f5317662e80271819) (q (ReplayFast.packedGroup 6 0x194a7e9c479079d3f461cf84029f9f36fc79b86329f9b045c0a24fcb832e01f40a145778b0215da7e4c4b707f13f1e28f83969f8b02bc0bc4fc3818600927e0c041072d3efe75683d91f7b0e5c28d83f88193061406480cf00493dce1ec8f729f773e8431c4fb9866e194a701c0ad1c05076e0ed805a9f6f01ec0a140b9822a02e405f8e788bc70a7c2f14fb58a460e627d9c5851c4d3ec618c81531eb53d5e08b8f569f5f158c2c94fad88f2102a7d5c61b0caa3e327d4c4b50c713e9e057870c9f4b0c7479f4fa38bc236a20c0c15502420cfc0c04fa1896a0fea0efc1df0c0614e274dc61b1d353e7e0ad86211f353d9e0a98f669f3b3cdc25d4f9b8c6e18d425d85190ace164a7ccc3db09fd3e5e6df83db07e93e56252863e9f2708bc1804f918d2a3a167068e911b573a146d54f8f8cae186c7c6c6011f170d043264f898926374a7c3c5a309fd3e167bc869b1e453e0e0b081849bcb379425d4f818c323dfe2fa863e9e7b179479e4f2385a63c8a7bec39f08093dde2f28f769ef70f741fb4f79821a0b4c0974f7786e21112392c1230e493dd606384069e8b3abc1c08f449ee716b42034e939d26134a7b8c4471bc61be426944a7894e1ce27b7c11b00493db62358df49ed7147c1ca4f6987b2100a7b3c61906321b8a7b2c5071b4d3d8e0ad816a89c3186c3274007800e13827b0c0c708113d7e32b8e5c9e4f0764161456d808615b276bc61b0c993ade30d864a9c9716843254e2580820e52703c0c51dfd380e1ec84049bcb0f740124dc38d0a02aa397c039007a114a396c1230e57015423f4725823a0092112c5090449130e2618eb68dfb130c37e4723801238921e8c4cf07a11c760a98f268e3312f46f2471789123b5a386c31d1b8500de28780368e1706ac725470585ae381a37fc1f71c0508860d6822082f3131c0bc41cf8356073a14dc1af0535074e0d581d283af06ac0eb4223835a088a10fc1ad043d089e0d6822686f70d9c1bd437d86ce0df21bcc36706f1112621b8448888b10dc222463f898a18fa0bac4c702e905ee263817a8c83131432041bd835206f2253c6ff094d1bbe37f86ee8cf31c7433c46f18e5a1bc236dc72d0db5118639284608e071c9439145618e5e1582376c72f0dd91b3636687188deb1b3438546e18d9a1b82347c6f50d1d19ee37a867a8cd31cac33446f38e561c5a344c72b0d111586386856089c31c1427046f18e061382253c6f3094d1bb637884a688c31bb423046ef8dde11827aec5f51e0318640a98f0083ab06ac0ea4f5b822205de26381769d5f12547574f5982aa061c08a81808c8713143214db78bee36da6dac4c71b6939be2668e6e9e1b186c786433183160cc2731c4391cc53b4e2668ed29dab132476a437f806a0dfa726c1ad1c9902fe26780be9beb133c6fa4e19836e38626eac4cd1ba9377e2658dde87230dac1c8439786d60e5a2f1c43d0bc507260d881c883d306cc0f444dd8992137222bc43908ad114e21c845287cb0dbc1f2439386d60e4a1cac36b07291016265840487570db41d54233836a08ca203c4cb080d100e26584028813132c204440b8996102a329c4cd0ca5192e266864a8c9f133432742a5836e0a92153c1b7054d0a8e0db82a2854306dc1504da9836e36a26d7c4cf1b5d060626781808307133c0c1464d899a1932328c4cd0ca13bfe19a8efe82ff062c0bf4ef986563be274ac5fb1d2938560da8e1482bb133c0ae4f57804a39e408981449eab13240cf84dc9ea700f40414f5182420cfc0c2c4cf03093a762678e9c9e9f0e8423f4f4d802a041a339c48b0ce636c27a5c3d907f119ce33987009e9303140b08339099e06240c14ea9899a0d0c7544f4783c614e27a2c63107f9114621c85ef08a139be2ff8e6e8b4317bc2f685a09e8704140b445778aee3b8205cc4cf0171136626484d89ce313343138e7089a7130c2694f4189220b6c0328543025e1a6c3084f3f898e042c0bb4e659cca0d3a79ec0f508a93cee22d869e9e731b3c1a64f378c3e187427f4f35897218e2799cebf02513cc61718d809e5b16047964f2f891e04ba796c57709fd375e2d68dd69deb131477a4e738caa186c7394f2b8c360d147864ef58c323bd2399c6110e3e1cc639984c50e6218fa26dc4c909b539ce2668e729cd739ac308415f82be116c22c86e29e5313342d4864b08f2031c2044f278912186418e815e9e4b0b44791c5f70c21396e26783431cb5375e26780d31bad111e21b8446831f133c24d818f09b53bce2638ef28d3f131c1a786cf0da21ccc392869f0e4605dc22f86109e0f158c7704efb85ae0d3a336c3170bea0b5c263810b1e0e3bea003c0070dea19b278fc6211e3d39fe2638e7e9e43042c0964f1f86763c3278ec05f025d36ae263831f1b5539762668e5c9e3707fc6094f198286305e0a2811905c9304623d8144826330e460881f1182d04a6098845b02513c5e33084d69e1b13347864f159dd21b3a789c6990da13abe21c8eae9cc310e47304f118e023c3e36a83509e1b19542d5864e9e170e141fe4f098b0a18ca228c38708a11b163628f078e663c16367834e9e07161431c4ebd898e3af2733c30f02160d2c7338e749b9b0cdc0b08dcd1dfd3c0618e86e3898a1b8a15ec491057939f62628e7c9dff133c090816103093bf61ec84ba9df71a7c3988177094a) (ReplayFast.packedGroup 6 0x3ff430d84f709d2196432785cb04ee164a011c61b0cb20a247fe8edb09d2193c2c88023064a421a011c59105123ff400884e9039a16441448ffd1db6008c7fb85fb1df20a3c1538c54851f0a247fe8edb004617ec77c828f054f0c94153428f85123ff47fb865905f61e446aa8d7305e635da144cff70cb2186c32781b7036206d41448c550b561e52144c2351db617fc32c8289051e238467e479584fa1e543cb8ff71db617fc32c88e113b614fc6804cfd9fee06d40db82fb036234446838d0d1a1e33f2688c27713b5341e68081b5036606dc0f88d371a7a34ec179907e9a0306d40db82fb036234446b78d751aa608dc1798cfd84ee1e3a63cc51b0a3e18ea63bc9ed0a7a278a634c58b0c6d315662a8c771aa2090c6344c77846e08e463c4c5599fa343411e8c5498e731cc6858c7704863592639cc73047a08dc6324c73a126348a636cc731a0231b411d8c589a0309046804c73990a347411c8d6098c3318411e82431a0d3186639823718c1343e68782f319f9171e2e38e58a10f06d42b790870465423630d86369acf0bd46b347e98fe21f6420b87e8a10f007c7704e6b85a239aa7fbc6590c363fdc8438edb08de11a477c84cd211a3ff413b8786a11b0dbc1b584bb08a6059c08082e906c9421e76d86590c36193c8488235064a18dc8439095211a359432c861b0c9e18dc2b181b50466007c7fe509585e20bd484a824304b231ba84ac2591a0542461929090a127322411c8d64a12341fc3cf8ffc834b069476a48e191c21542847cc4b046e3122846c23505ee31fc12082391b1a421c68b4d01848e3402843c5630a3a421c0e64e0b8bde382c7534e6b891214fc73584d2a117083c0e250898a3a071a843c00f00223b82842c49309b5420e24484d2a03f062c7734e4b9c9618da7a1c54d1ced02fe0aa8f43017e3b2a7f3c1110bee122418f8fe71d8f407c2694e618c6e392c31a42b18e061a64763411f892a3abc73085e501ea047a0d7c1ab035e0ac2840c0f502e141fe0db81b505f61e72806c49102593cf62498ed49e0f12448064ec7892236dc79e812c823f17dc783411b823641946d781550306041408f8ec6a0fb0f84012507b8812101c23d84b7030941e624a8e60a0ef13b42a75075820a05c2725c61b0aee392a7d1c3011f460bea839cee10ca13ace7598ee58c9a3b9432750718916134a356c6f50d5940560b081829eb740547ad506f86f61b6c34540c3874e030c202506d9302103c4c1506b801a0a8a834c4f50be1419e3318e8c8237046c6d7506582aa05aa831c5910c6d41862c883faa0bf1514034867b8cf61c2282ec5e50579416e2c38636a0b3188417f5057896a193a7b7c11f1edd41560628182a0a712440308f78a0a3034c0c1504f89ea164a826c15707ca12ea825c23304da189432950498d521a0a81fd049207e2a1a824d04915320c644c6504986360c7c4bd503fa07e29d2823c4ef0be13d360048f4ca08b00fc821c52103994106005801b020d3fde7fd861b1db618dc2ee8ff68d2f12f434b503f863a25e2750c10b1d423cfa81ec041073140ee2cc8914a073127c26950378982112281ac5310a5e11fa819c635206312e40b6502f820e055c0b6427184e21012816c4bd089109c61388402a05716dc20348e18a262382814c10d0259409e0788106a04b056c0b6502386e6111a803c5f50bee2c3a7fcc5df1b513fc6049821e9fcf128424f86e29fcb08a41814f07821a0af2731c49909b529b6189811109860d2a534c08105be04646f34a6782b63fc2532c389020a398a531c40908ce374a529c5850bd63a32528c5851b9d291e2c283f492e31464783496f89ae236a471c09500492386288863a89fb28c40d084fc8b67180480c44fd8b6628c40c584fd1df2238453488e312e229b45358663021617d45238a5291c33be40c5896f11c2239445188e911ce12f4331871d148e23624b7cef903163f944b78a6714c629940858663148e3d745284fe5831628f43318a4712c63be45209015200d291e0ad862106421c5e7fc8eba89fb13f451d818b0e2e238445188d7204223a238bca39148e12f438b4f1d85b63c72523c18b148e3f9c7f289730cc636c475d86fb0bca1c0c6db4a478c42056c52386631d760c8c17f8fff8bbe3ffa523ca71148e40866d8901f9d0a1bda80ec32305fd3ffe6d4816e89fb3fec32c861b0c6e14642f884fd09f63ffa192cffb0cb2186c31b8519099a056c1928dd506023b6c2b181b508de3b8480dc36f097540662d58650a02f16ac6ea5015865236c22d9ca31034216ca809c32f0b721942808ce0d1f61403e23e8184a01b018429e8f8494a73c0452945b38b6628ea364c6c90d8e39b46d5c7371b55402e0a9831d0c32057a804c5f50c1d401e7d28a2ea00b056c0b745b3946210cc2d950038316258a800c0f502dd152e2a4854b09fd3ffe1978ffd9ff6186c32c86370a323b6c783864e9ff7196430d86349ff30bfc31b85df1fef14642f84717947e28bc516871714813fd613382c29fe7002c7114ff18c4e0bfa7f7c27d13b53fb616d853f0c253fae2dc86529fd3053c0b74fe7831625d27f2c18b12c93f8e11883009fc31b741bd4fa582a63e927efc05f0ce516ce0ce88388b5f16cc2d784fe9fbb146c1ca4f6782223d9a7edc6a50e513f6675284d29faf1c0c3074fd58c4e))) (q (ReplayFast.packedGroup 6 0x16ce18e8f8086570cac32e85b28daf0b1c36b45778aee18da14cc299203e2a9287ec40f16d10a6614c8aa4a07b146c81e509f820233f280ec39f213d404626686271bfe0c025dbc19d02e12c4616d89ec921b0b4c7904299921a0a62585c4211109243648689891df22bb456b84bf152a402c56f4aed83324092486c90d1311254624b81ae921b2b5c25f848909a61bdc7069107121a431487e490d864a2b7a14cc29913111c7631c86c9897205ba14cc71d0532254425f89510912243487f84d3064a1bdc808891885331c740858aed064a0a645db8b1122060b4c37d87030d3236dc80685e501ea3aec1b18f6285332bb4310815b021617d48838b0b05a61b2418f82af05324072883cfe715051c7638e88fb15ae440c37d86990922056c88390011e41441e16d910584fa27b287ecb491f622c42576d0fd1ff6008c2f2830b15da2b5c881c4bf20e12bb637b86fb1c1a1c0c8488db715d944066d48e4909ce13d42c98638a1ff25444ab8fe712191c7677c871c9d7f3afc838471d8e3a43f60858a951eba2b7a38ec95112ae246425f871ca1f70b644784af182163c024c7c313061e2bc2378c98f0de2269a87cc19f204943de24c8e769bfb0c5c398845b1bf93cee0a9830f1e7643ba78ac299069e3c5415750e99c1a3a4487450f586260b646fd8db69fcb056c3108fe4a1e70c5c75e84a51cf943c61838e66a1df054c1878ef2a1db03f40828024a1d7056c1998dda8e6317d418b834f1de61b3c2528730a1d30c5c873cf7f094a3cfa872c3111cca43426e2c30f021642446e286aea1c738347488179094a3dfa870c49105b2184276bc6571dad437e211842b10dd437619d86271bb3056c6ec50c382b205b2826c36d087611fa7abc01b087e413272cce590a2241fa793c25f04b6194a74dc289092e3dac0d74ddf88d63d5a060c0c103c2224a60bc25504a60b0a608c49d00fa305c7e543e182b20f8404e42c1836e06cc160499788ce3042449c3a300b5217e18b831112f50f3603e90c307991bc618789968ddf0f3c1e486ed8a2a0e62309c42b084e1044449460d8c1a116430945e78b5a3f422cbce9121a1040e14481af02063daa03dc11900f60b7c0a545738682180408c82df1e4d15860668dde8a4f0c3c189885e898b045c038814487af04040b841af82021152026c5f5090a183c2f381af0566013415743698672405217cc4db08d23a6a026c5f5098a10dc24284c10dde184430783690a4e01342818619098a14fc0e986b10de215cc2cb83d70ac20be4376506989ca41a286dc5ad1be5382e30d864d1dca11a470550d988ce1362436c0c70b721022431c86310da0c5442f50d7898a3a4437584a31efd218e186831110c5265e1868311132d43560cb8e869cd717dc735504b812a412a869c66114a53c762488f1c8173062405c4fed89223fb27c2c4911f09428e2b490a29fef06cc7fb431b862a0c6a3cac8e10f292e1e20d8b86a13b144c3594f2389223c8a7bcc4911ef1422e28f909c8b8f14b42e340cb87c2032a0d4c03b211500de0d480369a1f066c68741a589360692228c49508a1434630c83111efd433e34c90cd8da20d3a865c6a302f141f62048407074e41f271ec4391c7943260cf8558a18f01541de83aaa0ab06240aa9054832305540c850c5865e008a61cc36b06da13c427484951871430e27884e9214e1552860c36b06de0fda85fc4931d4d42f6063840499f30dac1b684f109d2126461cc3c7079201fc2a84131987204c40fb81fd19f142ee1b5836f07f5353e26590ae8f7b13a427d84f709e21ef2696c20f039132ee2cc80af19751d9e3b3853d0ec130e661c8d4f03de34b285cc47709750f361b5836d093a0f3285bc31d216b18fc859c45f02ed06e60dc8c6d048a31826dcc49d06d60db42a68db8a163133421d836d214b180485250af86de10ec856c15b0c4212ea7e2c31d1f890a2624b8288a157186c26690a986de10ec0aa84baa14f0dac1b6807d093a0f22523c36b06de291a852c11908fd428e1268592824b049423f50a185b2403284fc0bd07c2101284ec44f072d426e24d8ed29cff127c2528e7e97ab066427e4bcd8b3202bc5e64bc5978a2f545f846ff836e06d418141ab83561bfa0edc47308ee076a5decbbd17a607bc5ec46a78d4e070284cc4cd0992199a84bc1b5046613dc0125095897e402a788cf111b612f561218bd4a123054c79f50878a2e085c01d81c8a0ff13b42c94ffd895a12ac6ec4ff789e207940124f6790460c3c4364edb963a26ca571c31d15c507a602981e89bc315741114d758ab615d26b7c039010d354e2fc8f669aa31a9c69d498f862e0c54188898e933312f4805431b863e0c6c4cc4d118092344258ec31916391a4e15586929a7b157c1114d3b8096344269bc04b039d344629581d28aff15fc27f4a23883a10cc51146f583a6151437a86b69a1f126c26d4d0d80660dec70d80a29a0f00c46d34d018dc219f20c8c32d032133f60cc81708347126c0d184d88323064482a4c5581a63bfa3cac79516fe10545cc48e1884e23825c3c411082e2df2470c41b085a2de23cac40f08422e1a2d3c5a7074a100a1fac3d90b060e341fa40cb81963782229c19b0ab10a9e48f8eaf1241040e24b807502060512147c03d0a2a0f141ca40238cb2008c84642898202114a011c0230512) (q (ReplayFast.packedGroup 6 0x42f60cb83d6a023046404082df1bd53e9e6f490d489e7013455143d3809a13cc1e984250cde23c478b842b11f520162fa8fa687a7013427983d310093d7e335868287a719bc1e98f5f10053f5e2638153094d3d7e864866f1ebe3f5c208892c9faf19bc2118f5e97bf179430543d38cde200c87c866f1ebe067c26c84671eaa195c5ef90c907a6108c48843d382a6131c211892f126e10dc26084a707a642f27afd13d11f5201602684f30cde2014864913d123e108c4924ef182a60c3c7788178829b128424f8179029a3dfa780c5f521a23c0439b845b1fad3c563008341225939c629f860c9bf737ec30745718c4e404418083e58ae20f925efc19f037d1a6e2fa870c8cdf19bc78a869b0cae3aec31386370a32056c37f84c9215e3d7c16c862709920b9c5ef8e70a29f189c873465b8cb6405e19d9016a09b124c22a466f8d363c548aa914f08561a6c78a866f209a45560ad8f23821643a434a8f22a29f19bc78b8ade9c830db4720504da1922172337d04d08561a6c78a82d902b6042c3378317219e3c8e80090a08cdf413478a810b0d36056c0b780f5214219bc39490f91e45413634d8f1505b2056c8a783172099453e8a78425156d453e78a82d90d36056c0858491229e44dc87485e51d123aec0cf866110b1453e42e913d15bd416e330905a87630ec4230514d85a629da86fc6210602376c11885929e2b437c78a90c92299437e78a8f17154939c625d85671dc239c278acf150d3643e486f4f15954a2a6c89e842510991a6e78a914f0d3612648ac90f58cae374a576cf3715d91a6e8aa91570cae186c31a85e51eaa212c16c810b0d3643d48adcf8f15c9456616c810b0e622a628abd15505b22a642fa83171cba2a2c38f8ed0a2ab454c54c8a950f3e1e742bb515385b2042c39851518bea43ca8a7cf1522970b6408590ee9e47213c42e853d1f1e3c8c42451458a3614441e34f159e2a45148a5914d885621328a5caa51e2e45264269147884a2a6a8a2c6571ea9450e10d82eca2831a0433b513f8e2e2aa289ec6611ea944ee16c810b0bee0c4c866c29b219944e630083410ca540663008341203144de16c84910bea0c5c89b5135815e300a896c65b203137de32d85a909ba37dc6e9511d8c02192a827c7250c02413a87bd0f715351a6e24880610a7a04bc34d860c9e2b042c75eca891eba2aa26dbc5f7059a183a2a7c5110a9d1b1e29f8f3a85670b340888ebc85370b6438186990d8e3c8c6db90a10d5e0abc15985db01d60a6a361c31706262c3a0ded04903790a6e14d86c3035515de30d86550aee39ca762c4b702dd13ce47c912d223a0134279815b02162a8c54085f706263b14313833b1e2a0bfa725c6210caa392c75d512d91f213cc0ad86211d8a0cdc3008fd521cf09641804ec589e6013455182d9021612440ad8adb062e3b1284fc6211d7618dc2f78592a09b042c2488ec59cba1a54800812c9cbb383474890e69bcf17d431085950c861cdc381860f0bca3aec2e486389adf195472e44f3952613cc0268153154623e416c810b1de533f630d865520b5129e30c84a721a12bb631b86350bda36f2302c159097513ce0268aa3061e2a4a1a9c725209d01361a981a500990b8627884fb0c0a4132168c4e909e2153a15fc0bb1cf101361a98199204a0d4c1688101057e0d241428299218a2b6c13e804c857f0afc1a9819905ba3b1215fc35303320afc16e82e11ec603ec89642e18cb20d4c15f82e1058e0d24331829913d614fc168810115b62a4c38b8485159d0d6627584f30aa10afe1a98199204a19641a9909f057e2b6c13e83490cc60a64026c9eb009a2b3a15fc35906a60b4407f80fb033204645769135036609f415f8de700a6430c3da8024857f2bb407d8119226a066467e82bf08d2052c02982831add33f657680fb023244d40cc82a509f607840db90c31cf10b4667e8352809b2a0454982d1009944d616182bb0bfa0a921a9d12706a53ed60218fb4a24f068488ac66509b93e6e1b980651869202663c83908e2f17d430c831d0e650d4e8938809226a056c310902506c20d4c38b4be189ca227e276855090d700fc71c480990d60d24884828308562022435d115113e0a0c1a491090b7a0f9c13b886b02b61884812836317c22f7c7cd486ba21e10ac435489f85060d2488490c50856227a026c31d0c323dfc39b86c70e061ce439a8111009944de307871f1c1a3a447ca8f3ea26b431489a51279e7a449a89aca9315b6443c47c5127869244241419126a26717948188638a263180c2fe8dbc89f313ac27c85928c3f187c119512f82b208ca79ec1a11e7944b6310815b204a0d841a98ebb1c920bfa88ac27d2229413e1d18e3c89cf139c827512b8ad208ca894c35d02e13f6e6db8fdb1f613b8e7718ed0a23f16f488f51278856215a892c15b0c4e0c02891c2db11a93d062fa810b1e810af608582bca243013c041511f8a7e31da88ad11511f1447688e88f8823b0aec161811d0549119623284baa23b0b4c5404b8b890a12345c5511b82322a027e1c3a3079d36a62fd8da8839b14740e640bd817a3f0a88ccf5d14e9445e2908e38a22b0b6c4f54dab8d4236aa889c6a10d323c72197c32f1b1d44461a98ce6a21f17d4578510d89960e7c71e510b8bea3d02884c285053143fe4258f5d10b919762108429109d) (ReplayFast.packedGroup 6 0xa1c363916f15011b1e5348ad70d8e27aa66eca9313d327a403d498f862e263a59dc53f1bf927a61f489e9058e0b347768fcb021204640808ae314ea33746d849e987d22cec1438fa71e1209fc17289e91dda46046d84cdd99ba1bda7d3cf09061e054c53489e9097a1bf41a749e993d21b1c5684f0989123e9c262895114d217946db879a98231b4c2508fd896770fa41438c1095d32ba420d8b3a98233c245488a95097a36c437b8e0d182229a453a8db51cd7053c0b64c118f3e1e7403e8c1113be03fc7358a7501823b2a784c79d09893c0630d86551dba161478484b707fa147c7e0816880f70fa406b8f01059a0b5c5588a8b14f2278c03d857323113c061f4915515162ac48c489510bca3c0455b5189956e26645574103892e04040818169096e3b728aac3e9050e2a2c558848915661b1c8aa8a791b6e3ec42f28e0d12a21bdc6d88aaea2b70c3c18b8b268d8b198426e43e98d8a0fa42ac88f09257013449546c587d240942ac915b05b212443624ed39da611a476b515b861e0c4c18b915b164d461e2a686669d73086c1e746c582163bcc1a7814f0da205a434c8eb887d3409436288f905b2042c1f446c5a04a1b128c0c6f7021233767068e748d8b1b148c08cdd050e199c13f82ed19be0b5c45e51858dee3a4486888fe99bb337416b827f117933761438cdd230709fc1764cdd861e337c66c864911f633742e18f3aa3031b1447641dd83ba224a498c0ad1bb921b61cf886c824701b4060c12301811b1649890250d89445e0db81b505f51b1616c84890d8a2e8e0a9830f21023a82362d0d50d8a2a623e4c03f222d1b161438489174641c42508db122060b6454a841b0d8a1f228bfc3811d591b166da86c50d411f2630d810b15d21f2407a8f210d2a38340ba80ad16632a346ee8a8e95d32ba47a78b308f93186c2288e1d20f230e42f68ae70f92459a5d1c2d9091245fc37d493191e243ec498902517461a848bfc69921023c825d1c10b1cea2a2a498c489092224c25c6c2610ca52cd630585f515510fd626583d907ea169c6f784bb0186058a591c55719e2282629e854314112c7e58f842d082a2cd258fcb1f08362c8a5c1cb83085a10545d14b83971a106c5c15109a2122afa8bec4b702d945ee25b8de922f30e3c1fb517787020fda8bac10b22e72c547ae8b62a2e340e47bf4fbd9f7a0fda8b7c31302223bca8b6c57313b51b1608586c4a2d7054c7e25169815a05e2351c6a302ed459e74b9138a1ab122418b85f5021643a473f90378dee40dc3714fcd87020a22775d0d5092e0404144815902ae0e3c0128eeb1f99459623684baa2c70e0424a8e4100da0f228b0c38120f23dec1a9515f85b23a828aec2d91ccd436686c8f6880f7278c42790fb092e01ea24dc49b09b1456656280af10a9455e0ad84baa2ab15cc4f1514f93ca15cc479435394ca0d4c8764db79b6e1c7c3938e0d1d4a36d481bc4a109a5401e2c483f89e1f086c2ab47299e1e1ca27a7c5b922713ae607a8f2095c70b3453f4acf859a1cd616c88ea8d8b17dc189829a8c130c3c1898a748b570b5c4f443d3863e2b8a026c3d3009a13ce24d819b09b113068128a8a894f195c68741178c020cdc8a78fd4809b13cc08b912d022e13cc0268a8102220fa68778a92809b045c02684f306762a0418986c50c4e056c54085f702223ae4157411787a6013427984a7009a0f4c1f484f3022e01343008a931e7614fc7398ad6894f0b5c1f44117809a0cdc30081171fa90fa62b989ea822f01341f4811688b715c425d43e9882610ac2d585b9175101360268117084a2ac20d7c28113d50136279804d035e44b47a78ada835f2b6c22d90070c1213cc16b83d3093a17940d7804d098e2a4c56789eb21a2054c21b84c120221cd425380f51bc60fa42235007809a3d3e2798f43a1ca2a4a361c0811e850136026862108b6179475d86390baa199a242c6031e9d116e27983d30d86116c242912d0e622b6a242c48508b62b3c56d8101202227ac16b87309b5704040b746c38d86045c2158ad68dcf13bc27d8e828d870f4c24e811709e61b9c80386c3206e02042a68e771b5644b43074dab8e3e38346d58b0f175a0444057817a9b571c0c38f8dab21c602bc581512d859a2a0281bd03722370b5c16689f4a06f1b0c8038dfa8dcf0f4c8968101159e0f4c89680f5093a045c27990370dce2b6c88d8317010215348718e77015e2b1a896c4f307a6404488dcadb13d617d418b82d71bf542f608090048293125c74d872f0291045e08b88569f6f14fc16b8f3a87ab146c1c843cd82320b7c0a4411787aa0f4c02681971f6e09fc1e6911b01fe1ecc85e82e51dda045c76550bd87a601347db827f2236127407f87b301f6065c26681190c0242f288dc19718213e9e0cb81011821131624e8197020229942628fa6a17b05b486184b31faf390423f4fa785120dac7d34fb78c362ac4211840d15ae2b1c32a8f289cf70b1c166911b1dd90f5627983d510ad2e2e16b83071cf50f561e983e7032e42f45c5849d00fa3edc07f8adb159e10dc2609023158e0f547eb90f8a0470e7c3774fb7832e05c25c5c3d3217a065c5c58adb1f6e03d45678ab10982408c3738e9121a243e68128a929f6f0f4c0cb90f9058e0b5c7db89eaa1f30f4c0cb8f63217a2b6c5c58ab115261c5c29e828715ad)))) (q (q (ReplayFast.packedGroup 6 0xa1419045838cc6294a2bcc3d90bcd151e26583d90b4e373c2c1857901810c860cc854711f6151c8628321220e2b7a190c547033a282408585f51eba21644f68a950c420c840ad8301046208bc17f829d053e1bfc085834909a244243dc8b23162310bc55949ed821609f45888ad11fbe27b2504c5470c67431456f45478866151c0cc819d1005151e0ce90c50a8e10cc31946b78d6e05ba319c85d1fce21222a3c433218a18cc0ce8547141217d4190815b0216188418082ff21d608c41178b5f06c6427a5b4c45114ca079a5afc29d053e1d243a28b23085a213a591c45114ca265c16381e69413067442e4997a0f23abc07a905c8c6710cc319472181ea4012319c633033a1c8442a8db10df61c0c7f6827d10491c862f283631d7518ce0ce90c50a8f10cc08590fe87f7164438e4169896e0fea0a5c3d91fa105161ec859107f1050e26585a7018313fc6f78ece80fb3b141fb4075892a151c1d083c702ca4012035c63300f601ac0d18aa280d7050c31980c100d601d403e814b00f605140b483ad00ea3efc1d74169875a161476e8a4707fa0f741cb84eb1cf1051631980c100d601d403d81690f421e8c6f440c18c66068c03d8aa304fe03020a1c14b0c6601ec144836b0f423baa060c28700fa1234319807b098e28240a282e5028603d47018a7713c204442fb8f2501822a821d7c42d16bd0afe25a9138828b18cc03d807d050e0eb40d18b23085a2da2060c4bd086e1c7c39086eb1bc60ebc22340bb8c3644e203ec0c11cde18cc853807d00f603a40a280ff04fe01f417287a11dda02ec6ef4145893a01f47e58f19132e3ae2060c6331cde01ec3d0807d093a04640a290a701d2030415f4c0788362d3a0a5c63300f6052c603849b16b9301e026814b80f62a74268842100f6301c03d8e6f153a18cc75e8edf029637f2784d0251511052e03e8293093a0b9478c814b08f61bbc780c04107913b7e03d8a9d1d7a18cc03e849d0232051407f902300f6103c54f4ebd80f618cc3d084c49cdf01ec54d4e0385ca04040a14dfd80f6370621382988ebf109c87e475d82c63e4c01242a78eba1d7c1f3891f054e01fc2f28c110c1d2f7e5ef863499eb186c32a8e8c962f2db47ae8b1696470eb43338b2280ff01fc75783810bda0f2c2a48f970a9533a65ab8f5d162518ce13f86328d5f2a24357909099b710b42138b4c96d3186c7d5913916a616e45afc41516d12d6e28d839885330a645af4a0582b61bfa319c63300f6281426e865709b2409424089e10a7e304489f8a88940b01ec60882ed0b7a3f6403d8c1105da01ec4f08aa30b7a14fc66d8557083621b454f492996c62d345028f41124124064948fe7120127ee79086990df627ec6d88b5a963b0f4c58e8af88c6718cc03d88ef204a042c03d8ebc924b24945ba910f1631304647782db13c128068648a008e0b08ec666463380f618cc38282eb19be195455247058e0a230c16989f28c6701ec3194c07809a2d72319cfab1549153e737854f1b8218ca5e7c2cd05b2242a515c6011f7128a654a8adf13322b42513ca2d14ea18243c04a1f9b622b4250bc30f069d28060b684b71f7927f6020908a93f7440c026491da30a2472469c6f71c1a39d454c4781860e0d3235bc0f1220101ee13f807a8d3f183c2c0c71f1e121c9a251c42114f505067508f2109423afa081c6cd0d6d01ee0818581094601ec0a081a313d5050621689ec82074094251858102061e0403d83ad02821a7a3c0c2cd13b91a7e36287810f0627ec4fa804d1aa628645148eeb1e0105060818edf00f6160434f4103a04a128c08c86c50b0201ec0a089f113d60eb420a842102063b741ec89e68d3f1a7c20a842111a627e67d3834e820727e4081900b097a285a469ca25143e15561ec8edc8283128c08c807b099a186c32a86011e52192c2d2855519e205041638607058233d432a83ad07720ecc6038ced00ea0dac28f85a1072d050608c8cdf179e0ee41d98c0719da0504863847e8aab0eb42aa469f86160c3c18b90251e1a28022c0c07b075a1a7c2ab8581094601ec2a18cf10346199a34fd0250d8a160416b807b0a86234c34f8f3b1bfa2d1234fc2d70a86123434f8c11069d1cce2fa873291a71604467c30f062e2a62460c03f0389155632a861b0aa9160681282d700f6150c1d685810aae336c1728ce900f6150c1d6858109462a5484d842d15251abe1858fea8b03186c32a8cf10aab39bc2aa85810a2618ca251c07b144e45c435784a311a617d436288cf09a2013446384d908ce409446084170e1a380c46444a380f60eb451386c50aae0b5c25146af8d5e289c362917100f6409416c810b13e217d48748f5d0e3e3b444fe46af85b201ec1d68a270d8a155c251c54305da336a1d8c2d90216123426385f521d20c5c371871f0d2a3cfc25186110d5e0ec43504a27a2e201ec1d682870cce155c678853d0a8628ac51390d5119d45c68aa82ed00f6337c32a917099d30c3c1a08ce8a2e30eb42ab915505da336c29e854313d9455616b82d911790fa6881830f06530ca4848407b87d2068c03d4fd98cce337a76fc6551dbd3e9e2448fa69f830444189817a9f4f1b3c3698f099d223a948b84e7b836e06cc162407ba04a01ea66ec04d157927a61668a788d8f099489c407b87d201ec4f48e7b19ba054c4f483e900f6) (q (ReplayFast.packedGroup 6 0xea618b85f509121bdc37c8e9121c6378c8688643015a0ea422789111232377481d444fa00a3aec07a85e520590ea64a6892f0b3237744a1438d80fe05cc2688321034e113406190d507520e346d8842d17690e36190807f09a21134061838c875343541d48db1176a2e3c20d8e99174d0ea6268838d8cce0e3486a810b11a50e3686a82d9200a3aec07a85e50d2e2b52061c32109a2113433380c311fe113419084d10cce030c1c6842d15bd0e3621b807f02e6134419081a7089a199c16c810b01862adc8bf91771872265c56f84a90be6106c3f79160818710e40b984d10642069c03f8437091243542fa8317089e134c250849f0c7e1ce47368179015a0ea421684150eca1d8c4a384cb1d5a0f64061838d071e10146f483a51f390ea603f8317086e3e9c86a83a909f645fc2d0c8fb083623d227dc9331222106c3c0892d028a236a227d0d50dee3a44868844e89d32bec29e88fa889f0ea4476444d82e613441908287034d0a9e3e2816e80ff0c8403f8db1054e1134266807f1b6210dc19084d102e6069c2d2844f0fa61f545b7861b085a106c5a88b651d5a0f640618fd1070a0e0c6f48ecf0b5d113e266863d0872186c274844f085a0ebc86087d71d5a0f64061838f1bd212ea274c61b0c023d147c5444f88721f3c3e68b5308362d3c504890c889b01fc6d88321089a0a9e0cb82a70b0a13ec7e685a0854f0ff41fc83d909d20a9c1c0886f083a2d3a153c2a710e9113603f832109a205cc0d385a5089a36c45b7842d08362d4474c8b64889b0c842d284d10cce10dc1d4844d085a24921d4c15b075111362d283210b5245fc325841b12490ea60b7810501fa1f1421c86211d761bfc2f6844f089a0fdc7bd84a906de00943928dbf0c060ea423f45a5864201fc6d885a48c97248c0858b168b53247c0858ce88b4b161476e84b702de1f1455045a190ea10cc5b744fb8e6a21bc2198b52854f10745b2407f886e0c8403f81970d5e0a9a1d5c61b0caa192c2d485a5099a10e424b85a108fe005c1d544e9885e105443942a786421184153807f032e0c8439a8621054e0eb403f86f91bc60c8424485850c72179480280f5020203fc845902d1b9e10545b243cd89d213ec2f8406f80de0f3239ac42f085a21e2153c07f032e10dc19082a70d5f3eac552843310990a9e153832108c31bdc74884608b6716141fe456f887a17c2230caa90b662a22153c43700fe04640ad8621054e180419b8a2b06020d4e802813b1fe90a9e0ad86210dfe0c8421b86f71d2201fc1a986fb0e0612242689005027203fc07d813d054e056c31086ff0b0a18e42f28a9b1f6639041e7853b16690a9e3338ebb18d20a9a1a9c951051217b428f836b07021f3485e8b130b662d5c30d916680ff0c840b984d1034e01fc143842d154901fe03f84cd06421bec34c84370912186c1a988ef021611840ad9005066e28ac85786ff0602299c07a856f053e0a7454d8f210256041c608805d00822422230c07f0642186c21b86010dee38340b984d1034e0a1c55286af08362a7a1a9c07f0642186c21b8601099a10e4230816709760dbc1ee8a9b0f420d4a03fc321155205cc2688321034e1bec38186f71d2210dc24485b300fe0eb454490050c421cd42c283fd13fa18e239acafb0a7a2a9203fc6f71d2216cc2fa86fb09a21cd4333807f15121b9e0ad86211d7631a437f82a78dce17c203fc6990e0612241538b0701ea3c8460887a10f4601fc54d4b07a0f2401458947358df2378c24485851dba0ff425a83710e6a18e42f2844515411cd62c283fd0b7a0e0439a4b018f8a401257dc63d0bea199c5ef40c7818e198a504c3d9018645ea39ac28716a510de2448735022210dc1668afa898f164431c44378e6a0c8421b8197098e36c45508a0906421cd420d842d1fce10e42308167121a45fc54f490d96ae2d3c266861b1df9131e24486f70df6383434c8fb11512401407a890d11dd118683c8a9a886f282419084371b6210b4219841b10de21d48bf8872886f05cc2688321034e282439a85f70222122426386f90df6378c58080f50272040409e8aa1086e12f4230839b160e10b454d4b07888e0dc41e44b018dee38347d8900515112826504832115492bee1898a5295c7122416683130222294e261834e9213152c1e5473594120c84529819715c603d453b8a830e6a242437d86991b6e23aa3e2c3fd07f2113c7d4473594a6065c47583211412294c0cb8ae301ea29dc54187350912435421681410616106c53c917f18723d1458387c51c152b8e1908a53032e28245718a7715062bec4848b23200a29d257dd079085a40145af49099b6210b4484841b15f64354580886d161136de08590a096bf2b944818a4505b243c2591c7010daa1bdc706830f0f02424446b4ae38b2229fe7e4816e94a7212450484331505111625e8444941312242c28a0914a636dc2f28639096a3b72529ca0914a6065c53f90d511d5294e5298a7f99ea2a1a529c17309a20c840d38a530b0a3f246d58a7f097a402c53a4a5399ea2a1c4248a09062e05cc2688321034e161431086390bca056c244900501ea040407d87191c922b8c18182ff1bce10741348663160128261908a091fce33d45544a09864229da4f6c54d078d198e1ec840688af115422b846908d60e3c16181e11c45179e2658efc8643) (ReplayFast.packedGroup 6 0x8c6244858082930b5c53d901113c901d6310806f0642134403a8461029101d603f84d106420fec310815b00de122422880750cce3aec31b85e504622b0c25f84d30e021b5447f82a5054d08c624485f5062e1a7c86a85a9084e23ea03ac3fb00fe2b8c0378489046212fc26986fb0d3210dc543845102b6188437f88ff0f8236dc07a8e1d00ea3a0a2d4c2d911e50fee0ad862100fe01bc19084d107f6065c6d585a90293199c75d86370a3205222d4c65d0b5116ae14085aa8b5313a4561859d862e27e2274c2d70502279222bc489097e134c38086d5062e0d3a1fdc4d10642188403f848907f612fc26986fb0e061a6423086671d76179422b860d0c1e17d480280f51b6e24dc29e895688af0b6487d84e908ad118603f83fb086e122425f84d30df61a6447f87211b6d115e16c88fe886f122425f84d30e021b5418b834f050245521fdc06f00fe08c656190d511e501fe037832100fe12241188a9c84df199c75d86370a3242f40a4c5f10bbe3f94273407f864201fc137806f217a0524160c49d02b6188437f833305fe0c0414e822f200a04e407f8e410ddd09be190806f00fe065c8a48a9c80ff01bc190848900fe09bc118c4bf08c2134a03fc4d1064201bc03f866704620c2c160833312010b06190845684633aec31086370a32056c86f407f864223bc1908457086e0c84037848907f6304417685a50c42056c18582ff00fe0a74180810b0dfe122411891030df61c0c34c812f1e42017407a859d1c3a14ec2f28b34846318840ad830b05fe0a7c14e83010dfe1f44117823116d101fe244807f22061bec34c82c08b4b1c844fd459d8872299424a83cf08e637fc7204437864201bc21b826f097e2a248058aa8886f0c84037843709a213ee66d829888af2aa4224ce7f021612242fa8e5d206d10de190806f09120fec6088929097e134c37d8699058223ba1fdc17309a20c8414981a6858711ec16142c18e423c82153c2d9069d02c6445842f16f5001e058859d000d0a9618590de84df45d4490414994ee3f9c554414592a21b5c0a4413d859a0c4c1a7407f96c63f9c579406f886e01fc037813d032e05140b380f50c360a1c89c85b904de12240a9830f22be1682137c61b227216e42da83410c02193414384cd055209bc6d882a5022e2ba2152c439054e3d1425d858b163e0dbc37f8e8284df03d437d86991b6e439c4764145854a01bc21b8321027a065c30d91390b7216c42da83410c021934143826f028a36c42244145827a05bc03f830f032e122437b86f90e0238346f186d5212223dc3c084bd028a2352137c16f096e0fe41fb863106d61154137846b1cf50a9609e806f086e186c89c85b9200a0a1c54a841b151d09be1378dbf09fe17bc31c426f8bda460c22b413d886e01bc19084d102e6069c30d826f05de0fec07f80fb0276059c09e90b10232180416084cd0682384416182a503c210f46f24449958a106c56843fb80fe09bc224843702e6134419081a700de15cc30d91390b7212a46d881190c020d0473d864d099a05bc25984b702b2055c1fb83fb170612741c28fd689530c3c0a986f70e02383436a81791df61132224c06f1f5610da137c06f0c3610dc0b984d10642069c08c8601068244e473d844901fe03ec09d8167027a0b0c85881e104ce09bc012844f87ba0272224c06f086e3eac80283a887f7254431883f88753212c2198a9482d3164412841458b220fec7bb8168818710ec80d406f80fe10dc19084d10186065c03783a90892199c373885d089e36c438086d515320c3c20e8acd0f02051452044498752030c0cb885d00fe01bc1d48ad51b621bdc706844902a60c3c0bc841d015a3dcc566444980de0ea454c85850c4218e42f2848915aa12f46d886f91bc61c84224444f88662ed21d4c06f0186065c03f843707ce0c8426883a90cce1b9c18b848909a228a422784bd1b62402c37b86fb10963a448718703015e3dfc0568b310c2a2a2c29e8afa889f10cc42a43a980fe01bc0618197075217d422786f71b622a4442a842f083a1c3455789311589113e18b85f51d22438c8688643015a212c2ca841d0cc62a3a1d4c07f0186065c0378585062e17d424486210c7217941e6844f09a636c424f863f0e6e1c0c305853b10aa0ea42178aae889f161431086390bca0c5c2fa84890dee1be474890e31bc6190c05685950cc6401407a902d22b1113641280af13cd0ea60ad86210dfe3ecc80281390e4639e21c6c2d71ce101be061819700de0e34216842f10b10e367e6884f08662aca037c43700fe030c0cb806f0b0a3f3455b84151e962b32037c9510bda0a241b5851f0bca3f3424485f5062e0ea426984a1093e18fc39b87390e0639b4307817905ae02b40378415085e214c3a283d90b4e3e1c331406f85120e3c1b589510a3e3f34080849708721e944f1838d00de132c1ec85a71bd23e721d4c3170bea1bdc74890e30c8602b42ca8663071a10542178852871b2ab4057884e818701fc190848909a205cc0d3844d0cce030c1c683a9129e36c437c8de3089e24721d4c3a9095236c4216894c89530c5c2fa86f70df21bec7488de30e063dfc86886430c2a165425489190b32031c48a44a9891213442278afb0a7a25321d4c3170bea12241d484d31b62128424f894d125e106c31f89430e720f647be8e6d22d1))) (q (q (ReplayFast.packedGroup 6 0x12dc02083f68c9706fc50046418242034c30ac1550309182661783b71b2917f6680837a8a87447c63b8543156516ce32e85b310a117e61ec90068bdb067c84245e3832e3baa2dbc61b0caa396a2d9c429085e2aaa2d8c047004e036403445af8a0a06ac1bd86db0d6116ae10c85a9827e020a22dc33d02c2189c266845a8b4b05843138dcb1d61168e26790a88b43124416c860e85bb066416e8ef68b3b00ec0e545838aea370c389418382aa060a2c0c61b0cae18d22b8c349159e36b22a6c6210c6d13a60aa818902d912a61a4806a88c31bdc74890d10df617d4086831505350fee0d084da82f706346d74179876e0dea0afc153061e05e2063c31702f502ee03780bb018e06642178db108c102ee1fd81990dee38340af807500de2c6c7d88af7095216e405d44a980ea01bc58d84c316ed0fee37b8e0d02be151c06b806f09a205cc0d380c709523ec4487860106c6404a0bdce911c1a05ea0afc0d700de057c20e842f07f61fb43f58b890b0a0fe42d983db07063b84739415f883a01bc2a6819900ea16042b88153176218640af84bd174a10bc2744581883a2cda2b8c31d061e2dda2a6c54700de23f22a3c4d102e6035c09381a7218a031a17cc65705f113ee4c786f0888b120c22244378bfa178a14cc5cd2139047e169811e844b41d47654175835a08920a4cfad0ca1031e06b806f0532031c37b8db1086e10742aa8ba4818f01d40378e0d02ea12a40a48931018d12a60378075095213ea0bace0d085e05d214cc06f095210bc14c917f086610745d7429988662e4a0a4c149053113ee2198b468987054c7488e0d0c3242da254c17309a2035c2c181a685332ec47d2894882eb2e5449a8fa51649031e0a9817902ea0c740634149815e054c7e28175018f042c4ac407580de031c0cb885b018e01d414c807502b6188419d90e702b6188419d82ff0ca636a48024075818e066403a862102b6134426184cb0bce42bc21c814309f501d603a80c7033201bc0ad86210dfe134425484cb0bce42bc21e81430cce18dc2db8dbe82870f6431086ff0b0a05242a386390a3e050a158c111056101d6310815b00ea130a27dc6670dcd13a67e68b88898701bc20e8aca895312a437b8db1085e10745c48fcd174912a620e8bb11d0a2c12230cb711f9a2d5222ec41b10a505ee0bc817b094a117222bc33b1fa911467068e910c82190c25290b2889b0c5c36786d309863a44752903908b910de6d88bb3086622621fdcbaf0866225a1d7c83500c22842167c43f087a0a8a152c46d0809031e16783af02e613441528349034e031c0378add08362b2a063c5b9018d0b3e03788fd00de2b841fd83af09a20a941a4806f059e199c5428ebb200a0ccc87590451922363c51f82431a4d0fee152806f062e2b821d7c06f0c4216148028b010c7203d456983a98bca1c621a9c48b059629b2160c6950d32383437d82c082973774132814a866f0cdc1d78b52866f10b460341dd80be0772194cea51cda0b0683884a11e7d0a9615282c0859f122c085831f0bf23b1c73f84a10dc50b060b984d1034e01bc310906715ba10cc42d42b18bf21b8a152c06f033a2a9a0eec2cf025d052631585a300e90516085817a80eb132c1ec91651ed101be08b8197028a01d430d806f029207747d584890ae644e42dc82a5097e134c25483a8854b049c5468abf1f6e453a0eec4890c12077425f84d30e022b8c36a8a271df609d44ee4149822e01d403781490533186c515815b066e0c0408c860106a507765718a7a822f045c0ee814500ea186c03791391f5616e42448299097e134c37b8e0d0b42042c73a842715290a6655f826f88362ae208bc1dd02b6045c03a41dd828a2b8c03781dd14ea29ec47586090652440a0eec07500de05220a2c32100de05140cb8a9d085221320a4c15b0c36437419d8f1f0d6e299a0a2c145064201d430d806f15122a7447791030dee38347d88a77227216e47d5875e828b0524190806f00ea051424485a511dd0526190806f00ea05cc26881a7028a056c30d86ff099a42bc2448e4b0532052425f84d30df609bc0ee849511de29dc08582b084df13340ad861b087212ec19b8a2b0b7215c20eec32100de01d426884cd215e056c30d86ff1c9613ea0a4c42d169a106c4368b58828b134454e80b11ade3702058d14d11dd01fe876900480eb01bc244807f00ea02c40a28ac3097e134c38086d5142e2a620a2c0b100ea01fc03782d715862a644f884bf02a60c3c37e878104ea2902058c07500fe01bc18b8fa7016209bc0cb834f1fce0c5c2fa848905ae0b040a284bf09a6402c37b884b14ea1e7c3ce89df1d22438c04090110c8602b4057859503ba2a3c73c839f0ac105167f38149151a040480584bd157502c603f8317046217d403a806f0912051430785e504de065c4a88457016109be86a826f11e5051603f8317046217d403a806f09120a940cb82c1028a1974058ca8d133202c20a2c10102890b067f3810902324462152d0d50b5209be84a88ec80eb01bc19084d10c4201d4137807f15c601bc03a82a507f642f41608a86854b01fc18b8fa7069e1224037807f00ea065c1fd90bd054a12fc26986f71c1a0c5c7488f7f094a05dc08485f50c86165487180ad1be61be46f182c705ae1134040854d1bd603d42d5844706e20f2a152c4e90b39) (ReplayFast.packedGroup 6 0xdb424c89ec85eb338417a8cd4837306e437146919c5e3782321c1531eb51676264815b018512c631084b08b2f06240b544b1899e05840614217842e1672254c7051519123e25884ab08fd07660ec829687370c3c5a443698ab61a4214dc24b145506562cc8cf28327031451d418f8c321d7a062c29b031e064c06284d8831f12a414d839b031e06344a68b070cca28c432b86610b2e0da40ca8845108e210c18a86430b2a166486c884086d3123c583880111ce23a4472848d062a14f420f83688b2f199458386570cc2165c472842311b90da639988df0c32034c1b488d88b2f28c40ca8843084620fa0cad0250b2d063e254829b031e28c40ca846b065a05ea0c7c18d031d165e38f848f021a1a7c2188a710d2a165c52a471f891e239c539810d062a25b2247c2cb059a239a0c7c18f16750e6e2548a2c85370e6c0d08963073612a40cf88390336067c14d8a2d09a2123c4728b010cc2374c747846911b239cc6a98a40891f28c42478a3d1e2e28ca247c1110626123a14dca310e3e0a6c41d88d70862454c52286c514950a6e518829b0cae0b341898111161204f4877896f0e632804368429b859a17dc1898111027a43bc39886d1053623a238fc8390e3e28b24b6c34f1e261a7a38fc11106262354165848f069e1b3c7428a7314b61b1632b84d6891f018424782cb219e04ba2a7c2d3021a17dc18a90e521990e6e2548b07075a2ba4362871f12ea25944b98afb0a9e25dc26e866514620e6c24d88a28a9f195c2a78cf08e3f2c1c38f8a490222126c473848f09ba199432b8a3114e60b2c6a98e851d12056c52b471fa22a01aa1cdc10d0bee0b34768871f091a0c54321841721ae16544b6839b1ec12ba624d8ae8961317dc1668ed11bf204f2574c4a91636239c45188d715d21374332865714622c244744b1b966e2c1c1d68061163625d44b28f850d8a2bea58dcb3709ba2c1c33286610cae28c458d8a70966f2c1c422880f100220ec24682d309ba199433086571462210c53883b1166e14f45a74b1b963610c45414b1b82163a141658b1a94e329cc525884711d23c1c5384b3b9c8615c466f4b3786260c5c52544a989522cda2a7c61b0a9d2cde7c78a408e5f0f3c1e583851c811cb6396872f01052cd60698f72895313cc46a8b35166e2d1c5188b3b095228fa59dcb35168e28c418b8b370d8a2c1c2478b3b108a210c29e83b105b22d3e252873296772d1c5188b35166e1b14583810b204a2cec7ae843114dd2d1e88a8b37966a068459b8a309677454c52b4b37a2a628fa59acb35031a258a59ac18112c51d76502875c85b70b6c61246438bea0b6477186429663067c0354b23868a415258dc6950d3d16962d28f82962f0c5474282cb1e092c4e2618f3896130b343984929822a24a2583c5591465060e132826303052c1616c8a3e9603237402688e695f725cc4ba853d12d12bde0328f2e95df122c0eec10d03b9046e0c5832d02352ba646b811111452b568448e370c752abe02e8dc4942f186c73047078096383c05a868f0d69164e2b185cb0b251b362928545142e1c1a348c5c10a56100405b859f0d9a1a42555c1ad0126011c3344aa1846a0712548c2350ad90756024852903ee07520e9c6a703a51b5e13086d68deb07c4294804b0de9082e1058ecc941328246268c4b047e313a546ccc3198e08fc6624a6d84c63ada382ca6d048a1c12536ccd1046e3392533c5d31ca928ae01d8d2c945300f47ee4179804e0fb40bc4a27944e330c1218ccc944f08f411c8cc4942f384c0d54a099412334411e8ce4941309241208ccc940317dc14d40c588d60312228c31708a127ee74d839293e3116409749e385b2439203dc19700f5265e18782cd1cd23ec2062c0c51be9263e0b084ba92af3c4c0944149a0ae05220cac1951da9253e037806a929b045449482611eb11fbe08582d50fdd13162f184c51d35250e2c88fba926f06dc0d982ba82f314140bc493382c2189c19e8300800b14ac2af80049263384c35c8e0f09be1c2a1dfc47308ce11ec2369035043a0efc2a9492f8436154a494c1871be9190e2fa8642924b00b462e491f80de013248ec34501a6194c25a84b9081611ec0c24919859e12ea48acf3309a5243670a85691ca208ca484c313061e2bba480c03111ef157404880a911d738bc1114305836e06d418248db822243ba469caa7153a2266026897c912f386c054488b899a42922a0c541156921e62978df10aad21d66d98d990b8a3672436cd811a4607b46a547ef80be121c6e390908fdb36943038d9a8fd7084471447d78a16091c68347d585ae2cea3b1c6190ec51f4e1a28f588fa3122474990d0889b1b3c22686fd1d221f3e22c8f948f9b0cd47ac47c186223e9c3c04641867e19023b1c2cb1d691d7e2fa82d91cf91cde6d08d2304763592076c13301da041a17cc18d05f11cd680786528e470b6477a471b8e361c2a386c3eb076a0dea37fc2350b25176e2e08401086903e62ed80eb01f11bc617a8ce105e20bdc66642f585e20bd466741c19aa20702373c0130016020a371cc6d18c2092411f8c528db717046ba46d7a242013c7ac80d48d6f024c72680b70d1e1afa002c1d3000a088a357c2cb20511a7e2478ed88d2f1274720802500e20f2232eca6520f20e047bd80fd22c643b2328c32d20a1192e325816d02e2)) (q (ReplayFast.packedGroup 6 0x232e202801091870b2c16a89f48d87127436148bf862e2c4a3ecc7d91501222e18a831115d5211e1238c4c9087266c1b9899c8ff70ff41fc83831f311fe606986628fef095c6b2457f8b1e15fa3f8c37313711fa628d83ca8fbf1f7c75847e58c36194a2beceb70afa3b823efc33d08fa3e0a3eec90b059223323edc5b900223a5a3ecc2c913d50ea607a83a88f8f0c4c08886a28f872c7c5a08b1f16422c7c20b8b328a7f0dcc4db446388c6179a22fc53f1e3a117c87047bd896a12dc17f45a794a231e42d3432f86320cba3dcc4b507ed0d861b08ce08f6b0f642dc8fad08ad1ebe0cc8ce68f570d2459847a79d160b2c73247a382423a723aac755118917862f087a31a36092462f47a3848a091c64145e1992634ac1218d96859f06d40db8e3a8547133c15182a1059e17844c7479f985e348c0fe8d9a8f1b0ce42d6907a8f07122c48a4437886e36b2322c43711fa191455340c38022132c0614779809214a482f43038c420c0a3bbc36d06de100c0084775813205b23b9c50f03811da611890088b4f12d42d38f368ecf056c180476580c225723b0d0851a1e041a3abc4b920c51c5e17d8e4706011bc63788833084e20b2378c4330852286a17ac2f50de21c5c1798cca8eab231c1b988ca814b091c052474b8e9622fc16a82c9121d1d4e85f8e2520991d462df8d748e9f1424019837a8e971d2c46188bf11a11d2e3a589f305a6282a3a5c2cb117e27da3a4c51d049e28ac3a446778d1e19da3a4c24f1c56385c10883ce8e83141c0fe8da68e7b01240f780688e77138c83f45538a2e08442a945bb80223acc2dd46258c46189474b90728d3f1a7c2ab47178de2334a17bcd8f1ae60bdc6b246eb8dd63052386cd850b7e361a382c00d010d1bae6a281fd19ed03e601480f88b53353c0084215809602d2109c03b042616a2070c0e12241072e10a81ca8dc71f240b746c5807a2d6a35ac50703e214a42a246a5875a022234fc515079112c61db84b088cb12cc0b7443588c6119217ec37b05fa10d2347c68101450da606d8368820714ac69d81030b3d199602584010cbb34ec35a868f016d191616a89ee8c5310bc2198b7e8bdb10e425d45af923e2d722d5c49d010239da2cec59d0856109c441459d90fe10cc5be459b930e247c56c44f78abe3444719822289e3009c06f806886d3012c047836886fb0edc1be444d862e1132258c02d0b5d1236284870c88a7039c2d5401fa182197200ec01f003905d6120817487cb0174492409b81360f92003c59b000d079e49b81e68287291c0a141418916050200ec01d1fe505d62ae81748877122c7904437a2aa30421e9c31707a50c863148436814b029482487d6814b00c41f780db01490b4661281ef1a2907162078894832b071c0e284e5001608ca0afcdbb08fa3ac20a4c5b9123900661a285b901a6052448e86450e69004600886210b3a1c1400c408580de409200cc019204a004200cc01102be06540088621003216743f8401989ee13c42dd8195003200443d780850b321fdc26490ae810b021484c90ae832b0b4403787bc80330b443de8321003213dc2788011064a16ec21d819503421fda21dc1a10fe1065600881950f5d006627b84f100220c942dd82d102e61ef43d7801f003219948578321033a1fdc3f880d5179a1d421e6c49907f50b862fb810d0dd50b463b984b1002106562cc808482bf1334857408597e642ba008c79f010a0a1400840858f721ebc20d87b500223cf41e681a10cca40ca008c2e10f7a02143d187af002210ec3da8559033602bc0af86a50e7643448a586c50ed1004616882e100221ef404287a30f5e13dc2788453091a17b43bb87511d5206242dd87f70cce06522f6ccf91d921d02246c36b06da01342f6849919f215640cd83c9155e1cf2168c2e100221ef404287a30f5e10ec168804d0bda33e43a58d53091917b686087e2891b33e4362875485a302bc0af8e0d0d9e0c3c0268781027a0b4221dc0110f72021400882e10876107c3d7443b88761ddc67c874088a71d4c67c87f0887713a43a442e180221ebc860840f08361f92008c48d010a004417087bd010a1e8c21d836d093a114c6dc888b0f061fdc16b90e485c31ef404287a3091a004424e84531b721f1c88d82e111b61dda170c4cf022a3d641a282e080231ed48648010891b12343d745a3892a3a9a246d0c1081e1eaa008c36b00220db400c84990d3e1b8a168c36b06de1f0c830878c83470c3432140858e9e02143d781a30fb2106c3ed41a38f5e1054042874f0fd1021604285a3031a40c2042c0850e9e1e8c3d782d10ef21fe43fd90d10e7239b47d28765034645ac3a942d18f5e0b4420b87dc85a31ebc16884170ee90b463d184f70e9e13c404285bb05a21ebc2f6848d0a7a2cc43ab82d908321c5c3aa47578a7a1ebc00f801901aa1d5c3b48cbb0e791d5e29e819b19de32742cc80af0ea917b63ef90d10e7239b47d284f30ec102163d3874f010a067c32b85ed079a40ca042d0ab094e00643d7801f01aa004400c808505a2195c421873d0eae1d9405787671979210e4218847082e1d4a423c0612269210e3be87410ef2018429e8c3a8e9f1c143d3913d06d60dbc1fb87af081a10643a74841831a137241dc30706951c163da8705081e1eba38fc1210c291c1652387aa8dc7020c1e4469f86d6) (ReplayFast.packedGroup 6 0xcac1aa45af861a2c3a1aacb43161a1d8c5dc432b979e2272175c91712a625545e78ef485c3055400c42b385662e7444d841317510ace30989f68563062c67340c583de352a061c0c30562339c15980c505c20bac7aa8d0f065617cc16b432b89ae0d542d7832b0b6a109456045b59702104c5c4432b8b6a10944c7832b165916d626b8b2522b60cae0a9832a8b5f042c02682d922a22b0a1aac4d71a1e0d540a9830f0656136c2d78425127d16be0268ac3100a24e226dc92b12690cae2d68dd308ce102405690ca85d7135c7aa8d0f05d6042c26d8b6110f610945aa42e189ae3d54687832b05c1063e0c788ad00c62282195cf551a1e0cac6878f5509ae22942d78061185e0a04044432b8ffa0cac41045af937626e4391899a865f22bc21288ac86572054391882285c322ac140832e818b031478a82b2831f017c3b240c585c21f6c0c780c485c30acc6fb84d71eaa343c170832b064f0a04193457d86261ca21aac91b009a244a197c089105230ba195c32b009a21c45a6841916b10cae43d8b5508322daa170cf551bee343c5f78beb09ae0b84195832f1b020b641658994865f343c173432b97de2fac6878f5509ae37dc17088b9114e2272193c74b1e610b8645589b1102e26444d582e113510ba608585fa85670acc4c38a0113ea22fc5d0804d17710ace4c38a0102a640644fa830f05d20acc56c42e995fe013458642b192ea0ba44c38a0102a6339c0cc87e117720c7430c82b1064d0ba64ba80c30f5e0ba449d8a0106560d541978b0c86ab01341aa42e98f5e22d44e9832b13260b4c1748d808a7f0134446418f868e2c746c740c38afa1f8c2d780c3031e14fc673819f0b6a16ec56e885b021617ec2158b2c8bf7054c46145bb8b6a246c45f89588b6b013456185f50b6a042c16c90f28b6b22fc489453f85d6042c55384db809a45ca0c7c97d09b6067c29f839b13b222dc4d1818f13ad14fe29f88210856270a29fc53f05b2263477a88150862135c4cd453f91523bbc45d44db89b6421473188b3090220246ca87f50b7617ec16c85b5138214fc4e645fb93861fc44e745bb9086267a2dac3110c321ccc29e897e818b26cc1a389910636363a061c57d0fc616bc06285b5018616ea2f9c85b22ba247c43440c399ce042c30d86370b0214642f28bed17e23e3c2f989091b1e1a8c131814f02a63adc2b280c30f963b822f9d15d123e124449b8ae68b7715f43f185b50b5e031467385810bca3e3c2dd8dad113916ee48f8b151fb62bca2dac5af018a339c1758f8f0b6a243c48d81530f8d16d648f8913132e2412175c921009a249a16bc80b009a201a062c5810bca0b5c673819f119a3e3c0628821102a204c16c830d0bee2452062cf8f119a186c31b85810a3217941758eb70c9e17cc2ff85fb06160d3436887030b42270c3bd877d1b7a0312175c5631f5e098c2da85b904ea093c2dd82eb12de1daa466c9b11f1e2644169889c85af16042f288ab115e22dc45c88b3033e0b5c3fe88a104ea031650580c4916742147318809116516be2d788cd19ce1f8456c48cd916a26b44d089d50e46274a2d7c8cd1276339c5008ad922ba16ba49dc96d1275233630d8f8d135a22d44e982d9113b0b9c6c047e392ea1f8a3fac9c513a20dcc4dd47e3a18a15f43f147f384be352a3f1cce7130e1f845dc8b431aa60c7419347e1923e2e84595910f127515f6687857d0f5e339c3f087e3123e2d745d088bf16551f8e4668b728fc326b44d089d51dde274a2becd0f0f5e186c31b86350a3215f47d7911d130e339c0cb8c890fc22e7c44e809f14d51f8648f8b5d1656265c57f457d8c3618dc31a8519130e339c0cb87f3123e1f843f18b9d13ee16e42be47f38c3618dc31a85190fe61fd42be82630c49282e04f8c88864f363c1938b0c94032cac0268b4286ab0d5457f49f7911a107c5cb435586320b4c1aa48b39b2a22bc4598373115927d65ae804d16e527ce0cf8ce693db36841ea8d94936f0c4440a49af9aca0904644439b935e26dc1cd8b74931f263c5b1830f165d26be4d789d90622268a4dbc317063a2c62448c89106e6221a4c7c317063a2c524bac1a119cd25be12f886c8b37339c2cd8abc92db01344a9486f846a374431c861f0371211e63d8d130472355a1cecce5108e3312170d053073a0b8434a43618ace3f421adcd1f190e08e46b1435586b60d841aa911086b7335c6c0835b1af120a64b6882900ca21ba4b6c06100be280a1b0c3611b1d085e10b8c2e8b4b11c423785a48e631c948864729821a0b64398834a871b17dc1668dfa85af0b5c394838c926f17dc16687290c1d2496330865715bd24762188ab6922b0d2c6fc85a092171ddc83e478d869219123a8c0d30f191d3e28087508e970d243a5437d8a0a0df2052c08f014909a6134904a8e8300ac3a0448d87e21d3a059c02d09190076009801c800f02cc00346d781c61b5a366c1f70d9919be093866e85c31244170470781261c1a37ac5070de91fbe18787ee80f70d2403d48e585b2229246fc34905ce2b3c66b48a7859a0b6445348dd9c820f3a064cf6f01910526300814891af195450b48cd97722d0c45f89d28c4b189477248c3861e1a8a3eec8c30fb91f6e1a384fb1b1d1e9e18a87a68e5b10e4396412f80be0b5409740c982c20ce406443059d2a1f6a064c3050191))))) (q (q (q (ReplayFast.packedGroup 6 0x174c8518d651a4632242d88e4d03de05e2052c1031b2a01541d68c891b4205d414783ef014a070e1078e34805f02442ae8cc10aea00bc71040a59b3636842e28c891a46070c6a580a501c5070e0f886b50d5a1f5a052c2470062140406d80a5038607c40bcc7f31b4505d66d081031b2a32240ba8a9102063654644805502ea148c0218c2f004e0eb406f83ef01561a0c33c8e3903d6080427880491a9505d669182470a1630bc01380df07de070c0558da30d061aa46d381eb0f3e14542e786b2820705e408181751b42082e28e81cd849e28aa0bac179020601541d68c8907de05d411a8241210e35946cd8257196e023c1054175891a1b7c3898509039a1b6c048808f1b4605d46b24179991201540bc8da11a4606b41108235047235942b4825714ce32dc6cd820b81b6082a110cc8900aa06b4691850f075a0fb40e6c033112e0dea0bccd2300660eb41f7848d048e1b8434381ad0151040e02a81790206093c0e6410382f230bc644803300aa0eb46d0850907e2123436f86e10e121a1c33e8103046a09046b282531a961fac6cd81f70a5216c42a28cb70b7e09b46d141cd86e21fac1e54103820602a465b80910fed05e66178c8900aa0eb4691850f035a037c1f68d0c81c7097465b40c5846a0732033c2b3084e2c2a02acc8900ce031407185d3035a366c5148d950416035c0338c89018a038c11385d31b3606b42e5808b0066082c1d9850501b610741bd8cb716f21b8412b80550d0e359469182390151038e062806701c6322202ac20f007602240438055009e102c25b816d027205ba071cda1044e05e406b829101c632dc04782211b36176412f8d4b041636547168d2303e20292105c3b3041508862e7828f210e368c6ca8d230066142412381c282f3089c6d081791b361764110887f07663654716803d13f6348c0448247051a20fa110c0db04ca32da0bcc2270116173c1478da31b2a00cc2848179038608d412390871a45070e0558e1f0db505e610e8089044e036c2178cb719ce2834027825d027e021c01d886c818b019c644808b0f2a089c0bc86291b420acc0d680e701c605c406280391a463f746ca850f1a1a0ecc6cd821d0a2237b41df840882f3019c644808b07de18a414b82b280cf322403381791b420a1c0e1420b87da141468641c3985e037c2e98d9b077221fc1f68d951c5a1e7c140882a82f330bc06f83ef02f20a1c43f417987de037c2de802707720ed46cd8d950b9e38b46d18d230ab6091c2858582818b05c412790452065019e64480c5035a019c6cd8c2f01161e5406f83b902f2109c1f682b1110a3654716851b1fba38940b781c320ea12dc50780e5080e0a2c7d741798772037c0138b7f0146170c3418da30d521b740bc8d951c5a146c6918faf046a1d020d6c091011e0882033c51121463594617808b01be019c213842107da22146ca8e2d1a46070c11c8a0f05162962033cc2f01be14441058d4b0092428c6b28091035a009c04580a30d0619fc36e86790566019c6ca8e2d07aa3f7469181c320ea08e449880e5196d019e6178367076a0de4334837b00d2019c07b850d038633046d2824f208903166178c891b420fbc0628d9b0b8a0ee45bf40c581161e546d0854d018a08d412382411a4635942a982571c2a40aa062c3ef01160bbc06b802701561a0c35486dd0166365471685151a46082c28580c51a0d0bbe06f83ef0567223c216887e852f039c673422787de0fb46d08a291b2908863fb8cb6838730bc691879f03de14441058d4a82eb09b465b4103811e036405040c3855634da045c2b313e60acc04580c30386196c68784d7011230bc0ad82850206174c7c488411b360f541dc8d9502ea1e7c3718eba82eb1d54508895d1426454c501410384f6343c26b8089185e16f40ad82ef1b42040c1108d4b04ba097c1298cb71b463594049855b044e1b0433882971c2e05d214bc5bd1a461e7c285823b064e15d41f58d94844307bc69188c102dd040e4ed89af0b7a094c12b82591a9632dc6d1855b0802040a0e1c1c312ea0a5a0e1c2291aca08d4687815b05de070c1278c891a460244018821f0d7e1a140508221185e135c04442219912036465b82611bb5070e6b282351a1e368411086bd0d7e1aa436e868503860eb41288c89091a38d46ca41c3846a022461784db1a46142c01581c289b708d47168c891b2a024401383f10151030e14080c282eb36540ba8c888187022c0ad80c31bb6056c1998ebb1ffe3f9223ecd2306ab091c644433191ca262a193c5151c4a05ba175c4db11590ace2cd83550566166c04582eb0f9a05fc19382810f1a0bb46c042eb8566166c045828515460ce46c7901715020c5456d42b38b36022c1758e810312315415942eb8116166c7a480c30566056c19c80d30452057438b42b187de0fb44f640c397da2fc47cf408b818616d4061835501860ac404582eb067e363c142832715b60c44549432784f60c9a175c08b01860ac4142827b066209846c782eb064d0cc613d8281050a24a419387dd1e610c9e5ae8877141628c2045c2b12032030c158808b0fa611f41988327154516ee11a82968563030c15885b5831a339a2d7cb87170a108c5cb42b185620acc1aa80c285630ac406143558312339a195c42311190bae44585af16890ac615882e11546034c494864105d6) (q (ReplayFast.packedGroup 6 0x2b7200ac0150e090dd61ba85e90889142e6eb8a9e8a1310e42f3449f8a12109c24f4509927a106c49c4507867a16921dfcc9518fa181c64d437d8fda36020afc15f077e24ca1b6c37d06d913ee187878082070364081429789f63a32058c5710161093e127829682eb035c0ba428d887e0a32280d0bb0ff513ee52385a689e307dc3bc44db8c563f8a24fc40f128d0d3618b834c889b0c5c22640f9a01a3de46d880f8891b05542cb434d869a1136367844d1c1a3a44250849f216911f60da88e307a1114e1a1871e881b138c823440b862e204218dc4fb06350f86561898d009a2b8216fc22b07c1051e08c82df028d0afe2dc82bf08050fc645d804d12810fbe428804d102102c60588dac87ab139483b431b86363b6c57c43d390fa0db61b6881686370f4c18d43bf84da40521d7d01d0e610e5612c82570fbd0dfe05687b486370c6c4c8437d862e26da1bcc91f10a10dbe16c8e670af90db618e8864864f06340bd846b09b10bbe0c68f6d09b10196032805f00c624d2032c88700ca202a16bc2d70ff90ace1d788d0839b14040e642b18116226a155cca90472328211dc23b17ed0a6e016837c852f1e545c88b9d081a2ea2146c157097503ce07982a0850f455c486424f91c216ba11dcc1b0472302a113cd5f0472346a110c36d06de232a10ec16d204a44ba0e7c1cf02e1085e68d8c830472357a105cd171ab608e463f41f1944e313202ac03900a9073e0b78155034d071630d90628383039467241ad80a21caa0d5cc1b185609045fb41758862167209fc82d141a018446340e381c636441dc8c2681c70ecc1da8c2881572304894408d811a1baa054ccb31886091c65040a7848e31fa046c08d03e207dc605408d9a3630a40f78d4480d33dbc0c24003814e000c05540559e9a020a002c6b9000900de09f8ce4805f0eb41ca4027811a00bc01b820b049e30bc3f58d9b004e07dc3f94027811a00bc01b824f0fd6366c1058c2f00aa0f9c64481ad004e097c6a5804901be0ee4051914100d100de046802f1a4600dc0f5825f1a9607c42e38d9a806f348c017808d00aa0f9c0548c2f039e359464480310472085c34186a91b4e00dc2838d951b3608741e28dec8153348c046802f0b9601541f380a91a9601240e78d65191208e410b81750d0619fc6cd866b0cf224c4288852d09e232dc1d680e3125e3602017c05507ce36840e08d9b0a02322411081c503d606ac61783fd0b8a148c70b829b10d608d40178d64838b02346d081c11b36322412f8d4b0a52097c6a58265196e09646b2855d04821c6a0d5c1c11b3602a46a580551912009c1f381c5196e023c06c80a30d0619ac0d541c584ca02320e0cda1011a01542e7852d191208842a981c1011a09646b28241012201541f380270389088602a8c891b420f9c6918247039e24046b241cf84b202320e0cc2f078a0ff2071c04904c2363c15581ce8153097c046c05507ce368c04680a9041630bc0e08d9b01c6352c0fb8c89035a009c68886b10d02037c05140e38382366c04680a9041630bc127805507ce080470b8c891b2a18240d685051a1a036407141c1811a02a412787ea8153348c05481c1196e095c84941c19a4608846cd82271a9607c42838da3191200c40e042279a4602a41299092844302a4691909300aa02346918e4f1a96368c1f38257196e012c64481ad0062036c0d4c0a30cfe1a2420080b682f3011c06e80b682eb01541f3874102f21aaa054cd231b4601541f380a902e905e63428217191102a66918da300aa0f9c12b8cb704a6352c0258c89035a00c4054867f0d12100406d80b682eb32246b281ad0abe23ac10b408d811a05d411a81a908fa36820bac08d046a368c6d0817902ea26ba0e6c3b90d9905d6617805507ce094c6a587eb1b3607dc644802704ae32dc06c808f02e905e66178d2302f2352c6d181ef1b42023411d8d650056142c12b81c1196d05e66d0808d1a4608ec1298d64811b368c6d0855b00aa0f9c0bc8d9b0a4a16fc3a7870f0e221ae437986dd039a0884617820f0076089c6b28e4d1a7a167c65b808d07fe1b5a113c20f0536092c29085231b4a36541bf88c1198108866d1805507ce1d3c38986850e1e384c11081ab1a95088602a83e704a635946448091004e02a20e6cda300aa0f9c3a7870f0d72384c69181cd1aca393465b825d1a9607c40024217806238fa0e6c05507ce1d3c38886a91a46094c6a581f10fae32220bccda102f2085c644805507ce009c0e68211049638a20bccda100aa0f9c6918c89006205e40e6c8f71ac9071634880a882f3368c6d08c8904a6352c12b8369196d05d669d8f5f0145040e013808f0cee16c2033c067014b10a4314408b838a223a02ac1031b2a029428d8175039a040c6ca8175051e366c02a80a50a360eb46448d23011608d411c85931aca368c12b85c3196e094c37a8d4a8117040c6ca8175051e366c01e836b0116141c6448031035a05e434186a91b4e07ec0f88d811a9606cc0298de908a605b20bcc0a1085202a20bac1031b2a05d4052824f0ad905d60818d95014a01546448c2f0a360eb40bc80df02e905e66918c2f046a08e42c98d651b4615a412b90a314ce32dc2de8d9b0f3e141c29285b10cf615120bacc89035a348c01380a10d0619fc35486790d721d046cd8175196e097439e8d4a82eb) (ReplayFast.packedGroup 6 0x1a8434c8aef220909e60f88ef915bd09461418859129a26240f88adf03be3be454141df929a26241108a9502a60c647ad8ad1085210bc0ef41f184422a540f88aa5201612fc25e8abf15a2094447d90d515b909460a387b70bc63f34588885883e307c45418221152a0c7456e8f8108921ce447d8ea505ba287a110c08515b907c67f38adc83bf2acc7e68abe83472b7488790251529064e0a381b511c505fe1218d0482d72ae4565804d1305057e0a3816d02e203fc6f440f9821a0b4c07c415182ce02920a4c307117d051e11082650eed046e2d78363095103de0aa818d02d9032613c8010817f437400840b984a206e40084029899a413a008c0c90326004407b8029017223a44008325017e228c4a788e6817303dc41c80b901ee00a40c98839019228fc08d894e805303dc41c80c91482064c0148149147236c437b8e0d028e064c5178fb1145a3be42d441478022032405c814711d102e60a880b9129a1db20a8c0c90f3242ac3b740b992c602e4246414985120dac3c3812c828f2c8c451412d832e41d426240f7802203dc4a688d481ef28fc4b180f7010a064a07bc96301ee28bc0a381930f1628b43c384330632190c51e88d7147103de0148a2f028e03dc77c8a310b8e28fa07bc1471f5628f2014c8d50023032452080291df20044014815b1b9a03dc06b8127032613440d3816c81ef03dc51f407582b601d40b640f7802200a4064819301ee20e44a78e0702a225da07bc0c914823be40144011805200445188ef9028d00460648a41025a28bc07b8149005200440af87010daa2c141a7415f8052064c6d88433085228e420e861b02be25cc5308a5d02aa14220afc5b70eda235a0a4d14b147d004600881490edd04b60148147025a05464b18ea9107104b61a481930b5220e208fc54903bd03de07b830f145d03de185802901ee1e8c4b140f792c620e40a380290b6e28f421981928053047c5188a2d01ee04b40148313061a259a014c11f028e00a451680f71462064c0a8876d0ede203c2bb843312e50546165810d0326122c529412d8052064c268811f024e03dc0d3902481ef051c01481931e5620e42198a3c805300a451640bf8312057a014c193023e28c405f848b1b621bec34c86af01ea12344b18193091628c46d886fb0d321abc07b82cb021a19cc01486f71c1a0d4c0d18db51f820c240a88047057a1b2a05fc11f14620b2c08681470326122c51c817f03e205540c4816b01ea04b434c86fb09a612fc8558793017d07c64b181f114710af63c287890cd107c60c9811f14620b2c189814101ea253c0bf8a5f22061bdc7068fe91b6905fe0a3811f1462064c245817f0d5e03d483c816f02e205540f8806f19ea296c2168a6e83e341e40a3819312d233d4216897282ff064c34a86991c1a1bec26984a119ea36d427481930eda25cc00f842d12d1047e0648a41145a28fc08f82d3024e19647218cde823f0d24093819d031613f408f9003033a21140c98547032610a452f411f832601bc4078965085e25a408f842912d5051e0648a4082370c9452040c9863e03240bf8a39032628fc7f38a2d023628c4226831721aa3bec46a89db092e04040a3411b83260c7c51f8fe7145a17d408d8839019205fc51c82dd11aa443c5178f6301ea07c415e8429085e179451a8eaf146507c618f8a3f03263f9c516817f14720b740f88fee819303242e5411b8192258c0c985a902362eda2d4c94f147d046e0bf8a390202235408d819d14620c7c18b80f503262c140a0411b82fe28e408088d5063e046c0c98449147d0c7e0648962823703244b1811b02fe28e40808317063a0c7c518902511b2290c085879102fe28e4112827d0246276c52b910b1499046e06481b7036a1db408d831d06160bec3c7411b82fe28e408080c903261d643b684490f2d032627480c902aa05fc51c88d5030e3a1a064c0c902fe28e43c3818b02aa1944008811a8193064c51880c90b520c4418a883d1486190420e8a4e8b5328fc51882d913f2064a064c621140a16a40aa817f14720ce4180822f200a041407e80c88b6b122c3d38461207105fe0bf90250bb105fe0bf81870b9505fe46a85cf032605fc5188a2d090612f426987010daa0c542da45d98326120c25e84d30dee3a440bf8a31145e434451f45cf8b9606243208a370326107441c45cb8326258c0378a3e82ff11041a48bd502fe064c25e900b204a28ba0bfc5cb02fe258a2e5ca2d0326120c25e8ec7203e258a2e3cfb722d9170672e86951b6d16d6165834e82bf0cf40af45af8e6e16bc699823f1a1516be11b82451ad9169e5e580db178516963e28a7e8b3f170c2e08d2b1a9a07bc61b4337866e2a8a2cec6031e8d166e570844d1315165e18389de8b13162461e8249194516261228243188d160e2c182450486313a2c1cc490492331a195ca2718a107c68918a3e814b289c84781f080cf029403388830656226a2bec59120c61d5c0b78fa10c76187463c8e5285b7017c16d417580de2042052c0a502ea2e442128b9c83f3350460c81f919f515d60b785891f9115c60398fc28adb1ffc41b8835101a443c413455d83da304a2adcd2f1b1607e461d454d930e337456c453f8a7e20721f7c3ef10b507767c881dc8a8b359c6bb45439f4a042c88943f187e225622a0cebf087514962a189ef0a82))) (q (q (ReplayFast.packedGroup 6 0x16c01241b987f214240dc462587660ee460e82371819187e0cf864a8327013c0c940159be6005448542b38b5a095c3308a62827f063c09f804d05651876509895d1422454c46246139c1218d2304c4e107f917fe1da81028a0b012c32e42fd876600cc28283ed05f91216267848486973dec1a545fb8c020b122fcc42b003117ce184845688df11bc5b3841f10ed11be219841b10e509a61a28155099e142425d847108de09a430a450b883a142a2f7cae115a6266454b440b90ba102c42645e98c421d9a2f1c27f039105860b0833920b1176627683db065909ae135806889e314141db84f0845708ac04e444586e21ba422242b187b245e4158446388c6136224bc4e11e950b7e2308db0846b08d424b401185be0042224c449002115f62be80108aeb15d4008427784ee0042143c235050d02ae11a80aa843b08d410e41c5838a00422e7c2351d450fd61fa80108b9708d439d45c7846a24322dbc2352255076611a81d88b6b08d446045af846a299a2d4c2351f5d164e11a85928b23250c008458f846a1faa2c6c2351c6d161e11a861e8b0717e4008457f846a410a148c291002115de82d801089cf08d427344f9846a13e21a9c3530021157611a8e588ab708d484b454b9ffa0042134c23504d1151e11a90448a8708d470b4509846a3852125c24b002109361268010845b08b4008422b845600420e3c235038d072611a81c884f709ec0084233846a08ca27fc58f002113f62c6801085170a2c00844c7898e0042270c591002112160908484898b31e42f790be817b02f448544a184fa051a22ac34b08a905a60b4801086a30c1c1a84497918205c20cec277033a087223ec277034208720a3c2771c6e051a0cacc2f184208f45fe414784ee004456a9089028e06541b18a08828f09dc8448dd0800b384c0024029828e00a2096c147025901fe0a3807e8893051c57643fb828e11f21d7c147075d01a60a3806887eb051c2bf43d1828e18921e6c1471e590eae0a38fce817b051c05e439d828e3dba1b5c1470eb90d7e0a386968183051c0604355828e15da1a9c14722610d2e0a390ec8687051c392432d828e3e720b1c14702c508960a382248653051c2a54325828e3cda18fc1471cf10c260a38ee083cf051c0f342f5828e388a16ec1471bd10b4e0a38dee85a3051c1e842cf828e36fa15ec14709fd00960a380248563051c21c83f4854f0d7c63942898ab60a240fd81fd18490a2678d8d14845308a4008427984b202e20aec15d1dfe39220fcc1f905a207cc2ae42759a12090c63a425184a2348c63282491a65094612883551b4109461228243193107c62c1839c811707c40458251082610745ce4251856207c630981f10836107c44641f18c2622240d2c433172d022e5d4808b08522e620d1c0391e01062e2c38010801f062c00787a08213122418b8768801f003c0cd879d02121efc18881a30ee2402c6a9844d097a1e6c3d8834f058e06943ad8ef700de1eea0d2c19b0f3a042413a87be834706944a681a2834b003c0cd879d02121efc188834f1f4e1eea084c19b0f3a07c408482510ee206944a6879b0eb60c34165834b19fa0c1c00842518212066c3ce81f119fa13ec008410983361e741288771061e0422128cf2b03e104260a3800f0da63a946d887b10d9e38340cd879d03e2054c1948e751d561bf43ad81090f3612fc4a882890c021ea41c083aa83e3094413c81f1001e1efc00c87712016109c20d842d097a1ea43d687a522fe1ec213cc25103e21efc4a6875b04eb278c3dd41f180321eec00781f10ee210cc591874484a3066c3ce41f18316003c4a784330e89003e00787b2834b18040d981b706860484162400f84a2069425380210cae003c3ad879d0ee20c3c74f8e0d0d9e0a9c3dd40218c4e2812007c021001e07c40c68760834b062c0d287a084a3062c3d041a58f661efc0d287710f76454c279875a83bf09d400841a5929a1d6c764879b0a9e1eea0d1c7bb05b21d6a0cdc6211409062e141818b0ee20b3c3ce828500321d1413e877f218a1efc21987b3034a1eec2a1875a83170cb4167879d036a06dc0c582f48033006415e89888033006456b81df11f6343c0cd81a283bf094455281df04f22b7a128c01915ae068412888fb204a2a540ef8adf221e2b72128c019034a2b5a0efc01915ae0944552865f03be21641fd83cd08d22acc20c90131591094615e898900322b5c253825111f50af600c80f715ad077e00c8ad703be2b7400c8ad7218a2cc2128c25100322b5c19d8341152a2a0c2c085e51fb62b720d1c01903462b5a128c01915ae094415e81a385a6068c24d88fa85a700644928ad6857b006456b8d0f11f63b4c0d18ade84a3094456f801915ae066c47d8279a2a62b72128c14700322b5c3db863d124a160476b84e112e24232110cdd9002107c60c6906483bf03dc4c441918da21a643678e911c1a3cfc3e78f208033006456f81f113120644274885883232b7400c8adf03e226240c88aa503be23ec2da8a830c8209e200cc1df11f606445528add00322624110914b15290066128885902aa006413cc41d1591094656e8191129e2c8c4c441df832225344c481f115be186c56e894f10b2077c20e8a831e9e2b220c8c25104f206444c481f10c6509e613c901f131109e647d827904422a5442c8a831f62) (ReplayFast.packedGroup 6 0x161404a82c71dee215425e900b10963d8c1d48dd0812b01bc899810880ff0194159810d10ba01ec401885b05b206bc428858500fe212c3e88ef5097a0c1c42a87c50ae901fe0868065035e21442c2880310b60b64159885d0bea050c03d848b025a003c19a8eff0bd2374404a85e50c1e1c9c7528db110aa033c03f41af821a019442d82b310ba050c03d84bf0fa2212c3a8840f10a5050e0868065100601ec159885d1022435442d410d828601ec159810d029b10a4561410d8b0a050c03d82b31e9604320a1c1af062e01ec0a180ad018e1bdc13d814d210509ee03d842f085210745608acb0af22ad20a1c07b035e113420e8317028609ec14884fb069e2a5c163812d00f61344032834915960ccc310876704b2056c0b681a70232305c23c8408852301ec0328acb0b06436c2d9427b80f606bc226831700de3bec03d828104f60d348128596835f01ec0a181af085226020d7c14300f6155420e898282fb01bc5704143929a050c140878c828704b4320827b00f604b40aa8f51019e10a40be87010daa0d440a1417d801e10bc6d8841d15722b141a58aac828701ec0a1841d151d050e09681551ea20cfc12b85e8825b01ec096817d0286107453e414382fa0acc5438143062e25e4096807b1bae10bc53c414382fa2a141598a8704f604b41a4807b1f4e0d3c77d87810162277453a815b083a29f43618143094627a20bec27b056601ec0be81af062a0a447d3859a85230d2418a834f0f020b340588a971316408485e8ad2835f2b84571898c82fb04b41a482b300f6253405882d702c210bc55b8dd7021b107456640f9821a0d3c1c686cf0da21b4c77487030d323a9415786110a0603e20b0c315069e1b3c3698e911d4a40e4745412d856601ec032885d1092216c18a82cd13f101ee03d8161025a2b1a0b0c07b15b20acc56d81af129a23e416c90e515260ce42f4815509b6058431084cf07fe05f47ab809b0546095c77f417d80f6019456c82b315b606bc4a688f905b2439454983390bd2058431084910bea215c2c28f031dce17940ae8dfb019e05f418a8a8108320a745588f0b07f506be159807b15b62b640328857130e0a4418b8ac7015e438c3678efb035d04b603d8291129a04b447c4291856601ec56d89870a9a160c0a48a9302b6050a096c2b300f62b6456d82d91e8601ec03282b315b604b43a88986825b049c56c85f5069205cc57881a721f101ee15990d300c603dc1f0406580ca4014159812d15c213a44c5806315b201ec47e8317058203d421d82930f1904b603d806502b60acc09682910f5623e47918ada852313a41598372825b01ec032815b09d20acc1a4800f0912253c4c688a5066217d4096898508720a444bf801f092a29944c084bf09a61bec230870312f2168430885e50a7638742d1832101ea03f41c3878300ba0f3c46e847307420f8a148c4e90692253c03d8331025a2614032800f084210544c082b1130504b603d84e90692253c45282b3131a17d42448065001e36c416f86fb12f21c0c2d086110bca14ec3108ebb1ba20c8478185c9079a16741d2906c80f701940ad819702d9019614984e906920cbc032807b114a253c47e407b80ca0acc1a4800f025a065c148806b0bdd0196197806509d223e44c3807b15b1019606b82b300ca13cc47f429185fe13a4159898d12b6217c148898b17163e021b9c98d00c6261a197c12705fe13a41488307227a0cbc3c68e66865f0acc4c6895b130e217c16a82b3131a1864183883b0ebe166a17fc34909d225ec1598a9900c62a4c4a78a9685af122c24488fc8567003c1aa429f92ae0d3a0dbc10b062e0d3c77986cf0da21294748869913e218fa0cac4e50bb102ae10680aa832300b42784011819a00420c7c333222e0b4c17f84db053e0af209fc1b70bbe0af2097c2dd097502ae055827680c70a0403140658cc2135c7aa884f0cc2019426b8f5501ee434c0978855098a1d4c2f2885b226e2042097c6611eaa434c097837310a104be3308f5509ae434c2208809025e33b41bc885a825f19840c740659eaa03dc68790d309a20b5a031c6611eaa343c032880300ca198468788bd00ca198426b8d0f025e018c478412f825e0c5c03286611a1e135c7aa808921a630c41308c03015e140449c8425125904be03286611a1e135c7aa80f721a60cbc3fe40658cc203dc26b813f031e019409790d30322104c4da41918cc204fc0c78065083204ba0c7cf5501ee204209fc6611eaa04fc41283170cc2135c7aa82d5031e3cfc0a7834f200206420c7c2d502161a8434c8af7109d04fe18b8065025e02bc0a28e0d0d9e04fc16a834e827f0194097866109ae3d5407b8d0f21a613440578317027e37242098a1c80cb198468784d71eaa022407b90d309ba3e240c78065032a18f48a9861d084a28720cac3170cc2017c61882610a0101960448855032a20d4448880900ca30d20cac66d123e20b20c7c6611f12343c26b8f55011203dc869818f1036206442a880d10123e6a0c7c6611ba6119c1598d0f09ae3d5404480f7031e16b420184b5032a15da097c66109ae3d5407b898313ce042c18b82d5069e3bcc36786d1094a3a4434c863f15ee1164097888087c70b4c1f182bc8a0316b453144f5836a13b427a85690a0117562ea80b88c5700fc06283fc86970e041a590788c53)) (q (ReplayFast.packedGroup 6 0x9746a3804903823214277825704c235846c6855f0122088c35e866b03ae0aa41568d7120d6072a043c0371856365c0fb8178806f0974642805d03d6003405b820b04963584048803b2242013c043849d075a2f8c5f28d3d0d7a1b7401b817f1b2e0f146c9803307da0dec2868ce51b3e04dc81a82d6838314ac0bcc25d1a8d017602e825701710436200817880bb347402e80b881d7082c05bc1431b41028e1d689fc80bb06d46598c85011e165400680db0802017461580a31b2e21d417e8d93007a02dc6bf81fb0cca351c1048015802a20ba05bc03d001a086400a80071129028e02e8c2b1966321406d84010062023c1298d47009619940f680b71afe1a2c34080eb1b260fb405140eb878a0a8c6d0405d9966321406d808f01d607bc02e40eb9966199402ec2531a8d00d61da83ed0bfa16c2006c035038232cc00680b904a6351c12c8d9d1a3a321404780d703de1992006c33f1856003464281c11966032413f85431b260fb42ff400d801a00d619f8c2a801b0324006858f1b2d003602e81eb038232cc29d81f7021a351c1298d610192150c2c685b51b26367c65f8443006a03ac0068d70869727f40b843499c5a3ed41978e3c8323365c0c88a911b250cfe0738ce4866b3d2c7e4856a817b266c5928b2721aa2442033c24f017a019a146c473051a3902198cec907ce134419a804d067e0cc41f7433f84064324211897e866b080c1f384d11d920cc41f790c908462ad2160d12709e613441f082c1069e1b3c19f84c306690cfe4c590e512f50ce60a4833591da454c54b43318856080a197c4691fa504d606b8203086610c409a90f715450c86101845d10ad0c768178170823b094c117811c825b142409643158f7a1422181c62d097507c60f8820285ff30741208bfa85cb1c346c142df8432082a016c02d076e0756024867503a909ae136826a85b710e42b742d783be001c72b42c78bae086c2dd42c38612194a15bc14322850a8e2eb8f0e8407001c00c4135953e107c426400d856e080c00640c78172151c0634101826a083430d810105ce3e3489c863104f1040609a820d03be003c09d810120d2092410e82a28493146431883d1061229b209ac61b05da0b9409a860122720d0479382590bf603c4124420b800e16ea0d0c1a104150b06469885f07c10ad66478c8b0b7e3232151c4a903bd0a766ea864d0ac60c2214dc6390c6a0f3433342978466032214ac65721190a4e25a8406850b0cec892428386da3d9c1e942499c320ad42f442458c42161a11fc1a7014908d619d815b09b617ca10bc1b31fee03020fcd05904aa0c0a053c235014e09241228c5a814f029c68b40898112211a0ccc14306c9031e0ef87c8806b0d9c01a829b15561b6205dc0bb0c6206742bd8277033208cc14e4089811208f40634199833a02ec317815907ba00740b68199208217b405d8631178a09da0d0c2a31a06090c14a40bb84fa09dc0a18c73033a050c760816d06ae0664007858b04ee3b0c1d582831ff6407c2db825304b21b9c10b85310ac206740a18ec102da06640d08ffb203e0d240fc856d0176288c4b040bb8176006420f8a20842f0a4c11f8a97150a2b846a9898a833b0a5c2b48257050a11f40ce8259042d0ac6364900502de12cc2e342af86461d9a155c0a90486327a151c20b047a0a5214ecc7304ed0a5e0a1827704fa051c6394295841631bc11b8c5a85270df41df82431a2a34d43038d2e85230d6c13ac275047a08dc631428188222af213dcc0f046e307a11fc603058614e2044c08918f508d66928c8d04863632057c5c50b8602ba077c43f01de1a7210bc08b1be6019a0ffc6f100322864215883083e306bc20b842d158d06be558817788362ab20a1c27d06c609dc0a180cf02860d8c13b81770ad208720bbc363014a09da0a1c177028505fe6bf81f51a8d05de13e8363046a09da0a1c36303e209da096c5870975045e238846d087e18a2087c46708d6016a086cd97185607fc6bf4109855602a2067c1710a3a00fc0e44095812a31c41248d6a812b08fc11e8c9280ff085c03f823d0129031e67f8c6b0486355a057cc971b3a090c69840a9987e30f411b8c42812b08dc62f408998d608dc62b4085814a171c0f8407f82fe31c203dc5890151003655081c7001a3912003c285000d01ae80285b680cb188448c9058800f001c03f8a9d00d6019432a8aa9154e01ec4be808515121a6c05680af1ee62a7a042c00700fe2a748698aa3154e01ec042897c80f7001c03f8a9d21a62a8c0328b3500f501fe003807f154e226400380f7154501fe214806480d70194003806b1546434c54e84d7228d01ae003806b12fa0194007835515522a9c7f3806f14ee01fc20e8ceb153e0ccc14b8a89212a2a7203fc007001e0d54554831d1e1101ee20e8a9e80d7001c4a688ef00ca035c553828113c20bb416d850b0111019603d8065000e01fc553806b09d225f203fc07b00ca001c0cf8189032e2a8c4be8117154d01ee14a8065800e0a14426400780f60194159810d10ba1d0c3a3834900fe2534408840b10b612242fa806f012a214425f908320161bdc37c884b1c1a3a4406384511bc6056c7b1863f015a165474380f5094a185c42a8447084205dc1ba8377109e043c6f9800710a5025603d8065021a01fc4a68811025a216c03782b310ba) (ReplayFast.packedGroup 6 0x2ad40118125156202d405e8b31009a0dbc43f8867060e04da010c021156104ee5588149100502d60b980bd024a02d408d811108662ac42538935027a0b3417586cf21de383420f89111f820dfc556411b823a29e205ac11b024a047401080b5164a2bf40a982cb22dd02d6092811d229644ec5724021817a008405a411d823a02f605e8ab6823b3e3c08e8ab10866213a08ec023020a2ac44bf894f1569046e2198ab0820b114c30d86c6817b2ad408e8ab1020a02f409284f30236244409d854f028d046e08e8ab109e6046c092411d824a134408e4105824a047427980bd1ec603d4092816902c22ad4082897e82d302f47734161800e00640ad8621017a1344175861f08c6200c20f8aac8293187c175414783022b920a1c2d500be06da09dc1251336454c48840bd956a04ec09280bd09e625fc092915311e104ee092818d023904de32b81c4824b008c54d40b58676195c14a85810a3202d208ecab5017b008c05e863d040616f43338ab112fe01bc8129033062e08c42de85f5091217943058525151605240ef40bd817a080c49480d3035d02f6011811b0c7a2ac408e8125034e409405e4125823a046c5588203024a04c62198866824b049462a8176824b12240928903059a0582092c48905b2058453c411d80462ac44a7811b12fe0624260411b93c623c2082c3170b8104060aa806881d73d5c09240c380460b8a05dc31715b6233c18b817d204902de0d881b5006102ae00780130016410417a4023828602ac1ae9025004502ae0558023016e0c8c0cc40b780460674250815b02de188475d858b0af600c41ab8e3101e23fe42ef813f0c0617c4082811d03cd02d6313829c804712840a1827704a202d413b819d016e008a05ac00706ba02ec05a40b78eea16da05ac143015709dc13e814704a102a631c854702dd028616a82c9120d024e0548109047a0aaa048c08f0a09021e1ee8604809f0c6c1a381a08063008c00680070062199c30f800d02d2008c264804f07b20244426885d00ba126c043809306722042048c1690046013c006814b07b2080c26484f3010e024404980a108622a6a050c20306722472049c621215a1d9c23682708123080c218897e810f06340c187f8809f0034011804f159a2b2c54f84f311ea454c2a789831d9229f2027c00d0046080c0278559083e0176426885d10b613cc0c6880322a62042027c203082e080c20f884e806331cc0b4402382d2046c01884b90c42008a01dd10f10b5008e2c2802302d900c601881430c6d00c683381690062056c15380ba8063419c0b682af00470d7405d400d801a008c0b4865906ae0caa006c169014a00ec006803102d100ee0c38037007605a40d3800d0c36003c05c857b0b1609241848635009e0224101805d064211bc219841f225a2eaa02ec5b90cc609843f2404f801e0a14163813b00fe05bc0ab82a1060a0a442e18202807705a40068197006100de00782950b0215ec124403181620b9c044401582b2113a006c169001a09fc00a81970149005617686450111003630d816904160d043638f8f0ae61c7c11f40058b3e04c2001cc67048234e2000c0011b3a098c00182951b1a000c00a80011b3a003405b8ce5031a0a0c12c85e8800702dc67280031b4200540008d9d001a082c1318d8d04b200c40b981a702e621340028573224a149a018c0011b3a00341328cb304b23584049825f1a8e012c10581eb002a1c1c05a85290d1a365c33582c7006d000e00a80011b3a0034001817304c6099412f82591b1a32cc6a38d610096024c05a868d0d1619ac35d870b1fe2137c0eb830d1099000e6d080011b3a1744006801500023674001826304b23634002c5e90505000e00180011b3a00342dc808a80070f9c00a8c85000619fc34486b90d0619ac00280011b3a098c12c803104ca097c6c68d611966351c048821f009614a418c81d6806300540008d9d04b2099412f8d611966351c0488214800b00c40008d9d1b42365c00283e7002a003464280030d0619ac01d91870c92191c6c686391f9205bc063810104ce09b46bf8d47018632ca01dc5cd106620c420d8f4b105d00c60008d9d1b42365c0f582990b9a1acc28a8590800b00046ce800503d60ff471a8278800b00ec1f380150002367464280030d0619fc35480311a3a097c1258d471ac224c4002403180623d9201dc0011b3a36842e883e7002a365c29685531a3a321401881bd000500de0618d7e802b00046ce800501b63212002c26519650006002800100ba003410080ea800b351c000800d01d6000402e8015000a30ac1088db3032100560028c2b01be3212002c00100ba00340504001800201740068c85002a001406f8c2b19ca092c0e0804f042609846b08d7f1b1a157c048822304ba1af46a3866b0d25001600a817900ba00dc615803b002a3214000800d0496083c6b09121000a19fc001800709e60f9c0ff4037810e351c02e824b006e3582043c25d002b3214000805d0b2a0034659808f0802036c2828d47002a30ac02386b7010d00560d8803b040a0052050c20f01d500de00084f701223212000c037196607ac00680b704160174642824b1ac2393435f8685011e100406d80a100021ada043c24b1ac100de02e8037185607ac043825d1a8e07cc6bf80ab0a2e001c2a840ab801a0174055820b1856)))) (q (q (ReplayFast.packedGroup 6 0x409c0fc406b9c560e4c7e380311c4e0572032c04f00ca01ac072819f0b4a38b405c8f6b049e18e412c829280d7430c1a58a9110dd019602780271522003c8648381092a0e1c05c80c502ca05bc802809902ae08cc46e827f113d013e28d800700ca10e403580910dfe013c11d80870aca02247ee80270c62054470e4089871200841ea8088809f013c081c27f0a850246027806b00ca146c1c785e3006102261dc807e809f001c0c0806b00ca10e428d8203152200c4043859309ce1bfc14885670aca42b40aa8e050112013c0c8809104c20aec10d85c300fd024611d809100190226032806b011200340358a910476024606e81088113186c13282610d8e193c31889510162390c548808880d70194003851b21460e04010806b001a10c4101406b80ca146c00390a307e6095c21c80d7004e18b4129825904fe150c1438bc102ea2f245de8be901222f62032c51b00ca38ac1cb8391001601040358030816f34e411c8c66810f2f045ed823917a501960af814b02be01940ac815b0b6e055c1c2808704be00c40d882dd1c821d24132810e810f057c0328007004e0e1404384d1016e06c409782dc816f01940ac815b0b6e00c2032c007004e18b454883f3086a009c1f383ad006206d412b81890d3a11b421e8bbb17a22efc5e383cf059e01940814087816e057c013838507e6021c56340658a66019205bc00702be009c1c280b70c5a05ac0ca8a91006106560da825705ba05d434e8be708022f1a0bacbe908022f220b5c62d0af60e141f98013002e04bc01882570466056c12981172172224a097c3a30c5a0e1428d81c904021d24234810f171a047205bc027070a0fcc043c61f03021264264857b0c5a02dc0b5812f215a021c2b885b7042200c20b5c46d087a0ca41e7415f800e146c2c986ff214640f47da856705223f4400c85c300fe0f040af84d121ea03dc1f0859902d5057e0458171091a40140cb80e5021210040af813b138e2ccc174894482bf109c24f817d137a0ba4594415d848a18e2096c653058a40fa092c33113c9046e0d7802281c710ac20f8a14818f13541e440c5823a02d630d863880cb07bc5eb405d97fe32940f78ca0809b0f2c0718020807713cc058802389a20b040de400d801a409442d800d0336008c0f3805c804705d40c3802300760034310804d1d763c0c08e404d900600ec09282d9092200340ad85e510ae21743b4830b0bd2416412b815c807700ec026800d067a133c0ad806507b20c82026cdcd001900ee00682e10a0e116a011c857040a080a006c023001a200c026885b109600ec092894d1022215c101885108423edc01081f714d2209201dc00d1006013401d885a80470034401804d10b6008c01dc18702e9008e01d800d100602dc0af861b07ae08240098009004600c4062857f0c71008e2db823320d218e2006c04d0076046c32a8023001a0b84045402d83be04c2006c02302aa00ec30d800d005700c41a2825704b21cd2006c03b0c360034263802302aa05bc05b84cd007e148416d8087032a0c24015826b068a1f92015c02302aa00340b7803b0c36131c27080c6801b216c01d812510960c1c011815505b2186c266802b17ba021c0c0812d03d60d1400680b5041e08441008a91184635f469f802d1af500ae011803b0c36060410682690061008e42d8127009a00ec08d8655024a0b64248884b02fe071400c8ba3103a08241838cd71e2221540c08023040e086c106842d03d607ec6028cc919c63314154802b03a908260b684e11f91071642d804d0076046c32a8125109614fc0e2881f07d2223a0e2c851009a216c213853e809b216c01d84d105f2079c39f80b7009a1d3208dc85b024e049416c803b0c36212c08d830710ae080c0e28205884e214208dcd811c86396c0bf8ce6805329948618029044900ee42d884b0236217409287c10236217401d8125040a07cc2be42058fa212fc428411b90ae00ee42e811b109613cc01d88028237046c0c688108237046c7648810823713cc401812510b60b644318ee70236390c66c41ff873e00820fdc3d711bd07de571884882eb05d442b41f3800e04720f3c1e701f107b624c802083cf0c2c092820309e6200c42d82d90b02179432b834f0da21c0c306853d09ae00820ecc59306c216ba0ebc499078d0256071809507660ee417f8c328047008c16f405d80460172027c023009d04d60118134839f008c16341cb80460a6a0e0c023047d06f601188d2836f008c21b41af804619120d3c023066d02c601180b0833b008c0e7419980460e6a0c8c02303b1062601190988307008c33741818046082a0bfc023034d05f60118b5882f3008c54e417780462d720b9c02316c905a60118a9e82c3008c5b641538046248a0a4c023140d051e01189aa827b008c57a413b80462d9a09bc023151104c601182ec824b008c426411d8046199a08dc023068d03e62c082950cae14641e840bd9fa2008205ac30d059a35e2010c203004202f405a8395126502d6773818d156206240988021016a03dc55840b5824a008405a811b061a253421981251006221c165848b0bee03e2010c02112fd02d6010897f164602f2010c11d024a02d40108861026e2ac43d58afc826f008c08e80b5004221844a78afc804304940108ae31569008605e8ab1094e02d40b9813b0042) (q (ReplayFast.packedGroup 6 0xc42a183fc803f007400381748007001c00f8621097212d400e861f000605b402280e7034e1f0c1838000808b00c412c8f74803f007400f861f000600c412b81f10bce0f64152401f8af6007c001803102b60a5a00fc4b701320fdc0818030803b007c00e8a910091007600f8181008a00c40da84f5043a095c12a801d1ef60fdc3dc807d046612dc18a80f100960134080835f06d605fc03980c709ad01360d180ff08d612640c2817e8097011400e807d0062007c0c0804b04aa0fdc18a80f1096e13d47bd82330b16095c0da800d08ce0e8c1d08e41063e0af409f818f00f23b0c39781cf0162013462080dd17e9013600080df0486302200ec01f008a0604025858b0062095c0da838507e601342db8099003a11b423983a106590076022801f0302012c01884f504ae16141c283f3009a16dc1c0825904a609542c5800d00d60074267847708ea12ac09685a6803b00c42db801d0132006c12c82530b1606d40c0805d00ea0192035c01d00361c5403580758102041a035c099036a0194194805d03123b0a032c1b5065e0f3c29c83251c0101761948549087a0cb2026c25304aa06d40ad8621200a08bc0fc80f106d601cc08b81db2159012e01884f503723f241fe8dd1200a147c12c81f91ff204fc1d0811e803f01140018031036a007c02581b907fa021c020900480970114001803109ea08740cb81b5003e02ac022858b000600c427a81b5003e091414b82551c62184c0228003006213d414b82590b1606d411a861f03e50116025800d00ba01142c78a9107950116025800d00ba01140b680e500d602e4032804d01350196025800d008a05b4072806480d7012c006800700d6159c032406b8dfe16bc3f44065a1923df403a8203008e0a02022c4b3095a12e40ad80850096003402e806b00ca12dc2568001219203940b38f7d008a0e2c1588593012609d4200807480ef1f9408e4075808e2b1a035c15b02b212e4864800704a202e413c8255052e09fc044406582b6055c0ac84b90096003402e84e9000e0194072816700ea02e413c82550ab60a5c13f8123014e01ac81f407582b212e425b84ad09f20ac417a828d18e618c470e8b5b0dde0f2c727810e80cb056c25c84ad0966021202ec00700ee039c03690c302da40940ab82dd0ab606c427c80b88097035c003804b0116126487a84d9031a035c04584f30032013e215841f173624e456189bd22a605f2025c0d703020e7c032804f009612742d5914503b1013e026804e80970134025800709f2017413080d30bd206840e080f90331019602680d70096001c027805d04ca3f4414883df0b8616bc03f405d89f2172c273839f1be610142d485cf0b7212d428d851903ae072a027c0d7009602e2026c25704b237ca025c39f09960604024820f04220d242358e768093060410782110795011e101842704dd00d624e80208067039c5044027897a3dc2001c0030c12000c315807c8007010c29185e3051638d2000c0030066012c1f2815f0002011c02480351a323284013804d0a2201ec14883ed011e03640a8810c804f000402380330092012c01a8ca1011e000c68c83e5076a0fb412c80271a3e18c40868d210d1a14347f040358092000400180350ad2013c02e806504aa415402680e90b5e067c1fb850913d601d44ad406584fe017602e804f006a012402380330006012c1f2800d00ca0364129825504b2143c6528cab195a32d435381d080bb00d402480470066000c02e800d0302019406c809f0436081c65284b1196101760248003009a03a40cb82b7004d013e00080350ad2012402380330006012c1f281ef0376094c12c808d00ba350c6a485af011e0f9c0274035808e00040258033006a07f40f782271c9e02da01ac0470066012402581090472000c6ae850f07ca00d2024c04b0002095c023815f0066000c02680df001a09fc018855c808f011c621825d0066012c62c8c6703de01240238c430006320428783e504ca321c29581d280f700c42d440478066037400680ad01d209fc001804d001a32240cb82b7035e31ea000c0330006012c1f28001017205ac1da807b04ae052c023407b800202e403d80df01661b7437283b507d6176c054407b84ae01ea023c07b008e316405c800104a60964633809103de19d4688417584fe155a0b5cc81048e34620afc04b02be000c02685d704a1057e00185d30099019600680d904ae32ba027c3b520de0432019c0330476012e001858f009900ce0018c2717ee00cc12b8bff00ca09641298c2d182a012c0c081eb04221dcc605404b809e095c5ff80650ad2094c60a804b04b230b42d783e717ee023c0018c270066035c0d441518d1e1a2a032c0030099013e5fb800104a6305412c825702a230b2001c04f00020194006818100062fdc0d58247181608040af400380ca013c0018065001a013c000825302bf096412b815e800700040c080b90402000c108800d0296037c1328c83190e21d40e6415f82962fdc6168c1502a30da45ff414b81ba037c621412f88620062032c00700c902a612c8091990e091c68f4065809e01940058041008609e405c81710d9203940cf8027200a06e42848233080e095413f824f01130474035c65317c20cba032c04f00ca01ac04383990a3e43240628026810f0fe47e485eb22fa05bc05481970372) (ReplayFast.packedGroup 6 0x1ec0068007003200cc2188064806701040ef800d000e006404386c902e200f4044803309aa016c03a80070032022c010403398f200cc6e9408980821b24044805b00e902260ef800d000e00640438089011707fc07140898082003476286c902e200f40108035011a055421a4087808210c4215805500ca2aec03c81ff01033b1420140798866107c215817d172e401407b84f3003a26f43f78938801701e4005403b8a6600ea03fc2d30441018603f8d8080b7146c28f8638801f05b40b7800f011a016c18f403f8a3602e2015c42b00c1009e0298082801f04cc04640038102034c040800304b241ea001c0f7004e0204015800f01960e7401f85d50005009e015812102aa3e8c0798027003902060038080804f009c17b4081811200b407b8072804f02040134085883e10cc581402b82f6185404480070056034c03940818a8a0bcc1788d5480ff36241798d5880e700642fc841f034900de0f6849300e500b6003802b8136000403c8fc902de0fe47d4807f014600b401a808503da04748be85eb005500b603c800107f23ea4043807f0a3e17c42ee917d1f9205bc02080ed01460f7425780850312003c23f8043063e00b400081df00f2000403f83f91f523f240b780a3095e021c28f85f10bba02140c4917d008203b423f804b081a020401b833501ee003c1ee8043063e0f6c09f85eb003238d40d7803104520954129812d05c9020600080791f9205bc00783f907ba3ea403f80a3095e021c28f85f10bba02140c4917d008203b423f8043063e17ac08e809b005702340ef8e35005501f6046831c80df02fc00e4063887e12bc259822b004900ee01d802080c310cc55e403380ea07b2013c2fb0039008e04781ff01c2020c20284af0359007605781370046007400380a9013d007600e8a748047026407b897a803b2a5c00e80ad003a3e3c0138023152600cc213899c806702bc09b8a9305b201bc0578a93003a186c0138f4f02e203d42a084bf08362ca2013c01d004e00dc54940278046007401985e500f6021c03f917d088a02ca011c105003b04dc0138a93003a018c07b8a93015e01844d28143004627fa031c0af003a454c031897a80d701ac005802080c7009c07b8a9280c3000454b808b02e245f4052816d029e02dc0448063003202bc1d88423133900760138a93015e049c07b801d016202bc0138a9301ee049c00e90d30032020420f8b38804f02bc0558b4b05b202ec4d3808902aa05bc07a80c700c205340b780f500f2009c03e8b3e818f02bc3c184bf097a2cbc59f842f00f201f205dc2d909a201bc05d9081028102ae05780ab01122a5c86a897a818b07fc15f40b783da136205ac7030d32117a057c0af11d902ce59e806f133d02c6045917d00f502be2798098815b0acc00c40ab8866080a03ec05d07f9009e38c80270bca0dc403e40999526001c04c40a986260b2c1a786cf1c1a05148b7814f2002037414f40a783fe102204fc2cb013e0c4c053808b2102022c0548e6b1d4102a624084d8814f026454940a5837e13641fc83f703da13fc0208072813f02244bd40998132026e000800c813310cc00c409580421bb4033409383fe1012041c0d70105024606b80d4811f035c352408d81ae05fa006c0c90019022e0cf800c811313a4006408780f21692013c483004d0216000857c8103000424b407f8002182203ec0010b2101ee1fc80798002138203ac3ad072101ce1d6839680e30eb41c9406d875a155a010c3cf004101ae1e3802080cf0f2401040658712008202ec381004101561c2802080a30f04010404d877a0082025c3bb004101261c18020808f0f14010404587860082021c3a3004100ee1d080208067000427080b4805300a45fc80db180100a606e80df188900762688ac307e2269c0c18b4a8037010c29180231c71002e005803d13f601c400d813901f6003c86180248037002c01e89fb00e2003c17a400b803a006c0058055004700040ef400b801600f400e83990a3e1c7200fc3430075007600081df0016070c05c803d003a18e436480fd0326186c31d8dd100363d4c028800704aa06bc062861500450076005801b001e0a3c01e81651ed6112c0b7819d05ea40140aa82950ae2046a00dc00b01ce05b40b881651e69002e514803d0d8a002c00d800d0406125400e842b086623cc5608a7b157a153c87a8ac2803b10ac0bc401b80da003c07382248017000427e8495001e10e41a9800b075e432400d8449090a011c2a6401b801e0004864818b023a039c014400b801e00041a984950316002c0ef872c80171324265808a80070b8408e4001800e00740108001025e0032000c00104ae002c0748003000e0074010819f0032108c2168abc8017002c000856901ce0872000c01b00160074010801f0a22146c00080e7014900060008033008a0ed469482371ad1011613d800080671894000401f8006002c2c9801b000e1bfc2b3801d1eea093c0cf80a4803709fc0058003000e147437f85670b2600747ba824f033e033a005c003003a008400580b91c5a163c01980948017096400f8003003a001c00582450c72148413f81c6801706d4005801b00ce067c861401f800e007412c8203015e05d42f04003803a000c713801f02ba3f241fe89fd02dd007e00f8003003a00c4022820f006200845488094808b))) (q (q (ReplayFast.packedGroup 5 0x141268019002310c4215841f0866029c0188b96800b009400a80070032077c006801b000a004420f8433144100460048409014e198c0088467074e01c401784eb0a3e1152012c015000e00640ef800d086210ac20f80a709e60094139830b05de009c00e833b066600a4019895f1192289458b89dc806702841a786cf0da21a6401988b112963a14483403380be1c840944029828e05240be815302c204f402e81dd090e05ca013c019083e006c0b4841f004e00c40714027804e22c47db8948804f0b541a786cf0da2383405a8e9f1391009612a83270452007412a824d045a06d427980070032003421880a7083e10ac0ef8025028e05240be8153009201747e485eb00be042c0b9816f0586121c07a81610256130c34a4025800e00640068431014e13cc20f81df13ce08a400e8255049a08b40da80070032003421880a7083e10ac00a8025137a22c40248fc90bd6017c16a816f058603d44e58311053d0096218830f0052011c15a80db194e32e40fa8ef0802b001c00c81df001a097412d8431014e00cc00e8035004a00540f484f300750056012825d000e00640068431014e094c0d9800903c213cc0398015063e0bd2012c0350066007412e80070032003421880a704a6096c0d9800903be00dc0f0803d004a01cc02e82dd002a01a403e402580321544218841f0856009400a8ab8804b07840d98025004e07b4010847b05a2132416e813500362ae40b780b9005203bc1fa8311061e188c4e5403d84ba001c00c800d0862029c20f842b00922ae201bc027003a00642188059007600dc0f68515004100de00e803b003210c401b8551004100ee00c8433083e04ec042830d005100d6019801d04ba001c00c800d0862029c129825b036600240ef81e50a6a078c01a8027007607b403b80c3036e018201ac035022a0b4201ac0190866107c279813b138e02143ec88da806709740038019001a10c40538433083e094c12d81b30012077c00d803d09c613b4299853703ca00d40b18027008a0c0425a8032807b096c129825d000e00640068431014e10cc20f81b30012077c00d803d008200d428a807e806b0084234803503da115c08e813105122882020c4310366006c021805902c600fc0c7403d85f606cc0298027008a01340f4816302320ae42478300806706cc031854b02c6030404e82170226397a004c0411d8a0024019800703be0034036804b00aa100c0394009806614540208009000e077c2648be100da1544028804b00aa14bc01e84650d923b1427980f708060494075403d8066077c003806d00ca01540258041003200342158abb010201e2019c0411d8a) (ReplayFast.packedGroup 4 0x80c21881ed00d606342798011099200140038009000500161018431000a00e476280bd04ca024a002c2030862008c07080050126144c2888fa8802300b40278202801f080c016802a8017080c0168433086210ac05b8abc8007002c00140058b7a0012006c5bd00e5002e2de86b2801316f434f400783da019a002c52f0aa1000e00182570016000c12b80090036001401f802e800b0014264800304ae0984004800703be003400d81ed001e13cc19380b71ba603840088021012a10e400a8091002602e200ac51500ae21e42a840138872056404b8302802311b4021809102b2025c18180b8801f000c13081ff080612dc12b84b5060200140f683df095e034400481df001a13cc04180210a2a001400180d3019a13241308009000e077c1ac85510586007c43c400b803600c2002c00700320034219842b0006095c00d80311579000e0018025000e00640ef800d0862107c21980a70276271c5108005017e00747db8baa800b001c00c8433083e04ec5d687d51755000e00681df0012000c002894d0105001600480030026005c08082550016006c05c4003802200140128015000e0064006801b086210ac20f8433014e012c3f38b9707f23f2405c83dd1d8a003c12a8002802300940038019001a006c1268010800b0094003800d0036)) (q (ReplayFast.packedGroup 2 0x61c27989bf02ee2bfc0888b9f059a43bc0374007840600b4001800b000e0034170808c800f080c001843103da43d2002c2030006002c2188005031a13cc0628203005a107c215817d137a24e45cd914b00dd0016001802d040610c4062800c8007080c0058431001e0634279801103fe003c00581df005a) (ReplayFast.packedGroup 0 0x9b0002080c016800b086610ac0018005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24220 : (runProg 6 (evenMask 217) (s24220,get4 s24220 0) p24220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h40 h64 h70 h78 h87 h88 h90 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s24220 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4736,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1016 88),Z5372,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u40 Z2006 40),Z6740,(R u40 Z2006 40),(R u40 Z2006 40)⟩,(R u107 Z3044 107)⟩,⟨⟨Z187,Z4869,Z187,Z187⟩,⟨(R u88 (R u87 Z1234 87) 88),(R (R Z5593 u26 26) u90 90),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2242,(R (R Z7002 u70 70) u94 94),Z2242,Z2242⟩,Z3373⟩,⟨⟨(R u78 Z498 78),Z4992,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1516 u94 94),Z5687,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2523 49),(R Z7414 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3764⟩,⟨⟨Z773,(R (R Z5239 u26 26) u90 90),Z773,Z773⟩,⟨Z1768,(R Z5793 u124 124),Z1768,Z1768⟩,⟨(R u126 Z2771 126),(R (R Z7740 u64 64) u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4781 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1064 u23 23),Z5398,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u40 Z2060 40),(R Z6817 u64 64),(R u40 Z2060 40),(R u40 Z2060 40)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R Z268 u14 14),Z4921,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1301 u90 90),(R (R Z5611 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 Z2301 45),(R Z7073 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3463⟩,⟨⟨(R u107 Z557 107),Z5013,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1599,Z5720,Z1599,Z1599⟩,⟨(R u113 Z2557 113),(R Z7459 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3859⟩,⟨⟨(R u78 Z819 78),Z5263,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u107 Z1818 107),Z5831,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2815,(R (R Z7793 u64 64) u94 94),Z2815,Z2815⟩,(R (R Z4430 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4806,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5442 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2155,(R Z6891 u70 70),Z2155,Z2155⟩,(R Z3235 u64 64)⟩,⟨⟨(R u87 Z332 87),Z4941,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1410,(R (R (R Z5629 u26 26) u90 90) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2334 45),(R (R Z7264 u64 64) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3525⟩,⟨⟨Z611,Z5035,Z611,Z611⟩,⟨(R u87 Z1616 87),Z5743,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2647,(R Z7530 u64 64),Z2647,Z2647⟩,Z3984⟩,⟨⟨(R Z907 u26 26),Z5288,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1877,(R (R Z6068 u70 70) u94 94),Z1877,Z1877⟩,(R u40 Z2843 40),(R (R Z4468 u26 26) u90 90)⟩⟩,⟨⟨⟨Z159,Z4840,Z159,Z159⟩,⟨(R u88 (R u87 Z1182 87) 88),Z5490,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u43 Z2225 43),(R Z6942 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 Z3304 126)⟩,⟨⟨Z384,Z4960,Z384,Z384⟩,⟨Z1456,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1456,Z1456⟩,⟨(R u49 Z2505 49),(R (R Z7362 u16 16) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3641⟩,⟨⟨(R u109 Z660 109),Z5203,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1670,(R Z5765 u124 124),Z1670,Z1670⟩,⟨Z2705,(R Z7601 u94 94),Z2705,Z2705⟩,Z4088⟩,⟨⟨(R u87 Z979 87),(R (R Z5342 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1931 109),(R Z6568 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2937 113),Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4746,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1021 88),Z5378,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z2047 u104 104),Z6783,(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z3068⟩,⟨⟨Z192,Z4876,Z192,Z192⟩,⟨(R u88 Z1238 88),(R (R Z5598 u26 26) u90 90),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u43 Z2248 43),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3382⟩,⟨⟨Z512,Z4996,Z512,Z512⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z5697,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u49 Z2528 49),Z7420,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3799⟩,⟨⟨(R u78 Z805 78),(R (R Z5243 u26 26) u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1772,(R Z5799 u124 124),Z1772,Z1772⟩,⟨Z2776,(R Z7747 u64 64),Z2776,Z2776⟩,(R (R Z4319 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4789,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1070 87),Z5411,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u40 Z2064 40),(R Z6851 u94 94),(R u40 Z2064 40),(R u40 Z2064 40)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z272 u14 14),Z4926,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1360,(R (R Z5616 u26 26) u90 90),Z1360,Z1360⟩,⟨(R u109 Z2319 109),(R Z7098 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3491⟩,⟨⟨(R Z586 u16 16),Z5020,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1604,Z5725,Z1604,Z1604⟩,⟨(R u49 Z2579 49),Z7469,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3864⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5268,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1830 107),Z5843,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2821,(R (R Z4438 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4826 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1115,(R Z5451 u124 124),Z1115,Z1115⟩,⟨Z2178,(R (R Z6917 u16 16) u70 70),Z2178,Z2178⟩,Z3246⟩,⟨⟨(R u87 Z340 87),Z4945,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1418,(R (R Z5634 u26 26) u90 90),Z1418,Z1418⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7311 u16 16) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3578⟩,⟨⟨Z615,(R Z5039 u124 124),Z615,Z615⟩,⟨Z1625,Z5749,Z1625,Z1625⟩,⟨Z2664,(R Z7536 u94 94),Z2664,Z2664⟩,(R (R Z4000 u26 26) u90 90)⟩,⟨⟨Z932,(R Z5295 u124 124),Z932,Z932⟩,⟨(R Z1885 u104 104),(R Z6136 u94 94),(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2868,Z4522⟩⟩,⟨⟨⟨Z164,Z4851,Z164,Z164⟩,⟨(R u87 Z1188 87),Z5499,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2229 107),(R Z6960 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3317⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4965,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5657,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u113 Z2509 113),(R Z7372 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3708⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z5213,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5770,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2714 113),Z7613,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4120⟩,⟨⟨Z986,(R (R Z5346 u26 26) u90 90),Z986,Z986⟩,⟨(R u40 Z1944 40),(R Z6592 u94 94),(R u40 Z1944 40),(R u40 Z1944 40)⟩,Z2960,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4771 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1028 88),(R Z5387 u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u40 Z2052 40),Z6790,(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u1 Z200 1),(R Z4880 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1243 88),(R (R Z5602 u26 26) u90 90),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u43 Z2252 43),(R (R Z7015 u64 64) u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3390⟩,⟨⟨(R u43 Z531 43),Z5003,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1576,Z5704,Z1576,Z1576⟩,⟨(R u113 Z2549 113),Z7439,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3813⟩,⟨⟨Z811,Z5248,Z811,Z811⟩,⟨Z1778,Z5807,Z1778,Z1778⟩,⟨(R u126 Z2780 126),(R Z7777 u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1083 87),(R (R Z5433 u26 26) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u40 Z2068 40),(R Z6862 u64 64),(R u40 Z2068 40),(R u40 Z2068 40)⟩,(R u126 Z3195 126)⟩,⟨⟨Z315,Z4930,Z315,Z315⟩,⟨Z1384,(R (R Z5620 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u109 Z2323 109),(R Z7140 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3500⟩,⟨⟨(R Z591 u16 16),Z5024,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1608,Z5732,Z1608,Z1608⟩,⟨(R u113 Z2604 113),Z7483,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5274 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,(R Z5851 u124 124),Z1847,Z1847⟩,(R u87 Z2828 87),(R (R Z4446 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4830 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1146 u70 70) u94 94),Z5458,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z2202 u110 110),(R (R (R Z6931 u16 16) u64 64) u70 70),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3262⟩,⟨⟨(R u87 Z345 87),(R Z4949 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1422,(R (R Z5639 u26 26) u90 90),Z1422,Z1422⟩,⟨Z2435,(R Z7328 u16 16),Z2435,Z2435⟩,Z3616⟩,⟨⟨(R u45 Z633 45),Z5047,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5755,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R Z2676 u124 124),(R Z7579 u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z4032⟩,⟨⟨(R Z958 u23 23),Z5302,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1889 u104 104),(R Z6314 u94 94),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u88 Z2875 88),Z4560⟩⟩,⟨⟨⟨Z176,Z4860,Z176,Z176⟩,⟨(R u87 Z1194 87),Z5505,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2234 107),(R Z6966 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3328⟩,⟨⟨(R u65 Z440 65),(R (R Z4982 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1467,Z5662,Z1467,Z1467⟩,⟨(R u113 Z2513 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3735⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z5217,(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨Z1731,(R Z5776 u124 124),Z1731,Z1731⟩,⟨(R u113 Z2726 113),(R Z7701 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z4202 u26 26) u90 90)⟩,⟨⟨Z993,(R (R Z5351 u26 26) u90 90),Z993,Z993⟩,⟨Z1962,(R (R Z6600 u64 64) u94 94),Z1962,Z1962⟩,(R (R Z2996 u90 90) u124 124),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1032 88),Z5392,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u40 Z2056 40),(R Z6805 u64 64),(R u40 Z2056 40),(R u40 Z2056 40)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z237 65),(R Z4891 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,(R (R Z5607 u26 26) u90 90),Z1254,Z1254⟩,⟨(R u107 Z2273 107),(R (R Z7033 u64 64) u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3434⟩,⟨⟨(R u107 Z548 107),Z5008,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1584,Z5713,Z1584,Z1584⟩,⟨(R u113 Z2553 113),(R Z7454 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3825⟩,⟨⟨(R u78 Z815 78),Z5258,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1782,Z5819,Z1782,Z1782⟩,⟨Z2795,(R Z7788 u94 94),Z2795,Z2795⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4800 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,(R (R Z5437 u26 26) u90 90),Z1101,Z1101⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6875,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨Z328,(R Z4934 u124 124),Z328,Z328⟩,⟨Z1401,(R (R Z5625 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u109 Z2327 109),Z7147,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3517⟩,⟨⟨Z602,Z5029,Z602,Z602⟩,⟨(R u87 Z1612 87),Z5737,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2626,(R Z7492 u94 94),Z2626,Z2626⟩,Z3885⟩,⟨⟨Z883,(R Z5282 u124 124),Z883,Z883⟩,⟨(R u40 Z1856 40),(R Z5867 u124 124),(R u40 Z1856 40),(R u40 Z1856 40)⟩,(R u87 Z2833 87),(R (R Z4456 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4834 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z5477,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u43 Z2213 43),(R (R Z6937 u70 70) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u126 Z3294 126)⟩,⟨⟨Z354,Z4955,Z354,Z354⟩,⟨Z1432,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1432,Z1432⟩,⟨(R (R Z2483 u104 104) u110 110),(R Z7354 u16 16),(R (R Z2483 u104 104) u110 110),(R (R Z2483 u104 104) u110 110)⟩,Z3632⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5055 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u88 Z1660 88),Z5761,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R Z2680 u124 124),(R Z7596 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z4062⟩,⟨⟨(R u87 Z967 87),Z5309,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u109 Z1918 109),(R Z6368 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2887 u104 104),Z4604⟩⟩,⟨⟨⟨Z183,Z4864,Z183,Z183⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z5589 u26 26) u90 90),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨(R u107 Z2238 107),(R (R Z6983 u70 70) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3353⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4986 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1483,Z5671,Z1483,Z1483⟩,⟨(R u113 Z2517 113),Z7408,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3759⟩,⟨⟨(R Z748 u16 16),(R (R Z5235 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1753,Z5789,Z1753,Z1753⟩,⟨Z2763,(R Z7733 u94 94),Z2763,Z2763⟩,Z4240⟩,⟨⟨Z1003,Z5365,Z1003,Z1003⟩,⟨(R (R (R Z1993 u70 70) u104 104) u110 110),(R Z6723 u70 70),(R (R (R Z1993 u70 70) u104 104) u110 110),(R (R (R Z1993 u70 70) u104 104) u110 110)⟩,(R u43 Z3018 43),(R Z4712 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4738 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1017,Z5373,Z1017,Z1017⟩,⟨(R Z2043 u104 104),(R Z6747 u64 64),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u107 Z3045 107)⟩,⟨⟨Z188,Z4871,Z188,Z188⟩,⟨(R u88 (R u87 Z1235 87) 88),(R (R Z5594 u26 26) u90 90),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨(R u43 Z2243 43),(R (R Z7004 u70 70) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3375⟩,⟨⟨Z500,Z4993,Z500,Z500⟩,⟨(R Z1517 u94 94),Z5688,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2524 49),Z7415,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3767⟩,⟨⟨Z774,(R (R Z5240 u26 26) u90 90),Z774,Z774⟩,⟨Z1769,Z5796,Z1769,Z1769⟩,⟨Z2772,Z7743,Z2772,Z2772⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1065 u23 23),Z5399,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u40 Z2061 40),(R Z6839 u94 94),(R u40 Z2061 40),(R u40 Z2061 40)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z269 u14 14),Z4922,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1304 u90 90),(R (R Z5612 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2307 45),Z7078,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3465⟩,⟨⟨(R u107 Z558 107),Z5014,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1600 87),Z5721,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2558 113),(R (R Z7460 u64 64) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3860⟩,⟨⟨Z821,Z5264,Z821,Z821⟩,⟨(R u107 Z1819 107),Z5839,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2816,(R (R Z7795 u64 64) u94 94),Z2816,Z2816⟩,(R (R Z4432 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4809,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1112,Z5443,Z1112,Z1112⟩,⟨Z2175,(R (R Z6892 u70 70) u94 94),Z2175,Z2175⟩,(R Z3236 u64 64)⟩,⟨⟨Z333,Z4942,Z333,Z333⟩,⟨Z1411,(R (R Z5631 u26 26) u90 90),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7294 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3555⟩,⟨⟨Z612,Z5036,Z612,Z612⟩,⟨Z1617,(R Z5744 u124 124),Z1617,Z1617⟩,⟨Z2648,(R Z7532 u94 94),Z2648,Z2648⟩,(R (R Z3997 u26 26) u90 90)⟩,⟨⟨(R Z908 u26 26),(R Z5289 u124 124),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1878,(R Z6072 u70 70),Z1878,Z1878⟩,(R u40 Z2846 40),Z4484⟩⟩,⟨⟨⟨Z160,Z4848,Z160,Z160⟩,⟨(R u88 (R u87 Z1183 87) 88),Z5495,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u107 Z2226 107),(R Z6943 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u88 Z385 88),Z4961,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1460 u90 90),Z5653,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u113 Z2506 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3690⟩,⟨⟨(R u109 Z663 109),(R (R Z5209 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u88 Z1671 88),Z5767,(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u113 Z2708 113),(R Z7602 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4106⟩,⟨⟨(R u87 Z980 87),(R (R Z5343 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u109 Z1936 109),(R Z6586 u94 94),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2942,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4748 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1022 88),(R Z5379 u124 124),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2048,(R Z6784 u94 94),Z2048,Z2048⟩,(R Z3073 u64 64)⟩,⟨⟨Z193,Z4877,Z193,Z193⟩,⟨(R u88 Z1239 88),(R (R Z5599 u26 26) u90 90),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u43 Z2249 43),(R Z7011 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3384⟩,⟨⟨(R u43 Z519 43),Z4997,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1572,Z5698,Z1572,Z1572⟩,⟨(R u49 Z2529 49),(R Z7422 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3800⟩,⟨⟨(R u78 Z806 78),(R (R (R Z5244 u26 26) u90 90) u124 124),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1773,Z5802,Z1773,Z1773⟩,⟨(R u126 Z2777 126),(R Z7762 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩,(R (R Z4320 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4790,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1071 87),Z5414,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u40 Z2065 40),(R Z6852 u94 94),(R u40 Z2065 40),(R u40 Z2065 40)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z273 u14 14),Z4927,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1365,(R (R Z5617 u26 26) u90 90),Z1365,Z1365⟩,⟨(R u109 Z2320 109),(R Z7128 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3495⟩,⟨⟨(R Z587 u16 16),Z5021,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1605,Z5727,Z1605,Z1605⟩,⟨(R u49 Z2588 49),Z7479,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5270,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R Z5844 u124 124),Z1833,Z1833⟩,(R u87 Z2822 87),(R (R Z4440 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4827 u26 26) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1122 88),Z5453,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2195,(R (R Z6919 u16 16) u70 70),Z2195,Z2195⟩,Z3258⟩,⟨⟨Z341,Z4946,Z341,Z341⟩,⟨Z1419,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7321 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3598⟩,⟨⟨Z616,Z5041,Z616,Z616⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5751 u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2670,(R (R Z7538 u64 64) u94 94),Z2670,Z2670⟩,Z4004⟩,⟨⟨(R Z933 u90 90),Z5297,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1886 u104 104),Z6140,(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u88 Z2870 88),(R Z4542 u124 124)⟩⟩,⟨⟨⟨Z172,Z4854,Z172,Z172⟩,⟨(R u87 Z1189 87),(R Z5500 u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2230 107),(R Z6961 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3322⟩,⟨⟨(R u1 Z414 1),(R (R Z4979 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1464 u124 124),Z5658,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2510 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3716⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z5214,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5771 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2718 113),Z7623,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4190⟩,⟨⟨Z989,(R (R Z5347 u26 26) u90 90),Z989,Z989⟩,⟨(R u40 Z1955 40),(R (R Z6597 u64 64) u94 94),(R u40 Z1955 40),(R u40 Z1955 40)⟩,(R (R Z2971 u26 26) u62 62),(R Z4662 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4772,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1029,Z5389,Z1029,Z1029⟩,⟨(R u40 Z2053 40),(R Z6792 u64 64),(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u1 Z206 1),Z4884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1246 88),(R (R Z5603 u26 26) u90 90),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u107 Z2269 107),(R Z7027 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3418⟩,⟨⟨(R u107 Z542 107),Z5004,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1578,Z5708,Z1578,Z1578⟩,⟨(R u113 Z2550 113),(R Z7444 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3816⟩,⟨⟨Z812,Z5253,Z812,Z812⟩,⟨Z1779,(R Z5811 u124 124),Z1779,Z1779⟩,⟨Z2783,(R Z7778 u94 94),Z2783,Z2783⟩,Z4338⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1093,(R (R Z5434 u26 26) u90 90),Z1093,Z1093⟩,⟨(R u40 Z2069 40),Z6865,(R u40 Z2069 40),(R u40 Z2069 40)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨Z318,Z4931,Z318,Z318⟩,⟨Z1385,(R (R Z5621 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u109 Z2324 109),(R Z7141 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3501⟩,⟨⟨Z592,Z5025,Z592,Z592⟩,⟨(R u87 Z1609 87),Z5733,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2605 113),(R Z7485 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5276,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u40 Z1849 40),(R Z5857 u124 124),(R u40 Z1849 40),(R u40 Z1849 40)⟩,Z2830,(R (R Z4450 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4831 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z5459,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R Z2203 u110 110),(R Z6933 u70 70),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3263⟩,⟨⟨(R u87 Z346 87),Z4951,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1423,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1423,Z1423⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7344 u16 16) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3618⟩,⟨⟨(R u45 Z634 45),(R Z5048 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1657,Z5757,Z1657,Z1657⟩,⟨Z2677,Z7583,Z2677,Z2677⟩,Z4036⟩,⟨⟨(R Z959 u23 23),(R Z5304 u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1890,(R Z6316 u94 94),Z1890,Z1890⟩,(R u88 Z2879 88),Z4566⟩⟩,⟨⟨⟨Z177,Z4861,Z177,Z177⟩,⟨(R u87 Z1200 87),(R Z5507 u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2235 107),(R Z6967 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3339⟩,⟨⟨(R u65 Z446 65),(R (R Z4983 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1468,Z5664,Z1468,Z1468⟩,⟨(R u113 Z2514 113),(R (R Z7396 u16 16) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3739⟩,⟨⟨Z724,Z5218,Z724,Z724⟩,⟨Z1742,(R Z5780 u124 124),Z1742,Z1742⟩,⟨Z2737,(R (R Z7704 u64 64) u94 94),Z2737,Z2737⟩,(R (R Z4204 u26 26) u90 90)⟩,⟨⟨Z997,Z5353,Z997,Z997⟩,⟨Z1975,(R Z6708 u64 64),Z1975,Z1975⟩,Z2999,(R Z4698 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4776,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1033 88),Z5393,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u40 Z2057 40),(R Z6809 u94 94),(R u40 Z2057 40),(R u40 Z2057 40)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u65 Z239 65),Z4894,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1279 u26 26),(R (R Z5608 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2275 107),(R (R Z7036 u64 64) u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3437⟩,⟨⟨(R u107 Z551 107),(R Z5009 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1585,(R Z5714 u124 124),Z1585,Z1585⟩,⟨(R u113 Z2554 113),(R Z7456 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3848⟩,⟨⟨(R u78 Z816 78),Z5259,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1784,(R Z5820 u124 124),Z1784,Z1784⟩,⟨Z2801,(R (R Z7790 u64 64) u94 94),Z2801,Z2801⟩,(R (R Z4422 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4801,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,(R (R Z5438 u26 26) u90 90),Z1102,Z1102⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6877 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u87 Z329 87),Z4936,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1407,(R (R Z5626 u26 26) u90 90),Z1407,Z1407⟩,⟨(R (R u109 Z2328 109) u110 110),Z7164,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3519⟩,⟨⟨Z603,Z5031,Z603,Z603⟩,⟨(R u87 Z1613 87),Z5739,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2628,(R Z7513 u94 94),Z2628,Z2628⟩,Z3886⟩,⟨⟨Z896,Z5284,Z896,Z896⟩,⟨Z1866,(R Z5994 u94 94),Z1866,Z1866⟩,Z2834,(R (R (R Z4458 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4835 u26 26) u90 90) u124 124),Z139,Z139⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z5478 u124 124),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u43 Z2214 43),(R Z6938 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3298⟩,⟨⟨(R u40 Z357 40),Z4957,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1433,(R (R Z5646 u26 26) u90 90),Z1433,Z1433⟩,⟨(R Z2484 u110 110),(R Z7357 u16 16),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3633⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5195 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1661,Z5762,Z1661,Z1661⟩,⟨(R u49 Z2682 49),(R Z7597 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4070 u26 26) u90 90)⟩,⟨⟨(R u87 Z968 87),(R (R Z5314 u26 26) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1924 109),(R Z6416 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2902 49),Z4608⟩⟩,⟨⟨⟨Z184,(R Z4865 u124 124),Z184,Z184⟩,⟨(R u88 (R u87 Z1231 87) 88),(R (R Z5590 u26 26) u90 90),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R u107 Z2239 107),(R (R Z6992 u70 70) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3357⟩,⟨⟨(R u78 Z486 78),(R (R Z4987 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1513 u94 94),Z5674,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2518 113),(R Z7410 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3760⟩,⟨⟨(R Z749 u16 16),(R (R Z5236 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1754,Z5790,Z1754,Z1754⟩,⟨(R u126 Z2768 126),(R Z7734 u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩,(R Z4242 u124 124)⟩,⟨⟨Z1004,Z5368,Z1004,Z1004⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6724 u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,(R u107 Z3037 107),Z4720⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4741,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1018,Z5374,Z1018,Z1018⟩,⟨(R Z2044 u104 104),(R (R Z6770 u16 16) u94 94),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R Z3047 u124 124)⟩,⟨⟨Z189,Z4872,Z189,Z189⟩,⟨(R u88 (R u87 Z1236 87) 88),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨(R u43 Z2245 43),(R (R Z7005 u70 70) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3378⟩,⟨⟨(R u78 Z503 78),Z4994,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1518,(R Z5690 u124 124),Z1518,Z1518⟩,⟨(R u49 Z2525 49),Z7418,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3773⟩,⟨⟨Z776,(R (R Z5241 u26 26) u90 90),Z776,Z776⟩,⟨Z1770,Z5797,Z1770,Z1770⟩,⟨(R u126 Z2774 126),Z7744,(R u126 Z2774 126),(R u126 Z2774 126)⟩,(R (R Z4317 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4786 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,Z5402,Z1067,Z1067⟩,⟨(R u40 Z2062 40),(R Z6847 u64 64),(R u40 Z2062 40),(R u40 Z2062 40)⟩,(R u109 Z3145 109)⟩,⟨⟨Z270,(R (R Z4924 u26 26) u90 90),Z270,Z270⟩,⟨(R Z1305 u90 90),(R (R Z5613 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2311 45),(R Z7086 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3467⟩,⟨⟨Z559,Z5017,Z559,Z559⟩,⟨Z1602,(R Z5722 u124 124),Z1602,Z1602⟩,⟨(R u49 Z2576 49),Z7464,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3861⟩,⟨⟨Z822,(R Z5265 u124 124),Z822,Z822⟩,⟨(R u107 Z1827 107),(R Z5840 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2818,(R (R Z7796 u64 64) u94 94),Z2818,Z2818⟩,(R (R Z4434 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4810 u124 124),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1113,Z5445,Z1113,Z1113⟩,⟨Z2176,(R Z6893 u70 70),Z2176,Z2176⟩,Z3238⟩,⟨⟨(R u87 Z334 87),Z4943,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1412,(R (R Z5632 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7298 u16 16) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3572⟩,⟨⟨Z613,Z5037,Z613,Z613⟩,⟨(R u87 Z1618 87),Z5746,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2651,(R Z7534 u94 94),Z2651,Z2651⟩,(R (R Z3998 u26 26) u90 90)⟩,⟨⟨(R Z930 u90 90),Z5291,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1879,(R (R Z6100 u64 64) u70 70),Z1879,Z1879⟩,(R u40 Z2852 40),Z4486⟩⟩,⟨⟨⟨Z161,Z4849,Z161,Z161⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z5496 u124 124),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u107 Z2227 107),(R (R Z6945 u64 64) u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u88 Z387 88),Z4962,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5654,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u113 Z2507 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3691⟩,⟨⟨(R u109 Z664 109),Z5210,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1674 u94 94),Z5768,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2712 113),(R (R Z7604 u64 64) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4108⟩,⟨⟨(R u87 Z981 87),(R (R Z5344 u26 26) u90 90),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1939,(R Z6588 u94 94),Z1939,Z1939⟩,Z2946,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4768,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1026 88),Z5382,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u40 Z2050 40),Z6786,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R Z3074 u64 64)⟩,⟨⟨Z194,Z4878,Z194,Z194⟩,⟨(R u88 Z1240 88),(R (R Z5600 u26 26) u90 90),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u43 Z2250 43),(R Z7012 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3385⟩,⟨⟨(R u43 Z522 43),Z4998,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1573,(R Z5699 u124 124),Z1573,Z1573⟩,⟨(R u49 Z2530 49),(R Z7435 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3803⟩,⟨⟨(R u78 Z807 78),(R (R Z5246 u26 26) u90 90),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1774,Z5803,Z1774,Z1774⟩,⟨(R u126 Z2778 126),(R Z7772 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z4324⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4791,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1072 87),(R (R Z5431 u26 26) u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u40 Z2066 40),(R Z6853 u94 94),(R u40 Z2066 40),(R u40 Z2066 40)⟩,(R u126 Z3186 126)⟩,⟨⟨Z300,Z4928,Z300,Z300⟩,⟨Z1371,(R (R Z5618 u26 26) u90 90),Z1371,Z1371⟩,⟨(R u109 Z2321 109),(R Z7137 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3496⟩,⟨⟨(R Z588 u16 16),Z5022,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1606 87),(R Z5729 u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2602 113),Z7480,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5272,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,Z5846,Z1837,Z1837⟩,(R u87 Z2823 87),(R (R Z4442 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4828 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1125 88),Z5455,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2197,(R (R (R Z6923 u16 16) u70 70) u94 94),Z2197,Z2197⟩,Z3260⟩,⟨⟨(R u87 Z342 87),Z4947,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1420,(R (R Z5637 u26 26) u90 90),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7323 u16 16) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3613⟩,⟨⟨Z617,Z5043,Z617,Z617⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5753,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨Z2673,Z7557,Z2673,Z2673⟩,Z4018⟩,⟨⟨(R Z934 u90 90),Z5299,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1887,Z6160,Z1887,Z1887⟩,Z2871,Z4554⟩⟩,⟨⟨⟨Z174,Z4858,Z174,Z174⟩,⟨(R u87 Z1190 87),Z5502,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2232 107),(R (R Z6962 u70 70) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3325⟩,⟨⟨(R u65 Z434 65),(R (R Z4980 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5659,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u113 Z2511 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3719⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z5215,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5773,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2719 113),(R Z7629 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4194⟩,⟨⟨Z991,(R (R Z5348 u26 26) u90 90),Z991,Z991⟩,⟨(R u40 Z1956 40),(R (R Z6598 u64 64) u94 94),(R u40 Z1956 40),(R u40 Z1956 40)⟩,(R u126 Z2978 126),(R Z4664 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1030,Z5390,Z1030,Z1030⟩,⟨(R u40 Z2054 40),(R Z6797 u94 94),(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z3105⟩,⟨⟨(R u65 Z232 65),Z4885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1247 88),(R (R Z5604 u26 26) u90 90),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u107 Z2270 107),(R (R Z7030 u64 64) u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3432⟩,⟨⟨(R u107 Z545 107),Z5005,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1579,Z5709,Z1579,Z1579⟩,⟨(R u113 Z2551 113),(R Z7452 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3817⟩,⟨⟨Z813,(R Z5255 u124 124),Z813,Z813⟩,⟨Z1780,(R Z5815 u124 124),Z1780,Z1780⟩,⟨Z2787,(R (R Z7781 u64 64) u94 94),Z2787,Z2787⟩,Z4354⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4796 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R Z5435 u26 26) u90 90),Z1095,Z1095⟩,⟨(R u40 Z2072 40),(R Z6868 u64 64),(R u40 Z2072 40),(R u40 Z2072 40)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R Z321 u23 23),Z4932,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1387,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1387,Z1387⟩,⟨(R u109 Z2325 109),(R Z7142 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3505⟩,⟨⟨Z594,(R Z5026 u124 124),Z594,Z594⟩,⟨Z1610,Z5734,Z1610,Z1610⟩,⟨(R u113 Z2616 113),(R Z7488 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3882⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5277,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u40 Z1850 40),Z5859,(R u40 Z1850 40),(R u40 Z1850 40)⟩,(R u87 Z2831 87),(R (R Z4452 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4832 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),Z5460,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R Z2204 u110 110),(R Z6935 u70 70),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u126 Z3292 126)⟩,⟨⟨Z348,(R (R Z4953 u26 26) u90 90),Z348,Z348⟩,⟨Z1430,(R (R Z5642 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2480,(R Z7345 u16 16),Z2480,Z2480⟩,Z3619⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5050,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1658,(R Z5758 u124 124),Z1658,Z1658⟩,⟨(R Z2678 u124 124),(R Z7587 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4048⟩,⟨⟨Z960,Z5306,Z960,Z960⟩,⟨(R u45 Z1892 45),(R Z6348 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u88 Z2881 88),Z4568⟩⟩,⟨⟨⟨Z178,Z4862,Z178,Z178⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z5587 u26 26) u90 90),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R u107 Z2236 107),(R Z6968 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3351⟩,⟨⟨Z459,(R (R Z4984 u26 26) u90 90),Z459,Z459⟩,⟨Z1471,Z5665,Z1471,Z1471⟩,⟨(R u113 Z2515 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩,⟨⟨(R Z746 u16 16),(R Z5219 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1748,Z5785,Z1748,Z1748⟩,⟨Z2757,Z7707,Z2757,Z2757⟩,Z4220⟩,⟨⟨Z998,Z5358,Z998,Z998⟩,⟨(R (R Z1990 u104 104) u110 110),(R Z6721 u70 70),(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,(R u43 Z3005 43),(R Z4700 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4779,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1034 88),(R Z5394 u124 124),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u40 Z2058 40),Z6811,(R u40 Z2058 40),(R u40 Z2058 40)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R Z244 u70 70),(R Z4895 u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1292,(R (R Z5609 u26 26) u90 90),Z1292,Z1292⟩,⟨(R u107 Z2277 107),(R Z7063 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3439⟩,⟨⟨(R u107 Z554 107),Z5011,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1588,Z5716,Z1588,Z1588⟩,⟨(R u113 Z2555 113),(R Z7457 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3854⟩,⟨⟨(R u78 Z817 78),Z5260,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u43 Z1789 43),Z5828,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2804,(R Z7791 u94 94),Z2804,Z2804⟩,(R (R Z4426 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4802,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R (R Z5439 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6886 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3211⟩,⟨⟨Z330,(R (R Z4939 u26 26) u90 90),Z330,Z330⟩,⟨Z1408,(R (R Z5627 u26 26) u90 90),Z1408,Z1408⟩,⟨(R u45 Z2330 45),(R Z7166 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3521⟩,⟨⟨Z604,Z5032,Z604,Z604⟩,⟨Z1614,(R Z5740 u124 124),Z1614,Z1614⟩,⟨Z2645,Z7514,Z2645,Z2645⟩,Z3976⟩,⟨⟨(R Z904 u26 26),Z5285,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1867,(R Z5996 u94 94),Z1867,Z1867⟩,Z2840,(R (R (R Z4460 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z4837 u26 26) u90 90),Z141,Z141⟩,⟨(R u88 (R u87 Z1180 87) 88),Z5484,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u43 Z2221 43),(R Z6939 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3299⟩,⟨⟨(R u40 Z360 40),Z4958,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1445,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1445,Z1445⟩,⟨(R (R Z2485 u104 104) u110 110),(R Z7359 u16 16),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3635⟩,⟨⟨(R u109 Z657 109),Z5199,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u88 Z1668 88),Z5763,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u49 Z2688 49),(R Z7598 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4082⟩,⟨⟨Z970,(R (R Z5340 u26 26) u90 90),Z970,Z970⟩,⟨(R u109 Z1925 109),(R Z6534 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2921 113),(R Z4612 u124 124)⟩⟩,⟨⟨⟨Z185,Z4867,Z185,Z185⟩,⟨(R u88 (R u87 Z1232 87) 88),(R (R Z5591 u26 26) u90 90),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨(R u107 Z2240 107),(R (R Z7000 u64 64) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3359⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4988 u26 26) u90 90) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1514 u94 94),(R Z5677 u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2519 113),Z7412,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3762⟩,⟨⟨Z755,(R (R Z5237 u26 26) u90 90),Z755,Z755⟩,⟨Z1755,Z5791,Z1755,Z1755⟩,⟨(R u126 Z2769 126),(R Z7736 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩,(R Z4244 u124 124)⟩,⟨⟨Z1005,Z5369,Z1005,Z1005⟩,⟨(R (R (R Z1995 u70 70) u104 104) u110 110),(R (R Z6730 u64 64) u70 70),(R (R (R Z1995 u70 70) u104 104) u110 110),(R (R (R Z1995 u70 70) u104 104) u110 110)⟩,(R u107 Z3041 107),Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4743,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1020 88),Z5375,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z2046 u104 104),(R (R Z6778 u16 16) u64 64),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z3067⟩,⟨⟨Z190,(R Z4873 u124 124),Z190,Z190⟩,⟨(R u88 (R u87 Z1237 87) 88),(R (R Z5597 u26 26) u90 90),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨(R u43 Z2246 43),(R (R Z7006 u70 70) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3380⟩,⟨⟨(R Z509 u90 90),Z4995,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1521,Z5692,Z1521,Z1521⟩,⟨(R u49 Z2526 49),Z7419,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3793⟩,⟨⟨(R u78 Z804 78),(R (R Z5242 u26 26) u90 90),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1771,Z5798,Z1771,Z1771⟩,⟨(R u126 Z2775 126),Z7745,(R u126 Z2775 126),(R u126 Z2775 126)⟩,(R (R Z4318 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4788,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1068 u23 23),Z5408,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u40 Z2063 40),(R Z6849 u94 94),(R u40 Z2063 40),(R u40 Z2063 40)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z271 u14 14),Z4925,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1306,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1306,Z1306⟩,⟨(R u45 Z2312 45),Z7087,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3488⟩,⟨⟨Z565,(R Z5018 u124 124),Z565,Z565⟩,⟨(R u87 Z1603 87),Z5724,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2578 49),(R Z7467 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3863⟩,⟨⟨Z828,Z5267,Z828,Z828⟩,⟨(R u107 Z1828 107),Z5842,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2819,(R (R Z4436 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4812,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,Z5450,Z1114,Z1114⟩,⟨Z2177,(R Z6897 u70 70),Z2177,Z2177⟩,Z3239⟩,⟨⟨(R u87 Z336 87),Z4944,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1413,(R (R Z5633 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7303 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3575⟩,⟨⟨Z614,Z5038,Z614,Z614⟩,⟨Z1621,(R Z5747 u124 124),Z1621,Z1621⟩,⟨Z2660,(R Z7535 u94 94),Z2660,Z2660⟩,(R (R Z3999 u26 26) u90 90)⟩,⟨⟨(R Z931 u90 90),Z5293,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1884 u104 104),(R Z6134 u94 94),(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2867,Z4496⟩⟩,⟨⟨⟨Z163,Z4850,Z163,Z163⟩,⟨(R u87 Z1187 87),Z5498,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2228 107),(R (R Z6950 u70 70) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u88 Z396 88),(R Z4963 u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5655,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u113 Z2508 113),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3707⟩,⟨⟨(R u78 Z698 78),Z5211,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5769,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2713 113),(R Z7611 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4112 u124 124)⟩,⟨⟨Z982,(R (R Z5345 u26 26) u90 90),Z982,Z982⟩,⟨Z1943,(R Z6590 u94 94),Z1943,Z1943⟩,Z2949,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4769,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1027 88),Z5386,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u40 Z2051 40),Z6788,(R u40 Z2051 40),(R u40 Z2051 40)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u1 Z195 1),Z4879,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1242 88),(R (R Z5601 u26 26) u90 90),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u43 Z2251 43),(R Z7013 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3388⟩,⟨⟨(R u43 Z525 43),(R Z4999 u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1575,Z5701,Z1575,Z1575⟩,⟨(R u49 Z2532 49),Z7436,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3810⟩,⟨⟨Z810,Z5247,Z810,Z810⟩,⟨Z1775,Z5806,Z1775,Z1775⟩,⟨Z2779,(R (R Z7775 u64 64) u94 94),Z2779,Z2779⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4792,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1082 87),(R (R Z5432 u26 26) u90 90),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u40 Z2067 40),(R (R Z6855 u64 64) u94 94),(R u40 Z2067 40),(R u40 Z2067 40)⟩,(R u126 Z3189 126)⟩,⟨⟨Z309,Z4929,Z309,Z309⟩,⟨Z1383,(R (R Z5619 u26 26) u90 90),Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R Z7138 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3498⟩,⟨⟨(R Z590 u16 16),Z5023,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1607 87),Z5731,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2603 113),(R Z7482 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5273,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u40 Z1838 40),(R Z5847 u124 124),(R u40 Z1838 40),(R u40 Z1838 40)⟩,Z2827,(R (R Z4444 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4829 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1134 88),Z5457,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2201,(R (R Z6928 u16 16) u70 70),Z2201,Z2201⟩,Z3261⟩,⟨⟨(R u87 Z343 87),Z4948,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1421,(R (R Z5638 u26 26) u90 90),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7324 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3614⟩,⟨⟨Z618,Z5046,Z618,Z618⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5754,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R Z2675 u124 124),Z7558,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z4020⟩,⟨⟨(R Z957 u23 23),(R Z5300 u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1888 u104 104),(R (R Z6290 u16 16) u64 64),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u88 Z2873 88),Z4556⟩⟩,⟨⟨⟨Z175,Z4859,Z175,Z175⟩,⟨(R u87 Z1193 87),(R Z5503 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2233 107),(R Z6963 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3326⟩,⟨⟨(R u65 Z437 65),(R (R Z4981 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1466,(R Z5660 u124 124),Z1466,Z1466⟩,⟨(R u113 Z2512 113),(R Z7389 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3722⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z5216,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5775,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2720 113),(R Z7700 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4196⟩,⟨⟨Z992,(R (R (R Z5349 u26 26) u90 90) u124 124),Z992,Z992⟩,⟨(R u40 Z1959 40),(R (R Z6599 u64 64) u94 94),(R u40 Z1959 40),(R u40 Z1959 40)⟩,(R u126 Z2989 126),Z4670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,Z5391,Z1031,Z1031⟩,⟨(R u40 Z2055 40),Z6803,(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u65 Z233 65),(R Z4886 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1253 88),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u107 Z2272 107),(R Z7031 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3433⟩,⟨⟨(R u107 Z547 107),Z5007,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1582,Z5710,Z1582,Z1582⟩,⟨(R u113 Z2552 113),(R Z7453 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3818⟩,⟨⟨(R u78 Z814 78),Z5257,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1781,Z5818,Z1781,Z1781⟩,⟨Z2789,(R Z7787 u94 94),Z2789,Z2789⟩,(R Z4358 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4798,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1100,(R (R Z5436 u26 26) u90 90),Z1100,Z1100⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6874,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R Z323 u23 23),Z4933,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1388,(R (R Z5624 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u109 Z2326 109),(R (R Z7144 u64 64) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3506⟩,⟨⟨Z596,Z5028,Z596,Z596⟩,⟨Z1611,(R Z5735 u124 124),Z1611,Z1611⟩,⟨(R u113 Z2617 113),Z7490,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3883⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5281,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1853,Z5865,Z1853,Z1853⟩,(R u87 Z2832 87),(R (R Z4454 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4833 u26 26) u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z5461 u124 124),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R Z2206 u110 110),(R Z6936 u70 70),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u126 Z3293 126)⟩,⟨⟨Z353,Z4954,Z353,Z353⟩,⟨Z1431,(R (R Z5643 u26 26) u90 90),Z1431,Z1431⟩,⟨(R (R Z2482 u104 104) u110 110),(R (R Z7353 u16 16) u94 94),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,Z3620⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5053,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u88 Z1659 88),Z5760,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R Z2679 u124 124),(R Z7588 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z4056⟩,⟨⟨(R Z962 u23 23),(R Z5307 u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u45 Z1898 45),(R Z6366 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u88 Z2884 88),Z4574⟩⟩,⟨⟨⟨Z180,Z4863,Z180,Z180⟩,⟨(R u88 (R u87 Z1229 87) 88),(R (R Z5588 u26 26) u90 90),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨(R u107 Z2237 107),(R (R Z6970 u64 64) u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3352⟩,⟨⟨Z463,(R (R Z4985 u26 26) u90 90),Z463,Z463⟩,⟨Z1477,(R Z5669 u124 124),Z1477,Z1477⟩,⟨(R u113 Z2516 113),(R Z7402 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3758⟩,⟨⟨(R Z747 u16 16),Z5221,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1749,(R Z5787 u124 124),Z1749,Z1749⟩,⟨(R u126 Z2762 126),(R Z7711 u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z4236⟩,⟨⟨Z999,(R Z5360 u124 124),Z999,Z999⟩,⟨(R (R (R Z1991 u70 70) u104 104) u110 110),(R (R Z6722 u70 70) u94 94),(R (R (R Z1991 u70 70) u104 104) u110 110),(R (R (R Z1991 u70 70) u104 104) u110 110)⟩,(R u43 Z3009 43),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4780,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1063 u23 23),Z5396,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u40 Z2059 40),Z6813,(R u40 Z2059 40),(R u40 Z2059 40)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z263,Z4897,Z263,Z263⟩,⟨Z1293,(R (R Z5610 u26 26) u90 90),Z1293,Z1293⟩,⟨(R u45 Z2300 45),Z7069,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3460⟩,⟨⟨(R u107 Z556 107),Z5012,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1591,Z5718,Z1591,Z1591⟩,⟨(R u113 Z2556 113),(R Z7458 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3858⟩,⟨⟨(R u78 Z818 78),Z5262,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u107 Z1815 107),(R Z5829 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2810 u23 23),(R Z7792 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩,(R (R Z4428 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4805,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1104,Z1104⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6888 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z331,Z4940,Z331,Z331⟩,⟨Z1409,(R (R Z5628 u26 26) u90 90),Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R Z7261 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3524⟩,⟨⟨Z608,(R Z5033 u124 124),Z608,Z608⟩,⟨(R u87 Z1615 87),Z5742,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2646,(R Z7522 u94 94),Z2646,Z2646⟩,Z3982⟩,⟨⟨Z906,Z5287,Z906,Z906⟩,⟨Z1873,(R (R Z6066 u70 70) u94 94),Z1873,Z1873⟩,Z2841,(R (R Z4466 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,Z4838,Z158,Z158⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z5485 u124 124),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u43 Z2224 43),(R Z6941 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3300⟩,⟨⟨(R u40 Z366 40),Z4959,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1447,(R (R Z5649 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u49 Z2495 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3639⟩,⟨⟨(R u109 Z659 109),Z5201,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u88 Z1669 88),Z5764,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u49 Z2694 49),(R Z7600 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4084⟩,⟨⟨Z971,(R (R Z5341 u26 26) u90 90),Z971,Z971⟩,⟨(R u109 Z1930 109),(R Z6566 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2928 113),Z4620⟩⟩,⟨⟨⟨Z186,Z4868,Z186,Z186⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R Z5592 u26 26) u90 90),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨(R u107 Z2241 107),(R (R Z7001 u70 70) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3372⟩,⟨⟨(R u78 Z496 78),(R (R Z4990 u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1515 u94 94),Z5682,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2521 113),Z7413,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3763⟩,⟨⟨Z772,(R (R Z5238 u26 26) u90 90),Z772,Z772⟩,⟨Z1756,Z5792,Z1756,Z1756⟩,⟨Z2770,(R Z7737 u94 94),Z2770,Z2770⟩,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨Z1009,(R Z5370 u124 124),Z1009,Z1009⟩,⟨Z1996,(R Z6739 u94 94),Z1996,Z1996⟩,(R u107 Z3042 107),Z4735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24220 ok24220)
