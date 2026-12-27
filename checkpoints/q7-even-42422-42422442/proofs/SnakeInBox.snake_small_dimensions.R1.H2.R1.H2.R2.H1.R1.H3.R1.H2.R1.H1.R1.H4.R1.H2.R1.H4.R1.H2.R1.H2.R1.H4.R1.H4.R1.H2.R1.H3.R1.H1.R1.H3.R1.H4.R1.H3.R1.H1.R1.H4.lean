import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s16011 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 86867861291036) (lf 155653) (lf 155653)) (node (lf 64324987412517) (lf 1153018271562596372) (lf 64324987412517) (lf 64324987412517)) (lf 1925315) (lf 3187075)) (node (node (lf 112709673787531) (lf 86865042898974) (lf 112709673787531) (lf 112709673787531)) (lf 125908377215173) (lf 140203907735787) (lf 89620801306654)) (node (node (lf 3691192343) (lf 131952938975328) (lf 3691192343) (lf 3691192343)) (lf 44535523155985) (lf 17114816755) (lf 1135019269370642508)) (node (node (lf 57727649128485) (lf 1135020364117311566) (lf 57727649128485) (lf 57727649128485)) (lf 5973286937) (lf 3178789) (lf 3624108056))) (node (node (node (lf 1335435) (lf 102266124582940) (lf 1335435) (lf 1335435)) (node (lf 855786745484361882) (lf 140753058922600) (lf 855786745484361882) (lf 855786745484361882)) (lf 15369543845) (lf 107212047810576)) (node (node (lf 113809185431687) (lf 11543167016) (lf 113809185431687) (lf 113809185431687)) (lf 44535120437257) (lf 17248952559) (lf 131954482479144)) (node (node (lf 12550627475) (lf 1080966172666970164) (lf 12550627475) (lf 12550627475)) (lf 132505178595529) (lf 9445881521099734106334) (lf 94567663861776)) (node (node (lf 11879669927) (lf 720657313366704136) (lf 11879669927) (lf 11879669927)) (lf 1826971) (lf 3227955) (lf 6442778648))) (node (node (node (lf 13221601413) (lf 102258474139676) (lf 13221601413) (lf 13221601413)) (lf 69823216705567) (lf 132506789388489) (lf 113262784528408)) (node (node (lf 88520417992845) (lf 102261024309288) (lf 88520417992845) (lf 88520417992845)) (lf 1679437) (lf 16980549875) (lf 131954482479156)) (node (node (lf 10805829777) (lf 1135039055815114804) (lf 10805829777) (lf 10805829777)) (lf 1990867) (lf 3227907) (lf 79168327188496)) (node (node (lf 16040386703) (lf 7674638242969750470664) (lf 16040386703) (lf 16040386703)) (lf 14832804045) (lf 3424585) (lf 113254932578328))) (node (node (node (lf 40134926016521) (lf 1144027563506122780) (lf 40134926016521) (lf 40134926016521)) (lf 2105505) (lf 16980517093) (lf 13086670876)) (node (node (lf 1220629) (lf 139649520484406) (lf 1220629) (lf 1220629)) (lf 44535523106831) (lf 2023669) (lf 900827140340645946)) (node (node (lf 125355869642914) (lf 139646433230902) (lf 125355869642914) (lf 125355869642914)) (lf 974919) (lf 3227925) (lf 1080943082922737680)) (node (node (lf 16174686381) (lf 1153011673955860492) (lf 16174686381) (lf 16174686381)) (lf 843877) (lf 3408225) (lf 954873077803057176)))) (node (node (node (node (lf 155659) (lf 11543052316) (lf 155659) (lf 155659)) (node (lf 64324987297813) (lf 8781532965983954173972) (lf 64324987297813) (lf 64324987297813)) (lf 7047258149) (lf 3359103)) (node (node (lf 918813498284261508) (lf 1134993975837884446) (lf 918813498284261508) (lf 918813498284261508)) (lf 8412670170696942895236) (lf 16175194343) (lf 918841536971112478)) (node (node (lf 86871553228934) (lf 1144046258291196016) (lf 86871553228934) (lf 86871553228934)) (lf 53331750412305) (lf 16846250171) (lf 1135020366734786638)) (node (node (lf 1342130966965346338) (lf 9372081013107238862932) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 761931) (lf 3309861) (lf 116553869918232))) (node (node (node (lf 7158066364012550996100) (lf 116559775957020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9224227823600260169882) (lf 8560081973902582349860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7449927719) (lf 1080971122617221136)) (node (node (lf 10671480967) (lf 3624304680) (lf 10671480967) (lf 10671480967)) (lf 8560262142083443769540) (lf 8255348851) (lf 107214867365946)) (node (node (lf 10478164980977407000588) (lf 954875276826345524) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 114912724066449) (lf 9408965512754617893054) (lf 1134986279256260624)) (node (node (lf 12819243175) (lf 1153002877594271752) (lf 12819243175) (lf 12819243175)) (lf 1663131) (lf 3506487) (lf 109962706092056))) (node (node (node (lf 7231862348606289805445) (lf 131948911968284) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819325087) (lf 8255299691) (lf 131954482479128)) (node (node (lf 7674638256168252850316) (lf 102266124582964) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 100344237589254090412032012) (lf 16980549845) (lf 107214866432054)) (node (node (lf 352291) (lf 1080966172666970166) (lf 352291) (lf 352291)) (lf 102762089264516544363790356) (lf 3547567) (lf 918828891647868944)) (node (node (lf 1071961176731369614) (lf 1153019370268934152) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 794719) (lf 3457359) (lf 138546787024920))) (node (node (node (lf 900799099506311300) (lf 1144030862041055260) (lf 900799099506311300) (lf 900799099506311300)) (lf 614467) (lf 16980517037) (lf 112163272884252)) (node (node (lf 46732801187861) (lf 918844286689706056) (lf 46732801187861) (lf 46732801187861)) (lf 100948774286038799349235726) (lf 2007273) (lf 1080971125435793466)) (node (node (lf 10846928731713944436742) (lf 9298086856935755857978) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 1777815) (lf 3408153) (lf 954842291477331984)) (node (node (lf 92484965266054652776169490) (lf 882793497424855054) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 876647) (lf 3514795) (lf 1080980466318344216)))) (node (node (node (node (lf 1138821) (lf 109955994943516) (lf 1138821) (lf 1138821)) (node (lf 11437512784544503578646) (lf 801730904363253796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1908965) (lf 3506559)) (node (node (lf 1171471) (lf 1080950779504148510) (lf 1171471) (lf 1171471)) (lf 13893181639) (lf 17114718443) (lf 1134996726899245086)) (node (node (lf 1261056275853262856) (lf 6442893364) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 62128917192781) (lf 2089087) (lf 1135023667417153620)) (node (node (lf 15772115115) (lf 950373879711924232) (lf 15772115115) (lf 15772115115)) (lf 1007691) (lf 3162411) (lf 139646432673816))) (node (node (node (lf 2483200005) (lf 139649520484380) (lf 2483200005) (lf 2483200005)) (node (lf 8389042205) (lf 8560081975002093977638) (lf 8389042205) (lf 8389042205)) (lf 16040911015) (lf 107212987154456)) (node (node (lf 9346855575561) (lf 6442876968) (lf 9346855575561) (lf 9346855575561)) (lf 1663051) (lf 16846315699) (lf 13086670900)) (node (node (lf 10551960982613777399822) (lf 1135020364117164084) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 941365585509941392) (lf 2105599) (lf 79168327090192)) (node (node (lf 16040583345) (lf 6493992579054663139336) (lf 16040583345) (lf 16040583345)) (lf 6510321741) (lf 3277117) (lf 11543511064))) (node (node (node (lf 11208302727) (lf 102261024309276) (lf 11208302727) (lf 11208302727)) (lf 17114325151) (lf 16846282987) (lf 107212987154460)) (node (node (lf 1543675923) (lf 138550008840244) (lf 1543675923) (lf 1543675923)) (lf 13758980293) (lf 8523800679) (lf 116561319460918)) (node (node (lf 1466531) (lf 1080976068271767606) (lf 1466531) (lf 1466531)) (lf 8117540287063797563540) (lf 3244303) (lf 1144008873016803344)) (node (node (lf 167133284016168) (lf 8560226073697495678984) (lf 167133284016168) (lf 167133284016168)) (lf 1827023) (lf 3539285) (lf 131948911968280))) (node (node (node (lf 2885787659) (lf 1144052852273938460) (lf 2885787659) (lf 2885787659)) (lf 1613893) (lf 1135039063198040268) (lf 13087014940)) (node (node (lf 116558232961156) (lf 927853684967718988) (lf 116558232961156) (lf 116558232961156)) (lf 8781650092566125297862) (lf 1153056760913527000) (lf 927851487487967304)) (node (node (lf 126455045701766) (lf 1144016568389992506) (lf 126455045701766) (lf 126455045701766)) (lf 1630359) (lf 3391773) (lf 9297996761853464100880)) (node (node (lf 102266595197074) (lf 1153035863346249742) (lf 102266595197074) (lf 102266595197074)) (lf 1892581) (lf 3285391) (lf 1135039055815114776)))) (node (node (node (node (lf 1138823) (lf 138546786926620) (lf 1138823) (lf 1138823)) (node (lf 4228341803) (lf 140749300826160) (lf 4228341803) (lf 4228341803)) (lf 1876165) (lf 107212047581200)) (node (node (lf 9961376916589078724614) (lf 954849988864278558) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 8486430125394151096454) (lf 1974385) (lf 107214866432040)) (node (node (lf 3959676955) (lf 900822184887795764) (lf 3959676955) (lf 3959676955)) (lf 62128917192721) (lf 14093884494345342271550) (lf 1135039060579942512)) (node (node (lf 11611234445) (lf 104464342736958) (lf 11611234445) (lf 11611234445)) (lf 1810635) (lf 3309867) (lf 954849988058529816))) (node (node (node (lf 11074084997) (lf 6442876956) (lf 11074084997) (lf 11074084997)) (lf 173731159113756) (lf 62129454243913) (lf 13086670872)) (node (node (lf 44531361882121) (lf 102258474139688) (lf 44531361882121) (lf 44531361882121)) (lf 99740291179273090748661770) (lf 68727329169461) (lf 112163272884276)) (node (node (lf 8191210140627843104918) (lf 1144030862041055284) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 696403) (lf 17249050865) (lf 1134986279256293392)) (node (node (lf 12819193999) (lf 7674593206973476683784) (lf 12819193999) (lf 12819193999)) (lf 8389369941) (lf 3178821) (lf 3624304664))) (node (node (node (lf 1122313) (lf 954875276826345500) (lf 1122313) (lf 1122313)) (lf 17114325151) (lf 16980517099) (lf 13087637532)) (node (node (lf 10134659219) (lf 116559775957046) (lf 10134659219) (lf 10134659219)) (lf 13758931085) (lf 2023655) (lf 131948912074806)) (node (node (lf 10773348927599102173218) (lf 1135023662652096566) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 974937) (lf 3457297) (lf 918813493921480720)) (node (node (lf 1450129) (lf 1153002877862707212) (lf 1450129) (lf 1450129)) (lf 12986944728738600517712) (lf 3391835) (lf 954865381221548056))) (node (node (node (lf 1155085) (lf 900814494077878302) (lf 1155085) (lf 1155085)) (lf 97926681115941660810297348) (lf 1135039062795190444) (lf 139651063988252)) (node (node (lf 1237015) (lf 954876382243618894) (lf 1237015) (lf 1237015)) (lf 8781650092016033906830) (lf 17114833147) (lf 1144024269602144328)) (node (node (lf 26940786663433) (lf 9298086866831360507980) (lf 26940786663433) (lf 26940786663433)) (lf 5973385289) (lf 3440927) (lf 86863432089624)) (node (node (lf 1089973376418857106) (lf 140748226986004) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1925351) (lf 3228021) (lf 86864908501020))))) (node (node (node (node (node (lf 548869) (lf 1080950779503951900) (lf 548869) (lf 548869)) (node (lf 3557072917) (lf 7010564470111323176980) (lf 3557072917) (lf 3557072917)) (lf 1990851) (lf 3219847)) (node (node (lf 112709673787525) (lf 837756396002246686) (lf 112709673787525) (lf 112709673787525)) (lf 117111478853765) (lf 16175194347) (lf 107212987351070)) (node (node (lf 3691241495) (lf 138550008840288) (lf 3691241495) (lf 3691241495)) (lf 53331750412361) (lf 17114816747) (lf 1144026468625399884)) (node (node (lf 57727112224777) (lf 9298239990318203011150) (lf 57727112224777) (lf 57727112224777)) (lf 14564368585) (lf 3195173) (lf 102258473926680))) (node (node (node (lf 1597579) (lf 109962706092060) (lf 1597579) (lf 1597579)) (node (lf 1126004372998078634) (lf 140753461575790) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1892455) (lf 107212047826960)) (node (node (lf 10671497359) (lf 102266124582952) (lf 10671497359) (lf 10671497359)) (lf 99135164195684672269221896) (lf 17248952497) (lf 11544059956)) (node (node (lf 12550627467) (lf 1135009369000722484) (lf 12550627467) (lf 12550627467)) (lf 114912858284177) (lf 9445881521099733975230) (lf 79168327057424)) (node (node (lf 12819243179) (lf 6493920521460625080328) (lf 12819243179) (lf 12819243179)) (lf 2056403) (lf 3277107) (lf 11543150616))) (node (node (node (lf 11074183301) (lf 113254932594716) (lf 11074183301) (lf 11074183301)) (lf 69823216672799) (lf 15638241481) (lf 116559171977240)) (node (node (lf 97317584773261) (lf 1144016568389681192) (lf 97317584773261) (lf 97317584773261)) (lf 42336231399437) (lf 16443662549) (lf 138549404860468)) (node (node (lf 10805821584) (lf 1144052852273938484) (lf 10805821584) (lf 10805821584)) (lf 1728659) (lf 3252619) (lf 94567664091152)) (node (node (lf 16040583311) (lf 8560081958509419560968) (lf 16040583311) (lf 16040583311)) (lf 16980353237) (lf 3342667) (lf 116553870114840))) (node (node (node (lf 40134926082057) (lf 116554675683356) (lf 40134926082057) (lf 40134926082057)) (lf 140750240481440) (lf 16175112397) (lf 102265520603164)) (node (node (lf 29139004497941) (lf 954865387127341114) (lf 29139004497941) (lf 29139004497941)) (lf 61028197556295) (lf 17249001705) (lf 918841538850160698)) (node (node (lf 1026915284114751620) (lf 1135039055815114806) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 581655) (lf 3277077) (lf 1134986279256490000)) (node (node (lf 16174686353) (lf 7674728317161321299980) (lf 16174686353) (lf 16174686353)) (lf 876645) (lf 3440993) (lf 954875276826345496)))) (node (node (node (node (lf 548883) (lf 3489988636) (lf 548883) (lf 548883)) (node (lf 34638307680295) (lf 8781587009179482718228) (lf 34638307680295) (lf 34638307680295)) (lf 7852564549) (lf 3383707)) (node (node (lf 918828891648401546) (lf 1144001175226843166) (lf 918828891648401546) (lf 918828891648401546)) (lf 8412670172895966150788) (lf 140203907735759) (lf 954870333990141982)) (node (node (lf 1261021641035644936) (lf 102258474139700) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 62127843434513) (lf 2072701) (lf 1135020368882270286)) (node (node (lf 1342130965958639626) (lf 1135039055815114848) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1007709) (lf 3162407) (lf 6442680344))) (node (node (node (lf 1089541) (lf 11543511068) (lf 1089541) (lf 1089541)) (node (lf 3959857181) (lf 1153019372147982372) (lf 3959857181) (lf 3959857181)) (lf 16577798375) (lf 1135014318145765392)) (node (node (lf 13892837519) (lf 102258474123304) (lf 13892837519) (lf 13892837519)) (lf 7969930299079227113608) (lf 7852679219) (lf 112163273670732)) (node (node (lf 1302559) (lf 112156629106740) (lf 1302559) (lf 1302559)) (lf 132505178579089) (lf 17249067261) (lf 711647907975233552)) (node (node (lf 11879637135) (lf 936836692550746120) (lf 11879637135) (lf 11879637135)) (lf 2056347) (lf 3522871) (lf 112161729380376))) (node (node (node (lf 1006706695) (lf 138546787041308) (lf 1006706695) (lf 1006706695)) (lf 17114325179) (lf 7449960491) (lf 138549404860440)) (node (node (lf 7674638256168252850312) (lf 116559775957044) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12248998395249496195084) (lf 16443547861) (lf 109964249595958)) (node (node (lf 1351843) (lf 1135009369000722486) (lf 1351843) (lf 1351843)) (lf 102762974726248130400632852) (lf 3244301) (lf 927836090902626320)) (node (node (lf 1071961176731336846) (lf 7674701293364533772296) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 778319) (lf 3539279) (lf 139646432870424))) (node (node (node (lf 109960827576454) (lf 138546787385372) (lf 109960827576454) (lf 109960827576454)) (lf 1614019) (lf 16174915757) (lf 113262784528412)) (node (node (lf 83418980840616371454885892) (lf 109962706288712) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 100949364644900102929465358) (lf 17248887001) (lf 1135014320964337722)) (node (node (lf 10847144912192706764834) (lf 954865382027067450) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 2023635) (lf 3424537) (lf 1080943082922754064)) (node (node (lf 92487031319406406334308386) (lf 936836692953399310) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 942187) (lf 3539297) (lf 1135023662652096536)))) (node (node (node (node (lf 1204357) (lf 116553870016540) (lf 1204357) (lf 1204357)) (node (lf 11437512780695877238806) (lf 1098968479770247204) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 16443580645) (lf 3539327)) (node (node (lf 43431850270731) (lf 1134993975837900830) (lf 43431850270731) (lf 43431850270731)) (lf 15503794375) (lf 17114718439) (lf 1135014319085289502)) (node (node (lf 1261056275853246472) (lf 131948911968308) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 53331750395921) (lf 14093884496544902529118) (lf 1144030866671910996)) (node (node (lf 8633913990596238000266) (lf 936823495659749384) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 614427) (lf 3195179) (lf 94568603435032))) (node (node (node (lf 4630814725) (lf 3624304668) (lf 4630814725) (lf 4630814725)) (node (lf 173726729928732) (lf 7010564485504485965872) (lf 173726729928732) (lf 173726729928732)) (lf 16577781927) (lf 13086556184)) (node (node (lf 26939175854093) (lf 131948911951912) (lf 26939175854093) (lf 26939175854093)) (lf 5302231115) (lf 2007157) (lf 102265520603188)) (node (node (lf 10551960982613777367054) (lf 116554675683380) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1080978823360118928) (lf 17249067249) (lf 79168461307920)) (node (node (lf 16040468623) (lf 7674584199774221926408) (lf 16040468623) (lf 16040468623)) (lf 8389402717) (lf 3244351) (lf 131952938975256))) (node (node (node (lf 11208351879) (lf 1080966172666970140) (lf 11208351879) (lf 11208351879)) (lf 12819325087) (lf 16040943819) (lf 10939072540)) (node (node (lf 1812111379) (lf 139649520484404) (lf 1812111379) (lf 1812111379)) (lf 13758980237) (lf 8523800631) (lf 13087014966)) (node (node (lf 55528894308389) (lf 1080977167783411766) (lf 55528894308389) (lf 55528894308389)) (lf 9003002018649834406036) (lf 3326223) (lf 79168461504528)) (node (node (lf 1450157) (lf 8781587002582412951560) (lf 1450157) (lf 1450157)) (lf 2089183) (lf 3359063) (lf 138546787041304))) (node (node (node (lf 1812062219) (lf 837756396002148382) (lf 1812062219) (lf 1812062219)) (lf 46734412161093) (lf 1135039063198040236) (lf 131954482479132)) (node (node (lf 14228299922) (lf 954875282731991116) (lf 14228299922) (lf 14228299922)) (lf 8191291231262545068174) (lf 2056315) (lf 954873085252239432)) (node (node (lf 26940786663461) (lf 9298239979323086733370) (lf 26940786663461) (lf 26940786663461)) (lf 2023575) (lf 3440925) (lf 954842292282884112)) (node (node (lf 133053390676130) (lf 792721505279934484) (lf 133053390676130) (lf 133053390676130)) (lf 1925349) (lf 3375473) (lf 1144052852273938456)))) (node (node (node (node (lf 1204359) (lf 139646432772124) (lf 1204359) (lf 1204359)) (node (lf 3959840811) (lf 855781796473192498) (lf 3959840811) (lf 3959840811)) (lf 1876133) (lf 107212047613968)) (node (node (lf 9961593097067773902854) (lf 9298113863140357341214) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1646665) (lf 62129856913457) (lf 109964249595944)) (node (node (lf 10671579283) (lf 927843783054671924) (lf 10671579283) (lf 10671579283)) (lf 114912858317001) (lf 115457101795695841518534718) (lf 1144046259834699888)) (node (node (lf 11879686285) (lf 140751447679056) (lf 11879686285) (lf 11879686285)) (lf 2056413) (lf 3211569) (lf 1134993975837704216))) (node (node (node (lf 13221568645) (lf 131948911951900) (lf 13221568645) (lf 13221568645)) (lf 1564735) (lf 16175145191) (lf 107214866432024)) (node (node (lf 10035389073414974177288) (lf 6442893352) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 13893214411) (lf 13724936101522781798452) (lf 113262784528436)) (node (node (lf 8191210140627843104910) (lf 131948912312372) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 679955) (lf 2105585) (lf 1143993478645252112)) (node (node (lf 16040583339) (lf 8560036922513145774088) (lf 16040583339) (lf 16040583339)) (lf 6241820701) (lf 3227973) (lf 102258474123288))) (node (node (node (lf 13745036271621) (lf 1135019264605519900) (lf 13745036271621) (lf 13745036271621)) (lf 1564849) (lf 16175161549) (lf 10939170844)) (node (node (lf 12013707411) (lf 11543511094) (lf 12013707411) (lf 12013707411)) (lf 14832738445) (lf 17114783987) (lf 131954482479158)) (node (node (lf 10773348921001831055364) (lf 1144030862041055286) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 729111) (lf 3522833) (lf 927820693310439440)) (node (node (lf 1974449) (lf 140748226920460) (lf 1974449) (lf 1974449)) (lf 1585320401457348696) (lf 3539291) (lf 102261024309272))) (node (node (node (lf 42333143965709) (lf 954857689606422558) (lf 42333143965709) (lf 42333143965709)) (lf 97926681115943859833552900) (lf 1957999) (lf 94568940027934)) (node (node (lf 1677910035) (lf 116559776055380) (lf 1677910035) (lf 1677910035)) (lf 1712209) (lf 16980599027) (lf 927853686511222860)) (node (node (lf 57727649128487) (lf 954875277631717452) (lf 57727649128487) (lf 57727649128487)) (lf 5973385241) (lf 3473695) (lf 2684583960)) (node (node (lf 3557187621) (lf 6493992585651732906004) (lf 3557187621) (lf 3557187621)) (lf 1990887) (lf 3277173) (lf 86865042718748))))) (node (node (node (node (node (lf 90119) (lf 1134993975837704220) (lf 90119) (lf 90119)) (node (lf 7852171301) (lf 1153019371074240532) (lf 7852171301) (lf 7852171301)) (lf 1597603) (lf 3391869)) (node (node (lf 112711552868493) (lf 954849988058710046) (lf 112711552868493) (lf 112711552868493)) (lf 125908377247941) (lf 140203907735783) (lf 878304192522305566)) (node (node (lf 10671546515) (lf 139649520484448) (lf 10671546515) (lf 10671546515)) (lf 44535523123217) (lf 17114816699) (lf 954876383787122766)) (node (node (lf 57727649128457) (lf 1135023662652194900) (lf 57727649128457) (lf 57727649128457)) (lf 1777877) (lf 3227941) (lf 112155286536216))) (node (node (node (lf 1335443) (lf 112161729380380) (lf 1335443) (lf 1335443)) (node (lf 1126004372998078618) (lf 6494001601647080685604) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7449944167) (lf 878304191582781456)) (node (node (lf 113810124972175) (lf 11543511080) (lf 113810124972175) (lf 113810124972175)) (lf 128106595147973) (lf 9445818464106941382832) (lf 13087637556)) (node (node (lf 837756402512576650) (lf 1144016568389681204) (lf 837756402512576650) (lf 837756402512576650)) (lf 132505178595473) (lf 9445881521099197104318) (lf 837748699420622864)) (node (node (lf 11879669903) (lf 7674512142180183867400) (lf 11879669903) (lf 11879669903)) (lf 1728667) (lf 3359031) (lf 11543167000))) (node (node (node (lf 13221666949) (lf 116553870131228) (lf 13221666949) (lf 13221666949)) (lf 1432179320012849182) (lf 16175145161) (lf 116561319460888)) (node (node (lf 114909770817673) (lf 138546787385384) (lf 114909770817673) (lf 114909770817673)) (lf 44535388872717) (lf 139104664576213) (lf 138551552344116)) (node (node (lf 303139) (lf 954865381221548086) (lf 303139) (lf 303139)) (lf 1744981) (lf 3285391) (lf 94567664107536)) (node (node (lf 855780697633505422) (lf 1153018270757289992) (lf 855780697633505422) (lf 855780697633505422)) (lf 16980353229) (lf 3391821) (lf 6442876952))) (node (node (node (lf 110510650499205) (lf 1080980466318344220) (lf 110510650499205) (lf 110510650499205)) (lf 1597507) (lf 16175112365) (lf 107214866432028)) (node (node (lf 46731190542357) (lf 102266124894266) (lf 46731190542357) (lf 46731190542357)) (lf 61028197523471) (lf 2023657) (lf 954870335869190202)) (node (node (lf 125355399856260) (lf 1144046255204073526) (lf 125355399856260) (lf 125355399856260)) (lf 974871) (lf 3293461) (lf 1143993478645448720)) (node (node (lf 1466419) (lf 9002947933666353479692) (lf 1466419) (lf 1466419)) (lf 942181) (lf 3473761) (lf 1135020364117164056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3624206364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11437260579116744491030) (lf 1153035863748902932) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7852564517) (lf 3441023)) (node (node (lf 918828891447050372) (lf 837756396002263070) (lf 918828891447050372) (lf 918828891447050372)) (lf 1630279) (lf 17114734831) (lf 107212987695134)) (node (node (lf 10330573011789929414664) (lf 113254932594740) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 53331750395977) (lf 1711436586065756252) (lf 116561319559252)) (node (node (lf 10994736881380117200906) (lf 1144052852273938528) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 761883) (lf 3211559) (lf 131948911755288))) (node (node (node (lf 4630585349) (lf 131952938975260) (lf 4630585349) (lf 4630585349)) (node (lf 8389091381) (lf 1153052357497307172) (lf 8389091381) (lf 8389091381)) (lf 15638257863) (lf 1144021517400522768)) (node (node (lf 7600770206283894702214) (lf 113254932578344) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8560262138234951729288) (lf 16443662515) (lf 138551552737404)) (node (node (lf 10551960965571011592206) (lf 1135019264605519924) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 132505178546321) (lf 17249067261) (lf 79167521783824)) (node (node (lf 16040468647) (lf 140748226887688) (lf 16040468647) (lf 16040468647)) (lf 9224371956932425629850) (lf 3178813) (lf 113261241024536))) (node (node (node (lf 2617368583) (lf 139646432886812) (lf 2617368583) (lf 2617368583)) (lf 1564831) (lf 1958123) (lf 138551552344088)) (node (node (lf 7674638256168252833928) (lf 11543511092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12249052440094493458444) (lf 1135041812513980628) (lf 112163272884278)) (node (node (lf 1368227) (lf 1080973869248479286) (lf 1368227) (lf 1368227)) (lf 134704470204565) (lf 3260685) (lf 954857688666898448)) (node (node (lf 62125695639569) (lf 1153025967338799112) (lf 62125695639569) (lf 62125695639569)) (lf 1040479) (lf 3391829) (lf 102258474139672))) (node (node (node (lf 109960827576452) (lf 139646433230876) (lf 109960827576452) (lf 109960827576452)) (lf 1630403) (lf 16980418733) (lf 116559171977244)) (node (node (lf 83418980840616371656237060) (lf 1080973873275338824) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 100949364644900102929432590) (lf 2105577) (lf 1144021520219095098)) (node (node (lf 10847144904496058220550) (lf 1080966172667281466) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1728663) (lf 3473689) (lf 1134986279256506384)) (node (node (lf 92487031319405306755432466) (lf 1098966279539032078) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 942115) (lf 3228003) (lf 1144030862041055256)))) (node (node (node (node (lf 1335429) (lf 6442778652) (lf 1335429) (lf 1335429)) (node (lf 1531963) (lf 140748495519780) (lf 1531963) (lf 1531963)) (lf 15638241477) (lf 13086670883)) (node (node (lf 43431850270727) (lf 837756398552432670) (lf 43431850270727) (lf 43431850270727)) (lf 15503843527) (lf 17114718415) (lf 1144021518340046878)) (node (node (lf 2080612379) (lf 138546787041332) (lf 2080612379) (lf 2080612379)) (lf 62128917192777) (lf 14093884496544902398014) (lf 138551552344160)) (node (node (lf 11879686315) (lf 1004417075240370184) (lf 11879686315) (lf 11879686315)) (lf 1007643) (lf 3244331) (lf 86864908501016))) (node (node (node (lf 9463472261) (lf 102258474123292) (lf 9463472261) (lf 9463472261)) (node (lf 173731159162932) (lf 1153055656971763762) (lf 173731159162932) (lf 173731159162932)) (lf 15503777959) (lf 10939170840)) (node (node (lf 44531361898509) (lf 138546787024936) (lf 44531361898509) (lf 44531361898509)) (lf 7181295691) (lf 68727329415253) (lf 107214866432052)) (node (node (lf 86441664369572064459407374) (lf 1080980466318344244) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1080978823360086160) (lf 17249050865) (lf 837748699420655632)) (node (node (lf 12819194023) (lf 8560027915313891016712) (lf 12819194023) (lf 12819194023)) (lf 6510321693) (lf 3350935) (lf 138550008840216))) (node (node (node (lf 11208417415) (lf 1135009369000722460) (lf 11208417415) (lf 11208417415)) (lf 17114325179) (lf 16040943787) (lf 13086556188)) (node (node (lf 3422724115) (lf 102266124582966) (lf 3422724115) (lf 3422724115)) (lf 14027432133) (lf 2023667) (lf 131948911968291)) (node (node (lf 55528088969221) (lf 116554675683382) (lf 55528088969221) (lf 55528088969221)) (lf 9002984002601856041108) (lf 3375377) (lf 837748699420852240)) (node (node (lf 11879686289) (lf 9002947931467330224136) (lf 11879686289) (lf 11879686289)) (lf 1826975) (lf 3424599) (lf 900822184887795736))) (node (node (node (lf 2885804043) (lf 94568603615262) (lf 2885804043) (lf 2885804043)) (lf 46734143692805) (lf 1080992568731861164) (lf 138549404860444)) (node (node (lf 116558232961156) (lf 112161729544268) (lf 116558232961156) (lf 116558232961156)) (lf 8781650092566125297806) (lf 8523849851) (lf 109964249792584)) (node (node (lf 22542605918217) (lf 9372080998813587701818) (lf 22542605918217) (lf 22542605918217)) (lf 9076798002143725928598) (lf 3359007) (lf 1134986279256850448)) (node (node (lf 133052920774802) (lf 855771900063236116) (lf 133052920774802) (lf 133052920774802)) (lf 1990885) (lf 3482023) (lf 86864103194652)))) (node (node (node (node (lf 1597575) (lf 11543150620) (lf 1597575) (lf 1597575)) (node (lf 105015911276699) (lf 1098976176351641650) (lf 105015911276699) (lf 105015911276699)) (lf 16443547845) (lf 878288798419763216)) (node (node (lf 87420906365067) (lf 1134993975838244894) (lf 87420906365067) (lf 87420906365067)) (lf 44535120453701) (lf 1657386792662138960) (lf 116561319460904)) (node (node (lf 10671579275) (lf 954865381221548084) (lf 10671579275) (lf 10671579275)) (lf 132505178595533) (lf 141304358985975) (lf 1144052856904466556)) (node (node (lf 11611185293) (lf 7674476113383164837896) (lf 11611185293) (lf 11611185293)) (lf 1810587) (lf 3162419) (lf 11543052312))) (node (node (node (lf 10000375941) (lf 138546787024924) (lf 10000375941) (lf 10000375941)) (lf 34638576148511) (lf 132506789404873) (lf 109964249595928)) (node (node (lf 10035389090457605750792) (lf 131948911968296) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 13893197963) (lf 13724904574675183108148) (lf 116561319460916)) (node (node (lf 8191210140627843072142) (lf 138546787385396) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1745107) (lf 3162371) (lf 711647909451644944)) (node (node (lf 12819161231) (lf 1153012773199069192) (lf 12819161231) (lf 12819161231)) (lf 6241755165) (lf 3260741) (lf 109955995041816))) (node (node (node (lf 22541666230281) (lf 1144026463994478620) (lf 22541666230281) (lf 22541666230281)) (lf 1564833) (lf 16175161517) (lf 13086654492)) (node (node (lf 12013723795) (lf 131952938975286) (lf 12013723795) (lf 12013723795)) (lf 8117504253868195217548) (lf 17114783975) (lf 138551552344118)) (node (node (lf 88255274414891845003001860) (lf 131948912312374) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 680007) (lf 3391763) (lf 954842291477315600)) (node (node (lf 16174686353) (lf 6493992581253686394892) (lf 16174686353) (lf 16174686353)) (lf 1585320401457348688) (lf 3318163) (lf 1135009369000722456))) (node (node (node (lf 9887797105876965343236) (lf 94568603975710) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 117111747322053) (lf 69826572574827) (lf 107213927727134)) (node (node (lf 2080579607) (lf 1135023665873649748) (lf 2080579607) (lf 2080579607)) (lf 44535523156041) (lf 16980599019) (lf 954875284275494988)) (node (node (lf 57727112241161) (lf 9298113888429124780108) (lf 57727112241161) (lf 57727112241161)) (lf 6510288969) (lf 3490079) (lf 11542954008)) (node (node (lf 3557187605) (lf 1153011674492731412) (lf 3557187605) (lf 3557187605)) (lf 1892547) (lf 3252619) (lf 837756396002066460))))) (node (node (node (node (node (lf 155655) (lf 1144001175226662940) (lf 155655) (lf 155655)) (node (lf 7852171285) (lf 1153025968144105492) (lf 7852171285) (lf 7852171285)) (lf 8929278100447367282850) (lf 3416479)) (node (node (lf 774698310208405636) (lf 86867861471262) (lf 774698310208405636) (lf 774698310208405636)) (lf 8412634141899923931268) (lf 132507192058063) (lf 900827138461597726)) (node (node (lf 10671546503) (lf 1135039059036438640) (lf 10671546503) (lf 10671546503)) (lf 62128917192783) (lf 16846315707) (lf 113262784675918)) (node (node (lf 1342104577679573002) (lf 1144030862041153620) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 1777865) (lf 3260709) (lf 113254932381720))) (node (node (node (lf 1597587) (lf 113261241024540) (lf 1597587) (lf 1597587)) (node (lf 1126004372998013082) (lf 8560036937906308562980) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7986864231) (lf 918841536031588368)) (node (node (lf 10671480971) (lf 139649520484392) (lf 10671480971) (lf 10671480971)) (lf 128107668906181) (lf 1990771) (lf 13087637558)) (node (node (lf 1946329101) (lf 1135017065582231604) (lf 1946329101) (lf 1946329101)) (lf 132505178579145) (lf 9445881518900173848766) (lf 954842291477086224)) (node (node (lf 16040468651) (lf 8559955857719852957704) (lf 16040468651) (lf 16040468651)) (lf 2056395) (lf 3424567) (lf 102266124582936))) (node (node (node (lf 13221798021) (lf 6442893340) (lf 13221798021) (lf 13221798021)) (lf 1564859) (lf 1925227) (lf 13087014936)) (node (node (lf 6493974569610265067656) (lf 11543167028) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 51132458639373) (lf 16980549861) (lf 139651063988276)) (node (node (lf 319523) (lf 102261024309302) (lf 319523) (lf 319523)) (lf 64327135043605) (lf 3293443) (lf 900814493138354192)) (node (node (lf 1071961176731369638) (lf 7674647250169005228040) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 138553297895628) (lf 3359055) (lf 131948911951896))) (node (node (node (lf 79174032212100) (lf 1135023662652096540) (lf 79174032212100) (lf 79174032212100)) (lf 565315) (lf 16980517069) (lf 109964249595932)) (node (node (lf 46732801155093) (lf 1080966176693944378) (lf 46732801155093) (lf 46732801155093)) (lf 100949364644900102929465414) (lf 2105589) (lf 107214866743354)) (node (node (lf 1368103) (lf 7822338323837052616762) (lf 1368103) (lf 1368103)) (lf 103367511432038938879508502) (lf 3375385) (lf 837748699420868624)) (node (node (lf 32439284441139) (lf 720657313769357326) (lf 32439284441139) (lf 32439284441139)) (lf 827459) (lf 3490145) (lf 116554675683352)))) (node (node (node (node (lf 1106053) (lf 102258474024988) (lf 1106053) (lf 1106053)) (node (lf 11437512784544503578662) (lf 1153052356423565332) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6778560549) (lf 3473791)) (node (node (lf 918828891648401540) (lf 954849988058726430) (lf 918828891648401540) (lf 918828891648401540)) (lf 5302198343) (lf 16175194319) (lf 1080971123556745246)) (node (node (lf 1261056275853262868) (lf 116553870131252) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 44535388905489) (lf 1153060609606975708) (lf 1080980471888609364)) (node (node (lf 12550774955) (lf 936823494854443016) (lf 12550774955) (lf 12550774955)) (lf 679963) (lf 3260711) (lf 138546786828312))) (node (node (node (lf 2483134469) (lf 138550008840220) (lf 2483134469) (lf 2483134469)) (node (lf 8389091357) (lf 1153055656032239652) (lf 8389091357) (lf 8389091357)) (lf 15638257831) (lf 13086457880)) (node (node (lf 1187857) (lf 116553870114856) (lf 1187857) (lf 1187857)) (lf 8560262142083443769480) (lf 16577880243) (lf 139651064365182)) (node (node (lf 10551960982613777399830) (lf 954876376337989684) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1080978823360118984) (lf 17249067249) (lf 94567663894544)) (node (node (lf 12819243151) (lf 6125057697579801018376) (lf 12819243151) (lf 12819243151)) (lf 6510321749) (lf 3244349) (lf 116559775957016))) (node (node (node (lf 10134560903) (lf 954865381221548060) (lf 10134560903) (lf 10134560903)) (lf 2089151) (lf 1925291) (lf 139651063988248)) (node (node (lf 1204243) (lf 131952938975284) (lf 1204243) (lf 1204243)) (lf 12249052440094493409292) (lf 8523800691) (lf 113262784528438)) (node (node (lf 1400995) (lf 954875276826345526) (lf 1400995) (lf 1400995)) (lf 9003002018649834406084) (lf 3293453) (lf 94567664451600)) (node (node (lf 167129056083984) (lf 7674728314962298044424) (lf 167129056083984) (lf 167129056083984)) (lf 778271) (lf 3424597) (lf 116553870131224))) (node (node (node (lf 1006739467) (lf 1135039055815114780) (lf 1006739467) (lf 1006739467)) (lf 1663171) (lf 16980222125) (lf 116561319460892)) (node (node (lf 10000416900) (lf 1135017068803883080) (lf 10000416900) (lf 10000416900)) (lf 131405532717199) (lf 1908953) (lf 918844288233209928)) (node (node (lf 10847144912192639614982) (lf 1135009369001033786) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 2023623) (lf 3522841) (lf 837748701971038224)) (node (node (lf 133603213598867) (lf 140748226936846) (lf 133603213598867) (lf 133603213598867)) (lf 106994141370981130044981282) (lf 3309923) (lf 138546787385368)))) (node (node (node (node (lf 1597573) (lf 131948911853596) (lf 1597573) (lf 1597573)) (node (lf 4228341811) (lf 140748629737510) (lf 4228341811) (lf 4228341811)) (lf 2007269) (lf 107214866432035)) (node (node (lf 43432789811215) (lf 9297996769550045495326) (lf 43432789811215) (lf 43432789811215)) (lf 13893165191) (lf 9372026984762366017742) (lf 13086654504)) (node (node (lf 3959660571) (lf 139646432886836) (lf 3959660571) (lf 3959660571)) (lf 53331750363153) (lf 14093884496544365527102) (lf 139651063988320)) (node (node (lf 11611234469) (lf 122606285127700) (lf 11611234469) (lf 11611234469)) (lf 104576584825608356753915930) (lf 3260715) (lf 837756396002066456))) (node (node (node (lf 10000343173) (lf 116553870114844) (lf 10000343173) (lf 10000343173)) (node (lf 1423205655862738972) (lf 1153052360450097232) (lf 1423205655862738972) (lf 1423205655862738972)) (lf 1908841) (lf 13086654488)) (node (node (lf 44531361898505) (lf 139646432870440) (lf 44531361898505) (lf 44531361898505)) (lf 5302214667) (lf 68727329300565) (lf 109964249595956)) (node (node (lf 8191075032088930599054) (lf 1135023662652096564) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1080978823225868432) (lf 2105597) (lf 954842291477118992)) (node (node (lf 16040419495) (lf 6494001586253917896712) (lf 16040419495) (lf 16040419495)) (lf 6241820749) (lf 3547567) (lf 139649520484376))) (node (node (node (lf 13356032135) (lf 1144016568389681180) (lf 13356032135) (lf 13356032135)) (lf 140200551866527) (lf 15772246187) (lf 11544059932)) (node (node (lf 82814444134824463330082835) (lf 112161729380406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 14832738501) (lf 2089207) (lf 131952334995510)) (node (node (lf 10773132748219717271556) (lf 1080980466318344246) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 729159) (lf 3440913) (lf 900799095143563280)) (node (node (lf 16174686381) (lf 1153035862943596552) (lf 16174686381) (lf 16174686381)) (lf 12986944728738600517712) (lf 3359067) (lf 918836583665713176))) (node (node (node (lf 13624270987) (lf 94568603631646) (lf 13624270987) (lf 13624270987)) (lf 97926681079912863791333380) (lf 1135039063197843628) (lf 138551552344092)) (node (node (lf 14228299908) (lf 1144026467081896012) (lf 14228299908) (lf 14228299908)) (lf 8781650092566125265038) (lf 8523833403) (lf 1135017070347386952)) (node (node (lf 57727112241189) (lf 1135017065582428232) (lf 57727112241189) (lf 57727112241189)) (lf 6510288981) (lf 3408159) (lf 9372080975723843518480)) (node (node (lf 1089973376418857106) (lf 1071944682177413140) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1876163) (lf 3506545) (lf 94568603435036)))) (node (node (node (node (lf 1204363) (lf 11543167004) (lf 1204363) (lf 1204363)) (node (lf 102816351084699) (lf 140750240350270) (lf 102816351084699) (lf 102816351084699)) (lf 16443547813) (lf 89619861766160)) (node (node (lf 87420906365063) (lf 11543150632) (lf 87420906365063) (lf 87420906365063)) (lf 40136939708425) (lf 13577312605488242360368) (lf 13087014952)) (node (node (lf 12550660251) (lf 102261024309300) (lf 12550660251) (lf 12550660251)) (lf 114912858316945) (lf 140204578824383) (lf 79166716444688)) (node (node (lf 792728653582860428) (lf 7674485120582419595272) (lf 792728653582860428) (lf 792728653582860428)) (lf 2056415) (lf 3195187) (lf 3489988632))) (node (node (node (lf 11074117765) (lf 139646432870428) (lf 11074117765) (lf 11074117765)) (lf 69823216705591) (lf 15638257865) (lf 112163272884248)) (node (node (lf 10035389090457605734408) (lf 138546787041320) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 8634004080183119200394) (lf 112434676543674628493180980) (lf 13087014964)) (node (node (lf 8191210140077751713934) (lf 139646433230900) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1728707) (lf 3187075) (lf 9297870661063897497616)) (node (node (lf 16040583335) (lf 7674611221371986198536) (lf 16040583335) (lf 16040583335)) (lf 8389369885) (lf 3293509) (lf 112155286732824))) (node (node (node (lf 40133852274697) (lf 1135020364117164060) (lf 40133852274697) (lf 40133852274697)) (lf 1450145) (lf 16980467885) (lf 10939187228)) (node (node (lf 12013756563) (lf 138550008840246) (lf 12013756563) (lf 12013756563)) (lf 44535523139655) (lf 17249001717) (lf 139651063988278)) (node (node (lf 10773348927598900822020) (lf 138546787385398) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 679959) (lf 3178773) (lf 79171280076816)) (node (node (lf 11879686289) (lf 8560027917512914272268) (lf 11879686289) (lf 11879686289)) (lf 1585320401457315920) (lf 3375457) (lf 1144016568389681176))) (node (node (node (lf 9887797112474035109892) (lf 1144008873956327454) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 112713432342661) (lf 69826572574799) (lf 107212987334686)) (node (node (lf 1677910023) (lf 1144030865128407124) (lf 1677910023) (lf 1677910023)) (lf 53331750412365) (lf 16980598971) (lf 1080976073842098252)) (node (node (lf 26940786647049) (lf 9371900864724097204300) (lf 26940786647049) (lf 26940786647049)) (lf 6510288921) (lf 3522847) (lf 3489890328)) (node (node (lf 7852171315) (lf 6567833605142233874452) (lf 7852171315) (lf 7852171315)) (lf 1990891) (lf 3449251) (lf 954849988058529820))))))
set_option maxRecDepth 524288 in
private def p16011 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xae01f89b3006203444ea840d039e08540ae8145018601fc091821f043a26fc4e580df0056057c2c086010b2208640e88186805700fc4d9802b006600bc4e7899d05b2066c04640d182a229b2061c031010f054425881f480ff00c40ae803f136626444ca80c30582034404389cf133a103c019814700fe00fc4d98033081e099c018814501be03ac0af83450b1209ec2ee85be80ff00fc4d9814500fe152c2fe858501be057a0a3c07100de26fc0d2899e81d7049c07989a48187073c10a815d01d606540cd8227137e267406181ee81bf054401f89b3040a051c0fa40c3807e26cc01785950bfa161406f80c281d7056c227803102ba054453380eb08e907be01f89b3028a06c40b5818881bf00fc4d98409028a037a0adc15d039e096c11340eb87ea07d206fc15f02b60b1c0fb408785a60b6c1d64031807e26cc06d89a50062073c0f780df019e009c009801f042a05740a28991132a26d4043820913aa105c119850b09fe08dc2d785fd0b0a15840af80eb081e0d141454233807e26cc0188145099a13a41a289d101d610242b2815f0bba1622104c03f136600c40a2840d02be16142fe85af0465021e09389ab010e26720fbc1771371074603a89d30366267a0e7c15d007e26cc0a881f3095a27540f880db134a08240e740c389da2742043c0c30336021a0e7c4a707fe0fd401f89b3028a1034018815f0b0e17c42fd85850bfa152c25d84bd0a160d1c4eb89cf094611c423982c105b2065423c899c82bb270401f89b302ba05cc4dc815103022744217817100aa015c00d8991132a07d425781c189de0dd20aec15d038227040ae8151132226540db89d303a2126c4e884e313ad07064df81cf0b0218042c881f700ea267c0e081bd13a6272c10cc44b147507460e7858314e607420fbc03f136605140c584470896086453a89d282bb05743008581039f00fc4d9819913aa0544256803f136605140698157147226d2069c417007e26cc0158033006200bc4e789a5133a09ac1a680d283330514206820502b105264e98429089605220aec9b9138205440ae81f103ea0fd41ff84ad13aa00fc4d9840d042a05140cc89bf040a05642c185850c0617f42cd85af03a208d424c850b031e11ca0ccc5910b1606240c383e9000a05b20aec591137227040a8803f1366051400f8013004e033c06f80db134a00c411c81cf03e60fd41ff84b1095a2754206820902ba161c2f8856303ee064c01f89b3041200c44c889950332267409380eb068a0d1c145c9cf01a20a2a0fbc03f136605142c889bf029206240c5842900ea274c0fb899e839f085401f89b3134a00c40a28189137e26d40ab85830b0a180c2fe859b0b5e073c11980af024e26740c78086847300fc4d980db134a00c4009801f0b22162c4dc89c1028a0f8c1f4816d000a01344cf8239042a111c4df89b502ba160c2c286030bfa166c2d781cf046602bc093899d0332021a223c145030d08e606d89a5003e27040a881f307ea12b44ea803f1366082401f89b3006205141f1815d0b0a17f42d7854b0b06180c2cd8447047226fc22589d303ee061a11cc03f136600c40c98199133a049c11c807f03a2142c160849908e113b627689d6897f13a44ea44a1807e07ec4d942d7858e057a168c05702e10b1e0a6803f136626d40fd8205138e27542568a3884f3091c11041498292162c2c8816d000a062a0fbc2190386272a0dcc3c50a1d06764e9849b03a105ae22589d282c314f40064147895a2752076c14702d605b4105804d139606e44cf40d385b20a2a068c2d705a20eb201fc41b14d6275429f8013005600fc4ce8047139e010c4d280d113ae142c0938a6f0296034c25384ab138e07dc0b08215032e08cc25089be81a729ac4ea853f005600fc4ce8047139e010c4d28347024e29bc0a58161032e26fc0a480d3138e035410d80eb03da157c300859c81a714fc0098197137e052c0f88215033903460938a6f1326263c11c83470816099c2d785430ac216ec2fc80eb01da09e413d84bf01a2034c1c082c7058612a41cb85db022215162a4856e8a7f052c20d816489d706f44cf44e3885e05c402a805709d6138c1ba44a180e205242d685b10a7e15142c8854d031601fc223844b0582274c250847094ef17c42fd4a75837e272a539c6030b3529a60a58160833b06744ce8043134a05245378a6894e3052c20d819702c129be0a5841b02ca004c02189a5040e07f44ea89c714db12b40fa44218296011c210816494d7139c4eb4a69824e01c4119818714ca16b2533c4a313ad2996300859094c7113c23a459f8b1a180c2cf4a618296106c0b04479937e01c4093807e88ef150c2f683ee87e711dc1f9847894bf182c2ba49b59366080c4d242a782f605cc4da42a5854e0a941ba4a5d8a12141c2034453823a00a220ec26b069a1074145445188a611441d64a5b8bc2296630385cc8ae717fc2b94a57876a04a41ec8a558ae2181c2f04a5385660b2218dc3d105220aec18d82f294a313fc527c18f044d293614882f6949714142924a498aea182c2b34a478a2a115e2be85e90c21088e22b83ac8443088c1d5822088db041408d813e88bf117c2368406948b047c09c4a4383ce0842520c3c906ee0ebc1ed4a3f820604ba51ec3c906320dfc1ef43d786fe0f5a51dc1490432062251cc0db03e9) (q (ReplayFast.packedGroup 6 0xf4417c441d87a614a2208c3d30a41103e1e9852483f305440fc41f582a207d20f8c15103e107ce0a881f2881b054451c413d87aa04f209bc3d5026d04e61ea813882770f5409d440987a6148a1f5c3d30a4d085e27c821687d30f54236413f87aa04fa1f3c29306e90f96096839305d10f8e08083d786fe0f24088819507ad05ae07e816a87c3111427843db8202015a10dc3c90435027e08a81888067135c29783d30a0a00ca047c3c9011d027604e809f00510d4e1e483da869f0f3c07e812e837713240dd434d89fa13ec20343498bfe17020eec195021500be2228535065a0774252846108b21224203802f09aa13c2157c48f055d0b6e30583cd0c12145216bc60b0c120b4e27b83cd047e134c28a42d1876a13dc08b8241009b01341ad835903d90b1e03c82cc855f0f540558a4c85170ce41a441ef877a07ba0dbc1b7021e23ec13ec0e103570e140d5427b801a17742a3425b876a04540d3c3cf034d095607e810e8473017408842378e8a01ec46b4235879e090c51f42338b6e156a10fc18d0aad044e30585c68217044c1ad810a83570cf40d54157867a055a004c33d0011087626c843b09e1086e080819a843313fc12a821787a614ac26b8522835713240d5420986f606da100c24103db0f340f641f7877a01ec2b58573025107be03d8128836b0f241d984f5036907b6523812e837f0f4c29681be83d70e6c1ce822483d3182c2d241d18c16174c1b341cf872a02ca0e1c5f50b91070603d82cc837f13e429141bd80be04420ddc3c30a1d06de072810e83130f3c1218188836b145406a83da8367017c00041b1864a0bda0d7c4f50165062627a8189147d06b61be831707b106ae1e18352811f0ed404741a988f607220d3c08f01fa17ac09781a58b6e15fa0aec15d1011068e1028a2a834315e40cec21102bf17fc2d3415d82ba1e74450810102be229c1e688a503370ed41bf808f0333043c0cac5e3031b17fc2b5418b8972015a0c4c4570165061e27f850e82df0f541298a4482db040411e816a81d703ac2ba416b86fe0f2408c8147025d057e0af880882d3140c280840682bf00fc451822b113d057644f80e30f39056e19e83c106a5056619e835282af09f41a74155867a0d3a0a9c5e90bcd052606d81f0828f2924087406d87a60964246852680d701ac007806c828b12442498406824714bc26b83d30982131c27c852101db12042428406809b0f3402640eb8c16177a026c3db0bbe182c2ba86090099015e1bd833900ad037e2db85aa81ab177c069c60b0c11033e08f83d5148a089408281f48187139c13140b3879a134c1218514811f0dfc1ed408d85220aba03fc6070c0901d62ff85ce80e30ce41bb834b14b6290202bc34b021e17343038568809b04bc1b28514807f141426b83d30a6200ce125852280630cf42658451080d00be26084c7080d00ae2f4857c8017181c2b84009878209f41a84007886a10cc1ba4003829a10d416840018016000c4e0802b138e00fc4d98145005e00044dc84ed13a2060403f85810b06180430185910b3a166c01881ed0012111c0034031805e000c4e0803f136613b44e8818100fe160c301859b0b0218042c880011372002c0a283eb0312001e4df81b70339000600189c1007e26cc0b9802b138e00044e5820b0016051403f85810c02162c2ce8169000e07a2017c02b0942271a005c001139600ac10b89c6800b104423a40038002272c01589c7042e00ac4e38a6b13aa12ac01f89b3081a08040a28991132a00bc4df8003137205340d681ab000a274c4cf8075031a16542fe85a10bda07b400583ef084610940b889d100ae015427281c0800700bc4df802b138e29ac4ea84ab007e26cc10080011396051410581eb0b4617c42c785970062267c0d989d3089610a4001403180ea0134018818c805f00ac4e38a6b13aa12ac01f89b3040200044e58145034a06840d3899f1372274c105804d085207ac2cf816e800b06840d6816b137d000e0b78005031900060018001137d000e017803f1366068c0da89c102e626e2000c02f007e26cc0a280010bfa165401989c102e626e40df81bd01850006017802b138e00fc4d985850bda01c400081a9036226e44e98177089610a44e884bf028a0804255800302bd000603885a10b0a00bc01f89b3138205cc4dc802b138e00fc4d98145011e275410084ab02be0004046408f807e26cc0a280d305ad01c62d08541005e00ac4e3803f136605141f2815300e2269406a808d843607b2038c03f136610344ea840f139e00bc0aa83e707c60514022834d083a0b0416c899d00e2062c2cc85dd0a9e01f404689c1035206bc4dc899f009a003406780f4811b00bc01f89b302e602cc27589b8805f00ac4e3803f1366051401789b9036a06fc0de89bf13a6267c04685950bfa1614047402f8056271c01f89b303f6037c4df803f136601fc0178581133e18040e181488007000c1f740df8056271c0dd89d3085203b42c586010b0200ac4e3803f1366023e0fd807e806706c40b5803f136605140d780328117022c008808e806700cc4cf40c393a6267c046c44b006501fe01f89b3028a01fa017c04d028a02340b683e107d205640178032811b05142c5858d0c02180c2c0859302b20f8c019407f8332055c06989d4806701d40c5403187d205ba017ca650b01) (ReplayFast.packedGroup 6 0x178452c822f0a36232401f88d2846f241401f83e2836f0b7c0db81c191f61ebc46c8101119606fe071819a836f070416f856b077606fc0a082370f62236c0728101036e12cc02b41b791b6040407284af120a12642cc88e505a618340c681b68b331d3c29b84ff023e09240c38599044a0f141fa88f5011601ec20689d8846f0eec52085e114b208dc1a580e501d21e8a11bca410bbe034c2578537093212cc11b87a50e421edc16987a7030e16641e2841b0f56022c03d89e1040a1e8a11bca410bc2111c0058537077603942ce87450632166c0948237078a061c46a822b118d166e1c9811711aa061c1e28237059a235a2ccc4ff023e09240c38227078a298a0dfc143037e1ec443e88db039f039407e8115028e14b411a88e5007e24120dfc0af037e1e4c072859a837f29042ef857101a6297c3d281cf037e135c3db458581fa066a1cbc0ab05f107061cb82df0b0a21ec0a088fb0e9a1ebc04785e1088e177c06988fd11b2166418c83bf007e047c12488ff09ea134c22c847b08fe23e4055813f06e20be415882bb038223ca2c2c39705be167c3d887b50f26050439087a51482178422385df01a60eec2c28319007e047c12487b709ea134c22c847b08fe1eb4055813f06e20be415882bb03821eaa2cfc56b05be167c48185a3846223322cfc0e50b3e168610d88de8b3f023c2f08a590a36231c2cec0e50435166e2b7819a872f0b7c1cb88fd0462232a2ccc22f11c50e5e16f856b072e165e3da82310f45161611787a68ae303f4072819a872f03f40728571007e16141cb819b11b5161607e80e5033624122b8c0fd01ca15c4087856714be14b40cd88e48ae3237c11788d48acb295404743e3920608bc4724397822a0624121825b12050b8627e82ec85bf0f8c2b2882d105620a43be856b103e160c41882df0ae20404233881d104a039c189810f032a163a16fc4d302020f241d7833905c2208408c823d0a5a15e452f802b034a177c308858f05f613dc1b3839708ae0a3416f82b108f60bc441342e182020f2419c8539007e20c4269858504860e6440e80e7021e159c0c68a5f03a2178c099828d0b1e024417082fb05e6209a2cac4510bbd164e13783ac8b2312341f540bd8bd608cc05e458f875e0f622c6c48b05e103ae0758a408b0b0dec0c3881d096616122c5c24f092a0faa2c4c373027d161e01f8820849708f408c85df14be10ca0dfc1cf0f6e06fc11d824b086604643d3458581fa039c08780570ace0e3452f823487c70f8c2b2404d8232090427b804c87c7160c41588290efa29042ef83af0b0a0c641f1815c8b0b034c52f8571103e073c418458384ba085a2c0c24f081114a604b852905d50f8e02e83e3103d15fe1c982cc8afb06441134575812e02ea2b9c097025915962b585648ae31cbc0a087f68adf040407e8745028221da2b5c56b0f5e0dfc47d456b86f60ddc3d845658efa20a4417882b1482178440e8a590a35158e02e83af06320f5a2b0c05d07c5157e02e83b307c50a1e20c82868abb045411a455b822a04ba14cc29906e915062a0812c8ab329541a945578486287a2a7c505083915360a983dc898f0a3c24d40a9875e0ddc1868273098d029e05380a90051152607583d88a8f135c208454580f6278a25ec4d30979150e0e185e48a830d8c174453d85fe126a296c23d023210ca294c3930259149e069811309ea11fc22c836105d914961b782f8859301ec164452380820a1a290c4b10819146e1dc80e709720d2a28cc4c902a9145e1c184cb0502055228ac01b01dd144e12c85038a0a102227ec1c30af513be27a845885930ef4005844702520e4c16444ed87221162228ca5f01a6073e0e7823485df047c09f40b3848613b405942a3870a06ac26480e102aa0434138836305450afe22882ef057d0d3610e834d0a1d13b6308802b026513ae07e81150259139e1da8353022a13962ef8a5f0259138e06a8352898f0a2c52c85e107b112fe0828028897b13d423944af84b2085a253c4f7047a07b2251c39305d112161ec8a5b06950fbe1de80e5090909ee13d83ee88ab11540c944a1822206342f183de89370acc1734491876a10a2242c273051617442a282088903111414882a888f30654047403b806e00ec1a84285850a0552018c4c300610f961e583e4805f0e1c017419b8792066a1e7c3c914ad01c61d7807083630f440d841ad879206b2153c179054d04c61e7813087bf0f241ef427784ce09da174c3cb05d10d2e19c834a87bb0f241ee4473879a145209ac3cf026904b61e7812c82670f3c099446d879a145a22cc3cd0a25115e1e6851a85db0f2c17642e787960b9a175c3cb05d500362fe800c889717d42ac43678bfe0d9a21ac6070869035e30380d6888f181c2e2443b8c1610ea15cc5b505710586300816087df17bc1f743978bb60e5a21dc5d7072d10d62ec839686cf17541b342b98b860ae206bc55d01ad00362a0800c840313dc08c82008867040c097c3cf025d10a61bf83d987920f6206ec4ad01ba07d20abc3830782055a212c3cd0a310abe19082ae829305440a4442387a6292a0b2c14b02c90a26135828882c7052c0b14171829a05c21a8c33d06a10d5619e8354857f09bc15f428784d60a1a179c3d105e50a6613682988327053c0c942f587a20bd2178c3d105e10bde1e882f685f3))) (q (q (ReplayFast.packedGroup 6 0x294a1ffca5d07590fd618082e8828f03f40a3843303fa0682003c00702e1010e0218164859f0fd41ff414b8296053c0cf42cb85960e2416746078c0e090411e89608c0f25c412189468c0b025c174421f843e02ea301c75f039a22c22e6c2ff0b99180620f81648bff063c0e44591831e071a207c40f0b21117622e84068bfb14cc12785908bf7076c13145f9832a16ea2fac26d067e0dd21dbc339076e10d22f8c66d0cde00a22f7c6610cbe00a22f6c6810d0600a228dc6910d2600a2242c253052d06a604881a8858b0edc162433b876a165202bc4b900ad00be080802e8167040c0594037806e019a15cc3af0909035e19d80d684d309a415c44db86f6146a1c8c47f072211b2207c4dd09b605a4076840e857f0c0c14782e680ef0eb403b82be8bd3047c1ea84ff078a0eb228cc11f026d11ce1598518854f093c10b417789ee13d4375417582ee05d41538a2702fe26ea097c24108e60d9409745e780ba0f5a2f2c2fb0b32119c186c5e505fe0c3437845e58df60c0c37745dd87620bfc1598237041d05d60bb89c3145205d4518459984d609b42cc45db870a0d422ecc0e701c619ba2a3c52f0a8d122604780d581aa0b4a1c5c38b072a069a241c4890906101a2ebc3770b29175608c834e87430e841cf8a4e8b372114427823f10d1113615984f5032d10be22681c880a310bc02881708b1f04541da8128841f0ddc2c7420d841e0d94106457580ce121e12684868a330a3c18182e8890f05042cd444d889a11c2178c3850786146214ac487052a0bc223ac3010ae9113e1be830307b1106e1be83de832f0c1c23f818508b20d641b083d90a860b9a0c2c60f0c22070c0a982e706ae0f620c1c37d062a022a0bec44f0836065c23a417782ee06040bd8185135d05de0be818302ee26da0bec17d136112161bb84848ba701ec05f45af81d216ba0bec17d1449174617585cf87120f622e6c3b107b117261d8831107b1171e485822f1229171611786c48b87010c02383508b2b16541a94237846e17821c8c39105cd170609e83a906e20be22dfc1550b7e056206dc15902aa036c2dfc04501dd14861cd839d044d0c3e117891e85ef01ec18780ba80830bdc17a8371075204fa004c383001100f601e804106a1027608d809c88a7089c2908220813b0274083c11b027a04ec08384528b770dfc1a945b787ea07ca2dac307011515ae0a0856a852f047c09d41b586d20dc415640eb81d610ca050c29701420bca09cc4d30369046e08d8105027116c625c807082df04140b745af86ee0eec189807b07b20f3c2f08393046d16b608081be8b570acc17545a784621e6a02bc0e700ad169611787c88b430e9c207459f820203f444044bf820e12fa2cdc0a30275165e072837b022a051a2c1c24704c515be08080fd0ff515ae12680a30279129e1288408890302ac09d418b81ce062a1ffc3ff08e90b8626984a6826b0b8409a446188f60ee612783ea80af0ee402b41478206051c21943e387c6043a216c0fd028e0d3a0cec4f703390b96172845687df10b4215837485530ebc1a54237888e0b320d1c23703fe068a11bc237145d0a7614e82a8879b134c045c08b07b10a760ff829c8643040408742a98552287216dc95905b6226a16fc9390486243a16dc24313110b16139828a83170ee40c542a983f6284a14ec205142108de0fd8a34839f091c52741c1831e067a0cec19d08e5037e06f8612836f134c0cec19d0c19066e18c83dc800b0b7c00281c0805f038c087400585be06dc0cd8005005e1eca045c2db0bbd00be2b587b10f4a160c3db802f096603ac2ae879302821c843d183bb01d20d2c52c85e107b20c4c23387aa805f160c3db83bb08ce1eac52085df0bc2297c00584470aba1e4c0a0872101160c4c03d82cf059a09cc1c982b30f5204a43d6834706422792002c19b04c215ac16f8237005e001207bc05d021503ce07b801301e500be01788db039e21f40a0874f09a6040407283bb04ba097c1048057119a05742b384b303d208ac233846111ca23d40458a69030e01ec1f781eb11d607941028445042627740bd89de805f03941dd815d005e050414e81010ade0174085818d0bc60f64189846711ad0a7607283bb041215a40c68a590bc60a2c1ec846704e20bec14e81ad06120c4c47488f1070e120214ec3bb041206342f183d90e920fbc17f8747055e1d2a017c0e507760ce40a180af0ade08242b38569031a002c52c85e305160f64233802f10ee235c08a82c5025100be52f83cd09a615740e8867b0cfa0a740178878800b08dc16f819b04c215ac0db8901000a23720c8c0ab063500162698101079a03941dd833904ba015c10488cf0966159c2b4818d03a229642f1822b051a0a2c1ec88e704e20bec14e84ff030e23b41ce83c5070e089c154819100090f8e0c685e3148108de0cd82370b06241211bc2df036e15ac0cd823701ca0eec12e821711c204041048569031a119c0058a590bc623dc14583d906260b143a881290282045443f42378b0624220cdc2df036e08dc2cb856b07c6066c46f8903079a134c08080e50776082419c85670ad206340e88a590bc60a3414583d904e20bec14e88ef0b330e1c22282a88337066c2d1418b8202062a0cdc0e50462066c08088c687c7241c11888ce846f0b7c2cb82df0ad608dc07285a11482) (ReplayFast.packedGroup 6 0x103411240b78922178c0c68348816b14140e7406b802225443e8884912ba12442f1818d0bbe297c3b5889101fa04542b9812d12a6024418d81bd129900463e8884912ba12442f0800b0ed601ec05a80b10fa221244ae83b506fe12442f08a590696255c008876b059200661c489628023224416087d10ed6253419b805f0022006401a800080331f44424876b129a017c160833700f601ac4ce40118ed6212416083370fa2257424885eb0466253402f82f70022024405883b506fe178452c834b12ae1b5c36d84bf04fa252412482ee80231dac3e8894d00be00640088069000102d62c780e3122502c642487d10ed612cc146889101fa045405a80b700be25344ae83b50922177c2f08a5f0016111c2b9812d12a60244058831b054604a44a8895701c20e0c1aa8271059502de42480b712a20ef405a828d11221f4407e83d712b902de1468891016a02e44ab87d101fa12cc0ab894d070202dc08680e1076d02de05a8849016e1f4205cc8490fa203f4072837b021a02de0c685e30922257205ac849051a224408a87d101fa12cc3b580b70172255c072837b021a159c2b48a5f001604b405a82a281731dac25982c2816f212408a87d101fa02e405b812d0aee002c151895705870fbc4ae42a387760394094428d851a0a8c3b5895d01560c72146c95d051a255c1fa895111ba11bc16143f590921f443b5828d12ae083c2f0844701ca0dec1dd849a851b0a8c04880ab05190fbe18b83130d050a363e8895d096621243b58953063a0fbc24885e3031a164c070828d12a2055c4a6834980be042a146c7d1109212442f582330bc2111c2ef811300f60acc1a483f508e602ec138828d129a01641c182aa8b271f44424831d0922178422385df0226254c25983b712a20d242398271129a0e0c1aa43b78966164a1a4c3bd00f61822161c9630972244a151c76b12ba0a8c30289570586252442487d1076a0dfc1ec85e3031a092417780f904110b0e42487d101ca0ed41bf83d90bc20f2416188dc854725743b5860510921f441da837f07b2178c0c6834909660edc4a4827d12a2055c4a6805f05461bc213ec8490fa20ed41bf83d90bc2002c08b822f03de09f44b146f1845e258a1dbc249076e0bba341c95102ae25321dbc95d01f21dac3028849076a0edc3e846058c0a0c5c4a645ff83a617fa164c84909fa0bc40d5895104e20384164460586260c7418d89508587296442482c30515048609080d0890b028c24245e783b2098a2bfc119034d0ede2f388bc84ff0ea41ce832904fe020c16e42c38016045c117812912c611bc257895112ca0b0c1db4043883e010a20ec259015610741d383ab05f20dc409f449b80f615fc1e741dd83ba0d4a215c0b102190fbe199815706690a960a8814f04510a2621583ef054a0e141444135851e0c1404b813486c3044c069849b06c211622fdc75d0e4e1da40808773037e1cda2fbc24d0bf517ce08f825314a116262c4841c8b97118c203454189ae0faa276c36900ab000c0b8805506e906f61c081bc8903093424041fd8226297c08a854083f707ec4fe81fd145507ee10181fb14090a4e14982ac89cb22c411588c0899b0ebc1d883b510b110d608a84e507b90e26424823112250d7618484a280ef01dc2c4404987060122175c11301a60baa1abc5db09990bb61d8831307b90b9e2f985f70226054c1ee83df07120d5c17342e386ba0b8c21a42eb85da0bac1b084ec826f0dc409b4529861214a42ef87210b9504c618486fb0386177c09844118a0a10421fdc013001e07d41fd81708ba30f0c26481868af7039421644438a62135c2c54169888610fc0b44131826604c41ad86828a53044c52f8528838715ec2e881c306ae0bb22e5c3dd07be0e242e544a387660f721c6c30906f3128c2ef838c850b132c1c2828485530ddc15442c586f20b12151c3c30545033e33080ce8bfb135c2fe45258a4a0faa16ac2d5094913f62648156840f0ecc1bf85e3031a178403f850d040e0952097c11901a6297c27b812e871b025c18486f107be0e341c48357026213f430245cb86b6172a390c38d07b9172e04b85cb05d51bee18484a288370c5c20d46f186120f7425185de8b9f039c15c43e58612025c1be81ad051e177c2e7811307c9151e24685468a7f14fc0cf46918bbe0f721a0c343068207d21c8c42506c20e422afc3090abd0e2e18c856083db0dfc07e824309a616541c5838d03d9164e1c2815a8a9b153430844a38226297c04b813302620d8c251444181fa04ca21ec441087a101a1ffc33f0b250f4618c83de863b0c641848952852b0cf41e882bb063a0a541ff44a1862e017c2504529812e14a41b182ec8b6711dc2d945cf8af6297c0e185df0b9e0ba21ffc46307fd1a0e1c683d88a830acc04b85408d0304b4294838d0226177c21445d18af6297c0e185df0ba1163615d831d0b1919ee192858c8ab30ed42ac858e876f13dc1db466f886e12721a5c0e50695009600a802501dd05ce50a8173142d17e62168255071a17e20eac28f0836177c089853c838307540e0466d907e039c434466182a2053c110465f824e276a307c1c900a605c22e5c5cb034a04b22e1c23d034f0ecc0d344c781fa040c3e94049850600ec01e85c300910bf617e84c68c170ecc1a9417f943226b40bf8a14858f0b1c0cf46098602)) (q (ReplayFast.packedGroup 6 0x14c409a825103f2019c36983fd003a1a7c0b8805d137a273410589c8809f0e1c135801704da111402782ac800317f400041358a62135c1e984610c8e1a3407e81190da6085c11e8387026a1bd2180c2a7034d0b8e066840107fa126423f8497066628da0d3c0cd034a0b8c0d382c303de0c241804305845a18da180c2dd045a1ac20f7c6bf046219c20d3c1a703de0c04362422989a608fc1144301845619da0f7c301019a0694161830904d60bc418284290bc2002c185865d022e03940f786a508de1ae2185c309002e009c011801d0456176418581010bdd0c2e21485e3031a0dfc0874305802e009c011801d0be208ac35e42b18e3a11bc35741a5834a0ac4171c67904561b1a170c303060e1be4150871a85630ac4170865c827705042988251014604ea170c2b1054e1712158c2e1004e085420181f9002e03bc15885310c72191431781e701d22812170c027002e03bc15885d90456009c10a840303f214c400b8023003a17bc0f38a048563135c29883d304d60e141a8839b094e085a154c303060e199c1508672853b177c2e641a5834a005c0138023003a17bc11586b0834b0c040d381a5053a186c1158620853b08fc269837f09ee033416185b5053a14ec1548651028217da154c0cd09ee0dfc269823f058616d414e81010796045c09c82b10852177c2f080d308ae0b8c0e88339059205041268998853b122433941a78ce208ac35f41a58602046407e82e10da6090408c837f034e0d3c52f81a50bbe184c066829d14820f7c15882a8860318bc115863685ef022429f42e989ae14c41dc42dd8a9a0b4a167c5310a810b2e2a4855a859309ac00b80270046007434582f10a350b0e1618671077e0eec14842c387660b0a162c44f07ba18f417d83070b321922161c3b5075e0a32158c0cd06060bec2f285990ded0aa6135870f05e21c62150c32d0b310a7627b847f08d90a5e135871305e21c72148c26b05210a5623f89f685231c54178870c851b09ac00b8027004600742f882f10ced000619a800080db135c297806c819b1b3c38380cd0d761904382837701ce04041f140cd84d60bc438586bb046219aa041c3a3073e0dd2032c08300ca0332145c4b90b9d09fe232845c827b04f413582f0827b0e1409e427d88420a7213dc37f0271064e2db8164823b0ddc0454055849a05041ea80a3090a121c2b581d904f60e9408e836906e601541fc84310326072213dc1410146121424381d9038a072c08e845484ef07640a7814d014609340e24271906209dc415827b103e08fc138427b8cae1964051824d090a121c2b581d9103e041c410839d06d2134c169877d09ee031c308837f1052054c2e483af104a060c13d427784ee03ec233882c84f709fc41140df847e037a13bc82b105a209440e88310efa0ec41bf8277104e029440f827b047608fc14b882084f7207c26980a506fe037c410851906e206c423d84e30849037e26980df05a509de2e685df01a6207c1698271890a208207dc8df120603ec3da40df81be08a60808a4281f7040407d41bf81a6044c23f830b072103ee46881bf105d01ae180806a814303ec0504223844608a2133c4ad081906e627d81b9059d085e00e8027021217d20fec11506f615ea06bc24309a6035a050c0a1103907761bf802e82d70dfc0b0c1010471051e1e08294827b0bc426483c308320d3209dc13d02760dcc1d584a68253076c2c141258046009c09283fe81ff0c4c2b040fb81c6039446540d78232051a058c1150859028607380e31051013e027806681330d64088408180be0c1405d407584ce102c13b85b90b7a29dc25d83ed0956035c0b04073875e0f32014c3af076624da00cc0e50515003600680e1003221243e880e50356255a006c95d001a21240148949049a093c44882d112c900360588029129223740ef8019001a255c1e186d70db6085c4b28073048222440a0856b06d2031a039c029129202c43e888dd03be01cc131814102d62242039c537003100a60588029112200b60a0848480531f442c28848801b1f4442484790fa2212400685e3011d00363e8837f10920ed40588075051609c40068953005a043402c8029129a0a441918387055500a642483b50fa20dfc1458271003202c436b86db058a0a844a88491078a0c7c15d85e101420b74005807901060204094858f0052045c44883430bd22522016c0b10fa203f444880f90ad500360fe88490fa208243e88849011e0ed41bf80750516003401681dc801b1f4403a82a910920ed41bf828b04e2253413d840b0032026417f85e10016177c08987d110920d8c07d80ff0a7a0ba4039800c84f71f44424801901620e4c15882b312a20f1419482dd00f2159415141fd80ea0064162809992a211bc46e407380de01cc151400d867221241da83c9016202bc3e886d90daa00342a881fd04fa09ec254809884fb0ed41e48449013310ec08a809883fb0dfc1e48427013203f41b3404b809603fc08640c78146027401e803b018d04b608f83ac81730eec1a540b1802202c43b587d1109225741da837f062e0c4c047894d12a2178452c834b12ae13f400c40b78b421492035c07b03fa155423a4011816221243e8876b12ba0ed41bf84910bc229641a5895700222544035891301c608ac4a4811f049202dc4a6815700120e244b184c509fe) (ReplayFast.packedGroup 6 0x142c16486890ca201ec2ee406b8a160c24035868905920ec41bb865107b201ec2f58233017501ae03584690d5501ae03584690cb101a6184859900d2025c0a189ea80d3142c135801700461a24164868704e602242a28650809f013c1fb840108e1013e199801d004602b4066805f0612000429b8069009e1a12034c5370666007401180ad019a017c184803f00d2025c34782e30d2901a618489f080c30044034806100b61c04034806100b61934066805f06120ec421485e3031a1b7436281dd0ced016e124811f00b501a602f80010dc60ec406683090c7610a42f1818d00c21bac13582f10dca0ddc3648275064101861d980cd00be0c2400080610dc6199431d84290bc2111c03440618766033402f830900c218fc31782b300f608dc09a406187660c2421485e1088e2964030807509b6197403486b880eb0ecc1848017004e008c00e85f10dfa01a603d82b305990186124826b002e100c01380ef03ea07ac2ed405f819a189c1d882ff0c3210a42f1818d0c42186c0ee862280b7100c01384ff03ea089202bc3b108990046008805704d6016c31582f10bf60f140d380cd002e10041fe83f7007e119c29b81870c5a0184314849708de1884259847f02c60ae41018a2c80b7015c02d861d034e00fc3168623035e1844015855d0c35016e0d3805704de0cfc2f4862b0c320dfc30585e114b2188426d81f90bf50046008862f00b609bc19f81a70bd21934118863680b703340fc8645002e009c078862f00ae008c00e80ad0c62050c04b89e701d218da008c05b06fe033418482c307b2178c0c68017004e07e40788057003a01a40d3807d0022126419a805f0202024c03a81bd0ccd024e0d986f280eb178c0c681a480bf005c0138023003a1b2c2f786d100be03944d24011802e009c078801d00d20c24011807500221b2c2f786d100be039429d89a880eb0dfc18482c307b2178c0c685df0796005c0138023003a040403a85f10cce19cc19c828f024a0744269867880eb04041bf832101ca06f4379405b86fe0334184815705860f642f1818d00b6003408082390d41016e1bf80cd0612069c03e815705860f642f1818d0bc229642ef80d308020ff401f84970492005c01381f901e20a6c137833f0bd204ac160800104d6043c0df847f05d6024404a809305de03e40cb867702121c4436e8a09021a02e40ee820f00b60e5403a419788fe0dfc1328017004e008c00e84f509de083c0cb84d1099e17bc30a86d1048a0ad405c84b70b65043e38986790b3a1b7a03ec1a700ae033400b80270046007405682c303f2050c078807d070e055c08786510d16039414a899709ae085a087c37f06120b0c1ec85df14be09ac00b80270046007404b810f01fa1bec2b989e913ce11ec11d81150be219cc1a3847f13da27bc33c84df0a9d01f61bf830907b2177c52f8017004e03c40a1801d00d201f407e857307ca0454333407d8d0e1944345805f00f9069e02b8001019a189418481a70bc6063431d86c902d61a6213ac0e50cc9083e23f84d308b1069e135820f0dca0bc425186ea82af0c9c2cc407d81ca268202bc001034e0aa40d380010c76033400b8401004e0ff4374830702ae015c37083290cca07e407886e501ca282c5068531092d015e00081a70cca033400081a70dd2055c183863b06fe185c05782c104ca005c01383b5026a07e417385df0bc203c4372811314b2039405c801900ae102c13a86eb096a01f20abc47b08fe0ba4376407d860e0afc1c982b5056e0f3c03e854b093a10e423b405780021ba4066840107fa0f1429b80570dda125c0ab42a988d61aa214ac695019a10041fe8497052a1a3a0d3c03f019a005c0138023003a0b0c15582b1055219e42f7824309a60b1427a81a701150b1616185d705190ac615582c3007e033420083fd05c20ac416286dd08ce125c1618301058b11440f685df05890c061358017004e003436e847f05e214dc36880f504161ac2170c2ab022a0b0c01f80cd08020ff4180849705c20624006830703b2091c1ee85df0a4e02440e4818f0d4d0b8608a82e10dbe0f7408185df086a297c0488433047607640e48305831e1aba180c46b0d5e11ac08a81890d4d0aae161803f005a03341e58017004e008c00e86510d2a17b426982ab06021a3c29d82a106561a1c147837d0606113c4cd85df03a20404318430188fe13bc3088153011e18c2155c6950ca2033413580170802009c1fe869305920bc429b8467092e1a3c33f80f508fe082e0748a0e83f309ac00b802701de070e1e085da834f0dfc31741a581ca0c820abc47f141d04d604782c4824b135c2978512821f03f404b830903861a0202bc3d300ad042607080e500121c4202bc4af00ad019e1e1826b002e009c077835080c30c24183862880af13e4092404f812e27c2000c0cd034a04d418481a7015e005c00e804f00d2000402b863c8003069402781a7026a02bc00b801d00d20334184800100be017434d40578c660184000404f834e14c406681a5026a0c0426b83d3015e09ac00b826d003a0e1c2fa80f9009e019c15682ab086e0ccc084847b09d2055c0fc810f0e321b0402b870e821f0dfc1848a3d05ce178c24f818d039a043c34b80e70d3907e6182864c8213009c00e83eb04a2042209ac1a7034a02bc10a80cd002e100c013801d0c8e)))) (q (q (ReplayFast.packedGroup 6 0x3e0078514801300c4004822f00b101b60cd85fa80c3010c04a4059801200c4118850500b217f449040598a0214141cd84d700da1acc35a853100b2220c12882cf00c20e14046406180da141402c888300621eec298891d01e603944fc81410eaa01840e688aa80c3097c500405980621414036891f00c2016412d87ba80b3141435a86b30736135c298838500b2140411d8145059d0186018806d0a0a247c48e8a4106ee178c0c680610f7502360a2805980b2132c278406d801208c4018c50500621e0c0188009009f08b43bf4031813200242828031045a198a018c06d0a62093c2a084d70b16026400485050062013c42780e70b6101b604c80090a0a01b2027c04f013100c61c284930002135c28083ab07360f4c0a28031011a056204cc009107202643fc837f0756121c398860b0bc60634405816b1065026641c8505106a00242bf823d106501b61168850809f08b400440278232170a004c24f09f2009c3c7850510aa002428083ab03e6212c08081e7009e03cc43380e7140608f44028819090e01b443587390ac621ba027c4f90a0a215442588190132013c402409983ce040411e852d143615e412f818d02be28cc108820d02f20262027c4f90cea14c433b8541103214041d5848710d61ce403a885b009e051202cc41508260552013c2e9001213e4282802704561f72013c4f90a0a009c02c896e811b0fc41d1839b0b7e055400d80d905020a6202cc22b0011009e0048027091a12541bf80e30a3e13e42828059045625a44b983070332124202cc4f90a0a0eac07c80fd027e08ac44b402789f2141402c8027011a123427c8505045625ca046c4f90a0a0c1c115896880b3016427c8505045602441bf8771014a225c07e84e680b3125428084f90002016418483130632260c384897908c603b202cc4f90a0a009e24880118456178c0c681dd1295002627c883d0012222401384f9122a1d8c1d587c9127a0ed400889310612158445a402789f20eac00484871111002612784f9107a141449183a70012249c02c87c901fa0e042988915047a24f4013831506062504498867b09160dbc1f5405989f20024493883d0a0a248c3b1893d015a177c52f852d1229002627c85051246002411e8914801313e441e893d09f21b0c362850512461f242ea80fd06fe02c40fe857914be009c0708937031a177c17d80090706044449680590b9a05a40468930815b0ed40d64097804a07ea04ac421083e0d5a049c81f1062090c3fb407d8702128203dc53502790196194806480eb0ec407f406b8a7204a200cc37b0031016e29b85d0809f0f04142403386fe17e2016c37f04a9009e1da82ca80471f2c072883e803b1e1411587d6802f22c440588a911561e7c24488b68023096424a80ab016e107428e85888003004400b8717000200fc3734017802e00440f740178022005c148868d0ce2191c0fe868d04861b4a00bc01100021b9c338805b0e2a08c435f401180660074008802d000204ec3764011802200cc00e802300d60334000851105fe09ac00b8401004e0ff403d807502ee0bc429b86e50d6a013c37082a10cca03d424b820a80f70f5419f83fd08f611fc374824d03c6028c2b581cb06e613b2035c033005a007202bc2eb0d21008e000802d0dc5007600880cd003a008c02b86ff060e01ac381807b0bbe1144366407b87ba0ed4334406b800200fc3714057802200cc00e800100ae01ac03d82a70dd501ee20083f70a1611c2035c0110066007401f8057819a008c02b871b0c920bfc1d883cb06fe03f421485df14be034c0068243046a134c099838f072a0b940e8405788020ff424b80cd05fe0ec4011805707ba178c0c6840107ee11c428582970c9e19e4034c37700c3039412a4057819a0bfc1d8805708fe01841ee85df08a21b72030c0cd05fe09ac136853705ce288c51b80c5065e0e1c33782ac80470004066826b002e100401383fd0d121a14347803f092e1a5402b847f0d260b2417885370c62194407880e5141d00760198011019a005c0138023003a0a8403086890d0e0df42e685e3031a17b4318867f03ba1942030c0cd0002004401982a1061a01a4150806106fa01ac37185cd0bc6063431d866500be1ad2035c37d00d617342ef811308e602440f1824703960ff400e817080d70df403540618dde0ec4030406985420c34066847b00d21a240ea868680d30a8403486ef06fa0c34035c2c30cd218fc35c83d90bc6063402f406988f60a8418680cd07620754030c63d0d6e10a42f1818d0cce017e1bf80e304a9013e1be82fd02260a72019c01100020334011801d00be0184056804f00d200cc035847b00f614a4342407b88f60334184807b09ae14bc281823b02621a2434985ab0a860d7203dc47b019a0c2429486890d261a5427a807480d701ac34986eb00fa076c0e4818f0d5901ae035807b0d0a1a5426b852f082101ee03d838c80fb0c2411d837880f708ec0ed85fd03920c14376406b80660c2427a806b06f202cc11d86a703ae07240c786c880d701ac34240338612025c34486850d2600cc34a84f500ea11ec035c67d03ae01aa03ac3b1056606141b084590bbe0d641ec406b831e005c0138023003a07242f6823b097a18440a9835c80d3013c00e8023015a017c066826b04da01a41988387088a0ab402c806b012e) (q (ReplayFast.packedGroup 6 0x6342ef80d306fe0ed41e481cd00ba02642e980bf00de049c086804b06be0d9421d845908fa11fc04d82690aa50356284857c813b035401a809c80330ce4072801903a20a7c086408b89ee022a0a6c2d10299053e27182d2829b0cec4a5408b85f6022a05ac39d06d202d208dc0e1035619b2053c11b014d05261c284c309e10356136826f01a904f626081b8808f0e1c09e8047070e0a4c01c813d8c02087204ac095103104ee20c85228273181c44a41378292011420c8165034504ce0b3813c8253093424080ab0b81049623f81368247169c3ca4113845a1f2a052c26d014900661dd8018821f0fc414440c783ae164205ac0a3016a031a052c3f708060292084c26d04de04ea083ca5d0446101a02fc18f00bd03d649d822b12d903c629584f9037503561798000817308ac49f40b5829a053c0e240ad81560fa2052c0b904de0e5c00040a1803e022203bc33b0f7101ae08f8253149d008e074802280cb0354520405f8c1e1642018c22b110d009e07485b08013009c018878910c60dfc004805f023e211405285e3031a019202fc0270f12218c004805f0ffd019624381550bf5017e0928844804f0024013805f00ca009c02f805100ee002202fc0270012017c3f4811300be1f9c01880f10622009c004821501ea0ef43cc83dd0bbe11443e7406580d617cc002405f81420024013805f023e00c42f9848701e201942fd40a18012009c0b9805e80ef050c035406d831a058202fc06d0012009c10c821500be043a036c93301c603cc44c8009004e08644c3824712aa090c4fa8261140d009e0918027130a25642d68936804f00c400483c7004e01dc036821502d208c40838129121d01de0048027023e05a4118890f126a04cc03b80b5127101de01883f280db14cc03b406591b201d40ae40278012009c3f580a10f31009e013837f011e178c0c680650212096c16d823105bd019601f8008804f002444c8955130a04540c4803f130d0026032884f0012219c01384af0271009e032800910ce218c3c4837f006203c41d8884f0ffe029402685df10d2297c0bc400980ca218c3c4837f109e00c40788027108a002443285c902ae177c16b8868804f01944318789109e1ffc013884480cb01943ec817f011e178c0c6891d03ba2512032c15102fe019403684af015901b6117816280cb08bc04785df14be08ac03682a700c905fe4b5822b126505e625787ff0a5a21120bbc3a70752073a050c7cf007e027c3f64031858200c443180a108de23ea050c0a1126505ce2f988fa82d308c449940a184622612018c0a1006205a20b8c24b07a105a63c48169108a1ffc09c8027054e219a0b4c13902af09440a241398f1221a442280df106d04be09785df07a20d6c1ac8200801314ec09c8251001104e6422837f042a21a42cd813882ab0584409413f876a066a076c31905b901960aa82d1110900c607880a100620192036c9590a5a226a032c0b100ca01b40ab80ec80db122446c846f02e101963f487ed05a21e641da87cf09ee191432182d3047e134c308818302a61f84036824d03b20192018c0f103b605a424685330a8e093c1f5850106de13742c68001006204fa0b8c22f12b105a605680a082c708ac49b415788de23fa056c0ad02ab08ac49c40ad82a208ac056415184561f0a0a2c531001104fe22d85ca827b11ec2c8413b85f2000209bc30705d504d600289f8825b0be41b882ee824b07b401f886880cb0504032809c81430284092812d10ce213c422837f0c16178c0c6803f10d207b43ff811f090e17ec0b58812825b0494050812d12b208c44874133811e178c0c681dd0bbe034c1bf84d303da13d409c820f09de221411d892f08f6232c098c0ab0bfd04b604785e3031a077448e8129007e24e2094c08f0bc606340ee891d03da221408f84870bf605ac457412581421e24091c7eb04621f0a089c5f30f5d028607880a1128a213c3ec85ad1239028610c810f0142092427f83c50a6e11bc0c384c1019f0014067410f81ea256c43485ad12710286050846f0009017e1bf808f0bbe178c52f818d0212157402f890e8213223c0178884814303cc29b846f048e042405089f882131f3c2ab8798820f26244348231127103d63f682190fb103c63f18859129e25ec07a896701e212244bf40f591e624a407a80ff831e091c290822109fe14dc287812114a103c6078803f12cd03d64be823110b103c6153897d045e216203bc505023e0f5412b851300ee108a076c22f1311032e0a7815104f103261ea81f503e20d04258812c812f050404b4035819600d406440a5899a0d4a04bc48f014a0c9417a81b1075204da028c46900a2078c29c8a61012e03b2077c00702e903b6002815d142a28840c08a1880a329840f1853902ba014400280978a72025c03d40b78172071a028c0b700a205fa066c8e5045620aa062c00504c502f61e184fb098a143a04bc151012e1a8a05cc48f0002120a05bc173143102ce46688d3103a23241688874814f029c08340ad8912243a04cc319017a28f2043c221010e089a004c4d70012102204ac09510e608bc3fa4095812a026405681150312230c058c53109ae00242c040ad845e02664078815004e1dea04ac80d045e22e2046c0e503ee082202cc12300b101de1b5807680b30e1c26b852f07c100c60a6814f038d) (ReplayFast.packedGroup 6 0xed4023803f06ee017a031c00900a2007401f801706ee0ed403182310eee16543b640638012014400e803f002e0ddc1da805f8eca16543a940518012000400b873d01d208c439f853700970004020402386ee039403b8022802f012c00e800906ee00fc02880e9004e1564038820500f212cc2b880f300a614dc0c3801713fa0974538852080a71fcc19d87d280a3007401f8009009601442b887ca80a30ddc19d85710f71012e0178537003a076412380ff018900be004837700020ed41a981230bc606340258889005e224a025c001004e01262ce8880808f03a4020c0f3028627e201dc8970462220a00ec0b1003900b60008040803b00ec0048047003a29042f1818d0fbe008c016401d800229042f1818d0bbe01a400e4047800229042f1818d06ee1e5c441802f1119010611588888077002401d8a4105a2177c1158a5f0a5a245a01dc03b000208ac445403b80120ddc00083b50456053c440401d94be1e5c08a82350f990066118890a802f197c4fc401189b20f9a000c1570002004400e801708d2016c29c800901e6039409a4017800200442f980010022092427f853700b604f40674001803a0dfc000808f0bc6063400b80e3045600bc3b380f71171005e00e801100320dfc1da8469002d006600e800102560ed41bf803b011e178c0c68019022e010448b800d115213dc025404186fe053c020403b8eca1d4c0a7875480331d5449088ab0716242a00bc8c71192053c4694011803a0dfc000808f0bc60634008801701c600bc00c80f7117d006604785e3031a0dfc017876c802f004400e80010ec6023c2f1818d122a05ac45a40118462005c008801d011e178c0c680190076245c020c16b116d00ee27a81db023e093400e808f0bc606342ef80d307aa00ec19e8385008205ac269845908f605740c780c7010e07240298105000d010600e824d00760e1419e811f07aa22a4463806b031e0e6c04384530bb6056400d8013020a1084274857501dd00ee04785e3031a0024072821b02160174454401980021d943a9801d011e177c06984f509a6116423d81010002187c03781db0bc606342f0844706fe0ed429d87410436038407281110012018c05687570eb2111415784a501361d6c3a1827f05f60acc0c78047058d005e1188011003a023c2f1818d002e177c00c816b116e047c126801d011e177c069800107aa13d4269845908f60144055848105de0fa4096810900820da41b68399074e0af415d8177054a12fc19b80050076145c1418049036a16fc133843f0986041a028c08f0bbe034c2f1818d02d622cc27a820f1159006608f824d001a231c0c7808707d202440558124802f08c408f824d003a023c2ef80d300021d943b084f50e86063c3a98087041e0fa4055875a8023007400b801106fe0ed44918943029e245200bc23100a2007404785e3031a005c0b5801880a30004118822f0ea9004600e8011011d0076028801d04920512028c01d0492047c028805b0a6e13fc00480f3044e017c074807113f20814002846f13fa11a40be405f80a2007407f87a280a30074124811f07aa0144325807f067a0e1402f87f101f607840c781cf0a42088404384530a0e056406e801b0996001c05b40ad870a056c0e184e905a9017e00087290fe6007409f85df01a603ec3e98249023e017a03fc0510fe6000400e8249023e002452085df01a601fc3f881db01f6063c043801f002614fc04bc46b011101fe3e9801d0492047c07d805f831e073c04384f307d2083c05587e480a308c400e8249023e00041da87230f961f243dc84f509a601441c280970f8e14ec05685df0bc2034c03f845908f6076c28684b30f46087402f40ad8c6e18d425182ed06121efc0a387c0812f13d43dc80010e460074124811f027e177c3d180d3031e083c04380ad0f8101463dc84d309ea000400e8249023e002452085df01a6116423d80510f8e076c3d1818f0b2211ac110808707f6007c17b405189a613d452085df01a6116423d801d0492083c3d181310f8100760288097003a08c43ee80a983560bc42648537026d025e00e80090002014439282310fba16bc3eb846f02190146115801d8f76007400087230f761f2c3dc83b505ba0c6418987c70f7e11ac3d1401d895e1692000c15700010066117890a8003044c0a0801d0002121404785e3031a0dfc017805102750006089801d011e178c0c685e114b2177c1bf8141012e00040f180510792093405182770ad6121405a8149013a03e409d8009065a134c2448019123100760898141012e00040f1811d049a028c13b8485016a0274004832d065603a405f80a90039047608981e302820ed43e58485023a1ee2089c113014b14dc0524113828212140894125922e049448641138226023c2f1818d06fe050409d802f0292122409489208293250c11789248253023c2f1818d06fe00bc2ef80d30912134c49184ef08f611fc094891a8277171c11582311295044e0a0848500aa077c09d81490fe6044c3ef4149876a047411582310fb90476269814104ee0934051809d05f618dc3dd80b5047e13dc08e800882771f4c3e6822d0f71049e2d287ba821b1e9c11587a2817f1ef411587d4816b0504126856b016a121a052c24d0282179a04dc4d50291026616c813a80df1014052404b8632023c2f582330bc6))) (q (q (ReplayFast.packedGroup 6 0x20cc00188410ff600b43c0800f01ce00ca00ac00b000e0294006800b002a003c032804a802b000c3fe885703da1e0a008c10303390036153800b8006002c006800703be00440ab8141002a1dfc419865d0cb620fc11f84d3049a029c05a80a3006a20e4014837f011500560ab822d0045004600680b10046013c00a88390022211a00ac04f00760ecc026801e801b000c332866310a2215400381df106a1e0c42080b110ae07b43fe824d0282028c05a809d00120bec1454007800e003445d8015001a001c406400d8006003401084690015005600180150039008600388150042003400380030e5a203c012810100fa204401384af1036037c40540278ca6195402c803c804b000c40786530caa206404a8025103608fc13d402584a214cc232840e802b00340f0801500f6005a008c0df10d900360088007004a003440640258022001c012800d800614dc006801709c900960108011000e000c396880f102a205c1bf8a3d02e2177c3fa80d3095e0b4c40d4021800e00443bd87a10037005c009c53700190046001800b0006001c008400b803a002a008c80f103208b44054007802614dc00680090022001c00b801b022e010411589110f8a0404046846f1255006e0088007002614dc00680030012074c00d400d867a0e141e184c905e206ac05e80670019006e1a283bb01e6005c3ed80f5128e1dbc48f80e3039a0f6c02e81ff040a268c4ff89fb0072064a008c4690025001e0e98006801f14dc2858009051a0cf41c283c309920bc40d580bd001b143c2df8025008a117c1cf846f050e036400840078026009c0178003008614dc285802b02860f540068009051a0cf41c283c309920bc40d580bd0b7e1084012800f006e011422f8105000e043c0ba400d868a03cc023837b001a1cc40108832801b039c00d80f70ace07a40248229001901260e68a00808f1e2c38f87810f1a0ebc076402f90da1cec426879100ea11bc42e402b8006009c02180130a6e098c126804b00561cc441c87f9025e20ea015c53704c608ec0158009070a0f0c26482f101b609f2015c34501e6012427b804701ce27cc01780d70055011e38f80470f19012e436884d0f22201c08d816c80930ddc1bd878a808f1e2c3c0831900e5006e00d87328087214439a88530f0621041bf816b032a0f42020c22b0ebd009e15380128043009c16940158042005404b814a8077201c3fc80df0ff500be39981cd001900b6120823f0ff500ae39581cd1005007e116883e8027000c00f80130015009e036860c803f004c0018851108e02c441c886d01be1e2a009c00301620074009801f004721c4425883d01be1e3a00fc3b3045a20cc3bf883f06fe053a00dc0df0e3d004e3c1873510aa21041bf816b032a182a005c00b12de08ac49e400b84620c3a001c0ff000609240c7822103ca01ac2838521023e035424381d302ee008c0058661007e103400f88c5131a1c543f7895f0eea017408084d3019224f400d801307d2038c07b85750a7e024405585670ada268c03c898103d2112c0e682130102262c0bd8977087a269a00fc0030492063c1108521023e121c0e981770046002c0648043007608c400d801f002605bc45885750a7e0224130805d138a180c235893a8047002c0018249023e21ac3c5818f03a6121c29082211072114c423818b10c60e1406d802d0bb5002e0018249023e00fc000818f03a601ac2438221010e13cc0f2801f00260fa429f8089012202ac03c800b004620643c7884b0e72217c02e816b0612087a011c02306fe182c2ef85eb03d2034c11980270e66210c18480bb00ba2032013c10109a60122011c3b30e3e1e1c184805708fe11ac3c6400b8f2221c440d884d0e76157c4304003807e091c0c781d304420794001800b0082010c013889d12be131c01140278462221c488859f0047045411a824309a60682005c24704420794400886b10da13d43c580fd108e090c26982110b52057c015860d088206a422b4003848e063c110852103a6032c013800b070a036c01784170986138406180dd0106050c0118003016d009e01f802710e220143c781ed1095009e123818f044207940e9803f004e13d402387790ff60dfc2b784d30c16177c0f480d30093084c0998458808f13d41d98247031e08840f280470f0220cc10385ba804f091c0c78221068214840e983a10196213433c8791107e062c004838501b600bc01384170986099c06e8a5d033e0d5c0088098808f040c12181b7035d010e3f782310f8901064c68231127d00f640d877b0fea07b4406403b8ebe08c43ba402f831e073c0908220805b009c110819f01a200f416c80a0804f1084021860106a2004c06881ea8047063c290806103820214060842e803b02c400cc019003a25d41188924803b08bc11589428033007416880190fba0dfc0a6401d800200ec117802c803304540c482d10031005e0058009002e14dc01380470016007429b8017015e0004020800b0432008c004402781d202bc025400b805e00241bb8017076a0d4c0058049004e03a40578001008214c402940498092011c00b800906ee0ed4520800b007e1f2c2ca87b88093011c00b800906ee2904093800b8bc606342f0800b0bbe297c08a80e501fa13ac21582a2808f000400480490f29005e031853700a2005c00e80090002) (ReplayFast.packedGroup 3 0x20c40078271001a1fda007c82b103e20c41d984bd0c22054c2dd877c8017001c3be882b103e05043fb81ed1062001401f882101e215fc07d4007801620c441580070fee207c006c1ed0ef9002e221800a800f20ac397881f0efa001c415800b0e5e0bb420d88250322208a005c72f104e20ac184882b103e1df41bf83df000f178c0c6816b02b9000e00380030016003c00680150026002400880b9045624443e2823f03fa02940184011814a04e40084015801e006c0054011928e22542cb87da801f0034003800b001e211c00880a51001004600188511072079c436823f09a60042007c00d000e002c00a884d014a)) (q (ReplayFast.packedGroup 2 0x6400080a9016500160038017001223340748537000a03cc4fc400d8462000443a88d3013e231a005c0fb0b46001e003800b00aa1fda005c00b0256207c049823d0b0d002e005803f104220ac3be800d01f615fc0ab87f6801b002c01f88211056207c25787f7023203ac0788008801720ac40f800b000e) (ReplayFast.packedGroup 1 0x1800100162334066805b0009000600380170002016c07d80b10019000600380170162)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16011 : (runProg 6 (evenMask 217) (s16011,get4 s16011 0) p16011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h32 h64 h78 h87 h92 h96 h112 h118 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u96 (R u92 Z1446 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1452 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1457 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s16011 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5068 u78 78) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1316,(R Z7237 u64 64),Z1316,Z1316⟩,(R u113 Z2516 113),Z3866⟩,⟨⟨Z277,(R (R Z5235 u90 90) u91 91),Z277,Z277⟩,Z1771,Z2815,(R Z4206 u91 91)⟩,⟨⟨(R u43 Z522 43),(R (R Z5499 u22 22) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,Z2053,(R u109 Z3143 109),Z4644⟩,⟨⟨Z1002,(R Z5845 u112 112),Z1002,Z1002⟩,(R u43 Z2251 43),Z3488,(R (R (R Z4909 u76 76) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5091 u22 22) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1513 u94 94),(R (R Z7391 u16 16) u64 64),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2558 113),(R Z4000 u90 90)⟩,⟨⟨Z333,(R (R (R Z5315 u22 22) u84 84) u91 91),Z333,Z333⟩,Z1850,(R u118 Z2868 118),(R Z4300 u84 84)⟩,⟨⟨(R u109 Z663 109),(R Z5604 u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,Z2081,Z3258,(R (R Z4736 u22 22) u76 76)⟩,⟨⟨(R u87 Z1175 87),(R Z6748 u16 16),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u109 Z2321 109),Z3557,(R (R (R Z4947 u76 76) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5127 u78 78) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1588,Z2666,(R Z4096 u76 76)⟩,⟨⟨Z381,(R (R Z5368 u84 84) u112 112),Z381,Z381⟩,Z1943,(R u124 Z2973 124),(R Z4456 u90 90)⟩,⟨⟨(R u96 Z811 96),(R Z5648 u90 90),(R u96 Z811 96),(R u96 Z811 96)⟩,(R u109 (R u107 Z2140 107) 109),Z3321,(R (R Z4786 u84 84) u90 90)⟩,⟨⟨(R u87 Z1193 87),Z6823,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u109 Z2360 109),Z3654,(R (R Z4984 u76 76) u90 90)⟩⟩,⟨⟨⟨Z160,(R Z5177 u78 78),Z160,Z160⟩,(R u96 (R u92 Z1670 92) 96),(R u118 Z2771 118),(R (R Z4144 u78 78) u91 91)⟩,⟨⟨Z459,(R (R Z5453 u22 22) u91 91),Z459,Z459⟩,Z2003,(R u124 (R u92 Z3082 92) 124),Z4520⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z5701 u91 91) u112 112),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,(R u43 Z2222 43),Z3415,(R Z4834 u90 90)⟩,⟨⟨(R u96 Z1242 96),(R Z6945 u64 64),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u49 Z2490 49),Z3759,(R Z5023 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5073 u22 22) u78 78) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1327,Z7275,Z1327,Z1327⟩,(R u49 Z2526 49),Z3880⟩,⟨⟨(R Z295 u78 78),(R Z5245 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1781,(R u87 Z2820 87),Z4224⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z5505 u22 22),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,Z2058,(R u109 Z3151 109),Z4666⟩,⟨⟨(R (R Z1064 u22 22) u23 23),Z5862,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u45 Z2299 45),Z3495,(R (R Z4915 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5096 u22 22) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1518,Z7429,Z1518,Z1518⟩,(R u49 Z2588 49),Z4036⟩,⟨⟨(R u87 Z343 87),(R (R (R Z5340 u84 84) u90 90) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1884,(R u49 Z2898 49),(R Z4328 u22 22)⟩,⟨⟨(R Z693 u16 16),(R Z5626 u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,Z2088,Z3263,(R Z4749 u76 76)⟩,⟨⟨(R u87 Z1179 87),(R Z6763 u64 64),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u109 Z2326 109),Z3578,(R (R Z4957 u22 22) u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z5134 u78 78) u91 91),Z87,Z87⟩,(R u96 Z1601 96),(R u49 Z2692 49),(R Z4108 u76 76)⟩,⟨⟨Z403,(R (R Z5432 u22 22) u90 90),Z403,Z403⟩,Z1965,(R u124 Z2984 124),(R Z4472 u91 91)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5659 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2177,Z3339,(R Z4805 u22 22)⟩,⟨⟨(R u87 Z1198 87),(R Z6838 u64 64),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3684,(R (R Z4989 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5182 u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u49 (R u1 Z1697 1) 49),(R u118 Z2775 118),(R Z4160 u78 78)⟩,⟨⟨Z478,(R Z5473 u22 22),Z478,Z478⟩,Z2018,(R u124 (R u92 Z3093 92) 124),Z4540⟩,⟨⟨(R Z957 u23 23),Z5736,(R Z957 u23 23),(R Z957 u23 23)⟩,(R u107 Z2230 107),Z3433,(R Z4843 u91 91)⟩,⟨⟨Z1275,(R Z7061 u16 16),Z1275,Z1275⟩,(R u49 Z2495 49),Z3763,(R Z5043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5079 u78 78) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1383 u28 28),(R Z7296 u16 16),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u118 (R u113 Z2549 113) 118),Z3885⟩,⟨⟨Z300,(R Z5254 u91 91),Z300,Z300⟩,(R u107 Z1815 107),(R u87 Z2828 87),Z4246⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z5593 u90 90) u91 91) u112 112),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z2063,Z3211,Z4688⟩,⟨⟨(R u87 Z1083 87),Z6006,(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u45 Z2309 45),Z3517,(R (R Z4920 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5101 u22 22) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 Z1538 30),Z7507,(R u30 Z1538 30),(R u30 Z1538 30)⟩,(R u113 Z2614 113),(R Z4056 u76 76)⟩,⟨⟨Z354,(R (R (R Z5347 u84 84) u90 90) u112 112),Z354,Z354⟩,Z1890,(R u113 Z2937 113),(R (R Z4424 u90 90) u91 91)⟩,⟨⟨(R Z748 u16 16),(R Z5636 u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z2097 u112 112),(R u124 (R u96 Z3297 96) 124),(R (R Z4755 u78 78) u90 90)⟩,⟨⟨(R u87 Z1183 87),Z6781,(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u45 Z2331 45),Z3602,(R (R (R Z4961 u22 22) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5143 u78 78) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1608 96),(R u113 Z2718 113),(R Z4124 u78 78)⟩,⟨⟨(R u1 Z408 1),(R (R Z5441 u22 22) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u118 Z1975 118),(R u43 Z3016 43),(R Z4492 u91 91)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5683 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2203,Z3385,(R Z4812 u22 22)⟩,⟨⟨(R (R (R Z1223 u22 22) u23 23) u32 32),Z6869,(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32)⟩,(R u109 (R u107 Z2419 107) 109),Z3715,(R (R Z4998 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5192 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1731,(R u118 Z2781 118),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5481 u22 22),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z2043,(R u124 Z3099 124),Z4596⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z5746 u112 112),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,(R u107 Z2239 107),Z3452,Z4857⟩,⟨⟨(R (R Z1301 u90 90) u91 91),(R Z7162 u64 64),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,(R u113 Z2506 113),Z3823,(R Z5052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5086 u78 78) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 Z1468 30),(R (R Z7342 u16 16) u64 64),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u118 (R u113 Z2554 113) 118),(R Z3976 u76 76)⟩,⟨⟨(R Z321 u23 23),(R Z5298 u112 112),(R Z321 u23 23),(R Z321 u23 23)⟩,Z1833,Z2840,(R Z4272 u84 84)⟩,⟨⟨(R u45 Z634 45),(R Z5599 u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,Z2069,(R Z3236 u64 64),Z4716⟩,⟨⟨(R u118 Z1131 118),(R Z6261 u16 16),(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u109 Z2315 109),Z3524,(R Z4931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5122 u78 78) u90 90) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u30 (R Z1545 u22 22) 30) u32 32),Z2634,(R (R Z4076 u76 76) u91 91)⟩,⟨⟨Z366,(R (R Z5352 u84 84) u91 91),Z366,Z366⟩,Z1913,Z2965,(R Z4440 u90 90)⟩,⟨⟨Z773,(R Z5642 u90 90),Z773,Z773⟩,(R u45 (R u43 Z2103 43) 45),(R u96 Z3305 96),(R Z4766 u78 78)⟩,⟨⟨(R u87 Z1188 87),Z6800,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u45 Z2335 45),Z3632,(R (R (R Z4979 u76 76) u90 90) u91 91)⟩⟩,⟨⟨⟨Z141,(R Z5166 u78 78),Z141,Z141⟩,(R u87 Z1618 87),(R u118 Z2762 118),(R (R Z4132 u22 22) u78 78)⟩,⟨⟨(R u65 Z434 65),(R (R Z5448 u22 22) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u118 Z1988 118),(R u124 (R u107 Z3033 107) 124),(R Z4499 u91 91)⟩,⟨⟨(R Z905 u22 22),(R Z5696 u91 91),(R Z905 u22 22),(R Z905 u22 22)⟩,(R u43 Z2213 43),Z3395,(R Z4830 u90 90)⟩,⟨⟨(R u96 (R u87 Z1235 87) 96),(R Z6916 u64 64),(R u96 (R u87 Z1235 87) 96),(R u96 (R u87 Z1235 87) 96)⟩,(R Z2457 u16 16),Z3735,(R Z5006 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z5213 u22 22),Z247,Z247⟩,Z1755,(R u118 Z2786 118),(R Z4188 u78 78)⟩,⟨⟨Z512,(R Z5488 u22 22),Z512,Z512⟩,Z2048,(R u109 Z3134 109),Z4620⟩,⟨⟨Z995,Z5821,Z995,Z995⟩,(R u43 Z2244 43),Z3463,(R (R Z4904 u76 76) u78 78)⟩,⟨⟨(R Z1306 u91 91),(R (R Z7187 u16 16) u64 64),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u113 Z2511 113),Z3845,(R (R Z5060 u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5069 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u30 Z1324 30),Z7240,(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u113 Z2518 113),Z3868⟩,⟨⟨Z286,(R Z5236 u90 90),Z286,Z286⟩,Z1772,(R u87 Z2817 87),(R Z4208 u91 91)⟩,⟨⟨(R u43 Z531 43),(R (R Z5501 u22 22) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,Z2054,(R u109 Z3145 109),Z4648⟩,⟨⟨Z1005,Z5848,Z1005,Z1005⟩,(R u107 Z2270 107),Z3489,(R (R Z4910 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5093 u22 22) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1514 u94 94),(R (R Z7396 u16 16) u64 64),(R Z1514 u94 94),(R Z1514 u94 94)⟩,Z2575,(R Z4004 u91 91)⟩,⟨⟨(R u87 Z334 87),(R (R Z5316 u22 22) u84 84),(R u87 Z334 87),(R u87 Z334 87)⟩,Z1859,(R u118 Z2881 118),(R (R Z4318 u22 22) u90 90)⟩,⟨⟨(R u109 Z664 109),(R Z5606 u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,Z2082,Z3260,(R (R Z4738 u76 76) u90 90)⟩,⟨⟨(R u87 Z1176 87),Z6752,(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u109 Z2323 109),Z3559,(R (R (R Z4953 u22 22) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5131 u78 78) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1591,(R u124 Z2668 124),(R Z4098 u76 76)⟩,⟨⟨Z393,(R Z5372 u84 84),Z393,Z393⟩,Z1950,(R u124 Z2975 124),(R Z4462 u90 90)⟩,⟨⟨(R (R (R Z825 u76 76) u78 78) u112 112),(R Z5652 u90 90),(R (R (R Z825 u76 76) u78 78) u112 112),(R (R (R Z825 u76 76) u78 78) u112 112)⟩,(R u109 (R u107 Z2141 107) 109),Z3322,(R (R Z4800 u22 22) u90 90)⟩,⟨⟨(R u87 Z1194 87),Z6824,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u109 Z2361 109),Z3670,(R (R Z4985 u76 76) u90 90)⟩⟩,⟨⟨⟨Z161,(R (R Z5178 u78 78) u112 112),Z161,Z161⟩,(R u96 (R Z1675 u94 94) 96),(R u118 Z2772 118),(R Z4146 u78 78)⟩,⟨⟨Z471,(R Z5458 u22 22),Z471,Z471⟩,Z2008,(R u124 Z3083 124),Z4524⟩,⟨⟨(R Z932 u84 84),(R Z5703 u91 91),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u43 Z2223 43),Z3417,(R Z4836 u90 90)⟩,⟨⟨(R u96 Z1247 96),Z7016,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u49 Z2491 49),Z3760,(R Z5030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5075 u78 78) u84 84) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1371,Z7280,Z1371,Z1371⟩,(R u49 Z2530 49),Z3881⟩,⟨⟨(R Z297 u78 78),(R Z5246 u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1782,Z2821,Z4232⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5587 u90 90) u91 91),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z2059,Z3158,Z4668⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5864 u112 112),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u45 Z2300 45),Z3498,(R (R (R Z4916 u76 76) u78 78) u112 112)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5097 u22 22) u78 78) u112 112),Z35,Z35⟩,⟨(R u30 Z1525 30),(R Z7443 u64 64),(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u113 Z2603 113),Z4044⟩,⟨⟨(R u87 Z346 87),(R (R Z5341 u84 84) u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1885,(R u49 Z2902 49),(R Z4340 u22 22)⟩,⟨⟨Z724,(R (R Z5627 u90 90) u112 112),Z724,Z724⟩,Z2091,(R u124 Z3291 124),(R Z4751 u78 78)⟩,⟨⟨(R u87 Z1180 87),(R Z6773 u16 16),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u109 Z2327 109),Z3579,(R (R Z4958 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5136 u78 78) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u96 Z1602 96),(R u49 Z2694 49),(R Z4114 u76 76)⟩,⟨⟨Z404,(R (R Z5437 u22 22) u90 90),Z404,Z404⟩,(R Z1966 u54 54),(R u124 Z2986 124),(R Z4480 u91 91)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5661 u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2178,Z3375,(R Z4806 u22 22)⟩,⟨⟨(R u87 Z1199 87),Z6857,(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u45 (R u43 Z2393 43) 45),Z3688,(R (R Z4990 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5185 u78 78) u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u113 (R u65 Z1714 65) 113),(R u118 Z2776 118),(R Z4164 u78 78)⟩,⟨⟨Z484,(R (R Z5476 u22 22) u112 112),Z484,Z484⟩,Z2020,(R u124 Z3095 124),Z4548⟩,⟨⟨(R Z958 u23 23),(R Z5738 u112 112),(R Z958 u23 23),(R Z958 u23 23)⟩,(R u107 Z2233 107),Z3434,(R Z4845 u91 91)⟩,⟨⟨Z1276,(R Z7062 u16 16),Z1276,Z1276⟩,(R u49 Z2499 49),Z3764,(R Z5045 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5082 u78 78) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1384 u28 28),(R Z7305 u16 16),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u113 Z2550 113),Z3886⟩,⟨⟨Z304,(R Z5256 u91 91),Z304,Z304⟩,(R u107 Z1818 107),(R u87 Z2831 87),Z4248⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5594 u90 90) u91 91),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,Z2064,(R Z3232 u64 64),Z4692⟩,⟨⟨Z1093,Z6007,Z1093,Z1093⟩,(R u45 Z2310 45),Z3519,(R (R Z4922 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5115 u78 78) u90 90) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u30 (R Z1540 u22 22) 30) u32 32),Z7635,(R (R u30 (R Z1540 u22 22) 30) u32 32),(R (R u30 (R Z1540 u22 22) 30) u32 32)⟩,(R u113 Z2616 113),(R (R Z4060 u76 76) u84 84)⟩,⟨⟨Z356,(R (R Z5348 u84 84) u90 90),Z356,Z356⟩,(R u45 Z1892 45),Z2946,(R Z4426 u90 90)⟩,⟨⟨(R Z749 u16 16),(R (R Z5638 u90 90) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z2099 u112 112),(R u96 Z3299 96),(R (R Z4756 u78 78) u91 91)⟩,⟨⟨(R u87 Z1184 87),Z6787,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u45 Z2332 45),Z3609,(R (R Z4962 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5144 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u87 Z1612 87),(R u113 Z2719 113),(R (R Z4126 u78 78) u84 84)⟩,⟨⟨(R u1 Z411 1),(R (R Z5442 u22 22) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u118 Z1979 118),(R u43 Z3018 43),(R (R Z4496 u91 91) u112 112)⟩,⟨⟨Z898,(R Z5689 u91 91),Z898,Z898⟩,Z2204,Z3390,(R (R Z4826 u90 90) u91 91)⟩,⟨⟨(R u96 (R u87 Z1229 87) 96),Z6871,(R u96 (R u87 Z1229 87) 96),(R u96 (R u87 Z1229 87) 96)⟩,(R u109 (R u107 Z2420 107) 109),Z3716,(R (R Z5000 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z5197 u84 84),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1742,(R u118 Z2782 118),(R Z4176 u78 78)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z5482 u22 22),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,Z2044,Z3105,Z4600⟩,⟨⟨Z990,Z5748,Z990,Z990⟩,(R u107 Z2240 107),Z3454,(R Z4889 u112 112)⟩,⟨⟨(R (R Z1302 u90 90) u91 91),(R Z7176 u16 16),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,(R u113 Z2507 113),Z3826,(R Z5056 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5087 u78 78) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1471 30),(R Z7345 u16 16),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u118 (R u113 Z2555 113) 118),(R Z3980 u78 78)⟩,⟨⟨(R Z326 u23 23),Z5301,(R Z326 u23 23),(R Z326 u23 23)⟩,Z1837,Z2847,(R Z4280 u84 84)⟩,⟨⟨(R u109 Z657 109),(R Z5601 u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2076,Z3237,Z4720⟩,⟨⟨(R u118 Z1137 118),(R Z6669 u64 64),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u109 Z2316 109),Z3546,(R Z4935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5123 u78 78) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1572,(R u124 Z2659 124),(R Z4080 u76 76)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z5358 u84 84) u91 91) u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u109 Z1918 109),(R Z2968 u60 60),(R Z4444 u90 90)⟩,⟨⟨Z774,(R (R Z5643 u90 90) u112 112),Z774,Z774⟩,(R u45 (R u43 Z2115 43) 45),(R u124 (R u96 Z3308 96) 124),(R Z4767 u78 78)⟩,⟨⟨(R u87 Z1189 87),Z6801,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u45 Z2336 45),Z3635,(R (R Z4980 u76 76) u90 90)⟩⟩,⟨⟨⟨Z152,(R Z5170 u78 78),Z152,Z152⟩,(R u96 (R u92 Z1656 92) 96),(R u118 Z2763 118),(R (R Z4138 u78 78) u90 90)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5449 u22 22) u91 91) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u118 Z1989 118),(R u107 Z3037 107),(R Z4500 u91 91)⟩,⟨⟨(R Z906 u22 22),(R Z5697 u91 91),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u43 Z2214 43),Z3399,(R Z4831 u90 90)⟩,⟨⟨(R u96 (R u87 Z1236 87) 96),(R (R Z6931 u16 16) u64 64),(R u96 (R u87 Z1236 87) 96),(R u96 (R u87 Z1236 87) 96)⟩,(R (R Z2458 u16 16) u64 64),Z3741,(R (R Z5007 u76 76) u112 112)⟩⟩,⟨⟨⟨Z262,(R Z5216 u22 22),Z262,Z262⟩,Z1756,Z2787,(R Z4194 u22 22)⟩,⟨⟨(R u43 Z516 43),(R (R Z5494 u22 22) u112 112),(R u43 Z516 43),(R u43 Z516 43)⟩,Z2049,(R u109 Z3137 109),Z4624⟩,⟨⟨Z996,(R Z5823 u112 112),Z996,Z996⟩,(R u43 Z2246 43),Z3464,(R (R (R Z4905 u76 76) u78 78) u84 84)⟩,⟨⟨(R u30 Z1312 30),Z7190,(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u113 Z2512 113),Z3847,(R (R Z5061 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5071 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u30 Z1325 30),(R Z7247 u64 64),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u113 Z2520 113),Z3874⟩,⟨⟨Z289,(R Z5241 u90 90),Z289,Z289⟩,Z1774,Z2818,Z4212⟩,⟨⟨(R u107 Z551 107),(R (R Z5502 u22 22) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,Z2056,(R u109 Z3147 109),Z4652⟩,⟨⟨Z1008,(R Z5855 u112 112),Z1008,Z1008⟩,(R u124 (R u107 Z2271 107) 124),Z3491,(R (R Z4913 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5094 u22 22) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1515 u94 94),Z7399,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u49 Z2576 49),Z4008⟩,⟨⟨Z335,(R (R (R Z5322 u22 22) u84 84) u112 112),Z335,Z335⟩,Z1866,Z2891,(R (R Z4320 u22 22) u90 90)⟩,⟨⟨(R Z665 u78 78),(R Z5607 u90 90),(R Z665 u78 78),(R Z665 u78 78)⟩,Z2085,Z3261,(R Z4740 u76 76)⟩,⟨⟨(R u87 Z1177 87),Z6758,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u109 Z2324 109),Z3572,(R (R (R Z4954 u22 22) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5132 u78 78) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1593 u23 23) u32 32),(R u124 Z2671 124),(R Z4100 u76 76)⟩,⟨⟨Z397,(R (R Z5410 u84 84) u112 112),Z397,Z397⟩,Z1956,Z2978,(R Z4464 u90 90)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5657 u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2155,Z3324,(R (R Z4801 u22 22) u91 91)⟩,⟨⟨(R u87 Z1195 87),(R Z6828 u64 64),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u109 Z2363 109),Z3672,(R (R (R Z4986 u76 76) u90 90) u112 112)⟩⟩,⟨⟨⟨Z180,(R Z5179 u78 78),Z180,Z180⟩,Z1678,(R u118 Z2773 118),(R Z4148 u78 78)⟩,⟨⟨Z472,(R (R Z5459 u22 22) u112 112),Z472,Z472⟩,Z2015,(R u124 (R u92 Z3087 92) 124),Z4532⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z5704 u91 91),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,(R u43 Z2224 43),Z3418,(R Z4837 u90 90)⟩,⟨⟨Z1254,Z7025,Z1254,Z1254⟩,(R u49 Z2492 49),Z3761,(R Z5040 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5076 u78 78) u84 84) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1381 u28 28),(R Z7282 u64 64),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u49 Z2531 49),Z3883⟩,⟨⟨(R Z298 u78 78),(R Z5247 u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1784,(R u87 Z2822 87),(R Z4236 u112 112)⟩,⟨⟨(R Z587 u16 16),(R (R Z5591 u90 90) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,Z2060,(R (R Z3179 u54 54) u64 64),(R Z4676 u112 112)⟩,⟨⟨(R Z1068 u23 23),(R Z5868 u112 112),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u45 Z2301 45),Z3500,(R (R Z4917 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5098 u22 22) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 Z1526 30),(R Z7487 u64 64),(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R u113 Z2604 113),Z4048⟩,⟨⟨Z348,(R (R Z5345 u84 84) u90 90),Z348,Z348⟩,Z1887,(R u113 Z2928 113),(R Z4364 u22 22)⟩,⟨⟨(R Z746 u16 16),(R Z5630 u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2094,(R u96 Z3294 96),(R (R Z4752 u78 78) u84 84)⟩,⟨⟨(R u87 Z1181 87),(R (R Z6778 u16 16) u64 64),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u109 Z2328 109),Z3598,(R (R Z4959 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5137 u78 78) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 (R u87 Z1606 87) 96),(R u118 (R u113 Z2708 113) 118),(R Z4116 u76 76)⟩,⟨⟨Z405,(R (R (R Z5438 u22 22) u90 90) u112 112),Z405,Z405⟩,(R Z1967 u54 54),(R Z2997 u90 90),(R Z4484 u91 91)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5676 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2201,Z3376,(R Z4807 u22 22)⟩,⟨⟨Z1220,(R Z6862 u64 64),Z1220,Z1220⟩,(R u45 (R u43 Z2394 43) 45),Z3708,(R (R Z4991 u76 76) u91 91)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5186 u78 78) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R u113 (R u65 Z1720 65) 113),(R u118 Z2778 118),(R Z4166 u78 78)⟩,⟨⟨Z485,(R Z5477 u22 22),Z485,Z485⟩,Z2021,(R u124 (R u92 Z3096 92) 124),Z4552⟩,⟨⟨(R Z959 u23 23),(R Z5743 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u107 Z2234 107),Z3436,(R Z4847 u91 91)⟩,⟨⟨Z1279,(R Z7066 u16 16),Z1279,Z1279⟩,(R u49 Z2503 49),Z3769,(R Z5046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5083 u78 78) u84 84) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1466,(R (R Z7306 u16 16) u64 64),Z1466,Z1466⟩,(R u113 Z2551 113),(R Z3926 u91 91)⟩,⟨⟨Z307,(R Z5263 u112 112),Z307,Z307⟩,(R u107 Z1827 107),(R u87 Z2833 87),Z4252⟩,⟨⟨(R u45 Z622 45),(R (R Z5596 u90 90) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,Z2066,(R Z3234 u64 64),(R Z4704 u112 112)⟩,⟨⟨(R u118 Z1125 118),Z6008,(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R u45 Z2311 45),Z3521,(R (R Z4924 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5116 u78 78) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u32 32),(R Z7732 u64 64),(R (R u30 (R Z1541 u22 22) 30) u32 32),(R (R u30 (R Z1541 u22 22) 30) u32 32)⟩,(R u113 Z2617 113),(R (R Z4070 u76 76) u90 90)⟩,⟨⟨Z357,(R (R Z5350 u84 84) u90 90),Z357,Z357⟩,(R u45 Z1904 45),Z2952,(R Z4428 u90 90)⟩,⟨⟨Z750,(R Z5639 u90 90),Z750,Z750⟩,(R Z2100 u112 112),(R u124 Z3301 124),(R Z4757 u78 78)⟩,⟨⟨(R u87 Z1185 87),Z6788,(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u45 Z2333 45),Z3613,(R (R Z4964 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5146 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u87 Z1613 87),(R u113 Z2720 113),(R (R Z4128 u78 78) u84 84)⟩,⟨⟨(R u1 Z414 1),(R (R Z5443 u22 22) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u118 Z1981 118),(R u124 (R u107 Z3028 107) 124),(R Z4497 u91 91)⟩,⟨⟨Z899,(R (R Z5693 u91 91) u112 112),Z899,Z899⟩,Z2205,Z3392,(R Z4827 u90 90)⟩,⟨⟨(R u87 Z1230 87),Z6872,(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u109 (R u107 Z2421 107) 109),Z3719,(R Z5003 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5209 u22 22) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1746,(R u118 Z2783 118),(R Z4182 u78 78)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5483 u22 22) u112 112),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z2046,(R u45 Z3108 45),(R Z4604 u112 112)⟩,⟨⟨Z992,Z5752,Z992,Z992⟩,(R u107 Z2241 107),Z3460,(R Z4896 u112 112)⟩,⟨⟨(R (R Z1304 u90 90) u91 91),(R Z7180 u16 16),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u113 Z2508 113),Z3830,(R (R Z5057 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5089 u22 22) u78 78) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1504,(R Z7351 u16 16),Z1504,Z1504⟩,(R u113 Z2556 113),Z3984⟩,⟨⟨Z328,(R Z5305 u112 112),Z328,Z328⟩,Z1838,(R (R Z2861 u54 54) u64 64),(R Z4292 u84 84)⟩,⟨⟨(R u109 Z659 109),(R Z5602 u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2078,Z3238,Z4732⟩,⟨⟨(R u118 Z1140 118),Z6725,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u109 Z2317 109),Z3553,(R (R (R Z4937 u22 22) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5125 u78 78) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1584,Z2660,(R Z4088 u76 76)⟩,⟨⟨(R Z378 u16 16),(R (R Z5359 u84 84) u91 91),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u109 Z1931 109),(R Z2970 u60 60),(R Z4448 u90 90)⟩,⟨⟨Z775,(R (R Z5645 u90 90) u112 112),Z775,Z775⟩,(R u109 (R u107 Z2129 107) 109),Z3317,(R Z4771 u90 90)⟩,⟨⟨(R u87 Z1191 87),(R Z6805 u64 64),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u45 Z2338 45),Z3637,(R (R Z4982 u76 76) u90 90)⟩⟩,⟨⟨⟨Z158,(R Z5171 u78 78),Z158,Z158⟩,(R u96 (R u92 Z1657 92) 96),(R u118 Z2764 118),(R (R Z4140 u78 78) u90 90)⟩,⟨⟨(R u65 Z446 65),(R (R Z5450 u22 22) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1991,(R u107 Z3042 107),(R Z4508 u91 91)⟩,⟨⟨Z907,(R (R Z5698 u91 91) u112 112),Z907,Z907⟩,(R u43 Z2216 43),Z3403,(R Z4832 u90 90)⟩,⟨⟨(R u87 Z1237 87),Z6934,(R u87 Z1237 87),(R u87 Z1237 87)⟩,(R (R Z2459 u16 16) u64 64),Z3756,(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5217 u22 22) u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,Z1768,Z2789,(R Z4196 u22 22)⟩,⟨⟨(R u43 Z519 43),(R Z5497 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,Z2050,(R u109 Z3139 109),Z4628⟩,⟨⟨Z999,Z5826,Z999,Z999⟩,(R u43 Z2247 43),Z3465,(R (R (R Z4906 u22 22) u76 76) u78 78)⟩,⟨⟨(R u30 Z1313 30),(R Z7201 u64 64),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u113 Z2513 113),Z3854,(R Z5062 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5072 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 Z1326 30),(R Z7271 u64 64),(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u113 Z2521 113),Z3875⟩,⟨⟨(R Z294 u78 78),(R (R Z5242 u90 90) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1780,Z2819,Z4220⟩,⟨⟨(R u107 Z556 107),(R Z5504 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,Z2057,(R u109 Z3150 109),(R Z4656 u112 112)⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R Z5856 u112 112),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,(R u124 (R u107 Z2276 107) 124),Z3493,(R (R Z4914 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5095 u22 22) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1516 u94 94),Z7406,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2586 49),Z4020⟩,⟨⟨(R u87 Z340 87),(R (R Z5326 u22 22) u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,Z1877,Z2893,(R (R Z4324 u22 22) u91 91)⟩,⟨⟨(R u30 Z688 30),(R Z5623 u90 90),(R u30 Z688 30),(R u30 Z688 30)⟩,Z2087,Z3262,(R Z4745 u76 76)⟩,⟨⟨(R u87 Z1178 87),Z6759,(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u109 Z2325 109),Z3575,(R (R Z4955 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5133 u78 78) u91 91) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 (R u87 Z1600 87) 96),Z2681,(R (R Z4104 u76 76) u112 112)⟩,⟨⟨Z400,(R (R (R Z5431 u22 22) u90 90) u91 91),Z400,Z400⟩,Z1961,(R u124 Z2983 124),(R Z4468 u90 90)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5658 u91 91) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2175,Z3325,(R Z4804 u22 22)⟩,⟨⟨(R u87 Z1196 87),Z6833,(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R (R Z2381 u78 78) u112 112),Z3680,(R (R Z4987 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5181 u78 78),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u49 (R u1 Z1688 1) 49),(R u118 Z2774 118),(R Z4156 u78 78)⟩,⟨⟨Z475,(R Z5460 u22 22),Z475,Z475⟩,Z2017,(R u124 (R u92 Z3091 92) 124),(R Z4536 u112 112)⟩,⟨⟨Z936,Z5726,Z936,Z936⟩,(R u43 Z2225 43),Z3432,(R Z4838 u91 91)⟩,⟨⟨Z1255,(R Z7037 u16 16),Z1255,Z1255⟩,(R u49 Z2493 49),Z3762,(R (R Z5042 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5077 u78 78) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1382 u28 28),(R Z7291 u64 64),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u49 Z2532 49),Z3884⟩,⟨⟨(R Z299 u78 78),(R Z5252 u91 91),(R Z299 u78 78),(R Z299 u78 78)⟩,(R u43 Z1789 43),(R u87 Z2823 87),Z4240⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5592 u90 90) u91 91),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,Z2062,(R Z3207 u94 94),Z4680⟩,⟨⟨(R u87 Z1070 87),Z6005,(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u45 Z2308 45),Z3503,(R (R Z4919 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5100 u22 22) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1529 30),(R Z7488 u64 64),(R u30 Z1529 30),(R u30 Z1529 30)⟩,(R u113 Z2605 113),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨Z353,(R (R Z5346 u84 84) u90 90),Z353,Z353⟩,Z1888,(R u113 Z2934 113),(R Z4368 u22 22)⟩,⟨⟨(R Z747 u16 16),(R Z5632 u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z2096 u112 112),(R u124 Z3295 124),(R (R Z4753 u22 22) u78 78)⟩,⟨⟨(R u87 Z1182 87),Z6779,(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u45 Z2330 45),Z3601,(R (R Z4960 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5142 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 (R u87 Z1607 87) 96),(R u118 (R u113 Z2714 113) 118),(R Z4120 u76 76)⟩,⟨⟨Z406,(R (R Z5439 u22 22) u90 90),Z406,Z406⟩,(R Z1969 u54 54),(R u43 Z3011 43),(R Z4488 u91 91)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5681 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2202,Z3378,(R (R Z4808 u22 22) u112 112)⟩,⟨⟨(R (R (R Z1222 u22 22) u23 23) u32 32),Z6863,(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,(R u45 (R u43 Z2395 43) 45),Z3710,(R (R Z4996 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5188 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u113 (R u65 Z1723 65) 113),(R u118 Z2780 118),(R Z4168 u78 78)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z5479 u22 22),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,Z2038,(R u124 (R u92 Z3098 92) 124),Z4592⟩,⟨⟨(R Z962 u23 23),(R Z5745 u112 112),(R Z962 u23 23),(R Z962 u23 23)⟩,(R u107 Z2238 107),Z3439,(R Z4854 u112 112)⟩,⟨⟨Z1299,(R (R Z7067 u16 16) u64 64),Z1299,Z1299⟩,(R u49 Z2505 49),Z3773,(R (R Z5049 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5084 u78 78) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1467 30),(R (R Z7319 u16 16) u64 64),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u118 (R u113 Z2553 113) 118),Z3930⟩,⟨⟨Z309,Z5266,Z309,Z309⟩,(R u107 Z1828 107),Z2834,(R (R Z4264 u84 84) u90 90)⟩,⟨⟨(R u45 Z628 45),(R (R Z5597 u90 90) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,Z2067,(R Z3235 u64 64),(R Z4708 u112 112)⟩,⟨⟨(R u118 Z1128 118),(R Z6172 u16 16),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R u45 Z2312 45),Z3522,(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5121 u78 78) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u30 (R Z1544 u22 22) 30),(R Z7841 u64 64),(R u30 (R Z1544 u22 22) 30),(R u30 (R Z1544 u22 22) 30)⟩,Z2628,(R (R Z4072 u76 76) u90 90)⟩,⟨⟨Z360,(R (R Z5351 u84 84) u90 90),Z360,Z360⟩,(R u45 Z1905 45),Z2963,(R Z4436 u90 90)⟩,⟨⟨Z772,(R Z5641 u90 90),Z772,Z772⟩,(R Z2101 u112 112),(R u124 (R u96 Z3303 96) 124),(R Z4762 u78 78)⟩,⟨⟨(R u87 Z1187 87),Z6794,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 Z2334 45),Z3620,(R (R Z4965 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5147 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1614,(R u113 Z2726 113),(R (R Z4130 u22 22) u78 78)⟩,⟨⟨Z429,(R (R Z5446 u22 22) u91 91),Z429,Z429⟩,(R u118 Z1986 118),(R u124 (R u107 Z3031 107) 124),(R Z4498 u91 91)⟩,⟨⟨(R Z904 u22 22),(R Z5694 u91 91),(R Z904 u22 22),(R Z904 u22 22)⟩,(R u43 Z2212 43),Z3394,(R Z4829 u90 90)⟩,⟨⟨(R u87 Z1231 87),(R Z6873 u64 64),(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R Z2456 u64 64),Z3733,(R Z5004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5210 u22 22) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1754,(R u118 Z2784 118),(R Z4184 u78 78)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z5487 u22 22),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,Z2047,(R u45 Z3121 45),Z4616⟩,⟨⟨Z993,(R Z5809 u112 112),Z993,Z993⟩,(R u43 Z2243 43),Z3462,Z4903⟩,⟨⟨(R Z1305 u90 90),(R Z7185 u16 16),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u113 Z2509 113),Z3831,(R (R Z5058 u22 22) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5090 u22 22) u78 78) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1509,(R (R Z7376 u16 16) u64 64),Z1509,Z1509⟩,(R u113 Z2557 113),(R Z3998 u90 90)⟩,⟨⟨Z331,(R (R (R Z5314 u22 22) u84 84) u90 90),Z331,Z331⟩,Z1841,(R Z2865 u64 64),(R (R Z4296 u84 84) u112 112)⟩,⟨⟨(R u109 Z660 109),(R (R Z5603 u90 90) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,Z2079,Z3252,(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R Z1142 u94 94),Z6742,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u109 Z2320 109),Z3555,(R (R (R Z4939 u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5126 u78 78) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1585,(R u124 Z2662 124),(R Z4092 u76 76)⟩,⟨⟨(R Z379 u16 16),(R (R Z5361 u84 84) u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1939,Z2971,(R (R Z4452 u90 90) u112 112)⟩,⟨⟨Z776,(R (R Z5646 u90 90) u112 112),Z776,Z776⟩,(R u109 (R u107 Z2139 107) 109),Z3318,Z4782⟩,⟨⟨(R u87 Z1192 87),Z6812,(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u45 Z2339 45),Z3639,(R (R Z4983 u76 76) u90 90)⟩⟩,⟨⟨⟨Z159,(R Z5176 u78 78),Z159,Z159⟩,(R u96 (R u92 Z1668 92) 96),(R u118 Z2769 118),(R (R Z4142 u78 78) u91 91)⟩,⟨⟨(R u65 Z449 65),(R (R Z5452 u22 22) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1997,(R u124 Z3079 124),(R Z4512 u91 91)⟩,⟨⟨(R Z908 u22 22),(R (R Z5700 u91 91) u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,(R u43 Z2218 43),Z3412,(R (R Z4833 u90 90) u112 112)⟩,⟨⟨(R u96 Z1241 96),Z6941,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R (R Z2460 u16 16) u64 64),Z3758,(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z5221 u22 22),(R Z272 u22 22),(R Z272 u22 22)⟩,Z1770,Z2795,(R Z4204 u90 90)⟩,⟨⟨(R u43 Z521 43),(R Z5498 u22 22),(R u43 Z521 43),(R u43 Z521 43)⟩,Z2051,(R u109 Z3141 109),Z4636⟩,⟨⟨Z1001,Z5827,Z1001,Z1001⟩,(R u43 Z2249 43),Z3467,(R (R (R Z4908 u76 76) u78 78) u90 90)⟩,⟨⟨(R u30 Z1314 30),Z7227,(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u113 Z2515 113),Z3861,(R Z5067 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16011 ok16011)
