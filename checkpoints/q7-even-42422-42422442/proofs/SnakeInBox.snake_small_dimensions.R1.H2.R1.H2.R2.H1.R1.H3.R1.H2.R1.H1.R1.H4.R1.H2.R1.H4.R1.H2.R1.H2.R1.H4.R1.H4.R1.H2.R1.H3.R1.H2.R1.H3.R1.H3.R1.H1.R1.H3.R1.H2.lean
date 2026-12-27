import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s14129 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1008911876090232890) (lf 90119) (lf 90119)) (lf 61026184060971) (lf 12618104419557378146326) (lf 123158389325864)) (node (node (lf 11745353871) (lf 87970326347788) (lf 11745353871) (lf 11745353871)) (lf 101717107957911) (lf 16040911047) (lf 918841539252813888)) (node (node (lf 119309428007061) (lf 6567806592340562624548) (lf 119309428007061) (lf 119309428007061)) (lf 4228243487) (lf 925761) (lf 7084369466302363254814)) (node (node (lf 127005875364007) (lf 7674674294856513683506) (lf 127005875364007) (lf 127005875364007)) (lf 8560262142083443769480) (lf 3424599) (lf 9150666019036560490540))) (node (node (node (lf 4630585349) (lf 9150593972437638709312) (lf 4630585349) (lf 4630585349)) (lf 105015240155303) (lf 8120901657) (lf 95668450787374)) (node (node (lf 11879587977) (lf 1071944681774759950) (lf 11879587977) (lf 11879587977)) (lf 31339772813353) (lf 1117020816129425608) (lf 1008918479804039244)) (node (node (lf 1288063580369010710) (lf 8781451909986754379812) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 106115691389105) (lf 3359007) (lf 864791188308672552)) (node (lf 57727649128485) (lf 12322920481182758551566) (lf 3408249) (lf 954858784151781422))) (node (node (node (lf 11208351879) (lf 9150666047623862812768) (lf 11208351879) (lf 11208351879)) (lf 11879702701) (lf 6510321741) (lf 1008901984982138926)) (node (node (lf 10268876933) (lf 7010591491709087449108) (lf 10268876933) (lf 10268876933)) (lf 136352328261814) (lf 131407076245678) (lf 864774695634141208)) (node (node (lf 123708011454623) (lf 7674638259462424887334) (lf 123708011454623) (lf 123708011454623)) (lf 8412670172896167502018) (lf 3211569) (lf 7084369473998944649260)) (node (lf 33538393350187) (lf 62127843418185) (lf 774708756306296856) (lf 8855392014166615818286))) (node (node (node (lf 9887797121270128132100) (lf 6789194527430081380360) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 31339638579237) (lf 1892547) (lf 1008913531129298998)) (node (node (lf 12282159239) (lf 1071953479075741744) (lf 12282159239) (lf 12282159239)) (lf 1423172670715232300) (lf 16712130743) (lf 8265006119719660945432)) (node (node (lf 1466531) (lf 801734196187250730) (lf 1466531) (lf 1466531)) (lf 44535120453641) (lf 3408201) (lf 7527172396562072010796)) (node (lf 59927477723173) (lf 16174948553) (lf 107212987334686) (lf 1080973869248479284)))) (node (node (node (node (lf 1335429) (lf 1117015860944044090) (lf 1335429) (lf 1335429)) (lf 34637770743847) (lf 2023623) (lf 878301994438541356)) (node (node (lf 96217938911367) (lf 738667308729532428) (lf 96217938911367) (lf 96217938911367)) (lf 101717107859607) (lf 9076870068535266164902) (lf 954870336271843392)) (node (node (lf 7969822190145161576596) (lf 765702103854563364) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642808479) (lf 3350935) (lf 94561490010152)) (node (node (lf 1035927981061849222) (lf 97863783120946) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 59928551661581) (lf 3359067) (lf 927837185984856110))) (node (node (node (lf 10000343173) (lf 8855355999663247949896) (lf 10000343173) (lf 10000343173)) (lf 131403384971431) (lf 15101272265) (lf 95668450836526)) (node (node (lf 936845490254889100) (lf 828750302298963988) (lf 936845490254889100) (lf 936845490254889100)) (lf 31339772715033) (lf 7449960491) (lf 1008919579315667022)) (node (node (lf 87971601760398) (lf 855774093315112996) (lf 87971601760398) (lf 87971601760398)) (lf 106115624272032) (lf 3490079) (lf 1080987063388209192)) (node (lf 1400875) (lf 114363102445710) (lf 3506553) (lf 7527172397661583638574))) (node (node (node (lf 40134926082057) (lf 6125057697579801018376) (lf 40134926082057) (lf 40134926082057)) (lf 16174686383) (lf 15101264080) (lf 1116988376039227438)) (node (node (lf 1237015) (lf 792723705108496420) (lf 1237015) (lf 1237015)) (lf 34638710399019) (lf 132507124957392) (lf 7822194189957278826520)) (node (node (lf 1581217) (lf 828753594928267302) (lf 1581217) (lf 1581217)) (lf 8412670172895966150788) (lf 3424567) (lf 9150404810258172526636)) (node (lf 24741897609229) (lf 132505178595533) (lf 107212584730648) (lf 1008906378532012084))) (node (node (node (lf 1155205) (lf 7674674271766769500168) (lf 1155205) (lf 1155205)) (lf 29140480991253) (lf 7047258149) (lf 105564055535674)) (node (node (lf 10330428896601853558792) (lf 107762877497404) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35738356211743) (lf 16712130745) (lf 6715389548831227346974)) (node (node (lf 88255274414894044227608610) (lf 936842186350624810) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 99135754527527676485877828) (lf 3440973) (lf 9150485875051465343020)) (node (lf 97318390292621) (lf 942163) (lf 864780749256523806) (lf 1080980466318344244)))) (node (node (node (node (lf 1597575) (lf 8855355995265201438784) (lf 1597575) (lf 1597575)) (lf 61027123585067) (lf 1777753) (lf 1008900880973791267)) (node (node (lf 14026924173) (lf 765688906493804556) (lf 14026924173) (lf 14026924173)) (lf 7010591510958326464662) (lf 66528037642313) (lf 1116998271643877440)) (node (node (lf 10805747853) (lf 7674638258362913259556) (lf 10805747853) (lf 10805747853)) (lf 864796144030826654) (lf 3178765) (lf 954857684640038952)) (node (node (lf 22542605918217) (lf 855785088431390776) (lf 22542605918217) (lf 22542605918217)) (lf 114362968211596) (lf 3408225) (lf 1116988373152989230))) (node (node (node (lf 13221601413) (lf 9150666034429723279432) (lf 13221601413) (lf 13221601413)) (lf 105015105872015) (lf 14564270233) (lf 900815593925050414)) (node (node (lf 12013707411) (lf 6567788569145960087572) (lf 12013707411) (lf 12013707411)) (lf 31339638497305) (lf 7584210991) (lf 1080980471888609364)) (node (node (lf 10805829785) (lf 8560145024297365651492) (lf 10805829785) (lf 10805829785)) (lf 565315) (lf 3227941) (lf 8855220876281263800364)) (node (lf 90068884478223274941366282) (lf 1712209) (lf 3416479) (lf 9150485876150976970798))) (node (node (node (lf 13490135177) (lf 7674584199774221926408) (lf 13490135177) (lf 13490135177)) (lf 16174817457) (lf 123709555343520) (lf 123156241842228)) (node (node (lf 10268893331) (lf 855775199403425830) (lf 10268893331) (lf 10268893331)) (lf 32439015923739) (lf 1666396741031313458) (lf 783709901536215064)) (node (node (lf 15100813465) (lf 7231979452087373643814) (lf 15100813465) (lf 15100813465)) (lf 13893181639) (lf 3522875) (lf 1080958476085575724)) (node (lf 59926403964941) (lf 15101206735) (lf 927848735823216664) (lf 131948912001076))) (node (node (node (lf 13758472325) (lf 8560145008904202862600) (lf 13758472325) (lf 13758472325)) (lf 11363464596172608667668) (lf 1876133) (lf 113262784528442)) (node (node (lf 10330573028832560971784) (lf 1044942876427747396) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 34638576148511) (lf 1121531562716496056) (lf 8264916051025648255006)) (node (node (lf 125355869642914) (lf 801737494722134064) (lf 125355869642914) (lf 125355869642914)) (lf 128106595147973) (lf 3211601) (lf 7822347323339725979692)) (node (lf 792728653582860428) (lf 12544200349672429731860) (lf 1080971123556745246) (lf 864791188308705334)))) (node (node (node (node (lf 1335443) (lf 8265096213702441074752) (lf 1335443) (lf 1335443)) (lf 97318524510375) (lf 5973385241) (lf 1080958479508570156)) (node (node (lf 14026907785) (lf 801717706734059532) (lf 14026907785) (lf 14026907785)) (lf 9076653869361651826838) (lf 136905372803303) (lf 1008916280780783688)) (node (node (lf 1212556) (lf 7010564478907416199204) (lf 1212556) (lf 1212556)) (lf 35738356228145) (lf 3424537) (lf 95661001654312)) (node (node (lf 57727649128487) (lf 130849266565180) (lf 57727649128487) (lf 57727649128487)) (lf 61028197556295) (lf 3482023) (lf 8855256906177794457646))) (node (node (node (lf 2617368583) (lf 9150666036628746534988) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 679963) (lf 927837191689322542)) (node (node (lf 46732801155093) (lf 792714902304587796) (lf 46732801155093) (lf 46732801155093)) (lf 136902151184567) (lf 132507192058031) (lf 1117024662070427760)) (node (node (lf 106113677910169) (lf 6567806593440074252326) (lf 106113677910169) (lf 106113677910169)) (lf 46734412161093) (lf 3195179) (lf 1008900880973856812)) (node (lf 94569476931722) (lf 53331750412361) (lf 3473791) (lf 9150503890549486485550))) (node (node (node (lf 9597722763) (lf 7010510420318724866056) (lf 9597722763) (lf 9597722763)) (lf 100067571941522) (lf 106994141370981130044981282) (lf 107214597996598)) (node (node (lf 10671546515) (lf 1071950180540858410) (lf 10671546515) (lf 10671546515)) (lf 35738222026797) (lf 991351) (lf 9150368770466037219352)) (node (node (lf 352291) (lf 7010555475006696325162) (lf 352291) (lf 352291)) (lf 13893165191) (lf 3440961) (lf 7822284272944942678060)) (node (lf 33538393350157) (lf 132506252353741) (lf 1116999920173121560) (lf 954868679756480564))) (node (node (node (lf 9961593105863866925062) (lf 936823496532164616) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 93696104730989123407855638) (lf 16040927463) (lf 131952334995514)) (node (node (lf 101715631349911) (lf 7010510435711887654948) (lf 101715631349911) (lf 101715631349911)) (lf 4228341791) (lf 991345) (lf 7084333437505344225310)) (node (node (lf 88858040197222780681601030) (lf 96764271493168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8560262142083443769540) (lf 3473749) (lf 8855392013067104190508)) (node (lf 1433647) (lf 729159) (lf 95668450738216) (lf 8855355989767643299894))))) (node (node (node (node (node (lf 1106053) (lf 1080969471201902650) (lf 1106053) (lf 1106053)) (lf 26941189316623) (lf 1777863) (lf 783720904101576748)) (node (node (lf 13892837519) (lf 6272631652368769122316) (lf 13892837519) (lf 13892837519)) (lf 135802102669491) (lf 16040911015) (lf 927847087293972544)) (node (node (lf 119309428072601) (lf 765702100633337892) (lf 119309428072601) (lf 119309428072601)) (lf 106115691372719) (lf 794689) (lf 8855256897381701435422)) (node (node (lf 819750800901554310) (lf 8781478939281100046386) (lf 819750800901554310) (lf 819750800901554310)) (lf 8560262142083443753096) (lf 3473751) (lf 864786790262145070))) (node (node (node (lf 2483134469) (lf 9150666030031676768320) (lf 2483134469) (lf 2483134469)) (lf 97318524477583) (lf 15101272277) (lf 107214061076526)) (node (node (lf 14027071625) (lf 747675607495917582) (lf 14027071625) (lf 14027071625)) (lf 31339772813337) (lf 1117024664621465800) (lf 1080976073842098252)) (node (node (lf 1288063580369010702) (lf 7010591500505180471332) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 106115691323553) (lf 3408159) (lf 1080963973643681832)) (node (lf 57728185999397) (lf 12322920481182758518798) (lf 3424633) (lf 1116988373153038382))) (node (node (node (lf 11208417415) (lf 7674476113383164837896) (lf 11208417415) (lf 11208417415)) (lf 132503030849709) (lf 6241820749) (lf 1008913530592428078)) (node (node (lf 14295441557) (lf 855765297222090772) (lf 14295441557) (lf 14295441557)) (lf 136351858475160) (lf 1974385) (lf 6715389545532692463640)) (node (node (lf 1319065) (lf 8560081975002093977638) (lf 1319065) (lf 1319065)) (lf 7822338331541218279556) (lf 3391797) (lf 7822239236948668891180)) (node (lf 26941055131661) (lf 62128917192781) (lf 878296495538143256) (lf 9150539919346505515054))) (node (node (node (lf 1155211) (lf 7674638242969750470664) (lf 1155211) (lf 1155211)) (lf 31339638579221) (lf 1892515) (lf 1080963977066709046)) (node (node (lf 6715326495144419672198) (lf 828760198708920370) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1564735) (lf 2039929) (lf 8855301930079440338968)) (node (node (lf 1351717) (lf 801734199408476202) (lf 1351717) (lf 1351717)) (lf 57729259986953) (lf 3457353) (lf 7822320301741961707564)) (node (lf 59926403915789) (lf 16175079633) (lf 819744752982736926) (lf 1080976068271767604)))) (node (node (node (node (lf 1597573) (lf 8855337980866691924032) (lf 1597573) (lf 1597573)) (lf 25841409253391) (lf 1630359) (lf 94568939208748)) (node (node (lf 7600842271574514024582) (lf 738667311950757900) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 105015642841255) (lf 1908841) (lf 1008911880586788928)) (node (node (lf 7969822190145161576584) (lf 8781415881189735350308) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105565935550638) (lf 3482023) (lf 819749693805658152)) (node (node (lf 8486322024707295297670) (lf 1071954575231516722) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 100344827939109294114947140) (lf 3391835) (lf 954858784151732270))) (node (node (node (lf 11074084997) (lf 8265069196502723313736) (lf 11074084997) (lf 11074084997)) (lf 105015105904783) (lf 16711950553) (lf 107214061125678)) (node (node (lf 936845490254889096) (lf 6567779561946705330196) (lf 936845490254889096) (lf 936845490254889096)) (lf 66524279136297) (lf 62129722466349) (lf 1080977173353726030)) (node (node (lf 104464343359638) (lf 936838887815741476) (lf 104464343359638) (lf 104464343359638)) (lf 106115624206496) (lf 3522847) (lf 783720896652492844)) (node (lf 32438747504683) (lf 130855844044942) (lf 3539321) (lf 7600959373956556062766))) (node (node (node (lf 10268778631) (lf 6493992579054663139336) (lf 10268778631) (lf 10268778631)) (lf 12953460909) (lf 123709555343520) (lf 1116999921649516590)) (node (node (lf 2080579607) (lf 828752502127525924) (lf 2080579607) (lf 2080579607)) (lf 33539064487979) (lf 132507124957360) (lf 8264916047727113371672)) (node (node (lf 1843361) (lf 7674674288259443916838) (lf 1843361) (lf 1843361)) (lf 1630279) (lf 3506487) (lf 864785690750566444)) (node (lf 59926403964965) (lf 132505178595529) (lf 864780748853870616) (lf 1080963973643681844))) (node (node (node (lf 1417357) (lf 936823494652952584) (lf 1417357) (lf 1417357)) (lf 33538930286629) (lf 7315693605) (lf 107215269134394)) (node (node (lf 10330573028832560988180) (lf 10738303036) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 4362592311) (lf 16712016089) (lf 774706001218994206)) (node (node (lf 88255274378863047984037892) (lf 93465736609834) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 99135164195684672269221896) (lf 3457357) (lf 8265060173910305767468)) (node (lf 95119232770189) (lf 1744981) (lf 878307491057238046) (lf 1080987063388209204)))) (node (node (node (node (lf 1204363) (lf 9150503900445091135552) (lf 1204363) (lf 1204363)) (lf 61026049810447) (lf 6510288981) (lf 1008900885470511148)) (node (node (lf 14026924169) (lf 765688909715030028) (lf 14026924169) (lf 14026924169)) (lf 9076653869361651925158) (lf 66528037642281) (lf 1116999922857476160)) (node (node (lf 10738630796) (lf 8560081973902582349860) (lf 10738630796) (lf 10738630796)) (lf 105015575691422) (lf 3293455) (lf 1008900880973791272)) (node (node (lf 57727112241189) (lf 1071957873766400056) (lf 57727112241189) (lf 57727112241189)) (lf 13960323212) (lf 3440993) (lf 7379517380278345973806))) (node (node (node (lf 11074183301) (lf 8265069198701746569292) (lf 11074183301) (lf 11074183301)) (lf 131404458746023) (lf 16711884953) (lf 900827139535339566)) (node (node (lf 12013723795) (lf 6494019607249497178132) (lf 12013723795) (lf 12013723795)) (lf 66524279119913) (lf 62129856700463) (lf 1117009268907638868)) (node (node (lf 1319071) (lf 855774096402137124) (lf 1319071) (lf 1319071)) (lf 1614019) (lf 3162407) (lf 9150368781461153497132)) (node (lf 90068884532266470469812234) (lf 44535523156041) (lf 3359103) (lf 7600977388355065577518))) (node (node (node (lf 900803497552822404) (lf 8560027915313891016712) (lf 900803497552822404) (lf 900803497552822404)) (lf 32439284441139) (lf 843877) (lf 123158389325876)) (node (node (lf 10671562903) (lf 1071947981517602854) (lf 10671562903) (lf 10671562903)) (lf 11584834534455804051482) (lf 2040037) (lf 783709901938868248)) (node (node (lf 15101075617) (lf 8560145025396877279270) (lf 15101075617) (lf 15101075617)) (lf 15503794375) (lf 3178813) (lf 1116987273641410604)) (node (lf 33538393350181) (lf 16174948559) (lf 954870333587488792) (lf 900825483422728244))) (node (node (node (lf 13758734477) (lf 7674728314962298044424) (lf 13758734477) (lf 13758734477)) (lf 1499191) (lf 15369543845) (lf 116561319460922)) (node (node (lf 88520954929301) (lf 1044949473497514064) (lf 88520954929301) (lf 88520954929301)) (lf 4228341815) (lf 974959) (lf 8855211861385427648542)) (node (node (lf 125355399856260) (lf 7674674293757002055728) (lf 125355399856260) (lf 125355399856260)) (lf 128107132035271) (lf 3375445) (lf 8265069181109560524844)) (node (lf 96768634470540) (lf 12544182333624451366932) (lf 1116999920575774750) (lf 1080963973643714614)))) (node (node (node (node (lf 1597587) (lf 8855392024062220468288) (lf 1597587) (lf 1597587)) (lf 105015240155307) (lf 6510288969) (lf 1080971124496269356)) (node (node (lf 11879587981) (lf 855760899175579660) (lf 11879587981) (lf 11879587981)) (lf 9076653868811560468630) (lf 136904835915977) (lf 1117002671837872200)) (node (node (lf 10738630796) (lf 7231925407792333471780) (lf 10738630796) (lf 10738630796)) (lf 4362575929) (lf 3473689) (lf 819750793317302312)) (node (node (lf 57727112241161) (lf 7674728344649111994430) (lf 57727112241161) (lf 57727112241161)) (lf 61028197523471) (lf 3391859) (lf 9150404811357684154414))) (node (node (node (lf 9597689991) (lf 8855446074954330406990) (lf 9597689991) (lf 9597689991)) (lf 11215908654132681343016) (lf 614427) (lf 927848737299611694)) (node (node (lf 10268876947) (lf 6789203541226405904404) (lf 10268876947) (lf 10268876947)) (lf 136901614297241) (lf 132507191861423) (lf 6346391613663047041048)) (node (node (lf 123705863954585) (lf 6789167522324991524902) (lf 123705863954585) (lf 123705863954585)) (lf 97926681079912863791333380) (lf 3309867) (lf 1080958476085526572)) (node (lf 95668988559498) (lf 62127843434569) (lf 3506559) (lf 8265069182209072152622))) (node (node (node (lf 11476770955) (lf 7674593206973476683784) (lf 11476770955) (lf 11476770955)) (lf 12013813906) (lf 1892581) (lf 864791194952532022)) (node (node (lf 12282159251) (lf 96767761154096) (lf 12282159251) (lf 12282159251)) (lf 33539064504365) (lf 8121147447) (lf 1080947480969248792)) (node (node (lf 1351843) (lf 7674638261661448142890) (lf 1351843) (lf 1351843)) (lf 1646665) (lf 3547567) (lf 8265006130714777223212)) (node (lf 59927477755949) (lf 15101206733) (lf 107212987236382) (lf 1008911876090232884))) (node (node (node (lf 10671480971) (lf 8781587002582412951560) (lf 10671480971) (lf 10671480971)) (lf 93696104730989123407757334) (lf 16577798375) (lf 131954482479162)) (node (node (lf 101715631349909) (lf 7674593222366639472676) (lf 101715631349909) (lf 101715631349909)) (lf 34638307647519) (lf 991329) (lf 864777994169122846)) (node (node (lf 88859811120685952419553314) (lf 828760191998033970) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 7969930299079227113608) (lf 3539285) (lf 9150539918246993887276)) (node (lf 26941189349415) (lf 729111) (lf 107214061027368) (lf 8855392018564662329398))))) (node (node (node (node (node (lf 1138821) (lf 1116998268757737530) (lf 1138821) (lf 1138821)) (lf 34637904994319) (lf 2023641) (lf 94568939159596)) (node (node (lf 13892968591) (lf 6493992581253686394892) (lf 13892968591) (lf 13892968591)) (lf 105015777091751) (lf 16577781927) (lf 927848738507571264)) (node (node (lf 6789122479188201341064) (lf 7010528450110397169700) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115691372703) (lf 3187075) (lf 864777994169171998)) (node (node (lf 1035927981531652258) (lf 855781789896507442) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 5302231115) (lf 3490135) (lf 900815587817979950))) (node (node (node (lf 2483200005) (lf 7600977402648716738632) (lf 2483200005) (lf 2483200005)) (lf 131403519221927) (lf 14564368585) (lf 819750800632234030)) (node (node (lf 792721504878035080) (lf 765690006005432334) (lf 792721504878035080) (lf 792721504878035080)) (lf 66524279136309) (lf 1117024664621449416) (lf 1117004870861127756)) (node (node (lf 1288063580368977934) (lf 7674674287159932289060) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 106115288670369) (lf 3440927) (lf 1008911876090232872)) (node (lf 57727112224777) (lf 12322920480632667160590) (lf 3449251) (lf 8265006131814288850990))) (node (node (node (lf 13356032135) (lf 7674485120582419595272) (lf 13356032135) (lf 13356032135)) (lf 12953460911) (lf 1843297) (lf 1080959579020197934)) (node (node (lf 14295408773) (lf 936830091722719252) (lf 14295408773) (lf 14295408773)) (lf 136352328261784) (lf 62129856946225) (lf 774702702684110872)) (node (node (lf 12953329817) (lf 6789203551122010554406) (lf 12953329817) (lf 12953329817)) (lf 8412634141899923931268) (lf 3359031) (lf 8264961094718503436332)) (node (lf 59926672416811) (lf 62128917192777) (lf 878297595049787416) (lf 9150593962542034059310))) (node (node (node (lf 11610988683) (lf 8560081958509419560968) (lf 11610988683) (lf 11610988683)) (lf 33538661834789) (lf 1597603) (lf 1080971125167358006)) (node (node (lf 1253401) (lf 855781796473192498) (lf 1253401) (lf 1253401)) (lf 35738356244511) (lf 8121147497) (lf 774706000279437342)) (node (node (lf 29140078370853) (lf 828755793951522858) (lf 29140078370853) (lf 29140078370853)) (lf 44535120437257) (lf 3375437) (lf 8265042159511796252716)) (node (lf 59927477723149) (lf 8855446076609906966728) (lf 878301993499017246) (lf 1008919572671742004)))) (node (node (node (node (lf 1138823) (lf 9150485886046581620800) (lf 1138823) (lf 1138823)) (lf 61026049810471) (lf 2023575) (lf 864785697394393132)) (node (node (lf 9597722761) (lf 6494019602851450667020) (lf 9597722761) (lf 9597722761)) (lf 105015642841239) (lf 66527500754985) (lf 1008913531800387648)) (node (node (lf 7969822190145161560200) (lf 792723698397610020) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105565935550622) (lf 3514795) (lf 94561892663336)) (node (node (lf 26940786663461) (lf 855781792983531570) (lf 26940786663461) (lf 26940786663461)) (lf 100344237589254090412032012) (lf 3318163) (lf 1008901980485484590))) (node (node (node (lf 10000375941) (lf 8855365006862502707272) (lf 10000375941) (lf 10000375941)) (lf 131404458746027) (lf 15101272217) (lf 864786796906020910)) (node (node (lf 936845490254872712) (lf 7010501419716539875348) (lf 936845490254872712) (lf 936845490254872712)) (lf 35737953542185) (lf 1957999) (lf 1117005970372755534)) (node (node (lf 104464343359630) (lf 90167201726500) (lf 104464343359630) (lf 104464343359630)) (lf 869299194036617376) (lf 3178789) (lf 783720897055146028)) (node (lf 90067113590792198824411146) (lf 1071971074416623758) (lf 3187075) (lf 8265042160611307880494))) (node (node (node (lf 10268778629) (lf 6789140484234552836104) (lf 10268778629) (lf 10268778629)) (lf 132504104607917) (lf 15101264032) (lf 105564055535668)) (node (node (lf 3691192343) (lf 90170691387428) (lf 3691192343) (lf 3691192343)) (lf 33539064487963) (lf 1085498367650955440) (lf 8855211858086892765208)) (node (node (lf 15101075617) (lf 828753598149492774) (lf 15101075617) (lf 15101075617)) (lf 5302198343) (lf 3522871) (lf 927836086473277484)) (node (lf 33538124898317) (lf 14027448521) (lf 878307490654584856) (lf 112155286782004))) (node (node (node (lf 1679501) (lf 7231979435594699227144) (lf 1679501) (lf 1679501)) (lf 31339638464533) (lf 1908965) (lf 109964249595962)) (node (node (lf 84628054252196339615170568) (lf 1044939577892864062) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 4362592303) (lf 16712016057) (lf 7379472335485979164702)) (node (node (lf 88255274414894044026257412) (lf 1071950177185005610) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 99135754527527676485877768) (lf 3359055) (lf 8855355984270085161004)) (node (lf 97318390243469) (lf 12544200349672429731908) (lf 927848736225869854) (lf 1117015860944044084)))) (node (node (node (node (lf 1335435) (lf 8855365002464456196160) (lf 1335435) (lf 1335435)) (lf 61026049777679) (lf 5973385289) (lf 1008900880973979692)) (node (node (lf 14027202703) (lf 792710504258076684) (lf 14027202703) (lf 14027202703)) (lf 9076653869361651925142) (lf 62129453998121) (lf 918844288233209928)) (node (node (lf 1310868) (lf 792723701618835492) (lf 1310868) (lf 1310868)) (lf 1581121) (lf 3375385) (lf 1080958476085461032)) (node (node (lf 31339370061863) (lf 104460852903996) (lf 31339370061863) (lf 31339370061863)) (lf 13758922892) (lf 3514795) (lf 7600878309163263246382))) (node (node (node (lf 13221666949) (lf 8855365009061525962828) (lf 13221666949) (lf 13221666949)) (lf 131403384938639) (lf 761931) (lf 918829992434565166)) (node (node (lf 97866602414227) (lf 765693304540315668) (lf 97866602414227) (lf 97866602414227)) (lf 66524279119897) (lf 7449731119) (lf 1080987068958376032)) (node (node (lf 12953329823) (lf 8560226089090658467876) (lf 12953329823) (lf 12953329823)) (lf 1630403) (lf 3211559) (lf 819749693805723692)) (node (lf 95669055742114) (lf 53331750412365) (lf 3383707) (lf 8265060175009817395246))) (node (node (node (lf 2885787659) (lf 6494001586253917896712) (lf 2885787659) (lf 2885787659)) (lf 100067571941522) (lf 876645) (lf 131952334995508)) (node (node (lf 10268893319) (lf 93469226270762) (lf 10268893319) (lf 10268893319)) (lf 11584834533905444192282) (lf 2040021) (lf 8264925054926368129048)) (node (node (lf 303139) (lf 8560226090190170095654) (lf 303139) (lf 303139)) (lf 13490512007) (lf 3244349) (lf 7379562415175108132908)) (node (lf 26941055082509) (lf 132505178579145) (lf 1008913529116033048) (lf 918839882200645684))) (node (node (node (lf 1171471) (lf 8560172030501967134728) (lf 1171471) (lf 1171471)) (lf 34638441930791) (lf 7047274535) (lf 123156241842234)) (node (node (lf 84122774184073) (lf 6494001601647080685604) (lf 84122774184073) (lf 84122774184073)) (lf 34638576082975) (lf 909375) (lf 9150359766565317345310)) (node (node (lf 1026915284114751620) (lf 855780690384879664) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 128107668906181) (lf 3391829) (lf 9150512896649229615148)) (node (lf 95119165653132) (lf 14295802005) (lf 94568939094056) (lf 8855301946572114755638)))) (node (node (node (node (lf 7158066364012550996100) (lf 9150539929242110165056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 97318524510351) (lf 6510288921) (lf 1116987276527599660)) (node (node (lf 14027071629) (lf 76973062193164) (lf 14027071629) (lf 14027071629)) (lf 1515577) (lf 136905372803273) (lf 927853686511222860)) (node (node (lf 1302559) (lf 7674647265562168016932) (lf 1302559) (lf 1302559)) (lf 4362543153) (lf 3490073) (lf 95661404307496)) (node (lf 31339370061861) (lf 12322920481182758551622) (lf 3252619) (lf 864786790262194222))) (node (node (node (lf 10134560903) (lf 9150666037728258162766) (lf 10134560903) (lf 10134560903)) (lf 91882494649641645491191848) (lf 1558296054108602394) (lf 954858789453594670)) (node (node (lf 117108257235091) (lf 7010564470111323176980) (lf 117108257235091) (lf 117108257235091)) (lf 136902151184537) (lf 131407143362735) (lf 774702701744554008)) (node (node (lf 12953329823) (lf 765703200144965670) (lf 12953329823) (lf 12953329823)) (lf 125907840344261) (lf 3326251) (lf 1116987273641361452)) (node (lf 1417261) (lf 62128917192783) (lf 3539327) (lf 8855364992568851546158))) (node (node (node (lf 11476787339) (lf 8560036922513145774088) (lf 11476787339) (lf 11476787339)) (lf 100067571941522) (lf 1876163) (lf 878307492667850806)) (node (node (lf 10671546503) (lf 882802294725836848) (lf 10671546503) (lf 10671546503)) (lf 35738221977645) (lf 974903) (lf 7084369463003828371480)) (node (node (lf 1368227) (lf 792727000153718826) (lf 1368227) (lf 1368227)) (lf 57729259987013) (lf 3195205) (lf 8855301941074556616748)) (node (lf 59926672416781) (lf 16174948557) (lf 878296495940796446) (lf 1080969471201902644))) (node (node (node (lf 10671480967) (lf 765699906978791436) (lf 10671480967) (lf 10671480967)) (lf 105015777091763) (lf 15638257863) (lf 136352529055802)) (node (node (lf 101715094446217) (lf 8560036937906308562980) (lf 101715094446217) (lf 101715094446217)) (lf 4228309039) (lf 991297) (lf 1080950779504132126)) (node (node (lf 88859811084653856798556166) (lf 7010591508201761865778) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8560226109437932765320) (lf 3359063) (lf 8855446056262632734764)) (node (lf 34637904994347) (lf 581655) (lf 105564055535656) (lf 8855446061760190873654))))) (node (node (node (node (node (lf 1204357) (lf 1080987063388209210) (lf 1204357) (lf 1204357)) (lf 61026184060943) (lf 1777815) (lf 819749701120606252)) (node (node (lf 96217938911371) (lf 6567779557548658819084) (lf 96217938911371) (lf 96217938911371)) (lf 135802505339063) (lf 15503777959) (lf 954868685058244672)) (node (node (lf 7969714099905612644488) (lf 7674611236765148987428) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115691307167) (lf 3252619) (lf 8265006123018195828766)) (node (node (lf 1035923583015338118) (lf 936846584397135922) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1679437) (lf 3539287) (lf 918829986595897390))) (node (node (node (lf 4630814725) (lf 8265060189303468556360) (lf 4630814725) (lf 4630814725)) (lf 105015105904807) (lf 14564368537) (lf 878301994572759086)) (node (node (lf 936845489046913160) (lf 1071934784022216718) (lf 936845489046913160) (lf 936845489046913160)) (lf 35737953558553) (lf 7315742763) (lf 954876383787122766)) (node (node (lf 10551816850382935736334) (lf 8781478931584518651940) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 106115624272048) (lf 3473695) (lf 1080969471201902632)) (node (lf 57727649128457) (lf 130855844044998) (lf 3473785) (lf 9150449847353957941294))) (node (node (node (lf 1122313) (lf 7674512142180183867400) (lf 1122313) (lf 1122313)) (lf 132504104607919) (lf 1585320401323098192) (lf 1080971124630487086)) (node (node (lf 954846693886673028) (lf 765702107344224292) (lf 954846693886673028) (lf 954846693886673028)) (lf 34638710399027) (lf 132506789224625) (lf 7084324427007554584600)) (node (node (lf 15100813465) (lf 7010564480006927826982) (lf 15100813465) (lf 15100813465)) (lf 8412670170696942895236) (lf 3408183) (lf 8855256905078282829868)) (node (lf 33538124898341) (lf 12396716473473078755400) (lf 878301993096364056) (lf 9150666020136072118318))) (node (node (node (lf 13758472331) (lf 7674647250169005228040) (lf 13758472331) (lf 13758472331)) (lf 33538661834773) (lf 126459139604642) (lf 1116999922186387510)) (node (node (lf 13745439023113) (lf 101165807665208) (lf 13745439023113) (lf 13745439023113)) (lf 4362592315) (lf 13872496543862660726840) (lf 774706000816341022)) (node (node (lf 55528894308389) (lf 855777391849996330) (lf 55528894308389) (lf 55528894308389)) (lf 57729259970569) (lf 3391821) (lf 8855337969871575646252)) (node (lf 97318390292645) (lf 696403) (lf 107212987383838) (lf 1080977167783411764)))) (node (node (node (node (lf 1204359) (lf 8265060184905422045248) (lf 1204359) (lf 1204359)) (lf 34637770743823) (lf 135254427353238) (lf 878307491996762156)) (node (node (lf 11879440525) (lf 6567806579146423091212) (lf 11879440525) (lf 11879440525)) (lf 135802505322675) (lf 66527500738601) (lf 1080971125838446656)) (node (node (lf 3959676955) (lf 7010555471708161441828) (lf 3959676955) (lf 3959676955)) (lf 105565935485086) (lf 3547567) (lf 864785690750451752)) (node (node (lf 31338833174565) (lf 8560172053591711318066) (lf 31338833174565) (lf 31338833174565)) (lf 13960323268) (lf 3375457) (lf 1080959575597154350))) (node (node (node (lf 11074117765) (lf 8855446071655795523656) (lf 11074117765) (lf 11074117765)) (lf 131403384971407) (lf 16711885001) (lf 878307492130979886)) (node (node (lf 10134659219) (lf 7674584206371291693076) (lf 10134659219) (lf 10134659219)) (lf 35737953542169) (lf 7584211023) (lf 1008922877850550356)) (node (node (lf 855771900802154638) (lf 1071946878650122276) (lf 855771900802154638) (lf 855771900802154638)) (lf 106115221553312) (lf 3195173) (lf 8264925065921484406828)) (node (lf 90068884532267570048622626) (lf 130855776862350) (lf 3219847) (lf 8855337970971087274030))) (node (node (node (lf 13490004101) (lf 7010501413119470108680) (lf 13490004101) (lf 13490004101)) (lf 16174686381) (lf 15101198496) (lf 113262784528436)) (node (node (lf 3691241495) (lf 90170691780644) (lf 3691241495) (lf 3691241495)) (lf 34638576115755) (lf 132506722107568) (lf 9150359763266782461976)) (node (node (lf 12953329817) (lf 1071947978161750054) (lf 12953329817) (lf 12953329817)) (lf 4899528711) (lf 3391803) (lf 1008900880973905964)) (node (lf 59927477723179) (lf 132506252353743) (lf 918841536568459288) (lf 123151745237044))) (node (node (node (lf 11610988677) (lf 7674701293364533772296) (lf 11610988677) (lf 11610988677)) (lf 33538661720085) (lf 1876165) (lf 112163272884282)) (node (node (lf 10330573028832560988168) (lf 936856485370658884) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 4362592287) (lf 16711884985) (lf 7822194193255813709854)) (node (node (lf 94569074278532) (lf 855777394937020458) (lf 94569074278532) (lf 94569074278532)) (lf 99135754527527676485861384) (lf 3457359) (lf 9150503889449974857772)) (node (lf 96768634470564) (lf 102762089264516544363790356) (lf 1008913529518686238) (lf 1117024657037197364)))) (node (node (node (node (lf 1597579) (lf 9150512907644345892928) (lf 1597579) (lf 1597579)) (lf 91277957943849737030778894) (lf 8120901717) (lf 1008913530458210348)) (node (node (lf 11879424137) (lf 792710507479302156) (lf 11879424137) (lf 11879424137)) (lf 9076626847213796245654) (lf 66527500509225) (lf 927851487487967304)) (node (node (lf 1310860) (lf 801730897652367396) (lf 1310860) (lf 1310860)) (lf 35738356260921) (lf 3408153) (lf 1116987273641295912)) (node (node (lf 26940786663433) (lf 936856480001851452) (lf 26940786663433) (lf 26940786663433)) (lf 114362968211596) (lf 3342691) (lf 8264961095818015064110))) (node (node (node (lf 13221798021) (lf 8855446073854818779212) (lf 13221798021) (lf 13221798021)) (lf 131404458745999) (lf 761883) (lf 918841538044854318)) (node (node (lf 1220629) (lf 6567833605142233874452) (lf 1220629) (lf 1220629)) (lf 106115288719513) (lf 132507192058063) (lf 1117015865977405536)) (node (node (lf 15100813471) (lf 6494019617145101828134) (lf 15100813471) (lf 15100813471)) (lf 1613893) (lf 3162411) (lf 864785690750517292)) (node (lf 783720904639398026) (lf 62127843434573) (lf 3441023) (lf 8855355985369596788782))) (node (node (node (lf 2885804043) (lf 6789149491433807593480) (lf 2885804043) (lf 2885804043)) (lf 12215279778) (lf 876647) (lf 136350381572148)) (node (node (lf 12282175639) (lf 93469226663978) (lf 12282175639) (lf 12282175639)) (lf 35738222026805) (lf 16644866260) (lf 8855220865286147522584)) (node (node (lf 319523) (lf 792726996932493354) (lf 319523) (lf 319523)) (lf 15503843527) (lf 3408193) (lf 7527136367765052981292)) (node (lf 59926672416805) (lf 14027432137) (lf 1080971123154092056) (lf 927847081589604404))) (node (node (node (lf 43433863667727) (lf 8560226073697495678984) (lf 43433863667727) (lf 43433863667727)) (lf 93696104730989123407855654) (lf 7449927719) (lf 123158389325882)) (node (node (lf 101715094462613) (lf 6567788577942053109796) (lf 101715094462613) (lf 101715094462613)) (lf 4228341807) (lf 210014640652350) (lf 783713200473751582)) (node (node (lf 30239724216359) (lf 936845484885508144) (lf 30239724216359) (lf 30239724216359)) (lf 128107668971721) (lf 3424597) (lf 8265096202707324796972)) (node (lf 96768634421388) (lf 118761551593620) (lf 107213926793256) (lf 8855337975369133785142)))) (node (node (node (node (lf 1089541) (lf 8855446067257749012544) (lf 1089541) (lf 1089541)) (lf 131403519221931) (lf 5973286937) (lf 1116999921515298860)) (node (node (lf 14027202701) (lf 1071933684510588940) (lf 14027202701) (lf 14027202701)) (lf 35737953558581) (lf 1080992019110461640) (lf 954875284275494988)) (node (node (lf 17044242358287) (lf 801730900873592868) (lf 17044242358287) (lf 17044242358287)) (lf 11806208975238779568176) (lf 3522841) (lf 123151745187880)) (node (lf 26940786647049) (lf 12322785372643846045710) (lf 3375481) (lf 918829986595946542))) (node (node (node (lf 11208302727) (lf 9150666041026793046100) (lf 11208302727) (lf 11208302727)) (lf 106114751783085) (lf 6510321749) (lf 954870335063883822)) (node (node (lf 14295408787) (lf 7674647256766074994708) (lf 14295408787) (lf 14295408787)) (lf 105565532897432) (lf 131957436235950) (lf 819738698689347608)) (node (node (lf 15100813471) (lf 6567833615037838524454) (lf 15100813471) (lf 15100813471)) (lf 117111478853765) (lf 3457327) (lf 819749694074175532)) (node (lf 26941055131685) (lf 53331750395977) (lf 878288798956634136) (lf 9150512897748741242926))) (node (node (node (lf 1155085) (lf 7674611221371986198536) (lf 1155085) (lf 1155085)) (lf 33538930286643) (lf 1876131) (lf 927848737836482614)) (node (node (lf 12282224791) (lf 96767761547312) (lf 12282224791) (lf 12282224791)) (lf 11658630518499585720364) (lf 16712130791) (lf 8855256894083166552088)) (node (node (lf 1400995) (lf 8781442906086034505770) (lf 1400995) (lf 1400995)) (lf 40136939708425) (lf 3375433) (lf 9150449846254446313516)) (node (lf 33538124849165) (lf 15101206729) (lf 878297595452440606) (lf 1116998268757737524))) (node (node (node (lf 13892706439) (lf 87970325954572) (lf 13892706439) (lf 13892706439)) (lf 101717107957927) (lf 15638257831) (lf 900827140743299136)) (node (node (lf 119307280490633) (lf 6494019616045590200356) (lf 119307280490633) (lf 119307280490633)) (lf 4228309023) (lf 925793) (lf 819741997492781086)) (node (node (lf 88859811120682653817520134) (lf 7231952437086679138354) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8560262138234951729288) (lf 3408215) (lf 9150593961442522431532)) (node (lf 26941189349391) (lf 974871) (lf 123156241842216) (lf 9150666024534118629430))))))
set_option maxRecDepth 524288 in
private def p14129 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x21bc0d881a302fa14b42d68537006e21440aa8227046608c40b5885e835b01040c141a38046268c4314169800221a40118863063206c401b8851033a05540d181f9035a217c1148879042211ac0eb823d035e05a20fec1b1000221a401b88510046218c0ce8218835b068c0fc800110d2008c4318319036200dc428819d037e05f4296852f0b5a16bc29b8541047a084411a8845035a21aa0d1c00110d200dc428802310c606740d1885f03fa0c640df81b1041d068e00088690046218c18c81b1006e21440ce81a30412016c421821983aa083e0be81af047508260b081ba840b05844d541af935e14ba0d1c02310c6058410289ac82fb0004434803710a2008c431819d02f9008e43582550046088a00fc87b0906007a011c023000221a401b8851031e068c42d81af10ed008e4378023000221a40b0803710a208940c781a30432216c43b885f04122114107886b04aa0b24110422584ba088e0d880230e110866011800110d2058401b8851031e068c42d887708fe0862110c72d044a214a10cc2190a0906c60008869006e2144136817f108d06be0b0828b08fe08840c2417f82c226920b6c4a902fd05ae43d884500ab12a410980570361008e02a885b02d60104111802310be06f4435816d000221a401b885104d605f429685ad0a6e05840c3818309060a2c0d74209844611fc4d8416d800221a40b0803710a2068c2d4818682d7015442d802310be21140b5820f042621bc43d848302d905ae011885f00ae06f40008869006e21440aa886b04d605ac0be852d0b5a14dc253417d806e21440aa825882d70004434803710a221ac135805510b6008c42f81bd02aa068c43b847f02da21bc18b82c905bd00e601c820b02aa09f40be845308ae05a40b5820884fb055429985350b5a16bc296853902d2115410442598a3e05a202ac00110d200dc428818f037a0004434803710a20554435831b04d621e4235816900aa14c2104c057041606c20bfc20d08ee14220b6c16104420a2c0c2402383d2210c0de8879006e21440aa846b00460004434886b04d605b4298859d0aaa0c6c170416b8a2214b2058c16104b100960c9885a80030004012832502c2096c0588114804b09740b0803710a2055412b827304fa09fc437885b004a0a0c43b846908ea064c0b5852d0b5a14cc0bf817b007207e410488451356217a141c25705060a040b0825b09da11b405884d7058a109c1b883f6804b058401b8851004a269a12ec86b04ab00dc42881e110f108be0f481b88003218c01b88510002063442d827f02c2068443b847f04aa06220d6c05703590006000827f04ad06be43d886f095206ba013c161004d06b601b885103a605540d881ad09520b241a4887a804f004c12e401f84aa062a000c86302c2216c00081f9040626b40fd400190c600042d6852d10d6058401b885102aa074c2cb887908d605a40b5850d003e009c011899d016221cc421846f07ea031c26b81110219000642d886304ae14dc2998161006e21440aa82730f9a05e422b8477000200e443d8845134606c4117885e934700dc42881d310d5095e0b08256835b05540df81ac8f9b00dc428815504e609fc42d818d02f5095600782548b2f0a04059825886e30dc4207847d094114f6212840e8a3f11ac43c450f806a268a284c1590a6614dc0be8507800206c211bc87b046e2112253c4a7036108b60fc8157007221bc116817c845f017411781ba845b11dc116887a82af07e40ab827502f605e423b803910f608bc42243898a1e147a1a4c23310dd07ae1998348814f11e424f40558a0e1554170403790d6165c2d381eb006e165c2d381eb08e201540ad838902e6001c12d8867058e21bc11580a687131f342cb85a703d6210c43c85090a7a21cc1cb83890f0d26c60208186935f16bc2a047cd8b2e056c0fc89af10b61f340c3800d037526be0fc805510c6056c4d747cd83f20154431815b090606ec43d805d040e211201bc47102b600dc0b945a988fe21da01bc84310f2142401b8873072e0e243e6417182b605c22cbc47102b605c4238805502b607cc01781728a7b056c01b847302e514260ad847102e6001c019884710d6099c2d444598a7a11642848596935f080c4d6c845135701740dd49a984be21aa4d3c847134b02c412d44a7894e21e2429c4f510f5154e0ad847110a5015602a85a685bf0b7c0d685110aa505d60ad817490a705d40ad8005036d14462d685368a0b061c00681b683cf0ccc1c983488367003c1aa80c708620e0202ac1ed108621e443581e710be0154030c15b08e205ca02ac055094e05640de815b000e007c01b88730712018428885050a6e06cc16585a984b6219a2d3c15b0b4d05be0ad816e8b4f11c40b845638b6a1482286c85110d609bc423431b90d60c6c434450b8e2e12543b444a58b4e16a4285850d0ac614741b683fd01d9128e2cc856283f7216c43181fb10bd0f7e21483df089501f603e812888b7129422d84a2870706640c6885286eb10ac226437186ea0dc4207437d8706100c1be49a386660fd423783488ae310c4085455d8b6215d21e3c38507190d9629085b50a29043615d843302150416086840702090cee1b2833b078e15742d785709343094c13c499f85d213160678120842321ec43c84c510c506be0ac8211059206ba4cec0b104b1) (ReplayFast.packedGroup 6 0xbe428e4577819a0a8c076451780be145a2bac36f0a4d06be0d783ec8ae31354296433b869a0e7a070c0e10675112621584488acf01b41c9439d86e20e721c5c3390a0e0e2c2b385788a3301f4048806300d21462211c423089906b61b481ad071515be06c801c813302640894001935200022b6c4470b2215741f8456b89b2139a2adc385073905e60bc85068a6312bc1ce450d8a1a1d6a253c35106f10cee06d801c83cf00d40f340bd884e02f20b6c43f02d90cc6198833a894b04cc29841b3883e1292001c00303650e0e26e84a6845f057c1174197832e0e0a1f9c3e707e50fc61f383f08aa3156c2a845458b2a15122b3c5990ad515262d285488ac316942d144d18b6213422a7c5b10a9d15562d885668a8716c42a1443d8b6a10f2289c58d0a2513462cd84d0887b162421e454f8b1610f2200c583080115362c384008a93160420045458b0a1002140c57f080102ce05982810161150609880d302551446219851082d3054c18e4159857605a202ac15900a905ce0ad817286830ccc1a0434786660d1a0c4c15d0311062e0ae818a830f05740c3418582ba06120c1c15d03050d0e1998342868b0ccc1a241bb82be06ea0dac15f036906e60af81b8836f057c0db4037806e2142000c00110cd096e0b0825a8a7f05844ce410d81ae0432111c1350445034600e820301a2041a10cc2190a6f14dc29cc14b063914de297875f09f21d72297c42b0469145e05b8112881301b408b4219843214bc20486c68a1b13fc3ae44098eb605f420482b10e6d102627f875d08121d54024850d0812145c3aa44098c1a183c217849d07c213c420484df06f214d62378466843314bc10c875a8a670d4c207453180fa018c0468519803a036409443ef80da044a1e6c351079a0e021f6c3e707d9003e0148053001e031a10cc29d0d8e05f410c875500921cdc29884d507de1d6228bc73701720fbe21f83e7083a03a428b85190b6216942ba859307de00e419b833907620e3c3ab4219853a1b1c39b84ff04321d7211dc0cb047514c605c850c843310bc306860f093a135410c87590aea10fc05c85b10a2e16440748039008e0ec41c0835302ad086620e84d50eb20f9c21f82188a5f1d6c296c4fb0ebd05ee05c817a8a5701a406281128a53045408b80c5017e1486031801c817b042408580bd08e9147e1a683c706d606b60d6856688ef11dc273451d8196048228dc4fd0a061dfa288c4e1057613c2286c4d50eb1142609f831c8a0f0f9c1f745058926125c3b3436d869a0db226dc4f108fa103a251c0cb01d50416082810701ae0b021fdc4a30a3503c62da856c81d303c41fd80e8894f0bf40bb827a881b166429f43278a2a03aa149c247064d0a46148840d0525121e065817a890b01442b844778aba168223ac04d00960072235c251065d11a6087845784f20b4c2a384558b62153a1a4c5b50a890c6e216844c82fb0c6c0be8713029a0d22229c34d089716d42be840082fb05f427d8716884b099446543718b720dbe2cc856e86cb01b41ee8392854b136c15289a0869305f438b84f90e2a0c761f1844e863705f438b84fd0e1d0c6623f849e862f018c08b42e187a60eb216fc3d908910a2e2ad852a85070f6c225427f8126042a13ec52504f209d62d2854884bb169428c425989be119a12ac5b50a8a09e211ec0cd05e208ea112c2250a4108ee20e810f046f08b4090423582961132116c36501d5089e099812a843302e41f841fd886604220bec70d09aa1c44384821903fa0dd40be41fd8e1a089c372810f05f213543888709043207f4387820f0e2605b435e82bd045a0cba119c0b7022908b6387825109fe1c520b6c41307ce032c05c812102da0fc2113c4d50e221c34384821903fa0f9c2fa85f706ea045408b8713016e104c1f885750b62151c281870f04461c2c12984dd05e6089c35e80cd04530a8c13c422788660af406981290216016401d8202843308643728135026e05f4387421985f20864389850302921c3a112c5b50b1d08660a682190e1e084435e4223860a037c0954169886605a203ec0dd00f901ee03d812884230abc108417b88320f9c0bd42218ab6153210cc14706e908461f38419019602e407585150a2e16d42d885210aea048421b83f0841f10ac10242098b6a16ca102c14d0899080e06080bb003907f621f83750e2507ee172810f024106c61b781af8aea06b62d88560834716942bb417d8a061c4a0bdc3f101d605e62ba85b10a2d05b62ba85b10a4505ae069810882d3035c084415789a6119a0aac5950a5100e620e8446804f10941fb4023890e1214207401f8b2a1472000c03710a2055400088690046218c0ce81b1034605f429685ad0a66007c42d802702ae21bc01c885f045608b4422403982ae21bc013801f10b606c40d1817d0a5a16b40008869006e21440118863033a05b401c823682af009c0fc801f10b606c40d1817d0a5a16b429b8533000221a401b88510046218c0ce815504ea055c0bd817910be115c2834027800221a401b88510046218c0ce801f004e07ec0d88718804f009c1028844804f007c42d81b103460004434803710a2008c431819d02c2080c01c885f0376016c421831d03f9007e0d881a302fa14b42d6853702c200dc428815502d221bc145816b004e06b40dd884510be015400f416b82d2)) (q (ReplayFast.packedGroup 6 0x10f41d444bf866601b41ca443d810a12fc1d342d1897e0eba166c45d09ad01461f08050832f0664300819711fa067c42e427b869210f413d8279059a0b440c8890287bb0f741bd469582c607240f087088b5316a448b443187920dea213c3b10ae20dec1c7c38f076a0efc34b438f8d3a0ee434a437b86660e3a0d3c427034d0146199833500a210c41bd460f8a061d2a1a0c3b3068118060cc8865122606444a1457186660cd42b8418989fe06222bcc2bd09c2035c0bf860f052d12c6219833509c2035c20741fd857a07f2090c5790241062623384b10292119c0c484b18a021a320c4c4670ca61d5c233801b04b619dc005817309f21adc261875b0642062433083030c8612fc25887590c02249c13289928c03098412f892e831319dc12981890c2e0b6c4bd82a10c0106261398011047e18040c48643054205dc4a2475b801605cc19482b9057a1984129800b00360bcc4c2891909aa09bc06388bc8eb324844c1826b13151d5e23384f90d6e002c00d8011065e0ae415e80b102e618040c486610baa194c005801b09aa1abc06380b90eae094c33b4757916e22ac0c688b08eab1a0419c8688845f016c11744a787a2052c22743cb8796129a1fac3f5068d11e623c8466897312e4233474b89f61a4a3a0c4ff0ea11cde40084fb100917fe23f818488eb18042ff84748e2f043c28e471585f21fc2389c7a509f61e9a241c48303091c4603581168e1f01040c1470d88fe183a01fc03f030d1c2e01f847f030d1bfe17782eb05ce1bfa307c1870022119a2dac2ff05e61c1214ac30f052914b602e81ba8507104c29640f5886613c2071c0f501c5054621681510505168e1a683b9073d12de25b8829077220d21e2c3c307890eee1db83bb104d0f161de83c5104912de1da83bf10590fde01e80f500a50fbe25b8357074d0d160398118820f030c21383f708de14ac08983ef00c60d1402880d1020d142e44a890d03c625e20d3c0c307ed068612885a28333142c0d08199034e2122285c50b034a064c42a450b8b6a212a282c17d0a0a142c3c040538052014a0e4c1c90c1e22440e588888c1f074430741c9913a24b40e4896a8e131c240e681df12111c2644981c711151b9648c82c912011b1e047809f07511af64ac890f038e25d22b6c4130ad9182e30586048af3104c2bc460b8c0e094c305460f83c6240a306c02f02dd17de39e82530ea517d610f81b48b6b066c47a45b38b6616d40e581c9113116d648f81d1110d16ce4b1890103c6223a21ac135022d0e861d08435088d16c609a832a8b3b04f42ce41ff83fe081c46c459d860e16721cec2fd096a0d341c2839d09ed16be1b78400815702a405584a580d212921acc149022901fe1ac807f075116b6035811a844b089401c452180d214822d5c9610b5306fc4b842a585e2033c152810f0a96055409345a5826a045206cc0d90255168e0a4832a8b430e141d0459f854a165e2cb80d48adf03742b7453187820e141a685308b3b0204096459b87a2113a23bc265117904be1838081025d0fc620b847707e116661ed844e854b033c152459782aa152a152c2f1054908b6067822d0989121e24385990b2e255c0ef888c8b3306fc0ea81d31121165e0e381c91129121e243890d110a073447f4487890e220c0ec89028b2b06fc0eb81d312d516360e381cb12f1121e0e181c11111038e05780e286cf00cc0b743638f1e1f440d5873a8027001400980c686bf10fc243423b85f208ea1aec3e706ba15cc2bd855d08960e242d080ed06c6139a11bc0cb046d0d761f383f306be03b428a8389089616ac1ae435f86be0d9c225859f09cd0dde22183f086e70ddc1b9840e88f711f423d840e8b1710fc1f84589878206c22c3c46d09ad16162c184ff0fdd160e27d84f90fd5141e19c85068b030f3c227457f805a031a2bec3d9089d0e0617982a4867f0d441e58380804f0cfc06280268af308942964571885e12741bc438b882a0e2a149c303052515ae08782f902d9159e27d876e8ab713ec399453780b606da1aec35d09cd14b621f84468a1b052400143418672265a13bc02f02e908660878578820b0414364841d0eed041620c84130d95000e29b8002807711bc1a04003800615c43ad40038076000c3ad8759087e02dc20983f10aba1644082844682e30e1421e41058eaa0ec41df85670ead00ee001875b0afa00ea05ac3dd099d00ee29687590eaa00ec3ab8339087e104c1f68573069205f43a5821902b21cdc3a082a104a6134c12b8171068225fc48d82f309ba13b413b8193131d01c60188342807714b43a582190c1a183c21981590e6e1d041298257020a034c0948107016a044c01d805900e200721bec34d0ab50cf6043808900390ace1e4838e80cf034c03d807d0405000e286875b00ce000a0f3c0d3025104163a0874b05e60c34472406780a20862001c759087e104c0be857d0006019c05b8737020a0ec42b64105816e1d6421f841303ce1d7c15983f10aba1684082848b0ad5079e24e81058a1e0df2033c57d04320f84082400382fa1d6410c860d0c1e0f542bf80b70e6e000c245849d0ebe0acc1f8855d0b4215aa001c37d00060cf40f38067040515fe1ea81058862041c2058381093a04122bec14304310356178810f0989034606a80d084ab094c12a41b18672110c0d885068af3) (q (ReplayFast.packedGroup 6 0x1d14378859f0e9d08b6087822d08ad0b961b582e5097515d6017855b837a05ba172c1bd0c1a0b9229dc36b118e14860de85a685cb0b9443f887d039e220225dc8c7119e073c466436b897607841b544bb91ae071c47542e585ca235c0e688ea85cb07940e888d48423150421d8067010212ea0e4c2e5021e08420a3c14703910d7e1af84b28a2f0ae419645138ade103a052c34d070a02941e344c78aba0fb21d2c3a50fb5021e04384bb8b4a0c2a22dc50309fa1fb21d2c4fb0fbd0d7e2b980f1004d04ae0a0844c81b304ac3fe80d90a061fd2108c2af017208da095c7cb02561c0c06c87f505de08443fd84fd08b5084606c87f50636084436f412b826e03643fa837509fa1ffa06cc3a50ff6036438181490fe6043c25d86df02561ff43e5816d06be0b8c14e8328874b0e9422dc4d50ffd0e9609584fb0ff904ae0a4820f07be1ffc3fb859907fa1fe401d87fb06721c8c22d849711e103760a6842281b304d41d2812b01ba036433186650a4210d21d2c3070f321fcc1b8853d0e8e1f2c0d582db074912ee30087fd08e612ea089c06d00ce044a25dc4fb0ffd11c617b84b509ed00ce2388032876f0edc1e083b30f790ede3d783b70f55058e0b188fb03360e7a0b1c163034a0e7a228c131025110ee06981a8863b1cbc0a5831c881b053427e8002863b0c741ba84bb0e650fd604d843a827704ec2ca83f512ad04ee486892d038a240a081c305016103e609d81c88113040c07c840e810f034c0988129010e0224101869c879f0c1c2d04187879e1122022c045030d0fee215838d826e11321b9c0f3015e031a0e4c42d08a10176263837308b5005600a84f900b901e60e4870903ca073c441405780ae015403c85130a750a3e2aa855d071908c645482178a7e238a0d4c1330251005600a85010a06210202ec4fd09f6207a00ac3fb1041003600b8015001a052429440418a82010411183070b0606a4190824d00ba085c147823109f61f2428b878c851f13ec1474231929224ec0e7894c842f13ec39c41a9860e0b8c03a8223046212b426c84fb0f9e1f243c684f70b72103428b8217035206ac2bc87388a2f05dc38f4231860e010411184fb0f921e3438f81770272020c3f284b511a5017602e81b68083088c0208183046215021c6c3390966145c1c6453d86e206d229ac10f019e0bc409343fd8296108a02cc11100b103162a081350b4a0364062422b83e6017411581ba83ab07541fe45278ab61cba28fc3b10241142e150817704a62512283c2db04a6059448b4473828a0af41978117065211cc1228507062511ce0a280d30877023c09441df80ce16920eac43b03be074c0ea889c83bf10ec44b81df0a1510ee0f081e303ae22521fec3fd087622140f2850a8877076c23943fd922a222c0ec892c874b04d446a437182661c42121c2430972132a0b8c44102e103162bf8435018a016209fc083027d048e092812307fa0ffc21d83a506e213da283c2bd01ae04340ac84e10a2205fc3858296897713e43984431828a0ca220bc4ff10350ace21882b28807035c27082bb0bc50fe617784168743149c1d0836f07f20e8a09fc13f08050f0e20983c289671054283435d883e0d721cec4dd07390cc61d9851e8043008419844918936119a000c00110d111ce0ee888888df006c00580c6887f126c27843fb89fe208a1f7c2a907050fb6209858a8793032c09243c3887e0fb2159c3c905660fbc29a4347868e04621d0c5270ac60dbc2c783a086bf02e41af439f90ee24d40c8895486fb0f0c25940a580be02921b6c3dd0d1d0dae0e588d4868f0e54071c03501c50b862398346814b0294056807507620e7a0f5c46f03d5021604284bb05c1096e1a683b306d506b62488385035903b607683fb06d9009e1d9837c803b009c12d801c899f01cc08b44c587c2133a20bc2ff0e290d5619c841708860fb2083c1a70666041a0d6c34d03590d0e023827681c3019407042d1870a0da213ec24f0af108b6065822d098a099c13e40bf876e01dc0938575017d07c60dd81f0855700bc030425b81c2096a14cc461066a0b42148c329065e091c189428f8e3e0aac3e44071868601c401a811a830b05341974033806605ca021c183030a010c01142778842032c076425b86aa14f20f6c47103da09da06dc2910532036c12d403188de00c40f5428d851e0a342074757897602141d54717829216b217ac2f50e2d1c360a4846a8b43091c19544b3876a205202cc12b025a01642c440bf8966168200ec0bf018a00722bfc1150afe045a165c91507ea2572164c065022d0b1e163896f131a0b2c4ca42c7859225ac163896285930b3c16489888bcb0cd420740d1880e03422f1c16102ba0a5a1b4c3e70886153a0d7c1af06d116d62f185e50039163606f83090255100e1e8845108060ea2283c4430a0d162606e80af003915b60ae870c820f050c0834519882a162204ec09d0a31019e0998066836310540d842eb85d616d225bc3c5096d0eee1de83ba89a310fc2b643f5837e16321f4c3e909a1038e23783f4807b00f4071412f827a04ba18dc147063501f6099807c8d3b04c408a469782960f7a0b5c13102d5168e1c285a28af301ac0f9409782920ccc0d3846508c2117426b843306b20cbc19482450af2045c04b810b01a60c4a300c145063510f619a846107a2) (ReplayFast.packedGroup 6 0x11c427b8773095a0f4c266848b09ce0ad439c40e981d202ec0924127801a11aa092c5e309aa13fc3bc40e9862a143405d80e9020f13fc36640e9801a0ca41718741021e05b427f873a8177003418a850d08d502d60a7846a8087094c150898080530ce419840218e721d3c37881c90eed007e01480c6801b007c297800c803f007c00185030042007c001800d053a184c30b86cb05761ce43a28043010f1bc4174874e80b303f4287837e80871504043803981a604c409485410176030419e830a8043007c0728039057e000c00685010efa13543bb87390b1603942dc817d053a13b427780210ae615ec104838901d6128c07483ff0de2011c024876502660cfc2c687730af211c43a740218efa05f41bb83f30ed61d3c16b81c905ce1bc4021831f0aae15642a1825d04e203a40b381a5009200843b2813307ae23ca021c239016900e62c1801f801a0a7415e82b90086007c01c86e90e6a1b0c20e8059094614542b182190e7d016605c84d50e8500e600f8043001a0af401c84ff0d9a0af435d82ff04a20af435d82b9036217042e181a109da134c26a86c5062612e4364810f0a3e133201cc043003e003427f803880af0bfc26e80cd04a608b201cc4dd062a0a7402c8039016e015a01cc2ff09ba033420e823d094608dc28a825d071210dc21c85630412164c2a6812509ee00e41a58075073612b41d883ad0e990166066841d0dce1bcc02c81a101d61bac17182550a29016605c84d50ddd015e2868114803f010c00682bd02fa167427f801f0d9a170c2e08054803f13fc00682b902fa007c30486070e8e015615c807d0306015a00fc17d019a015400f854a80ab137414e83830e561cb417989a0803f003427f805504a2107415c817d003e01f402c818302c2056c30186050b4a05dc30580b711ee24fc0cf857680b30ae415e807d03060164061c4d508de169202cc17d00af094421a85a7094a13b40cb4055819a137415c817d0c321cc430d873b02ee0bf41f782750ea216dc03e80c50b4a14f41298183064214fc49c84f7040224fa021c00d05721d1402182f30e9d010e00682b90e8a0af436580cd09ba1ce414e858b0e9e094c13c854b003e16e4075400d82fa00340938043058a015c3bf87450c2a1844247848d09ca01643a782f301860c1c37880cf021e1ce41298381054a151c13a845507d216dc16a84f70952116402a40c380ae049c2cd82c500b205f4021877f092616843be405982fa049c02b877f0086124c3be82c50b360164128832a80b30034189817d00ae049c00680430efe124c3be86170c260b142d28435005a030c02c405789f61d4c162800d024e06cc11981f90bc60944021848b016a159c220820704ee0a7416185f7098a1da420d82f309ba077c37a8107019e043c3bd827907ce151c2a5827508aa153c0aa85450b6e0b541c28535069e015c27b4233840e049c13b800d0bc60b1411981df058508ce18981a08087003416081270086185c103c4fb0c3d010e0938277001a06cc17a82870b3605f4021831d040e05dc11980c311d908ce2ff817d01862342021c59b022a049c0be800d050e0bd413b80c303660b0c06281010176149c14280b102ee0bec02185ff0465010e021895281870c841a182c30b4e030c07e835d0b0e132a1aec483032e11b423c43438b4a0c4a07bc10101ee103a17ac1270bc50a1e09385e30b36091c195830705c6049c00681b3053a0a1c37a87530bee1374067859704f10a1e0068307024e13ec22b8738850b0d7c37a42778cc61872119c17709f60bf42fb8946840f0b8c17e832b048e0c720d9c6650e8906c636180cf0d75049e006831b058500760be86cd0eda012400e40ed89f21d9a04cc4f90ef1007619c83b110ea06c405b8098801b0b140a482f509f60b1415b82f5001a1b2c27c85390d99003611982c50b4e00740068702803b0bd400e82c5044605f414e844f01da0ec409380cb053a13e426c835d0dbd049e21081b2801b0bd4210801d058a088c0be829d050a0c84006844f076203b409381b38dda136424b80490366139a093c0cb02fa0a7427c84d906860d743b0857d0ecd03b622783b1084610840be829d0ec61bbc27c84970092032c3bc80ed0b021dc2006c2c506060c74190828505c6007411182f502fa0a742f1876506be1d3c02480cb09b2043c13b83650a2a1dac2b182090686049c27b8777040e0854109800d036e24da00ec2c504460adc17a817d053a166c1ef85e30cc60d7c3848287050a0c8438586cb0c2e13641b281170ed601a4031816f046604541a1801d0eed0d0e210844306ee0fc42bd819907120d0a385c4fb05e91c26162859b07be1c0e0d085e28b370524162435f89f61bc2162c2c50b36000a17ac2f500060d7c367859b8636146a1afc2f501ca0b1217ac59b0e660adc367835f0a2a158c11186f505ea1d4a1afc2b70d9e0d7c3bf841d053a088c37a84a3016e0d622cdc35f0bc60c0c0d044af819204ba1afc2b706be1dd40a9859a86bf1b3c39e816906be12bc3c0435f82a61a5c21185990ed21dec1af876e8dbf14e43b3469d84461bc2174c4dd019e0ba416b846984a611a2332c4fb0e91198e27d86128bc7178c3bf84ff0f01178e27c84fb0ef90d7e05c835e888f110422345b989aa04122c5c0b909aa1dda2c1c503000515e6281831c88af)))) (q (q (ReplayFast.packedGroup 6 0xdfc3308047019a0a9c26e80ef0a2a0d2401cc0390ca5029626a80a90d46029434f40a9866613541ee806d0d62147c1c840a5884e048204cc3b5088d024e28180930a5e021c20c81c90ca5024e29785ee812310ac16f408d87c215c2043c4d50d5d01f6270807c8087010c34280870a061aa2043c0430d0a140429c86aa80f70f641bd405d829a10d4048812880870174353804301ba1aa2021c04309f61ab202ec04307d60b32021c4d50d4e193c021865f00f617b404380d70ba219c408782f902da0172043c4d50d4e010c32f84e100fa1aa403d85ed0c9e12c42e8856b0ce101f621585e480f7010c111865e8087010c02ec20f0d51010e26a864f008611cc2e840438d4e104c22280b9019a0a8c075825d0b260174021406786d612ea02ec4ff084e1aaa02bc4e101be1792026c46508ba11840c440438d4e0a0c3544007809a0c1c0218305000e1e5a02ac3b3069a0f9c22183390502112c20085550abe0dbc0434043827a16641ef8423027e010c182830706ea04ac284841100aa03643e387bd0f821ebc3db80cd09ba0f9c1a682810aba0d5202ac4f90f361ec43dc87bf0f86033426e834d0a620f9c2d74043809a010c09e83070daa0dd428486d909f21b5a026c04d000f0dc4003404d827a0c1418384ff01b213ec3cd86270c4a11ac38d837100a9010e069813d0086013415e81fd012e019a026c305060e01343cd860109f61e5a026c043060e013432581de809b034c228804d0642001c035822a809b13ec02b4043860e017418386210c520c14312816101a604f415e84330bf20134021810b0126114202bc0d3027a0c1c228809700ae19040338717000d015e216827f028d0136069813d090a0c1c03e807b009a190432187ad0f760ecc08987b4809b04f40698307090a01f418281e700ae013404683b9000e1e52046c307060a001c3c94057890a0234085843309f6015a03ec0d3003901ee1d880f8809b0ec4069813d090a01ec183824b0152020c026807d014a0264321863302a20ecc31b40a5860e03e43204099827a092c1d880ad013203fc38b4099827a034c033810880fb020c18380f90f7501361d880ad009a121403e80990c721eac05e83bf0f6602941cb4099876202b4026848501320ee431880bd014b0b840f8409987620ed41dc83970f5101f631983b90c75015e3d883b90f7d001e183800300ae001c0b0815b0bf218a4283862080bb192427d84f90c8214243224057860e000c22e800b0bf605d4183862b0036040c2838622800f09cc108813d00ae001c295857e80af1374139830700fa060c09e80570da61c7415485a5081214a40b784350afe02dc3cf87a1094a02bc22183f5032e06641f887a309da0cba02bc5a500fa04f4294840902de1374139830703060b8c00180b7002614fc2c481b7003a017438c86d10f161e1c3c482a9019a0f9c2218419070a10d425283f500ae09ec1934057832e015c27682c280bb0b6c129891712c216cc0df83f512e101060998408807303341298228803b020c0d4400d81020c2a001c039008213f400181690072003402084fd00060124076400d8082029405f800309f200e42268407080a113c211831b06b60104271800d0a72166404c818500760174282801c817f13f402040a58082103401c408784b6011c05240418072021c09b8087017e00e402085010a121e02020c087017e00e40018041089a101c1ef87690762111409f83db025e1dd43b7831d073a088c3a440bf87f600e2043c0870a5e00e205dc2af0172128a043c6f50072021c3c08501008202ec1ed876e8177021c3c085010006143400683290ea60b8c08785010006003401c81850c021b3c0658445094e09143ba80bf0639021e29c8038809310a4102404180721434227403f882a0ce41d9834d035d00e601f8039004211cc2c1403f8a36000c05d85e28073008401c814f007200fc010800d0082051414840418e9e021c3bf8039007e1d14010800d01a604e4024831d0b4a04a429f804102fa1c3c2854087807211cc0104039800600fc3a2851b00421ce414f800d0c26185c01c8541010d00e6219830d007205aa01fc6170c260084006803f0006146c28084330efa04160828156807f00fc18e8021001a0c0c218403f83f2008406b800d02aa000c28d8501086613843be8105028604340ac803f024d055601080bb029f11cc2f1412782fe0a5a083c3030659041626f849909e103a607489731296063449240e981d224440ca88fa81d3063c0ce894080af218442b818d10990126123830706590086024800301d21b2c0068739055e015c08280210e9e0b5c09988e681d301242c1405789aa146a024c049062a1432024c04904e60034194812701d2041c02b84ff0e760a8c3a0831304a6085c2d24057820e0124183817d0e820aa420e84ff0de6015c39d40e981d2003402482730d961ce4151858b0e9e094c1184125898e151a074c00d08d6178a024c049062a14343618735001a05f42d382570562238c21288e6809303a4024800d044613fc38686f281d3012434e874480930c5407487450a1a049c3be8125001a1354309861709a61384024842f092213c2024c7650eee1b2c39c80b9062a14340be8049092a1464204876a824b1dfc26c86cb0842178c0068293063a0c04128874f0432149414585610b7a) (q (ReplayFast.packedGroup 6 0x25a40df897681db0cd41d3800681d7035c128800301cb04ec07280eb0382076c48440eb922a073c47f40e5827616540f082ca81b3094406b806180c2000a06bc0390292016c08b4091866a0354003406180c2035c06c81c30121036606b896b03b2224a06bc1db03ba071444840d587a60ea2066c4330209016e02d81b8818712640ab40ad818602b445e40c384c2098c4564055870a015205fc4230636031a05ec991125202f4136817f118502f64c8892904c22612058c5510af502b613689188157093c00140a98416084c4a7409783de04ec001401f81fa007a049c1ef000502460e0889c80c30184048888d039e2252048c1e503a2255a030c89712ba07344bc405d913e24bc0f18998809b001c02683d300c2190c02e8091009a0ccc1bd86370126192c26a85710c7e18cc19c814911dd024e03084fb0c85024602680610c860dec31b83bf0c6615c427d864a80c301340308187000d0186026864b02d213f4317404d80c20134323408b888202fa03ec299000d018621e8006805700ac0304057826602aa02ac4430715014626f847f01e9010e0ea802183ee000a003c021000e010c27d8676808714e4003867b09f2008602880210086001c107866a80a3010c010844907c6001c280867a8087001c33b80430042015c028807d000e1114232846108ba0624281867b0cd60234128813d09aa19b4339841b004e12d4279862b095e015203ec0070cdd014602880070bce010c003802100ae02341c7808b011a19b41a6841b0cde026403b858f0c56158c03e85c90196068417183030a3a196421c84dd0895009e20d802701e20242045c5030cd501ee217837e80ef01dc25a83010742048a02ec5030c5d0146003844508ca118422e805080af001c232845d088a11841ee8051831219ea010c67d000f1194230845d0042017400386b9015a0622003c05d0042010c02b800700a2176429c86b7083a08642b1858f01320f7435240518c021adc028807b0cce0adc04b407b8c021adc087833305e2033c09081a70d65001e02e8021000e17ca028c3b900a21a6a02ec07b09f602a402e85390ba9017602b807b01520084005801708c2117402e8697029a022c0dd84c101260934001817500cd024e230845d0125022e0a68247030a0cac18182c280bb017402b807b09f6010c26c8219051616f4238864303420c0c045407b80f602b602b802101ba0b32054c0570c02017404b82b709f6022a02ec0a900ba14e427d85ee81530174003c057026a010c005801708c211741e781bb098206841b88251000e000c0d58175096a25b44af81d3121502964b4895b03a6241a049c4a10995017602b807b029a024c226844f080e0172049c4f90be101ee232846108ba062427d86b480af01ec02b8021012613f435c40938a02015a03dc539004201ec27e8056811719842cf865280f7183c35b40578042015c347874b0a721a3202bc02109f21a4a01cc1490e21008603d852f0042010c01c868d0b9a107404585eb00ae197406684dd0bd61a34021846508c2117409984bf0d020624347808d071e0e1422084ff0d1e135434483e7011a19fc1a6828f050100360998227001a04a202bc68d083a1194230845d01be015c217867f069a0ee409981290b1a01d431784b503120e8c1b680f10d0202462c78098811701ec01080390b9a14bc049868c8073002c00d80170022022c01c8091014a052405485df0b6a091428b40a98b3a088c31340a58016006c00b8011000e177c18185b48123022c01c852f08ca118422e80a5012216740c48646814b02940a4801b04e602c4005845d0e2217842ed81730a0e1772052c251000e16c201cc0390a5e010c232846108ba02940548093017a02fc35083dd015902fe2218086817b137406582f9021e021c1f384190432148c292828b0a9e15242de839909ed02a629780930cc102960a482b90072022c29780930c860914083409381960be4087852f00861194230845d083a14742b1858f013206240524039811601ec2e282450b3a16fc01c80930b8d00e6179807b0a5e175408780cf0072135409085d281270ae418181490659022e23081f90982005c021807b0022030c0458149096a030c00b81f90376236445081ab00ee07fc2ee824b11c10246232846108ba06242f8407980061a5403c407b8a5e0084021807b00fb0af404b407b88ca118422e807b0d1a1354344846508c211740c4836d0d021d5403e8573078501f626a868907ce03c42d18075087617ac087817080f719fc028803f83121a3a010c043004202a4049803f012202f42e384d500fa174c06481fb0a4602fc03d85ce817f043c168407b80f614042eb4091808600840548093007e0c6c08784d50ba6035429185010bae024416885ce817b0c6c01fc0a90126140c01080430baa02f40438385021e1194230845d08860da42918189133e1ad4330851100a2122c01f8698817b140c350804d07ba1ad2056c1890d6902a628180210152034c22884b1062a00342a040a987f61752049c5030bde008418d85be8073010c1de84270bad0086281809307f6021c232845d08c2024c1fd81890d6a0f9c20c80a900861a641a680e500721984021801708c204cc1b8858d004206e432184c1035612d446c403985ce033426e854d044200e2054c2e706660cd4217849d00ae) (ReplayFast.packedGroup 6 0x19d427f8678809b117c1ba842309ad012601c800302be056c072400981ae002433c804709fe19d2023c45f041e037426b4009807e00e4001815f02b6058416d80470092002448b81cb058d0026024803f0072000c16d815b0032002416780bd12520c941348005017e230a024c03f0072000c16d815f02b60064004816112c2240c130826912ca22d419280bf0009011e01f803900060b6c0af815b02c2121c02389030152034a023c15f02b6011c16786bd037e24a2023c15b02c216a201fc0d7001613fc32884f9041e195a017c2c90005002e01f86fd008e1fac00587dd071a10ac017400b807e1bf402387eb0caa001c0a0844f013a002a01fc049007e1f72024c0470fd6053402686db0092017c08b404d808e18043f54049808e1fac10787ef0842032c26c814d0092113c21187e107621fa41f38599094e1f8c3f384430672114c0a8403f809a011c01f404d808e052c3f54047808e140c3ee4047808e11cc08140478db6011c37e87d102920134030829d022a02dc11d4061848a0cba026c039000605241b181b50a75011e00380390006195409e859d0446011c1a18317022e14f401684090ade02740b787e3003a0fd43f383b50149011e00380c4807f1fac1ba802f89fa1fba00dc5ad0005005e0b7802f00c1004616d8004801704dc08b4007800e14e400580110269001e003846508c2117400b84a70311005e00b86b5094e001a00bc01108ca118422e8445031213ec35c40118016006c008846508c2117401f801b002204ec2308465003611740c4400b8016005c22e8039000601340dc8046809b117401c800700160cd436381048037001c1e884488023001c0c380870036004419a8007010a0134048807500fa12fc06b868d0bd61a04180808b077e08941e440878022021c2ea80b50d19021e00d8011066a001c042804d00fa0f4c19984bf010e12c40d380b5062219743408755077e266c17d85ea810f004406b85cc8037004404680d70cfd004604680110a061a62008c087062a0cd40038085009a0bb42818335000e021402680ed095a01f41e983330036005c23080110baa17bc25881a7097e19840b3818b06221abc35080cf09ee0f9c19c84150b7625444cd854502ee0d8423a886c810f0cd4003808500fa140c2f784bf0d42021c05d8652820b05d4001801700f2075408281b682cf1374330404782ea039201bc0370dee0bbc3ce403786020bb43824025808e0e7c012803682c7058c0e981e111bd058e46481db119d028e051837e820b087c10e810482b3230c45e825f1181038603780e0821310bc084412f89be10bc21f410189ba0402086c92904d22612058c0b107d9042626f8532820711142c240a381460de204dc49d098901b622284ff00d9015e04d805681ff042408640d381fe040a006c0d3001904b6173812e822304cc0d48111025900a620a80288177107c05d41518aca0f1a05dc44301720ce40bc80ba829f12ac0d6414789f22032089c6ff022504be17c82f70df1044e1fc82eb0e01044606f830a8053110c014410d896e20bc41b83b3107504261e2810c81530444195409b866a042204bc0090032031a033c0670a02140c394406d9022140c41b40678e4e13fc392405d825e01e2002c00500ce04ba002c067012e01e402e821f00da045c08c8005037501b604b806d002a092c04b806700f217d402ec06700f20174054815f022e046426a84d30a5a06ec082809a8153025c02e8241012e019c03c821d020a057c08b811909aa134c0dc809b8026119c12c843301e603ec26d405d80da025c00a824b00ba019c0da807880bb01b400a806700f2025c11f821b0006054427a805c80cf025c0f6806b012e08bc001809b00cd01b603680a902260f541c94113815201b41a340ef8222019a036c06d0153025c07780a881fb03f407a40ef81de044c03c824f0be9001600b800502be134c26a814704b2004c1b98481029d044e12781130006026c17240a9812e02a4077c1ed025d02a604b8251012e093c00180a900f201740da821b09ea0542054c05b013e0924076809b011e132408a83ab08da143c2b680a901de1354061849d0c6218e431e83410c6905564b38929039626520a8c929132a078c44d407983ea01e2054c0a9129e24f410988a281530544054820d114d05464b682151149053e219840e828f057c0ab4145825e010a077c0ef0e2504fe4c3892b04d22312094c56f025104ee28186b482730aac09741358c1e1a3427e86b68257052c2cc4101819e040204bc097025604be019811880c307cc030412b8556025a093c06b00050486090800280e701cc0014123837a016a090c06b0085025e021806b00b6025a089c21f03d214da086c3bb10560f0441940838faa0ce43e9407d800e020c048807c82030bc4234405982020162023c04702c5042e1c2810a820b0cd408240ed800e0f4c076410b87660cea084c3a9000d011624e842f0795008e20780230089041e1e98756820b0ebc00340b5857a02d206cc503082d0356099808301b2102c06a40f981f20abc14f86be81f31c8415186c081df140c27e87c481d7116c1d240d9810604a2052c0a501b2071c07740d981f224aa049c0e50125035e06b827d01b218340754103820609a42d54103917206fc45a40ff838e074c13788b281f302940e0891081df))) (q (ReplayFast.packedGroup 6 0x13442c880b70aba0f0c19b80a30035002e00380010d16203c00a800f003a04c4370800b09a6032400c401d800e003c00080150d16007c08a8117005a00bc269808500330424026400f800e1c1c00786e10196000400a880f0017001c34584d309aa2064005804d0886011c097400f800e000400a868b0016050c00384d3009a126c09783530a220164186811304ae01cc155811a8003001c0048031002a019c011800107ca01d409c80b90032134c26a804d09be0d5c244800f097a0c3c05e804a803300041f2846d093e029c23e8019012a0eba00cc13900620482000c139000e0054018800b00ce008c00e802508da127c23e8009010e00cc0bf84ed09d603a401c847b000e0fdc000803d0032252c0c88924807b03cc060802f00c100e6003829701be01540384033809e095c02784ed09d60a3402d4025801204e401284d309aa021c05c800f81fa003a00ec0070046019c01880ff024e00cc0a2800700ea002409c8055061e02f4025801d0142006c03f8052806711b424f80a708fa0e9a011c007001600240188015000a00e403a8127007a008c00384d3009a137c02884f1080e017c00c830d022625f41328267124600cc0ac4023800e00c40938023057e050c08b4023800e005401884e105120194277802280cb049c02a814480bf001c0c08294807b05fc08c403988da0c62018c007000a00c416e800a8063001c00fc01f001500ae003806c8007001c005801f09aa000a00fc00700720012001c00709d200242768351001a02cc00f806500be00c4001809706fe0c34089802b007a01ca00fc351003e03dc044811a803f0d4408c80af003d00e603b80a8800f001c03d8039015a01e40778358800f00e4046800680f700e4122807c80ef0b6c27f88008017002c27f80bb001501ce039810d118501ce03988ad04ce2462039c26f08ed013e027813e803f031c00f803500f501c618780da80b7036c12b402781f603d2005c0270015013e02788bf04de2472027c26704ca22ba024c4c3002a13e402485010256204a024c5010986005427c838702961a5c25383fd089e01c40a3881700922072025c04f0095015e05881ed0231013e0278953032221c2027c1a5017d012e49888f90336213a022c0730729010616d8026807f055401f81cf038e24ca01fc90503c225ba003c007012500ee0918092804f012c00480d7004e1bec01d824900ae04cc02d81168077012c06b80270df6002428487db01aa04cc0208075022e1f5c3ea806900b6027c1da81110ab6023c052402781ae14e4075804b01ae14e43ed811d0012009c3eb83d309aa0d9402287d90faa1f4c01d8083077e041c01f8301061e266a013c04b01ae14e43ed84d50fb20f9c20983650faa013c3e98099004e163c27980f108a605c408f810a809f012c06b85390fb60d943ea83b5013601dc01f4045893a10bc26a82b3079a011402781ea802f005c04e408d8072148401c8123008501be00484d3011a01ba05cc1270231012e0258539000a0b64010c127015604e4010404b8a72140c3e7403f817200fc18d86d0807f012c3c6803f0f0603743c581530b321e1c22183df0f0a0ce420c80390a72083c253800b076e1e440a78788807f02e429c803e81731e34025c04b01ae02e2025c5030f0500760a1804b003a045205fc19310b102f6096803680af020402b409b8492026a05dc5010fb502e627f800a81530b7416d8802802f06f40544007837a005a001c007000500e601c8002816b133c001409f837a14da03ec1bd036901be03e800280d70d14001406580de000a02fc065000501561208002808f0a740bd4029808e004418d852f046a052c2cc869707fa129c208844f022e017c02a88230dc62044405881510361364014405580e213f441c8831107e20f4024c33911d20ec408a8117016e01ac04f80550006076c46e402987660ce422183e700520f1c2b2856908a6068c07384b2808f0124008c00b008e00e40018011100d011e005881f008e201a058c1bd06cd02b601c85a68153154c00b409d82c623ac46681d711b5001e00380e0812f001c2894091800e04a2046c0070185022e00380cc810f001c12c4085800e15ba03ec0070485018600380d080b7001c04e404d800e119a024c153022e00e40a9844f000601a404f805b02de039200ec007062e080a00cc0f905420ab415886dc801b001c084815680130124004804d003217a400e800c809b0024024804d0d0e007432d864d0cd2094c0b085cb012e0a8c05c82bf11750136004804900fa135434840198092002400e807d0d22193400c80610cd20be4087865b04a6013404280b105a50216026865b019e19a417c811d04a6057c0ad8161061a1374372826b024a09e2026c11d0cb619a4129815f02b6058405b804d04de0c34372404d8cd20be408e865b02b6058418680ad0201007600480490cd20124004807d0d221384326815d02c202142f480df05360c242fe862d02be056c2318371003a000c34184c1035605940264085821e0be4024800900fa1a4420184d5009200242e580190c9a05b4343407d89f6006203ac3710005012628180198032012418d814b07fa15fa030c4d50d0d013625a890a80931944004868b0cea011e16b8004807f14040054009807e00e4001800905b6011c002400980120124191804d01ae) (q (ReplayFast.packedGroup 3 0x34002c009000a000400780410021003e004800505b20052004c0210001001e00482490156003c03e800700ae00fa003c007002500260998009022d005627e8503101100260318069024e00240488081011e005a003c0070259004e00380368023001c39b400f800e0c3a006c00309aa003408c801303760172006c009011613b42748117004e0462005c0070091000e03785210492010c0378249007500060038015000200c400480b500d6135402280e3006a0dcc00640018002000c28080108007140c000c007003e001c005801509aa03640038001002a10bc005802b0012134c026849b025e0d4c001837d0506) (ReplayFast.packedGroup 1 0x852f0002002c29c8029088a000600280090002001c0018127013e15d404940098002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14129 : (runProg 6 (evenMask 217) (s14129,get4 s14129 0) p14129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  intro h16 h63 h64 h72 h78 h84 h90 h94 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u125 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u118 118) 126) u128 128)
  have u122 := (R (R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126) u128 128)
  have u111 := (R u125 (R u109 Z2320 109) 125)
  have u105 := (R u125 (R u109 Z2323 109) 125)
  have u101 := (R u125 (R u109 Z2325 109) 125)
  have u77 := (R u125 (R u109 Z2327 109) 125)
  have u121 := (R u125 (R u122 (R u113 Z2924 113) 122) 125)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u117 := (R u126 (R u125 (R u109 Z3139 109) 125) 126)
  have u93 := (R u126 (R u125 (R u109 Z3141 109) 125) 126)
  have good : Claims4 f s14129 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5712 u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1152,(R (R u43 Z2225 43) u47 47),(R Z4296 u84 84)⟩,⟨⟨(R u72 Z334 72),(R (R Z6928 u16 16) u118 118),(R u72 Z334 72),(R u72 Z334 72)⟩,Z1389,(R u113 Z2613 113),Z4560⟩,⟨⟨Z607,Z7412,Z607,Z607⟩,(R u63 Z1592 63),(R u64 (R u63 Z3273 63) 64),Z5248⟩,⟨⟨Z980,Z7691,Z980,Z980⟩,Z1888,Z3719,Z5503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5780,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1179,(R u43 Z2252 43),(R Z4370 u90 90)⟩,⟨⟨(R u72 Z396 72),(R Z7065 u16 16),(R u72 Z396 72),(R u72 Z396 72)⟩,Z1415,(R Z2678 u84 84),Z4632⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z7441,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z1656,Z3460,(R Z5353 u84 84)⟩,⟨Z1002,(R Z2020 u47 47),Z3859,(R Z5536 u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5863,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u72 Z1230 72),(R u45 Z2331 45),Z4402⟩,⟨⟨(R u78 Z496 78),Z7249,(R u78 Z496 78),(R u78 Z496 78)⟩,(R (R Z1461 u84 84) u90 90),(R (R Z2839 u117 117) u127 127),(R Z4942 u84 84)⟩,⟨⟨Z813,Z7506,Z813,Z813⟩,Z1778,Z3546,Z5444⟩,⟨Z1097,Z2061,Z4062,Z5573⟩⟩,⟨⟨⟨(R Z272 u14 14),Z6819,(R Z272 u14 14),(R Z272 u14 14)⟩,Z1309,(R u113 Z2513 113),Z4496⟩,⟨⟨(R u107 Z558 107),(R Z7340 u16 16),(R u107 Z558 107),(R u107 Z558 107)⟩,(R (R Z1545 u14 14) u62 62),(R u107 Z3035 107),Z5016⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7579 u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1844,Z3653,Z5473⟩,⟨Z1113,(R u72 Z2094 72),(R Z4204 u90 90),(R Z5621 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5744 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1159,(R u107 Z2238 107),Z4324⟩,⟨⟨Z343,(R Z6937 u94 94),Z343,Z343⟩,Z1394,Z2626,Z4568⟩,⟨⟨Z614,(R Z7419 u118 118),Z614,Z614⟩,Z1615,Z3328,(R (R Z5314 u84 84) u90 90)⟩,⟨⟨(R Z986 u84 84),(R (R Z7701 u94 94) u118 118),(R Z986 u84 84),(R Z986 u84 84)⟩,Z1962,Z3733,(R Z5514 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5792,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1187,(R u107 Z2273 107),(R Z4378 u93 93)⟩,⟨⟨(R u72 Z403 72),(R Z7178 u16 16),(R u72 Z403 72),(R u72 Z403 72)⟩,Z1421,(R u49 Z2694 49),Z4656⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R Z7453 u94 94),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,(R (R Z1674 u94 94) u128 128),Z3465,(R Z5408 u84 84)⟩,⟨Z1042,(R (R Z2044 u101 101) u111 111),Z3863,Z5551⟩⟩,⟨⟨⟨Z161,Z6779,Z161,Z161⟩,(R u72 Z1237 72),(R (R (R Z2482 u110 110) u111 111) u128 128),Z4410⟩,⟨⟨Z512,(R Z7295 u16 16),Z512,Z512⟩,Z1468,(R (R Z2887 u118 118) u128 128),Z4960⟩,⟨⟨(R u78 (R u72 Z817 72) 78),(R Z7522 u94 94),(R u78 (R u72 Z817 72) 78),(R u78 (R u72 Z817 72) 78)⟩,Z1782,Z3575,Z5451⟩,⟨Z1101,Z2078,(R Z4080 u93 93),(R Z5593 u90 90)⟩⟩,⟨⟨⟨(R u78 (R u72 Z284 72) 78),Z6842,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,Z1315,(R u49 Z2526 49),(R Z4514 u93 93)⟩,⟨⟨(R Z586 u16 16),(R (R Z7363 u16 16) u94 94),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1578,(R u122 Z3082 122),Z5210⟩,⟨⟨Z905,(R Z7599 u94 94),Z905,Z905⟩,Z1858,Z3674,Z5478⟩,⟨Z1124,(R u45 (R u43 Z2114 43) 45),Z4214,(R Z5639 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5764,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1163,Z2242,Z4349⟩,⟨⟨(R u72 Z383 72),(R Z6962 u94 94),(R u72 Z383 72),(R u72 Z383 72)⟩,Z1407,Z2645,Z4578⟩,⟨⟨(R u78 Z708 78),Z7428,(R u78 Z708 78),(R u78 Z708 78)⟩,(R Z1623 u127 127),Z3372,(R Z5321 u84 84)⟩,⟨⟨Z992,(R Z7733 u94 94),Z992,Z992⟩,(R (R Z1991 u101 101) u110 110),Z3759,(R Z5518 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5811,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1191,(R u107 Z2277 107),Z4386⟩,⟨⟨(R u65 Z440 65),Z7204,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1427,(R u63 Z2796 63),Z4680⟩,⟨⟨(R u78 Z804 78),Z7463,(R u78 Z804 78),(R u78 Z804 78)⟩,(R u49 (R u1 Z1688 1) 49),Z3491,Z5427⟩,⟨Z1065,Z2049,Z3875,Z5556⟩⟩,⟨⟨⟨(R u72 Z185 72),Z6787,(R u72 Z185 72),(R u72 Z185 72)⟩,(R u72 Z1247 72),(R (R Z2486 u111 111) u128 128),(R Z4450 u90 90)⟩,⟨⟨(R u107 Z542 107),(R Z7312 u16 16),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1483,(R (R Z2916 u58 58) u61 61),(R Z4966 u90 90)⟩,⟨⟨(R u72 Z821 72),Z7539,(R u72 Z821 72),(R u72 Z821 72)⟩,(R u107 Z1815 107),Z3596,(R Z5460 u93 93)⟩,⟨Z1105,(R u72 Z2084 72),Z4096,(R (R Z5604 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u78 Z291 78),Z6858,(R u78 Z291 78),(R u78 Z291 78)⟩,(R Z1333 u58 58),(R u122 (R u113 Z2557 113) 122),(R Z4528 u93 93)⟩,⟨⟨(R Z591 u16 16),(R Z7378 u16 16),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1584,(R Z3103 u128 128),Z5217⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R Z7634 u94 94),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,Z1866,Z3690,Z5488⟩,⟨(R Z1144 u118 118),(R Z2178 u58 58),Z4240,(R Z5653 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5774,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1175,(R u43 Z2246 43),Z4354⟩,⟨⟨(R u72 Z392 72),(R Z6988 u118 118),(R u72 Z392 72),(R u72 Z392 72)⟩,Z1411,Z2659,Z4604⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z7436,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,Z1630,Z3434,(R (R Z5327 u84 84) u90 90)⟩,⟨⟨Z996,(R (R Z7791 u94 94) u118 118),Z996,Z996⟩,Z2008,Z3830,Z5528⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5832,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1201,(R u45 Z2308 45),Z4394⟩,⟨⟨Z475,(R Z7229 u94 94),Z475,Z475⟩,Z1446,Z2820,Z4712⟩,⟨⟨Z809,Z7490,Z809,Z809⟩,Z1742,Z3519,(R Z5438 u90 90)⟩,⟨(R (R Z1093 u93 93) u117 117),Z2054,Z3884,Z5563⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6798,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1304 u90 90) u121 121),(R u49 Z2505 49),(R Z4472 u93 93)⟩,⟨⟨(R u107 Z551 107),(R Z7329 u16 16),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1521,(R u63 (R u43 Z3005 43) 63),Z4976⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7570,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u107 Z1828 107),Z3616,Z5467⟩,⟨Z1109,Z2089,Z4112,(R Z5611 u90 90)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z6870 u118 118),(R Z323 u8 8),(R Z323 u8 8)⟩,Z1383,(R u113 Z2602 113),(R Z4538 u93 93)⟩,⟨⟨Z597,Z7403,Z597,Z597⟩,(R u63 Z1588 63),(R u64 (R u63 Z3269 63) 64),Z5225⟩,⟨⟨Z957,(R (R Z7656 u94 94) u118 118),Z957,Z957⟩,Z1884,Z3712,Z5495⟩,⟨Z1148,(R u43 Z2212 43),(R Z4258 u84 84),Z5683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5713 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1154,(R u107 Z2228 107),Z4314⟩,⟨⟨(R u72 Z335 72),Z6933,(R u72 Z335 72),(R u72 Z335 72)⟩,Z1390,(R u113 Z2614 113),Z4562⟩,⟨⟨Z610,(R Z7414 u94 94),Z610,Z610⟩,Z1603,(R u64 (R u63 Z3274 63) 64),Z5254⟩,⟨⟨(R Z983 u84 84),Z7694,(R Z983 u84 84),(R Z983 u84 84)⟩,Z1889,Z3721,(R Z5511 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5783,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1180,(R u107 Z2269 107),(R Z4372 u90 90)⟩,⟨⟨(R u72 Z397 72),(R Z7086 u94 94),(R u72 Z397 72),(R u72 Z397 72)⟩,Z1416,(R Z2679 u84 84),Z4636⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z7445,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z1659,Z3462,(R Z5359 u84 84)⟩,⟨Z1004,(R Z2021 u47 47),Z3860,(R Z5539 u93 93)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6725,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1231,(R u45 Z2334 45),Z4404⟩,⟨⟨(R u78 Z498 78),(R Z7257 u94 94),(R u78 Z498 78),(R u78 Z498 78)⟩,(R (R Z1463 u84 84) u90 90),Z2840,Z4954⟩,⟨⟨(R u78 (R u72 Z814 72) 78),Z7507,(R u78 (R u72 Z814 72) 78),(R u78 (R u72 Z814 72) 78)⟩,Z1779,Z3564,Z5448⟩,⟨Z1098,Z2063,Z4064,Z5574⟩⟩,⟨⟨⟨(R u78 (R u72 Z275 72) 78),Z6823,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,Z1310,(R u113 Z2514 113),Z4498⟩,⟨⟨Z559,(R Z7343 u16 16),Z559,Z559⟩,Z1572,Z3052,Z5017⟩,⟨⟨Z883,(R Z7584 u118 118),Z883,Z883⟩,Z1847,Z3656,Z5475⟩,⟨Z1114,(R u72 Z2095 72),Z4206,(R Z5628 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5757,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1160,(R u107 Z2239 107),(R Z4326 u93 93)⟩,⟨⟨Z352,(R Z6942 u118 118),Z352,Z352⟩,Z1397,Z2628,Z4570⟩,⟨⟨Z616,Z7420,Z616,Z616⟩,(R (R Z1620 u93 93) u127 127),Z3335,(R Z5315 u84 84)⟩,⟨⟨Z988,(R Z7702 u94 94),Z988,Z988⟩,Z1964,Z3735,(R Z5515 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5797,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1188,(R u107 Z2274 107),(R Z4380 u93 93)⟩,⟨⟨(R u72 Z404 72),Z7191,(R u72 Z404 72),(R u72 Z404 72)⟩,Z1422,Z2750,Z4660⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R Z7455 u94 94),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,(R (R Z1675 u94 94) u128 128),Z3467,(R Z5418 u90 90)⟩,⟨Z1044,(R (R Z2046 u101 101) u111 111),Z3864,Z5552⟩⟩,⟨⟨⟨(R u72 Z172 72),Z6781,(R u72 Z172 72),(R u72 Z172 72)⟩,(R u72 Z1241 72),(R (R Z2483 u110 110) u111 111),Z4412⟩,⟨⟨(R u43 Z519 43),(R Z7297 u16 16),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1471,(R (R Z2888 u118 118) u128 128),Z4961⟩,⟨⟨(R u78 (R u72 Z818 72) 78),Z7525,(R u78 (R u72 Z818 72) 78),(R u78 (R u72 Z818 72) 78)⟩,Z1784,Z3578,(R Z5454 u93 93)⟩,⟨Z1102,Z2081,Z4082,(R Z5594 u90 90)⟩⟩,⟨⟨⟨(R u78 (R u72 Z287 72) 78),(R Z6850 u94 94),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,Z1318,(R u49 Z2529 49),(R Z4516 u93 93)⟩,⟨⟨(R Z588 u16 16),(R (R (R Z7366 u16 16) u94 94) u118 118),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u63 Z1579 63),(R u122 Z3092 122),(R Z5211 u93 93)⟩,⟨⟨Z906,(R (R Z7601 u94 94) u118 118),Z906,Z906⟩,Z1859,Z3675,Z5483⟩,⟨Z1127,Z2155,Z4216,(R Z5643 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5765,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1164,(R u43 Z2243 43),Z4350⟩,⟨⟨(R u72 Z386 72),(R Z6967 u118 118),(R u72 Z386 72),(R u72 Z386 72)⟩,Z1408,Z2646,Z4580⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),Z7429,(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,(R (R Z1624 u93 93) u127 127),Z3388,(R Z5322 u84 84)⟩,⟨⟨Z993,(R Z7738 u94 94),Z993,Z993⟩,(R (R (R Z1993 u101 101) u110 110) u118 118),Z3760,Z5523⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5818,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1192,(R u107 Z2278 107),Z4388⟩,⟨⟨(R u65 Z446 65),Z7215,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1428,Z2797,Z4684⟩,⟨⟨(R u78 (R u72 Z805 72) 78),(R Z7464 u118 118),(R u78 (R u72 Z805 72) 78),(R u78 (R u72 Z805 72) 78)⟩,(R u113 (R u65 Z1714 65) 113),Z3498,Z5428⟩,⟨Z1067,Z2050,Z3880,Z5559⟩⟩,⟨⟨⟨(R Z191 u84 84),Z6788,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1255,(R u49 Z2490 49),(R Z4452 u90 90)⟩,⟨⟨(R u107 Z545 107),(R Z7317 u16 16),(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1489 u61 61),(R u126 (R u122 Z2983 122) 126),(R Z4968 u93 93)⟩,⟨⟨(R u72 Z823 72),Z7541,(R u72 Z823 72),(R u72 Z823 72)⟩,(R u107 Z1818 107),Z3598,(R Z5461 u93 93)⟩,⟨Z1106,(R u72 Z2085 72),Z4100,(R Z5608 u90 90)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z6863,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1360,(R u113 Z2558 113),(R Z4532 u93 93)⟩,⟨⟨Z592,(R Z7383 u16 16),Z592,Z592⟩,(R u63 Z1585 63),(R u64 (R u63 Z3216 63) 64),Z5218⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z7646,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,Z1869,Z3707,Z5489⟩,⟨(R (R Z1145 u94 94) u118 118),(R Z2179 u58 58),Z4244,(R Z5659 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5775,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1176,(R u43 Z2247 43),Z4356⟩,⟨⟨(R u72 Z393 72),(R Z7001 u94 94),(R u72 Z393 72),(R u72 Z393 72)⟩,Z1412,Z2662,Z4612⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z7437,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,(R u64 Z1638 64),Z3436,(R Z5328 u84 84)⟩,⟨⟨Z999,Z7797,Z999,Z999⟩,Z2015,Z3835,Z5529⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5843,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1222 u8 8),(R u45 Z2310 45),Z4396⟩,⟨⟨(R u78 Z486 78),Z7238,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1449,Z2823,Z4922⟩,⟨⟨Z810,Z7491,Z810,Z810⟩,Z1754,Z3524,(R Z5439 u90 90)⟩,⟨(R (R Z1094 u93 93) u117 117),Z2055,Z3885,Z5567⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6800,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R Z1305 u90 90) u93 93) u121 121),(R u113 Z2506 113),Z4474⟩,⟨⟨(R u107 Z554 107),(R (R Z7334 u16 16) u94 94),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1524,(R u43 Z3009 43),(R Z4987 u90 90)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7572,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1837,Z3620,Z5468⟩,⟨Z1110,(R u72 Z2090 72),(R Z4192 u84 84),(R Z5612 u90 90)⟩⟩,⟨⟨⟨(R u72 Z328 72),Z6871,(R u72 Z328 72),(R u72 Z328 72)⟩,Z1385,(R u113 Z2603 113),(R Z4540 u93 93)⟩,⟨⟨Z603,Z7405,Z603,Z603⟩,Z1589,(R u64 (R u63 Z3270 63) 64),(R Z5237 u90 90)⟩,⟨⟨Z958,(R Z7688 u94 94),Z958,Z958⟩,Z1885,Z3715,Z5496⟩,⟨Z1149,(R u43 Z2214 43),(R Z4260 u84 84),Z5694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5714 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1156,(R u107 Z2229 107),(R Z4318 u90 90)⟩,⟨⟨(R u72 Z336 72),Z6934,(R u72 Z336 72),(R u72 Z336 72)⟩,Z1391,(R u113 Z2616 113),Z4564⟩,⟨⟨Z612,Z7415,Z612,Z612⟩,Z1604,Z3318,(R Z5258 u93 93)⟩,⟨⟨(R Z984 u84 84),(R Z7697 u94 94),(R Z984 u84 84),(R Z984 u84 84)⟩,(R u45 Z1892 45),Z3722,(R Z5512 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5789,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1181,(R u107 Z2270 107),Z4374⟩,⟨⟨(R u72 Z400 72),(R Z7098 u94 94),(R u72 Z400 72),(R u72 Z400 72)⟩,Z1417,(R Z2680 u84 84),Z4640⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z7447,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,Z1668,Z3463,(R Z5377 u84 84)⟩,⟨Z1005,(R Z2022 u47 47),Z3861,Z5546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6742,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u72 Z1235 72),Z2435,Z4406⟩,⟨⟨(R u78 Z503 78),(R Z7259 u94 94),(R u78 Z503 78),(R u78 Z503 78)⟩,(R (R Z1465 u84 84) u90 90),Z2844,(R Z4955 u93 93)⟩,⟨⟨(R u78 Z815 78),Z7512,(R u78 Z815 78),(R u78 Z815 78)⟩,Z1780,Z3572,Z5449⟩,⟨Z1099,Z2066,Z4068,Z5578⟩⟩,⟨⟨⟨(R u78 Z281 78),Z6824,(R u78 Z281 78),(R u78 Z281 78)⟩,Z1312,(R u113 Z2520 113),Z4500⟩,⟨⟨Z565,(R Z7345 u16 16),Z565,Z565⟩,Z1575,(R u64 Z3057 64),(R Z5193 u84 84)⟩,⟨⟨Z894,(R Z7588 u94 94),Z894,Z894⟩,Z1850,Z3671,Z5476⟩,⟨Z1115,Z2096,Z4208,(R Z5633 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5758,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1161,(R u107 Z2240 107),Z4330⟩,⟨⟨(R u72 Z380 72),Z6959,(R u72 Z380 72),(R u72 Z380 72)⟩,Z1398,Z2637,Z4572⟩,⟨⟨Z617,(R Z7425 u94 94),Z617,Z617⟩,(R (R Z1621 u93 93) u127 127),Z3337,(R (R Z5316 u84 84) u93 93)⟩,⟨⟨Z990,(R Z7708 u118 118),Z990,Z990⟩,Z1965,Z3756,(R Z5516 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5798,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1189,(R u107 Z2275 107),Z4382⟩,⟨⟨(R u72 Z405 72),Z7194,(R u72 Z405 72),(R u72 Z405 72)⟩,Z1424,Z2787,Z4664⟩,⟨⟨(R (R Z774 u77 77) u111 111),(R (R Z7457 u94 94) u118 118),(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,(R Z1676 u128 128),Z3488,(R Z5420 u93 93)⟩,⟨Z1063,(R Z2047 u111 111),Z3866,Z5554⟩⟩,⟨⟨⟨(R u72 Z178 72),Z6783,(R u72 Z178 72),(R u72 Z178 72)⟩,Z1242,(R (R (R Z2484 u110 110) u111 111) u128 128),(R Z4430 u90 90)⟩,⟨⟨(R u43 Z522 43),(R (R Z7298 u16 16) u94 94),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1472,(R Z2891 u128 128),Z4962⟩,⟨⟨(R u78 Z819 78),(R Z7527 u118 118),(R u78 Z819 78),(R u78 Z819 78)⟩,(R u43 Z1789 43),Z3579,(R Z5457 u93 93)⟩,⟨Z1103,(R u72 Z2082 72),Z4084,(R (R Z5600 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u78 (R u72 Z288 72) 78),Z6856,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,Z1321,(R u122 (R u113 Z2550 113) 122),(R Z4520 u93 93)⟩,⟨⟨Z589,(R Z7372 u16 16),Z589,Z589⟩,(R u63 Z1581 63),(R u122 Z3093 122),Z5213⟩,⟨⟨Z908,(R Z7602 u94 94),Z908,Z908⟩,Z1862,Z3680,Z5484⟩,⟨Z1133,(R Z2176 u58 58),Z4228,(R Z5644 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5770,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1167,(R u43 Z2244 43),Z4351⟩,⟨⟨(R u72 Z389 72),(R Z6973 u94 94),(R u72 Z389 72),(R u72 Z389 72)⟩,Z1409,Z2647,Z4592⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R Z7430 u118 118),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,Z1625,Z3432,(R Z5323 u84 84)⟩,⟨⟨Z994,(R (R Z7772 u94 94) u118 118),Z994,Z994⟩,(R (R (R Z1994 u101 101) u110 110) u118 118),Z3763,Z5525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5819,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1193,(R u45 Z2299 45),Z4390⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R Z7218 u94 94),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,Z1429,(R u63 Z2807 63),Z4696⟩,⟨⟨(R u78 Z806 78),Z7474,(R u78 Z806 78),(R u78 Z806 78)⟩,(R u113 (R u65 Z1720 65) 113),Z3500,(R Z5431 u90 90)⟩,⟨(R (R Z1090 u93 93) u117 117),Z2051,Z3881,Z5561⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6794,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1301 u90 90) u93 93),(R u49 Z2491 49),(R Z4454 u90 90)⟩,⟨⟨(R u107 Z547 107),(R (R Z7323 u16 16) u94 94),(R u107 Z547 107),(R u107 Z547 107)⟩,(R Z1492 u61 61),(R u126 (R u122 Z2984 122) 126),Z4974⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7552,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u107 Z1819 107),Z3601,Z5464⟩,⟨Z1107,Z2087,Z4104,(R Z5609 u90 90)⟩⟩,⟨⟨⟨Z300,Z6864,Z300,Z300⟩,Z1365,(R u49 Z2579 49),(R Z4534 u93 93)⟩,⟨⟨Z593,Z7399,Z593,Z593⟩,Z1586,(R u64 (R u63 Z3220 63) 64),Z5219⟩,⟨⟨(R Z934 u90 90),(R Z7652 u94 94),(R Z934 u90 90),(R Z934 u90 90)⟩,Z1877,Z3708,Z5491⟩,⟨(R (R Z1146 u94 94) u118 118),(R u122 Z2201 122),(R Z4254 u84 84),Z5668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5776,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1177,(R u43 Z2249 43),Z4358⟩,⟨⟨(R u72 Z394 72),(R (R Z7005 u94 94) u118 118),(R u72 Z394 72),(R u72 Z394 72)⟩,Z1413,Z2671,Z4624⟩,⟨⟨Z724,Z7438,Z724,Z724⟩,(R u64 Z1643 64),Z3437,(R (R Z5329 u84 84) u93 93)⟩,⟨Z1000,(R Z2017 u47 47),Z3854,(R Z5532 u93 93)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5847,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1223,(R (R (R u45 Z2312 45) u47 47) u61 61),Z4398⟩,⟨⟨Z489,Z7240,Z489,Z489⟩,Z1458,Z2832,(R Z4937 u84 84)⟩,⟨⟨(R u72 Z811 72),(R Z7492 u94 94),(R u72 Z811 72),(R u72 Z811 72)⟩,Z1769,Z3525,(R Z5440 u90 90)⟩,⟨Z1095,Z2057,Z3886,Z5568⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6801,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1306 u93 93) u121 121),(R u113 Z2509 113),Z4476⟩,⟨⟨(R u107 Z556 107),(R Z7336 u16 16),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1530,(R u63 (R u43 Z3018 43) 63),Z4992⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7574 u118 118),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1840,Z3633,Z5469⟩,⟨Z1111,(R u72 Z2091 72),Z4196,(R Z5613 u90 90)⟩⟩,⟨⟨⟨(R u72 Z331 72),(R Z6919 u16 16),(R u72 Z331 72),(R u72 Z331 72)⟩,Z1387,(R u113 Z2604 113),(R Z4544 u93 93)⟩,⟨⟨Z605,Z7406,Z605,Z605⟩,(R u63 Z1590 63),(R u64 (R u63 Z3271 63) 64),(R Z5243 u90 90)⟩,⟨⟨Z959,Z7689,Z959,Z959⟩,Z1886,Z3716,Z5499⟩,⟨Z1150,(R u43 Z2223 43),(R Z4274 u84 84),Z5698⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5743 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1158,(R u107 Z2230 107),Z4322⟩,⟨⟨Z340,Z6935,Z340,Z340⟩,Z1393,(R u113 Z2617 113),Z4566⟩,⟨⟨Z613,Z7417,Z613,Z613⟩,Z1606,Z3322,Z5272⟩,⟨⟨(R Z985 u84 84),(R Z7699 u94 94),(R Z985 u84 84),(R Z985 u84 84)⟩,Z1943,Z3724,(R Z5513 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5791,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1185,(R u107 Z2272 107),Z4376⟩,⟨⟨(R u72 Z402 72),(R Z7142 u94 94),(R u72 Z402 72),(R u72 Z402 72)⟩,Z1419,(R u49 Z2688 49),Z4652⟩,⟨⟨(R Z750 u47 47),Z7450,(R Z750 u47 47),(R Z750 u47 47)⟩,(R (R Z1673 u94 94) u128 128),Z3464,(R Z5378 u84 84)⟩,⟨Z1008,(R (R Z2043 u101 101) u111 111),Z3862,Z5548⟩⟩,⟨⟨⟨Z141,Z6758,Z141,Z141⟩,Z1236,(R (R Z2457 u16 16) u47 47),Z4408⟩,⟨⟨(R Z509 u90 90),(R Z7294 u16 16),(R Z509 u90 90),(R Z509 u90 90)⟩,Z1467,Z2885,Z4956⟩,⟨⟨(R u78 Z816 78),Z7514,(R u78 Z816 78),(R u78 Z816 78)⟩,Z1781,Z3574,Z5450⟩,⟨Z1100,(R Z2075 u8 8),Z4076,Z5581⟩⟩,⟨⟨⟨(R u78 Z282 78),Z6833,(R u78 Z282 78),(R u78 Z282 78)⟩,Z1313,(R (R (R u113 Z2521 113) u117 117) u121 121),Z4504⟩,⟨⟨Z567,(R (R Z7353 u16 16) u94 94),Z567,Z567⟩,(R u63 Z1576 63),(R Z3076 u58 58),(R Z5209 u90 90)⟩,⟨⟨Z898,(R Z7597 u94 94),Z898,Z898⟩,Z1853,Z3672,Z5477⟩,⟨Z1122,(R u45 (R u43 Z2103 43) 45),(R Z4212 u93 93),(R Z5634 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5763,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1162,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z4332⟩,⟨⟨(R u72 Z382 72),Z6960,(R u72 Z382 72),(R u72 Z382 72)⟩,Z1399,Z2643,Z4576⟩,⟨⟨(R u45 Z634 45),Z7426,(R u45 Z634 45),(R u45 Z634 45)⟩,(R (R Z1622 u93 93) u127 127),Z3339,(R Z5317 u84 84)⟩,⟨⟨Z991,Z7713,Z991,Z991⟩,(R (R (R Z1990 u101 101) u110 110) u118 118),Z3758,(R Z5517 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5807,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1190,(R u107 Z2276 107),Z4384⟩,⟨⟨(R u65 Z434 65),Z7196,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1425,(R u63 Z2795 63),Z4676⟩,⟨⟨(R Z775 u111 111),(R Z7458 u94 94),(R Z775 u111 111),(R Z775 u111 111)⟩,(R (R Z1677 u94 94) u128 128),Z3489,Z5426⟩,⟨Z1064,(R (R Z2048 u101 101) u111 111),Z3868,Z5555⟩⟩,⟨⟨⟨(R u72 Z180 72),Z6785,(R u72 Z180 72),(R u72 Z180 72)⟩,(R u72 Z1243 72),(R (R (R Z2485 u110 110) u111 111) u128 128),(R Z4444 u90 90)⟩,⟨⟨(R u43 Z531 43),(R (R Z7303 u16 16) u118 118),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1477,(R (R Z2892 u118 118) u128 128),Z4963⟩,⟨⟨(R u72 Z820 72),(R Z7536 u94 94),(R u72 Z820 72),(R u72 Z820 72)⟩,(R u43 Z1793 43),Z3591,(R Z5459 u93 93)⟩,⟨Z1104,Z2083,Z4092,(R (R Z5603 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u78 Z290 78),Z6857,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1324,(R u122 (R u113 Z2556 113) 122),(R Z4524 u93 93)⟩,⟨⟨(R Z590 u16 16),(R Z7377 u16 16),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u63 Z1582 63),(R u122 Z3094 122),Z5216⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R Z7608 u118 118),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,Z1863,Z3684,Z5485⟩,⟨(R (R Z1143 u94 94) u118 118),Z2177,Z4236,(R Z5647 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5771,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1174,(R u43 Z2245 43),Z4352⟩,⟨⟨(R u72 Z391 72),(R Z6978 u118 118),(R u72 Z391 72),(R u72 Z391 72)⟩,Z1410,Z2648,Z4596⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R Z7435 u94 94),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,Z1626,Z3433,(R Z5324 u84 84)⟩,⟨⟨Z995,(R Z7776 u94 94),Z995,Z995⟩,(R (R Z1995 u110 110) u118 118),Z3774,Z5527⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5828,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1194,(R u45 Z2301 45),Z4392⟩,⟨⟨Z459,Z7227,Z459,Z459⟩,Z1445,Z2819,Z4700⟩,⟨⟨(R u78 Z807 78),Z7489,(R u78 Z807 78),(R u78 Z807 78)⟩,Z1731,Z3517,(R Z5433 u90 90)⟩,⟨(R Z1091 u117 117),Z2052,Z3883,Z5562⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6796,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1302 u90 90) u93 93) u121 121),(R u49 Z2495 49),(R Z4458 u90 90)⟩,⟨⟨(R u107 Z548 107),(R (R Z7328 u16 16) u118 118),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1520,(R u122 (R (R Z2996 u90 90) u121 121) 122),Z4975⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7569 u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u107 Z1827 107),Z3615,Z5465⟩,⟨Z1108,(R u72 Z2088 72),Z4108,(R Z5610 u90 90)⟩⟩,⟨⟨⟨Z320,Z6869,Z320,Z320⟩,Z1382,(R u49 Z2588 49),(R Z4536 u93 93)⟩,⟨⟨Z594,Z7400,Z594,Z594⟩,(R u63 Z1587 63),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z5224 u93 93)⟩,⟨⟨Z941,(R Z7654 u94 94),Z941,Z941⟩,Z1880,Z3710,Z5494⟩,⟨(R (R Z1147 u94 94) u118 118),(R (R Z2203 u105 105) u110 110),(R Z4256 u84 84),Z5676⟩⟩⟩,⟨⟨⟨⟨Z35,Z5779,Z35,Z35⟩,Z1178,(R u43 Z2251 43),Z4360⟩,⟨⟨(R u72 Z395 72),(R Z7006 u94 94),(R u72 Z395 72),(R u72 Z395 72)⟩,Z1414,(R Z2677 u84 84),Z4628⟩,⟨⟨Z735,(R Z7440 u118 118),Z735,Z735⟩,(R Z1646 u16 16),Z3439,(R (R Z5347 u84 84) u90 90)⟩,⟨Z1001,(R Z2018 u47 47),Z3858,(R Z5534 u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5857,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1229,(R u45 Z2330 45),Z4400⟩,⟨⟨(R u78 Z492 78),Z7242,(R u78 Z492 78),(R u78 Z492 78)⟩,(R (R Z1460 u84 84) u90 90),(R (R Z2835 u117 117) u127 127),(R Z4940 u84 84)⟩,⟨⟨(R u72 Z812 72),Z7501,(R u72 Z812 72),(R u72 Z812 72)⟩,Z1772,Z3540,(R Z5443 u93 93)⟩,⟨Z1096,Z2060,Z4056,Z5569⟩⟩,⟨⟨⟨Z247,Z6812,Z247,Z247⟩,Z1308,(R u113 Z2510 113),Z4488⟩,⟨⟨(R u107 Z557 107),(R (R Z7339 u16 16) u118 118),(R u107 Z557 107),(R u107 Z557 107)⟩,(R Z1540 u14 14),(R u107 Z3033 107),Z4998⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7575,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1841,Z3652,Z5470⟩,⟨Z1112,(R u72 Z2093 72),Z4200,(R Z5614 u90 90)⟩⟩,⟨⟨⟨(R u72 Z333 72),(R (R Z6923 u16 16) u94 94),(R u72 Z333 72),(R u72 Z333 72)⟩,Z1388,(R u113 Z2605 113),Z4556⟩,⟨⟨Z606,Z7411,Z606,Z606⟩,(R u63 Z1591 63),(R u64 (R u63 Z3272 63) 64),(R Z5247 u93 93)⟩,⟨⟨Z960,Z7690,Z960,Z960⟩,Z1887,Z3718,Z5500⟩,⟨Z1151,(R u43 Z2224 43),(R Z4294 u84 84),Z5702⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14129 ok14129)
