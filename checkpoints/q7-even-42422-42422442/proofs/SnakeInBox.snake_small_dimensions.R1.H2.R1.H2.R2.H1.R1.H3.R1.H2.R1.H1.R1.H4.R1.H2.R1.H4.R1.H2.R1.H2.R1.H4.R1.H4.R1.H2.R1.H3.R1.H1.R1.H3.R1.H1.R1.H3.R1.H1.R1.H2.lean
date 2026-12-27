import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s36364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023543) (lf 57349) (lf 57349)) (node (lf 1279038238836817932) (lf 10939924496) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325087) (lf 7084306415907579953182) (lf 12819325087) (lf 12819325087)) (node (lf 679963) (lf 1062937482385784844) (lf 679963) (lf 679963))) (node (node (lf 40134926082057) (lf 141304224686273) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912532487) (lf 16913031292) (lf 6912532487) (lf 6912532487)) (node (lf 1646665) (lf 13691617356) (lf 1646665) (lf 1646665)) (node (lf 876645) (lf 13154648132) (lf 876645) (lf 876645))) (node (node (lf 43432789794823) (lf 3326245) (lf 43432789794823) (lf 43432789794823)) (node (lf 1958031) (lf 7600977371862391160848) (lf 1958031) (lf 1958031)) (node (lf 8707854107422429315212) (lf 9371873836529263165504) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789159081) (lf 8781695105466144456742) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117110136316053) (lf 3440987) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098979476296319124) (lf 864783491727163420) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 696403) (lf 14161313828) (lf 696403) (lf 696403)) (node (lf 140203773485263) (lf 1153035866567475262) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 1335443) (lf 16980599027) (lf 1335443) (lf 1335443)) (node (lf 8191075032088930599054) (lf 954870333990141982) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197744801) (lf 9297996769550045495326) (lf 141300197744801) (lf 141300197744801)) (node (lf 1663131) (lf 101164599672846) (lf 1663131) (lf 1663131))) (node (node (lf 110511187435657) (lf 3350935) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342766245) (lf 864770297587531792) (lf 11342766245) (lf 11342766245)) (node (lf 128106595131529) (lf 1144052855360962684) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990819) (lf 140753327358060) (lf 1990819) (lf 1990819))) (node (node (lf 9346855575561) (lf 3424567) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953428137) (lf 918817891967795224) (lf 12953428137) (lf 12953428137)) (node (lf 1712209) (lf 113263120072776) (lf 1712209) (lf 1712209)) (node (lf 16846282987) (lf 129754318340146) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893331) (lf 3178857) (lf 10268893331) (lf 10268893331)) (node (lf 3825639449) (lf 864790088797028380) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406084) (lf 2097375) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16175194349))) (node (node (node (lf 11074084997) (lf 141304224719085) (lf 11074084997) (lf 11074084997)) (node (lf 1008894837821472912) (lf 1144013272338382900) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 42336097181701) (lf 139648580960286) (lf 42336097181701) (lf 42336097181701)) (node (lf 16980386013) (lf 97866467393556) (lf 16980386013) (lf 16980386013))) (node (node (lf 13624254603) (lf 3293455) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160329) (lf 7600815242275805528080) (lf 128105521160329) (lf 128105521160329)) (node (lf 99740291179273090748661770) (lf 7600923351756606799930) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241445) (lf 8560118002699601379364) (lf 15638241445) (lf 15638241445))) (node (node (lf 10805715085) (lf 3260741) (lf 10805715085) (lf 10805715085)) (node (lf 92487031319405306755432466) (lf 1008900884732313624) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843418129) (lf 9298113889528636407886) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091621) (lf 1153025970560024632) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 101715631349911) (lf 3408241) (lf 101715631349911) (lf 101715631349911)) (node (lf 864792845361676440) (lf 1080969471201902620) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 103367511432038938879508502) (lf 8781388844198808289288) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1990771))) (node (node (node (lf 10134560903) (lf 141304358953199) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414891845003001860) (lf 13423108168) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 131952670539816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 1044925284241702948) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787531) (lf 3375389) (lf 112709673787531) (lf 112709673787531)) (node (lf 95119232770189) (lf 7600896307069098344464) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827885064449117683724) (lf 139650460008506) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257831) (lf 1153051257985663012) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944596496403) (lf 3440975) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638464533) (lf 113259898847256) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 139654083887216) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574827) (lf 114362363281476) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7969822190145161560200) (lf 3539325) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362592315) (lf 1008919572671741980) (lf 4362592315) (lf 4362592315)) (node (lf 6510288981) (lf 8560145008904202862600) (lf 6510288981) (lf 6510288981)) (lf 64328208916533)))) (node (node (node (node (lf 1106053) (lf 974951) (lf 1106053) (lf 1106053)) (node (lf 10478164980977407000588) (lf 10200834072) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1144019871287689374) (lf 954857689606422558) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 104576584825608356753915930) (lf 7674674273965792755724) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 79791760605869319544422404) (lf 1157564759124345024) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035920284480454790) (lf 17047249022) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874249) (lf 13825835086) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925349) (lf 16375873652) (lf 1925349) (lf 1925349))) (node (node (lf 87420906365067) (lf 3309863) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040386703) (lf 8265069165716397735952) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465414) (lf 9371900858127027437632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1049465172316979368) (lf 8781478934883053535274) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 954862087250813074) (lf 3375457) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228325427) (lf 1008898681950502940) (lf 4228325427) (lf 4228325427)) (node (lf 1745107) (lf 140752455024682) (lf 1745107) (lf 1745107)) (node (lf 17114718439) (lf 1153052362060709992) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 872488965) (lf 17114816747) (lf 872488965) (lf 872488965)) (node (lf 8191210140077751713934) (lf 13087522846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559265) (lf 8855301933377975222302) (lf 17248559265) (lf 17248559265)) (node (lf 6510321749) (lf 129751902421006) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379382255801213173892) (lf 3211529) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637749927) (lf 1008885487810871312) (lf 15637749927) (lf 15637749927)) (node (lf 128107668906121) (lf 105565196386356) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852597349) (lf 7674593222366639472676) (lf 7852597349) (lf 7852597349))) (node (node (lf 1225023080250851340) (lf 3506491) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16174817453) (lf 10200776728) (lf 16174817453) (lf 16174817453)) (node (lf 44535523155985) (lf 138551887888456) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941613) (lf 7674701316454277955634) (lf 1941613) (lf 1941613))) (node (node (lf 10671546503) (lf 3342697) (lf 10671546503) (lf 10671546503)) (node (lf 35737953542185) (lf 927843783054671900) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002017000365523092) (lf 1071972722542493758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17248952559))) (node (node (node (lf 13221601413) (lf 1153060609606910172) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 13087752250) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 9297996775047603634216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1135030266232471756) (lf 1153022669609173012) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 13624500363) (lf 3457297) (lf 13624500363) (lf 13624500363)) (node (lf 1342130966965346338) (lf 837764098355052560) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15772278987) (lf 9371810782835944980538) (lf 15772278987) (lf 15772278987)) (node (lf 16443547845) (lf 107763145932836) (lf 16443547845) (lf 16443547845))) (node (node (lf 14026940553) (lf 3408201) (lf 14026940553) (lf 14026940553)) (node (lf 837768498751226002) (lf 8264952076524132401176) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 62128917192721) (lf 138552290541646) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057627309) (lf 8707908139066776682552) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 119307817394325) (lf 3359091) (lf 119307817394325) (lf 119307817394325)) (node (lf 11585104751532957909034) (lf 918844280247222300) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1777815) (lf 8781397851398063046664) (lf 1777815) (lf 1777815)) (lf 16846332147))) (node (node (node (lf 13355835527) (lf 9445881521099734106334) (lf 13355835527) (lf 13355835527)) (node (lf 125906229469349) (lf 13691805772) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302198343) (lf 954862088592457780) (lf 5302198343) (lf 5302198343)) (node (lf 141302345474257) (lf 11141382182) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112711552868493) (lf 3490077) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218125) (lf 7379562399781945344016) (lf 15906218125) (lf 15906218125)) (node (lf 114912724082829) (lf 7822320312737077985344) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 7674647266661679644710) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 3375445) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716797751741530132) (lf 138548666662936) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709085556881) (lf 882782498349154316) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438291535) (lf 127557308317776) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1946378251) (lf 3441023) (lf 1946378251) (lf 1946378251)) (node (lf 8523358271) (lf 1135023662652096540) (lf 8523358271) (lf 8523358271)) (node (lf 6510288921) (lf 8781695088973470040072) (lf 6510288921) (lf 6510288921)) (lf 139104664576181)))) (node (node (node (node (lf 1597573) (lf 2056315) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777399830) (lf 92369915805724) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 21475369022) (lf 1135001674701570078) (lf 21475369022) (lf 21475369022)) (node (lf 2056413) (lf 8707800028486463782924) (lf 2056413) (lf 2056413))) (node (node (lf 110510650499207) (lf 1157563658807279808) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112241189) (lf 6641512492847125954576) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 14228488276) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925351) (lf 140750240350270) (lf 1925351) (lf 1925351))) (node (node (lf 113810124972175) (lf 3244331) (lf 113810124972175) (lf 113810124972175)) (node (lf 1417361) (lf 116557896908816) (lf 1417361) (lf 1417361)) (node (lf 100949364644899552838074382) (lf 131954281152576) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742795) (lf 17181261866) (lf 7315742795) (lf 7315742795))) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (node (lf 4228276263) (lf 112161729380380) (lf 4228276263) (lf 4228276263)) (node (lf 1744981) (lf 13154017348) (lf 1744981) (lf 1744981)) (lf 62129856946281))) (node (node (node (lf 1409392645) (lf 9372081034555501134010) (lf 1409392645) (lf 1409392645)) (node (lf 106113677910161) (lf 98967590559796) (lf 106113677910161) (lf 106113677910161)) (node (lf 581699) (lf 109961766567966) (lf 581699) (lf 581699)) (node (lf 6241820749) (lf 1062937482922655764) (lf 6241820749) (lf 6241820749))) (node (node (lf 1006739467) (lf 3178765) (lf 1006739467) (lf 1006739467)) (node (lf 11342749833) (lf 774706006990241808) (lf 11342749833) (lf 11342749833)) (node (lf 8560262138234951729288) (lf 113261777895476) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693637) (lf 6789203550022498926628) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956877) (lf 3440961) (lf 9731956877) (lf 9731956877)) (node (lf 16174620817) (lf 7379409281792660979736) (lf 16174620817) (lf 16174620817)) (node (lf 62128917192783) (lf 113263388508236) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930637) (lf 107764488110136) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10330428896601853558792) (lf 3309933) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703129) (lf 12482723868) (lf 106115288703129) (lf 106115288703129)) (node (lf 729111) (lf 1152998479547695112) (lf 729111) (lf 729111)) (lf 16175177961))) (node (node (node (lf 7231862348606289805445) (lf 14093884496544902529118) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351843) (lf 954868685058244672) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 8855301938875533361192) (lf 117111478853765) (lf 117111478853765)) (node (lf 778271) (lf 130851816718356) (lf 778271) (lf 778271))) (node (node (lf 15944059559941) (lf 3227925) (lf 15944059559941) (lf 15944059559941)) (node (lf 15772000427) (lf 1008900884195442704) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162635) (lf 9298077849736501100602) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449944167) (lf 134151425392676) (lf 7449944167) (lf 7449944167))) (node (node (lf 3422773267) (lf 3293515) (lf 3422773267) (lf 3422773267)) (node (lf 1089973376418857106) (lf 102264782405656) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178595533) (lf 9372026969911710318676) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127393965) (lf 1153051259327840312) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 119307817394313) (lf 3187075) (lf 119307817394313) (lf 119307817394313)) (node (lf 94905178124557991190806554) (lf 13422362652) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827015) (lf 8560117987306438590472) (lf 1827015) (lf 1827015)) (lf 9224480056519836713138))) (node (node (node (lf 1122313) (lf 9408965512754617893054) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 15033172003) (lf 125906229436549) (lf 125906229436549)) (node (lf 5302181895) (lf 1008908582655885370) (lf 5302181895) (lf 5302181895)) (node (lf 141302345441441) (lf 140748629737510) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 7527046280383705464964) (lf 3440927) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1564843) (lf 8855301925681393827856) (lf 1564843) (lf 1564843)) (node (lf 114912724033677) (lf 7600977398250670227520) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454227529) (lf 8781478932684030279718) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46732801187861) (lf 3490133) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573477) (lf 864777994168942620) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178546321) (lf 14161182740) (lf 132505178546321) (lf 132505178546321)) (node (lf 13503584177088541573198) (lf 129757942218856) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 3959676955) (lf 1597475) (lf 3959676955) (lf 3959676955)) (node (lf 69823216705567) (lf 1135030259721961500) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564368537) (lf 6051198665889813790732) (lf 14564368537) (lf 14564368537)) (lf 139104664330421)))) (node (node (node (node (lf 1597575) (lf 8523833459) (lf 1597575) (lf 1597575)) (node (lf 105014166282395) (lf 116553870237724) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691389089) (lf 9297969747952281223198) (lf 106115691389089) (lf 106115691389089)) (node (lf 1728715) (lf 1044923084010487822) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499205) (lf 3227907) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833158153) (lf 711647907975233552) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 1135039059036438640) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 1044949473497514064) (lf 1990891) (lf 1990891))) (node (node (lf 13892706439) (lf 3424565) (lf 13892706439) (lf 13892706439)) (node (lf 1974441) (lf 138548129792016) (lf 1974441) (lf 1974441)) (node (lf 8191291231262545068174) (lf 7600977402648716738632) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7181262891) (lf 1153022671622438962) (lf 7181262891) (lf 7181262891))) (node (node (lf 204823) (lf 3195235) (lf 204823) (lf 204823)) (node (lf 11437512784544570589206) (lf 131952938975260) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 102762089264516544363790356) (lf 15839518828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1657386792662171728))) (node (node (node (lf 4630683653) (lf 1711436586065756252) (lf 4630683653) (lf 4630683653)) (node (lf 123705863905425) (lf 1409091) (lf 123705863905425) (lf 123705863905425)) (node (lf 1663171) (lf 9371900839435329765406) (lf 1663171) (lf 1663171)) (node (lf 6241755165) (lf 90169885884436) (lf 6241755165) (lf 6241755165))) (node (node (lf 5033517067) (lf 3326221) (lf 5033517067) (lf 5033517067)) (node (lf 128104447385737) (lf 6641584550441164013584) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302231115) (lf 131953475846196) (lf 5302231115) (lf 5302231115)) (node (lf 6778560549) (lf 9002812838871671652388) (lf 6778560549) (lf 6778560549))) (node (node (lf 10805715087) (lf 3547567) (lf 10805715087) (lf 10805715087)) (node (lf 3959857203) (lf 92369177608216) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418185) (lf 138552156323916) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 130854232637496) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10330573028832560971784) (lf 3244399) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565532881064) (lf 918839882200645660) (lf 105565532881064) (lf 105565532881064)) (node (lf 778263) (lf 1071944681372106760) (lf 778263) (lf 778263)) (lf 17248952553))) (node (node (node (lf 4764803079) (lf 115457101795695841518534718) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 12886237248) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 7822320299542938452008) (lf 125907840311429) (lf 125907840311429)) (node (lf 1826975) (lf 747687708834709540) (lf 1826975) (lf 1826975))) (node (node (lf 9887797105876965343236) (lf 3408153) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8633913990596238000266) (lf 1144008873016803344) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162573) (lf 123157785346106) (lf 59928820162573) (lf 59928820162573)) (node (lf 6912794663) (lf 8560226089090658467876) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 3457357) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864371) (lf 7822320290746845429784) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912858284177) (lf 131956428636256) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007368015970476) (lf 129755123646526) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7969714099905612644488) (lf 3416479) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004372998013082) (lf 1008918473160097820) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1630359) (lf 104462731952136) (lf 1630359) (lf 1630359)) (lf 64329148440629))) (node (node (node (lf 13745036271621) (lf 141304358904033) (lf 13745036271621) (lf 13745036271621)) (node (lf 8412526037914533249156) (lf 16107462768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512007) (lf 1008916279237279816) (lf 13490512007) (lf 13490512007)) (node (lf 9445746397716005191840) (lf 855785095008075832) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1171471) (lf 3178789) (lf 1171471) (lf 1171471)) (node (lf 1368207) (lf 7600959357463881646096) (lf 1368207) (lf 1368207)) (node (lf 8707854109071898132676) (lf 7822347334334842257472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807456308923179341512744) (lf 17181229094) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117108257235091) (lf 3490135) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025301) (lf 1080950779503951900) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855378520966094717072) (lf 1826976) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203907735783) (lf 134156257230956) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12550627475) (lf 837759150552727568) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117051) (lf 1144046255204073500) (lf 140200686117051) (lf 140200686117051)) (node (lf 761931) (lf 828750301762093068) (lf 761931) (lf 761931)) (lf 1135041812513849524))))) (node (node (node (node (node (lf 90117) (lf 8523800691) (lf 90117) (lf 90117)) (node (lf 10478164980977407000588) (lf 9664225296) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325179) (lf 7379454321087469649950) (lf 17114325179) (lf 17114325179)) (node (lf 1007691) (lf 140748226920460) (lf 1007691) (lf 1007691))) (node (node (lf 79790579942186610048679940) (lf 141304224555201) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10847144904496058220550) (lf 17046683683) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874309) (lf 1135019267827138636) (lf 57729796874309) (lf 57729796874309)) (node (lf 876647) (lf 13959954512) (lf 876647) (lf 876647))) (node (node (lf 9961376916589078724614) (lf 3162407) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11476983951) (lf 8265060158517142978576) (lf 11476983951) (lf 11476983951)) (node (lf 8707854109071898083468) (lf 8855392024062220468288) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080992019110461640) (lf 7674674290458467172394) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117110136283269) (lf 3490139) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 900812289282998300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 680003) (lf 855774095529721892) (lf 680003) (lf 680003)) (node (lf 17114718443) (lf 1153049061109858372) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1597587) (lf 16980599019) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843104918) (lf 10603487262) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526433) (lf 9371783745845017919518) (lf 12953526433) (lf 12953526433)) (node (lf 2056347) (lf 7674674275065304383502) (lf 2056347) (lf 2056347))) (node (node (lf 110512261177481) (lf 3547567) (lf 110512261177481) (lf 110512261177481)) (node (lf 92919941079177) (lf 900799095143366672) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668971721) (lf 102266661453876) (lf 128107668971721) (lf 128107668971721)) (node (lf 8929278100447367282850) (lf 140753864228980) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898509) (lf 3522871) (lf 44531361898509) (lf 44531361898509)) (node (lf 11611218065) (lf 927825091356753944) (lf 11611218065) (lf 11611218065)) (node (lf 44535523156041) (lf 116561655005256) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943819) (lf 130853829984306) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671562903) (lf 3211625) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 12080021532) (lf 4362543145) (lf 4362543145)) (node (lf 8117540287063797563540) (lf 936853181668393022) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141303419363561))) (node (node (node (lf 13221568645) (lf 9445872513900345131228) (lf 13221568645) (lf 13221568645)) (node (lf 1008911880453079192) (lf 12482723875) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926090784102505085681668) (lf 11544100904) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832804045) (lf 9002812830075578630164) (lf 14832804045) (lf 14832804045))) (node (node (lf 10403045515) (lf 3326223) (lf 10403045515) (lf 10403045515)) (node (lf 8560118005452542083208) (lf 7822176171160722800656) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893214411) (lf 8265006138411358617658) (lf 13893214411) (lf 13893214411)) (node (lf 16443613413) (lf 8781478931584518651940) (lf 16443613413) (lf 16443613413))) (node (node (lf 14026940557) (lf 3293509) (lf 14026940557) (lf 14026940557)) (node (lf 102816485367955) (lf 1080958478770372632) (lf 102816485367955) (lf 102816485367955)) (node (lf 62128917192777) (lf 9371900865823608832078) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823949) (lf 8560226100085774745656) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 101715094462601) (lf 3457393) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 12885426204) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 1153011673687425032) (lf 1827033) (lf 1827033)) (lf 7852679219))) (node (node (node (lf 11208302727) (lf 141304358953151) (lf 11208302727) (lf 11208302727)) (node (lf 10773348927598900822020) (lf 13422362691) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 138549740404776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348696) (lf 1071946882005975076) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112711552835723) (lf 3391773) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739125925) (lf 8855274904083629555728) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 9372080998813587701818) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 1153055656032239652) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190509587) (lf 3457359) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864357) (lf 116558433779736) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579145) (lf 139654889193596) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856897103) (lf 129755526299716) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 1080977167783411740) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973385289) (lf 1153025967338799112) (lf 5973385289) (lf 5973385289)) (lf 13724936101522781798452)))) (node (node (node (node (lf 1138821) (lf 17114783987) (lf 1138821) (lf 1138821)) (node (lf 1279072873654419468) (lf 10939990040) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1581121) (lf 1008900885134966814) (lf 1581121) (lf 1581121)) (node (lf 1827037) (lf 8560117989505461846028) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605869320014209030) (lf 1157564759124213952) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1384489) (lf 1144052856904466556) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 1135020367338766414) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990885) (lf 2097312) (lf 1990885) (lf 1990885))) (node (node (lf 9731956875) (lf 3326247) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176328683662) (lf 8855364976076177129488) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100948774286038799349235726) (lf 8855446067257749012544) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080992019110232232) (lf 107763548586026) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7822230218758660702340) (lf 3408225) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825623079) (lf 1080956277062172700) (lf 3825623079) (lf 3825623079)) (node (lf 1728707) (lf 14161428530) (lf 1728707) (lf 1728707)) (lf 17114718415))) (node (node (node (lf 1409359877) (lf 17114816699) (lf 1409359877) (lf 1409359877)) (node (lf 88521357598865) (lf 864783498371137576) (lf 88521357598865) (lf 88521357598865)) (node (lf 1153027620231119008) (lf 105563719991326) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6510321741) (lf 17181032462) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454313395251101828) (lf 3227913) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335497) (lf 1080943082922541072) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769540) (lf 109963242962996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258181) (lf 8560036937906308562980) (lf 7047258181) (lf 7047258181))) (node (node (lf 1225023080250851336) (lf 3350935) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16174653585) (lf 1134990677302804504) (lf 16174653585) (lf 16174653585)) (node (lf 53331750412361) (lf 139651399532616) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727060930667) (lf 8560226096787239862322) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 711652314142883974) (lf 3178861) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737953542169) (lf 954865381221548060) (lf 35737953542169) (lf 35737953542169)) (node (lf 729171) (lf 720652915320127496) (lf 729171) (lf 729171)) (lf 16175194321))) (node (node (node (lf 11074183301) (lf 1139548161054703836) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 900825489529700416) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 7379562412976084877352) (lf 117111747322053) (lf 117111747322053)) (node (lf 794719) (lf 107762072190996) (lf 794719) (lf 794719))) (node (node (lf 7453250302387237781643) (lf 3490065) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1342130965958639626) (lf 900814493138354192) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 13893197963) (lf 109963645616186) (lf 13893197963) (lf 13893197963)) (node (lf 16443547813) (lf 114360215797796) (lf 16443547813) (lf 16443547813))) (node (node (lf 14027071633) (lf 3424585) (lf 14027071633) (lf 14027071633)) (node (lf 1089973376486105250) (lf 98966247473176) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 101553901283135817486237712) (lf 139651802185806) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104127590605) (lf 8781695115361749106744) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 101715094446217) (lf 3178869) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751532957909018) (lf 927851479636181020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728711) (lf 93467615510536) (lf 1728711) (lf 1728711)) (lf 16443662515))) (node (node (node (lf 11208417415) (lf 9445881521099733975230) (lf 11208417415) (lf 11208417415)) (node (lf 99517413499013) (lf 13826023502) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912811079) (lf 1008905284121002036) (lf 6912811079) (lf 6912811079)) (node (lf 123709890896033) (lf 882796797167697958) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112711552835717) (lf 3522845) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 7527136352371890192400) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 8265042170506912530496) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 101166210285606) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190542357) (lf 3391829) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740197) (lf 139648178307096) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178579089) (lf 936825693877698572) (lf 132505178579089) (lf 132505178579089)) (node (lf 110621361578709332567834702) (lf 129756331606096) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3959660571) (lf 3473791) (lf 3959660571) (lf 3959660571)) (node (lf 69823350956063) (lf 1144030862041055260) (lf 69823350956063) (lf 69823350956063)) (node (lf 5973286937) (lf 1153049057083326472) (lf 5973286937) (lf 5973286937)) (lf 134706483601589)))) (node (node (node (node (lf 1138823) (lf 8523849851) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399822) (lf 13087637532) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028280) (lf 1144008873956327454) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810587) (lf 1153051256375050252) (lf 1810587) (lf 1810587))) (node (node (lf 92919001325703) (lf 3162371) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833174537) (lf 7084234350616960499728) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 15033794656) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990887) (lf 936856485370658884) (lf 1990887) (lf 1990887))) (node (node (lf 13892722831) (lf 3309867) (lf 13892722831) (lf 13892722831)) (node (lf 1974445) (lf 123154966773776) (lf 1974445) (lf 1974445)) (node (lf 131405666967695) (lf 9372026958916594040896) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742763) (lf 101167015591986) (lf 7315742763) (lf 7315742763))) (node (node (lf 1677910035) (lf 3514795) (lf 1677910035) (lf 1677910035)) (node (lf 4228276247) (lf 113261241024540) (lf 4228276247) (lf 4228276247)) (node (lf 64327403610133) (lf 13959323728) (lf 64327403610133) (lf 64327403610133)) (lf 62129856946257))) (node (node (node (lf 2483134469) (lf 2072701) (lf 2483134469) (lf 2483134469)) (node (lf 123705863954577) (lf 102266125443130) (lf 123705863954577) (lf 123705863954577)) (node (lf 614467) (lf 112160789856286) (lf 614467) (lf 614467)) (node (lf 8389369941) (lf 1071944682177413140) (lf 8389369941) (lf 8389369941))) (node (node (lf 2885787659) (lf 3195149) (lf 2885787659) (lf 2885787659)) (node (lf 15637749925) (lf 7084261372214724771856) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769480) (lf 116560312827956) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693605) (lf 97867541135396) (lf 7315693605) (lf 7315693605))) (node (node (lf 88520417992841) (lf 3473729) (lf 88520417992841) (lf 88520417992841)) (node (lf 16174817425) (lf 86871619387416) (lf 16174817425) (lf 16174817425)) (node (lf 53331750412305) (lf 116561923440716) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429734148749317144652) (lf 114361557975096) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10330573011789929414664) (lf 3342701) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101716973658265) (lf 1135009369000722460) (lf 101716973658265) (lf 101716973658265)) (node (lf 680007) (lf 720654014831771656) (lf 680007) (lf 680007)) (lf 17248952557))) (node (node (node (lf 1105927) (lf 14093884496544902398014) (lf 1105927) (lf 1105927)) (node (lf 1368227) (lf 954870336271843392) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 105564391079976) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843423) (lf 134150351650836) (lf 1843423) (lf 1843423))) (node (node (lf 42333143965709) (lf 3277077) (lf 42333143965709) (lf 42333143965709)) (node (lf 102815948431499) (lf 1080958478233501712) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928551710733) (lf 113262180548666) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047274535) (lf 17181212708) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3342667) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 9297996766251510611992) (lf 1482805) (lf 1482805)) (node (lf 114912858316945) (lf 138552693194836) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298240007368016167116) (lf 1153055657374416952) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 119309428072601) (lf 3219847) (lf 119309428072601) (lf 119309428072601)) (node (lf 855786745484361882) (lf 1144024264971190300) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023647) (lf 8707691939896383438856) (lf 2023647) (lf 2023647)) (lf 2007157))) (node (node (node (lf 13745036271623) (lf 141304359002353) (lf 13745036271623) (lf 13745036271623)) (node (lf 6641602578041397330052) (lf 15033720928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6912794631) (lf 1080966176693944378) (lf 6912794631) (lf 6912794631)) (node (lf 141302345375905) (lf 11409817642) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 918828891648401546) (lf 3473695) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1400975) (lf 105562780467216) (lf 1400975) (lf 1400975)) (node (lf 121510062301325) (lf 8265060184905422045248) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129453998121) (lf 104464745218086) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 83418980840614172431630340) (lf 3539285) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573461) (lf 918821190502694940) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353681) (lf 122606687879206) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503584177088541540430) (lf 130857453863016) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10671579283) (lf 79169333723152) (lf 10671579283) (lf 10671579283)) (node (lf 8523341855) (lf 1144037459110920220) (lf 8523341855) (lf 8523341855)) (node (lf 15101272265) (lf 7231790286609372577804) (lf 15101272265) (lf 15101272265)) (lf 134705544077493)))) (node (node (node (node (lf 1204363) (lf 8523833451) (lf 1204363) (lf 1204363)) (node (lf 88521357582479) (lf 1335324) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744825) (lf 7084387480700872769566) (lf 141300197744825) (lf 141300197744825)) (node (lf 2056403) (lf 1062937482520002574) (lf 2056403) (lf 2056403))) (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999397) (lf 756683904920027152) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 1144046258291196016) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925315) (lf 1062963872007028816) (lf 1925315) (lf 1925315))) (node (node (lf 13892837519) (lf 3506485) (lf 13892837519) (lf 13892837519)) (node (lf 1581201) (lf 139647641436176) (lf 1581201) (lf 1581201)) (node (lf 8781650092566125297806) (lf 8855355999663247949896) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040960235) (lf 104465550524466) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563207) (lf 3228003) (lf 2080563207) (lf 2080563207)) (node (lf 1515577) (lf 1409052) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 2097235) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1657386792662138960))) (node (node (node (lf 4630814725) (lf 1711436586065690716) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454617) (lf 1597612) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 123155906297886) (lf 1613893) (lf 1613893)) (node (lf 8389369885) (lf 7231862348601457147924) (lf 8389369885) (lf 8389369885))) (node (node (lf 9597722763) (lf 3162383) (lf 9597722763) (lf 9597722763)) (node (lf 12416524425) (lf 6862945479326081286160) (lf 12416524425) (lf 12416524425)) (node (lf 5167996939) (lf 138550545711156) (lf 5167996939) (lf 5167996939)) (node (lf 15906709733) (lf 1153019372147982372) (lf 15906709733) (lf 15906709733))) (node (node (lf 14026940559) (lf 3178821) (lf 14026940559) (lf 14026940559)) (node (lf 3557187603) (lf 837764098891923480) (lf 3557187603) (lf 3557187603)) (node (lf 44535388905489) (lf 139651667968076) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127639757) (lf 134152767569976) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (node (lf 105565532881048) (lf 927847081589604380) (lf 105565532881048) (lf 105565532881048)) (node (lf 974919) (lf 140748226887688) (lf 974919) (lf 974919)) (lf 16175145169))) (node (node (node (lf 2617368583) (lf 141304358985975) (lf 2617368583) (lf 2617368583)) (node (lf 10773132748219717271556) (lf 12885450816) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 125908377182341) (lf 7822347321140702724136) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843297) (lf 828752502127525924) (lf 1843297) (lf 1843297))) (node (node (lf 9887797112474236461066) (lf 3424537) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11611234469) (lf 8855247882485865283600) (lf 11611234469) (lf 11611234469)) (node (lf 59928551661581) (lf 131953878499386) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 8707908128071660404772) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013756563) (lf 3490125) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 8265042148516679974936) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353743) (lf 138553498501216) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298226494919463764140) (lf 130854635290686) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7969822190145161576596) (lf 3441021) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126002723126591642) (lf 1080976068271767580) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2023575) (lf 114358336749576) (lf 2023575) (lf 2023575)) (lf 68727329300565))) (node (node (node (lf 22541666230281) (lf 141304358904001) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526040113556504708) (lf 16107724912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503843527) (lf 13423181896) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397716005126304) (lf 1044936279357980728) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 43431850270731) (lf 3195173) (lf 43431850270731) (lf 43431850270731)) (node (lf 1958055) (lf 7822320286348798918672) (lf 1958055) (lf 1958055)) (node (lf 8117504253868195217548) (lf 8265069192104676802624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282128667113555558440) (lf 8560145025396877279270) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136283283) (lf 3539287) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 10603446300) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855446076609906966672) (lf 17181179987) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203907735759) (lf 17181802604) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12550627467) (lf 927831143100301328) (lf 12550627467) (lf 12550627467)) (node (lf 12953575583) (lf 16912449564) (lf 12953575583) (lf 12953575583)) (node (lf 1007709) (lf 10738565132) (lf 1007709) (lf 1007709)) (lf 1103514964915290292))))) (node (node (node (node (node (lf 90119) (lf 8523800679) (lf 90119) (lf 90119)) (node (lf 1279072873654468628) (lf 13087408144) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140200551866527) (lf 92369580261406) (lf 140200551866527) (lf 140200551866527)) (node (lf 614427) (lf 7231862344203410636812) (lf 614427) (lf 614427))) (node (node (lf 79791760533807327459983364) (lf 141303419248833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11342766215) (lf 17046986878) (lf 11342766215) (lf 11342766215)) (node (lf 44535120437257) (lf 1144026467081896012) (lf 44535120437257) (lf 44535120437257)) (node (lf 106994141370981130044981282) (lf 15570567272) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961593089371192508422) (lf 3211559) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819193999) (lf 8855355968876922372112) (lf 12819193999) (lf 12819193999)) (node (lf 1695823) (lf 116561118134336) (lf 1695823) (lf 1695823)) (node (lf 1080992019110461608) (lf 8560118005998136262698) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 810731505810817156) (lf 3539291) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098977826827436180) (lf 918826688060915740) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 942163) (lf 140752454991910) (lf 942163) (lf 942163)) (node (lf 16040943823) (lf 9003074065242245660740) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 7158066364012550996100) (lf 16980598971) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627843104910) (lf 10940039198) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17248559289) (lf 7527136360068471586846) (lf 17248559289) (lf 17248559289)) (node (lf 9224371956932425629850) (lf 8707691943194918322190) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110512261243017) (lf 3457287) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416524455) (lf 918813493921284112) (lf 12416524455) (lf 12416524455)) (node (lf 119311039013001) (lf 9297996781644673400884) (lf 119311039013001) (lf 119311039013001)) (node (lf 1876069) (lf 91270471270436) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898505) (lf 3359035) (lf 44531361898505) (lf 44531361898505)) (node (lf 16174653609) (lf 1008889885857382424) (lf 16174653609) (lf 16174653609)) (node (lf 53331750412365) (lf 123158724870216) (lf 53331750412365) (lf 53331750412365)) (node (lf 15772246187) (lf 134152364916786) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268893319) (lf 3228009) (lf 10268893319) (lf 10268893319)) (node (lf 4362543129) (lf 864793387331960860) (lf 4362543129) (lf 4362543129)) (node (lf 9003002018649834406036) (lf 950373883335802942) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507192074449))) (node (node (node (lf 10000375941) (lf 1153060609606975724) (lf 10000375941) (lf 10000375941)) (node (lf 1008911880453079184) (lf 12483584058) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681079912863791333380) (lf 98967321215016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353237) (lf 101165002326036) (lf 16980353237) (lf 16980353237))) (node (node (lf 11476787339) (lf 3375377) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 92368640737296) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 105565599039546) (lf 15772262603) (lf 15772262603)) (node (lf 15906676933) (lf 9002839860469435924516) (lf 15906676933) (lf 15906676933))) (node (node (lf 10805715081) (lf 3342661) (lf 10805715081) (lf 10805715081)) (node (lf 133603213615283) (lf 11543969816) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750363153) (lf 123159127523406) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104396091597) (lf 8707800052675719594040) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 88520954912905) (lf 3482023) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576115755) (lf 1135012667535654940) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 7010510420318724866056) (lf 1777863) (lf 1777863)) (lf 111830139851395719213236274))) (node (node (node (lf 13355786375) (lf 141304358887615) (lf 13355786375) (lf 13355786375)) (node (lf 99517413531813) (lf 13423370312) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 139649252048936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457348688) (lf 140748495519780) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95117487743109) (lf 3440925) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611185293) (lf 102264245534736) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939109294114897932) (lf 7527172407557188288576) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911047) (lf 93469628776486) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801122323) (lf 3539279) (lf 46732801122323) (lf 46732801122323)) (node (lf 64325255864341) (lf 123155503644696) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724066449) (lf 630578720192692232) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826572574799) (lf 130855037943876) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080612379) (lf 3383707) (lf 2080612379) (lf 2080612379)) (node (lf 69823350956091) (lf 13825064988) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973385241) (lf 8560226073697495678984) (lf 5973385241) (lf 5973385241)) (lf 13724904574675183108148)))) (node (node (node (node (lf 1204357) (lf 17114783975) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 10201096216) (lf 1302559) (lf 1302559)) (node (lf 175926223028280) (lf 1080958479173025822) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810643) (lf 129751768203276) (lf 1810643) (lf 1810643))) (node (node (lf 79791760605869320014209028) (lf 9482770506746634698944) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833174565) (lf 684626310076760080) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135164195684672269221896) (lf 1008922876307046484) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876163) (lf 936853186835775550) (lf 1876163) (lf 1876163))) (node (node (lf 87420906365063) (lf 3162411) (lf 87420906365063) (lf 87420906365063)) (node (lf 1417385) (lf 113259361976336) (lf 1417385) (lf 1417385)) (node (lf 100949364644900102929465358) (lf 123158187999296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080992018976014504) (lf 114360618450986) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 954862087049461892) (lf 3440993) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825623063) (lf 11274616860) (lf 3825623063) (lf 3825623063)) (node (lf 1990867) (lf 140752455139384) (lf 1990867) (lf 1990867)) (lf 9372026984762366017742))) (node (node (node (lf 2483101701) (lf 16846315707) (lf 2483101701) (lf 2483101701)) (node (lf 106113677910169) (lf 11275624488) (lf 106113677910169) (lf 106113677910169)) (node (lf 1597507) (lf 9371810767442782191646) (lf 1597507) (lf 1597507)) (node (lf 8389402717) (lf 828750302298963988) (lf 8389402717) (lf 8389402717))) (node (node (lf 7379454317793767399558) (lf 3293449) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447402121) (lf 9663905808) (lf 128104447402121) (lf 128104447402121)) (node (lf 7969930299079227113608) (lf 112162266251316) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258149) (lf 8781397866791225835556) (lf 7047258149) (lf 7047258149))) (node (node (lf 1225023080250834952) (lf 3375425) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12953395345) (lf 6198817661073102192664) (lf 12953395345) (lf 12953395345)) (node (lf 62127843434569) (lf 8265069198701746569292) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930661) (lf 1153055656971763762) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1253401) (lf 3195245) (lf 1253401) (lf 1253401)) (node (lf 35737953443865) (lf 1008908577555300380) (lf 35737953443865) (lf 35737953443865)) (node (lf 729159) (lf 6789032397843495747592) (lf 729159) (lf 729159)) (lf 141303419347177))) (node (node (node (lf 13221666949) (lf 1153060609204256988) (lf 13221666949) (lf 13221666949)) (node (lf 352291) (lf 918839882200645667) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 7600923341861002149928) (lf 112713432342661) (lf 112713432342661)) (node (lf 778319) (lf 114359142055956) (lf 778319) (lf 778319))) (node (node (lf 1155085) (lf 3522833) (lf 1155085) (lf 1155085)) (node (lf 10994736881380117200906) (lf 918828891647868944) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8634004080183119200394) (lf 9298059835337991585850) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15369543845) (lf 129753378816036) (lf 15369543845) (lf 15369543845))) (node (node (lf 1204243) (lf 3539273) (lf 1204243) (lf 1204243)) (node (lf 1089970077883973778) (lf 9371756720948718764056) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 114912858317001) (lf 123159530176596) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127590573) (lf 1153049060304551992) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 119307280490633) (lf 3252619) (lf 119307280490633) (lf 119307280490633)) (node (lf 11585104751532957843482) (lf 1008916274136809500) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2023635) (lf 97865662087176) (lf 2023635) (lf 2023635)) (lf 16577880243))) (node (node (node (lf 13356032135) (lf 9445881521099197104318) (lf 13356032135) (lf 13356032135)) (node (lf 125906229502117) (lf 14228414548) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528711) (lf 12081004596) (lf 4899528711) (lf 4899528711)) (node (lf 141302345441489) (lf 936839992696242214) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 774698310208405636) (lf 3359007) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 7600923328666862616592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 8855337980866691924032) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 7674674288259443916838) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 3424597) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025331) (lf 756691601501437980) (lf 134702591025331) (lf 134702591025331)) (node (lf 132506252353737) (lf 1062926485121818636) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503584177088541573222) (lf 130855843250256) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 2080595987) (lf 3506559) (lf 2080595987) (lf 2080595987)) (node (lf 4228341791) (lf 1080987063388209180) (lf 4228341791) (lf 4228341791)) (node (lf 15101272277) (lf 1153052355618258952) (lf 15101272277) (lf 15101272277)) (lf 139104664461525)))) (node (node (node (node (lf 1204359) (lf 8389615723) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777367054) (lf 102265520603164) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 21475369016) (lf 6862999530218191224862) (lf 21475369016) (lf 21475369016)) (node (lf 2056415) (lf 10738581518) (lf 2056415) (lf 2056415))) (node (node (lf 110511187370119) (lf 3187075) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999399) (lf 7822104113566684741648) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 1144037462198173792) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892547) (lf 1071964474192019524) (lf 1892547) (lf 1892547))) (node (node (lf 10671480971) (lf 3326251) (lf 10671480971) (lf 10671480971)) (node (lf 1581225) (lf 131951059927056) (lf 1581225) (lf 1581225)) (node (lf 131405532717199) (lf 138551351017536) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960523) (lf 7674674294856513683506) (lf 7449960523) (lf 7449960523))) (node (node (lf 2080579607) (lf 3539297) (lf 2080579607) (lf 2080579607)) (node (lf 11437512784544570687510) (lf 116559775957020) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 64327135043605) (lf 14966980688) (lf 64327135043605) (lf 64327135043605)) (lf 62129856913489))) (node (node (node (lf 4630618117) (lf 14020088513050675347548) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454623) (lf 1409059) (lf 123708011454623) (lf 123708011454623)) (node (lf 1614019) (lf 113260301500446) (lf 1614019) (lf 1614019)) (node (lf 6241820701) (lf 6567779561946705330196) (lf 6241820701) (lf 6241820701))) (node (node (lf 5033271307) (lf 3244301) (lf 5033271307) (lf 5033271307)) (node (lf 101716168319113) (lf 7379409277394614468624) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443753096) (lf 9298113875234985246772) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564549) (lf 7674647265562168016932) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956873) (lf 3506497) (lf 9731956873) (lf 9731956873)) (node (lf 1080969475229286544) (lf 7084306412609045069848) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 62127843434513) (lf 123158993305676) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788191944845590604) (lf 127555697705016) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10330573028832560988180) (lf 3162479) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288604825) (lf 1144016568389681180) (lf 106115288604825) (lf 106115288604825)) (node (lf 974931) (lf 828750301493657608) (lf 974931) (lf 974931)) (lf 16175177937))) (node (node (node (lf 1006706695) (lf 14093884496544365527102) (lf 1006706695) (lf 1006706695)) (node (lf 1400995) (lf 1080969474624847936) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 9371810772940340330536) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827023) (lf 17181081620) (lf 1827023) (lf 1827023))) (node (node (lf 9887580933094851559428) (lf 3326229) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550758539) (lf 11543904272) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162629) (lf 9298086856935755857978) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927751) (lf 8560145024297365651492) (lf 7449927751) (lf 7449927751))) (node (node (lf 10403094675) (lf 3375437) (lf 10403094675) (lf 10403094675)) (node (lf 31339638579237) (lf 7379562404179991855128) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573321) (lf 139652204838996) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007368016167084) (lf 114361960628286) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 119309428007049) (lf 3375485) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126004372998078634) (lf 927853678659469340) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826967) (lf 8781478916191355863048) (lf 1826967) (lf 1826967)) (lf 68727329415253))) (node (node (node (lf 22541129293831) (lf 141304359002337) (lf 22541129293831) (lf 22541129293831)) (node (lf 8412526040113757855906) (lf 15033172035) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893181639) (lf 12483657786) (lf 13893181639) (lf 13893181639)) (node (lf 9445746397716005191888) (lf 11946688562) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 918828891447050372) (lf 3490079) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1958059) (lf 9371810759746200797200) (lf 1958059) (lf 1958059)) (node (lf 130306155323533) (lf 8855355995265201438784) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282160193960349040712) (lf 107763280150566) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83418980840616371454885892) (lf 3359063) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973625493) (lf 954849988058529820) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609906966728) (lf 122606956314666) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13503584176538450182222) (lf 17181769832) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10671579275) (lf 107213927612432) (lf 10671579275) (lf 10671579275)) (node (lf 12953575611) (lf 16107044892) (lf 12953575611) (lf 12953575611)) (node (lf 15101272217) (lf 738678309214519308) (lf 15101272217) (lf 15101272217)) (lf 1135041812513980628)))) (node (node (node (node (lf 1335435) (lf 8523833403) (lf 1335435) (lf 1335435)) (node (lf 105014166282391) (lf 1597468) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953575585) (lf 7822257243650597011486) (lf 12953575585) (lf 12953575585)) (node (lf 1728667) (lf 1071944681774759950) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370117) (lf 3293443) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 94567663894544) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 16912842876) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925283) (lf 1071984265401319528) (lf 1925283) (lf 1925283))) (node (node (lf 7600770206283894702214) (lf 3359031) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1974465) (lf 756688302966538264) (lf 1974465) (lf 1974465)) (node (lf 8781650092566125265038) (lf 112163608428616) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726091) (lf 114361155321906) (lf 15906726091) (lf 15906726091))) (node (node (lf 253975) (lf 3309923) (lf 253975) (lf 253975)) (node (lf 4362543157) (lf 138550008840220) (lf 4362543157) (lf 4362543157)) (node (lf 102762974726246480931749908) (lf 2097363) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1657386792527921232))) (node (node (node (lf 9463472261) (lf 1711436585663037532) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454609) (lf 12080930868) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734412161093) (lf 131951999451166) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305045) (lf 9002749779680795328532) (lf 15101305045) (lf 15101305045))) (node (node (lf 10403029131) (lf 3211535) (lf 10403029131) (lf 10403029131)) (node (lf 15637881001) (lf 7084306408210998558736) (lf 15637881001) (lf 15637881001)) (node (lf 7181295691) (lf 139650057355316) (lf 7181295691) (lf 7181295691)) (node (lf 16443580645) (lf 101166076067876) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731940489) (lf 3195205) (lf 9731940489) (lf 9731940489)) (node (lf 3959840787) (lf 900814493675225112) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192781) (lf 8855392031758801862734) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639725) (lf 17181376568) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 101715094462613) (lf 3342703) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716906541208) (lf 954868679756480540) (lf 101716906541208) (lf 101716906541208)) (node (lf 581655) (lf 7010501413119470108680) (lf 581655) (lf 581655)) (lf 17248952529))) (node (node (node (lf 79187223900077411688054791) (lf 141304358985967) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10773348927599102173218) (lf 13087801408) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8412670172896167502018) (lf 116559507521576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332555800657) (lf 11007164452) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9887797112474035109892) (lf 3490073) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11611234445) (lf 98965710602256) (lf 11611234445) (lf 11611234445)) (node (lf 100344827939109294114947140) (lf 9298239979323086733370) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 8781695104366632828964) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 3359055) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 109961363914776) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085573265) (lf 139653010145376) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298240007367613317292) (lf 134153170223166) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7969822186296669536392) (lf 3473789) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9224227823600260169882) (lf 13690830876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002143725928598) (lf 129751499767816) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 68727329300533))) (node (node (node (lf 40133852274697) (lf 141304358772929) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 1135039058432458864) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 927853684967718988) (lf 13893165191) (lf 13893165191)) (node (lf 9445746397715736690848) (lf 1062950677867495480) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 43431850270727) (lf 3227941) (lf 43431850270727) (lf 43431850270727)) (node (lf 1564815) (lf 8855337954478412857360) (lf 1564815) (lf 1564815)) (node (lf 8707800064226900869260) (lf 8855365002464456196160) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404873) (lf 8560226090190170095654) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 99516071190661) (lf 3359067) (lf 99516071190661) (lf 99516071190661)) (node (lf 828761849185206420) (lf 1134993975837704220) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8855446076609906933904) (lf 17181179999) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114734831) (lf 17181818990) (lf 17114734831) (lf 17114734831))) (node (node (lf 837756402512576650) (lf 1080953530431176720) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114341567) (lf 17046683676) (lf 17114341567) (lf 17114341567)) (node (lf 761883) (lf 936836692819181580) (lf 761883) (lf 761883)) (lf 9298262528114529304756))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1040503) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279072873654468620) (lf 1144003925214478352) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 17114325151) (lf 918828892587393054) (lf 17114325151) (lf 17114325151)) (node (lf 1007643) (lf 101164465455116) (lf 1007643) (lf 1007643))) (node (node (lf 79791760605864921497911300) (lf 1157564759124345056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15503515783) (lf 17046683715) (lf 15503515783) (lf 15503515783)) (node (lf 57729259970569) (lf 1080977171810222158) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 15839002732) (lf 1892581) (lf 1892581))) (node (node (lf 9961593097067773902854) (lf 3227943) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16040419471) (lf 112159850332176) (lf 16040419471) (lf 16040419471)) (node (lf 61028331806735) (lf 9298113881832055013440) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855486620552901755048) (lf 8707691958588081111082) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 954846693886673028) (lf 3318163) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1098979476296204436) (lf 954855485616750620) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 679955) (lf 14966669354) (lf 679955) (lf 679955)) (node (lf 140203773452495) (lf 1153052359644790852) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 1089541) (lf 17114816755) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843072142) (lf 10603749406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197695649) (lf 7822284265248361283614) (lf 141300197695649) (lf 141300197695649)) (node (lf 1810525) (lf 8781478919489890746382) (lf 1810525) (lf 1810525))) (node (node (lf 6198790635083801870468) (lf 3178761) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766217) (lf 927820693310242832) (lf 11342766217) (lf 11342766217)) (node (lf 128107132035209) (lf 8265006135112823734324) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315726437) (lf 7010510435711887654948) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361882121) (lf 3391803) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953428113) (lf 1080947480969052184) (lf 12953428113) (lf 12953428113)) (node (lf 62127843434573) (lf 131954818023496) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224444023324234301610) (lf 17181327410) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671546515) (lf 3309929) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 918836583665713180) (lf 3825541145) (lf 3825541145)) (node (lf 9002984002601856041108) (lf 1062965523287736382) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16175194345))) (node (node (node (lf 11074117765) (lf 1153060609606975708) (lf 11074117765) (lf 11074117765)) (node (lf 1008911880453030032) (lf 12482797626) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681115941660810297348) (lf 102265856147496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980353229) (lf 9002839851673342902292) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624270987) (lf 3440913) (lf 13624270987) (lf 13624270987)) (node (lf 1342104577679573002) (lf 9371702673355143708688) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 13758980235) (lf 9298023806540972556346) (lf 13758980235) (lf 13758980235)) (node (lf 15906676901) (lf 1153022670682914852) (lf 15906676901) (lf 15906676901))) (node (node (lf 114909770817673) (lf 3375433) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213598867) (lf 7527082313574408159256) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843385361) (lf 131955220676686) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091565) (lf 8781587028970692018232) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 101715631349909) (lf 3506545) (lf 101715631349909) (lf 101715631349909)) (node (lf 11584834533905444192282) (lf 1144019866924613660) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2023641) (lf 8560036922513145774088) (lf 2023641) (lf 2023641)) (lf 16577896691))) (node (node (node (lf 10134610055) (lf 140204578889919) (lf 10134610055) (lf 10134610055)) (node (lf 95119098552453) (lf 13691543628) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 918833291573428276) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 828753601639153702) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112709673787525) (lf 3473693) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906218149) (lf 9371783738148436525072) (lf 15906218149) (lf 15906218149)) (node (lf 114912724082885) (lf 7600959383852160712768) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 97867675353126) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944596496389) (lf 3211601) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987297813) (lf 131951596797976) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 87970326142988) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438324303) (lf 17181474884) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1946378259) (lf 3408255) (lf 1946378259) (lf 1946378259)) (node (lf 4362592287) (lf 14227767324) (lf 4362592287) (lf 4362592287)) (node (lf 6510288969) (lf 8707908112678497615880) (lf 6510288969) (lf 6510288969)) (lf 139104664576213)))) (node (node (node (node (lf 1335429) (lf 139654554599654) (lf 1335429) (lf 1335429)) (node (lf 10551960965571011592206) (lf 13087473688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028280) (lf 11544018974) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810635) (lf 17181016076) (lf 1810635) (lf 1810635))) (node (node (lf 84122371432583) (lf 1157564758318907584) (lf 84122371432583) (lf 84122371432583)) (node (lf 22542605918217) (lf 774702708455309328) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 1080980470345105492) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876131) (lf 1044939577892864062) (lf 1876131) (lf 1876131))) (node (node (lf 10671497359) (lf 3195179) (lf 10671497359) (lf 10671497359)) (node (lf 1581229) (lf 9371873810140984098832) (lf 1581229) (lf 1581229)) (node (lf 100949364644900102929432590) (lf 9371954901322555981888) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976939) (lf 129753781469226) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087250813060) (lf 3473761) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228325415) (lf 102266124582940) (lf 4228325415) (lf 4228325415)) (node (lf 1728659) (lf 14966833214) (lf 1728659) (lf 1728659)) (lf 1974385))) (node (node (node (lf 4630585349) (lf 16846250171) (lf 4630585349) (lf 4630585349)) (node (lf 123705863954585) (lf 13087604776) (lf 123705863954585) (lf 123705863954585)) (node (lf 565315) (lf 7527172388865490616350) (lf 565315) (lf 565315)) (node (lf 6510321693) (lf 10738630676) (lf 6510321693) (lf 6510321693))) (node (node (lf 7379454317793767399556) (lf 3326217) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416524453) (lf 1143993478645252112) (lf 12416524453) (lf 12416524453)) (node (lf 8560226109437932765320) (lf 7822347327737772490804) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852630117) (lf 8560054952304818077732) (lf 7852630117) (lf 7852630117))) (node (node (lf 79724190736521) (lf 3408193) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174817449) (lf 6641539518842936737816) (lf 16174817449) (lf 16174817449)) (node (lf 44535523123217) (lf 8855365009061525962828) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722662989) (lf 104465953177656) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 31337759285257) (lf 3244397) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703145) (lf 1080966172666970140) (lf 106115288703145) (lf 106115288703145)) (node (lf 974937) (lf 7674476113383164837896) (lf 974937) (lf 974937)) (lf 132507057856721))) (node (node (node (lf 13221798021) (lf 2089087) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 918839882200670272) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 8265006128515753967656) (lf 125908377215173) (lf 125908377215173)) (node (lf 1040479) (lf 129752305074196) (lf 1040479) (lf 1040479))) (node (node (lf 15944059559947) (lf 3178773) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550774955) (lf 927836090902626320) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 112162668904506) (lf 1679437) (lf 1679437)) (node (lf 9003074085041038983332) (lf 130852890460196) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3422724115) (lf 3244363) (lf 3422724115) (lf 3422724115)) (node (lf 8929061900174174208146) (lf 7822257240352062128152) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573325) (lf 131955623329876) (lf 123709085573325) (lf 123709085573325)) (node (lf 130307497500845) (lf 8781713129760258621496) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101715631349897) (lf 3449251) (lf 101715631349897) (lf 101715631349897)) (node (lf 11585104749883086422042) (lf 1080973869248479260) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728663) (lf 101164197019656) (lf 1728663) (lf 1728663)) (lf 16846315699))) (node (node (node (lf 7305658333200028598407) (lf 9445881518900173848766) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125905692565637) (lf 14228676692) (lf 125905692565637) (lf 125905692565637)) (node (lf 6912860231) (lf 918836590108311610) (lf 6912860231) (lf 6912860231)) (node (lf 123709622460577) (lf 1044926383753330726) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 918813498284261508) (lf 3408159) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1400999) (lf 8265006115321614434320) (lf 1400999) (lf 1400999)) (node (lf 130306155323589) (lf 109964048269376) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454243913) (lf 8560118003799113007142) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46731190509573) (lf 3473749) (lf 46731190509573) (lf 46731190509573)) (node (lf 99517816152213) (lf 837756396002066460) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085524113) (lf 122606285078542) (lf 123709085524113) (lf 123709085524113)) (node (lf 13503521126143666995278) (lf 17181573200) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2080595979) (lf 3539327) (lf 2080595979) (lf 2080595979)) (node (lf 8523341883) (lf 15033171996) (lf 8523341883) (lf 8523341883)) (node (lf 14564368585) (lf 720654015100207116) (lf 14564368585) (lf 14564368585)) (lf 139104664461493)))) (node (node (node (node (lf 1335431) (lf 8389615675) (lf 1335431) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 116553869975580) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575609) (lf 98966650126366) (lf 12953575609) (lf 12953575609)) (node (lf 1826971) (lf 855771899660582926) (lf 1826971) (lf 1826971))) (node (node (lf 84122371432581) (lf 3195139) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 83572547584016) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 16107536496) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892515) (lf 140750643003460) (lf 1892515) (lf 1892515))) (node (node (lf 10671480967) (lf 3162419) (lf 10671480967) (lf 10671480967)) (node (lf 1384593) (lf 9372026932528314974224) (lf 1384593) (lf 1384593)) (node (lf 8781650092566125297862) (lf 139650862661696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960491) (lf 9002839868166017318962) (lf 7449960491) (lf 7449960491))) (node (node (lf 1677910023) (lf 3162467) (lf 1677910023) (lf 1677910023)) (node (lf 11437512781245633052694) (lf 123156845821980) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 102762974726248130400632900) (lf 15839420524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129722695761))) (node (node (node (lf 2483200005) (lf 1711436586065756268) (lf 2483200005) (lf 2483200005)) (node (lf 106113677861009) (lf 1409187) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630403) (lf 116558836432926) (lf 1630403) (lf 1630403)) (node (lf 8389369933) (lf 6789140490831622602772) (lf 8389369933) (lf 8389369933))) (node (node (lf 2885804043) (lf 3293453) (lf 2885804043) (lf 2885804043)) (node (lf 128105521160357) (lf 86871082516496) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 123157382692916) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 8560090981101837107236) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697059465) (lf 3522881) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 7822176175558769311768) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 131955086458956) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091627) (lf 129754720993336) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10330573028832560988168) (lf 3211631) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 864792845361676440) (lf 900825483422728220) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 679959) (lf 10738532360) (lf 679959) (lf 679959)) (lf 141303419314385))) (node (node (node (lf 2617319431) (lf 14093884494345342271550) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 12885426211) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 7600959370658021179432) (lf 117111747289221) (lf 117111747289221)) (node (lf 2089183) (lf 1153029266679037972) (lf 2089183) (lf 2089183))) (node (node (lf 81000833945388945089052676) (lf 3375385) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15772115115) (lf 1135001673762045968) (lf 15772115115) (lf 15772115115)) (node (lf 44535388872717) (lf 116560715481146) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927719) (lf 1153029267752779812) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 3391821) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579221) (lf 105563317338136) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178595529) (lf 9372081013107238862932) (lf 132505178595529) (lf 132505178595529)) (node (lf 8855504637150434525356) (lf 127556100358206) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6789122479188201341064) (lf 3391869) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126004372998078618) (lf 954875276826345500) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023623) (lf 1153022668803866632) (lf 2023623) (lf 2023623)) (lf 68727329415221))) (node (node (node (lf 40133315338247) (lf 141304359002305) (lf 40133315338247) (lf 40133315338247)) (node (lf 8412490009117514285188) (lf 15033983072) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503794375) (lf 12886310976) (lf 15503794375) (lf 15503794375)) (node (lf 8302034753247350751392) (lf 12349341752) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 918828891648401540) (lf 3522847) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1564839) (lf 7527172381168909221904) (lf 1564839) (lf 1564839)) (node (lf 130305886822541) (lf 112163071557696) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282160193960349040680) (lf 129753513033766) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 99516071190675) (lf 3424599) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 1008893184392282140) (lf 134702591025317) (lf 134702591025317)) (node (lf 8265082710607389065360) (lf 122607895838776) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203907735787) (lf 130857722298476) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12550660251) (lf 810737552788455440) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405471) (lf 1135039055815114780) (lf 106115691405471) (lf 106115691405471)) (node (lf 14564270233) (lf 747685508469276684) (lf 14564270233) (lf 14564270233)) (lf 1135041812513980596)))) (node (node (node (node (lf 1597579) (lf 17114833147) (lf 1597579) (lf 1597579)) (node (lf 105014166282383) (lf 954852741804097566) (lf 105014166282383) (lf 105014166282383)) (node (lf 17248559295) (lf 102265185058846) (lf 17248559295) (lf 17248559295)) (node (lf 2056395) (lf 1153011674090078222) (lf 2056395) (lf 2056395))) (node (node (lf 92919001391241) (lf 3326211) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999369) (lf 837748699420655632) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906181) (lf 17047060606) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990851) (lf 140753058922600) (lf 1990851) (lf 1990851))) (node (node (lf 1187857) (lf 3408183) (lf 1187857) (lf 1187857)) (node (lf 1974417) (lf 837753097467166744) (lf 1974417) (lf 1974417)) (node (lf 8781650092016033906830) (lf 8855365006862502707272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726059) (lf 127555295051826) (lf 15906726059) (lf 15906726059))) (node (node (lf 188423) (lf 3342691) (lf 188423) (lf 188423)) (node (lf 3825639465) (lf 139649520484380) (lf 3825639465) (lf 3825639465)) (node (lf 134704470204565) (lf 2097247) (lf 134704470204565) (lf 134704470204565)) (lf 132507192107241))) (node (node (node (lf 10000343173) (lf 141304224768245) (lf 10000343173) (lf 10000343173)) (node (lf 864779649745617040) (lf 13087703092) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 55530505183301) (lf 138549069316126) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305037) (lf 6789203541226405904404) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476770955) (lf 3244303) (lf 11476770955) (lf 11476770955)) (node (lf 15637749897) (lf 7379454313390888255504) (lf 15637749897) (lf 15637749897)) (node (lf 5302214667) (lf 7527136375461634375738) (lf 5302214667) (lf 5302214667)) (node (lf 15638241477) (lf 7674674287159932289060) (lf 15638241477) (lf 15638241477))) (node (node (lf 114908697043081) (lf 3227973) (lf 114908697043081) (lf 114908697043081)) (node (lf 7718002739) (lf 954857689203769368) (lf 7718002739) (lf 7718002739)) (node (lf 53331750395921) (lf 116562057658446) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307900154029) (lf 7674701319752812838968) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 88520954929289) (lf 3375473) (lf 88520954929289) (lf 88520954929289)) (node (lf 105565532782744) (lf 1008911876090232860) (lf 105565532782744) (lf 105565532782744)) (node (lf 974871) (lf 8560027915313891016712) (lf 974871) (lf 974871)) (lf 9445818464107210014928))) (node (node (node (lf 9597689991) (lf 141304358985919) (lf 9597689991) (lf 9597689991)) (node (lf 10773348921001831055364) (lf 13422362659) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7822338331541218279556) (lf 123156577386536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 936838893184614436) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9887797112474236461060) (lf 3522841) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 15906218155) (lf 7084387473004291375120) (lf 15906218155) (lf 15906218155)) (node (lf 100344237589254090412032012) (lf 138550948364346) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 1153049058962374692) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 3408207) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 112160387203096) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178595473) (lf 138554572243056) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 17181425726) (lf 1957999) (lf 1957999))) (node (node (lf 7969822190145161576584) (lf 3506557) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564735) (lf 1144026463994478620) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 17180983304) (lf 1777753) (lf 1777753)) (lf 68727329169461))) (node (node (node (lf 40134926016521) (lf 141304224686305) (lf 40134926016521) (lf 40134926016521)) (node (lf 2751782919) (lf 16912769148) (lf 2751782919) (lf 2751782919)) (node (lf 8486430125394151096454) (lf 1080976072298594380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 843877) (lf 12751994942) (lf 843877) (lf 843877))) (node (node (lf 43432789811215) (lf 3309861) (lf 43432789811215) (lf 43432789811215)) (node (lf 1958079) (lf 109960827043856) (lf 1958079) (lf 1958079)) (node (lf 8707854109071898132620) (lf 113262583201856) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789388489) (lf 8707908129171172032550) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117108257235077) (lf 3391835) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098979476296319140) (lf 1144001175226662940) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8855446076609772716176) (lf 17181696160) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194319) (lf 17181868148) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944730714125) (lf 9663963152) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117023) (lf 1144052852273938460) (lf 140200686117023) (lf 140200686117023)) (node (lf 680011) (lf 1044923083876270092) (lf 680011) (lf 680011)) (lf 1135041811574325428))))))
set_option maxRecDepth 524288 in
private def p36364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd22880c5e9217a198a87fc199036943f60f58204a1f7081487cd07911b143de0f2819520d2084287acfb7036943ce0ca909ea1e30e6c20a50ef87be1042057c657080e1df443740ad815a002405750ed8cae101c43550eb8c82211a874c8ed13ca439e4968410a06b1b6c35d9034a1cb16c433150e392722652870cf271da639541aa90df838e3cf286ec3391e4d436e3c187890d4543663be8868a1af05ac842c5812109435635e87fc91eb0ce447a81e1132624a2869c8171071434619c8f1a8ef30ce473a47778eee1de435150cf8c963e744c489e511da3e62866c3a10729432632790c8a19727944c450898c9e4222864c66313122794844c8ed13c64222863c63b2129422e31d908aa18b07d40848220a1870ce40f0508f8bca160484750c1932a0e54491c939124542fe7ce90bd881e26444c98934a177262485cc9e513c542de0908202a16b191c3a28848a167204c858c64f100e0fa442950af8c9e201c1f98852a1170fac84550ad8bd2198a855c8532153278c853c9e5214b24b420750a383e2205c328819d06720fb41e5892713b223bc1085095900e0fa484a50a193b2275a84fc65107c607c410849db93b625b42cd509d93163e7284dc9711326277c41c496b81a61cc4700494992d627644a4509990723f4c7ce496d939e25b284bc5810bc2166c7f08f9ca12b193c409906d10a6424e4eb909193b2279a847c59b036a42364b589d911b1422e327881320da275c4ec88ef13ce422610885bf10a5421e201886aa10b166c4b689cf11ca0812841c6db10d1420641c86631fa73f4c4eb507f81fe04aa83ec7d3107141ee4c988f4a0f32764471507787ce41d67d69073881e41c6476906f93ca24b2836c813107141ae0f28fad20d30814833c8ed20cb2794470506383463ea23aec6530eb941860fa822284bf00ec12f505f8c86112c2d14903810e240c4e888a68dd31ba437385dc80db094c374806c91bb264c46e505d8d7a1c1282dc6bb0ead416609880ec81ef1b0c42340f381e6002c07b503d84ae1f3481e8288a0af1ec435d86e105521c1282ac25720a9243e36487f68d031c5c829467f80b6092434082830cfe1a0c12e904d20a51a061248903120a27444e988f9121e097434090528cdf17142e3866ea0ab055c1b99004a0a702dc165476d8dae1db2828c63d0b49413e3128f9109d603d2826d01111f1250e4c38942a097408c47c504988ee12ca823c157208b01140c247358e261cd2821c4790049410605980dca07f10bc2ca8446a07b00541a84f8f84ae3e3a81dc5ef0bb940e635d8704a06f01342cf818ca06b1e7c383503386a60ee2036c06d051126964e689a4a06307ec0fc8024a05f0fd41e948b393a622ca816c647108d40ae488889b1ff9224e4498006a05307e41eb4897912e001a813c6c70ea940964e689ae922f10bc35a85950891237e4e88916914706dc426c8a311bd21164228611109901a603485dc88cb10d42324fff899e03ba44ac713049a2252486c90d13a224ea44ac0b309b622524d9c2511ffd225639989ab112a243416548a1914226ca811c9d112054086128804f0d9a09e280fc6db0e09241e4d587329137226c483499f8d0a22844cf42c98e260b2280ec7cb0fed406e482901993a6243a80bd0111161405621a804f0d9a1182809c435009e1b34231501193a22432281c71f0ead13f6281860f09f9403e2fb84b2a01b0374805c9b1116f261c45b5009916a401e4e6893ea00b1f2c1a7500384a2013c366827691fb273447e50018d6600dc1314fff8d961f2c1a7800d04f5266e44d899b0d091d7631e85ed0ced1d663ac86890eb93ff6126805b05053fee4628ff993ca23b27fbc6bf0e0534be36288429a330db41dd4af995f234bc7fb85390a462c2a57ccd191fee2bf42938af89a33346468d85291a3d34662a085351a3134be2a3853b0a5e34ba7fbcb01160a14b457b4ff580ae1b4c1414ff398861bcc63d40c981921892337c6530ce219bc434861f0a2d1ede3db8c309fe3194c2f9856f0ced1ede60286f318791c363db870b8e1a1a1c3854fef8ca616242f685dc9fdb194c2a784c30a313fae32a8fc49fd302fc16e80ec9fcf1c843c647239f6208a425ac1f5004912be25a85c5095d1c8639187210c493f962fb81dc9fc717dc0ef4fe193163f7e4ec896a9fbb18d42cc82031fb725b47ecc9cf11c93f5e31782030cc23f564718fd393b2262a7e8c4b909bd37d61578df49f9f094412982c29f9b0ecc0c081dc8b7316fc2dc88529f97195423a84c30a9a14627e4c8251f8f0b3c1ec4fc588ea14727e1c4750ca6155428c4fc1905621b27dfc6530ac218fc33a4fbd904a212a7ddc4c309f13ee618383d89f6f23b44f288d69f6b214c4b3c8f5132627b20f0c1eb0795075e0f085c903ad0f5649e89d312cd0f4e1ea862307a53ece36887170edd3ec60d381f304511cee39d874b0d453ebe2a080d302513eb632881e51f453eae39e874d0d453ea60fb82229f4f0e741f0833907290da619c83689f4b28fc51e86a29f470f9c7cc4fa18f2a1e4c7b84f9f83b2076c04f83b89f3b192c2f086290cc53ca61f083391e513e6e7cd83a5074232a27cdcb57073a2d2a7ccc19d04213e5e315853f09bd3e56315864b0a7e3e4e2f4865e9f2302f406086249f1f055c1a64f8d8492097a7c5c04501dd) (ReplayFast.packedGroup 6 0x485e2f3862f0c9619842958c88a42b31ec2f3921398ea327c908c62f0c96207433191471311483e32590ad131227944f19090a41305f47f25091903a193c1f79208924f4244493520d8c5e20740f583f121934324905c5b10b5e3ed2904c80710a5481e40e83ef218548160698dfca407068c32c8613021e08828b7c653046645ba900c6570ef621a42eb811322b547e632c91f8a3ff17c488d51fd880e21b28fdc6590c2647e620382229f8b196408d8fc4a3ef16042cc51f58cb219042fa822f0cf116862d0910d089e1d5a8f9c169239e105259ecb3d11b547c632986790cea47be2b9823ea3db0eb45a251eb82d6423a8f4d079125d3a3e64b8c891fe61d9474782ff1d39479e38d918a837306e463b91e583ca194462183a31f460f9c83948c79296273c46351e395aa322464080ff042647867fd91c8a3bf18d48dd51dd88d2123a8edc95d118946a631c91a8a3b308e47f851c787ce45828c4c171040942160b89084913b001c4c3889c9bc720946f151618c5e07948a1c6512285446e3f89160a18306540da4fa98b1219148c44de3880647526e4c65107e63e626e1c29f1b8537064c589d911c6081a138c475223506e613881b9181d2cf64e790c09597044c7e14971932625c2466c93911992a3e6f48dc1052237224aec9e512b906e663b8c43074631dc412911d08023ea41198b3d151e0efc19a8c430c82461c05681b91bad2a3e19a8a8f0c82194c621887f238e461c56c80ad15960fa40408de29f5307dc32086531f5208942e48679021e2cf643f8334837301ec03f8b3c836306e42d881b0a3af21fc8c3511d8ca608bc88e51d58cae471a8e9c6070bf608128e8c35f0409473e0da91cda26a24c28e5c5330c5e192c25c91c9118a23244f289c512ba263c28585ad0cc144362c4910ca393034c2948128a0bf162482f51c790e61df443649c3938a270a8e0c6470e8a210a48ec199227509c648e8c0f04e2324a8a5c44f0b414306498841484e331dc2028c430c960e8c1388b45033247042e485cf2276057c0b4816b18da452c6484271904a101451d81f707ae095c317864b07b2195c0d19063045208ac07c80c515aa0b5c08b811b060e32248898fc10a66462c43986652182325c4ca834312720094466827102fa04a40958faf019a01c464091c388b2014248ecc9f18ee247460750c18c5e310c63683a91f76043c56a4fbb882a24d44c989910cca3e748a785210a9214cc29f8c9118f6325c6448c810c8a112c3a28fba923b20940fb840107ae0cdc62190c107460fa440391c3168206641ca891d13ca24b41f48c43238b0e8c20751c3904a07dc1ec865903460bcc11450c1904a07dc1eb83372182310a8e0c1f70cb23ea48a28228a18318bc32783a307d2201c8e08b450332430485651c183ee19640d19063045208ac07c811b15aa470464450a7a14e24728dfc5e522ed45862c4864522c104260d18659045608840ef81db021246fa8e0c8070c9e14cc332898913ca24744ae89e3072a214c2de86030a1546fe0bb808ea37b26444c98935082946ee0b58204a24f194489351b98b124582838c3e3032a103c838909ea36f428449751b58c7605a48ab91b3a1f206d28d8c3f11f6b193c7da4fd98c72034c46d8fd9040542ae32790aaa35f060c0bd8024a35b07ac8ab51ab8c8a212a8d4c0d30405469e2618624a34b1df444851718c9618b44099170a347238410351a191d2264c4ef4fb59f6a08428cfc70b1d0946762f881daa2ff195c43b917e8b4b16243f885a4a33741bc208519981423f8a8cbc653110a45ba047c097011e00928cac3950796247e48f919393b2249a2cbc581087a165a8c8c9e51239463e3c1918aa31b11a44bac9e512ea17028c5c80b101a1a8a857c607215d46262f885a4a30f194c2b685f30ce9461649c8936a30727ac4b1c9c512c5460639880d309c53e5e7cb8605040d45fe40f886aa2fb01f40db517b8fe21914423517980fa375a8bbc16b036945d60698e02a26719441f99132a2e7034c700514b8fe2452a8b8c8532176198a8b7c5730cf545b61f084071cfd45ae1f0840ea2d3220c8b151678cb210147d4516590ea458e3208678a2c306042d2465f8bce150c32f515f8dc21c1a8aecf910049456e2af851ca2b318fc2b38674a2af05a4102515580fa06ca8a9c3fb0855454639b8823108542263608274a0cb08148329088a29b19648a65133902644cc7cc514f8bce1514330514d87ee3ea28a5c6450b4945260898fcaa28f27944f190b0a15b18bc8565145821e091a872c92d126a27944c988ed1322439410850518b1241428a1d0ad032a265410888f7927223da8a0ce771d120d8c72e513f8c7e15a433b513d8c46211a490c9cf124144ee31785e9215a44e60da9137931a44d64e788daa267259c857513190264492897c81d224944b6320912b904a211a894c92d126a27944c988ed132208442fe8662a24f41cc108512587d242a4858506fa0de278a880c3e52201448632c9120a2470fa4880512188023ea2880c64f0c5e440288fc659223b1004831511b8ef6145a88cc65707fe088c311886aa197432c47651179052209c35151158b1a209c3e851138cae20ac2028870a223162432185a4a21f16242d2510d88961682885c6bb0ea944262c485a0a20f264c4c851058e361e7c82d510382ae)) (q (ReplayFast.packedGroup 6 0x274445d47c593921f12342c9970d0925fe4ce868492fb26643424609930a18224bdc9810c1125e64c1860892ef25f4304495392fe18222e0c97b0b8125464bb85c0929f25e42e044c192a21302452c94f0981227e4a984c080bb229402e4007913e001a44cc899000d46c640e81f12361197e325865ea4830674108c651042148fe2f486618c96198291ec36d0f9605641a6510d8bde190c88652218346088a42bc64f10ad3e8e3288fa2a29719148a550838cae420a89fc653227d478e43f91e2a43f17dc90f51d58aae48828cbc81f23a9418632c9060a2d308f48cb510384ae440a8b2c65722c940f632991688dcf1b9c81e49178072245a340c24d0d01401612b900493670dc44d94fc18cae3f0213dc25104f509e6128827888bb10d422e4463886a118a3e8c58d0fa105762c7815c84eb094413a427784a209da139c25104e50a2612982888cf7194c33d46798ca619e233bc6530ced19d632986748b5316242d445a38b12168a2d3c5890b4d133621c84cc88bf10d422f523b817a3e2a230c43508c1146632a85188cfb194c33e447f886e11fa16cc25505b1146e32a851a8a2f195428b451d8caa147228fc6550a3d21c632b887090d3195c434486d8cae21b21a7c257069d0d4612b8350869b095c1a6434984ae0d221a5c2570695089e32c82268443196411042238cb2088a112c659044921ae32b886a90df195c43750258be6409288ac80b22293efe2f98fbe9f6319647d8523982263fb2114c659045148de10786050a1548d60cc8f938bd2192c0db91371f2548ce26184fea463228c4ca522f807a029a916c84109f948ae2b284aca4531a4c382514b8b121fb48a55083901a420a912c7ed0fce1dda39bc737231548761b283671d79486e8c988eea18b1964862521380e210ec25651a3893217724edc7df13b523b647689e523454096329863f0ac219da48ec64b074e247249fd025127d484631d90fca0c71f7c83151ed83ca44ca8bbc9df12b7264c4ad49db8b0218ec4ed515992e2277a88dc65322b144060f28204a1c71b0438350d9902618ec41c50818c9642024edc83902e2276a843c6571056421a4a4c949091542b632590aca113158483ac4af095a1af436f8704a0c718ec8424fbb8346459a331c64b0cc5275e11781da926f130c471c63f0a9e13e22e1c653045e418a2d2c9d913ae20e20dcc93711c631dc0dc8c4323da31d42d28b45192617cc2f6921a8b4b31dc62188e323da06e42d2893718ea07ac5a28fbb0cae324c60785c322c93eee0ca83e3224d170e49b8c930b8608cc19a4fb78ca2065410849918c6a05ac87e493791c631dc62191ed0c9610545a2893721c642b2471c5a50b8631dc47185c70bbe17d42fb8c93103e195c325862f192e198c4c88993126a271c20883df10e231ec7f9875f0a861e6a4f1c2512111238e63b8c43074631dc88d81b90b8616944718657192645941178c0f07c641d2471cc43074618bc3258c75192e3eec20a8ad5125a24bc49a89e513b2264c47688e3132243f432f866302be31ec2d8921f213e303a2d2cc770372310c4f185a5220231d464985f3243916967db8c751926169464f48db82be443a2d2c64123da20741f28b45081a42ac49885bf0b5e273c8f988db18da45dc0da8c9102be16924f1d0d913c617d464949e398ee310c1d189e29d1f057c0ed49e398ee446c0f590d90b863a3c64f864f103a0f946498c970ca6190420a90ab125a16fc4f2912713c6303c42a822f0eca19dc2aa8c889d1f324c3208c9f0ca61c2c40e83e5215616fc8938c0f045e19dc747855d0669446e0dc8c74a1b331dc0dc8c75193e192c40e83e5242216bc8cd88529fb7208c41086a29b5b184c311884a9297273c4a545998b0205ac87e8fdb0b31170e63b81b9188636b42e185c72236207c43990d8a237177c90985f3223524e64ca90fd11d724e44755213a426440463a8c93243b17b48f68b45243731ec64880810c6a05ac0d890f921f9484e2ef85f52237484c6494dad98ee06e4621911b23da36b48eb921b243a31c40f592012459487690d91ed0c9631d40f59201181e0f8c914521ba3ae3edc64951d78c82475a7dbcc75168a327c7ccc5e9242136b66218c77223647b40dc8dad243621cc7cc921d18f231c46058b410bd602040ca81b71f6e427a90dd10124364404649921d8c8247c26d6d2011b59478e320916e9b5b446c63b81b91886440490d8c43037231dc88d91010cb247b464986410cea45bc2b380ad01e62b546408b4500f6034c1df8daca20347b463a8b452202327a88dcc770372310c8f1911b10e64894915921d192548b6439921d18e2302c1f192278ca2489a915c64b18ea303c0f583e3074648a66079227a0e63e8a912c1b918ee478c900911aa43f068c11580a103b1446e621921f10fe446a911c1e51b9148863bf8fc4a43f446c90ec641230d446e6498c75193e20741f292110b5e17848558c910752446c636521990e6207c90c5201903e101c8ea51e3837231dc90091e3243721fc64951e3837231dc63a81eb1926194c320867523ea15cc2ad8567181e19441f191e2a42f194c320887f0cf148564f2864f13c6214a8b1c65322c5480690a8f99903e21cc63d8c7503d618bc32583e123fa303c7cc88ed13ca26248a7921724022b528fec6570efa47f290cc65721b1) (q (ReplayFast.packedGroup 6 0x303c51a8a390fb608c40cc8ad50366152403c807d00e6081430281e703d2001c4a2918108891d863b0897ea6ef1a1449d536f973632445a2936f1925409e38f9026a6eb48449b9cfd521594dc61f689cea6df05ac31a90ad26db262c83c9100a6d74a9c28753698efa21b2847c3a1211d4d9e3078674865f0cbc6215365874206d29b1d0af13114d86031922ea6bf10e4312535d8efa21ba9adc87b26b30fe49abc77d1f814d5603f812aa6a7033421d84faa6a32654466812aa69f18a4330534d8ef6145a865d0cb1f394d2e4b38856a69310f47b053479ff24b7a9a2c5db04514d0e7ce934187da07c4920c9891ff249026e4c9e91b914cfe0f883f1103a432299ec6c30ff54cee41583d6a5bb03fc96e850ca6730b5c1ec533781fe083a96ac1f125a94cd63988b90991b09dc370800905112cfe99a8b3f0bd2323299ac5e50bc22d02999c07b21314cc6131932f928a24023c3c7870f021a8a996c6c508c14b6e3b2881321724b6c42a80f907be089a995c1e504214ca623f85dca64f05c472a527181fe49c2992c19d23614c8e07f927ca643205c495531f8fbe05c4729531d900e25444f4531b91c23fe44ae92e3a5c6083a98cc47d02323fb298bc6930fed384e3988e12a62b06741075313a20e198a3e4c7c90fed4c4605d80eca61f20ac438530d88ea145a932d07921424992985c60309c54c264ef9307a20e199239bc7410e6d4c1625c892aa607171c2ed81d8a603012422f52ff912626aa97ec5db03b54bee02492f98d92118a97bc469246949be937859aa5eb08a4979c115022e009293bc551098649da959c4692565241e3428906a5e31c4449552ef8efe26a2976c09f03ad4bae2e285d903b9227e44f80069fbb1d947ee52e98986147a973c6cd08c939b674c8e6d0522397a972c1a303bd4b8e2de850aa5c3149491a52df87da07c492052dd8c0a083a96dd0b912ba204c3b288510b76143a96cc5d70a3d4b5e4b189eb10ad4b561f88fb6a5a7012423052d18f9e3e3a967c64f0332201c4a789ed10a14b36284918310a14b2e0ca80ff0366258689a8960a593176c1115249a492166a963c94b09194b16319816d0fbe166a961c43b02be168a960c5bd036d4afe02180a8a57b033428052bb81f208a295cc4e3256f256447350ed903e43b2944d289237d4ad602f80a8a56703fc7eb52a98e624aa2958c0a9255f00540c252ad880e4aae415886aa553034c70952a792c623ca952cfdb0c494a8e4098850a543010c01e84fca53f13e40248462928f42e44a3529d8c7241e44ab82032537181426f5299808a03b294bc4c50d454a563018850a527181c429529185aa0f62947cf9101e142be7fc90b91b9342bc6e450018bda4002704c5291c1125de38786a70df21ccc4bb89a2a51b07dc114528b80360612944c84d13dd4a1e01e84fa92c323c44b08fd691b71f4c46d45158e421454266528588ea1462941c81f111d4a060cc83a1036d49fe26384faa4fb11a4285527b8226146a916d10d089648b293cc19503ca083a93bc77f0a3549d6317866303ca49ce4c48ff9041d49c61019067041d42ee85d8662a4df3f7c4c5866292df10f48fb84dd12b225ba936c98b0cc12526318843d129247da935c1a7004949a64098852a4cf188428f5265a3a620e2931c7310f3149863f885a8a4bf1b24230525d8986145a3ffc75f01f211a428747f98ffe1a2c3fc525b8c0a142a92cc6ad1f193f863308fe10b35495e0d3815ca4ab16a480a8386a4a722744bf52518d7e1182927c7910a11493638084aea49718ec8695249a11a06ca467c893119d491e02786cd04f5491640f886aa487207c4345237a44a21a291ac4b90a1147ce83c89b4a2b718bc91f5157873643fa8a7c4dd2277180c41d5129809a1182872d0e501b143de3b28508a1cb226445a50d782be444284cc3a72469425e01f80430b45421603285dca0a7057c2d350018c7a19d27fac72910753f7640388509faf193491b45a18b1216827e6c3ab23e5279631a908493b318b484c49d38c9644ea4e8c64b2251273e32890f6939b18d486b49c98c964392391c6590e4527162c08fdc937b192c7eb49bb8c52425a4dac63b22ad26b61ce836884e3155c13849a98caa456a4cec64b229d097e35c825e9333092c8294997852e3fd2164c24d0591264e1249000930f17c47e642138ca2084a333c64b0ccd0d0612783408507092c14142cb849a0b2a163c24d058d0b3612682cc888b10bc2224447885e111a221c42f08851126217844884bb092412e42638492098a285c64d0a15166e2c0859a8b3b16042ce46658c961992429c64f10a5085e3288216841f194410742158ca2085242ac64f10a92146327885090b3193c42c45118c9a1442287c64d0a1d142632685088a1b193428642618492098212dc24904b525e64c98978929f264c4a748cb9326232a474c99311d122664e6889891a3273446848ab939a22aa4bec9d312f9225e4e98896927b274c49e48fb93a623ea4bbc9d3135901764e2805c92b327144ac48c9938a23224a8c9cf12a124664e7891892a727644a9495793b2255a3e2c9e50f8924ae4f28976924b2794492489f9256227a4c2c92b1379260e49589a8928b24ac4a244c1930e1302460c987118122b64c388ac91a726ec469468593a21a12449c9d1112526064e889b49177) (ReplayFast.packedGroup 6 0x510e43b881f05ea21b2a20c0d3025928ce19c8a32a87f153c33a543d847640f299ed37b0e09479e8bf85c710ee207c436933d109234bc8f343bd862a0ef2a1dcca307da305aa1cc16b196534be32287ed1a5e44224f2c1eb13c949b683c926ca86f21dc40f9368a7bb2e8c19c8bb0a3670ac413951018c5e455c8804eb9a7ba305a758c1990bd246ca71fc01b031938d671f8eb11d720d9471a4eb186c60d847214e3f9e2e38fc1b38eb0a86b0084011918a84eb1b1c13a5433808a0632105c63d0bda19e2100c2010bfa082aa18c6dd101d1d0632287410fda210aa17c62b0cc150b6315853d0cc150ae05d80ee9f2f262c4ab90790c5e3e5aa14c04b009e168aa13c68f001e1a840c287f7221d50969b18662a46f212491b8846872f092c1278396a7234e444c554238c5a1982a10c8f312c623c432880ff08d225442ff850aa83f1e2c7e0541d8c061422a0dc5ed0c7a503c3e58f8f2821506636187f6a82b4f8c0fb9414a82f17b431e940da21250348875415859e4e141e9882d0699504e1a587cf0f9a21aaa08c7f70d92168aa07d10f2212055ca06c04d0309502e308861307b150261f68e7ea6970fcc9a59222a80f15c438084b2a80b1df4437886d0b8e203430885a3221e1b2488b54038afa417c2bd44cb89960092a00c51d0a3617643108228a0bf17bc82f53ff808a01242d15237903e1cdc91b52d187b24b441e944b5a7c6089c11281a909694ff68c5886ea7f7445c9fcc86b231f463c4364f938a8a3e4a9fbc5e90cc54fd637c898312014ece11893b2a19706740f283f3219608429f9c81d22714fc630f84f8a7df07dc11253ed8b921764258538f801a0d3220cc419271d4fae73a8e2f06b639729f4c88121694f9e1838228a7cb201c8b853e383e6069c11153e18fbe26ea937c62924dd4f7e4038394a7bb0ce460f53dba65e111292bc1f324ad4f661fb8224a7af069c8a653d5832a274a9e9c64727a31d44424400781a2001a9e7c98b21594f360cc89d2a36705a431791b323594f2e289857aa7931d1c42453c7859e0f4a9e2c61f10d94f0e3b28856a783190499e53bf83f20d3299ed17f103e202c423933d109149ae0b58e2ea49f06a493550f78a7212e423490f692df14e425c924f12dd4ef60878224a75718fc9d553bb99721d9465853b982d6179487ac1e521e94ede903919313ce42429dac55d0cf5446643e9118a7670fec9d8c10f044d44669d886790b8e172488c53b18c2618441ff92c907fe21aa587c64f0c9a2c3a9d7c3fb044d4636326918c91bb18fc46e53ad8be615bc33e51eb8c6a06648f553ab8ad219ea9d3c731274d4ea60698639040d4e9e40b883aa74b17cc2b6867ca747046c11253a188ce484a847c16d211d4e7e2668624a73b4dac10b497992f2277a84dd09b0b354e6e47e88b48357054c0d5427b80961b2c13d50f5832a43d47db4f9380fa3e4a9ccc5fb0cc54e5e0ce819916654e5636f86dd0bb92d6e2f085e50bc62d6a9c9cb630bd235329c8c95709c54dee35e937aa6fb201c89cd37d0cc13e5689c8f94a71f106c745538d887a47da9c5d15920d9423e319908ea71302dc16353878ab619ea9c2c3f51f8d248e49189ee91bb159c33d41b591ba06d29c1c5f30cf1247e0cc833907de201c903891f07294e060f5863b040d4dfe2a48664a6cb18bc880432f865e32428dac3a12369274e0b489d2a6b321ac436880b0e6e1ddc3f78844a68f07ac1034973a0220b2a281c16926c90cbe5a28c77065e08d45cd8503192e25cc9a352a9a26a46fa87dd0fb036525ce3208885046a08f4607816b0c6a2b544b987d322564aa29a3cc77268e22140b58635193e303c9ac92a8a6fb48544c4509da0f242720c7c6470e8a13e20c4c18f001a06224dec53f01a626f29b8c16b13a54db608d8fcaa11f06643ef908e865f2d145cd850318ee325c649816b123a0cba924c63526da3e72281c5031921460692590b7a14223ba281cc770a0646045cd4973832a07942f2816b0c6a49242cd896912e63fe447590b7041d49c649588e0a30346045a28235181e06542f2816b1106190431a937124e231ec03e924903661f4c46b912b1ff24b7c63a527183ca17cc7df867519021554069927119114dc611e8ad4a3032d1411a9181268f3274965d1ed181d46062f2816b0c6a08d411e9181181e4aa69b88c74a3031e3c64e8ad5181e327c43e882b07f221ac2e391810eb203cc9548c80a30318fc7df867518f614842a7807d191211a496545038a0632428abd34711c11d8644e8760800f034c0678445128a001a59fc04701d9140e8c08b3f17364dfc2818b44818b0314012450398ee324c0b582310c6a16043c78f9d1312262c4c68fdf226a166c8fb87d308764e0464f915715aa10a442290b90c96066448e9091100e06cc4ba8c4318ea01c403e846707ee4df42818c7b09621b1c2e49383058522964cd88a4a70720940fb83d9060608a28abcf9d131a44d48ab53819f3a18d40b5898b1fbe166c3e9898f138608c440f887707fe21b43af93810a922b529c0c8450e521e629bfc241063631da9bec50326f71aec422536f87be4902281c82503ee0fdc89583d9108a191c2815181967e2e6c9b7918119214de6261811b0a3d267e4cf8073000d460663b8c93193a2d147ce898d226a262c7ef895720f218d40b5859b23ee)))) (q (q (ReplayFast.packedGroup 6 0x18fca1f544583465112170c0bf05c146ce02091b2a58b179496242718cae09c212fc24904bd53560d194d49aeb17b46ba543d8bea50f288cc235223109ee1bd827aa29717bc8a554db904a45ea88ac345222953663b2941d10a949260b89248a193204c1f590c8a9af43a410944cb8a3a146c23e84caa9ab08b48a64777901a202c88b877710d940ee2c4903aa13f14ac23485088a2b3fe43288817213e07c42db892a818f18940638514a4c714fc2729263269d534e831860713b553460fb8659104a191c31254cf83ee0882a66c22b0346077c862808ea997220c10554c587fa39b2a60cf371ef20d8c766509b8fbe426a471c4350872238aa55c5ed0c7a4422a4ec439086e157408985189d5b10d421c863f0ad213e26f4c435086e1a5434685f30ade12ac25680a30e092a3e6f48a8f052e0a74756549b886a1a7c34685f10b4644240c087f6a91b178c5374e3d9c6a391c1aa8e3c9e030ac413b4edd8c4621226f4cde91e020a3c76e51ad8ae246b2a3bc3f110a64d8e2df8210831f15ac0c75349904a212298ac551031f10d421c818ea4c725644c751ad886a10dc05085f7095937062af8dc0a2b710d421c86470e8a1402767c5232691370621c8437269936563a388449b1f18a46e0934e9b1b0acca624d89a2b63f548d64d8785be1d5a6c2c1710c6a41aa6bccf231e720d54767496f84ca0dfa4a4c4690c7217ac21e816b23ee25244b4895d12dd35de2a092629aeb18f42d149cd81a6301a1e4c59f08c50f1e1e48607078d20f62f289cc906f20dc2fd883c9ae717d48b24d6f93123fe498a4d13a6c61992687c5fb0c0e450a680c3870d860df43e587f495eb004c07846178c2e526ca3b94c118ed185e6c7861715ea0bcc6c34af5a982195c6b986551aea340432c8c2d0c2e343c57a94751aed343e6bc94c10cae35cc32a8d751a02194c687831f1a2614c46ca8d6e9af353046b98d750cae195468086531a1e532c18f8d130a6235e26bacd7307e61964a608c2a9ae7185c6b982ef1ae935fe4c5934e9aeb35d42148d889aef52ac1798d749ae735fc6c284291aee0e3c6b94d859b1a0e3c6c24d7f884a108c6bf4617a93a185c30a83df058a0f64a4654cb8caa195c32c8c2d1a0203fc57a4d799af236560a58d94a993095c12a83da932f092c4cb5361827a4d827f0c6b91fc15136023944ca98f050412254c58d82530e0238276a98336846bc840b0cae194ca3a831f111d23464688910a97f1b0415c804104ed528e15694a2a97b26044d054bb915a23faa5cc707296f1a443ab54b58f620cd2a3bc30f062251daa59c6170c2a3f1aa58c4a7015552be80b8680a95b1a541438024a95703fc6b7548d8cae1964a4694a9a912332461654a791fa264aa52d0110d0122563588894a9471b84a50c0630511527e38982caa93b36842148d78a937107420f8d7ea9331c3c39954978a0e3ecaa4ac03f0155524e090805501054c964039324a923412ca3f548f8bce33a2a46c3e90cae19641f083e71845522e9cd80d4a9130fcc1f78c1aa90f015ca3e4cc987da3322a42c0b70595520e38b82caa9031b4437c547f80b651f636b8282a8f71cfc3515479817604729a7c5e1269d51de6bc94758ca6196412254739306242aa38c05f0239413682682caa8df17d433c546d86c23b42a35d46b05360a646f0546b9daa0a7c6de5469806a111480480d6a8cf00b47c654658da21ab49fa946380663e32a30c49d2029517e0438945115d247e1d0891ea8ab0feca2a545d8bea08e489f545b88d214ac28554598a621432a2bc5f50476076aa2ac2312779349e2f38d26a8971f2c1a6542b807a04bca1552a58c8e4a92a21c4670ebe147aa1bc4a10d7e010c23154238bce14ac33040c382aa030c01253c18bce508a96bc5e70ccd479e3b290f7100e4b5a8c7c5f1012e05fc0ec517f8c5e44e685e86629fe7179c2a191389dcb010c35f84a108c10b86170804701e939b67728e6d1e570c3c51d4eab86a20e126dfcdc71d823aac1498dbe9b8f3cac14682991b8d3cae6e8828f1ddd3b9e4e1898e9dcb28dc8bf880d10ee0c84194933d1dc9007600e80ec9dcb3b9412b82511de63b9c7594ef3861e310a773cef304a6095c1488ee69de7095c78f41478bae171c0a34ee98d8a1b244224147896212ac0a3857a9cdb0c3c43b881f231e3ba418d8e6c9dd3191c3a588489d6b3fcc64b4e6d9de6463ca1b8877103e45fc2e3937b1dca175c4368e6d1d6a1fbc42388450c823ba275ad43710ee207c8bf85c71a5e4dec77285d710da4f0479586c90d963ad2795c877103e45fc2e38d2f27824dec77285d710da2114774c6c70d8a3ad63c583150af6310c2558af91dd23cac1488eb49cdb510c779918f286e45fc4058e6d23ce502c1a54e6d90ee207c8bf85c726f6202c2eb886d0fde211c422864128161b1c1a8944b062a005400683871886108c1d8878b014e15ec2598af91cd9514e1c3944b82ae0d428c7d17f10ee207c8c74ef390ee207c17d886c9dcb21dc40f886d28960bd47728337103e21dc436830f05ea0f4c63a4ee585f63bcc772544b8722512aa28c79f20712e3e5648b8f01a631baa27c1c5014d513636382769be700dc01d80331be53bce1e28ef29fc323f41314a338bc23f82518ca331461512e43b8f5ea8930f147885447919a2652a22c22d0445) (ReplayFast.packedGroup 6 0x57d420756038d6609721e4c04d079158062a18666a5c3171428c490b930a242a92fc5a324be443a96bc46925ae26244ae92e0abff4c4c49a55fd87c60fac5da55fb809609ca738cdbb1cca0a3c738550382ee540aafcc19d07ce0852afbc5f702fe1142161c3b3058557d6497907923a53b9e773879aabe7272420755f18c8221fc2b9867aabdf1fc482855eda2ca171c92255eb8fa64142af4c3bb1ced579e4478e8aabcb095c12a83d2abc71fc488651ab8fe246aa92ac64524a94706439881f23814bbe08992eeabc31b143619108abbf01140c355dd862231da4b2c96511ee083a220c44124a546868d0883aabb706bc9b255d98fa6169aaebc3ed228557569b99380aba74084280416d8c6605b2ae8c565089613ea8a1c62d2285573e25b84fea437486c1e655cd882247a4103550383f2540aae5c09b02fa075a913c3e7244d57262b4875c8d0b1a144e555c7866e0f2a7fdcffb042557168058732ab87100cac755c18d1a0092adfc7f308aa16a2adec6ad04c5326e3988c9aab77461420855b98c7e159c33b55b788064f1aa85c6b904c550a607f950aa7ff4ffc077445188a2425c9ff942900a156d68748210ab6719bc3bd855b0c1e184428b85d710d13d46398863b01a6150410388e711d625644f08f50a5ef148c97b52b789724adc26f55b18b961892ad7c0e909f9024622585ef2086024425655ad913651f28dbc817236e20e2a72c63f0a9e539492e55ab81fe535aad4c54f0ced569e2b7875cab4b17d433b54278042509aad1c45529554b1e963898cab43131416b87268f93187c308910d08961f2436184f8ab3f18b4331559d857a1c2a46ec87911b9566e269883a921f168c487910ea29f18dc8a75599a342081a98dc0ff09724c6c10355978c72034c10391e9082956562ed91a4ab2715cc43c867ca573034c95c93a8ab231cc45f6558f859e502aac1c4b92b0556361d9954688f3069423c558b8e4a189222ec6c508b956263f787e90d45561e43f855b200154462f985550ce91c9641580c907b21c942664fd18a523f422dbc0ff097218dc32881f107c6205c109951111de16dc4a9557f887601c4abf5585a16e4b7aac1c5290a154c8e29d84b9264556063988ad6a6af21e42019356a0a317b4828557f8be611d42aa84aca08710dc82153c990fe4f22abec8c5025155ee176830d204155e615e83c0aaef22cc45455759262104aab9c8c902554d7643c935caae303e41078ffb9ff604a29c3c30d18ed19be43c877b0ab64e1c3378674aa23194425c80ff0a52544410785b312a623ba6d8cdaf1b6219cc6d5556f90f2461a84dc55d0eb905b60b6909aaadb1f4c1cd8380aad712e4a7b4903932e015c4814737903e21cc39b9218aad31fbc3f490daaacf1fb4887491b8ab23faa0dac1b51235559625c895d125616cc91a47f78d1e1a843fb5563810206da98bc687262d558675e8f1306b63912aafc68d0d3e1fdaaaec6e90511556e34686950e0955163439544aab31a5434f880f2a0d1c0e34786970e05555e34686950e0555569ca8702aaa71a3c34b8704966f0ac4a614a95966e01fc54a52e7809e4b9aaa8c0ad1b75420e841933caa9f0dd4aa6c04b04f1552e253870a87a3093412783d0aa93057caa3c265070d514ea29837eaa43055c1a7503b8f9a203a38fc5ed20a2497c6ba447988f240ea272c71f05b1138627085f909c949563f892548cf321f41fc95210cf1548e43e9522a4a3126c92855458d221d4aaa1c0ff0a155066a9d9418aa83017c05354c38d960b94a61553f85ce1d62a99c2dd2a6554f60ca9336aa771a2c34c8752aa73150474d53218ca24c82a9bc525285d4b4616792d0aa6b044c7f55533817e03c2a98d31313bd0b4e16983d8aa5f1b2c13c4dc991e23722a96c3fd1ebd11f623e851eaa57207c424455f8abe1dfc93d552987f23f02a93cfd321a554963fc8e46aa470fe421554f587f24aaa39bc7371091155e2ab94f4aa43171c955551f854e547603180aaaa37146c28f84750afd032632b882b01920f6292ad10f0bde4952a8cc25106f92bf629b8afc8b43212c2f785a0aa2f425c0ec5515832a46c2611c3e907c2308a8dbd1b70821544e73f86731ea9544625c80ff041e4a9c285550daa1a39da7a8d30b107539f67a88e7caa1f543c743530b8bf64c2a41bc731106d543e7bd86731ed53d467a886731e89543679986731e79542e1f194d6a48b21d492255099eb23c3c1e28f20aa0f10dc2c585dcaa0b0bec17b8870aa070d0ca80c1a102b94bf62e392fca9ff069403754fd896612b435f8464a9f7017c01e80aaa34b100c84391a5261d2c262a0853d0a4e2c22a7cc9e723260f2aa7bc5810c62254a046c18125d9022e0458001011953d63bf930ca64307c499052ed87664bb2a79c38706fa1f2c1a854f188024fbaa77d1630b8e43b2942c559250953b640f886b27f2171c69754eb90160d32a74c5f30aaa19da606c7311819539e11382250b92184c33b54e58b8a19daa71c1130f161472a70c55d0cee17142e485190c4208829c6c6312719537e3179424a74f18dc9d345038332140a4ecc7df13b1361e38f8d86a95b094ca56548987d25222a6ec6bd203d513e01f944e946718a4519546d86ca51b23e2c5850f89130621984c0a117079484543c98d920f229b0c2a726c1514636d9450a87f)) (q (ReplayFast.packedGroup 6 0x3b2947c5d30b9a1c9c30784c5251d5bae3e387cd07095ba609e803d1fd112a60ea84a9015905ce0a78172adcf128c38554bb805e52ec04356e5816e1a0408288c112250016141800505955b8e3118228adc3101c3c5811b28015b7e1d2916aa1ff0e9487f56dd84664eb2b6dc56f0be619d2b6cc23928dd45f62f5917cadaf17dc8218025012a12b2aa8c11f00fa55429d1c3fb27455b561ff8e6cada704dcb68c1f304415b3e2fa8108ad9b03fc96e957cad9708eca3756c992ba3fe40f292e2a56f18e482894ab02be10ec95b82008a23157428856c7834a08ac0868220a4ff02842fb86430896417c2b295f7095a05e482180e124fd5b163d8870a91a705cc4698448ad873b4c72a835b1e4d5b066ef84871ecd5afe23b84b0ad7b0dcc7c756bb8992147ab5cc465096105661a4910302b20762b5bc15503f95ad64c487652d012f5e314862b0c5e2f5a939c1e524e61992b59d3a7097216044bc4d6f83ca35bc33256b18fbe2792b57c1e5219d52eea5d825ead5b41e44c58664ad57334c65890a31a914e4631b9390ad5342849d353918972149439893910cc95a9e1198ff0ad4b59c4a23d44702514f9e83e9050a55710140fb92ab1f82176c9f344719faa4842237c46f08e15a8e1878c6c8187077c0ed805f007e030aae0c2512b8209e2b50c0412d3f1b0413c569d8b1e16240c653af834608b49d755178be205fca8b569b8f960d2ab4cc1a3276555360f8819d07da085a936c63701a649b49c0437b86f65532b4bc0550052048404356958d4e1b4c24487970df15a4e35589972d231114b47c93d12095a3615d968b839e029ab44c53329f5562e20281f71056195cac540c7818e4d12b43c5b10b7a123a7dcc1f710563ee488951b98be246e2228c5ef08a15a1611d832ead073c9476883551e75347e2998d1ea42b204c1f581e52b6a10442df9214ad03257485c9182acff18ccb2e55eb8c7641e485092112bd6434ab3ec8e113aa484492595eb82be57aaa08c5f10c865044888567b9f3a3f4c9254e3b90fa082a702c3772a5d37ce05880d89be337cc71d8df10072381271dc031006a38ea71bce3706be3b12b3cc81f0c8221d4423567788163e6ab3ac807073159ce0b489ceace318ac29f8664a3b719343159304a393476c8e448438c8a207c421565382aa06128c1c50f0a1a16ec94a45f987ca1042288c11129c208cc30786130a32176411042158a664b744c496530bf1084e10a82130b7a16fc30286070a22460c42c51e181fe07948f0820eacdf068c1178226a62f1af498b8708acdb00a435384db1a17121c2224ceb823e589c67585471a1559ae1f4919b216559a61f3819d2ccf0794ada4109821253360f994ccaccb46f49bf56638e623a1ab30c62f0cc5597e0799172acbb05ac4e74119823211f2905c1f1103a482c33352dd92ba3fe496e496592c616b428745f98cca199c2fc8964a9f718b433252a78a6658cc4c492a6877b0ef41dd54ef90ea53ba611c3e71845538611994e090f70ff443d538d8bc64e32a6ec12f29f51e8e3d194dcacb714d43cd50c98c5a4322a10c52f284146d60cc91b4a56714bc95949498a4e252268fc5490a8a347ab2cd2d910dd595e2dd8858acab1314393564d8c5a549cacf547783e242e47fc881d28ed58e63ef8cd6aa870674b1c52a781fe14ccb2686670bfa17e42d68213254e550a4b2c5b112c9594e2fe866492cb03fc4b2850caca31e2cb24564f873a103aaddd5bb1329593629986652c662622b25c47709555926201930e8b4b16944975215a42a24b24e8cff92172215442b860726c516e61f5892d126a274485c9107273216e2b23c813073a449262cc9890cc92b0e561807d18b1591621c84350a01590e409883aa7d320949f456418b1e16341a6563f8f16154a342c6850fc5536642b85bb29b1032e16a80caac77235c89a8ff9131a58eab0bcfcb06024d3223ec4c308f93b66b0b8ed919d9585e2a19616ac7b18b43148d52ac6b01ecb1a53698a924cca43dc87b26d158ee9fb85fd1f6d343e2f4819507e6201ca128d0f0bfa3ed2b1cc8071f6958de98389eca133020484c5635874e06da4bfc7d50fb625fab19c95d1ff203fc92dc215042616f492d561b8766586ab18c6e3101d1bfe37f86fd0d454d7e2c5935eac5f1524333562d95d214cc6735627ac4e2ba42a48cecac57140427e84c30af958a62a2852b15d9589e2a2854315e141b6316906cac4b1d142b184f89faf03fc2998fd6aa33095ca8c5623812a3f922a9c1130aa65886261851aac3f1d4442549419fa620ea469c8d3128158762c7858d06a156c626195b10a3d53fe1c08385076609da142c28529fd586e0528fe4ac3301c40ee47018e0212aa8d3c655234d115e22b85a2ac1324f44d152dd81fe4b742de850ea8471e2c9a6c4c30a9a4c32977c40327f14b8e25c80ff25c515462618551269909c62618270a58f11d49774efd8a564b1ca114ed98a8658226f2cde51db20a3c77e56178a62339aae5c3b32b9545762e781a522b958569ca8704a9fb1764a7e804d09594a468189291004942d640f88732169584e0b5859aac230334100560f8f1221c2b06c00f004206123bbc81f10e61d043bb560ba21e16a42f790148eef1ddc435447188e2494ab04c52b19f93f3e3818fce88cb1b142324cc987e63322b03d0ab2c0b) (q (ReplayFast.packedGroup 6 0x45f2bc4d2f30e455e1eae5802493a70eac4e95785a006169a8c1c8f713de23cc4b180ff0eca460abc1c5f30aaa4d9c986552384760ec4a915781a9fe4cbe3af8856a4b7257c477925a933f4cbc12f407980f2267ab08c15f2c215daebb5938caeff091c12281a325194ee61f383a527715df631a816b07c6273abbdc3eb28ee439a10bc19d100e0fcc10b577988d214bc2875777903a215292fd25f269d4a5694a909eaeeb191c3a89348aee705ac8fb577187d64582bb7c2312e815db644c88bf02055dae4b4895d25ed5da631d81eb125659f28bbd177107559660fb8624ac2718d4b0951cd882a47340d853c5a78a5962bb3c63d0bda1554a7484270ce911460c18450aecb1f9c4128f8f07ad5d8e067889312761122bb0c01301dd5d7e0af8200aebb18d40b58202aeb708d481e57598c72034c7e857578c9e18d42c081eb1322207493857558c8a1892864c1e521915d4e47090792172262cba8c8530b5e198aba7c1f7034608ac11154cf834608aca67574d83461004946574b8c8e56c2ba4c1e507d6081c4708ff921724cac2df9268a603120421e853b1bfa4c0474952e38a524b8a04dc09b03b95d1e1e983d903f2512ab69c1a304564314b69808ea88f511c3325619882a04ac1cd9618a1df03e48778228a3f7068c11791faa6370794069852926355d1604f81dcae871c9cac45741821e53c2abad1352ae95746465893481cf07c48a1409181ce1884309856520be574493f81552ca6038404891ae81cf18843098565089a039c27d412f89863f2c23a84fb025e12b280ec6cb07a60dc480e529383464a4ab9fc6c12c290dee365837aae7b177424c81de9a171aac68551c983ee20ac20283d8800b1b5c38b80049d53408c8088ffd0d0626622e8c5d10b8a17642e59395057e12643834de5857a1c1a12cc2591d520a5c6f2425984b20a746f24f89850651cc37b4f87897247242854ded9bda3e242438f86ae77190c22584f89047101c08d88710c3e188c28f85d9045111863f88645110657bc80094ab108a211c0c186c509de208c23091870ead5ce685e90acae6f17a4856898d2e6b44d42815733824206cab98c57b221a15f205ec0bd01dd5cbe6519639ac72337ab96c0332e571c4c05980dd2e53405c165572784ae09541ee44dd83b20aec0ed448b89ba1e44245572580c65252a10c1a30441085ea108216ae47305cb90cc3f0fbe30da804d00901b95c7e2439468ae3b1bcc57f571b9a2a34143ef8ca8a2bb125c032847e9f4306848ae4f738b02264447585c09edb3db47d08f690f223daa7b6cf6d1ee61e5c7bb521d9e7a3b4c1468ef883eb07d41105083903e420a79dd21d1c890d7e79d835f1c895c66b8c835906c63acab8ccebd06ba3c4a90ed21d1e755c5e1fc8e6cae2b025404e82d3804a40c4169539d88d214bc07f939cae270e7483b51898c6a4622b88c22b1f755c3e32387511f795c36317906a8df7582437d570b83a607042ee5709839600fc15d81352a815c1e3599462a7b308d49ec5705834608bca6757038eca14d44098d77137e5c064ae90b9246a5bfe2dd8850ab5318fcad456fd8a7a1992b7dc8852749424e84993a6a85f3f4ca1756f982d24dd2a7cc81d07de0ce4a7c9090adef205c0f056ed83ee5bb2b7ad5ff08214c4e2d79312ade7262485c90b28707492c0af83370fa60e0ab78c22f034621e48fdd1fb28dd5bbe4099144addb10047e456df823653fe2a79620a52708bc2fa92932cdd52461d58169290b201c9a2c3e92c0d4cf640e9144a527030c111528f8c5a17a4aff96dea4bf5a044c445b9925a16e44e490b90b5e4a4a905c1a5012a3f8a8a2c3a5224940ae83790909fff482ca3b89889ecb4d1443849d187d6274487347438e861a8a77ec5e708d23bf27b0d09724bd3c9631e90970e3d3c2e07180eb00492d66292942f23b6262257dc223228a08a2561d02b13310d967178e8906ca39da54aca951586020403d8afa952b2a545ac44638d7e118a77ac71329093b4626a848508893b262fa867c9d5713dc6c34e4b8b9201aa70ace7f078a39ca6f8c713059901b63a484fc80d701b4144806b0bb9007617e82ff00390986a48826091a703b405e822090cf004c00580aa803b1b74160801d0e131ec481c46498c9238e4768835f1d6519263248e4106ba394a324c36706b63c922e9c0130016029a00ec2c1003a105c1df401d8dba0b040e5801d0e121c2c34586c10d7a203c20183fd07720e141a88015001a0c7c055401d882e1284253809d039e072c00e94a30dba0b041dc85d328621a2c3e387cd0e0a0c4ca7f45d386a6175c28e84fd0dba174c2e685c71016100c43188670cfa19241788313297e37c472e8e731c2a39a474386ff8d66098c47c90110e262662324c705267a1a2436086bd070a169c1a8815b0c92006c9cf401d807a528c36e82c1027a105cb7483bf077206b40e58353003a0b9418996eb0e161c144078481094e128435286bd109e100c1c28351003605347ff86fe8edb1e4ca4c46ff91a61bfc3b680370076392a3b6ce3900723b2237fc76d04c63b4471c86ff1d911db647c88ff1302250c2228f651e163bd47b087930e2e1db2469ce4f1d9a3d8c7bc80370dff1654469401d827a00f436e94bf066a5bac407840310ce4a3c00e80ab0e12005435e8eaa803b5bac00e86ff003e) (ReplayFast.packedGroup 6 0x380c700887d193632822b7c759159a2b64569887d2b01155e6ff943d2df6213c2ab8ad715a62c3ca6a91ed1561155e8128dff01e650f4b7d87590aae27340d194d50ade16f46418c7f18de1d9429a92db07de2384493921118ce057c1d894568b7b18e406984b91ace38042de8731193916f63278c9918e6204c0f59271270115be60396fb204a31fc6088c7c8aaf40946ff80f3287a5bec81291ed190616f40ce97d8811731ec81282a50bea31dc045856f17362e742ab8641242e53a433b852115aa32248b98c868aaf07942fa9133204a03cc56b91750aae53a433b8c8b0a4215b48b98c988aaf2b5c8128c8301a6183c33485bd1bfa14a42ab8c8a973b2e6c2b78c7723b2190490a8c9c8adf15bc5cd45bd99322b5c9028c828adf40942b780f31902301c56a456f863e16f2045cc7b054a022c2b785f50b7a564c64f45bda04a47643208613181e447c6098c0c81170a9463d90250bea03cc0459165173e32146038ad8811731ec81280f3054a15bc0d685bd1d36082c9d28ec91c061d6475084db1d2e4b9c24d849d1cca3a7c6dd829d0d5a518c47f88ad0116034c5cc873117393a6e812856f0b7a3a6c56c8ad710f21d64b318ad29d3740942b785bd01e63a6c6038b9e9d37409443c8759180e2e645ce85411bf71cc4a874c0781a637ea2decc77190a301c7dd916d18dd15be8128c811f0e183c32091830b7a2b5464b856f204a1d6474d8c9c8b7b3e1c32091830c1e40942de855508ea1464180930c8b7b047c3ac8c870b7a2e4c8338c8aa3074e9443c8c9e8b7b14a42de4f878bea53a48ec86770a42322456a85bd973603fc8f085bd1f0d45ce1f58212a097149c39888132c861d94b8089d49fe325542714e118fa646e2608d025287a1e3c3ac855529d2184c64080d30a82384439893a318212c3e6ff8ac9161e2a726ffd5a71bfd2c3e58785550eba37fc56a4b0f961e569c56a4b0f83d650f48128dff159a2b6456b8acf161e2c4431c881d2d6525e64bc93a69bff40942fa856f275a028421281df29fa075a606cc0d1bef068c6fac10f044130363ac8c771822301c6068c2308123d62609c1a323f125ae20a841107360f7c94942138eca460c07f8212854b31ec1528b448e5f466c42a42a5af6a409460995391fe20a9439782a5173603cc56a878f0eb225ac6404daba096265a152c0f319022e6c0dc8ad518ee034c1d28df91bea0af415286ad1bfd1cbe079878f18ee1d646418b9d15ae034c8b983350e5e0a941d28df8854b0a2c6fa82bd054a0aec6ff8df71b56265cbe8d04b28cd54e6bda86412a723272902c541240945d68128c83275a03cc8ba8ad6aa731e3c81286410eb254e47508731190154e6a9c878f204a19043ac97d101e6320439897d6afa3409464086690f1e409432087590c1e3a6e3988e9b0a4e2b2c64455398f1e409432087590c1e2e745c887311d4219a4a9c8a9d1d36149c5658b92af6b304c63b8c97274a475c43c8b45193e5bbc64e4c1398f65ed464b97d32faa2e6cbda8c130e6217cc81e90250eb25f6cbe896a6afb703ccbebd17315a95f568128c80af6b102c44297b498272e6c6098b44a0cf1cc48334c138be640f4812840b2faa5f6c60989cd10fa5f5abedc5f3207a102cbed97d710fa327abedc1952fb617cc81e90252fba221443e8759190a326c83357dda04a047c0798e0301a63202bedc5f3207a40942058ca1190621f433e97d72fb315548f08c8aafaf4094bda93ad0eb22b4c5669581ab023a82beacc0f03ca44ccbe9c5f3207a32724e6c11f01e630444e68c071c0622143ac8c0d1c015f463099454842f03fc10b536b88d21d9407f936b266d5f3e11f840b065d45562f59154af9b10f42f281e502d625244e28c8901a6157456a496181fe14bc234819512c245f2be5cfbf18f55f267df8c809bdf034c6f7539d981e06749ce565f8aba5eb2476c63901a607944768fa2a3d70e948f55067823e597a108c1e526ca419c10857bd9faa4ea2bdbc1e5240f488cbdb88ee924f201c40e9207124e2162b5ec6332f7939be3e596bc9cb339bc14d8e5895a32b4403e8dce9f4f46447d34eb187423ac2958c03f25615f1e1d297c583325f0e4c890f9237d342e0178d0a90871fc442157c183325efe1d29575aaea45f2bdec5e30b355eee8518c74af73417c64057b7a0f24ea20c5c03f03155ed69d291870c7a0cbab1ac5e9033258d2bd9d07b25bd5ec600f802303fa4d7abd7c235181d4ed611e93b4af5b08e4764565d8c6a59729cecb9b15aa31ec64481e52739321e5cc8ad318fe321cbd5c639263543461f090d0a25b44b43e991eaa3df082c8f79000a46f191440f9236a32b16bc8ca5137a26e43fa3cfc6bb0f3e1d52bd4d6090de95e9e38d87a10ead49462789250a09f012482757a58c4a207c7f357a38d7e4b4a0d7c1af005602229b0c06326c25e860ea955ca8e71b4ca39579f8da60a5ca39c6f928e63ff2461c7930dae141c082876f130a230abcec24d016e0154449579b93021dbabccc5f122115e5e09e80f2a07f00f409e9310807300e481f579580c2070c053515f8552457a82cc0bb20b1416e3d8905a9f131b4c7c44f0180823c02bc9c043265909d61bb82af04e95e464539023132d1bee36986faaf1f1d1c9a4578d881e24c4bc5d13521fd544ea898f5ead0f24c44a591352d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1de5328a5d14d629dc2f380770c5654dc4c4898b132a41e48c28a1d03d643f49d4815f1ff2281434d869f0d2a1a341f092df22d6593c51483a3074a3e945178a0f04564bb203bca6914d629dc0c7852b0bce1e3c326842d143a07ac3178667131641e485090fd040e00c4066915b140a033c4f88a811476205c41c883b0e921abcb22864314de16042ca816312a63bf425e807725fe1cca0c7c52b0bce0f0c21a869b003e047c534818f0ad647e416c8f0d142548162038f549e1b3c34333898b20f242848388c9ca3f315ac074806ca39b190ca4d519d814e12b28cdc5630e925cea8c1c1a30bea55628bac0cd270145ce11995c8a2a315cc119875c84f735d413d94aaa27f195c320881f10ea47d4bd844418c7e159c27c913f09f510fe07d80fd087e1102380c435086e17cc2b68700a27f1d24076512d903e190490097b09c6f3d9c2148e808a1f03fc40e85350a1d38d60f8953c9c0b381471a835906ba38da891c9892a6d4486b8c9682a1f358dc8484def81fe37ba866c3fb288942963e990d28a1f23dc4f788f312c61d941f896570a1d41c640b863b2702484441d803101660364833d017293d359e08f864d099e12e431c93a901a603bc4708d6712552a2e40e8817151540f61f28fae9fb314948ed898929f53f569d490f922f93ed60cc931d21213ebe40e876510a93e1e1d290709ee70eac3424edd932205acbc588e49d8b07c4867497390760cfc05987130d5e1f963f2897313953a861d684149d3f2094732416d8bca05b274dc16b21fd3a5e2f885a29ccb19640fb935e9c7b18f4a4d49278be2249a702ce351c7a0d5c1ad8ec48c1b0ae4b50460b8c1618349ca47738c263b723b8d3a91a751a0e3b886830ee538066208d3b2f56352a6ffc64522a2442421a86a29bfb19148844dc98c7e19d26ddc07f1ba135f632086749af7261448a48c38e1e230a650c2db1e01326e15a8e04914b1c5c3ba446b88d211ac4524c99897224ac47093a88ddf00d406e43d193ce428431989eb1386464c40e864f0b0207acb7b924b07a2254c9d3883b079a1f0c3ed84330e2202e416589111226266c26087690dde596a4e2c1eb0bd610f4069816b1389322e1d88c8783024672639c9252ded31beacf85af24d1304e1d081691c592cee32391a6924714c43b2925e8e430fbc4038923212110c664e843103722e6c8f185110466255439085f50bda177c0458c75192e32246488b450c9a11a40cc894919024eac43a89611ee51c860459165207a44fc63b8c7507c21c824aac2332e811c8664f8c971912479c64041b9886232745cd872103722554bad85c92299255639081b918ee2cec56a911f12a92cee20295ec92ab2cec04541b98e4225541cd8c1318ee06e41ce896918da28ec51b85f50346077c0ed95cb012605dc01292f303e9304e0459119110650f41058ad518ea327c5a28c91212206640b589e9226a45524aac72112aa4464441943d041631d464f8b45192242440cc928892ab1c8463b8c7522d624b485c909129de327a390c235045e31dc4b4895515aa1c8463a81eb22d624bc4989079226a4ea45a28c81033245f4be5472192aa08d463b822f12d22d14390912d19211c8641286410ca616242f68d2f29b61c846368961193e05a49a2472183ee4d7c20292ad10da5c9c390918a92ab08d463b822f10fe21d43398ad5193e25844b483e9192e2cec3348c7b08263224496893308ea42e4464932f12a92cee4b48b45193e06641f4957492d30e945a24961900e327a2aad19b212111861f4964e886332742188c0f12d208f456a943d08160cbc11e84610c82220c6378b9b03ca06742f6943d110631b44b08555287e2d1463d8c81074205a47ec917c92c30674a1e8883168a32241d0896123c2304a4b4cc0f18ee06741f396671735255692e851d18e63202334c3e9054a4292218cc9d0862303c3348955275657244418c8b18ed25563348b452be2325c04586411902255463b8883041619ec64897cd173525563348b4507ce0e944aa8c9f215e42924aac8750416322a334d5f1192e022c320943d1ae617d4a2e8c77193e19dc64083e70aba479c6444431993a10c456a8c0f0c8217d433b8521242e50f463b8d7301160f9c0ce8b9b192e327c0f29713100e42bc8b98fb518da255464485fb0c0647fc2a78c91190210f406984de8863327433494c5193e303c5cd8ad5033a0fcc40381e51f6a206c40c85fb011632744418d7d1af640f42ef8dc912a211ac2188e91215e25a446b93250416321c1fa8b3a990f01f49408a350d0a3242334c08b18ee321c6078c9f15aa2d140ca90af074a19a2645cb4517364ee46484c878116120443a91652bda171c1ef92430ebe1e2c9ce4c8582d24732641c4b3095e11348214c7f8e163ad474f4c7d823649da230c23f08c25f3a639c0f91f5d31be33d90012f9d319e43f911a8d0b584cbb986b50d09304ebe48c7a982320743974c0d8c4213e2491c92315ad301e20281f72b2a2bea5cfc3a52e712e761d29122961f21e4ad94ad98ae61d7256bc19906724332569c72925792b36bde967095630e74b3249cd81a659c47ea8200924f06042d3466991ae45f22dec1a3045644822b7c53522e5155ebe89486854b42e44ae87650a6a5362045c2a518f6022c5cd90251bfe03cca1e96fb0eb2155c2b78c8101a6) (ReplayFast.packedGroup 6 0x2d6603688850ca628745358011003e0064b65823b0bea184c31f8ec91bd229a42b98a29023a2814569c0ef1bdd14ae540863b03d6205c21a8ad3141e14ac71b91cd14d219944c4898b23b616ac5ac4e3795022b4c507852b150229bc71b934e95a707ac56990ad14de262c83c8ec49ca308f410548319502394453b820b106208d45144e518c7610d421c85e90a6648fc9368a3b131629a43a490790c8645d4280452b8a6614ac50291ad14c9380e2c0863b03d6205c326816b242223847fc892b1c6a12e45028a69047a4eaa418ca81086a082c71e8d75047a283c0af8a051d024842216ca81143a18ec0f58a6b085a20c471e91cd14ee29a49d387ad13be16ac883942c906310b450e8a8114d6283c569883114ed2b4e0f58817086a17a4856898b16b229a43218ad2906310d4701442d943a01b45358011004629bc7678a77085a283c0c3816b0f1e01b4535869b0d2a395443e8a890f1a1d94728442d94d62a0450e81eb0c7629bc2c087ad14d201b47678a770c7e194c1e1869b0d3e17d4b65887d106210b4bd84ecf950218ec53785e10a62198471bc98b20f2428492584352422165471b4ec58c5e46ea741c5f7086a10dc25584ad014a556a569d0ad15a6262a740c8e11ff238d2701cd75295636be0af87d31ad51d6e320865322321d6a3aac0e90ea92b4e31d8435087241e4850820715a620ea6c8c07d1b5d2d6685090790c5e07ac40b938116b220ec26d8d9093e3191421a8011004627c42d14de9885a364e1ff94449b130f8485f4701886a004421b80190be61c042b6919c9ad308ac0d18d6881f708ac0d1919880f30f84ae640778be610d421b8561095612b415f955a80db01dc52e8a6b00f229bc07d8a770c5228740368a7b0a6219946b6c995230a359e1f0841080db07ac03c8a6f086a359c50285331b1e03340698a691476158c0364d67a35a283c9b9899092f30f8476240fb94d6297403b807914de25e45078581143a18d407d8d6d14f503ee50e81eb0022007c8d691d7031e28145408a6901f6205c1178d669adb28740f5878f1bd228146b6822f285228a26b6c78f1bd2281450e81eb0022007c8128a6901de034c3d68d671c062a0440e8875151125e603b8a6b14ba01e453785e51dba287203cc43500f229dc6ba94ab02be1f4c4bc8a81143a35ae31d9211147f23ac4f090d292f32a2c1e18e3d227e475c5448a7b103a0f943b2872e80f317bc03c8a1d03d625e454091cd102e29a47ec85250b5653ec936898b140a42848d693a714f525e621a8a1d0c5e1a6c34f86950d1a19148ff85a322123e940af87d321fa239448c89ac80f3283c2f784350022008c03c815f12f219144f8ca13221125e62f48a810c5a567c49c8a1c80f317bc21a85a30b4e287431386450fa642b4a938a8080ef29ac21a807700f225e44f8864514f629dc53285310bce35b45079601131641e450e862f1b1243f46b58a3e9adb179c21a85f1143a168c317815f127258026b5c15f24c127c652e807700f227c44bc4d69880e4ec24f8c3c314d610d421c8a7714f6299453785310c524d3c4c4898b217241e481e8a890cae207c50e81eb1322081c50780cd13e25ec40d18407091629a427d857d1acb08ac9d8448b8a624d3c4c6894b1316255c31485e708d212e421e848b25ad27c65328a6b086a191c2ba8ecf14d125e603c80772aae29ac448897914f629dc532963d150229bc29893c1131641e485090d3147627c4379830d145d27c621a8f830b2a484450e497994f629ac21a843914ee299454085312782205c316898b21424e9c41d8a690e5228ec321964509f203a42be407980ee2974535807914f625e44f84a8b886a00440118a8a93e310d40088023143a283c4f883a503325f0c5378a8b9aea52ac509c7f1030927c650e8a0f15020e940cc916b2f8624bcaf58a6e92f30f0c89f8e3d143a2a0453781eb0c6a0f842c087ad14d218fca2e8a0512f256ac51449798bea194c11781a32a0e51bc4318e7e8f5b205c32684b912f101e603b8a7b14ba29ac5328a1d151207ac40e903d13d6258c87b8a6900f228a43d69145141d1eb6329918280f340f44f6907b07ca4b54ad58078885b068caac4079941e5174502407794ba29ac03b8a6500f2287207dca69140a2a042db8a2880f301e44f8842d01f61a7c1e1869b10fe20c42b98653086a29a431f8ead2f621eb41198e811d0a120c74140fb80f227c4216887f151615cc32684b90a46284c0d68a8101f6364cbb44a13885a21fc2b98435141e38f47678a6e93e321e4216475b903e5ec2216c57320025eb42168a0f14de5df45348a290b3308cc9d5442da0025eb407dc639291a283c537843d0b3101e60f5864d0022007c00c818f01de01e45348a05097218e407d80d327522a0498d88e1102e28a46b3892b045e02a4507807d1ac90b6621e975881f7194c1e1912c80f3063c16c8011003e03bc0f584690c9a10d4216801913e229a45028a890972148c31c80d327524c6c40e88e11452359c4ae892b2aca08bc28585850b0e35b46b487690ece02a450780fb0d6201e46b242d9831e07ac39482d90a4229a450284b90ad718e495c42d9831e1a6c34682d90eb61106419843085b3063c0f587471516004400f80ef14d2281431c84b90c9a14bc9d480d311c235ac495418f886a004421c801f0881)) (q (ReplayFast.packedGroup 6 0x2df2976c92512594b6e40f882b17660ce41f0881103e20f2cbd98928a53f153c261929f24654b5e0f587aca57b1bcc74252b987d64d8c93452a986723c4a94ac40125e9227640e83e5081e42ac989893481fb062499340d9816222dc06c80dd01fa058c44e5289870e21046805281839e02b293bd5c501bd49ce0e783bea4e31b6c3d38704856b010415a968aa4df582437c41338266550215bc2b72d3d11960218464a4db0bfc11447af8d761ebc38352678d7e12b20c5c1cb0315460e24391828a971f7c64843d5888a0f542a548c38246230a931c6d728fe242e485876ea4c3016c283925fa8fe24244608104a47f1b44016829d091248a69fa8f8ca44709b41bf4d1b8a8a152468d51f9ace214fc9a851db84da0bb22cbc5e30b2d41be209906f10a93cee79d946d1c720d8c72951cd97f61f7c5f34d659aca09128ddc6bd0ff5406e38b948720360b2a8d6c029024e021a461c05b0162230a8d0c157030d45762418e9c892711dc249915d09f146760fb933aa3331eac9e545b987d616e2725c5db1c95465641592ee9f7310147dc5183805e5a4a8c0c62f24e545d629f926c9fff0f8c7ff4e9d80763a728b4c029292529ae2f08a6aa2cf18ecb21428581260a128adc5e52ee53c962f68f249da31ac4768513f828a5a32813c6b30e69112635c844885c70b8c813479f8e361e7a896c5e52c2512a616084a880731ad401c5123a93a006287bc11129c1326e0208c9a9b1b0b946c642eb85d651326e0cdc10031238e4718018a1cb4c5400c45a18c8a1682392c60f0e49001e2178006a17f1934ab24f838c56498a7b2c6552b6103260fd80c89e57191cb124f0d8bce5802051c0a3280d112601d84489dbb460496f4ecf8a7e5a924eec63913ba181430191a12751277631c80d309c64ae44ac860713ba20ea756c0d30c6e41e485093a90402181c0af93e6842306741084e9f807a4c4274ec6b927b6097a747c04b06ea09ca740c6b31f19000e4d589af202223f4a4f800304c5115e32184569caf1acca334e378bee02740ec4e3389fe15f422685009c2f1a2c9144e13a2ce176c8894e0390e64d62411c78b104537e69d390709bdf101c3c5811b278a208c42d8f649bdb1e2c0d184070236208c1148de98bae499a6dcc81f10e621b26d9c2330ad2539a080c0b1020243926d8c2390bea564a6c8c5e113b535f619c83ed03e206741d0967321ea17ec8ca469b8c6a03440b782028d1b0eccba2418f8d361a340c74d6f8c8220949e44d658c8219ec6be8c598bea08fa5acc76526952cf66ba837929552b4e1cd8e8e9503557c0c285a894d705ac9374a69834635923aac6451d3d07fe97b895f12ae18e425c864d087a5daca7b81ff09bd063e7568755031d084e29a821294cb488c4779079231128be2f283a5138b2cf487f4831a55224c23adc15f12391c06b408c588d2b179c97b895d2245162ebbf94f08a5714cc31696f30cc9143e1d1966489631d9494a44ab8de6477216cc3a526e108f62f49136831f10d421c85690c7e13ea03bc5c913e1006600c8311147501b62ca8e4e803310d40088437003e281411e8a0f05b228747958a5d00ee006453480ef0a1e034c2f983a51bf20efc15d82bd0961006603b8a6b00da292411e82d91e5629745028a0f0022007c00c863f204a2994054807d031e28a408e852a831f10e42c594d11cca2a0441596ef151101de7958a6b00da292411e82d9031e29ec21a801108721a6c2c58695003208fc25594d10c7e3994415807715121e344448a650152555c3b28dec895708f4795823f140a29ac0368a4905b2063c53d8a1d00221a6c00f868d14d203bc069850f0be612ac33586731d3e2a043a98e12895710d40088437003212b425582bf014d143e50e8a0514d2034c008801f01de29ac11e82d9031e29ec29a8a0f0032299405485791b21063e5028a0f143a004400f8019031e1c0453480ef14ca02a4069852900fa36c2216c1f727b10b66502823d141e29dc5358533143a18bc9998a2f061a28ea11eca6b047a0b645148a77143a18bc502853301fe35ba16cca6b140a08f451480ff0032007c08e806d14921a6c34a85f505b210b4287863f2b723874a37878d10ca19e470b83e714b9143e2fa8a1d085a18fcadc8a7b0eca59a4544867914b910b650e8a050022007c5698a6885b308f4514823b14ba59a450e423d80da292411e911d14ed08f60368a49047a2a2451d882b1cca1014ac7423d94d62814299806d1492535452e81a30cb210e42c5884f2ab20fa42ef85f70be2199c9f28a6514de262c540895729a2287416c8a6880db29ac036842d106229ec11e8a292daa2a242878a770a62287431790f88a1f29ac4188a7b00da10b411e8a292daa2a243b2869b0d2a1e34a1e88832eb608d42f9955714ca082c53784350022006474a8e9d087a121c5348db9275602a211eca1d106229ec535823d14ee18bc29893410cc908f600f8023041a0f0c0fe842d00da20c453d8a6b002210e42c586950ca650f454586410eb6283c53781872f4a2a240b5876525aa38cc287823d140920c618e806c8a5703fc6d9442d950201b45358a1d085a29ec2958a77110a2d645078de922d2461c502818f14ca20c453489c514dd37a65078885143a10d400880230c7a18fc537818714d205ac7018e57145210f411a96fb14c9) (q (ReplayFast.packedGroup 6 0x262a7cac5e120c5217e46d93ce8ec7002c94544d1836a216c66387631f86437c654885f104e207c31184d104fa3e52268c1eb0c76204430890dd037a17c40af88db040a262c47088eb13c220ec92587d31a1a192cacf94fb0b56179c4958cef09a2443467b50df836a216c6638763239a437c8e68fc3036a216c66381eb0ec621e45ab8d11136a2394475896d13c24b1492593a71a0a1f4c67b910d19de17ac8da51cd8ec632a286fcd0d2df22d5a86ed71b195234144f285e11a193e4e7c991209f8720ac41387631f86331a51fca3f04093f0e1a590dd19513e568518c2a998f1d8c4158cc5198e20ac18e8cda998f1d8c4158cc51056328c42d81b5105618446638f95221233627caccc71056187c5a88cd902d221f488c8c1f03ca06544da88e111ca3fe489a896d041e4b1407c8cd71ca22b9407f915519a63f0c6654cc79056331cb9b8b50998f209c40f882b0c4618446c98cc71f29426660f924919ad3e5631d8811107220ec3e996390e62307c2f88ccf03ca236c886898b0cbe332a663c9df11d2307c924936519ae057c0de41b5836a20ac5d84941928219820dacba3036a428c42d41b58c46331c0da8d9316f506d60da8b289f27071c3244f178a8642620dacba3036a331c78b911917dd3c5e42d882b1762428c5bd4cc78ec62f0a0dac763178606d45d1436983e2575a0dac3a110b620ac5d88cc70bd218b4413881f0c4618440cc90a316f60ffc78b87d306d2088c2e481b486d3428c5bd81990bd218b41188aad1f262f442f781b5921e057c0da83689e2f17a40d686111e2e08c45568f9317a217bc886890f17ba057c7ca4f178c46184411193e30b925032663c1ad104e207c41587f906960ef45d193dd239a0e8478b485b903e2fec3118cc710b6364c86f485b903e216c3b18cc71a2a207c8e8887d1ab5474640f86112d96356a884c87d2d95216e40f885b187d388635f86bd2211216e663885b103e20ac71088e120f23fe44c596610b624cac1f68cde9c43209c40f861103ca4d948c4815f037a354a663ccc710b6474440f882b02d2337c6be8c3e998f474442d87632552207c4158cc7104e0d2c1d08e20a553474488c881f10b65cdc6ad51d1903e2da288bc5e11aa5437e3b1881f1a29423e3178f5da682197a798c00d01553c6e317899c9c0f17a41d289db87c245fa42dc81f19751d8e40f802710b632ea127c24f03d618b43259079232642844a993a9079a20e441d84330e2a02e416587c30d5e244448989151336130445087630e65216e78d862313b637bc42d8e0710be488411580271eba3cc456e4f5d93b6216c3118e0710be48841178027196d3cc61f08cb12b765a2278dc0271056328a1c4c3892cc9381e415802713b6101c7af83e11945307620383e11ebd2eae117946e93b7009c4ed8b4facd2305a4edc0271745276617a8f1090b720ac013840b07763e6c65183e11c0d1ba65f7816916c90cee6a6822f186d009e013833b103e1ba42c887df13b51ba6013840b0dd2216cb3b86e98dd2009c19d881f1056209c408861113b20e7470349db8ff23d7442f8f7e93b30e6c0e3840f037a24b44978cd717ce249483c90a103d60f2c31d91d12495216e1dd8e068dd3009c96d8e7e86bf17b4487421b8dca11fa0dec5f1121d009e1ef882b104e0d2c868821b06be276c1ce83e71056209c1a5881f0816186c3088657121e009c8848435037a509c1dd940d175644840a986cd0dd2445a0dec611221210d41ce83df105606f45d582532526307a0dec82b0c46071c0de8223183d009e308881f104e0d7c4ed890f04360f9c415834b0c46307c1ef802704fb068c1178222804f0e741ef840b07762eac01382f91f61009e17c802684370d7c4ed83e71056209c1a583df103e102c311861113b2086c1148fb10346503448783bb004f0e74789824f02be167c013842f1e61086e1ce89db06be27645a7882b104e0d2c1ef881f0816188c308821b10b609f45d5890f038e2bea42dc39d13b60d7c4ec8b4f04360f7c40f840b104e188c3088657183a216ca83821b121e2bec0e3817902fe3bac12992f2983b086c40f840b104e188c308890f21be2bea5a7c3df0c46088c0d18b4e97573c4c1c88eea969f102caf449d987ce27621afc3e706be27664158c1e86bf0e74415882706960f7c40f840b0c46276411181a303120eec3fc835f1e25276619d882b10222d3c5d589d919b116962d28414975720ac66b4b4f873a20ac205822f031230745d58b4f02d20eec7224c1d83120cec40f882b0fbe423c58f81710ff2394a4edc39d1056209c1a583df0c4617244ed8223183a0e4478981d3077930762e4862307be276c11182291056102c19d83e71e36171c4088c1d0ce24aa45d689d917554aa62ef94d319ad307643783091df1276e311882b08160cec1f38f1b0bbe20445b789db18393c6e2e483df0be217b457d8c1e91b718ec408861120f2428410288db107123d6b6d823e86770cec415881f11ea0f9c1f08c2091eb0cec78d882b103e20449548cdf11ea3eb2954c81f187d38861dd92a89c0f3cbc42f8f3c8677101c19d4ad78a0616bc56b433b9056209c1a590d11056207c66f4027873a38847898e45067606140138045007e381c6e780b102420154bb652db90be3a2a78dc82b103e209c5d9834b07c20ce478d92db080e) (ReplayFast.packedGroup 6 0xd24b2087cf2cb1152e2a58c6c9dc70a447754ebb9bbe3b4c14e8f7497af2f5c331480f8f8e203a1b1cee31e323aec1b18f2c9dc73b8c763835d1ea510e641283da886f10dc21c851700311f461a190288c6320941a287e92dd61f422cbc6310b2d4c6e96f8c36a62b191441087e7108d4c4e326956aa6231624baa4e9f801e00840c644b5a5e612d2469c03d1d3e234a984c11b003116a632285a8a5ff056c0fe521ba15e238271fc00b1c7d39ee0f8921b25bd3986800863d0bda1624329909701521584a88849d1aea1d8cb29939e8f131e2440696489cb3398472c8e669cc34bfc73d828d1cc14bfe14882951cb54bde0ed81a129e54bc603e8c02904f209c3e3887086cb39d41b2914120aa4bb21b2c3651ceb39dc73a835506b20d5c7448e5d06f638ba977c6230c264f42976ce771cba0d8471750058c8e587a663c6210c260b94ae9436584f20d94802800d198d09e602595210d1609e296dd4450c262eaa04bc237012e075a962c1a52c454b064129290a57315943a884fca2cf1d44323962a920f1abc48344d387d649a440188050b6a204c327863b03ca422c95c974911de42844a991670e221abc2698906a573079495c5093a1264242957c62d274e14f498450c387c2430c976964ea553464cb7b529b8fa63b72874c3ed21d24b7a46ac73311422352945c3ed1f5a23bc8c996f7066e428431d906b02be41dcab690d2844715043988222902b2054978883aa4f7443482f87d302be3732933c3e926f94996095841101f20f7c39151d183ba075c0d18244906b165441a51cd873655221eec82b07b9256e06988e912b64a6c9d44c6f882224b449a90b9220e31ba8d9c3b3070146861f383e1183d467631789391f3945de1f08cda9dc70d541ac8ee2a21306248d0837ea1bf2e8c65b970d182d42961d18b2e818f17340634e518c8a559a04dc3b30135390ea6a8c771066390c0fb8def191246f4b444e43a9aa31dc42783a31886327c0d18401251a447418083191c0b22447e04dd983e20f8caf94dcd8c7649926e5d4ab225241426c8c5eb129644d4960848c9afb10148ce4cc786e254ba5adc79129312d263588035088925de3c88976965f2ce41d28c529503144c2bc4a3f8d5a0a747c6490380ae0a3c043485f8d0e52da42ec0b3051e406a42dc02912051ff632094e88f931b0415987068dd31b04159870489f7191c27d4697851e52ea268c01927f61e321a7c62f2d5a0802111c6050c0e45dc271420f83d63d420dac7f3221d008e2ae927a8023088c3118def00221f240da885b198e083cb7c8022841f188c1118def0f92083c00881b5198e2d943748d7d1875088e10780110f92331c0da885b04462a02112d3930bc217945b24223869e20ac268862307fa331c413834b0446176c4378429044a0bcc70a4223844608a421482f31f850d3e268834f10ba0c1c66383fd104e20ac1a58fc2869f188c268945507fa3ec411485c91056209c1a786970032436c10780110f9213440da885b198e07ac31d881f0c221ff4487940d02be1f4c51f47fd87fa06243fc8649061e1b3436082f5062a46cc9f681eb015a2d6c54a8dd91b960f146e6420f89a2446443e801107fa1f240da885b198e07ac31d861110be4ed43c593c52f0603e43fe815f040a23844728ff9226a008c0cc820f156e4554618485f89a221f434b83fd1c861f240da885b198e07ac31d80191052217c0af81891ca2400410288eb13c242944e7d4ab2b46113c2bc485f89a2446400887c9036a216c66387fd904e207c308835f1b2100463e48b4b10b606d466384d10f920044a1c87fc9053209c41490db27f91ff65a587fd26ea32da3fec82b223232cc60b943b2cb9004626881b510b600443fe863b104e207c4158611196e44641af8c1702be50ec4e747fd802213443e481b510b6331c5a491192cfa3fe459740118f922d2c308881f0f92004434b8e4309a206d442d8cc72212204431d90ad1316428441d872903d641e410380cd2422057c42f85c90bd2437c413882b0c460d2c0ae87fd06d2305a3fec65b07fa188c30f86111bde515497a8e3319591a5e41388290d1e1a5c7d287c9036a216c66387fd2df2282a3fec7c92c1a1ff4413881f0c220d7c53947fd84a21a3c12b8827103e1ff41de8e04a213390c65c50dd83d618ecacc924aa0c7499c3854e159c2a39d27e1cf5f28923c9a721c31d09a12d6e5ad9062965f4b7c5974a81804605a46be8eb11875008e8518b328023008c00884351501364641588270696207c3fc8d911c8605a46be4e4396c60ce40b887df1c8536463fc9721166605a475c8e4291b7002495747c989a20c7442d8cc709a21f2446d86112212188c6c98fc291b71f2431184d11b26331c42d90a3187a216c0da8cc709a21f2485186231b2620446c881eb186e17c446d8f95956e0c9c60748db8a92236a3e4c85b036a331c2688f950f920fb486e50df8a7a50bc9d347c98f9239fa86ec6231b26305a7cac3fd09a11f2611b81eb103e437429091cd21be3e548e885430a7a15245888aff0f922c1a8e8d1cd0c46364c8518c3ca39b437411b8611221232dc65c854915b9437686e90df8c2244243118d931f8632da86ec1eb0c7619944c4898b1ff241e4850820521a6207c308882702be06f43118d9325be5c8a7e1d0a31875236e31d866511b6)))) (q (q (ReplayFast.packedGroup 6 0x18bc29e8665131641e46b48ded162234fc0699391268e2b5e6488d532dda335a0acc22f0bea09f430986770a4259bc07c892f126641e4464812b00e240bc972815f076648440ac90d1196901e60f5807894a7207c44848d1880a162a0b9d49f11a205ca3f2c7e51a9d23d647a93828fcb1f945b14855a75234ca3f2ca53184e1f9489d88552152335a42aca6f14da0e941f0916b10aa24b44988d55232244d440f8875080e2b5c9fc90c1196544ee6138c37222f0e9483b485587ca2074207892d217240f442a8d3f0ebe144408d94ff162242fc69950c18fde59e2529cb63184e1f946a690ad1c0e262466b8ff91f5a294a85fc1eb2b2d1f966138d531a9e2d8c1d29077186e1cb466b96ef1aaa1134648472d8c7607ac40b83e122d6430c496892f124a41e485096f7079a4e04925883b067e1c4c059872d0fc9360e1328d829fe3100c2ae878b29c6175c987450d8f3226fc4e0895d214244ec2864ecf93aa590a4a6c54702cd228e98e808111462532393c4c90e4d38ce0d281de9beb441cb38409782fa025a6f1d2a913cd36ce47093809b230024bb04d5781a618e425c96c91fe13546464812c9a8714a485f4d4181a63b3a69ed51b0af52776398854113b9343e30f88469a134ea45884d07ab0a4e9a681c61f0c424e122ffc5eb08d21d9440385fe9a0347b46aa4ce9a0c612ca657c10f1b65107e20f8e7e883b10a420e8f5e883f107c7454c8f87da54b24a0c62d102e25025f4c02b17cd2dd69a0962e8b6351dc4c4962f0b6216bc8d848d58a661992168c2d12ca91bc69f192f3044d00ae64888d500561d0c5f486f11a0a0f846478caf162218bc6f68b752b761992657cbe91ad21bc2647c3e10c5e0c445888c6902163542634c3e10aa930e6168918a981318bc9bf48d5992200ac69986f117d230243c781ad03d618bc61383e11f4e354c40b832b162231f469f86afad1226244c5892520f2428487e82071076492c01886af11a9309e3a18d0491ab0f341e5871311aa05ca604d0b50c5e31f46aa8d3f063e43e42998b1097d300ac3a18be9126a359c6824beb83d618bc4e4c3e3139210425f4d07b26352e76008887a94431a7401249658a9243e2378cb630de200ac7038d048e870c3c64843dd8ed21c3c483426bab8e0e020fdc4271cfd00ae0158be682eb14cc40383e9054a4f0c3b2898913d62594b17410bab764dfa015c02b19ad03863b489068197068c83097868133038426381fb0216032a015cd33005605d404c865b14320f7461b911f0b7a1004bbf8b1101f2046c5ba8743144232443178665132a461400c84010b7a068c0fb95030cb60b3cac795e507b24bd430f817d01d609ac71990f11a01288620081f7104a0bcc1ec474396ea18bc67c874308c3113463b43dd943218bc32d8c3703ee068c88f85bd08025dfc58880f9023634145ba8665132a46144668a212dda0b3c23091a507ba171c4058f8f2c3128863178a2096eb15242998d3c9443323c5588c688e87340c68496b50cc91ce639c874288c318bc51085330cca11846aa4a53a15230da528c39d082928866578d432c8e3502230c995230a262485c90b308c232d250bc7d31b9907b629893071269026669981751a0a02640f68a1714330c4c64841ed83ca18bc0f68d54813302646f18a17909e18bc0ce8fad1ff226243328a171a9e14c4588963f1a7d02661f38fad1ff22624b308d550b5e179c04c934b1a461d7c9a68d3f254e0c7c58844b1848a3a2a0bac02b1a6653540ba8c37033a12c418d8b11142f353c6aa8549230203e407f8d3f03df130c3c592d92c9105d6a6a8c370c5e07940ba81eda84a44cc88b4175a7d202663178807284a4d2c2f38d4f0ebe1d94691934d1a7d00ae04c8d9116c6288466b85e90cb600ac0ba8be9177a567c4c490b92166301c5f54175805642b44ca918502ea07b40f788cf874a10520f7c65b180e34220f6d0ad131242e48598d0482eb00ac32d8d07032e301c6ab402b833217a41a98a51142e28645f48bbd16ea567c1d283e72c76262486081b722863fe401581ed03de57e40ba8055119d294661b90ad13123fe47d68d0494431bc45f34a1f8a3e176494646f196c60c54856898d226a3174b1a831b162112c69ad8d54889b0b3c8e440999a661bc46c88be716c6026466b4197874a065a04ccb9d0132341485490ad13123fe47d688251872287c5108c090f121d44b8782cf2ad25954ac44099a15a26548c289891a1e02641d283e908250266403882521722574323865b14a2294c6818c2703ee100457d85c90b9e17640d481a729a2469c94884b719f237d425880f919d2162c226809924552e7685a8d55173a34120cbc3e90bd2065a378ccd70de242a6b768c909beb1d94a2c46f18de22d8c6878c369b23196c1128b6317ce42b44c691350a0632ca378d7171aa9065e85484130bf657fa0b3c41512662324498913500fa4cbc8be81b1025a36443788193032e059cbb1467d846645bc2b986130cfa17246fa40c783ee196420292ad018e3f027d3c39d07c245fc8b585b10b5e3e9c49650a9a1620e948544ad3881e2b4c908532f80fa5a1c20a45ffa59a17fc967532787e23eba98ec5eb010212aa6e5c5ed283257846e5502f8bea08bc0d181d8a05318fc8d3499f933e11227a9c25504ae40ba796cd7509e2400278cc659069a) (q (ReplayFast.packedGroup 6 0x570c3c48a29187e3eac4258ac5aad25d0a127cac5049e0894205863518721784331898b132a41e48c28c5f048a31cc8d096f498e7102c41584032b6e0b3caf28e8b068a0f6418981e3082a224410282070736057c06692fd261e3c4c3a691da98bf0c445624c39acd230ea562c24f0c6a324c2f08663131228367fc8a099f5a303a256c53f01a6363a22cce0320e236e2127c459089a18d4112824f095a17843318995230a5bd420a83e1074626461868c4688b318d4112824f095a101c6b4845915aa264464e91970216325a22cc635044a093c2568ded0032101c6b481a31056540c0fb928d2e4e4bd407c817d1f72171c04d85c70bc218d43318995119a4614112841507360774038809d0a1e04ac8fc8d1f08b23202287c3a3158912b66ad8d69162637b46a28407232e356429a881f14e600642058c932dda33644e280791eaa0334186857b18be191c3a883a310963cbc3f7956906ee21bc61c82ec849f143c3be8407044a35a42568313049d27161f08cd8849f18d42c08ad518ea324c1f088170bc2198c7ad89891316093c639450f880e12b4419840b112227141868f5f0c6a08946b48a0922ee0f8466c850f188d28265728b1511ba37e24e2c833081622447af899187c231d246ec3e115c912b611281a3080a4a3441581f72e4e5c44a818833081637b48d2844d022a045c00c85c7004a026c4c888dc88b3148440585d70b8e00643be878910561ce4ad0918b08b24a840ee84ad0736105449a91071f3a35142978d249323390c64948dd96262b142f0959f074646f204dc17d01350a060b58635132208140f28c1e844b0a0446e8b4b02e2102c1dd96770b2206241128a09138a2da2504c59110661f7ca9249c590ea392246ec2812cee05ac2f289c485030b641408a09044a102c46e832b168923765998b0f16c208fc54b88dd2f562d7a504c225161e2d8432688790c6a16043be9357080e4d748fe8b5122b2171c40881eb021e446c54b8c9916bd0a0616c828121e90e663f7956923622122140c2d921fe2d445b38a0b141e0894203828116d2207c43a886d2ad259e2140c1eb0c6a16046578a97102e0f840f58a09141a0d4c20586350b0201e420891b7168a0344067892d125e24c43ea87db2322249483c90a12dee0f3487e883b067a1c4ca4f8593122223f44cd889904c620240cf828108e60e644a88d83214932be2888caf16c21eb45af50ff85b243d42268b44a1b703e43af90da9b1330141868c0e945f05ac2f28199074a43fcbe188d9199e332c7ef938c93b7153c91942d982d628ba112c22505b2276c5b28b4b1a9e36145b492011665276e112816b05b2450c205859103120eecb3b8e2d263a090a1c1c3a5260d0896112838316660f9c4ed4225870605ac2c88225226e3622983d7c519bd380e4158e0287074ca42c882250c6a2d943318995230a262c85090791312249416c840b2402301c5b48b5122d60e6c852930707054ca616c840b22864c769008c06a28706641d29142a37f30ec60b8663075646f28a1d37122850b6616c8d89132a46148df8414a63705c471651bf874a43d6b348b329b133e745b293b91875276e2c8822513b605ac0cc83a521ea4dc461d49db96ca5abc59942d9a37e102c16c89db214a0c346c4530784ca36224edc591044a5f144ed8b64a37f102c20281f7260e4722846c635237e42348ad530795f60bd42ed886ea5b318d48c48205255305ac5a552439f4e2d2a915c307239147a6203911327c6006425a42d996a20b6466c5113880e208c08d85db044d436e86d911294a7101c437c86f14a621c28d8d2430e7a462a8b7c4051f814566437886d0bb65b8a8a1d7c319b144ee95690db880a176c9464d8992d2324c6c48c749aaf14a46ab50c1807a219c07750a99d76310a279c4e909e61892839c1cf1d15068600a81a1265141c63bd80189e271e2c00c90da9dd73c4c77583911e5d1bc620386f08e5f41e48c990a10e5d3f561d190769bf3205c0f58411125a24bc4928dc9a0f242846fc83cc9a9f05c49f04cb5833a0f9cada4c91a31247a4b274c5da2b25af2613c3a308290e0e1f0838297d30cdc83883ce96c71bcc3cd4ad787ce433a537c5691b910b660cc82d890ab12dc3c580228fcb0e94bc6472f84ca0e0a206d0a112ae1cc441b8595229d0e0eb7b8383242102be0ac872f184e10349ab8b6319ae0e941f080af20e64c6a057c879074a06649ab8cd703d647f405786110b8e55bc8b7911b1a462c447ea8d32881b309c0ac87e516c630dc6aa83eb032a4cac7fc892d063210341d68c5c8fcb35543f290a910a929b61d58c8490ab2d8c61396ef1aa51f965b18c27267a335a397cc270e5e2d8c6a681971aa91cbe397815924021d0c6038b63184e35347038cd68e5f309c5b18d4d238e30da0accd4f0fca2b5c2fa865b0e8634145f48c370676447466b81eb02b2355440e83e514da2c4439784110eca24bc69f90792b522152536c1a328ba14440878d331a7e08848f3861323b2348a0acc7431a0a1f9456b8be9186e447466b865b067617d45378a6d1ad2101c6f6916516224a4c13e966f1a7e354c1cd861301f214d410784150cee34cc499856111920564691812b00fe31725f4d6691a092b5e3a18d050fca35345f4862f0a7a19944c48ff91f5a30dc85c8c911aaa43e48598ad69923) (ReplayFast.packedGroup 6 0x3dce56983e91ee6155466c4f739ee6356c8a18c389ee759ac5694151af8e0542182c3051eb12d661898c9e95a701646ae8f9d132a461464f8c27061a31924e5c9e7216525ee83c8975a12242544f387d3232609aa38ac1a302be05dc0e2871481c314bc234927d2ef2560c25e80e0900b0fa4ae68f730821153629d807f28810e5e409880482a3193c2f2858123d606642a683a5100e0fa484688d711b244d44ba842f0d6a464485c8fdf2cea0e5c0a88394833f22644cd819f08e62542088c111299d20c61d5816b2c0e103c2df883084d707ac40e83e504d643f246fc80726951c6638c97568db31b947f341518db20542463c11f037109ae0af826a90b31d94608483d900e2d620ffc76503fd1c6641e88e111ca41e449290b912da24bc1e687190795206e85987e393ce27bc83c918515a51c5610292f303c60882342c63f253d12462a085e300fe1bcc21e9441118e12421a0c54f24b905463e185e50c9e18d42c086850fc6206c4e5885911be1c541a0815112f51036327858103321794403854d11ae25d41f483a5232259d436c91eb072a1f0c46c8fdf217218d4397840d21613dce4968607228d3a6e92792f489ff18fc176850109fe15848094e03823658826fcc3e9021536160fb84011f8d35ce08d974c9ad70bcc7884c9187ca042a5a7d02b2389251e4a391dc900b0e8c89247198e321f0c2f2863510a6103c4028f7295f715a4ad74ad78d7e1c1a528c3e51bf124e69c5859a8e5f05c41cc454d8bca3a6a206c81b0d090e661ce9484844b42e483c91d32161032e0fb840115f501662068d85044a0164065887523ea0e6460f81eb081a468464840cb881a05c406583990b221cbc1cc840d019601642a682248e5f5c8c61f8d6b183d15362c887f9045e101c7448e7f07c258e2206c05901960e641128b4f194608bc8b64399881a361402c854d0c8221d42068171073208947018a25156e1cbc61980d30402238483c8ff9125e593c50483df269249147e0874d10163c4a397c22500b2380c43a9775181d15362068d850b22032c2068171044a01647019723187e37344978a50881b032c11280591c062d3a1ccc399044a01647018d850b22032c1128059047235cc3fc97231d110e6602c80cb07323fc46584399844a01646d880cb197208e46b98cbb28ba32b47018c170a4e079431a8fa320d61034477405980b21534397839902e218d42c88f9d127242621ccc4030e5e153402c83991f3a26244c58ff920f246240f18fc914111cbe02c80cb182e079456b854d80b2032c65b8d85187501667dc8171044a068c1cc86350e5e43fc8cb85e11f3a26ec4e68989131626543e987e112ba41e47ef9185119a462487e820123ee078c30281e7019a10ec87791b7199e290c63a91c10ea2459c66d84fd090215242a680070256334c02c850aa36f068c8778405240237b47e48c97191228d42a4812b28b6142c02c8006a32f3ee40b883990c6a450c66c90fd20f224bc4e28410a2875bb464950ff8e5e3ee40b883990c6a2c4c7ce898b20f2462487e81e315ca10147e48ad49f73032c31a82250732326665b8d6924022b7465c8c6d2dda328c4edc3e102150e661cc8c9913b63ee46a7831319393ee64ed8d1f8626324a64cc0cb13b60c4c63649db8816224406585910ff2101c4ed8f5f1efe0f84b9749db881622440658011080e21b411281a306024a32397cd6904490e66065839903ca36141f390cf196d0e6660b8c3b1a9e30fa19eccd32f56333a127c8792235032e1278225019635cc1178fb9103e195c32097b110ea20cc1cc85930e5e23b4533833c8e5f207c32b86412f6221d44198a250679164e40f887510664f4c2184399849e08940658d73045e3ee440f86570c825ec411c88751066280419ec431073259e2065cfb91a3e089412785f501960cf42c9872f2cd230f443c8b0f223618d42c08c3f183e30d461981eb102e193464c472fa3422b9455b8b191f5a41dc477839b0e5e143a2c9cdb1187a0c5c83b83a318c10cf66b491fb10f229e487f8b1481973ee468f824f044a18d42c080cb23420c4489b96690822288c5138c3f183e24b4497893103d6205c8db8079041e249483c90a10faa1f6c06680cf01a230ccb7b83cd21fa20ec31f833d0b261ca4395949f122222644cd819f101211cc4a8864d13b630d289bd669156d44561d19077187e37e460f5071acd23012065c22f1ad237b48fd84072cde045c83890ff148a29fc065820f204a299a065c22f0bea09f430986770032032a87fc22f0bea101c13e86130cee1484b3780f91bda00648f4929302fa0e6c817841500e255cc499507191ba2b946fc8b1881974f8c73f83e1148a332c0658c470e1a4af27dccd1f049e089431a9357223a0c447ad8c5f18793d6e41582cf1eab100c1ec81e31969317e41582cf08060f640f18c5f156e3d547a88c329eab28a441582cf08060f640f195b7068a57943c4830d1b1e30141d18c272a1a24bc1b59079040e03341768e498e9e51ea701c22f1f75347e12782250bea347c43c93571b6247ec88d80f31c1e2e3c607928b0371347e12782251a3e360a6c7c5470a6a30c4a118c349b0759a46074d1f845e35a488e8ded080e0064b37811727c6102c73f83e1148a032c19a4caf8fd24452639cfad18bf100c41582cf07b21884adb83452bca))) (q (ReplayFast.packedGroup 6 0x16fc49680d301f242e4bc08cac800f064c5698281081a07fc32080070bea08bc90b86770e5e0164084819315a618d46518cb903d60f9460895cd0eca034c0a8ccb10a9e32b2003c109032605441ac8b511486001a0a8c059032605445a541ff8502103402c819303fe0e3465d835919bd103602c8193182e0d6460f438d95a617d402c85910ff2064c0d1822f1d125cbc1f2881a83ff0a0402c85910ff2064c0c481ff1ca65cbc1ac838d19750a0602c819315a60a04206805902121244b768c171446001c599449195a604242068833118d103602c8193081a1cbc65d440d80b2064c569838d05034474140438d80b2064c2058f9b22610e0e0c983eb03ca042456986352ef62744a6b95cd0ebe03e407f80d319a653fc667410da64a337a02cd6690706064c02c810d183e3fc42aa410d83260fa4569810d034608bc218838d0212064c56986350b2210444028e7f125a033406982fd05e242e411090910c42333c3a884fe871b155466f4059870601641c18c1f032618d4898838d216501660c983e900b22b4c08685f50346194caac822f0c6a44c4859839b13ce1f8c0ed92e520f229140be871487072b4c086911d081a30fc1c18109032618d42c888070e3235bc61e830d180a42341d1892d125e24cc33490b912ae232461a90b110ae180c3af86851866034c2a0849109be5104abf8c308d0b5c3c3a8934d0fde1a1238cc11f03722b4a206cad3021a44740c983971b110e0e1f48192821b0434569810903264854463840b081a41da086c383106604341a98109023e064c569840b02a22d4440e81b9224a103618690a4870704341a981930c6a201c1f48151070649a45a89131071b279c1cd897a870705445b4410d821a0d4c0848833023e064c56981511666043eb7681b8821b0d4c0c9840b02a22da489890a5061a2d12084c193021204343978adc821b04240868193021e2b4c11c85f50706190490b86770aba1cbc65c8cb10eca27421c1c3830e5e064a1c1c193021e47b465d410f95a608e4a2e85f503261644205838d0c82485c8ec8677224615741c181a3047217d40878e9f1f3d0e3656982390bea01642c8840b0ff23a2c74488892e4615cc90186768707305c6198c3d186230d40b887652ed507fe0b892a8821b04240c9810d03ca486c96c410d8212064c56981ff021a478c140410d8b2206240c98ad30ff204344aa838316964c7c5b441ff821216440c48ad3081607fc4198641081a1c64119838d1f360eec98d471983263fc460b883116651036569819312aa0a063978c1683ff04240c98ad310a62554086cc17187e2ccc409816c811f540ca6781f7021a53240474109acd20422047c239034643142888019011d042656982810bea064c31a87e102122adc5008a0515ca068c117881d212244944f3839b0a1e41e497281db2b961c52084cad30bea08e420681090ae657c433b9203187d04262068ad3047251742fa81930212307c6198c3d187e207432091d90cee30c4290855d03fe30d2084cad3224608e4a2e85f503260c5c2888a691bee0f7c30991d90212207466d8ccf19a6479c6654109a24a0e6c1d18a2d0211103656982390bea064c02c8635081a15cc33b86131bee1c62206c8330472102c444840d24065b623f0cad3050217d40c9911d156e517411c8c330fc230fc32095f123b219dc61e83e9186215748f38c348fc32b4c88e81930e330e5c7dc440d90665174619840b187a2224825965f18690a06b34828082a35bbc0a84281881a0c7c140438395a6064c8f196ef07050a06140840d952e280c4ff840d03250a061a9819315a61f8442988330c820e347f88b331446289c60f8fc70502207438c438d8326193c56985810a225a9c4b58b5116c2201c5ae83e9212207ac40e90ab0bc611a44f389ed129e464c1c683ca92d705440c948538326214c60f8c3d14a230fa429c0590816222456986350b0208cc28896dd275628bc5a88b6916ce2d8496b8b5e8fc3064c56989551666288c513840dadde1032087c5f503460c5c08783b9299a08820c9c05903260b66b348c40832701645428a8915a618d4429817103260b6467090fd20f224bc4b5419390a601645418b6b0326001c58d419390a601645b583ab06a616440c4817115a6102c4f24007875617940b88635082a32147e6892f00fa01cc0c990791fbe0804896915b0fc2001a4f2c233077638b2429cad300b218d42c8858105b233840f58853163627945b585f5045e451c6b095b9242e34ec6b193a901a6205c47090ff1a96156c98091d51a55451e569805913ca2dac11785f50346214c58d82d919c207ac65e8a85151218d44b5892f126241e44a590fd2752057c69d902f03b618fcad4902500e20ecc33b8d4b1a56319429085e3095543fe3269304a1df12dc27c49e580b20b64be38ce090a7016416c8ce103d632f45428a8915a618d42c082330a22352c32697c716d617d4a2e81091a760e6c25c916b125a24bc4959079102e474c6b1815f0c8240bcb69867685b30164569911d05b22daa047c08f004a05f48174359903a0f940b8863521fa238449281e120f224bc85c8853081e16bc1ac89e4a133537c60b5095aab20092846d1c5180940ae3f792229fe30f941f58c1e9f8f07940f58c1e9f730c5c6024f73862e311a569cf7315a6178431a83e92de9) (q (ReplayFast.packedGroup 6 0x3d7ca09862f11ba0e2479341ed80ee07b48d08c390c5e042c89b9115062e41c20f6c059000e05640c08077081622442f881ad034635a42038ded003207b416b8a4514fe05cc50042d790524fe20f6c407036a1844309886d060208a2064c00719b2356c0b98b1280ef001c0ac81ed08b601dc02c86450be20324728910f0b4610d43f38789080620ac569899105ae1a8a569c7e70f12100c4158fa505af0b5c46340c982f205fc0af84030c8a20ac32b858921be264453b82cf2b6e231c06494eb28961a2c34f97992e1e009423c912894ef5c4c60741ed88b601dc0f68a73987a29a6b898cb883db001c0ac80590be201dc22d840b124e290432191a503da202c0de4a4193925c4c61f838d1865272665d838d195907b6205889108063f043c5815f00ee116c49390df0c5e5c4c1ce8c3503da10524c8d7131449249e65b971318751c6658c838d160d116e202882b03ee5c9c02c81a3251a195c00381590be216246b9878900321c5422d86451ca2189488787250fce4a5a22dc059080a068c946840b11220c048b7423d8bce30c203bc0590816001c0ac91ff112201dc11e8403234a3f0422d96691879116e405800702b206048ff85f12cd2289461f8f13071a1fcc8888c32847b001c0ac92ad22de44ec4058405105607dcb9381a32a0635cc08b8f1300325e243f9845b124d01de003815900b247fca8181811ab630e431d8d5914ee20ac2f881a32e222c4c1118d3508ae1c6202cc23d0c5e016403b8fc713222ccc4e48b50932308f48e3823d00ee01647038c1e847b01645b281b7a22e30ea03bc40b00ee223c02c81b7047a290402c80770816223c0db8991047b001c0ac94db047a2ccc5b5921516d108f685689891ff23eb40cb8c40836f08f403bc059036e01dc520cb3314135c4c5a54077836e01dc02c8991a15a26247fc819913a63eb460b41b780ee102c02c8243036e224474541b78f12100c415800702b232bc8d595e5036e283c7d58b44836f42b44c48ff9106631cc5044077881601641218c3b0f12100c0038159036e01dcb898cb6836f102c44883e71d2101de5398a77105632bc8d58fab192501660db807700b22644520862f16d62a5c5b38c9116a129060db805913b726447038ad293232d940baccd9267a357202cc40b036e01dc123820d08024fbc07c811b047a233c02c8b6b16ce05d45b048cfa15a26548c288ce847b29045b241b7881601dc52881b7047a102c03b8a51036e2d9466c8adb196d06de205807714a229a431781b7152e2d9c4ed8b50836f29a4856898d226a17a4205807714a20e940cc8e07036e2b9463a807b132129a6205800702b201dc52882472226101c5398d59162635148f485350306500c4e28e8c94a3091c468922b1c2501de2058a5114d201dc447823d0816032c2008f9b077606447a083e916d6274c65e423d847a490c5a8423d9c0e08f40b48ca294d3294403b840b14d2001c0ac888f29b6001c0ac87f10c5e2b4c7038b6b145a16bc44e8b45239a2ce2569cb51032e3382534c07714a229a45b58b69062225a48984a69832e0c4464f407794a201dc7038311168901de003815900ee29445a890ad132a46147508f7280ef102c20281f710565c9c0658c0700ee0262528ca5119b22d941d28a6915a52b6e0b4876a95a70f846ae8807103a42aa534cb6514a233641f083a50816101c18b83bf1e5d29465b28a7314ee001c0ac840b0132290600381590816223c6ae96ef2922356ca6d8cb68133032c0d381a90b92301c3228099281a512c6be40998c8a07dc6f785890fe20264ac54a2f95b62c5c9db8ae2945b0fa45a74a218ce63da24ffd319206240a24f2c239213525be4b7900504ae3f6a26fc3eb2ce60eac0b485fb09bd272e4e58b1093a31f4c86b49cb959a00aa4bdc52324f925ae2048c231ebd0e36317838c929f05fc22b48c787a64efc1ec4491902e07ac317864b0921214e7899648906f1f4c95b4831abd6272a3d9c3e92cd615541f4862f194a0e741cc964f0e5e057c49a8cd120be441c4ce8ccc844b0fa411284108e3307dc20087188f5302b46db476b87c2430cafa964e8deb1e3c1d48f3d0f661ea43de87b91e6e3ce47998f350d4e1c3c36885450a661bd4a5e876a903759c44e68acd0fc61f964c5815f0c0e10ec85095d910711f8e0698f972ce11f863e9911082e70f8440b81eb0c7601e48618411019e0344496892f124a41e485096f7079a48440b9883a8e5f42f4b384719ae4e4bd238ac17902fe4bca342c1a303ee4dfc2a49665132a0e748c288cd148258640bc817f2529088e06982231ea1180e1f491e68b5f0f94317881d2ea643f2112c92d044a24ba2d5c15f0ae70fa41d2856fac0a137a04cd111013246ba26fd0ab081e16fc2d791ce899b08ac6fb4111834608ac862865903ee209408896c70c4a28842664491a2d645fc49791850b5641e485086092b364e021c6c53d0cca262c83c895721420e32206c9251b92262a1c6c8370fa61cc441d914f23a610ec8294383a0be36bc886423d847a42b21acc3e10fc90a0600383a50e5907fe21d90ee832715ccbd64109a1262b92047c5f50ae6023c308867680b32a5cba08b32800f001c1c181930e5e2b4c08480590326001c90a8cbb118e35bc65c856f1962064c00383eb03ca01640848ad30c6a56d420895cd29ae) (ReplayFast.packedGroup 6 0x5a2422a898b142e5e62207c0cb0146249a065c38d0196103a21ac4c720be112c2b181792dad103e5ac8058819705d404c805924020c4c065438d863e016216cd713195909ae25c897a832f001c0cb8b11014632cc6a6802b073a09ac6aa83e90e5d09ae20580071a9a00ac0cb8b1111da30dc46880f9013237b48e58d3e832f001c6a6862f0056026402c826b1aaa065c2de8c3684d7001c0518cb3073a0264b889077186d028e04c840b01460b64427826b23fe222c25882d904d6028c188809923fe213c21a838c832f42bc0cb42d981460b6404c826b23fe028c02c840b234a176c18980990816103c1228c8721e22834496440f813206042f8868d23ca303a135c0a300b2001c6a68c37005618bc7d68ff9032f26242678bd70cca59c42f385251622348c9638d3e8147028c0cb8059062602648ff966b1939065e02c8007143105d668f80588147028c04c8007081605d40cb8d5523fe222c2008f5e832f11340cb41e195aa31ecb3897b8832f101402c81f710565c9c22c80992e22032a0bac0a300b22d6422683df00b207dc415972708b202641ef974f019732747218ad4814735742268c928133016404c80a301962d945998b6b0c5e43241f5933f0b722d445048007015e19143f88fbd0e8e2d12065c1970146032c0ba97711f32307a0bac175032f028c065819703c218bc2f49771237d07860cb80cb014632dc26f8c3a832f032c0cb80cb0146001c05780590f1e29d45388c3b032a0fac99588f713de134c6ad8645119d032e05180991882471c6ae40a38132103c5b28b6b0c5e028c5a8889d07ca20742d780cb16960d5c0f089292326441c4f39750819718bc5a883e5103a5d4c2d7815f113a0e6c00380af019619143f8910f0bbe198c4c4892504d5032e3178b5107ca2074ba9889d073625d45b440a3881e02645b58a0f1416001c057840b019610042e485d90352069c40383e901461d547cd83bb1e5d1d5632289c8814702645b583e916ca01642058b6911160e5c8b88e911672179c12380a316b9103e04c840f13b505d604c8174881f103c4e28007015e1d5441281f70c8a102c06584010b9206440d481a72e4e274c4b989c98fe24b040c1910e938b001c0578645013201646ae9491196e233e3f88fbd0e8e324a207c099081e233c02c49738132065c65e48cf8626065c64f440f9aba5bbc6ad40c9874a2da204cc0c9013225cc467840e81330164205809907c20c64203831f077e42941238e78813303242058099119e29445a840998192001c0578059081637044678a0b01322d424b9cb9f21e916e65b49161187d103e1f38b32836f30d42348c3081932d9406481b6842321cc91b40c996ca016420592011ab6301c66c89c500ef205c0f5863b074a001c2078adb125a24bc492907921420f2c1e6934712e6434a02cc077000e056402c82111ab2358431780c9187a43242dc83eb1abe47fcb278cb8819301dc1088d610816223c02c800702b20fa4064855519b5032653d8a791ab216f4ba68d7308022c5438a80c8905314c429e8c31186a452461943c788123d7a108c21100ee0f1c493862f0fee0fa4085882912cb2adcb898adc9053084403b83c70fee0fa44939669100e18bc60b964f125a24d485c91072786215c3328f0d186a1d7c290953518611fde620971319790f1e108840b00ee01641e38719848a579a1e3c00702b247fc1e38685acd659a461f4435981e432464e43c798823f5418b8c64871b357461d91ed1ab50d1e57285af1635084603b800702b201642f88211078e0d1c317840b06c6057c04f8435194632f44b28adc86c70d8c670876b19790d8e1cc85af19450d1e1a3805900ee102c10883c7000e05642f881a30cb2556444781f70b7a5d346b98401104a03e4b938715280618bc2f883631bf21a121b1cb1b161a0fa42988f80868f016403b840b04220f1c317888f1052016403b840b04220f1c00381590be2068c32c9559111e16f46b9836328060d8c2008d730b7a07dc31781a30be20e34a80834728222724558871886c75d3488f8715038e095c12887f706c628f21e3cd5d196e0fa440393b72c9e33644968d7321724f0c6a2421180b2102c03b888f000e05648ff82110c5e0f1c414cad310520f840858a4095a708ac7454a4187c2155458d482999c259ac66f43c780b2001c0ac85f100ee102c0d191ff0302084432c9559111e07dc2de8d730802540ca01838d8c5e0e341f4810b1f0214c4586438d950a358c97a838d08ae34ea108cd5d2cd6356a0f6c40729d9027e0d1822b1f3d01de03b8059013e336c6ac800702b2102c8bb8fa7197247fc0c088911abe07b49458c3c83db35646b484071bda2c54064d4031a8e14cc7c0409f80ee001c0ac8059019247fc0f691a1124e18bc085821102be027a162c2c5078d027e317845b19462b7460b8dd91f5a3f541cd8ff9188a262404f866525d6148429894e31961116eb89845a8423249c8d0821121be116e7d38c1e83db01dc003815900b203248ff86451ad2101c6f681ed0c5e326421ac62f1f4e0e74b328ae483db001c0ac80590be2336465b8b131a8a1dac29a815f2806443cb4d8f28819301dc003815900b217c4205889103da004406491a1124e3d7c5208643086a06f440582ff10d110d60af910304220e2675c8f26819306b46b484070192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8e1b1911716d50a161428c40831f063c287856f8622303a16cc2d91865024602c80910ade51748ff89648adf024402c85ed081605d42b78ab7162a08fc58d88df2b521d94586456f86221556419843100b1137e5999491182d024602c809128ba44da048c18f0122124655b9117152d063e2a890f5222e468403b8c1e812301640c7840b0bda29bc444840310560244b1f84910a56116c29684de8123417c8868e6f2bca02441eb4551987e445c5b4452b987a445c5b344df881601642f68a6f1112137c599850fa0ee3d6c4b444df881601642f68a6f111258fc24883a50bd6066445190771b111376415840307ad124661a911716c1116e5ae91171861115e0c1845688b301645b38b5107ca30443af87652dbe2d821f5c059075605a42b783e5082a29b4497807d20f2332c7df856107d5028e02c8b6b014632f212cc2591bb510fe31e85890ca63efc22595f70ac248b47c896d687d7417cb08922c873301642f68c671f8e102c11f95a907d60f8cbbd8399163510d64b3932687d7310461e8c351fe221621ccd5ab1a950e5e06986390446336c6a390dd0a5220da1c6c11b0efe156ca00426b9866288c5138ab7188230c461a86392752193c40e84b911c2239c6a1892b12ba25643b487670b0a161c135843f2eb10d1e06985410c721054497893520f20d1a1b1c63b03ca0fac84588130fa641440af9064868f256c9618200867b057caf742859866412c61a42679ff259f20f0c63b20f24284baf93e682eb459443a8a6f047d032e3f894ab2bde060c3208875108623d499640a3875605a420a892f126241e489a82010362033403e8d2b1f7e1584916409f90fe47ba04cc33d183d01660ba809f000e0e3402c8cd703d6272a02cc38d0c5e027c04c80590196078457280a323fe328c1ce8267240233841f4872f2c9e333c49a905f220e26746654267813e026405191ff019601640af920106c5028e04f838d03c22b9404c80cb0346337c1338ce107d20e5c3d993e5188e0604b0d80a284cf027c0f08cdf071a2b945248a450132032c0d185f10c5e01641428ded0efa334c29996891316265483c90a1230a233463a8c27188e099c4c3809b00e2024c9324267880e337c5248a450346328c0088871101606f4a08834b0c26333c92b92f52752099c303907d0c910a16427809f03c20e345728a49148a026406581a300b205fc0c08179194600443be84070de21c544389789038e175c14286f5188d078604c839923fe191406585f1071a016421a81e10b4610ec90083e10aaa0d1a0f0c3990196016490081e0886b3e9c56e4399873210d46348d62886b016431780cb0732027c1c6845903d62b3426e843509220d4c22d44dda3aa31f468e8d3b09a7151487c4491813e0e341cc84591f4e1ecc65e44598c5e2c6c46e8b191f4e207444e8add2ea60e6c4ba44358732027c04c815f03020d8a1ccc4350732032c20380590efa02646f681eb0c5e027c566845906a6116c1f08d3920be34a42f396f488b707ac56680990be218bc0d680590f1e001c40b845b1a620f84357445ba222417c3e990d313be441c4ce96891a4111660088871101650441a590d1195910d61cc80cb013237b4317815f030243f483c898b0cca10d42998817218632c21ccc0cb080e02646f681eb034617c41c6862f013e237458c8b0d102e3e9c56e818107322c1c24885251fb2143c6d1961b0aed10d67d38cba8733444482f87d315fe434c2f39530868f07ac56680990196068c2f8862f00b234ec82f8d2b0bce45fc1cd81dd00e231f477e8d4a83c3027c04c838d0c5e01640af817f068e43f42d789cd20f22a145448d3b1316065c4ce8d2a832f1d142b184352e75032e04f80cb2cd2307a065c09f01963f1c04c85f1071a18bc0cb818117d62adc61f8acd1866444482f87d31862434c7e9899c832f2fac0f040cb813e02648ff8197013247fc205838d048a17c402c83992432176c065815f03b613741dc40cb8732027c02c9219013247fc40f880b10e61d044068fc70be218bc86f90fd11c223947fc89191f4628940658dfe873302648ff87f7241a07867d38c16832f116c65140cb8fa626b2051c5e71995027e06581e1013e065c051892707d2259422c839d2e260e64b27872f02be24d4619910720be3c6c61844598c5e0fa460b909911be344c95385e70ebe14fc6588cab269a0b620f0c4590c5e032c1f4884f0132065c2f88659034655640fb809f01461004ba68d7309a62094b7697270e2a31b4b278935220e198c2f381e089a718bc1f484d32c9e591c49a8b191a92441c46a44d399762b742958cb088b3032c0518cb7073a44c48a18d5a813f027c05189270c5e032c1f481970132016422c94251a265c4c2f38a3d19564b1c93f8cb10a4a0b6222cc62f032e028c04c8059144a305cb278935220e199433185e718624b1c93f8c350a4a30ca207cc172c8e30fa04fc0cb109e02640cb85f10146102c32c81a303ee08ac862809f2ab25b1c8c7815f02f200941cc8a3c8197028c06587f70196065c0518059081e21cc322978f14ee31b2207c0a3081e032c1c68099032e17c422c862f12ca23b4b388acd0fc627343f28c3e88b3103c065838d0816469440585d700b21e243be80a31056065c04c89652cd228a45128c3f1866190ca0887390aa2057cad08c352316) (ReplayFast.packedGroup 6 0x24bc209402780ee20cc007811f00b2043c013807900ee003c06591ff05b21fdc31c80d31009009e02c80770bda319c03c8825001e162401391ff129e44743fb8a7307d20164b3484111452289449689ff054a30d2013c0771066003c08f8059021e01dc41285550ea259a48d5802680f301dc412800f00b218f42f688751a5e536c03c80c70121027e1ce8346812301643c4840326ae421c7e0880b0f161e0c26889911f4901e602c88751066047cbba81b880ef003c04f80c900ee34e466f863901a601e203bc09100b218f42058077021a08bc5d5875d0f7a2222086c0770192063a03bc0c9013e0244007805900ee38f431e8bab10f208bc0d195171bda1bc41cb8a6680ef0164007809f0192024431e8407021a19bc43c877d003247f48ac8011022a045c0888a4514160f8403b4111a35e5012086c63b021a088c0bd410d96be34dc1408cce8193027c0488059223a03240b380590122027c064911d001e04345af8b6b01a6204c85981e113cd043602c8091013e032488e800f021a0444b778b58821b18ec111966b1a7503260fb863d0b1237bcac5409f813e024400780590c7a17b4003840b019206b40d18e3d045e2eac4a795b911121bc4522817314fd032604f810d031e032466f912f1ac5063e02c818f16d620c45a8418f86c65bbc03b8ce0821b027c048800f00b2101c0868b690192337c0cc83e115b65efc65d8d2908962cf4797417b96ce336c8bb8076821b003c003810d02e62d42086c00f00b20e940cc8415125e24c4af5913522fa49ec665409f8122016488e809f021a059e6b18b69228a20446c28430821b0164048809f223a043408881672dde0c4c5a2416798fa01642b3911d001e18f42f68b6b1a960e940b3905f089644340af87d31b9a24bc46c8c2703623194038924c82cf2dac200811f1a5601f42978ddb212e02a402f8061251904465b396ef1ac10436267800f00b2001c205878f111259ac8008fbf15062a1c5b585211a560e940b3409f880207dc31e882b1cca5c9c200911d03ee18f42f685890ca620ac0c7862508ae131c92792f502f60a12048c09f001e016408680911f5a23b44778d392bd6333a048c09f0122003c02c863d187e30cc60f80d3102e437486187d32372305a086c00f013e04340488059022223b469b8d3926ae47b469d411180b230f49ab8358821b59a40888c3e813f06dc04f809100b217b4133824f06b2103c0868d62881f3eb4477805923da57ac670426780b230f46af8cdb04ce3eb20dbc09f012201642f681b72cd20d6602c863d187e31042078e11218d06de02c824f187a3d6c6c1409f801e02440d680072cd230fc04f8173183d027e00796690d0a31044158c3f0c76289402c85ed0122253c71e811f0c7a16243298d8f080627fc61a844d182e0d641ce875d204a10540db892d125e257483c809f02be08146e681e30fa6189427394aa889b30fc31d805918be360a1acc0590b12024471e800f2cd21a14620882b0bda253c51289ff1b1e30fc60b839d082a24b4497895d181e49ec61a8403187e1e3c61881b7013e071c0e2830d180a1edc3858dba813f18ec02c863d20a206f43e988270b4a1d7ca0e4091801e016408f840b047e1d7404f83590416024443c852a86b31544b3481118c76088c619409f80b2159c2958059023e102c11f9025099e001c22d96691446289c59983a51299003e08883591636027c0078059089a2a5c8ff8add276e4474572444d82220d6458d809f00b2524456e85ab2bdd0d660888a051402027c007805910ea07b2088c09f001e016431e85ed0b12102c8b9915121ee5a9c119801922ca0d640d191ff2a2e3e7c0af81790222113426ecd6119b64edc65c444d86c611343b58cbd196232ac3018cac86b3027c02c85ed001e08cc8b2863d2d4e43dc8a8917312aa0d64248cb671ac24cf466d435986c6113419e881d228a2d7c5b091e716b90cf602c8b6b1a562b6c2f58cbd067a0d62226cccf19a6332c8f38ce086c70f841f48ce0813f003c02c809f1c7a0d8c58c8a01045e18f40d19517223a1bc45728b1b212242e4b3e436380b218f45d5840b22a235a4444409f801e016404f8b19152e5bbc58d8363162a4d5c57288dd00ed0d8e007809f16322a5cb778b1b074a001c3968ae5089a2b52142c34324ad063ea0d84dc813f01642058233062e0efc8528e76801f0164205800f031e027c8ff836312c9063e0078059031e0a141b18ab7163247b458d436384722b62142c18f001e01642f6824f161e36c49ab8b0d160e2adc58c8ae5097218e428a967c831f003c02c840b23de21e4048c0590aa20d8c59996ef1881003e02c85ed0122003c0c791ff05b20a144b289e5047245943fb97132776237a142d1ff00b218f42f68ab7187a279411c91d9186a459461886030fed063e007809101970164205818f2bde032c0af8285222e41ac31c8b5e850b2ccc2b98c40831f102c7cd9077004f01642f689f1144a2ccc26f8c1718822b6c0138875183e34bc8ca400f8122063c89b80590472003c61f97131faa32ec0468c62801f102c02c863d2db222248ec82390bda15bc0f28285237206043f987eb0e3e3d840eb930303b2003c1cd819110a64684893428580b218f416c8dcb14d21d742908dfa831f02442488059081614ac2a8863b031e2224800855d050a)) (q (ReplayFast.packedGroup 6 0x4240a88235204a5bec18d863b15ba32e41118cac82a3042465e8235035a05443a1818924d50546409863b046a0c6c105875d110a14846558add197217fc11181508213042464e82351ac60e5c0d68189077a304a1cbc1ad0a2a4edc66f4109846a1244240808b046a4094b7d8551102605b43a1863d063653a426e8397162a04245834397a76e0e5c66745518c7614ac6b082231a7514ae18d8b1a89bb08d41fb9414892308d4248881302da1d0c18d820b110a13740458a3514722b5423c8c9689bb08d4409816d0e86082c442831b035a145426e93b715c913769db84dd1996291c52184788a2b506c1fb93c6892305a411a81ad1a5617aca69874306361d7458d852100fa1242287c52d0bfd139e40388130a6a1d947ee84e713d216b4b9a4479900e066432781690bd645548da88d711b2213430081e703d242e483c8dcd0b824a8c23c8200892312441dd86731b6e4ac471744e790264b34428860523e6279a248ce4d2562376a23cc6d508da1f5c3ee80d10ec1023e22d800707ba023c68643dd800e30aa1ddce552562377a047c1ad000e0eec04780af03125c6c3fc816b1f36391a047c00708d6023c248435f800e11e2047c007195218f40d6941b03ee10041eb882d06be187c408846b077606b43b1815f12aa001c1d0808f111234545798d110c76088c67b8fbf19de4ac48bc408f8742201c0cc89550bda18f40038c770f1e023c68a8a5714b62bcc67f83dd22aa33bc2b6919b19ee4ffc0698e0887bb18ec46b88d9217242846e68ead10a220ec3eb83dc89bf001c57940c7859e0fd49e38fc92966231c34587cd0fce5c3c8878dfd02fe031c894417ba71a05ea20ac4151929134667b856119dd131e44182351d15116e003845b18ee131c64a8b411816535420acc7103d61052263c45b168a303c0038c770476022c24085f5223a0fec86692db27c6184c18e8315084a0d2433b8eb50e1a0e245188f1e88b7116c26384cb9aba32dc9db8cd8898f116c2498c3b29aa2d92249c0071a19116e187845b000e11ac248cca908f34edc662446b800e345a22dc45b061e001c88e8c2a88b70b3c22c8d0307ea502c1e98b33046a4f5c78c4459800e2d5a07ec0fd0e851136688873119ed10de3c48825059e3eac21b42d9995e1e24323873b1f7a55a416c9588886f2b147de441598d653e4638440f8fa64012205c1f725290b46168958881f703ec1bc921e87d736d4733828f1cb50e6621d85a8871b18d431c8d32871359bc984929286c708bc2fa863f2b7222245d54359ae761884a64434788ea124a19ec4291cfd043e310810e867710dc26542d9905e5682152c6a716b50a1607492b88503102c85242798276466213ac795292d09ae2e78e4a84cf0a5cb4a40978762025a127c36f04f108960168a3e83db136c5a441e185ce09d20dec63522b500be0178ed083731d0c5de41b78be2253a0d8c04924a1063eaf2971482f710cc23541758a6a4daa0b9c7f12ec9059e2fb973c825f5794948411589025542088c5d51f41043e30c8724821b156409740cb8caa5d2a064c6d112ed031e23c9030814703fc7fd409f8f9606f204ccf9127fd023e200838c80f3141c931405994423dd2007c36f2c15001e0038059001e056405785f500f2354c04c921680f3003c003805900f234cc0578159011e335c0f5809f162223b49d48c3711c242e485996f11aa9027e003800f063e0562047c00f000e016403c8d33015e023c58888ed223a30da047c00f000e027c659809900b202bc2fa81592b26355485989ed20f63eb40478c36813f003c003805900f234cc0578159013e335c0f583e106725bdc494919311d2279c8598d551b62342204fc099001e001c02c80791a6602bc04f8b1111da591c61b8fbb1aa9027e003800f0132016405785f502b2564cb238d548133003c003805900f234cc057865b067608e44768b1080f302bc2fa81590cb6319c12795b91aa6340419d407796a22d2c9db8b6a804f101c16b400f8146009c03b800f023e01642f680c700f247fc04f84dd242e475cac3822f1f8e0b647008099240e09aa04fc027018e0d8c051800f082224b449790b920f2027c0f590910ee1027e013807700f247fc051800f00b218f42f68ccf013e328a03cc0c700ee20cc02c840b00f221fc06487f11b2a10c2064cf9b07763cf203cc0a3004e01dc007805906c6124406487f12bde52ac0af843b044a01e2064c0a3004e003c02c863d0bda102c7cd83471a76333c5af891f1959031e051802700ee003c02c8875018e47fc8fd8fc723420b6431c80d32b99031e02c85ed22ca21d408f840b13e208fc0f68a451416299c1d290be8147016403b85ed18ce009c00780c7014647fc26e8027001e01dc063805906c659a4208892d2172032440382a52122215c6698c1f0ebe5b7a064c027001e01dc06380590bda028c8ff9669081633846208cbd045e068c3b5815f205e076c15d83b88147009c0078077018e0d8c02c8411125a42e405187f12bde44340af8225067a3382051c00f00ee009c06380c900b217b463380a308b242441f58ca28193009c1b18077001e047c9cb8fc7073256d460f40c780b2207c43a80c723fe47ec816969b2cd20e22063c5ed10ea50fc00c8fbf081605d40f68a4514162984048c3e12f8101e669d8d6116d6034c2a083a5253a) (q (ReplayFast.packedGroup 6 0x4c8c5db445b95262d5403f8b34887b10f4598807f165910f603d92f0878f25ac21e83c688870a041df8f3c84770c740dcc1b904762f0c5bd8b291f0e2ec221ec40919923d7a1e3cc2d081252247af423b84760f1a1ebcbf50eca2f921e3cb7b17fa4c945d8439785f63be20dcc39703720f5c1e395fd174a0fc45e341b9872e06e45f78441103e368432097b12cf22124361843f087a2dea21fc2d704ae09547e18a14887b10f40f88cb5178510f650a82ff23610f7655080ff17750e5e1cb823b037250f45d6932517e50e5e0dc943d16ed08eea6281b996f60e5c0dc843d04763a2a1cbc39716f50f5e5b88b7f16de0f941e3439783722fbc5fa8bfb072e5b64313965f1b362f745d88be503e21eb21cbc397109e366c6cf83d717822ebc5558bdb17ee07c41f188170b6e18dc5f1878b1efa1a0c96f8e7b136e23bc38b901912a612ec16543d787ae2ecc8748bc487af0f5c121843f1ebe0f9c1ee443f8e623decaa2830d05fa0bc417f82f72a7e1c247158f111efa3be47698f750e2e1b441488ac287bb341c5d243d7974e43a45dc4397872e57f41e341b996f606e41ee83d6887b2fc45ec8bad1a0e2fb220acb030af634b429a8f6e87bb0f746478bb287bb2fd45ee8d071761090e3ac83dd1ef506e65bd8e8b037210541eb82431b3610f421f8b1f16562c9c0f893a70c6e1eb44ea8b2310aa4c8221fcbf517f62ec49d390b721e510f65d38f87164106e65b88415177e366c5dc8bc517822e9431b81f1274e1eb44ea8bbb2642157425b9001159606e2210caf90af23dba0dccbb9178a2f040dc8bb70e6210f420ccf7b08ba3d9a1cbcb7117722f145e08ba5072e2f1a20ac23f1d150fde31b964287eb0aa477c43d787ee0fd45d78bdb16f22fdc1eb8bf887eb10541fa863708322ed46838b7e8833590c4ea90b9215e42445b743f787ee2ebc5bc932517f10fde1fb841597662ffc9928b7c87ef1cc41facbdf174e4c945b943dd97324cd421843d78c6e51dc76743d185f648721decbf12b222f621ddc00719ee3444677894919fd07a625c87650a4e07a21cbd3a728ee27520ffc581037a07fc304435fa1220fbc6f14359a1220fbc1e841ab8bea06aa0f4c64f12a6257c4f396ff0a1106ae0d189d6830b05047454099800e341203bcecd06aa3c82039c0c3044d016602c80730132327c03b81e518d644cc2184099861e02620bad06924f105a61f681e881330164039846b000e32a403bc169013101ce03980771925031e0f4818480ef01dc063874300e6016465b83971ab9031e03984cb00ee01640398175035620941fa82cf1ea6031c34f88c683d310640f441ab9aba0fd4167940b07a6027c0af8098813f17c404f40c7904a19142f880c6813f027c88741859cee3cf42108f2e82eb01cc5b2409983ca03f485788e123a501de249807380b201cc419843102ea50f404c807681fb0fccaa14099910650f40f288252eea02645a68b47240e0c9c5484099910650f4320865301fa17b418d80991c1e2d7c0698a9682eb20cc0ba84308133162404c4175800e32a422c85f508d605d490b8185072e05620c2c46b06be11640ba846b07e617d48b181e5215e550c47085fb23a6081c0af82cf019a3ea46ba88412af505d622c85f508d606ac0ba839702b235bc0c241ab8472137a0bac17506bd06160f2800710fe446c9db9207197d05d60ba81e5000e481c67b4175904a35bc2c480070ea2238cbba81b70ce606140ba83bb035505d60db88e30b1207940038a591a2206740ba89ff19fd0616471882506b206121ddc00714960fcc10989ff19cd06ae52a8ced030b10fc0bc905e80e7016403981ab03090e5e0f28a64835706ac0f3c30f193906ae8f68058830b01640398173861e327a084d4772cf901ce23581e5000e44cc68a405988b601cc0848059196e116c039810900b230ec22d8073021201640b98169035a10541d0882507ee07dc1eb83bd035a391479e81891f1e39bc0ab88810c8a1a64a0781850b42172401f93b315a231e20b9c169035a0e840b98189077a39120b9c4cb0c8a05a40d6882507ee07dc1eb81e70356109c72a8173225506ae8a693d70b9248f4a06405980b2131c60b4059906610c444181ad01fa17b4bad81691caa236c98a8f8f03563c9c75c8883200214842f6975b2c1a236c3b1931529960c6c5458d9d0c82194c412912b2eea4d242cf93ff0e7a3eac7b38e0f1cc24e546ef80592d7e121c55a80d3185d04260848201800e32a2084c07308b6001c0848c7683f707ec55e808115d107ee03e807b189504261ee846b2dda1c84047c007198901ce22d808f021201cc65b41e983f63d7a0f3c16907ee0e840fb92d11c8905b6212815188463a2a039c45b011e042461d807316265dbc265407382a2221c6ad811f02d206b431d8c931aba29c453a8d591026088c0b68d350e860e5c240910d0896417c3e988db21b23d9c4ef88e9136a08040f381e901a2110c49d889300e6377c01f8321014d0e5e08f8169035a349403e83ba82a30ca464941098212305c0848c3f0c7605a408481510e865c8c2f289391881054631d8109035a18f42f6831b2836310455b83a102a20e5c61e84e7044630d46199767287e4d347e583091dd61084a744397910a461a0a8cab7144e288c0b481ad186211e403e8c3d110a0eea084c1091976) (ReplayFast.packedGroup 6 0x3c32d86bb1b0e3c4422180d5116a23f4a33828f092b415c77c4443823e04842bd8e2b0a26110a249c12709ae51a2248ced31bbe00d426d81ed1d3a251414788b91df208ec243c2f91c5504de09b80aa88f3120c222446b8db60ae4871445f8e263c42099c1330a7a2bf2220c3011c550ef606f900b0ed90eb60a4857e858f1e3c6ef800f0cb60b1c7b787bb0f563dd47be83ad0a0a15dc08f832b066204ec71580b1077a3d9c80a90a8877b1a9c26d971e875b1c3c7ba86d11bbe0eb47b390151da63aec72b979b11f10eb636886a7090e5ea4b3642c7824e1364163831f15ed0b1e26c81270f1e00a424484851eea3d9c3d390151efa3b4c38786b324ed090e05980b1088108ae32d857f1ede049c26c8133960a150c57b40e5891212147ba97a31ecd003e072800f02660cac5cb41338266003c0a18f6f027a04c40728bd91b3a36845f685390a4e2f345f092850c1e187c31084c904560ba482d904f095d08ae0728f7b10920ef2099c133001e05160a28e8a8327136426b8f7b2f263d9a0a0c7b11ee904ce0728e0f001e04cc5cb8ddf0052047c16340e5801e0c7c00780e5028a052409e820b275a3dbc707819317b9039600780e52db61904188824281cb08ac6ef800f02660f0c1d68e0f0282050c09880e505ba0ba41058f6f1c56117c7888f7b1ece02dc017890d1be10eb600783231bbe0eb4232c14b1d150eb600797ad075a2f2459080811709117621f84d71ef611947b342c787860b3c78880b3058e405c06a44419ad638aa007cb9b0626003a21fc4d909b63dbc210c49d1ecd0d361738eba801f003c5f742c99c5608d617c8ef8801f003c115c4410485003e09983c3001e0b7c17482e71e22383c769824d016600cc11a8ddf0456184430986410c7a502c1ed953b08ca0bdc17e8f671df238ac21786b9058e016c488889911fa05341318353069908ae11a8ddf045617cc00782e91c1e0b9c769803305be3c44059830d02660f0c9c18675061e127425382c71ece3dd448886b911fa518c131829b06a63cf40e783b6846b003c1738ed305d2383c16f8f11026608d4a0582ff05ee10fa11ac22b0be6003c1748e0f05ce3b4c01982df1e2202cc09983c30cea0b1c488891311fa22dc112823b1eea38ac24d82f91ece3be4147825e8457003c1748e0f05ce3b4c01982df1e2202cc186813307860b2411a8ddf08422e2c54d822b02423dbc7158a8108870be421fcf7d10ba3be2210cddf1da63aec14786bb22be3be220cca9b163a01f45c142c988420b9c76982df1e22183c320940b2a8a0bdc77c82ff05fa3df428d8e2b0e2e1b5c3d78ac305223dd211ac0ad28de073c0e28f3d1caa3c941b0845d058e3d9c7f08910801f0c3409983c31ef61064788843f090208d46ef800f05ca3b4c221940b05fe0bdc1648f7d1df2244402b828f2b59110e099830d083210fc24082351bbe003c1728ed30be63c447bd83c31b3a368433a82c9122223f472b8ebb051e125477c82f705f61b8413583d31f8217743e69430801f3c447bd83c31c1e0bb405980291be224444899007116e07b411d8f671c564b9c810863d29b60bf41e9901d001d08d62408f111ef604cc1e1844328560b9401e8e2b1da603bc05b85d31be2244447e846b27063b24a05849d094e0bdc7b38f75046a3be2235c1cf038a3cf472a83611325110e7888f7b1c1e0bb40598df11222401c0f68f6725ce5184800443f88323c447bd830d02660f0c21f8e0f05ca43047698ddf005a0b2448888fd1d021c2c75d443f9e223dec06680b305da37c480a89131ece22dc26d86ee88330b3c09943ada002064c7b7427b9ef63c44389828b057e0ac41538f7505da3be4a1586d3158638aa11dc0b102420352115c22b024e2a9211ac29104bd087e05d8e2a83730ac4159823a8327136426b84188267064c0dc843f082a3a2c117823506260c640798e0f171e0eb4715821f06020bcc17c8fc31efa3c4477c8133015a377c42e8ed3200626cc1278f6704f63dfc72a8595152904ce10f8f5f01e6383c1178235230e15b43088f6f23fa04cc6ef812715420f9455741338266010c7b384d717210eb61d680ad1bbe048422143ada30e15b48ea86111ede47f40918aa1151a2a6c5578aa7075a0f9440e850720dd110e5468aa301022a6a21fcb97062606e21e3c28f188506e60c983c7037110561198e8a878f3a2c1178235078e2ebc5e08b2707c23d7c203933d17f10f1e745822f046a105410f811b05f20c0400c8f5f078e21b421f8011103e090c186826d08862e041df921c882b3a2c11a8e2b041a10542358f5f078f0f1c1f083e9176911ae17f82f105ee3df47888ef9016e016c23581070eca2ff2235c717117a40641654415880e3d7c7d8915905f61e2c77c8019087e1a2c1a883dd87223c9a1e3cba507de2f1a118c6130c22101c118423bad823dd2118d2c910d508ae2a08539154506e60c98bad03723a2c118822b177e2c9460e933d17e506e65d68bed03262e5c0dc8e8b04762efc1238ded061a2fcc5168b8884770c3c5cb41b98af63dbc5848414832706e411d8b7b03262fba089c55f02261dfc4d4860f0b8a47c20c9c3c703262f0c18c844283272c3c00c819307ba3a2c5d88a1b17ba2f9455685290b6e3dbc5fd866b0e6d0f7655083dd17722e945dd954d0a5223cc7b789630ada)))) (q (q (ReplayFast.packedGroup 6 0x145206ac02901625a5cabb80d6805f0e3c79e400f805e039426e80d5058e3dbc0a084811da600bc07281331c1e090c00782791722064c23a853f08ba14f47b38a9d089e2e6409a97a7135103561638f6f02821204769802f01ca04cc70780330486003c16f80d51e2222d445888fd1302064c7b38ee51eea1ab4a3182911df20bec7be8275090d064e35c84d70975050601780e50266383c007979303263d9c5e48543090605045ed42c79da603940a482c7153a3b4c16380e5001e196c01787b5075a12747b384970aa23dd40a4857b0a4204cc70782430e522e645c882e10ebe1e646fa89c685c31d647be82e10a3e5aec307861f01ee1d5a170c2f309923c42163c0e5001e196c01787b5075a12747b3842f0aa23dd435681490af6141424085210266383c019824904860b7c78884c71efa1b4438b84c91c561a04488891511fa401c4cd89852b7a111c45287d9269e206440189bb13120d6c3e2413385d25e5a07ac1cf048d0396072802f05ce2e6a03cc6c705ce5e9c7be82e1008e0bac6c6827b1e22416414582a11eea3dbc38b8e2b1df21e5403c40e59bbe00bc0078ed306323dbc0728e0f048604cc7ba80f509020ef47b386b9092504ce6ef83191ede0394707812704860b1c76940f58f621aec8af8d8702663be4788885d1efa4414191903481cb0c647b78ddf1da600b401782e901e6047c0988e2b00aa039424083311eea3aec257808700921b1445380f52f4e260405f8f7d04ea3c42198ce2b1ede00bc00787b1220a3df47f5850717aa14f45f140e5805e0ba407983191ede377c00780e5179214f45e787b106623aec5c143199bbe3b4c016802f04f6383c18c83bd1ece1ae42214319805e1ed4007865b08ca15fa163c02d2916089213dc14305d203ca13ccb910a4a2e4a06fc25f1ecd00be7bd802f1c1e037c7b784d917b9087e09c8e8a81bf00bc7078f7b001e196c06f81490aa23dd410f8ed305620104a308f6709b62e141158481099508ae05680ab00c63be414a855e843f003c32d80df0aa23dd40178e0f1ef6087c240843f093a132c7b3421f8cb615447ba8149075a1e3c3d58f7d043e0a2c14d855f0159087e36886a72e0e03c648089830ded037e23280df005e383c6ef80291ef6087c24080f11c5604844f98aa509b63d9c24d8f7504560a2c14f900320423cf416d837506d608ec7888e551e4e22c40a7979c845700a4b4b88a9116608ea078cddf01e23dd41158297046908ae10f84811ef603c47ba86a7001e196c13c8f7d08be26844c086d10f221c3c115857b0a0a1dba115c3130632310a10fc02f1c1e3dec007865b058e15fa078c0df1bbe00bc7078f7b001e36746d082b30f760be41158ef90936128c7b384db154a2e1403d82931d162c8479e81c12e7d037e0178e0f1bbe3dec00780df058e119411540df805e383c7bd848101be12447b340c18f4a11aa017cf7b001e03040a18131027a3dbc7158ddf005e0b841728d8d1e223dd4353879709125e7c77c82a120063d9c25784d5179103067bd800f0cb603cc16e82e51e223b4c164942b007a09ec07790c1018203c47b7821f0ace3dd414883970ab1159e7b7800f1dca12647b3851909aa2f542998aa4843f2a6c29f8b8481e3087c07842c981e60b9476982dd1e22196c6ef802f1ede09ac72b88f920220b2407982e51da6395c47c901120460b7478882791efa001411a45598d5a3dbc7158f7d0f2a141c38b8fb3137226942ac828b0536174c2afd0731e79156636892630df23be424082a710cd155603c8e2a843f0a2c09e803d1b3a36842a88f7505360a4479e8ef92f2a4d82078c03d027a54cc78886b30e2615447ba80f1090212747b384c704be3df4480898308bd03c62a88f75007a04f4a998f11075a1eac7be86d101e253740558e2b00c62b0c77c40f1807a04f4a998f11054e0c9477c80f11586087a2a8c7bb094e0eb2252d79501561294aae4515807a04fca584133826614fc68d449f851e0bbc77c426b9da6377c6ce8da105163aec14787bb1df215ec2bf82f90dc25b9c13584750bba385ca1882fb05ee4f1222fc79129010b2677a8e2a805f3b4c6ef8d9d1b4200bc7b3804905920a2c75d828f2f461afc24f8ef90dc209ac382955d063e0c4c57a42c980921acc6ef802d1cae23fc48088ad1142260c22f82c90d7e3dd4244879704ce1be477c86d10a250b266ef92d30902021c02a80570591117e08f853f0a9254cc22f8732805f3b4c3598ddf090a13540178e9d12860a3c4d88ef90eda144e17d8f7c81ab035429f80dc877b3b4c7078ddf00521b1424083bd024e3dbc221849b0d5a3dd21dece0f04863b4c01480d5116a22c447e88ab202208947ba83bd1c560be44818ef8877b1ec46c38f111da6383cb4b8681051e0ef2273c0b30e263954399803120190ef61cb8f7c81bf3b4c6ef80290902003c32d80df1ede126c7ba8ebb044a23fc45b823b1c5609e47be879128c9037e76986b31bbe00a409384d9077a037c7be88b511fa3e341458ebb0d7e49c226ec6c705ce3c02265c1ed128626c4358800f0cb612ec15280b11efa09e471544c989920a4411a44c98e2e413412f44c784f20bec7158ef905223aa447c825e897700d480484448887090c007865b08863dd411288f911fe404445b823b1c5609e41798f7d29063c42221c7b50486) (ReplayFast.packedGroup 6 0x5347ba80d51da6050414883968283003c06a8f7b029a3dd40d781411c1d06be35384cf05ea3c44126871305c23b4c02382e5035e0a2ca61827320063dfc7b3842f05f63be436982a4835f0b8476982f51e221c4c26781af1bbe0bec77c86d305ca0ac48018f67166e3dfc17d8ef905ea3c4481f82ff1c5602dc7fe8905203224f4166891707863f0c1278e54835f0b8476982e5099e0bec77c83311ede099c0d789a31e7a24f41578d0b20063d9a198c4cf09e20b8e8c18f66835f015c13384891346269c49e88ad1a1606bc1c58f671caa3c9c1b7924685c30bec77c829105670bec77c86d305ea3c443898ac3088105367bd80d5001e1e9c36d80db1df204dc70782b30f92053406a82f51e2202cc00784cf00520b82159c00f01aa036c77c81371c1e3dec2678ed304f25cb4788427985ea03520a6cddf0182128427e4141899e5c1c47f88b70496276209bc6db0f4e3dec2678d8d1da60bd4788871302820a2c1e8828f1bbe0c04715805b016e2664488814d026e3d9a0a6c03b029905066c68ed305ea3c4436d87a7060238ac75488f91cae097c6ef8f67057e04de2508ad681bf0bf409b40db85f6035600784cf1efa036c06f84dd1bbe03547ba81411df20a5c0a78e0f048600a48c194871ece241427788b31ede049c06b414f8da2377c26784f509ee3dbc7b396c10f2a1aac9378d0a828303547ba80db01be13746ef82e7001e133c15082eb2006383c7b396c104861aaca348121090d035606d80df09ba377c36382e71efa003c2678d8d0566278c70782772006090c014804b1ece395421780d51e22093438b81411df21b5c02b814f120a521c1498f3d03c20dac7bf8f270d6a09e20a7c24d085e406449e8897059a245c0a783c31efe26cc793414181be036c17386c70566323206ac0df01b60b9c36382b304ee002c6c68e0f0f6213746ef800f099e0bcc17782e309ca38ac77c8647104a050442396c503c2120479e829301a90c6635684cf09ea13dc7b78f67007611e2156c6b900760a3c02b84852d2251f20a0c7b10242048c6ef8f6f057e552a076c055024a041206fced301b6003c26780df1eea1ab41988f1101da3be414881411c1e092c9cd94628283133c27a84f702823dba076c0db02ca377c7be87170632003c26782ad09ea0be401e813d0ab203b20b2c00f099e089447f88b71286092c685816486633b4c06f8f750d5a036c7be800f05e638ac1778ef9052251fc48288fb04be518c0b2cf6709ee383a06fced30632036c7be800f099e1ec40b28f110e2e037c14583311df248741478ddf06ee0ab6707824305590dde09e8335207e105c185433181b61aec3d88f7d001e133c17c915f1c56120434089111226401c45b824b1c1e13dc7b3803b0d72111206fcf111efa310c15f82a91bbe3be442e94871c1e241427b88fb01bd059606d8ed306323df400784cf05e638ac19882ef057e3be4621805b243a5ba470782430066037445a88b1117605347b384ef1ede141c0918104829b401c47e8249085e1ae4224889904c616440a6816506a6062c72a43319da60c641798e2b1efa377c01683311c1e08ec45a889b093e310ca3f83f48663036c1798e2b00aa003c27a84f705de3dbc7b38ef9024a121434b431981b63df400784cf05d20b7c7078f1104861c5c156d729049509867bd8f7d1eea528477c826100b640fc71542a5852a3cf4747836b055a3952130c7911f11064e02d86b30e1e133ca3e890504c23d9c0c984f10f263dba130c93d0dae0924217803b089225f413085910fb21f041a990d51efd064e27882f30aaa3dba06dcf7d1ef6003c26780db1eea0a944d589af2022401c0c983191bbe0cc477c83771e221a04a418e2b0166383c172903e86ef0ac465082db0d961b346218f7f1ece0a5448b8f3d1d1e3952198c2ef1e221a04243431983263df400784cf054a26c445b89af200e26ac8118d0b1ece0c644cb8ef88633003c26782a105de400c78882e51c1e02cc01480dc83273df400784cf054a26ac80890231da6064c78886811c560be477c82910009092e01990408327003c26782a5135e23f476982251bbe26ac81182ef1df20a44b83947f1c1e38ac16e903e81b73dec7be800f099e064c6c686c10566383c1258ddf0c1a328478880b32906244c45b80dd01b600c401a811f1caa3d9c1bd94370942190c8dc80ac849736347078f7d001e133c014831905661b0438782ef05b63be413b89e31886400c12586d700960a4c7b38e551e7a10bc358837706d63dfc156cf2704f3245c3e1937683273dec7be800f099e3b4c0c98ddf055a383c019827906335cac78842e1a0ce037213cc00f1efa3dec0c982791bbd0ab615f8ed30d661c3c26782791e220ab47158681122a22843b687331ede1e3caa542ad8d66017ca6e8515090212847b78f670eda00ec49f844484f33b4c359870f099e0bcc1778e2b1df21b5c13c8f6f0f261db4283979b135509e615f87bb2a95064e76986b31efa00b413c8e0f03263be417c82ef1c563c44a57823a84f31acc7be800f055a3c4413c82c7805a1acc26782f9055238ac3408911122a23f480388a104c61db481383531ede20cc2788f67089211143ef8481262e3dfa156c6b305de09e677c8193851e155a0a0d15d1ecd04de1c78f5e8267017c09b40c1894e0302072c063055a)) (q (ReplayFast.packedGroup 6 0x265c8c189091ece22b427b91ad1c1d03de07b875886630dac1db4329800e2af2164cd11058f001c5fa42b3a8be342a154cd0d053f001c5f741a7834e5b42130c6471a1e13ea07bcd3d04c2183c30f80f684c31d5c38e8d3c82a31d348d841438d76154c48d94b8808f050c17780468287050c1598f111ef6011c0a8851283db0a7c13041518f1e1c4c3c887931eea3dbc37082f91b1a1f247158e0f0902126c05b8f67059624340f64143808e050c7bd82a91eea0acc3c885128287050c77980470a26050c7888f7b1da6054402341439e223dec76982b3001e001c0238c7705da0ca462785130f221e4c7ba8f6f01ca050c6ef82c705910ca6007800718ee0bb402385131e223dec76982b3008e1e443c98f751ede03940a1826b058e377a0e1c06303865e82159c2b3063a0b8e1878c9682a3054479e829905ee0be418d8ddf085638ac031944f0d0239544888361294d0ace159800f000e3442023c2e3062a011a18cc00f000e4e1a171c00f000e4e1c02342e190d259548c5422b903e4f4a0d7c2fd1eb1064e45d88a6830b3aa447c8e56828b0184842413589525e549ca40c98c263032023c135008e05140c280c90636003c0038c528193383c77c8f7b18860b6c78887130456377c0d780411eea1b4c5618e2b00be02ac240843f0192064a115c30f001e001c19a8abd05b6033c0908f111c56406c0c9c3011ef9061677c8135008e383c7bd8ed318860bb4b8388f920460bcc0c2805b1c55061617a947d1ef9051609a800f000e310c1948c5282730bf47154135808e383c77c8f7b026a061409c81451bbd04e614782971da63dd41158f7d1d16052c09c8f6f118638aa0c2c0471c1e3be47bd813d1bbe06140c981af1eea0a54130c1511e7906be360954b04561c2c6508f6f1efa12847888793112a3d9a0c9c0471df20b840c2ce0f027a377c7bd8335030a0d2c16d8f3d1e220a54059871305963dd4488870b200e120425081ed1ecd06167078f7b1da60bb414882f505e63dd47be8e2b2a96230c7b7413d9b423674147829705263b4c7ba8f3d0dd21b7c36e8e8b08465c2c1234135808e383c7bd831f026a3be40c28ddf03263dd414a813d1e79064e18994be830b003c003829705263dd479e87bb1ede049c745842315e504d677c8ed3243a0a3c1488ddf1eea1eec3d38f6f1efa230c7158135027b3a2c21180f48267010406084a70afa02ac099847c817f068c114404785c6011c09e831b1ef60bd47be8ef9017e0b747f480f3167e012401e82f3099e0c647698f671bbe38ac8c1828f03263dd209ec2dd030a0cd2023c0470262050c09e8f7b1df23c447158f6f1bbe06bc19383c71da636348018f750d4e0a5c3cb96c128e506be00780072bb904de62880071715011e1718f7b1e220cc41878ef901e6011c7698137207e310c1478dde808f133c77c8f7b1b1a011c8018f7504ee3d9c3539183035e1a1c6ef826106ee0a5479e41379df23b4c621921d0522105c7ba813706150c6642294c30632310a198cef9001e033419a82e51da60cc490e828f1bbe0d2e07a8e8a8663001c6288c4f157a18bc2a49447069e3aa401b88f91d010c667698ef91b42367490e828f0522377c7ba814926f612a4b0a42e385c63be418f82e520063d9c6c68f751ef603cc59f84cf035e460c3df8ddf0ac6219a171c2b30652310c170c15124390ace189800f000e31da157c13d007a5472152d453069509e634387fa84e709cc75983571c7109ce1aa83611c81099e45589b8849f1a545f2424b9e3a3b2c1ad8e4c84571b0480f41b9a00e00e20b2c6e30bb901a61a085c5287d013e023804f0a01019e08e806900ce04720a6d011000904fe031803d027e12920a0c1cf1d0d036e36b890b290d035612f8f62801f03540a087a101b613746ef81651eea003c14b8396801f03540a087a101b605947ba84dd1bbe003c267814d1c1e090c01482fb1df2015c0dc84ef1ede049c24480d72aee021a0dcc00f099e03540a080db09ba377c3d081651eea0bec1718ef882cb1b6c374414d89ba377c26784f71b1a0bac7b38f75054206e43558d0b0df63be206dc0d502823b4c06d828b05f63be414894511ee9052601e813d2f29037e769828f072d036e769814101aa003c26780db1bbe037c13c8f110292383c019824b116a23f47c6825f0d5a3d9c7ba82bf094240d20a4c2fb1df23b4c27682e9027a0c0471581491eea1b4c18c968f1ff9052638d87a10d761b6c15f94b50f3e1744a6285190f19037e0a080d5001e133c27784f51ece383c17a8f1104964e6c12f40db9da603540a087a1001e133c06d8ef900ae05247b782791e220534707824b02ca22d44588f7511563aa435d86db235a38ac24080df1bca3cf20a6c057005a133c27b8f670d7212142228945115e021c092844082933b4c0a0800f099e13bc27a8f671c1e1ae413c8f1104964e6ca33414181aa003c2678f7b029a3dd435381af1c1e0504133828b049e377c17d8ef9052a3cf40a48f6f09fa1e5c3668ca12a9e139c788414981aa093c6ef81410082099c145800f1ef605347ba81af1c1e133c0a4830105ea38ac78880b1293e244c45b9041006a1084115426781aa3dec0a682b31ee9093e0a68f7501b63be400780d51ef606bc7078029099e093c71580b10242035c45a889b132d093e18080d48283) (q (ReplayFast.packedGroup 6 0xe8e00383a2890b5bb42424489891214aa238c7d30fe211c2244c48903ee515456a448986361222228c30f08a211f4856898d226a0c542494497a15a263489a920f092b58d46234493ac6a310a228c31b16360c3c22844918236006497944898c5e12162f4846515c9114618d847d215a262485c83fb000e12140fb8c9d13ea204c4038fdd10a22b3c3af811b143e4e8ca008fb1251a183c30f84c3065e06a409784510afd121e4179338890b483c564447d861e2d1223cc8871d1511c65358742867b39dc19e838f1cd111be2f0862f08c911ae2f08465a1764242039c1a300e6488222fc007176110fe116843e833f17843168661131a26242c088170c9659344a087db0faa241c404819e88bb2b3467b44578346234c94c81d6889f11c4acf4443976247b460f444196ae35cc67f443f8346322a206c78b2a3509fe1288e588447057c0c092111a0a41e46bf40d98bc2523a05ac1eb102e10344c440758bce2dd202ec81703d618b463b864b14ba296c52c8a57080e0f4416b8d6919fe1a945798223181233dc4c4898b131a263c1fb9079214234149c092110d3620ec86985810bc210d405a81630e561f54186819f18a616fc2dd880912fe494c06c827f00ea0172219c62d21010f3601581eb1d890e4e2198583076d067e492892b097a067c48882cb079e0f341c9846f12a110d62c0863312a50fde0c083f6885f4d0460444238c6e1eb2210c1e507da433a1fbc6432b7d0fd60038cf687a3101c3c5811b27890e8e1d18b8c878f175c2e38ce8877b100ca0f417583ca05d21dbc81703d624aa1d6c3a72ac501ee0d6807b08310e5ebdb8c2a8717001c5ee437b800e2f421bbc1f117490d5e5fd80071a290d5661194a8869f143c67f434da57e4a1a1a5ccf719de165c682406580ca3fb2030c5ed212e01840544335903a0f32030c06100ca3fba18cd32516f503f62fd80fc860f30ac8f68d16836717940b581b285d7574409642e98a6a41fa16fd15727510ace56f8007153d0ab65598007153109ee5748007154509ae3278fb484cf0e7c629426181d6470a121c1e5183508d62fa92e4843f37447a58e0b1e0a3b0442e8eee83ff03fc28641ed860e4fba0c9d3e30969053e22b857882875a9c09ec50f19dd04ee21a92d4826345acb54892e824b11ec1a040f78e6242841fb40f38a6a58ca06fc50f17a1021e47288eb12da27847fa81fe80f32bcc677853b19ed011e629807f19dd003e0178ddf01e6003c1798f11010e3dd403c8f7d008e0cd417c81311df2090c707404780f23df4023800f05e63c446ef82e905ce383c769885d0469021e023800f05e63c44079802f1bbe0be477c80791efa021c7b782611c1e217476982e7043e52d2043c0791efa003c17c8ef9008e0bcc78880f3005e377c13d813b1c1e0cd442e82e71da501e6180800f805e377c00780071c5604947b780df1eea122403c8f7d0a0e1e54043407981ee0bec17a8ef91e220a5c03c40df824a3dbc6ef8e2b01ee00bc007800701be3df4283813d15de2bb47f59626827b04947b78e2b01be3df428380470d7603cc017800f000e0c440a18cfd19f614f476c8cf1092a003c003802f01e631346ef8047051e0a4c7698f3d20060784aa78f671efe443472a859519f1037e6ef8e2b01ee03cc017800f000e011c09e82e70622037c55e414b8a7a2baa09ec6db206a1c6c3cf91052c2e420c3c641259bbe38ac07b80f3005e003c0038047024a119419a834d157904966ef8047001e09ec70780291c5603dc079802f000e04947be8465066a2af416f82e704d63c442678681202e37ca092c0f3005e377c0078007008e049419a8abd05ce037a092d0350e361594188905a81ef03dc023408799da3fac67e407989121b4c02a80471ffa216c1a589091c1e01e44568ed3005a021a079c319005f0c7401782f91bbe011c71580f7005e0bbc78880f31bbe04940f68f74824b00bc82b804681e7377c01783151c5604947be813d1eea01540798f6f091209d4133834e81e70c541878ddf005e38ac0928f7d027a3dd4023827b1c1e00a418d80f2827b015402386bb22be12041778f11016e04f47b78507069e064c076413d8902011c13d8e0f2d2e5294453412585f600ba07bc12502423dbc13d8e0e81e7377c7158055008e03dc26784ef1ece5b04159402f863a3be46ef8047062a00bc7ba8297027a3df40a58e2b05e63c441218e0f02620ba40a780f284870a5c121901a82970a5c02b947f029624247b788ad024a12241a7413d8602377c14b80571c5604f47b7812509125e441a7413d808e09ec70782431bbe048414b8057008e265c42d890909025b0446084ef020a14142ba402f9df200bc09e4261808e04c417582e920b203cc7698049099e0ab47b3402f85fa3d7c7458423005d04f602386bb062a3be46ef8e2b06aa3df409e8f6f06ae0a3c1498ed31e7a40e41738d8d03c21a4482d910b200609821abc507024a015c0239487121222b4460834f020a121405b82431ece3c447558e0e827b011c0a5828f1da604f481c870b05ce159442f414b808e09ec70781210486015ca438909115a2304b4b810509021414745814b0af90d5602386bb062a40d41aa8fcb061e5e9a1aac6db0e361e3418794c50f3d09ee27a827a869f011c8d680871c1e00b41758ed28697133c2448057008e) (ReplayFast.packedGroup 6 0x8042eb8ded19fe081467b857b01a63f449098182840b20344058fab103e4f4c802886105a1080632d80af0096001c52c8a5d03c2068c02e881f1a2203ec5798c09131e270c63b8549080e21bc3af95690f3240143948cf71b5a4aec6a0405d800e012c68880af03c2196c448805d06ad07560f08007009603ec5798d1118ee15240f580af19de179c0ea815f0302088c4de8d0506ae33dc519881f081d0756025800719de078407d8af31a2230244c58fdf1312257463b83c3015e196432d820123fe207c0ea83b304ca56341be94f30fa61fbcb0e81f30696191c8d3862519fe12dc262909f286a1d7c52941d58096001c6778af31a220754629420183c2012c00380fb15e634442a480af0cb622447b78ded0af90786025800701f62bcc68885490c5e43e468b41d598122654466898d12961524025862f000e179c379807f025615348ee848f0ebe33dc67f846726f1070e2998cfc82cf18bc102909d139503ee0578d6901f504ae32f85430de63b9a07dc12b009602bc317865b000e223c6888d17103a13349db880707de32a47f98cef01f60b52095c0af0096196c5698d691119012e02580af29aa045e1878c74809702bc116804b022e0ec4b518d930c4207cc3098f190ef1045e02580af045a0ffc21581a3044e364c0f9862329aa0bcc70a8351101621c4184833c80970c74025409d87f6064a025c31502da0fec057822d03461964a2293e3044e418430e809d0096017c08b82f91de6396402095c0822f059c385404b813a02bc11681a3044e4f8c0ef81d71fc617c4385818d00960be472c8ef2813b02bc11681a3044e03e4a22861d20c24f8c04e811f29aa196464387431f3a265446682f9022e01c402f812b001a52542908549007e059c7418c6104fe009208bc0af045a068c11382f9013a10ac64387431f3a263c4e1865b110e51140eb8fe302be1c2c4dd87d31b5a045c6308e5905ce325a08bc7290a921e741878eb4813b0c5405794d5022e09a41958a2f034619641cc81c303c20754aac83fb045a068c9f1822720c2017c012809d0e165c7474241e187f6070c05794d5022e09a4195822d034619649f1822720c2017c0f0809d0bee42520f0c1c3015e08b40d1822729aa045c134839905f2017c38580ab008239620b3ce172862059a0e1c0af29aa045c1348399038608b40d18201084a105ca22822705aa1dcc0f082f91ce1080605794d5022e09a41cc8a2f045a068c0ef8fe303ae17c438591030e8638fcb8e83fb275e046c187830105f20bcc07c820108ae57ec10f8dc71d5e3adc1e2946a87332ae455d93b7158d045e13480af045a068c1d88c870e86045cae5822d07f64f8c1cc4117876e09a4057822d03460ec464387430762535411681a307f64ebc08b93e3075e00360ed85f70156003402094f2876f02bc11681a30762321c3a1826903ae05dc1d7c17d07334ebc08d80f90922281c4fe892313f5070e0578659075e0edca6a83990cb6221c11683fb219a4f8c30e834903863d7c1ee8ef8876f02bc116865b110e454a1d7c65b110e00ba1ccc0af0cb6221c1d8822d22a50cbe12b868f04a21a843fa837e865727dc50393b713f109a6b4c80ae84032b9c571892315c102be05782691f3608049e6800704d22d5a100c26904010c962e3880b121d09a623e90ad131a44d42f48503015e5a8a108c171233908060578200841f5bb463b40d1a15a262c83c8eb1136a3372057c32f015e5bb410740af81a2001c662832f01a207ac1d78269041e0c9440f90ad1316255c2f4800714b22974579832b015e1fc48d58211200a1ca46888cf70a9226f4069815f07321382195d0ad131641e4535816b0fa646a480283f4864b0ebc107881f04d20cbc06883250fe240141918007077e314c3ad9254864b001c057816b123a0c8c629420f84d20cbc068865b041e091c856898d226a196c0038af32c6a3a2c62983251121083e0688269065e196c19183bf0656083a1d7c0d104d2001c9078d16865f001c0688c7685ab184c89e426981a21162107c8911e7a0e9c59740d1863a03420f6c49515c9060e29f944081a303440c18321192d060e0c1845101a20eda0c1c0d1061e2d0a068c30f075e11440688b451812263489a83ff000e31d451b8a3b03ee35f48e481ed06860d14955832f2c6a109c6218789090e0b5435182690fe60e1c0c18e9a81a31144604898d1296262c850907913120ebc2a483ff1cda18bc64e820f102e4e04908883b019a034406787290e562d141e681610bd2192c3178393023e196c51a8c810706190c63d962b00fa10ec77e848d0b6611b444f82aa88a30c3c1dac31b15a907b670981ed23910ebe1da83af08fa0c541dbd0ad131a44d4b1a8c60876b0ebc18d8b14875f11f41db8451075e18bc1908484875f11441da96ed076e11f48568989217211c424b83af04ca551ca29815f0d161a4c34f896f212227346674485a6d23192228c315076e11f4856898d226a124a1dbc47d09120c9c58d847d076a1224193862f09090ed632d8450855718ec1db407b823e01ea0e1c3b5038504fe155813e832f43940cb4185851e061211dc0290475000e3598002846b08bc11a42af854e0aba0a4c2bb0291040607f8100894718f46e54197836e065a0d0c58f034104560d68114893f0b9c663436586a60d9224dc9cf2e61))))) (q (q (q (ReplayFast.packedGroup 6 0x337c00c808d01a2012c080818120be30fc03acd5f00ea34a2080c0d1011a0064317810116a6308466e85e9215a06544c69275129603e407f8cd509863f2c18a8ccd02563122080c0d1033e00640b940d1811a012c32180d10be246e40c087d320be045c070924b1a4e277c8838c0881a3023408f80d116a242b44c69135062a07b2068c0d10cb60064046811f048204041fe94088203012c04683830cb6006408f824103c20c8421e87a881a3196c00c808d023e090423c40b58bde112c086408d863a02340b7804b003202d458c8a7f187e357c93f908f1a5102d602585f10c86059c1c180e10bce02d4067d0a3195502d694d91b8811b023405a8ae516a258fc66980191f8e307c5218a470bd2065493a90ad131641e4267862f26ca040410340b5811a033c0b480d1016a2da47588cba816b012c1c181610c5e197c1f680b482c3058457f40d180323f1c5b380d1197105a604680cf003205a40b9c3ed0b7105a60b48369152d05a600c8fc700960e0c0b4881702c205cc40b84cf02c2179cb30844f1312262c0af892520f242845f4838082c3133c5ae8a6314be58fc2f481952baa34842279275020300c40b08100819f0064025862f187e30f459983831862303c1908f171809023602580cf0be2023458d8d63150a338493f8d2b0bce0386b2689d1089d023600c81830096033c00c920d156e02349db8c16811b08dc0db85f107ee0ec40c0808d25ee0c4413b40cf8032033c6b18c4119c20da45b540cf81c2065c00c862f241a033a0b9c7d30bce10ca070c04b003218bc0708d631ac2310467083831eba34aa070c01902e6066c0258019183e289455b927f1862179c0704173803205cc0cdd20d0307066c66f4173803218bc067cb330bd2198c4c490af08ca307a025c20100961d0c2f0862f019e5c5c187805da84a327a025c0cf298a05cc670805d009505ce108804b8032307c06794c5009505c600a8f30819f1d0c00c80cf06a605c492497231375033e0f3831d019e05cc10082e308a21d0c0f285e10c5e198c4c48ff90306067493a933701f20c3c0f7cc8103de3222095c5490255060e2a485e10c5e198c4c58957030505ce10f81728307034c398930b030504ae03f86f30256510c247421f8c5e1d0c2f094250401060e2f0862f0cc6262c85080d30e623e0c41a89bc819f1d0c2f080190c5e198c4c48ff9019e060c65292df1831060e0678ca30422033c3a185e10c5e198c4c590a10032060cb91924a819f033c66f82110401083e00c819b88863382067c201041e0ec43a18451022e17843178663131641e40f2869b214226244ae89251ff21604325967b089e205c1c9917526424e043e987db0faa057c0b18815019e0e0419b83cf049a0b2c48889131132266c260819b08e63f5a108c4210e85083e100830f0e8617842288f9d168a263489a898b20f226247fc81e502d6065493c97332eb9080618781e18032303a0eac6f3233d067e00c8c3e832f0ccc5724183803230546a78c2082df0c6c572416780323e520a5c019183d012e00c804b1881038640e80190c5e30f440383ef27e63fcc414405da1961d0a025c46f0e850066003804b0032118402e40d986e60db496240198096001c00c8d16815f01fc255408f8e9e4a84130401980ba00640258007041d006602e884f00321004af240198096001c68b808f0096052c02e8357015e5d346b980190e2a03e42f8804b035a18bc00384410a661c043b2816719520364070905f19ed059e05781ad0096001c2208d7300325d3407c81a32a06102c0db91cb19ed052e02e80af2e9a03e402581ad000e341422089231a220c4c63b408f809602bc003805d0b7a2bca02ec05d0096023a070c62f1035036608f862f000e0784332898913162574850964320da1f4c3eb85a7222210ec3f18cf1149a293c0708ce480bb012c0038a590296060c05780d900ba07ac025800702ce065c22e41678296060c06c81eb0096001c5668357070633da0a5c05d009618bc003814b1a0a178423292011a2d052e0c180d9029601743c781eb009618bc325800703aa295c52d8d0506ae16047ce8acd02ce26244c58cf702c605bc83c90a104e24e0440a8cff019e14cc0cf41d5809618bc0038d0508d6345a0c1c14b0096137a06cc04b000e2964100814b00ba07ac02580af0c5e001c06c85f109be29746778ca903063c6c19c80111312262c5668c77124a41e467b90fd0e92057c0ea91111ca221cc3bb922507be0b14170420181b2012c0a580af0be247fc0c081d5800e33bc57983570bce205c8ba84330fc233da06cc0d90096001c0a581eb15e634142568cf681b3012c00380d9099e00ac0ea805d216a133c63e81eb0c5e198c4c59079000e012c02e814b15e61a6c85089890b021e3c32581e114ae296c1ab8cff089e0aac40a8163097e067a006c00d03ad0786b14962c83ab012c0a581838c5e001c5798cef09a6345a0a5c31f00b903ee2a4814a80bb07ac1e1804b015e068c32c862f0cb6001c07d8af314b229746888c090a9231dc4c590792142078402e8ca9042243f45668d0502be33dc2c485f12222190c82f87d30b46492c22a83572aaa1d443f3969b06723c8478f8f1d0f2215f43c38f2280bb02bc0ea85f703c2012c00380fb15e634446048995119a262c4ab8c7714ba2964317865b00ba) (ReplayFast.packedGroup 6 0x4213fc27f00210c26ac6801085db13fc008427184e20042173d02b00210b966c2801082a3054400842e3893e0042142c28500210b86bba8010831f063c00842ddab86004216dc73f00210b66172801081d703ac00842d785b6004216ac2dd0021038e071801085a70c4c00842d18e9e0042163c74d002109be137801084db09b400841f5a00a00420edc751002103a6074801082c35bb4008409da14e0fa49ef400997ea002461e80191ab100265fa82c7187a002443e8d108013196c02c81611a2208bc441800914fa02720b0c22f0bea20cc44483b1087e0cbc1fd80728137068c1d9809b03b6045c0bb849103ea00920a6d023029901d603a8160859f01d4785409d80ea0272102c075040901ce03a8072832701d40c942c580ea0b6213fc075086d009e03a802684ef01d44ff427180ea39220a8c07502a109ae03a82d684d301d4ac4426580ea493a0c7c075031d044603a811084c301d48ca412f80ea04ba061c0750185093603a92a4848301d4818423d80ea3f6a11bc075231508b603a8722844701d4351402580ea009210fce75228239bc976421184220a6c77142119d4a0a5475e410d821a084414d829d1bad08466e18ec684032fd43798bd083df0b3c00841e7ac4e33ac57741e18bd20eac89c417bab6e004208ac1b7022904ae9778010822b017452c40e1861a0042068d70f0021031e30893f0818b01d412a80c481734154a9087cf1095025e654800d800e2e8a004c009034653541d895cb02fa025c006408b976242445fe407580ea017452e4075800e287202ec30f0021012e1888010805f179c933401f85da00465cd801f002201640258c9d005e007c5cd800718ee017403a831b15aa31b40f397ba80eb001c63b887d193a08043fc854b1d4501760088c9280972e6c0038c77298a2e6c008801f00b100be008801f1736001c63b805902f6324a008cb9b000e31dc00c8c0f03ca06740178011193a44cc64f831d192e0ed400c8c0f03ca1524566918101f203fc0f7402f9736001c63b8019181e00bc06383df07e639b464f402f9736001c63b805d0bce31ec00f8c6d0032303c0258b450cb60e7c62180a5005e327c1f9812a805f001c63b8877005d017600c8c0f03ca18bc0038c7700ba59849b78e6c80970e849ea401f9736001c63b808b19260064025862f181e01d48ff801f01c22d1203ac00718ee01d464e408b88622e6c0038c77146e28d451d80d103c20804045811518ea084456a8e8b10fa327c1f79325017239fc6078b4508365b3a0bdd119181d02e60b5881703d6178c2c0863b0c9e42441af83ef13ce0cfc8c98fdf214210d419a924b10761c4405c87db02f609aa108c4310116001c63b8e8b10fa221464f8359192d06462f1819902d601f487d4115800e080404581e1086231dc0c88c0f04222b541118b4523da327c43e8315022908460c88c0f01161204218800718ee47b464f887d065a0ccc63f41918116001c63b94d5223245345a289610b9206440b5821122aa0ed2108c08b0bc6160446b88d9231a3f7c644938d2b523202068c4311736001c63b863d043e31d41118b45045a08446078679011603442168c9f192e204c287811b191108b65cd800718ee0c6c56a843123da079c64f42238862001c63b952329aa4b2c64f421f800e31dc218967d1ff242e496f9091042238ec64f4211af5e31da107c62d1bb10806b428c7683db5b84889867307a1079e63b887d07f253d4a94935b0bda18f433a880b2bca20ac08f83bd1e26126c3f982f52e8d07863a18c77000e2e520dbc0071435067e32287ed1c421154367419b88be33120cbc5350a5e33b20caca2b000e28420c1c7950f263b6c77f828f1bcd05ce600800716d905be6b2887f048905b61d48b8c82d317ac1d6401f90ee007a0b3c6f3128e3eba0b0c61b0c2a4e547ed414b955a0064589412b883a107a08bc0931c65043676f8f4d053237aa080c54726a90346442820a819f3c4c438401f903e45ea00dce172375004e6328b8d11be3012005c01f0026002c00d80d0811b14c42a48aa680eb033c0258075061e04041d881812a3217c418a808d0fd61fcc4298f1325fa10a4a944101861e47b464f408d870e02341c040e18bd20172067c16d061e03840388b45062a18bc06783a71885038632d8019063609041878b451cee18bc9fb898b20f2576c6db40d1abca0b4a067c5e9032a48c49fb408d86de5e1203ac075003230fc008c08d03d601d40088d3925be23bc83c93a9193a0c9c58c408d99be01d604680750022006461992af063a30f2046c14b00eb004403a831d03ca0c6c04692af159a2c52046cb07085e34da03ac31d0022083c03a81e50c5e196c66d853d0e620674a7d91811312262c07c8ff912ba255c18d8ae501a64b8c2718cd3096e103203acccf0023033c068801110f60344067801100ea0384046804b0c86336c2a48c09033a262c8c0907901fe0ff49b296ab02be1e2c1928870819f040403a80ce820301d410740cf99c60384046862f29be344c46f85e70a661d7c666934d19a901d60688075173a040203ac04b019e0384046807520be057c8804101819e03849068d62819f0344025808d01c20e0c31780cf26822672070c019183e006461f8101009617c400c838301c104060688019182e3ac459940e1847a0382068c31d01a2)) (q (ReplayFast.packedGroup 6 0x1d4424435d838e091a1acc7810e4d051611b814481771b8c81d4025807a02ec012423d8d261a2c11e81f4868b534411f43259e760e82191c5f503bd0c4e34586930e0d0c26a3a824d1f150bb63f387ed04450b761ae8f20857b0d9c766418f831e17c408b427f84fe3d2c3c98f4284ff1e5c3c88f4684f7172c2c6831284f3386470e87911c3509b62f48b288487071c82340fd9a2617f407e41fb8bde0e2c22586fd2c9506d60da81eb048506d61bb8b70832f0384169905c831f05fc191409981322f9a0c2c05d057a0ee20bec7b92b3904a681282d30e163a14188805d04f5047e7818eed1d7e388c0c28f44811b0234003832481df203c3e38278817b03841bc83b8813f00542c781532ab9023e6278007171101ae3e9830880a303841dc4047823e0f6a005c04b08060c3c1a295e501de3c4c3c5877d05ba20ac0f783d90c4209fc3c4865700a2421c07082e503de0f640f1830f00160e8c1de400b87b2187402e8245047e17d40358673068a002caf287d1008e01241cd826d00160174af287d1011e177404f818f2412410a04fc70b043605141e8408f8bb206fc83183d0808f187402e8245047e17d4035867300ce09b431080470bb206fc0e081bb20c606d41c3928909661b2427c8af91bb63bb475f8e231e06061473e404780ba091411f85f50c4218742ee8047013e2bc467e81970a52410c0478cf4813f017404f8aed0a5a149c5748aeb208609c41fb80eb05d9027e02e81970a6a15048218cf1011f05f4047404995e633fc29a82c8808f0174122823f0bea18742ee806b00ce09b41a980471dda3afc7118f030cfe0a441478f431bb61264385404780ba08fc122826d0ebe188404f81c7039e011c024801f28a20f42024c467019a364405e8049078e11fc25786ed0f3626fc4e3895d11962bcc09483f3246a33fa023cddb00ba09c404784f92086118c02382591579014602e882b05ca091411f8403061e0d14af280ef1e261e2c3be875f05ba07bc1ec862104fe078c3e887890bb6175c4308359072a0e6c1d9809f038e073c1de830105f601bc12080510af209c416782ec80a3017412283590a4209b42298051019a07ec1e3caf119fa5b3461442ada44e0ab21dec007244e2dea1cac82b05ca017416e886106b2175c2ed8403061e0d14af28f1304da1e2c3be875f03de03841ca870b077a001c1d18f4d040308045c643bd83f634421cac5f507b21f447df818f1fca05f40c0923b003e5144b5c41fb8a422bcc5e18cff1856314c96e819d01fe23148f0810109a103be201882b03de0f6431082e500ba1e247e0930f0096175c122823f26ae19cc28b834b01de03840fd8d1119fe30ac6298cef033a0ef213dcc530de633ba0cbc19719fa151c67341fb8bae171c3e8818f078e1c1425940ef880620ac9878801000e07bc1ec82e503c60c3c19b8b7b033a0f9c7d188f112420e5407083a2810308bc2fa809a808b21d4a95402b82be011471f80ef099e26ec015407b80f607ec54b827b000e020420c43f399e203fc61243ef86522a6a1f6c1a304420bf4910432f877e0a0479e42cd9e0e3d3c7a48e25059a3d1214ec32f18a5047e08f8efb051e378208fc29d023d0f6e1ed8ed487bb0bcc00f43db9d4e0a5c6de42cd84ea35ec16643d583ae0a021e7c3a3079d0f4612c8c5284cf0d5473f416d82da099a1e7c33304890ce61228339189d02b605681fb1bb507460e881bf2ab90f3635586a90d4e3e12161c3cd23420fb461540a5814a0b0a1e6d1a119890f1617a801e84e709ccab043bd80fe0ba21dbcb1101fe316a1dacabf180603fc62b435b9b1636041ad8d70804b017c01243b197fa00646ae408d8762023429a8be08763023455443af828a029a14acf37052a3bda1a6c5cf0b96163c1a643ad8e163db21d5c2af2a3a010400f43a9801a2e821d3c05d012d0e86006805917410e7e1f48413125a24d485c9107273242c21ccc3e12a250e4e36180268717112c8868f2b22961f9c262822284df18acb7e40618c7a0182126c689049902be29680ae82d306640b4419f8e96067a047c26f011d0b0601d950a8573095c3e58222826b0b0409a4133857204ca19ec55b02360cf21c0d39520910cf63bf833c86f70da41b7c07d16ad047e1488dc480f7047c0fd800700f62ca21b4c37b19dd0196261863f00c90d7e5f2800700ba33fa1a6c06f0049062679d91210312055ca0b41fb83f6116a140cb2f05020d3219dcfeb02e20cea1acc67518b219ea1a6c3a716ad027e0e3905106da027a1a5c4df155908461088dbe867f01645c6433d8a3a146c2e29366867300645c042cd8e2e02dc166433584820f6a199cbc300323432197c00717190cb602d925e80cb01941a680a880cb017c03242e985d223147fc895d2565079e24180350d56135c1ea41c380ba0ee207dc1c301f6079a0e1c1c315de15046ac41c38a7e14f457840fb865a070c9a680fb19e9070e19281c315e10cb66ac8cf3269a0c92195c2372c910c9e1c58cf6864b0c9467d853515dd0c962a4853115d905b6003816c864705e40124321800e2ab218fccc3000e2eb218ec38f1ded0c6e3588734862b2f4c3b28bca849b1a44262824c86271bac111431180ba0b22008cafb00210c3e9e38010811f023c00842cf859e0042005c00b002108161028010861b0c8c008422b8456) (q (ReplayFast.packedGroup 6 0x7600280291bba017400e804b05620fba014c03d1dee001416b80291e1d00f617c8033806238340008f6b003a00143af804b1c5202c42838123065a3bdc0198ddd00aa5b941ca403384a20104151816280630b640024001800a0b5c0028f0f00020ac41508ddd00523bda000ce8700ba1c5c00e800500960b6470680b31ef619cc16589111226226c45b80331bba000401884cf01ba001c19c40319d0e01740258f7b0066377438b800505b2383405982cb122a261433987bd0aa215ec7b885050da21dd4427888e800300740258001006200d4a3e8e4f1ec63bdc24e972480671c5c002804b05b2383405982cb122622dc00e80291dee0be47148121065208ea014c01d000a0b6480d80b31c190076002828b009600a4020801d1c5209447438033007a014c02d80a71dee06fc17b822c807b0074714800500520b64706803d02463dac74382d71e1e1a0448988c1016200cc10681070a0a010c169805d00820944025824701ea15ec2be81bf026602541168f7105ee0a52021c01d1c52001416c8e0d007a048ca874033803a38a400282d91c1a00f40918e8700960174019403d9d0e012c02e801d1c52001416b8f0f0d02244c46082d91c1a02c401e96e50206141c1068032807b007471480050516012c0148e870082365c6cc805300b6029c0e88ef6805300141ca8005003a38a416c805d1bba3834014812100aa012c05b86812dca244448985050a0e22ac45b88c11ed637cc08184cf041a0b4c2bc8481010a06b4124401d800a00746ee828b007a0be477b82931e6e010c36082d30e09010e00282f91dee1a4c17e8f5907223c841b5938f056d00f600e8ddd1ee20a5c041401d800a0b6417c8e0d000a0074145804b05ae3c3c0598f6b0082550402f80ab0bee12046cb8d99290624448038141052a3dc42508f63006a135c22286b51d0e3de40df803ba72a065a00ece0d000a0b5c78780b305f20014145804b05ae3c3c02f8041015612747b184a71ee2120414a948319365c244888f790372393a002cecd003a001401e80431bba017c1ee828b1b2e366428a8f7105220a6c01d8ef680870a3c041403d9d9a00f46ee8005003a0be41798ef7003e521c06b8904807b007402f8005007a3dc415f851507b900f676686ad003a00f479b807704ba23e417c82f31dee0534787403d800a007476697090576393c01b803d0f1e0be41798ef71e1e0534aa588f924b23dc201ececd003a5c247278037000a00f424084a71ee21ab43689228807b0aec02581e6800b0074766875f00963dac02b8ddd00be00140449709057600f47278f711eda00dc35686d124b224044c186f90902120c05580431ec502261458ecd007a3dc41488082807b3b34b848e4f006e012c6cb8d9907a23d8c35c82f3003e00f4a6e813509023dec3dc905d1ef20af49988038800b00747668f37000a0a34041c2f91ded001679b8005018a0072002cecd0112393c01b80571bba001447c80828113007402b8ddd00be3b34025803f01123dc406d88f9057e02ac25080d481b7007479b8005018b0c0c77b838f060900168089023003a3c3c17c80051ded022600e80571bba3cdc03b8f6b1d9a1ab4368879501e20974766407780be3b3403b8361022a393c01f8157018a009400f40839e6e3b3412f925904b63d8c7b894c106c212840824057803a3b3404182f900ae3bdc79b838f035d020e7b5875f1ee23db4356923e80af3dac00e8ecd05f23bdc02b82f31e1d015e147805d005a053402b88f9035a096c1a9957880af521c48488ad0e2e015c04480830a5e151c06d40d791f6089412f8f7103623d8a01dc13f1e6d00cea878244803b00cc7148ecd0096365c6cc80d71bba00f416a8f0f0d02244447e889b003a3dac076825502923bdc072951f027e3dc424e8f370d5a3d8c14d803b1f19095614582a707150526a3f82912a963dc2076c7bd1ef5007606b8ddd00660b547878e290d0224544c282751ee2244444d8ecd1ef6528c714875f0096365c6cc8ef7061651fc1468f37029212a40be801d2345035e0198e291d9a0b5478780b70d02244448988fd118208947b880d704be3d8c0d88f6b0a0e03b206bc2d51e1e1a0448888fd044a3dc402e802d051e3bdc37080d704c61adc0cb8f7881af0a6479b828b206500ce7148ecd1c1a007c06b80331bba017402a81210162012c1778ef7051e51fc48488ad118245a408181ad041a092611f8e86806700cc3dd801f0096129c15f82ef02e20c4c77b81ef05e23d641a883768067007c7668f7100660a441de4033803e0bbc7668f711c1a00cc77b947f120a23ec92c41e7a5023a1a082c3c91c9d035e12a8e291c1a02c43af804b1ed6048c28383c71bba035c7b88f6d03ce3d8c02181051e6e0a6c9308ef7054e058e19d8ac0820b010c02582bb06760b4c58540d7878e37740258e291c1a3dac0918a030a0e095401980b104921d7c15f82ef1dee016c930828d020a3cdc45f88bd200e226445983d11ec613f426b8b010892035c19d8163007e393a1e8c4a102fa3dea1e3ce291ed6383409180b11ed60f1c14783bc878f38a493083bd85de3bda1cac2d71e1d0e2ea3f8ef686ef0e44790424386a60af41218e4e86eb0e3c7ac406d99360dd40368f7884c320ac320887521d60114361826086cf073c0074075908a41749bd95530c16) (ReplayFast.packedGroup 6 0x7dc00e400385a600ac0ed805d002e007c00180350086038402e802b002e076c00f80eb0006063408a90450772191c05c80350be2067c89087e7007e207c78984072caa08dc437403f805604540ed801f01d6000c822801700ba191c05c8035007e057c44790e0807f47a41f6888f0ee500d608a80eb2d3a41140c680e300ba191c04b822f2b4a13a4a68802d031e0d92016c05d00a100ae00b800303b6007c02e802b022a00d41bc8dad005a00e607083be806b03ac01f803501a200e201fc1db000a017416982c9059e191c2fa822f046a56940c091f50712045c812803100e2009403185210e1a0f7cb82803f000e39645c6403f86d2066c04c8c5319fe345c2f18166805b08bc1f6402b85a6005c0af805d005a1f4c3f88333053e26ec04c401783b6007c074805d002e091401581f501a2207c020402b83b6007c0018115059e01740748017048a03ac01a81a500560634b4e85f1033e1f9c01f8657103e3c4c05e9655028a077a01fc05d03b6007c0748017007d00ae0ed801f01d6000c01a87d3022a0b3c02e80e9002e09141bc87ef0fd20dcc90583c901c2185c16981db003e000c08a82cf00ba03a400b824502be038c267870b007e207c0bd8f13040a5414b5b9655023209ec72c84f3005500b60ed805d108a4a0c0fa40178006076c00f80eb00ba191c329802d01a200d42fa801709e240dc1e495a506f20dcc0dd81c5087218741c0805304a6065c052805680a7038c0cb8c82802f076c01680d105c2005c33980c9003b39bc21c401783b624dc00f80eb000600b4068803505a60174812801d28660de41b9843907a6005c16782530e06014c7e7805784220652029c1db003e03ac07480e10155005e30e81e301a21fbc81285f500ba0b4c0ed80050592194c0748017034a045caaa81df01860bfc1578e5904f205cc5c683b5076e001c2f18af318aa085c626401d83b6007c3238003003a13a4075802d01a200d4412805d0ca647fc04b9311022a090402980930396087a029c1db003e03ac001802d01a200d44128647022a044419180e123fe070a01cc03906fd00b60ed802d000a0174020402d83b6007c02e80e9047e071c016825720aa00e611e82a4805b000c0ed801f01c65adc07080e900ba08fc01694330bea07140e382d30592057c06682e706fe1fa401c80530e162e340ed801f01d6038c0868211107e094c17d94ad2caa088a029c5f5000a0b4c32986470ac23efc83a883f09d618942e5900f0f4610241aa801a80731f4c169800702b206d431a820311ca25b42cd859d0bc610ec8448368805b17d40e281c7037601740ed80050cb6194c07180e90c8e16248ff8097022a02e489082cf06120bb4143939504220cfa00ec75d2b4a577a00dcda91b4a1e4c6d3400383b6007c074801b0cb60014001854f126e00c40a9815500ba585c1e4801d1c06046c936401d82ae08fc0bb8f930741000e00e81550042163c00d8653049a076c00282d302ae10e400a801f01d2017432380e1289e00e411783bf0502373c0ed80e100360074323805d003e03a40aa815708720b4c00280210b1e194c1268039045e0054a27805305020efc1648153099e20cc03d85f30702027c7f3802d05fa015c79b87931af23b0c0018f0880af3cfc78a83911dd9014e02e86730ac201ec029402d877e0a0402a811f1e6e1e4c6bc8ec31c4e3c24778802d0dfd01566ed8dd50f26374a029c05d077e0a046eb40398ca6054c0aa858f002a08fca3c84090bea027c185878d0db2059200ec1db003600140aa81570872017401e80408007000c813401b82aa055c21c858f03b6007c07580e900ba191c26780390cae42d4115881f03ea2cec279862509d6006c122801d0fa6054c00a815f00ba02f4070802b00a60a24406950480a708443858fe305020faa015c05d026e023c04689bb1cbe267c749401d80ba09143e9865702a6163c00a80bd01c2029c00e8365013e05dc0bc803b0752003472c802b189d006e02e80e10035010e1d4800d0032329a00dc20d02aa00848f48407048e02fc004817702f20c0400d8f6c8073076c00f80e900ba038401c40418812099a01cc2d302a60054447803f0072023c01e944f06ba091c0e48075021900fe169871880730b4c00c8039007b069c17e93e2807321143e98153002a057ca27835d048e07244dd817900ea04345c340359426061a019c05d01c202b2018c54f09865394ad4830125c100a60db8a58803b00fc0e680a6800b1904022400180ba0004025834a800301740008f770052007470680051dee00047bb804b024604847b58e871bba00c416b82b101823c3c7b882ff00660a540e7928119360ad4240849d079a00547b18035007224ec80893890662542201ccc9b1ef200e42238e4f0b2201b40c540339eb200047bb80c11ee21b4c787805b0506241480c93892a120e3c79b81cf066100c600083c51eed00a61808e28803b00740028ef71e6e00047bb82ff06e9007600e8ddd1d0e00047bb82f51e1e001477b82d91d9a00c414786db0602065c7148f79005219fa018c01d1bba0b6476680051dee3dc46d58224803b3a1c0028ef700023ddc17f80e11eb249cc00e40299d9a090c16e401d871e3cda002c00105f63dda000c0011ed6001402580311c1a00cc00e81271bba3a1c02f82b505fa3cdc7ac82f90639)))) (q (q (ReplayFast.packedGroup 6 0x24015801b1b5a07d430d861510420384012801d018e0ee4009c245047e17d41698387070a07040e7835106aa0054aae803106161d7c05d970b0db21b9423a8ff7002500c6169831106020474b0b83ac804b076c6d6802504fa196c02e83bf070e06241d0402585a600c200dc0e105a600dc02e83bf00ba00ac44780090006076c00f801b205e59bc117902529b9006e08a8035002e01741aa802b111e17d43f487ef0c2e076c00f80e9107e002407580e30c8e044400d861d0c4207f400a955d004a1d7c3d196310bba1b94134878504360d1c009c04700250096b2a830b04460494a3c401b8c8e076c00f80eb005620fc0888037006a0db43f486170012005c00180e302ba006c17d94ad2caa09a200dc05d003e03a444780eb02220574167931906aa0c44071803900360c0401281cf008100961a686d900dd006e2fa830b004a019c0ec8673003500e600f85cd2c6250c42798f6c806f01740158035111e1fbc30b81db003e03a441f8009002e000c071811506fa00dc2e385db0b9a1b9c01c838903ba4bfc59d824d28e20ae4371830a8073005c001803506fa00dc02e87e903b6007c07486e706a250c400a922f007500de001803506fa045402e802b111e1fa43f7861703b6007c07483110012005c07580e3006e09940c981ab0ce219cc1a8961d05020ebc0f98fb1049a0c0415c8055070201ea01bc003006a0df402e802b111e185c0ed801f002e00dc08a87e90fde20fc07580e900ba191c338823f022207741a8961d02b605c42ee824d08ee0ae201bc00300ba00ac44781db003e03a48128e770e160a7472c83ab07a900d6015801700060174447865b07725a6c13983a08057076c00b8003099e3c4441988451caa000476986b3204e00dc4d788fd04c60d4cb4d96c28013076c004802b003e21147df80031e5a4bec26782ff10663c447be80350002409c4d590110d0204e201ac8331dae3b8418d89ab20221a0417e8e1e8057038400481db003e000c01a82d300ba04ac07580e301d20bf417f82f72c2e046425892e9005602ac2e2824706ce474201ac1db001204ac115801f01d6038c074805d05a6038417e82f7062212c40158333000e0ccc55683b117ca0f3c334402b844250840d48265245e39c40ca40098056101c01582d3006200e411780350056076c00f80e90006005c1698009006200e41178671043a185c02e811506fa0e1c41f80e105fe0bdca79961d2caa0054134922f272a00ee108829c8073000c00481db003e03a400b82d3005600c40668647007a53cc1ef805d073600d481795a500e2148401c832105d6104a01ccaf3025a231485c819b2122345a01ac05d007100c602e888e805701740ed801700120b4c00f80e3005600c440f886506b207d417e864725d23d9423d81fd004209a2018c88f0a9e0bf417f9620805701740ed801700120b4c00f80e90056102402e81b505fe0f7c07480cd03b621d440f80fb235600c401a8aef219e2c4201ac3df1ff603fc67c8cc1268633ea018c05d185500ae00f80cd000e2dec188800707be01740158aad03e2001c5f28535014500ae1598ba90a6a03fc079957c80130b4c00b800303b6007c02e8009005600c4a63402b83b601740158031800a1022015c05d111e207c0fa80972d364faa004c05d012e000c0048017007a0d249f540098cb2083416980170006076c00f80e900ba0bf410c802b10ea207c4328043048e07d4b4d80cb00120d6c04684f3049500ae169801700060174447822f012e00ac447822f03125a6c139401783b6007c00b803100760b4c01a403b81a21fc441282e101d603a40ed805d0fa20f4c09783d90c3a18840fb8345003a036497c80c8806b00c40ed801f01d20174029801701a200d41b682e10006017401d91c90356223a01dc0d1002e1fc40ed801f01d600d41a18257059e036497c8647104a0444018861705c20174a63801d0ce213e416482ff0c3200ec7b640358062034400b87ef0fe2000c3188617104a0b840ed801f01d20174323837d0872187431081f7068a531c00e85f5076607040e784f905fe0b2497d965505ee0e04111905d032a2a3c0c182588063005c17080d100ba00d41b6803105a605ec4474031802e034401a836d087207dc0f183d30fe20d4c0ed801f01d601742678833000a409497c82ff0192148401f803900620f7c1cd801f01d203341d98056807f3a54731803f0581015e02e82d305924094094800708260ab45c68315126601fc6a8403581a2005c3f8800303b6007c07584cf106604541be8343059e0df473b8e5d06a6017401f82c1006a0a2c146828103ae036403192f91cd500fe48088a10002409c739403584b6580c01b8e30802f000c00b802d805a00d200bc057002e209408a81db003e03ac00a833501a21f2c323858f03f2469c1ec82e1000603a402e947509e618942758e97007e074c0c2913f0ff612bc34381a110c603ba01fc0570c8e000c0ed801f002e07e4412858f01d20174a3a862509d63a5c27983d905fa04540758015066a03443e583c302c20e9c0b783110ff6038417f86bd02da00fa02bc825002e04540ed801f01d6005419a80d1000603a402e8d19006a014e0b0823e807f09fc1664035a5da0e9a015c0e10781007633994c6802f0344001805d289603841dc8273012d000e00b800301a2) (q (ReplayFast.packedGroup 6 0x1e429197ad022633fa026c05d0a42149c2a08539008f33fc5799535007500f602e80170016004400382d30592011c029803d1855011e02e82c90a422bcc02485470083130c986803a807b01740038d170aa620f467f403980ba002c0088007007233dc16982c91112006a01cc05d0022001c0058357060e00ae02e84cf0a42005c008800712aa2bcc03c85291f8a33fa00dc05d0a4218fc0038fbf0cea00ec2e285470a5a2bcc91c8cfe802f0b4c02e875f0022001c0058d170592005c67b804b15e600ac1ab801b1aed00ae02e80070ebe345c0b0801f91be30aa00bc05d0ebe005c32d800b059207bc00880071a2e0bfc02580e1061e2bcc0108059100e007c1ab888925463efc4f5803b1386151c5b1401f80060dc4068401780ba002c00880070666223c0258016801701740088007005220ac1728c2b0016343400f80390ebe1e2c67f8215005500e602e882b080607bc1ec81f9061e21c4a7582c505a6381200fc05d0022001c0058d0d1056100c0f783d90c420b946158cf700962bcc6a080f901fe0b4c2068cfe801701749ab82c90022001c0058cf710560b94615840303de0f64310802904c20d5c226801f0057012c579401f80ba0794003854101a6355c67f96510f16175c0ce95710a3d002e02e935705920044003882b05ca30ac0258af3003e002c0709025004200ec385819d0a8e01fc37982e91d32153c67f401f80ba00ac008800710560b94615804b15e64d5c20181ef07b207e418794eb2c9259443af8cff00925b3406680e105c6007a015c05d0022001c014804b15e609841ab863b26ae0b2441582e518561e24394827105a20b6c405832b2ca21d7c67f804903fd004602e8bc300222dec0f7802b17fa20ac7aa402b80ba2f0c0088b7b07ce42bc8734015a8ba2f7411c85f523b219dc01d855d23ce2f92008c05d0802001c0088bef02c20b945fd882b0c5a2ff400a802b0296162c6b980f917ca14cc38082d307ad00ae003802b17dd0056008800717de16f40154011a23a001c594840105ca0c3c415833700722ff2000c05d008a2f0c02e8041008a345402e804703d60b4c0228055007618ec00081590b0200541648b5702d600f43e9819115e6144467f83bb0c9a14b431f85691c9a00444ea89df055623a44b884b704124d4c0de401180ba205c41d872900220c34809804d077e442201ecc5d2495005602e803b00aa0b4c00081590bc6011cb58822f008a0b24654801503aa008200ac05d00520202000c05d00aa18f400081a3045e545c01491e88003017402b8015008a000457989dd19ed000602e8015008a33dc02a823300ae005431e85ed05a601043988001094657843a9869d0079015e02e803385a60b2200ac05d05a60b2402e801500aa01148b98af300ae00ec2a3863d0bda101c01986731b6e018484b85db256a089a02dc54f00ca376a02bc05d00aa01148b9837b15e5005602e8055008a00ec105823315e60dbc02a8057099e011c1e1805d041608cc80085210c7a17b42c8832f1bbe0a2c15d82b100c2425ca868ed3101602a47cd899f28a60054a7983c91ecd015e02a820b04664004169803f0af100f602a820b0082012c01e405580ba0114199404180ba0154419804106650156b3c80050d8621d408a802680a7255402e8332808f0174023403f823600fa022c05d008201142038053008f011c0cd405380ba20cc1f080519ebe0b4c4484045800e01140f68be4808b0174022803b008e066c00382d3155a00a4203805107c202447af8b290ce619b403993e323d205f400495cb04023d5a028c007155a00ec29783e12409011e41582e4808b01740228955033501166b4805d000e2ca4020851117ca00ec1f083a5082a21e4164852d240a15a40988bdc80830174003804500522fec0208bee808b0174003803b008a066c5fd81f71bde017432d8405008e0b24786898912ba150c0fb882b0cae2f9423480510c8e014c31284b70a12436c285405380ba173c2e682290ffe21ba028c05d17ca011c164882b0cae2f74087848b26222f9a023d0b51b722f743af877b049d01160038bfb00ba00ec90082c91ada3c32021c0e100410106b3c864110ea0e4c022403f904637bc3c58de8807b01742f6875d0f7a2224889814f23d100ee02e836880730fa41d28199013900de1698888806b01744c48035059215c40038bef0052567c7ce866306ae026431581fb17b900d60038bef00630174a168bdd0cce3e7433185310132189c05a8be4805b18e44a9402b800e09b459483a5073d00963b28fdd13ce27a47ef9135033216042f281bd03664e84967402180ba0a7200dc0f71381005e02e84b080270b9408d861f143d002602e83a906924342001c05d03b6007c0018017001200ac0098875103e07d400d94c700420174021969b00a209ca010c05d0052007640f81f50fd21fbc10280ce8037076c00f8003002e0024015801310ea207c0fa801b0fde0174016858f0042007432b80e3004a0df497f824d046e583c134402d80ba53cc012c36d1c2a066a00ed3e329e60db470a831f00322ec200dc0030059004e004801703b6007c075805d022a004c0c980408027000c00d81db01c207d441086150c3636b40158009002e007c07180e900ba191c0128245003a196c0638013064a191c02e81db003e03a40718003002e) (ReplayFast.packedGroup 6 0x67499588ef20f24ea42c98010801b05d47fc816b2cfa0262002d679000a21d4361826a800f002c0048007001a005400b8b7b0c26101c11993bc801b0174003800303360024006800f06ae0b4c1648aad00260d7c29a800b16523e1c5bd84070731005e003800b001200545bd96a70089005602e8007001a2ca40018f870335003e02e8007001a2ca400580090006066c01486412cf2001443a86c3004e06641d28b7b11ea43cc01d88f1226a45f40b48aad062e0082006c05d00660174006835f001e0d5c009c05d0006066c003800b007e2dec1f181f10f160024a6b841101f224bca7f90a1274e0042007c05d001600341af878b001200a4002887502a1003602e800b0012000c0cd8029001a08bc0d18045080e53bc8f4902504fa0d5c71b801103c605fc21185810131003602e80070006066c5bd81f107c6012cad58aac8017017400480030336002c32082d305920034007800717fa0f9400980151651004e02e80030336003c0038bfd103a003416982c90012002c320801306be40f44f6907b21e62decb5380de8027017400780030336001c5fe800d0012144418c400f80ba003416982c90012002c320865b0006066c5e18d1703d60164327881d001e2d5c009835f0a2230ac1f88fb72a2a23bc47b85b513de5ddc3af85530046004425b802c8027017440e813b028630aa007c05d0c82517411c91ff00220e34ad280990aba16040f4835e801b0174001819b001a001c68b800f264a30aa007c05d0006066c004865b05a60b240068059000e345c40e8af303d6002c84889e713d241e489a800f16ae066400991a922aa004401d85f30ac24db41af80252bc60262009c05d02be05acaf78098801f0174001819b05a600340038d17212227ac46489e91296279c004865b0592016440e8af303d6002c32080290bea08bcad291ff01360264010800f00224c4c1af87fd0a9a00ea007d0250a9e00ec1af85e3015d00365fe805d1786000c634819a8017017401b805d001e0044005800d06ae2f0c31d8003033607ac40b80091b36004c164833d0cfa33fc57990ff01a636ca009c05d03d6108c9d38cff13be144447493a915e5003e02e800b0006066c0068bc31a2e0d5c40b800905a63efc1b18599059200ec5ab8af3003601f402d834e80170174001800d1786345c1ab8009033630ac1f882d305922224005801100363dbc2a7856919fe084c579400b80ba366c001819b178607ac004842313ba003c0058cfe801f0174001819b07e20024b3f8109013100360038003011601744f79185000e000c0cd85f917f9002602e80030336002400b800d00ba001c5fe83e106ae31bc009400d80ba005c001819b000e0f840068b7b0012101c028400d80ba00241ab80030336005c007801300ba083c1f181f1102e18b41ce83a312f24b7c006809911de06048c990a1079620e419b87d32365005e02e800f0006066c0048357102e004c3168bc3066630ac0da801725be428c76e90cf11de3fe465487d3013241e485089892372081c41d94fb0c861364008401780ba000c19982c2801f0174009800906ae000c0cd800f066630ac5ab82c301cd003e02e800906ae004c001819b000e4a3c594400980ba004c00182d30012001c00c8c2b001e2d5c1619160801f017400380030336006461582c9268201740038029181209bc7ce8f0d15e6004404c927f0075002602e82d30592004c001819b00522f0c00f800f111e005c5bd803f080e2f94298802b04de3e743338011013209b482f801d02f20022015c05d132a46145e180031ace066a00bc05d17860b24001819b03e20f8c920805d1786000c0cd83e304de3e7400880992846112c5f28285254e2ab2007c05d003e2f0c16982c90026000c0cd800f16f6005c5fe8fff267e16c4a3b865d155a2624018401780ba000c0cd822b00224d04137400f80ba007c1698029001e08ac01f90ed004e0b1c9bd8ee92a56051c118400f80ba007c00b8bc305a60b24009800317fa003c01591ff011602644f690b90bc2441c01a937f029500ae02e80130006066c1368464801f01745e1819b17fa0f941648013001a042c0f0800f155a0284594401780ba004c314862b0132004400b910c803f01745e182d30592004c001819b0076150c00f888f17fa3ffc5bd802b0c5218ac04c801103b6211400bc7f1002d00ae02e800303360b2401d854317862074017401f80ba00ec2f385431786000c0cd804516f607c41f192410ccd005e009800300325a6c9ee8f2680270174154401180ba0c9a005cb572cbe2bca001c2d300ba0044003804b15e6000c67b80d3059200ac0058d17002633fcb8187651a2a5b340b08c2a8027005c00f84010025007e02e8011000e002c68b804b15e6000c1cb8cf68007017401c80170016004400380290c7e07bc00f8cff068201a426185cb1112000c41281db009e09da00fc05d0022001c00582c91a2e1d9400f805d05920044003800b1a2e00e420085c302c20b945ab888910223efc09e403980ba0044003833318563434015800b01fa345a015c05d002e004400385210056343401c8cf7007a2bcc2998545008233fa01ec05d0022001c00b802b1a1a00e467b855319fe14c4019403980ba1484292853f0a6e011a015c05d0a42005c0088007007200f467b802b009a0b248eb887f0076))) (q (ReplayFast.packedGroup 3 0x3471a401580ba002c004800f10f20b240028357000e2f0c0258af313ba0044106800303361e2ca1194e529fe00ec11f80f92a9a004e4798ff9119200540808020801f0174003804b15e6000c0cd8bc303d6002c004800f1856004c1af878b00d20b7c008401380ba001c5e1804b15e6003c615800300125eac07f801105a63efc164803b002623140808042802b0174470921102be2754b3e924b00d65c6a009c05d058603ca007c05d000e2f0c002835700962bcc001819b03d6002c0048001007e3efc1af80110a5212e42b582d30899001602e800700962bcc001819b178607ac0058009005200141ef84071856) (q (ReplayFast.packedGroup 2 0x2d5c04391de801b01740058009001e21e41648007178600141ab863b0006066c40b804b15e607ac106865113ba004431f801506be012407f800d16ae0b0c96f80f324b6004c47089d52cfa00ec9c0883b0132158406687292b9e10d2006c05d000e012c579801506be03fc5e1800506ae18ec00480030336) (ReplayFast.packedGroup 1 0x2e800b000e0034615803f06be19340008009001e21e41648bc3000a0d5c31d80030336205c0258af303d62774008863f204a15841c1822f0132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36364 : (runProg 6 (evenMask 217) (s36364,get4 s36364 0) p36364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6319 := (m.poolC false [17, 30] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h78 h87 h88 h91 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2999,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4038 u60 60) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u87 Z1612 87),Z5198,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2308 45),(R Z6928 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z161,Z3305,Z161,Z161⟩,⟨(R u27 Z956 27),(R (R Z4724 u60 60) u124 124),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1837,(R (R (R Z5485 u22 22) u60 60) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2491 49),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z318,Z3496,Z318,Z318⟩,⟨(R u88 (R u87 Z1184 87) 88),Z4876,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z1994,Z5773,Z1994,Z1994⟩,⟨Z2673,Z7558,Z2673,Z2673⟩⟩,⟨⟨Z501,Z3737,Z501,Z501⟩,⟨(R Z1356 u94 94),(R Z5078 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6314 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2827,(R Z7807 u64 64),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3137 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z772,Z4232,Z772,Z772⟩,⟨Z1661,Z5266,Z1661,Z1661⟩,⟨(R u109 Z2326 109),(R (R Z7128 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z185,Z3328,Z185,Z185⟩,⟨(R u88 Z1016 88),(R Z4758 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1879,(R Z5508 u22 22),Z1879,Z1879⟩,⟨(R u113 Z2519 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z354,Z3575,Z354,Z354⟩,⟨(R u88 Z1238 88),(R Z4913 u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2049,(R (R Z5799 u60 60) u124 124),Z2049,Z2049⟩,⟨(R u113 Z2718 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3793,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1416 27),(R Z5117 u78 78),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2202,(R (R (R Z6600 u30 30) u64 64) u94 94),Z2202,Z2202⟩,(R u88 Z2870 88)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3195,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z825 u78 78),Z4466,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1744,(R (R Z5311 u60 60) u124 124),Z1744,Z1744⟩,⟨(R u109 Z2358 109),(R (R Z7239 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3388,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1035,Z4792,Z1035,Z1035⟩,⟨Z1913,Z5710,Z1913,Z1913⟩,⟨(R u113 Z2552 113),Z7448,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3637,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1279,(R Z4961 u22 22),Z1279,Z1279⟩,⟨Z2065,Z5841,Z2065,Z2065⟩,⟨Z2771,(R Z7747 u64 64),Z2771,Z2771⟩⟩,⟨⟨Z597,Z3827,Z597,Z597⟩,⟨(R Z1465 u124 124),(R Z5153 u78 78),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u43 Z2225 43),Z6790,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2893⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3242,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z907,(R (R Z4610 u60 60) u124 124),Z907,Z907⟩,⟨Z1780,(R (R Z5412 u60 60) u124 124),Z1780,Z1780⟩,⟨(R Z2457 u16 16),(R Z7302 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z277,Z3451,Z277,Z277⟩,⟨Z1127,Z4852,Z1127,Z1127⟩,⟨Z1966,(R (R Z5751 u60 60) u124 124),Z1966,Z1966⟩,⟨(R u113 Z2605 113),(R Z7485 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z460,Z3683,Z460,Z460⟩,⟨Z1321,(R (R Z5039 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2086,(R (R Z5870 u60 60) u124 124),Z2086,Z2086⟩,⟨Z2789,(R (R Z7776 u30 30) u94 94),Z2789,Z2789⟩⟩,⟨⟨Z617,Z3879,Z617,Z617⟩,⟨(R u27 Z1573 27),(R Z5173 u78 78),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u43 Z2243 43),Z6858,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u43 (R u27 Z3019 27) 43),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z696 u30 30),(R (R Z4109 u60 60) u124 124),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1621 u91 91),(R Z5216 u22 22),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u45 Z2312 45),Z6995,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z165,(R Z3312 u124 124),Z165,Z165⟩,⟨(R Z986 u91 91),(R (R Z4728 u60 60) u124 124),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1856,(R (R (R Z5491 u22 22) u60 60) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2507 113),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z328,Z3505,Z328,Z328⟩,⟨(R u87 Z1193 87),Z4884,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2017,Z5778,Z2017,Z2017⟩,⟨(R Z2678 u124 124),Z7594,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z508 u78 78),Z3758,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1361 27),(R Z5083 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6448 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2831 87),(R Z7847 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3145 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z776,(R (R Z4244 u60 60) u124 124),Z776,Z776⟩,⟨(R u88 Z1671 88),Z5273,(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u45 Z2330 45),(R (R Z7141 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z189,Z3352,Z189,Z189⟩,⟨(R u88 Z1022 88),(R Z4763 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1883,(R (R Z5614 u60 60) u124 124),Z1883,Z1883⟩,⟨(R u49 Z2524 49),Z7405,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3595,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1242 88),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2053,(R (R Z5814 u60 60) u124 124),Z2053,Z2053⟩,⟨Z2734,Z7706,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z556 107),Z3800,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1424,(R Z5141 u78 78),Z1424,Z1424⟩,⟨Z2206,Z6618,Z2206,Z2206⟩,(R u88 Z2875 88)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3208 u94 94),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4544 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,Z5371,Z1756,Z1756⟩,⟨(R Z2381 u78 78),(R Z7256 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z239 65),Z3395,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4802 u22 22),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u109 Z1930 109),Z5716,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2556 113),(R (R Z7454 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3653,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1301 u91 91),Z4986,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2069,(R (R Z5850 u60 60) u124 124),Z2069,Z2069⟩,⟨Z2776,Z7759,Z2776,Z2776⟩⟩,⟨⟨Z604,Z3833,Z604,Z604⟩,⟨(R Z1488 u30 30),(R Z5157 u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2230 107),Z6803,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3258,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z924,(R (R Z4640 u60 60) u124 124),Z924,Z924⟩,⟨(R u43 Z1789 43),(R Z5437 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2475,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2475,Z2475⟩⟩,⟨⟨Z289,Z3456,Z289,Z289⟩,⟨(R u88 Z1137 88),Z4859,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1973,Z5755,Z1973,Z1973⟩,⟨(R u113 Z2617 113),Z7516,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,Z3707,Z471,Z471⟩,⟨(R Z1330 u30 30),(R (R Z5054 u60 60) u124 124),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2090,Z6073,Z2090,Z2090⟩,⟨Z2804,(R (R Z7782 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u45 Z627 45),Z3883,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u27 Z1579 27),(R Z5181 u78 78),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u43 Z2249 43),Z6875,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3105,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z747 u16 16),(R Z4126 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5220 u22 22),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2316 109),Z7023,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z174,(R Z3316 u124 124),Z174,Z174⟩,⟨Z993,Z4738,Z993,Z993⟩,⟨Z1863,(R (R (R Z5496 u22 22) u60 60) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2511 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z335,Z3521,Z335,Z335⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z4891 u60 60) u124 124),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2022,(R (R Z5783 u60 60) u124 124),Z2022,Z2022⟩,⟨(R u49 Z2687 49),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z512,Z3762,Z512,Z512⟩,⟨(R u27 Z1371 27),(R (R Z5094 u22 22) u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2155,(R (R Z6573 u30 30) u94 94),Z2155,Z2155⟩,Z2841⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3153,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,(R Z4318 u22 22),Z811,Z811⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5282 u60 60) u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2334 45),(R Z7184 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3372,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1027 88),(R Z4769 u22 22),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1887,(R (R Z5635 u60 60) u124 124),Z1887,Z1887⟩,⟨(R u49 Z2528 49),Z7434,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3616,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1246 88),Z4928,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2057,(R (R Z5820 u60 60) u124 124),Z2057,Z2057⟩,⟨Z2748,(R (R Z7734 u30 30) u94 94),Z2748,Z2748⟩⟩,⟨⟨(R Z586 u16 16),Z3816,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1451,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1451,Z1451⟩,⟨(R u43 Z2214 43),(R Z6730 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u88 Z2879 88)⟩⟩,⟨⟨⟨Z87,(R Z3232 u64 64),Z87,Z87⟩,⟨(R u113 (R u65 Z866 65) 113),Z4566,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,Z5378,Z1772,Z1772⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7262 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z258,Z3415,Z258,Z258⟩,⟨(R u87 Z1072 87),(R Z4808 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1946,Z5730,Z1946,Z1946⟩,⟨(R u49 Z2576 49),(R (R Z7459 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3668,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1306 u91 91),(R (R Z5009 u60 60) u124 124),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2078,Z5859,Z2078,Z2078⟩,⟨Z2780,(R Z7765 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z609,Z3866,Z609,Z609⟩,⟨Z1492,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1492,Z1492⟩,⟨(R u107 Z2235 107),Z6843,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2942⟩⟩,⟨⟨⟨Z141,Z3263,Z141,Z141⟩,⟨Z929,(R (R Z4697 u60 60) u124 124),Z929,Z929⟩,⟨(R u43 Z1802 43),(R Z5459 u22 22),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2480,(R (R Z7319 u16 16) u64 64),Z2480,Z2480⟩⟩,⟨⟨Z296,Z3463,Z296,Z296⟩,⟨(R u88 (R u87 Z1176 87) 88),Z4864,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z1982,Z5761,Z1982,Z1982⟩,⟨Z2640,Z7528,Z2640,Z2640⟩⟩,⟨⟨Z478,Z3713,Z478,Z478⟩,⟨Z1342,(R Z5063 u78 78),Z1342,Z1342⟩,⟨Z2094,(R (R Z6198 u30 30) u94 94),Z2094,Z2094⟩,⟨(R Z2811 u23 23),(R (R Z7787 u30 30) u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z3962 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1588,(R Z5185 u78 78),Z1588,Z1588⟩,⟨(R u107 Z2272 107),Z6902,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u45 Z3117 45),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z753,(R Z4167 u78 78),Z753,Z753⟩,⟨Z1657,Z5245,Z1657,Z1657⟩,⟨(R u109 Z2322 109),(R Z7063 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z180,Z3321,Z180,Z180⟩,⟨Z1003,(R Z4751 u78 78),Z1003,Z1003⟩,⟨Z1873,(R Z5504 u22 22),Z1873,Z1873⟩,⟨(R u113 Z2515 113),(R Z7383 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3566,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R (R Z4901 u60 60) u124 124),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2044,Z5789,Z2044,Z2044⟩,⟨(R u49 Z2700 49),(R Z7696 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z3767,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1385 27),(R (R Z5098 u22 22) u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨Z2177,(R (R Z6588 u30 30) u94 94),Z2177,Z2177⟩,(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3181 u30 30) u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z821,(R (R (R Z4359 u22 22) u60 60) u124 124),Z821,Z821⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5302,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2338 45),(R (R Z7193 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3380,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1031,Z4786,Z1031,Z1031⟩,⟨(R u45 Z1892 45),(R (R Z5647 u60 60) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2532 49),Z7442,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u88 Z387 88),Z3620,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u27 Z1255 27),(R (R Z4949 u60 60) u124 124),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2061,(R (R Z5835 u60 60) u124 124),Z2061,Z2061⟩,⟨Z2763,(R (R Z7738 u30 30) u94 94),Z2763,Z2763⟩⟩,⟨⟨(R Z591 u16 16),Z3821,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5149 u78 78),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u43 Z2221 43),(R Z6776 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u88 Z2884 88)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3237,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,(R (R Z4578 u60 60) u124 124),Z883,Z883⟩,⟨Z1776,Z5384,Z1776,Z1776⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7293 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z270 u22 22),Z3433,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1093,(R Z4812 u22 22),Z1093,Z1093⟩,⟨Z1959,(R (R Z5744 u60 60) u124 124),Z1959,Z1959⟩,⟨(R u49 Z2591 49),Z7474,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3675,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1311,Z5023,Z1311,Z1311⟩,⟨Z2082,(R (R Z5863 u60 60) u124 124),Z2082,Z2082⟩,⟨Z2784,(R (R Z7772 u30 30) u94 94),Z2784,Z2784⟩⟩,⟨⟨Z613,Z3875,Z613,Z613⟩,⟨(R Z1516 u94 94),(R Z5167 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2239 107),(R (R Z6848 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2956⟩⟩,⟨⟨⟨Z152,Z3298,Z152,Z152⟩,⟨Z933,(R (R Z4710 u60 60) u124 124),Z933,Z933⟩,⟨(R u107 Z1819 107),(R Z5476 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2484,(R Z7354 u16 16),Z2484,Z2484⟩⟩,⟨⟨Z300,Z3488,Z300,Z300⟩,⟨(R u88 (R u87 Z1180 87) 88),Z4869,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1990,Z5768,Z1990,Z1990⟩,⟨Z2651,(R (R (R Z7538 u30 30) u64 64) u94 94),Z2651,Z2651⟩⟩,⟨⟨Z489,Z3722,Z489,Z489⟩,⟨Z1349,(R Z5069 u78 78),Z1349,Z1349⟩,⟨Z2098,(R (R (R Z6260 u16 16) u30 30) u94 94),Z2098,Z2098⟩,⟨Z2818,(R (R Z7792 u30 30) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u109 Z663 109),Z4006,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1602,(R Z5189 u78 78),Z1602,Z1602⟩,⟨(R u45 Z2299 45),(R Z6922 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z2995 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u43 Z3011 43),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z693 u16 16),(R (R Z4039 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u87 Z1613 87),Z5199,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2309 45),(R (R Z6931 u16 16) u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z162,Z3306,Z162,Z162⟩,⟨(R Z959 u23 23),(R (R Z4725 u60 60) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1849,(R Z5486 u22 22),Z1849,Z1849⟩,⟨(R u49 Z2495 49),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3498,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1186 87),Z4878,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1995,Z5775,Z1995,Z1995⟩,⟨(R Z2675 u124 124),Z7591,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z505,Z3739,Z505,Z505⟩,⟨Z1357,(R Z5079 u78 78),Z1357,Z1357⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6319,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u87 Z2828 87),(R Z7826 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3139 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z773,(R (R Z4241 u60 60) u124 124),Z773,Z773⟩,⟨(R u88 Z1668 88),Z5267,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u109 Z2327 109),Z7131,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z186,Z3339,Z186,Z186⟩,⟨Z1018,(R Z4759 u78 78),Z1018,Z1018⟩,⟨Z1880,(R (R Z5605 u60 60) u124 124),Z1880,Z1880⟩,⟨(R u113 Z2521 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z357,Z3579,Z357,Z357⟩,⟨(R u88 Z1239 88),(R Z4914 u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2050,(R (R Z5804 u60 60) u124 124),Z2050,Z2050⟩,⟨(R u113 Z2719 113),(R (R Z7702 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3794,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1418 27),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨Z2203,Z6605,Z2203,Z2203⟩,Z2871⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3205,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z826 u78 78),(R (R Z4541 u60 60) u124 124),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1753,(R (R (R Z5324 u22 22) u60 60) u124 124),Z1753,Z1753⟩,⟨(R u109 Z2360 109),Z7246,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3390,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1039,Z4793,Z1039,Z1039⟩,⟨(R u109 Z1918 109),Z5712,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2553 113),Z7450,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u88 Z395 88),Z3639,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1286,(R Z4962 u22 22),Z1286,Z1286⟩,⟨Z2066,Z5842,Z2066,Z2066⟩,⟨Z2772,Z7754,Z2772,Z2772⟩⟩,⟨⟨Z599,Z3829,Z599,Z599⟩,⟨Z1466,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1466,Z1466⟩,⟨(R u107 Z2227 107),(R Z6792 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3244,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z908 u22 22),(R (R Z4611 u60 60) u124 124),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1781,(R (R Z5415 u60 60) u124 124),Z1781,Z1781⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7304 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z283,Z3452,Z283,Z283⟩,⟨Z1128,Z4855,Z1128,Z1128⟩,⟨Z1967,Z5752,Z1967,Z1967⟩,⟨(R u113 Z2612 113),(R Z7488 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z466,Z3684,Z466,Z466⟩,⟨Z1322,(R (R Z5044 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2087,(R (R Z5872 u60 60) u124 124),Z2087,Z2087⟩,⟨Z2793,(R (R Z7778 u30 30) u94 94),Z2793,Z2793⟩⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,⟨Z1575,(R Z5174 u78 78),Z1575,Z1575⟩,⟨(R u43 Z2244 43),(R Z6862 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z3037 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4110 u60 60) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1625,(R Z5217 u22 22),Z1625,Z1625⟩,⟨(R u109 Z2313 109),Z6996,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z166,(R Z3313 u124 124),Z166,Z166⟩,⟨Z989,Z4732,Z989,Z989⟩,⟨Z1858,(R Z5492 u22 22),Z1858,Z1858⟩,⟨(R u113 Z2508 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3506,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1200 87),Z4885,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2018,Z5779,Z2018,Z2018⟩,⟨(R Z2679 u124 124),(R (R Z7598 u30 30) u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z509,Z3759,Z509,Z509⟩,⟨(R u27 Z1362 27),(R Z5084 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6498 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u87 Z2833 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 Z3147 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z808,Z4274,Z808,Z808⟩,⟨(R Z1674 u94 94),(R (R Z5274 u60 60) u124 124),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u45 Z2331 45),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z190,Z3353,Z190,Z190⟩,⟨Z1023,(R Z4764 u78 78),Z1023,Z1023⟩,⟨Z1884,(R (R Z5622 u60 60) u124 124),Z1884,Z1884⟩,⟨(R u49 Z2525 49),Z7406,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3613,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1243 88),(R Z4919 u78 78),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2054,(R (R Z5815 u60 60) u124 124),Z2054,Z2054⟩,⟨Z2736,Z7718,Z2736,Z2736⟩⟩,⟨⟨(R Z559 u91 91),Z3810,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1425,(R Z5142 u78 78),Z1425,Z1425⟩,⟨(R u43 Z2210 43),(R Z6715 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u88 Z2876 88)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3209 u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4554,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,Z5373,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7258 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z244,Z3397,Z244,Z244⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4804 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z1931 109),(R (R Z5722 u60 60) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2557 113),(R (R Z7455 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u88 Z399 88),Z3654,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R Z1302 u91 91),(R (R Z4988 u60 60) u124 124),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2072,(R (R Z5851 u60 60) u124 124),Z2072,Z2072⟩,⟨Z2777,Z7760,Z2777,Z2777⟩⟩,⟨⟨Z605,Z3842,Z605,Z605⟩,⟨(R Z1489 u30 30),(R Z5158 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2232 107),(R (R Z6809 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3260,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z926,(R (R Z4664 u60 60) u124 124),Z926,Z926⟩,⟨(R u43 Z1792 43),(R Z5438 u22 22),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2476,(R Z7313 u16 16),Z2476,Z2476⟩⟩,⟨⟨Z292,Z3458,Z292,Z292⟩,⟨Z1140,Z4860,Z1140,Z1140⟩,⟨Z1976,Z5756,Z1976,Z1976⟩,⟨Z2626,(R (R Z7522 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z472,Z3708,Z472,Z472⟩,⟨Z1335,(R (R Z5055 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2091,Z6077,Z2091,Z2091⟩,⟨Z2808,(R (R Z7783 u30 30) u94 94),Z2808,Z2808⟩⟩,⟨⟨(R u45 Z628 45),Z3884,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1582,(R Z5182 u78 78),Z1582,Z1582⟩,⟨(R u43 Z2251 43),(R Z6877 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z3108 45),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),(R (R Z4132 u22 22) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5221 u22 22),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2317 109),(R Z7033 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z175,Z3317,Z175,Z175⟩,⟨Z997,Z4741,Z997,Z997⟩,⟨Z1867,(R (R (R Z5500 u22 22) u60 60) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2512 113),(R Z7377 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3524,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R (R Z4895 u60 60) u124 124),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2032,Z5785,Z2032,Z2032⟩,⟨(R u49 Z2688 49),(R (R Z7688 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z516 43),Z3763,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u27 Z1372 27),(R (R Z5095 u22 22) u78 78),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2171,(R (R Z6577 u30 30) u94 94),Z2171,Z2171⟩,Z2843⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3158,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z812,(R Z4326 u22 22),Z812,Z812⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5289 u60 60) u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2335 45),(R Z7185 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3373,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1028 88),Z4774,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1888,(R (R Z5640 u60 60) u124 124),Z1888,Z1888⟩,⟨(R u49 Z2529 49),(R (R Z7435 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z384,Z3617,Z384,Z384⟩,⟨(R u88 Z1247 88),(R (R Z4934 u60 60) u124 124),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2058,(R (R Z5825 u60 60) u124 124),Z2058,Z2058⟩,⟨(R Z2757 u22 22),(R (R Z7735 u30 30) u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z587 u16 16),Z3817,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1453,(R Z5146 u78 78),Z1453,Z1453⟩,⟨(R u43 Z2216 43),(R Z6732 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u88 Z2881 88)⟩⟩,⟨⟨⟨Z88,(R Z3234 u64 64),Z88,Z88⟩,⟨(R u113 (R u65 Z872 65) 113),Z4568,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1773,(R (R Z5379 u60 60) u124 124),Z1773,Z1773⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7263 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z262,Z3417,Z262,Z262⟩,⟨Z1076,(R Z4809 u22 22),Z1076,Z1076⟩,⟨Z1953,(R (R Z5735 u60 60) u124 124),Z1953,Z1953⟩,⟨(R u49 Z2579 49),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3670,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z5010,Z1307,Z1307⟩,⟨Z2079,(R (R Z5860 u60 60) u124 124),Z2079,Z2079⟩,⟨Z2781,(R Z7768 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z610,Z3868,Z610,Z610⟩,⟨(R Z1513 u94 94),(R Z5164 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2236 107),Z6844,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2946⟩⟩,⟨⟨⟨Z146,Z3292,Z146,Z146⟩,⟨Z930,(R (R Z4698 u60 60) u124 124),Z930,Z930⟩,⟨(R u43 Z1804 43),(R Z5460 u22 22),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2481,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2481,Z2481⟩⟩,⟨⟨(R Z297 u78 78),Z3464,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z4865 u60 60) u124 124),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1984,Z5763,Z1984,Z1984⟩,⟨Z2647,(R (R Z7531 u30 30) u94 94),Z2647,Z2647⟩⟩,⟨⟨Z483,Z3715,Z483,Z483⟩,⟨Z1343,(R Z5065 u78 78),Z1343,Z1343⟩,⟨Z2095,(R Z6240 u16 16),Z2095,Z2095⟩,⟨(R Z2812 u23 23),(R (R Z7788 u30 30) u94 94),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u109 Z657 109),(R Z3979 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u27 Z1591 27),(R Z5186 u78 78),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u107 Z2273 107),Z6910,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 Z3119 45),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z755,(R (R (R Z4178 u60 60) u78 78) u124 124),Z755,Z755⟩,⟨Z1658,Z5258,Z1658,Z1658⟩,⟨(R u109 Z2323 109),(R Z7064 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z181,Z3322,Z181,Z181⟩,⟨Z1004,(R Z4752 u78 78),Z1004,Z1004⟩,⟨Z1875,(R Z5505 u22 22),Z1875,Z1875⟩,⟨(R u113 Z2516 113),(R Z7384 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3569,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u88 (R u87 Z1235 87) 88),(R (R Z4902 u60 60) u124 124),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2046,Z5792,Z2046,Z2046⟩,⟨(R u113 Z2708 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3769,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1413,(R (R (R (R Z5099 u22 22) u60 60) u78 78) u124 124),Z1413,Z1413⟩,⟨Z2178,(R (R (R Z6597 u30 30) u64 64) u94 94),Z2178,Z2178⟩,(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3182 u30 30) u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z822,(R (R (R Z4360 u22 22) u60 60) u124 124),Z822,Z822⟩,⟨Z1731,(R (R Z5304 u60 60) u124 124),Z1731,Z1731⟩,⟨(R u45 Z2339 45),Z7195,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3382,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1032 88),Z4788,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u45 Z1899 45),(R (R Z5650 u60 60) u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2549 113),(R Z7443 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3632,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u27 Z1257 27),(R Z4955 u22 22),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2062,(R (R Z5836 u60 60) u124 124),Z2062,Z2062⟩,⟨Z2768,(R (R Z7739 u30 30) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z592,Z3823,Z592,Z592⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5150 u78 78),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u43 Z2222 43),(R (R Z6778 u16 16) u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u88 Z2885 88)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3238,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z904 u22 22),(R (R Z4579 u60 60) u124 124),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1777,Z5397,Z1777,Z1777⟩,⟨Z2435,(R Z7297 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R Z271 u22 22),Z3434,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u88 Z1122 88),Z4834,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1962,(R (R Z5747 u60 60) u124 124),Z1962,Z1962⟩,⟨(R u113 Z2602 113),Z7479,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3677,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1315,Z5024,Z1315,Z1315⟩,⟨Z2083,(R (R Z5866 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2785,(R (R Z7773 u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨Z614,Z3876,Z614,Z614⟩,⟨(R Z1517 u94 94),(R Z5168 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2240 107),(R (R Z6850 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2963⟩⟩,⟨⟨⟨Z158,Z3299,Z158,Z158⟩,⟨Z934,(R (R Z4712 u60 60) u124 124),Z934,Z934⟩,⟨(R u107 Z1827 107),(R (R (R Z5478 u22 22) u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2485,(R Z7357 u16 16),Z2485,Z2485⟩⟩,⟨⟨Z304,Z3489,Z304,Z304⟩,⟨(R u88 (R u87 Z1181 87) 88),Z4870,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1991,Z5769,Z1991,Z1991⟩,⟨(R Z2652 u60 60),Z7541,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z495,Z3724,Z495,Z495⟩,⟨Z1353,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1353,Z1353⟩,⟨Z2099,(R (R Z6289 u16 16) u64 64),Z2099,Z2099⟩,⟨Z2821,(R (R (R Z7793 u30 30) u64 64) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u109 Z664 109),Z4022,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1606 87),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2300 45),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u43 Z3016 43),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4040 u60 60) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1614,(R (R Z5205 u60 60) u124 124),Z1614,Z1614⟩,⟨(R u45 Z2310 45),Z6939,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z163,Z3310,Z163,Z163⟩,⟨(R u87 Z968 87),(R (R Z4726 u60 60) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1850,(R Z5487 u22 22),Z1850,Z1850⟩,⟨(R u49 Z2505 49),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3500,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1188 87),Z4879,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1996,(R (R Z5776 u60 60) u124 124),Z1996,Z1996⟩,⟨(R Z2676 u124 124),Z7592,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z506 u78 78),Z3741,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1358 u94 94),(R Z5080 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6400 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u87 Z2829 87),Z7828,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3141 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z774,(R (R Z4242 u60 60) u124 124),Z774,Z774⟩,⟨(R u88 Z1669 88),Z5269,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u109 Z2328 109),Z7133,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z187,Z3345,Z187,Z187⟩,⟨(R u88 Z1020 88),(R Z4760 u78 78),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1881,Z5606,Z1881,Z1881⟩,⟨Z2522,(R (R Z7402 u30 30) u94 94),Z2522,Z2522⟩⟩,⟨⟨Z360,Z3589,Z360,Z360⟩,⟨(R u88 Z1240 88),(R Z4916 u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2051,(R (R Z5808 u60 60) u124 124),Z2051,Z2051⟩,⟨(R u113 Z2726 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3795,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1419 27),(R Z5138 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2204,Z6606,Z2204,Z2204⟩,Z2872⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3206 u94 94),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z827 u78 78),(R (R Z4542 u60 60) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1754,(R (R Z5349 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u109 Z2361 109),(R (R Z7248 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3392,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1042,(R (R Z4796 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u109 Z1924 109),(R (R Z5714 u60 60) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2554 113),Z7451,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3641,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1287,(R (R (R Z4963 u22 22) u60 60) u124 124),Z1287,Z1287⟩,⟨Z2067,(R (R Z5844 u60 60) u124 124),Z2067,Z2067⟩,⟨Z2774,Z7755,Z2774,Z2774⟩⟩,⟨⟨Z602,Z3830,Z602,Z602⟩,⟨Z1477,(R Z5155 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2228 107),Z6798,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2916⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3246,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z920,(R (R Z4612 u60 60) u124 124),Z920,Z920⟩,⟨Z1782,(R (R Z5416 u60 60) u124 124),Z1782,Z1782⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7306 u16 16) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z285,Z3454,Z285,Z285⟩,⟨(R u88 Z1133 88),(R (R Z4856 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1969,Z5753,Z1969,Z1969⟩,⟨(R u113 Z2613 113),(R (R Z7492 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z469,Z3688,Z469,Z469⟩,⟨Z1323,(R (R Z5048 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2088,Z5953,Z2088,Z2088⟩,⟨Z2795,(R (R Z7779 u30 30) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u45 Z622 45),Z3881,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1576,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1576,Z1576⟩,⟨(R u43 Z2246 43),Z6869,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u107 Z3042 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z724,(R (R Z4111 u60 60) u124 124),Z724,Z724⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z5218 u22 22),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u109 Z2314 109),(R (R Z7005 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z167,Z3314,Z167,Z167⟩,⟨Z991,(R Z4733 u78 78),Z991,Z991⟩,⟨Z1859,(R Z5494 u22 22),Z1859,Z1859⟩,⟨(R u113 Z2509 113),(R Z7371 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z331,Z3517,Z331,Z331⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z4886 u60 60) u124 124),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2020,(R (R Z5780 u60 60) u124 124),Z2020,Z2020⟩,⟨(R Z2680 u124 124),(R (R Z7599 u30 30) u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),Z3760,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1363 27),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6568 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2834⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 Z3150 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z809,(R (R Z4302 u60 60) u124 124),Z809,Z809⟩,⟨Z1678,Z5276,Z1678,Z1678⟩,⟨(R u45 Z2332 45),(R Z7178 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z192,Z3357,Z192,Z192⟩,⟨Z1025,(R (R (R Z4765 u60 60) u78 78) u124 124),Z1025,Z1025⟩,⟨Z1885,(R (R Z5629 u60 60) u124 124),Z1885,Z1885⟩,⟨(R u49 Z2526 49),Z7408,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3614,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1244 88),Z4921,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2055,Z5818,Z2055,Z2055⟩,⟨Z2745,(R Z7732 u64 64),Z2745,Z2745⟩⟩,⟨⟨Z565,Z3811,Z565,Z565⟩,⟨Z1430,(R Z5143 u78 78),Z1430,Z1430⟩,⟨(R u43 Z2212 43),Z6721,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2877⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3210 u94 94),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4557,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,Z5375,Z1770,Z1770⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7259 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z247,Z3399,Z247,Z247⟩,⟨(R Z1068 u23 23),(R Z4805 u22 22),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1939,Z5723,Z1939,Z1939⟩,⟨(R u113 Z2558 113),(R (R Z7457 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z406,Z3660,Z406,Z406⟩,⟨(R Z1304 u91 91),Z4990,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2076,(R (R Z5854 u60 60) u124 124),Z2076,Z2076⟩,⟨Z2778,(R Z7762 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z606,Z3854,Z606,Z606⟩,⟨(R Z1490 u30 30),(R Z5160 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2233 107),(R (R Z6830 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3261,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z927,(R (R Z4682 u60 60) u124 124),Z927,Z927⟩,⟨(R u43 Z1793 43),(R (R (R Z5440 u22 22) u60 60) u124 124),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2478,(R Z7314 u16 16),Z2478,Z2478⟩⟩,⟨⟨(R Z294 u78 78),Z3460,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1146 u94 94),Z4861,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1979,Z5757,Z1979,Z1979⟩,⟨Z2628,Z7525,Z2628,Z2628⟩⟩,⟨⟨Z475,Z3710,Z475,Z475⟩,⟨Z1337,(R Z5057 u78 78),Z1337,Z1337⟩,⟨Z2092,Z6085,Z2092,Z2092⟩,⟨(R Z2809 u23 23),(R (R Z7784 u30 30) u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u45 Z631 45),Z3885,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u27 Z1584 27),(R Z5183 u78 78),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u107 Z2269 107),(R Z6882 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 Z3113 45),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z749 u16 16),(R Z4146 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5236,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2320 109),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z176,Z3318,Z176,Z176⟩,⟨Z998,Z4745,Z998,Z998⟩,⟨Z1869,(R Z5502 u22 22),Z1869,Z1869⟩,⟨(R u113 Z2513 113),(R Z7380 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3525,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R (R Z4898 u60 60) u124 124),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2038,(R (R Z5786 u60 60) u124 124),Z2038,Z2038⟩,⟨(R u49 Z2693 49),Z7691,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3764,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1383 27),(R (R Z5096 u22 22) u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨Z2175,(R (R Z6580 u30 30) u94 94),Z2175,Z2175⟩,Z2846⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3179 u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z813,(R (R (R Z4357 u22 22) u60 60) u124 124),Z813,Z813⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5295 u60 60) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2336 45),Z7191,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3375,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1029,Z4775,Z1029,Z1029⟩,⟨Z1889,Z5641,Z1889,Z1889⟩,⟨(R u49 Z2530 49),Z7438,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3618,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1253 88),Z4942,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2059,(R (R Z5829 u60 60) u124 124),Z2059,Z2059⟩,⟨(R Z2759 u22 22),(R (R Z7736 u30 30) u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z588 u16 16),Z3818,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1456,(R Z5147 u78 78),Z1456,Z1456⟩,⟨(R u43 Z2217 43),(R Z6769 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u88 Z2882 88)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3235 u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4574,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,Z5381,Z1774,Z1774⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z268 u22 22),Z3420,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u87 Z1082 87),(R (R (R Z4810 u22 22) u60 60) u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1955,Z5736,Z1955,Z1955⟩,⟨(R u49 Z2587 49),Z7463,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3671,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1309,Z5012,Z1309,Z1309⟩,⟨Z2080,(R (R Z5861 u60 60) u124 124),Z2080,Z2080⟩,⟨Z2782,(R (R Z7770 u30 30) u94 94),Z2782,Z2782⟩⟩,⟨⟨Z611,Z3873,Z611,Z611⟩,⟨(R Z1514 u94 94),(R Z5165 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2237 107),Z6845,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2952⟩⟩,⟨⟨⟨Z147,Z3293,Z147,Z147⟩,⟨Z931,(R (R Z4699 u60 60) u124 124),Z931,Z931⟩,⟨(R u107 Z1815 107),(R (R (R Z5461 u22 22) u60 60) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2482,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2482,Z2482⟩⟩,⟨⟨(R Z298 u78 78),Z3465,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z4867,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1985,Z5764,Z1985,Z1985⟩,⟨(R Z2649 u60 60),(R (R Z7532 u30 30) u94 94),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z484,Z3716,Z484,Z484⟩,⟨Z1347,(R Z5067 u78 78),Z1347,Z1347⟩,⟨Z2096,(R Z6244 u16 16),Z2096,Z2096⟩,⟨(R Z2813 u23 23),(R (R (R Z7790 u30 30) u64 64) u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u109 Z659 109),(R Z3992 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1600 87),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2275 107),(R Z6917 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u45 Z3121 45),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z756,(R (R (R Z4180 u60 60) u78 78) u124 124),Z756,Z756⟩,⟨(R u88 Z1659 88),Z5262,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u109 Z2324 109),(R Z7065 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z182,Z3325,Z182,Z182⟩,⟨Z1005,(R (R Z4753 u22 22) u78 78),Z1005,Z1005⟩,⟨Z1876,(R (R (R Z5506 u22 22) u60 60) u124 124),Z1876,Z1876⟩,⟨(R u113 Z2517 113),(R Z7389 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z348,Z3572,Z348,Z348⟩,⟨(R u88 (R u87 Z1236 87) 88),(R Z4905 u78 78),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2047,(R (R Z5793 u60 60) u124 124),Z2047,Z2047⟩,⟨(R u113 Z2713 113),(R (R Z7699 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z3773,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1414 27),(R (R Z5100 u22 22) u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2180,(R (R (R Z6598 u30 30) u64 64) u94 94),Z2180,Z2180⟩,(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3184 u30 30) u64 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z823,(R (R Z4458 u60 60) u124 124),Z823,Z823⟩,⟨Z1742,(R (R Z5307 u60 60) u124 124),Z1742,Z1742⟩,⟨(R u109 Z2356 109),Z7200,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3384,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1033 88),Z4789,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u45 Z1904 45),(R (R Z5651 u60 60) u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2550 113),(R (R Z7444 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3633,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u27 Z1266 27),(R Z4957 u22 22),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2063,Z5839,Z2063,Z2063⟩,⟨Z2769,(R (R (R Z7740 u30 30) u64 64) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z594,Z3825,Z594,Z594⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5151 u78 78),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u43 Z2223 43),Z6785,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u88 Z2886 88)⟩⟩,⟨⟨⟨Z113,Z3239,Z113,Z113⟩,⟨(R Z905 u22 22),(R (R Z4580 u60 60) u124 124),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1778,(R (R Z5405 u60 60) u124 124),Z1778,Z1778⟩,⟨Z2446,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2446,Z2446⟩⟩,⟨⟨(R Z272 u22 22),Z3437,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u88 Z1124 88),(R (R Z4835 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1964,Z5748,Z1964,Z1964⟩,⟨(R u113 Z2603 113),Z7480,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3680,Z455,Z455⟩,⟨Z1316,(R (R Z5026 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2084,(R (R Z5867 u60 60) u124 124),Z2084,Z2084⟩,⟨Z2786,(R (R Z7774 u30 30) u94 94),Z2786,Z2786⟩⟩,⟨⟨Z615,Z3877,Z615,Z615⟩,⟨Z1518,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1518,Z1518⟩,⟨(R u107 Z2241 107),(R (R Z6852 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2964⟩⟩,⟨⟨⟨Z159,Z3300,Z159,Z159⟩,⟨Z936,Z4714,Z936,Z936⟩,⟨(R u107 Z1828 107),(R Z5481 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2486,(R Z7358 u16 16),Z2486,Z2486⟩⟩,⟨⟨Z307,Z3491,Z307,Z307⟩,⟨(R u88 (R u87 Z1182 87) 88),Z4872,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1992,Z5770,Z1992,Z1992⟩,⟨Z2660,Z7552,Z2660,Z2660⟩⟩,⟨⟨Z499,Z3733,Z499,Z499⟩,⟨(R Z1354 u94 94),(R Z5071 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2100,(R (R Z6291 u16 16) u64 64),Z2100,Z2100⟩,⟨(R u87 Z2822 87),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z665 u78 78),Z4034,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1607 87),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2301 45),(R Z6926 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u43 (R u27 Z3018 27) 43),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z4046,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u87 Z1618 87),(R Z5214 u22 22),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2311 45),(R (R Z6992 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z164,(R Z3311 u124 124),Z164,Z164⟩,⟨(R u87 Z981 87),(R (R Z4727 u60 60) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1853,(R Z5490 u22 22),Z1853,Z1853⟩,⟨(R u113 Z2506 113),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3501,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1190 87),(R (R Z4880 u60 60) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2006,Z5777,Z2006,Z2006⟩,⟨Z2677,Z7593,Z2677,Z2677⟩⟩,⟨⟨(R Z507 u78 78),Z3756,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1359 u94 94),(R Z5082 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6416 u30 30) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2830,(R Z7831 u64 64),Z2830,Z2830⟩⟩⟩,⟨⟨⟨Z35,(R u109 Z3143 109),Z35,Z35⟩,⟨Z775,(R (R Z4243 u60 60) u124 124),Z775,Z775⟩,⟨Z1670,Z5271,Z1670,Z1670⟩,⟨Z2329,Z7134,Z2329,Z2329⟩⟩,⟨⟨Z188,Z3351,Z188,Z188⟩,⟨(R u88 Z1021 88),(R Z4761 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1882,Z5612,Z1882,Z1882⟩,⟨(R u49 Z2523 49),Z7403,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z366,Z3591,Z366,Z366⟩,⟨(R u88 Z1241 88),(R Z4917 u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2052,(R (R Z5811 u60 60) u124 124),Z2052,Z2052⟩,⟨Z2731,(R (R (R Z7704 u30 30) u64 64) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z551 107),Z3799,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1421 27),(R Z5140 u78 78),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨Z2205,Z6614,Z2205,Z2205⟩,(R u88 Z2873 88)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3207 u94 94),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z829 u78 78),(R (R Z4543 u60 60) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1755,(R (R Z5370 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u109 Z2363 109),Z7255,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3394,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z4798,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u109 Z1925 109),Z5715,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2555 113),(R Z7452 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z397,Z3652,Z397,Z397⟩,⟨Z1299,Z4983,Z1299,Z1299⟩,⟨Z2068,(R (R Z5847 u60 60) u124 124),Z2068,Z2068⟩,⟨Z2775,Z7756,Z2775,Z2775⟩⟩,⟨⟨Z603,Z3831,Z603,Z603⟩,⟨(R Z1487 u30 30),(R Z5156 u78 78),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2229 107),Z6801,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3250,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z921,(R (R Z4638 u60 60) u124 124),Z921,Z921⟩,⟨Z1784,(R Z5435 u22 22),Z1784,Z1784⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7310 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z286,Z3455,Z286,Z286⟩,⟨(R u88 Z1134 88),Z4858,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1970,Z5754,Z1970,Z1970⟩,⟨(R u113 Z2616 113),(R (R Z7513 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z470,Z3690,Z470,Z470⟩,⟨Z1327,(R (R Z5051 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2089,(R Z6037 u16 16),Z2089,Z2089⟩,⟨Z2801,(R (R (R Z7781 u30 30) u64 64) u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u45 Z625 45),Z3882,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u27 Z1578 27),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u43 Z2247 43),Z6874,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3047 u91 91) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z746 u16 16),(R (R Z4112 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5219 u22 22) u60 60) u124 124),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2315 109),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z172,(R Z3315 u124 124),Z172,Z172⟩,⟨Z992,(R Z4736 u22 22),Z992,Z992⟩,⟨Z1862,(R Z5495 u22 22),Z1862,Z1862⟩,⟨(R u113 Z2510 113),(R Z7372 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3519,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z4888,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2021,Z5782,Z2021,Z2021⟩,⟨(R u49 Z2682 49),(R (R Z7601 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3761,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1365 27),(R (R Z5091 u22 22) u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6572 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2840⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 Z3151 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z810,(R (R Z4304 u60 60) u124 124),Z810,Z810⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5277,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2333 45),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z193,Z3359,Z193,Z193⟩,⟨(R u88 Z1026 88),(R Z4767 u78 78),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1886,Z5632,Z1886,Z1886⟩,⟨(R u49 Z2527 49),Z7418,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z380,Z3615,Z380,Z380⟩,⟨(R u88 Z1245 88),Z4924,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2056,Z5819,Z2056,Z2056⟩,⟨Z2746,(R (R Z7733 u30 30) u94 94),Z2746,Z2746⟩⟩,⟨⟨Z579,Z3813,Z579,Z579⟩,⟨Z1450,(R Z5144 u78 78),Z1450,Z1450⟩,⟨(R u43 Z2213 43),Z6725,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3211,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4559,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,Z5377,Z1771,Z1771⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7261 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z249,Z3412,Z249,Z249⟩,⟨(R u87 Z1070 87),(R Z4806 u22 22),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1943,(R (R Z5729 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2574,(R (R Z7458 u30 30) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z414 1),Z3665,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1305,Z5006,Z1305,Z1305⟩,⟨Z2077,(R (R Z5857 u60 60) u124 124),Z2077,Z2077⟩,⟨Z2779,Z7763,Z2779,Z2779⟩⟩,⟨⟨Z608,Z3861,Z608,Z608⟩,⟨(R Z1491 u30 30),(R Z5161 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2234 107),(R (R Z6839 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨Z139,Z3262,Z139,Z139⟩,⟨Z928,(R (R Z4684 u60 60) u124 124),Z928,Z928⟩,⟨(R u43 Z1801 43),(R Z5456 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2479,(R Z7315 u16 16),Z2479,Z2479⟩⟩,⟨⟨(R Z295 u78 78),Z3462,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z4863,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1981,(R (R Z5758 u60 60) u124 124),Z1981,Z1981⟩,⟨Z2634,Z7526,Z2634,Z2634⟩⟩,⟨⟨Z477,Z3712,Z477,Z477⟩,⟨Z1341,(R Z5062 u78 78),Z1341,Z1341⟩,⟨Z2093,(R Z6108 u16 16),Z2093,Z2093⟩,⟨(R Z2810 u23 23),(R (R (R Z7786 u30 30) u64 64) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u45 Z633 45),Z3886,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u27 Z1585 27),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u107 Z2270 107),(R Z6885 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 Z3115 45),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z750,(R Z4165 u78 78),Z750,Z750⟩,⟨(R u88 Z1656 88),(R (R Z5244 u60 60) u124 124),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u109 Z2321 109),(R Z7060 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z178,Z3319,Z178,Z178⟩,⟨Z999,(R (R Z4748 u60 60) u124 124),Z999,Z999⟩,⟨Z1870,(R (R (R Z5503 u22 22) u60 60) u124 124),Z1870,Z1870⟩,⟨(R u113 Z2514 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3553,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u88 (R u87 Z1233 87) 88),Z4900,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2043,(R (R Z5787 u60 60) u124 124),Z2043,Z2043⟩,⟨(R u49 Z2694 49),Z7695,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3765,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u27 Z1384 27),(R (R Z5097 u22 22) u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨Z2176,(R (R Z6586 u30 30) u94 94),Z2176,Z2176⟩,Z2852⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3180 u30 30) u64 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z820,(R (R (R Z4358 u22 22) u60 60) u124 124),Z820,Z820⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5300 u60 60) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2337 45),Z7192,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3378,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1030,(R (R Z4781 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1890,(R (R Z5644 u60 60) u124 124),Z1890,Z1890⟩,⟨(R u49 Z2531 49),Z7439,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z386,Z3619,Z386,Z386⟩,⟨Z1254,Z4946,Z1254,Z1254⟩,⟨Z2060,(R (R Z5832 u60 60) u124 124),Z2060,Z2060⟩,⟨Z2762,(R (R Z7737 u30 30) u94 94),Z2762,Z2762⟩⟩,⟨⟨(R Z590 u16 16),Z3820,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1460 u91 91),(R Z5148 u78 78),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u43 Z2218 43),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2883⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3236 u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4577 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,Z5383,Z1775,Z1775⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7277 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z269,Z3432,Z269,Z269⟩,⟨(R u87 Z1083 87),(R Z4811 u22 22),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1956,(R (R Z5740 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u49 Z2588 49),(R Z7473 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3672,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1310,(R (R Z5018 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2081,Z5862,Z2081,Z2081⟩,⟨Z2783,(R (R Z7771 u30 30) u94 94),Z2783,Z2783⟩⟩,⟨⟨Z612,Z3874,Z612,Z612⟩,⟨(R Z1515 u94 94),(R Z5166 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2238 107),(R Z6847 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2953⟩⟩,⟨⟨⟨Z148,Z3294,Z148,Z148⟩,⟨Z932,(R (R Z4700 u60 60) u124 124),Z932,Z932⟩,⟨(R u107 Z1818 107),(R (R (R Z5470 u22 22) u60 60) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2483,(R (R (R Z7353 u16 16) u30 30) u94 94),Z2483,Z2483⟩⟩,⟨⟨(R Z299 u78 78),Z3467,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z4868,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1988,(R (R Z5765 u60 60) u124 124),Z1988,Z1988⟩,⟨(R Z2650 u60 60),(R (R Z7535 u30 30) u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z488,Z3719,Z488,Z488⟩,⟨Z1348,(R Z5068 u78 78),Z1348,Z1348⟩,⟨Z2097,(R Z6256 u16 16),Z2097,Z2097⟩,⟨Z2815,(R (R Z7791 u30 30) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u109 Z660 109),Z3998,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1601,(R Z5188 u78 78),Z1601,Z1601⟩,⟨(R u107 Z2277 107),(R Z6918 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u109 Z3134 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z758,Z4230,Z758,Z758⟩,⟨(R u88 Z1660 88),(R (R Z5265 u60 60) u124 124),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u109 Z2325 109),(R Z7081 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z184,Z3327,Z184,Z184⟩,⟨Z1009,(R Z4757 u78 78),Z1009,Z1009⟩,⟨Z1877,(R (R (R Z5507 u22 22) u60 60) u124 124),Z1877,Z1877⟩,⟨(R u113 Z2518 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z353,Z3574,Z353,Z353⟩,⟨(R u88 (R u87 Z1237 87) 88),(R Z4910 u78 78),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2048,Z5798,Z2048,Z2048⟩,⟨(R u113 Z2714 113),(R (R Z7700 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z3774,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1415 27),(R (R Z5101 u22 22) u78 78),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨Z2201,(R (R (R Z6599 u30 30) u64 64) u94 94),Z2201,Z2201⟩,Z2867⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3185,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z824 u78 78),(R (R Z4460 u60 60) u124 124),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1743,(R (R Z5310 u60 60) u124 124),Z1743,Z1743⟩,⟨(R u109 Z2357 109),Z7238,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3385,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1034 88),Z4790,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u45 Z1905 45),Z5709,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2551 113),Z7447,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z392,Z3635,Z392,Z392⟩,⟨(R u27 Z1267 27),(R Z4960 u22 22),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2064,(R (R Z5840 u60 60) u124 124),Z2064,Z2064⟩,⟨Z2770,Z7742,Z2770,Z2770⟩⟩,⟨⟨Z596,Z3826,Z596,Z596⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5152 u78 78),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u43 Z2224 43),Z6788,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2887⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3241,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z906 u22 22),(R (R Z4609 u60 60) u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1779,(R (R Z5409 u60 60) u124 124),Z1779,Z1779⟩,⟨(R Z2456 u64 64),(R Z7301 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z273 u22 22),Z3439,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u88 Z1125 88),Z4849,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1965,(R (R Z5750 u60 60) u124 124),Z1965,Z1965⟩,⟨(R u113 Z2604 113),(R Z7482 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z3682,Z459,Z459⟩,⟨Z1317,(R (R Z5033 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2085,(R (R Z5869 u60 60) u124 124),Z2085,Z2085⟩,⟨Z2787,(R (R (R Z7775 u30 30) u64 64) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z616,Z3878,Z616,Z616⟩,⟨Z1572,(R Z5171 u78 78),Z1572,Z1572⟩,⟨Z2242,(R (R (R Z6855 u30 30) u64 64) u94 94),Z2242,Z2242⟩,Z2965⟩⟩,⟨⟨⟨Z160,Z3304,Z160,Z160⟩,⟨(R u27 Z944 27),(R (R Z4722 u60 60) u124 124),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1833,(R Z5484 u22 22),Z1833,Z1833⟩,⟨(R u49 Z2490 49),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z309,Z3495,Z309,Z309⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z4873 u60 60) u124 124),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1993,(R (R Z5771 u60 60) u124 124),Z1993,Z1993⟩,⟨Z2666,Z7557,Z2666,Z2666⟩⟩,⟨⟨Z500,Z3735,Z500,Z500⟩,⟨(R Z1355 u94 94),(R Z5072 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2101,(R (R Z6292 u16 16) u64 64),Z2101,Z2101⟩,⟨(R u87 Z2823 87),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z676,(R (R Z4037 u60 60) u124 124),Z676,Z676⟩,⟨Z1608,(R Z5192 u78 78),Z1608,Z1608⟩,⟨(R u45 Z2306 45),(R Z6927 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z2998 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36364 ok36364)
