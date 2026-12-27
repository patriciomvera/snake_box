import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s32707 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841377) (lf 9445525689442251440164) (lf 57349)) (node (lf 88255274414891845003001860) (lf 139646433230915) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866527) (lf 927851480844189768) (lf 140200551866527) (lf 140200551866527)) (node (lf 876645) (lf 8560027915313891016712) (lf 876645) (lf 876645))) (node (node (lf 79791760605869320014209028) (lf 3178801) (lf 9445669805729839185958) (lf 79791760605869320014209028)) (node (lf 59926403915789) (lf 711652306692849688) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 116011630624780) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145161) (lf 738668406630367244) (lf 16175145161) (lf 16175145161))) (node (node (lf 3288473615) (lf 3490145) (lf 8781695110963702595632) (lf 3288473615)) (node (lf 6863008549520194945170) (lf 837769590141796380) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62128917192783) (lf 950362886608748582) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186193) (lf 1071960072789655564) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12282224791) (lf 954870333587488792) (lf 1098986069003436100) (lf 12282224791)) (node (lf 94902964506261946789871642) (lf 9298239963929923944478) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023647) (lf 1044957721847988286) (lf 2023647) (lf 2023647)) (node (lf 2023655) (lf 6936768486617095995412) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1335431) (lf 3195139) (lf 7231979450987862016036) (lf 1335431)) (node (lf 10847144904496058220550) (lf 954842291477118992) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 565315) (lf 9372026966613175435342) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 9445480638052814864392) (lf 1990891) (lf 1990891))) (node (node (lf 5033271307) (lf 3391803) (lf 7010609518202224869418) (lf 5033271307)) (node (lf 12819243175) (lf 954846690329395224) (lf 12819243175) (lf 12819243175)) (node (lf 13758980235) (lf 950363984509779982) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478765) (lf 747687700647411724) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96766755192968) (lf 3309933) (lf 9002866889763781591090) (lf 96766755192968)) (node (lf 11363464594523139899412) (lf 1144016568389681180) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 114912858316945) (lf 1004407181917274154) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507191877809) (lf 134148204101644) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959644171) (lf 107214866432028) (lf 1153052355081388140) (lf 3959644171)) (node (lf 9224227824150620029082) (lf 1144046255204073512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564270233) (lf 1098994321514725456) (lf 14564270233) (lf 14564270233)) (node (lf 2056315) (lf 9002857866071852417044) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 1071946878650515492) (lf 2483200005)) (node (lf 57727649128457) (lf 6863008529720864587792) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377247941) (lf 950350789967396872) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 8560090965708674318344) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136196747268) (lf 3293509) (lf 1153014971686027306) (lf 81000834017453136196747268)) (node (lf 855780697633505422) (lf 1144001175226662940) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912724082885) (lf 950367283447365652) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143666995278) (lf 855775192826560524) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 46731190542357) (lf 3252619) (lf 9445588753031174275132) (lf 46731190542357)) (node (lf 16443154597) (lf 1144027563506122780) (lf 16443154597) (lf 16443154597)) (node (lf 1990867) (lf 950367285326413872) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 7231970431693979353102) (lf 16846315699) (lf 16846315699))) (node (node (lf 999903581552459918) (lf 139648916504604) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107765) (lf 9298239971626505338924) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 738665108095467528) (lf 1826971) (lf 1826971)) (node (lf 70926889558077) (lf 1153002877058121748) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 801732000385220646) (lf 11208302727)) (node (lf 26941055131661) (lf 9298239956233342550032) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 1153037512211431432) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 3391829) (lf 9445579739234849751088) (lf 10671480971)) (node (lf 11216124826914660876304) (lf 918828887084204060) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 131405666967751) (lf 1004406082002976804) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 855780690384781324) (lf 17114718415) (lf 17114718415))) (node (node (lf 954846693886673028) (lf 107212584542232) (lf 1098981670956924988) (lf 954846693886673028)) (node (lf 16577388723) (lf 9297933719155262193694) (lf 16577388723) (lf 16577388723)) (node (lf 974937) (lf 1153044112099770418) (lf 974937) (lf 974937)) (node (lf 16443662517) (lf 6936714443421567451156) (lf 16443662517) (lf 16443662517))) (node (node (lf 794641) (lf 1144021519950659638) (lf 794641) (lf 794641)) (node (lf 138551150149804) (lf 1135007169977778230) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389369933) (lf 9445372551661757775880) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609204125884) (lf 6936741473815424745508) (lf 1153060609204125884) (lf 1153060609204125884))))) (node (node (node (node (lf 90119) (lf 8658083937) (lf 8560090981101837107236) (lf 90119)) (node (lf 125905692565637) (lf 5829855753602429288464) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325151) (lf 1144024264971386952) (lf 17114325151) (lf 17114325151)) (node (lf 843843) (lf 9445471630853560107016) (lf 843843) (lf 843843))) (node (node (lf 84122371432581) (lf 3195187) (lf 1098969576329019430) (lf 84122371432581)) (node (lf 103915460059301) (lf 774702705234247704) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107668971721) (lf 14966161420) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742763) (lf 855761998686830604) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 3228003) (lf 1098975073887158320) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 954863182198259740) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843418185) (lf 950373881725190182) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084153393) (lf 104460852903948) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10330573011789929414664) (lf 107212585041944) (lf 8781695128555888640080) (lf 10330573011789929414664)) (node (lf 105016045559987) (lf 98962489376808) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023575) (lf 1099000917376532542) (lf 2023575) (lf 2023575)) (node (lf 17114783927) (lf 792714905525813268) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597579) (lf 3293443) (lf 9445588739837034741796) (lf 1597579)) (node (lf 15503646887) (lf 1143993478645252112) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 9372081013107238862932) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 7674611221371986198536) (lf 1990819) (lf 1990819))) (node (node (lf 11476885643) (lf 3350935) (lf 846770195682263082) (lf 11476885643)) (node (lf 16040583345) (lf 86864103194652) (lf 16040583345) (lf 16040583345)) (node (lf 1679437) (lf 1098994317085540366) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 846766893925957644) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 936845489248256136) (lf 3244399) (lf 9445615769131380408370) (lf 936845489248256136)) (node (lf 12148170917) (lf 1080973869248479260) (lf 12148170917) (lf 12148170917)) (node (lf 114912724066449) (lf 116009886122026) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419117745) (lf 6936714440123032567822) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12550627475) (lf 113262784528412) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 819749696624312364) (lf 1548349) (lf 1548349)) (node (lf 1007691) (lf 1071984268823871592) (lf 1007691) (lf 1007691)) (node (lf 17114833147) (lf 9445588731040941719572) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074084997) (lf 3326223) (lf 9445831934216913190948) (lf 11074084997)) (node (lf 10994736873683535806474) (lf 7527172381168909221904) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8412634141899923931268) (lf 950357387037261832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 7010609499510527197192) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961376916589078724614) (lf 3424585) (lf 7010564485504485965872) (lf 9961376916589078724614)) (node (lf 1071961176328683662) (lf 102258474024988) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114362968260804) (lf 1071972719723921428) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735783) (lf 801734195516096524) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801187861) (lf 3391869) (lf 8781532987974186729532) (lf 46732801187861)) (node (lf 134702859460757) (lf 1144030862041055260) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 1098994319367241776) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415221) (lf 9445579720543152078862) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 253981) (lf 10939531304) (lf 253981) (lf 253981)) (node (lf 33538661785629) (lf 837768493180338228) (lf 33538661785629) (lf 33538661785629)) (node (lf 2056395) (lf 846751500762972168) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672121417788) (lf 6494001601647080685604) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 7674692302657953431590) (lf 11208417415)) (node (lf 59926403964965) (lf 774702701744455704) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 116009617113100) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 8560226073697495678984) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955783) (lf 3539285) (lf 9002866888664269963312) (lf 113810124955783)) (node (lf 132503030833297) (lf 1135001672419213340) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092566125297862) (lf 950373881590972452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926084202605) (lf 96764271394828) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 954862087250813060) (lf 107212047613968) (lf 9445831947411052724284) (lf 954862087250813060)) (node (lf 9076653868811560468630) (lf 9371765731446508404766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 1004410481660166204) (lf 581655) (lf 581655)) (node (lf 16443547861) (lf 738671709997269012) (lf 16443547861) (lf 16443547861))) (node (node (lf 352291) (lf 927851487487967304) (lf 352291) (lf 352291)) (node (lf 8523341883) (lf 9371864826031473524794) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 7231790284410349322248) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634616894) (lf 765702103854563364) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8657969249) (lf 7010609514903689986084) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 79167521783824) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8657559613) (lf 954875277631717452) (lf 8657559613) (lf 8657559613)) (node (lf 1892581) (lf 6936723444023752441864) (lf 1892581) (lf 1892581))) (node (node (lf 684626317392527492) (lf 3375413) (lf 6936768498711723900970) (lf 684626317392527492)) (node (lf 96768634470564) (lf 837753100017549336) (lf 96768634470564) (lf 96768634470564)) (node (lf 8560226109437932765320) (lf 950340894765252622) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 1071934784021839884) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288473609) (lf 3178857) (lf 7010609522600271380530) (lf 3288473609)) (node (lf 64325524299827) (lf 1144014369366392860) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843418129) (lf 1071972720931880998) (lf 62127843418129) (lf 62127843418129)) (node (lf 111225898279995991998988336) (lf 114356457701388) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10268876937) (lf 89620801110044) (lf 1098992666073202768) (lf 10268876937)) (node (lf 103916399648923) (lf 954875276826345512) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385241) (lf 1044951125180874820) (lf 5973385241) (lf 5973385241)) (node (lf 17248985321) (lf 7010564470111323176980) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1089541) (lf 3178761) (lf 8560226089090658467876) (lf 1089541)) (node (lf 22542605918217) (lf 711647912404434960) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 9372081028500401651824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 7010555456314998652936) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957921293) (lf 3473729) (lf 882798992701292586) (lf 24740957921293)) (node (lf 16040419495) (lf 837756396002066460) (lf 16040419495) (lf 16040419495)) (node (lf 44535388872717) (lf 950352989795991572) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 1044925280483049484) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10134659219) (lf 3375473) (lf 9003056040948131495986) (lf 10134659219)) (node (lf 134702859460787) (lf 954875276826345500) (lf 134702859460787) (lf 134702859460787)) (node (lf 941365585509941392) (lf 1153037514493132842) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153054011731607728) (lf 6936723447322287325198) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 4093878293) (lf 10939531292) (lf 4093878293) (lf 4093878293)) (node (lf 8389107771) (lf 7527172396562072010796) (lf 8389107771) (lf 8389107771)) (node (lf 1827037) (lf 134154579509356) (lf 1827037) (lf 1827037)) (node (lf 17114816755) (lf 936830093601931284) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221798021) (lf 3293461) (lf 8560054953404329705510) (lf 13221798021)) (node (lf 11611234443) (lf 8855355968876922372112) (lf 11611234443) (lf 11611234443)) (node (lf 5302198343) (lf 950367282642059272) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 846751503984590856) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 3457357) (lf 9002812845468741419056) (lf 87420906365067)) (node (lf 62125695672361) (lf 116553870016540) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 950350791846445092) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 936842186350477324) (lf 17114734831) (lf 17114734831))) (node (node (lf 83418980840616371656237060) (lf 3506557) (lf 936852083834486844) (lf 83418980840616371656237060)) (node (lf 34638307680295) (lf 1135039055815114780) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307415701) (lf 950363986925699122) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329169461) (lf 1044913186124136462) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 253969) (lf 107213927219244) (lf 253969) (lf 253969)) (node (lf 139100906021045) (lf 1080962874132398132) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810525) (lf 1044909887320064008) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 7674593222366639472676) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 22541666230281) (lf 3309863) (lf 9002857875967457067046) (lf 22541666230281)) (node (lf 33538393350181) (lf 900803493189877784) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485877768) (lf 116010288283660) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960349040680) (lf 9445669789237164769288) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1187857) (lf 3490135) (lf 882802291236175920) (lf 1187857)) (node (lf 32439284424723) (lf 900818886352863260) (lf 32439284424723) (lf 32439284424723)) (node (lf 8781650092016033906830) (lf 122606553235492) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913489) (lf 855781789896425484) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691241495) (lf 79171279937552) (lf 9003056047545201262654) (lf 3691241495)) (node (lf 1482905) (lf 8855337962174994251806) (lf 1482905) (lf 1482905)) (node (lf 1827033) (lf 116011094081596) (lf 1827033) (lf 1827033)) (node (lf 139104664330421) (lf 7231871355800711905300) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1400995) (lf 113262784675918) (lf 1400995) (lf 1400995)) (node (lf 34638576148511) (lf 1080966172667281466) (lf 34638576148511) (lf 34638576148511)) (node (lf 778319) (lf 6125057697579801018376) (lf 778319) (lf 778319)) (node (lf 141304358985919) (lf 6567833613938326896676) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1335429) (lf 17249050865) (lf 846766897147379748) (lf 1335429)) (node (lf 30239321546759) (lf 837748699420655632) (lf 30239321546759) (lf 30239321546759)) (node (lf 1056829) (lf 9298239989218691383372) (lf 1056829) (lf 1056829)) (node (lf 1876131) (lf 8560036922513145774088) (lf 1876131) (lf 1876131))) (node (node (lf 900803498022609028) (lf 3359031) (lf 9002803834970951778346) (lf 900803498022609028)) (node (lf 11879669927) (lf 7822338305145354944536) (lf 11879669927) (lf 11879669927)) (node (lf 1663051) (lf 1004399483456716814) (lf 1663051) (lf 1663051)) (node (lf 1126030764498567338) (lf 792714901499052044) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 97316511015049) (lf 3342697) (lf 9002857882564526833714) (lf 97316511015049)) (node (lf 33538661720085) (lf 954865381221548060) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192721) (lf 950357389318963242) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 1071984262045827084) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972861642219094152) (lf 107214463729692) (lf 1099005860212736104) (lf 972861642219094152)) (node (lf 105015911276715) (lf 131948912312360) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 1153037516237963332) (lf 14564368585) (lf 14564368585)) (node (lf 2105577) (lf 9002812830075578630164) (lf 2105577) (lf 2105577)))) (node (node (node (lf 4630585349) (lf 3178765) (lf 1044925280752042020) (lf 4630585349)) (node (lf 57727112241161) (lf 7527046280379342618640) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 950337595827666952) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 9002803816279254106120) (lf 7852630117) (lf 7852630117))) (node (node (lf 80999653353768227677749252) (lf 3178821) (lf 8781695107665167712298) (lf 80999653353768227677749252)) (node (lf 12819161231) (lf 954849988058529820) (lf 12819161231) (lf 12819161231)) (node (lf 100344237589254090412032012) (lf 950362885400789012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574799) (lf 1153011673150554124) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013756563) (lf 3506545) (lf 7231979464182001549372) (lf 12013756563)) (node (lf 12685058213) (lf 1144026463994478620) (lf 12685058213) (lf 12685058213)) (node (lf 1728595) (lf 950362887279837232) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 7010555459613533536270) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302559) (lf 131954482479132) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 8855392013067104190508) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810587) (lf 1153052361456877678) (lf 1810587) (lf 1810587)) (node (lf 16846250171) (lf 8781695095570539806740) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 9002803832771928522790) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 954842292282884112) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490512007) (lf 1044957718224109576) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 7674701293364533772296) (lf 16040927463) (lf 16040927463))) (node (node (lf 113809185431687) (lf 3490127) (lf 8560136023695180660784) (lf 113809185431687)) (node (lf 3288670225) (lf 139646432772124) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465358) (lf 950356289404665892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 1098971775351734284) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108257235077) (lf 3441023) (lf 8781695117560772362300) (lf 117108257235077)) (node (lf 11437512784544503480342) (lf 837756396002148382) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002018649834406036) (lf 116010422992946) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 112434676543674628493180980) (lf 1152999578523238414) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 237585) (lf 100066497658934) (lf 237585) (lf 237585)) (node (lf 1135011022429913260) (lf 9371783759039157452854) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510321693) (lf 6936615357632695353352) (lf 6510321693) (lf 6510321693)) (node (lf 1153060609606975676) (lf 9002758795676143108132) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 79791760533807327459983364) (lf 3244331) (lf 855775195913764902) (lf 79791760533807327459983364)) (node (lf 59927477755949) (lf 83569326391320) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107132035271) (lf 116011093688332) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 9445777875628221857800) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361898509) (lf 3375457) (lf 8781587024572645507120) (lf 44531361898509)) (node (lf 92487031301390908245950482) (lf 98962489376796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434573) (lf 1153044111160246308) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856716849) (lf 882808885621522444) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893319) (lf 89620398440472) (lf 936856481880997956) (lf 10268893319)) (node (lf 34638710399019) (lf 954849988864278558) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728711) (lf 1099000917242314812) (lf 1728711) (lf 1728711)) (node (lf 8523800679) (lf 6936741465019331723284) (lf 8523800679) (lf 8523800679))) (node (node (lf 29139809902597) (lf 131948912312387) (lf 29139809902597) (lf 29139809902597)) (node (lf 105015911309471) (lf 7822338331533634011208) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826975) (lf 6936714436824497684488) (lf 1826975) (lf 1826975)) (node (lf 9445881521099197104318) (lf 7674638258362913259556) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 90117) (lf 8658083965) (lf 6936777502612443775012) (lf 90117)) (node (lf 88255274414894044026257412) (lf 139651063988320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 8855365006862502707272) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 738665112927502344) (lf 942181) (lf 942181))) (node (node (lf 84122371432583) (lf 3211569) (lf 8781695105466144456742) (lf 84122371432583)) (node (lf 59927477723149) (lf 711652310450946072) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107668906181) (lf 116012436029452) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 765690004797243404) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44533509398543) (lf 3514795) (lf 9003056039848619868208) (lf 44533509398543)) (node (lf 8929061901273753084066) (lf 900819985864507420) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750412305) (lf 950363986120392742) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926084186161) (lf 1098981670956531724) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 12282159239) (lf 83569326448664) (lf 1153029265337188420) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 9372026940224896368670) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826967) (lf 116011228299326) (lf 1826967) (lf 1826967)) (node (lf 2023607) (lf 7010555462912068419604) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1597575) (lf 3227907) (lf 8560145024297365651492) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 79171279880208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 1080980466318442580) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 6494019600652427411464) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3440955) (lf 7231970447087142141994) (lf 2885804043)) (node (lf 11879637135) (lf 1080947480969609240) (lf 11879637135) (lf 11879637135)) (node (lf 15772278987) (lf 950367283044712462) (lf 15772278987) (lf 15772278987)) (node (lf 62129722662957) (lf 765702099425329164) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 114358941237384) (lf 3342701) (lf 9445588747533616136242) (lf 114358941237384)) (node (lf 11363716799950764785684) (lf 918844280247222300) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912858284177) (lf 950367284923760682) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419314385) (lf 140746079174668) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671579283) (lf 109964249595932) (lf 1153055653616320620) (lf 10671579283)) (node (lf 9224227824150619963546) (lf 1144052852273938472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777817) (lf 1153037517043269712) (lf 1777817) (lf 1777817)) (node (lf 8523849851) (lf 9445579723841686962196) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 1098968476817391652) (lf 4630683653)) (node (lf 1400875) (lf 819734303461523472) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 1004393985495842824) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 801715507710803976) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136398098436) (lf 3342661) (lf 9445804915917683802154) (lf 81000834017453136398098436)) (node (lf 1071953479747289230) (lf 94560953106460) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 121510062301381) (lf 950373880517230612) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203907735787) (lf 1044926379994693644) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46730922074117) (lf 3449251) (lf 7674728343549600366652) (lf 46730922074117)) (node (lf 16443154581) (lf 116554675683356) (lf 16443154581) (lf 16443154581)) (node (lf 1728659) (lf 1044957720908464176) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 7674692289463813898254) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 999903581552427150) (lf 139651063988252) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4094009373) (lf 9372080991117006307372) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 747672307484426248) (lf 1728715) (lf 1728715)) (node (lf 70926889492541) (lf 9445804903823055896596) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 9445534697741017825318) (lf 13355786375)) (node (lf 59926672416811) (lf 9372026932528314974224) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874309) (lf 116008409006092) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 8560172030501967134728) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 3424597) (lf 8560145030894435418160) (lf 113810124955787)) (node (lf 11879686289) (lf 954857684640038940) (lf 11879686289) (lf 11879686289)) (node (lf 114912858267791) (lf 950363985986175012) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762366017742) (lf 882802288551657484) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 954862087250813074) (lf 878285499884830736) (lf 1153024867290677308) (lf 954862087250813074)) (node (lf 12819292327) (lf 810734800788160542) (lf 12819292327) (lf 12819292327)) (node (lf 729111) (lf 950363987596787772) (lf 729111) (lf 729111)) (node (lf 16980549861) (lf 7010501419716539875348) (lf 16980549861) (lf 16980549861))) (node (node (lf 10625756948515482959888) (lf 102265520914490) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 1564735) (lf 1144014369366736950) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 6051198663690790535176) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 7010528450110397169700) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 155655) (lf 70926889525345) (lf 801730900873592868) (lf 155655)) (node (lf 125906229436549) (lf 684626314640162832) (lf 125906229436549) (lf 125906229436549)) (node (lf 1144019321196298398) (lf 9372081006510169096264) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 942187) (lf 6272640657369000624136) (lf 942187) (lf 942187))) (node (node (lf 110510650499205) (lf 3227955) (lf 1153012772662771750) (lf 110510650499205)) (node (lf 103915728511141) (lf 8855211858086892765208) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035209) (lf 134154579509260) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960523) (lf 936826793187459084) (lf 7449960523) (lf 7449960523))) (node (node (lf 3288473613) (lf 3260771) (lf 1153018270220910640) (lf 3288473613)) (node (lf 1482805) (lf 100062001020956) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 1044951123167608870) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129454063665) (lf 1153025966801928204) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84122774184073) (lf 1080971123154092056) (lf 9003056057440805912656) (lf 84122774184073)) (node (lf 105016045559979) (lf 100062001020968) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076798002143725928598) (lf 1153037515835310142) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023669) (lf 9002803822876323872788) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1335443) (lf 3318163) (lf 7674728330355460833316) (lf 1335443)) (node (lf 15503515783) (lf 711647908646338576) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 1135039055815114848) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 8560054936911655288840) (lf 1597603) (lf 1597603))) (node (node (lf 13624500363) (lf 3375425) (lf 9445579735936314867754) (lf 13624500363)) (node (lf 16040468623) (lf 774706000279355420) (lf 16040468623) (lf 16040468623)) (node (lf 42336231399437) (lf 1153044109683851278) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 855774093314916364) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114361021636744) (lf 3285391) (lf 9002947954557074407474) (lf 114361021636744)) (node (lf 12148170901) (lf 1135017065582231580) (lf 12148170901) (lf 12148170901)) (node (lf 132505178579089) (lf 122606955888682) (lf 132505178579089) (lf 132505178579089)) (node (lf 1153054011731804368) (lf 7674584203072756809742) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12550627467) (lf 116559171977244) (lf 12550627467) (lf 12550627467)) (node (lf 4094124085) (lf 7527109346167288709164) (lf 4094124085) (lf 4094124085)) (node (lf 614427) (lf 1099005866588143720) (lf 614427) (lf 614427)) (node (lf 16980599027) (lf 8560172037099036901396) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221568645) (lf 3178773) (lf 6494019617145101828134) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 900799096754339856) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670170696942895236) (lf 950362884595482632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 7231970428395444469768) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370651179753903570950) (lf 3457353) (lf 7674647272159237783600) (lf 81605370651179753903570950)) (node (lf 1450033) (lf 109955994943516) (lf 1450033) (lf 1450033)) (node (lf 120960239378634) (lf 1098994317488193556) (lf 120960239378634) (lf 120960239378634)) (node (lf 132507192058063) (lf 846770192460890124) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 9002893916859104002108) (lf 83417800140907063963435012)) (node (lf 134702322458773) (lf 131948912312348) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 1099000916437008432) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 64329148440629) (lf 7674701296663068655630) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 6509813789) (lf 13087014952) (lf 6509813789) (lf 6509813789)) (node (lf 68723570810909) (lf 9297996781644673400884) (lf 68723570810909) (lf 68723570810909)) (node (lf 1663131) (lf 855758700151930888) (lf 1663131) (lf 1663131)) (node (lf 141304224768245) (lf 6567788577942053109796) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 8560136018197622521894) (lf 13356032135)) (node (lf 33538124898317) (lf 810731499300290584) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485877828) (lf 116009885581324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 936823496532164616) (lf 1908841) (lf 1908841))) (node (node (lf 13892706439) (lf 3359063) (lf 9445588746434104508464) (lf 13892706439)) (node (lf 131953275011216) (lf 1144008871808172060) (lf 131953275011216) (lf 131953275011216)) (node (lf 8191291231262545068174) (lf 1044951123033391140) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946257) (lf 1071953475719790604) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 878288798419763216) (lf 9445615775728450175038) (lf 1237015)) (node (lf 12282405017) (lf 837756398552432670) (lf 12282405017) (lf 12282405017)) (node (lf 974871) (lf 950373883201585212) (lf 974871) (lf 974871)) (node (lf 16443416757) (lf 9002749779680795328532) (lf 16443416757) (lf 16443416757))) (node (node (lf 417827) (lf 1135017070347386952) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 927843784262795322) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 7674512142180183867400) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186097745982) (lf 8781415881189735350308) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1106053) (lf 17249067261) (lf 7231970443788607258660) (lf 1106053)) (node (lf 1026919682161262724) (lf 774698303697944592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 516145) (lf 1080976068271931468) (lf 516145) (lf 516145)) (node (lf 1925349) (lf 7010510420318724866056) (lf 1925349) (lf 1925349))) (node (node (lf 900799099506311300) (lf 3391797) (lf 7231916403891613597738) (lf 900799099506311300)) (node (lf 103365905588394) (lf 9297996766251510611992) (lf 103365905588394) (lf 103365905588394)) (node (lf 8560262138234951729288) (lf 950349690858405902) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 1152999578522468364) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435957257) (lf 3211625) (lf 7674692309255023198258) (lf 5435957257)) (node (lf 29140480991253) (lf 900822184887795740) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192777) (lf 1098994318696153126) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279995991730552880) (lf 1071971067906097164) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 119307280490633) (lf 107212987154460) (lf 1153035862406955088) (lf 119307280490633)) (node (lf 138001394393267) (lf 112156629106728) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288969) (lf 116011630952516) (lf 6510288969) (lf 6510288969)) (node (lf 2105589) (lf 7674647256766074994708) (lf 2105589) (lf 2105589)))) (node (node (node (lf 872488965) (lf 3227913) (lf 936838889694953508) (lf 872488965)) (node (lf 57727112241189) (lf 9371657637358869921808) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 116009886015530) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 7674638242969750470664) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143965709) (lf 3506497) (lf 936842188229836842) (lf 42333143965709)) (node (lf 12819193999) (lf 900806791724777500) (lf 12819193999) (lf 12819193999)) (node (lf 59928820162573) (lf 950356288330924052) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824868412175078228012) (lf 90167201529868) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10403094675) (lf 3441009) (lf 1098976173398786098) (lf 10403094675)) (node (lf 99517816152213) (lf 112156629106716) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080978823360118928) (lf 1153044111562899498) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1153054011328954544) (lf 7674593210272011567118) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 4093878285) (lf 6442999836) (lf 4093878285) (lf 4093878285)) (node (lf 33539064504349) (lf 7822338316140471222316) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810643) (lf 140751649374316) (lf 1810643) (lf 1810643)) (node (lf 17114816747) (lf 9002947938064399990804) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 882795696851320965) (lf 3424537) (lf 765703203366191142) (lf 882795696851320965)) (node (lf 15772000427) (lf 9371864802941729341456) (lf 15772000427) (lf 15772000427)) (node (lf 6912794631) (lf 950373879711924232) (lf 6912794631) (lf 6912794631)) (node (lf 7449944167) (lf 8781496930589865377800) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956875) (lf 3359055) (lf 9445534703238575964208) (lf 9731956875)) (node (lf 3288702993) (lf 6442778652) (lf 3288702993) (lf 3288702993)) (node (lf 61028331806735) (lf 1004393987374891044) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194319) (lf 1044928579017981964) (lf 16175194319) (lf 16175194319))) (node (node (lf 117108257235091) (lf 3359103) (lf 8781587031169715273788) (lf 117108257235091)) (node (lf 11437260579116744491030) (lf 1144046255204073500) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134704470204565) (lf 1004407182454145074) (lf 134704470204565) (lf 134704470204565)) (node (lf 64328208916533) (lf 9003056021156922195982) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 794655) (lf 98966986031156) (lf 794655) (lf 794655)) (node (lf 139100906021037) (lf 1135006070466150452) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321749) (lf 74774038544392) (lf 6510321749) (lf 6510321749)) (node (lf 141304224522429) (lf 8560036937906308562980) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 40134926016521) (lf 3326247) (lf 9445579733737291612198) (lf 40134926016521)) (node (lf 26941055082509) (lf 918817891967795224) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485861384) (lf 122607358050316) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807456308923179341512744) (lf 1044909887589253128) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9346855575561) (lf 3391835) (lf 9445615768031868780592) (lf 9346855575561)) (node (lf 63225878470707) (lf 918833285130780700) (lf 63225878470707) (lf 63225878470707)) (node (lf 1712209) (lf 1071972720797663268) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 97863783038988) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691175943) (lf 89619862126608) (lf 9445777905315035807806) (lf 3691175943)) (node (lf 12215287960) (lf 918821191845249054) (lf 12215287960) (lf 12215287960)) (node (lf 1777863) (lf 122608163848252) (lf 1777863) (lf 1777863)) (node (lf 9298262528114529304756) (lf 8560036929110215540756) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1466531) (lf 116559172075604) (lf 1466531) (lf 1466531)) (node (lf 69823216705591) (lf 1135009369001033786) (lf 69823216705591) (lf 69823216705591)) (node (lf 1040479) (lf 6272631650169745866760) (lf 1040479) (lf 1040479)) (node (lf 141304358887615) (lf 6936768495413189017636) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1597573) (lf 141304291885296) (lf 8781496945983028166692) (lf 1597573)) (node (lf 56628540153895) (lf 900799095143366672) (lf 56628540153895) (lf 56628540153895)) (node (lf 1056817) (lf 9372026965513663807564) (lf 1056817) (lf 1056817)) (node (lf 1925351) (lf 747672312182259720) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3408183) (lf 9445525692740786323498) (lf 1138699)) (node (lf 12819243179) (lf 918817893310365720) (lf 12819243179) (lf 12819243179)) (node (lf 5302231115) (lf 950357387439915022) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930667) (lf 846758097832804364) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 114908697059465) (lf 3178861) (lf 9445579740334361378866) (lf 114908697059465)) (node (lf 64325524299813) (lf 102261024309276) (lf 64325524299813) (lf 64325524299813)) (node (lf 101553901283135817486237712) (lf 950362886877184042) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074417) (lf 1099005860212703244) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269787) (lf 100066497314844) (lf 1153049056546488424) (lf 1269787)) (node (lf 138001260109995) (lf 138546787385384) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777877) (lf 1044951125986181200) (lf 1777877) (lf 1777877)) (node (lf 2105561) (lf 9445534687845413175316) (lf 2105561) (lf 2105561)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 8781695104366632828964) (lf 1409392645)) (node (lf 26940786647049) (lf 774698307187736592) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713432342661) (lf 950340894362599432) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 9445525674049088651272) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000833945388945089052676) (lf 3195205) (lf 9445777894319919530026) (lf 81000833945388945089052676)) (node (lf 16040583335) (lf 86867861291036) (lf 16040583335) (lf 16040583335)) (node (lf 100344827885064449117683724) (lf 1004406080929234964) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438324303) (lf 765703198936973324) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 7674701321951836094524) (lf 7748434236364146507923)) (node (lf 12685058197) (lf 113256140750876) (lf 12685058197) (lf 12685058197)) (node (lf 696403) (lf 1004406082808283184) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 7674638246268285353998) (lf 16846332147) (lf 16846332147))) (node (node (lf 4228112399) (lf 138549404860444) (lf 4228112399) (lf 4228112399)) (node (lf 68723570860061) (lf 1080958476085887020) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827027) (lf 1153055659186454644) (lf 1827027) (lf 1827027)) (node (lf 9372081034555501134010) (lf 9003056024455457079316) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 2617368583) (lf 3178785) (lf 9445525690541763067942) (lf 2617368583)) (node (lf 1417261) (lf 1080943082923098128) (lf 1417261) (lf 1417261)) (node (lf 15503843527) (lf 116007604420616) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 8560145008904202862600) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671497359) (lf 3211601) (lf 846773494217146416) (lf 10671497359)) (node (lf 7583703081) (lf 810742494416699420) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644900102929432590) (lf 1004399484933111844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452495) (lf 1153014971685486604) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136316053) (lf 3473791) (lf 9003056046445689634876) (lf 117110136316053)) (node (lf 12819292339) (lf 86867861372958) (lf 12819292339) (lf 12819292339)) (node (lf 9002984002601856041108) (lf 1071972721737187378) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724936101521842143284) (lf 6125057704176870785044) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 794653) (lf 100062001127478) (lf 794653) (lf 794653)) (node (lf 138551150198964) (lf 927841585239539766) (lf 138551150198964) (lf 138551150198964)) (node (lf 6241820749) (lf 7010402333927667777544) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 9445480653445977653284) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 79791760605864921497911300) (lf 3260715) (lf 9002866883166711824422) (lf 79791760605864921497911300)) (node (lf 59926672416781) (lf 1080947480969052184) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614601) (lf 122608163454988) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 1098953083654602760) (lf 15638257865) (lf 15638257865))) (node (node (lf 1140973577) (lf 3408225) (lf 9002947953457562779696) (lf 1140973577)) (node (lf 92487031319405306755432466) (lf 1080962874132037660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523155985) (lf 950352991003951142) (lf 44535523155985) (lf 44535523155985)) (node (lf 70926084186217) (lf 936852081955274764) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12282175639) (lf 107212584484888) (lf 9445669822222513602628) (lf 12282175639)) (node (lf 33539064487979) (lf 1080950779504492574) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 1153037515701092412) (lf 2023635) (lf 2023635)) (node (lf 8523800631) (lf 765693307761541140) (lf 8523800631) (lf 8523800631))) (node (node (lf 88253503491431971867082756) (lf 138549404860512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866551) (lf 918844281589432392) (lf 140200551866551) (lf 140200551866551)) (node (lf 8657838161) (lf 7010501413119470108680) (lf 8657838161) (lf 8657838161)) (node (lf 9445881518900173848766) (lf 8560081973902582349860) (lf 9445881518900173848766) (lf 9445881518900173848766)))))) (node (node (node (node (node (lf 155653) (lf 70927023743073) (lf 7010564478907416199204) (lf 155653)) (node (lf 99517413499013) (lf 1144052856904466556) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 1080973869248675912) (lf 17114325175) (lf 17114325175)) (node (lf 827459) (lf 8781388844198808289288) (lf 827459) (lf 827459))) (node (node (lf 110510650499207) (lf 3326257) (lf 9003056034351061729318) (lf 110510650499207)) (node (lf 97318390292645) (lf 9297870665461944008728) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502109321) (lf 127557509644300) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925227) (lf 792711602964119564) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 3539297) (lf 9445777897618454413360) (lf 1140957193)) (node (lf 8929043885775664726162) (lf 918834384642424860) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434513) (lf 1004407181648838694) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722499121) (lf 1153024867290284044) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1253401) (lf 89620398997528) (lf 9445831951809099235396) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 918828887084204072) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023623) (lf 122608298065982) (lf 2023623) (lf 2023623)) (node (lf 17114783987) (lf 7231916391796985692180) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1204363) (lf 3252619) (lf 855774096402137124) (lf 1204363)) (node (lf 10847144912192639614982) (lf 1080943082922541072) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1614019) (lf 1135023662652194900) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 6936741458422261956616) (lf 1925283) (lf 1925283))) (node (node (lf 5033517067) (lf 3506491) (lf 7674692304856976687146) (lf 5033517067)) (node (lf 16040468647) (lf 1134990677303361560) (lf 16040468647) (lf 16040468647)) (node (lf 13893197963) (lf 1044951121556996110) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930637) (lf 792723697592205324) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 936845489248256136) (lf 3162479) (lf 8560172053591711318066) (lf 936845489248256136)) (node (lf 11363716799950764670996) (lf 927851479636181020) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 132505178595473) (lf 950373881993625642) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419314353) (lf 1153052355081388044) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671579275) (lf 112161125400604) (lf 9445831974898843418734) (lf 10671579275)) (node (lf 9224218816401005428890) (lf 7527082324569524437036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761931) (lf 1153044114113036368) (lf 761931) (lf 761931)) (node (lf 8389615675) (lf 8560145015501272629268) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 1153011673151143972) (lf 4630814725)) (node (lf 10994520700901422022666) (lf 837748701971038224) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8412670172896167502018) (lf 950352988990685192) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 9002812823478508863496) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3375433) (lf 9445831937515448074282) (lf 1171471)) (node (lf 1071961176731369614) (lf 98959536488476) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 990906280989769924) (lf 1044951121959649300) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507192090831) (lf 91266713174028) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801155093) (lf 3187075) (lf 8560172059089269456956) (lf 46732801155093)) (node (lf 103915996881045) (lf 1080980466318344220) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 116010288775216) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8560136005003482988558) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 89620801650718) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 819754094670823476) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 765686706262343688) (lf 2056403) (lf 2056403)) (node (lf 68727329366077) (lf 9445831925420820168724) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 7010609516003201613862) (lf 11208351879)) (node (lf 33538124898341) (lf 711652306021744664) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 116009482878988) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 882780301003620360) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 3473749) (lf 855780693471903792) (lf 13892706443)) (node (lf 16174686381) (lf 94564442800156) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967695) (lf 1004407181514620964) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 936845484885409804) (lf 1974385) (lf 1974385))) (node (node (lf 7822230218758660702340) (lf 89619861569552) (lf 9003083068043453907004) (lf 7822230218758660702340)) (node (lf 12282290327) (lf 6863008537417445982238) (lf 12282290327) (lf 12282290327)) (node (lf 679959) (lf 1004407183125233724) (lf 679959) (lf 679959)) (node (lf 16980549845) (lf 7674584206371291693076) (lf 16980549845) (lf 16980549845))) (node (node (lf 303139) (lf 107214866743354) (lf 303139) (lf 303139)) (node (lf 4228341815) (lf 9298059835337991585850) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 6567707497755597504520) (lf 8389369885) (lf 8389369885)) (node (lf 70927023726655) (lf 7674611236765148987428) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 155659) (lf 8658067569) (lf 9002812838871671652388) (lf 155659)) (node (lf 810742502000967812) (lf 8855121781696298680336) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228358193) (lf 927853679867445324) (lf 4228358193) (lf 4228358193)) (node (lf 876611) (lf 6494001586253917896712) (lf 876611) (lf 876611))) (node (node (lf 110511187370117) (lf 3277107) (lf 9445831935316424818726) (lf 110511187370117)) (node (lf 846773498580123812) (lf 810731502253277208) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8560262142083443769540) (lf 140751649374220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 1044913185854963724) (lf 7449960491) (lf 7449960491))) (node (node (lf 5435957261) (lf 3309923) (lf 9445804919216218685488) (lf 5435957261)) (node (lf 33538661834789) (lf 1080963973643681820) (lf 33538661834789) (lf 33538661834789)) (node (lf 62128917192781) (lf 1044957720237375526) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926083956785) (lf 107759387836428) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10268893333) (lf 1135014318682636312) (lf 9445777915210640457808) (lf 10268893333)) (node (lf 105016045559963) (lf 102261024309288) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288981) (lf 1153044112905076798) (lf 6510288981) (lf 6510288981)) (node (lf 2105591) (lf 9445525680646158417940) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597587) (lf 3350935) (lf 8560172045895129923620) (lf 1597587)) (node (lf 1035927981061849222) (lf 6715326490739862650896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 1144046255204073568) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 765686710691774472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 909820593553129611) (lf 3408193) (lf 855777394937020458) (lf 909820593553129611)) (node (lf 12819194023) (lf 810734797835190300) (lf 12819194023) (lf 12819194023)) (node (lf 59928551710733) (lf 950349691261059092) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630988) (lf 882795691481792524) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1204243) (lf 3309935) (lf 1044932977333436466) (lf 1204243)) (node (lf 16443154611) (lf 1144024264971190300) (lf 16443154611) (lf 16443154611)) (node (lf 132505178546321) (lf 1071972721200316458) (lf 132505178546321) (lf 132505178546321)) (node (lf 1153054011731804336) (lf 8560027918612425900046) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 837756402512576650) (lf 116561319460892) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094124077) (lf 837764095133827116) (lf 4094124077) (lf 4094124077)) (node (lf 1007643) (lf 1153049062116687976) (lf 1007643) (lf 1007643)) (node (lf 16980599019) (lf 882786898073387028) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074183301) (lf 3227925) (lf 6936741474914936373286) (lf 11074183301)) (node (lf 10994736881380117200906) (lf 8855337954478412857360) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8412670172895966150788) (lf 950363984107126792) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 7674692286165279014920) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593089371192508422) (lf 3375437) (lf 8560090987698906873904) (lf 9961593089371192508422)) (node (lf 3288703017) (lf 112155286634524) (lf 3288703017) (lf 3288703017)) (node (lf 120960038027460) (lf 1153037513016737812) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194343) (lf 855777391849848844) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980840614172431630340) (lf 3441021) (lf 9445615774628938547260) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 138546787385372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 1153044111965552688) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329300565) (lf 936826795067047950) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 253977) (lf 94568939520044) (lf 253977) (lf 253977)) (node (lf 95509714816837451367415836) (lf 7822338320538517733428) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 2056347) (lf 882780298318807048) (lf 2056347) (lf 2056347)) (node (lf 141304224768189) (lf 6936723459416915230756) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 7305658333200028598407) (lf 3227943) (lf 846767996659007526) (lf 7305658333200028598407)) (node (lf 59927477723179) (lf 819738698689249304) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135164195684672269221896) (lf 122606955347980) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 8781587002582412951560) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892837519) (lf 3424599) (lf 7674728336952530599984) (lf 13892837519)) (node (lf 1466419) (lf 819754091852234780) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 1044957720103157796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946225) (lf 1098975073886666764) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3691192343) (lf 89619861667856) (lf 1044939574403203134) (lf 3691192343)) (node (lf 1499317) (lf 9371783745845017919518) (lf 1499317) (lf 1499317)) (node (lf 103367511432038938879508502) (lf 1044951124644003900) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664461525) (lf 9445471637450629873684) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351843) (lf 927853686511222860) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 954865382027067450) (lf 8523341879) (lf 8523341879)) (node (lf 138553297895628) (lf 666607518889443336) (lf 138553297895628) (lf 138553297895628)) (node (lf 115457138711701987074490430) (lf 9002776810074652622884) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1138821) (lf 141304359002353) (lf 7674692301558441803812) (lf 1138821)) (node (lf 8412526040113556504708) (lf 810727101253779472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1056831) (lf 1135019264605683788) (lf 1056831) (lf 1056831)) (node (lf 1990885) (lf 7231871349203642138632) (lf 1990885) (lf 1990885))) (node (node (lf 900803497552822404) (lf 3424565) (lf 8560081977201117233194) (lf 900803497552822404)) (node (lf 103365704237220) (lf 7822320290746845429784) (lf 103365704237220) (lf 103365704237220)) (node (lf 8560262142083443769480) (lf 950350790370050062) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846250155) (lf 738671705165299724) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398537) (lf 3228009) (lf 8560136024794692288562) (lf 44533509398537)) (node (lf 64324987412517) (lf 918836583665713180) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 950356289807319082) (lf 53331750363153) (lf 53331750363153)) (node (lf 111225898279994892218925104) (lf 1153035862406725644) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14563877013) (lf 13086556188) (lf 9445831958406169002064) (lf 14563877013)) (node (lf 103916399583387) (lf 1080976068271767592) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288921) (lf 1071972722945146948) (lf 6510288921) (lf 6510288921)) (node (lf 2007273) (lf 8560090972305744085012) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 9002947946860493013028) (lf 1409359877)) (node (lf 26940786663433) (lf 927820693310341136) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 116007603634184) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 8560081958509419560968) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 3522881) (lf 9445669807928862441514) (lf 42334217707533)) (node (lf 16040583339) (lf 918821190502694940) (lf 16040583339) (lf 16040583339)) (node (lf 59928551661581) (lf 1004399483859370004) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623227781164) (lf 1071946878649925644) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12013707411) (lf 3457393) (lf 1153019369732538418) (lf 12013707411)) (node (lf 134702322573477) (lf 1080976068271767580) (lf 134702322573477) (lf 134702322573477)) (node (lf 1080978823360086160) (lf 950357389721616432) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1990771) (lf 7674611224670521081870) (lf 1990771) (lf 1990771))) (node (node (lf 33537050976269) (lf 13087014940) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 8855355984270085161004) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810635) (lf 1099009165123027054) (lf 1810635) (lf 1810635)) (node (lf 17114816699) (lf 9445669795834234535956) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1105927) (lf 3391773) (lf 6936768496512700645414) (lf 1105927)) (node (lf 102815948431499) (lf 927820694518611984) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893181639) (lf 1004417075240370184) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 9002857859474782650376) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365063) (lf 3408207) (lf 7231970450385677025328) (lf 87420906365063)) (node (lf 7583703085) (lf 131948911853596) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465414) (lf 950352990869733412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485263) (lf 93465736462348) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136283283) (lf 3383707) (lf 9445669817824467091516) (lf 117110136283283)) (node (lf 11437512784544503578662) (lf 1144052852273938460) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002018649834406084) (lf 950367285460631602) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936101522781798452) (lf 9445777878926756741134) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 237593) (lf 98962489499700) (lf 237593) (lf 237593)) (node (lf 139100905971885) (lf 1144013269855109172) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321741) (lf 1152996279987568648) (lf 6510321741) (lf 6510321741)) (node (lf 139104664395965) (lf 747687705345048612) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 7231979452087373643814) (lf 40134926082057)) (node (lf 59926672416805) (lf 927825091356753944) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614661) (lf 116010422517772) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282128667113555558440) (lf 8781695088973470040072) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1140973581) (lf 3490139) (lf 8560226095687728234544) (lf 1140973581)) (node (lf 92484965266054652776169490) (lf 927840484519739420) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523156041) (lf 1098994318561935396) (lf 44535523156041) (lf 44535523156041)) (node (lf 70926084202577) (lf 1153019369732063244) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10268893331) (lf 79171280199696) (lf 1153025966802305086) (lf 10268893331)) (node (lf 1531963) (lf 8855355976573503766558) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 1071972722408276028) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 747678909252026388) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 116554675683395) (lf 1351717) (lf 1351717)) (node (lf 69823216705567) (lf 1144016568389992506) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 6493992579054663139336) (lf 1827023) (lf 1827023)) (node (lf 9445881521099734106334) (lf 7010555471708161441828) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 9002857874867945439268) (lf 1138823)) (node (lf 10846928731713944436742) (lf 918813493921284112) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1441222253663977520) (lf 9372081008709192351820) (lf 1441222253663977520) (lf 1441222253663977520)) (node (lf 1990887) (lf 8781397851398063046664) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3424567) (lf 801734199408476202) (lf 1006739467)) (node (lf 11879669903) (lf 8855355973274968883224) (lf 11879669903) (lf 11879669903)) (node (lf 13893214411) (lf 950362884998135822) (lf 13893214411) (lf 13893214411)) (node (lf 62129722712109) (lf 81371108376588) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 114910844559503) (lf 3195245) (lf 8560145031993947045938) (lf 114910844559503)) (node (lf 64325524299797) (lf 1080966172666970140) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858317001) (lf 1004406082405629994) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419363537) (lf 1153049056546455564) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3959660571) (lf 107214597963804) (lf 9445831971600308535400) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 139646433230888) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564368537) (lf 116012436258896) (lf 14564368537) (lf 14564368537)) (node (lf 1908953) (lf 8560136008302017871892) (lf 1908953) (lf 1908953)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 9003056033251550101540) (lf 2483134469)) (node (lf 57727649128485) (lf 810727104206766096) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377215173) (lf 950349690455752712) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 6936777487219280986120) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 3227973) (lf 1071950177185398826) (lf 81000834017446539126980612)) (node (lf 16040386703) (lf 1080950779503951900) (lf 16040386703) (lf 16040386703)) (node (lf 100344827939109294114947084) (lf 950363984912433172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438291535) (lf 792724797103849484) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220629) (lf 3277173) (lf 8560145037491505184828) (lf 1220629)) (node (lf 16443220149) (lf 1080977167783411740) (lf 16443220149) (lf 16443220149)) (node (lf 1745107) (lf 950363986791481392) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 9445525677347623534606) (lf 16443662515) (lf 16443662515))) (node (node (lf 999886538786652302) (lf 138546787147804) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074925) (lf 1135001672419639340) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 1153055659991761012) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 9445777882225291624468) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 7010564480006927826982) (lf 9597689991)) (node (lf 26941055131685) (lf 1134986279256850448) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893165191) (lf 1071972718918615048) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 855758703239348232) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124972175) (lf 3244369) (lf 8781496952580097933360) (lf 113810124972175)) (node (lf 62125695639569) (lf 819749693805658140) (lf 62125695639569) (lf 62125695639569)) (node (lf 100949364644899552838074382) (lf 950357388916310052) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718439) (lf 801737494051029004) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283269) (lf 3506559) (lf 9445777904215524180028) (lf 117110136283269)) (node (lf 12282388647) (lf 7527046288075924013086) (lf 12282388647) (lf 12282388647)) (node (lf 9003002017000365523092) (lf 1098994319501459506) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549875) (lf 6493992585651732906004) (lf 16980549875) (lf 16980549875))) (node (node (lf 204817) (lf 107214598307894) (lf 204817) (lf 204817)) (node (lf 138551150198956) (lf 954863183003811894) (lf 138551150198956) (lf 138551150198956)) (node (lf 8389369941) (lf 7674485120582419595272) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606779068) (lf 6494019616045590200356) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 79791760605869319544422404) (lf 3309867) (lf 9445588740936546369574) (lf 79791760605869319544422404)) (node (lf 33538124849165) (lf 1134990677302804504) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595147913) (lf 116011227922444) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145189) (lf 1152996279988355080) (lf 16175145189) (lf 16175145189))) (node (node (lf 26939175854089) (lf 3440993) (lf 9445669811227397324848) (lf 26939175854089)) (node (lf 102816485367955) (lf 1135006070465789980) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412361) (lf 1004399485067329574) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 1044938474622779404) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546515) (lf 878301993096364056) (lf 1044942872938086468) (lf 10671546515)) (node (lf 33539064487963) (lf 1134993975838244894) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728663) (lf 1153044112770859068) (lf 1728663) (lf 1728663)) (node (lf 2023667) (lf 9445498659048394145812) (lf 2023667) (lf 2023667))) (node (node (lf 88255274414894044227608610) (lf 138551552344160) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 8855355999663247949896) (lf 12819325087) (lf 12819325087)) (node (lf 106390194929471084095537232) (lf 7231862342004387381256) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9408965512754617893054) (lf 792723701618835492) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 548869) (lf 8658083953) (lf 7674647265562168016932) (lf 548869)) (node (lf 125906229502117) (lf 684626310076760080) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551833759) (lf 1135017065582428232) (lf 140200551833759) (lf 140200551833759)) (node (lf 876647) (lf 9002749773083725561864) (lf 876647) (lf 876647))) (node (node (lf 110511187370119) (lf 3162419) (lf 9445777892120896274470) (lf 110511187370119)) (node (lf 103915728511147) (lf 83569326489624) (lf 103915728511147) (lf 103915728511147)) (node (lf 128106595131529) (lf 14160855052) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 846754799297871884) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175837705) (lf 3162467) (lf 1071953475720282160) (lf 26939175837705)) (node (lf 8929061900174174208146) (lf 927841584031383580) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750395977) (lf 950367284655325222) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084153425) (lf 936853181466918924) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1677893641) (lf 83569326710808) (lf 1044949470007853136) (lf 1677893641)) (node (lf 94905178124558541550600218) (lf 94564442800168) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1630359) (lf 1098994320306765886) (lf 1630359) (lf 1630359)) (node (lf 17114783975) (lf 7674638249566820237332) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335435) (lf 3260675) (lf 9002866882067200196644) (lf 1335435)) (node (lf 12282290311) (lf 1134986279256293392) (lf 12282290311) (lf 12282290311)) (node (lf 1630403) (lf 1144030862041153620) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 7231889363602151653384) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3244349) (lf 8560136020396645777450) (lf 11476787339)) (node (lf 12819243151) (lf 1143997876692320280) (lf 12819243151) (lf 12819243151)) (node (lf 8634004080183119200394) (lf 1071972719321268238) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930605) (lf 801730896981164044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114361021636750) (lf 3211631) (lf 882803390747803698) (lf 114361021636750)) (node (lf 12685058227) (lf 109957605818396) (lf 12685058227) (lf 12685058227)) (node (lf 132505178579145) (lf 1044951123436044330) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789224625) (lf 1153055653616320524) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550660251) (lf 112163272884252) (lf 12550660251) (lf 12550660251)) (node (lf 9224227823600260169882) (lf 810742497369554988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761883) (lf 127557509677160) (lf 761883) (lf 761883)) (node (lf 8523833403) (lf 9002866873271107174420) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10000343173) (lf 3293455) (lf 9445804912619148918820) (lf 10000343173)) (node (lf 10994736881380184383522) (lf 9371783738148436525072) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7822338331541218279556) (lf 950356287525617672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 9445534681248343408648) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789811215) (lf 3408201) (lf 6936777509209513541680) (lf 43432789811215)) (node (lf 1071961176731336846) (lf 100059182333980) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 990906280989769924) (lf 116008409726996) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16175194347) (lf 792726996127137804) (lf 16175194347) (lf 16175194347))) (node (node (lf 46731190509573) (lf 3219847) (lf 882808888305942588) (lf 46731190509573)) (node (lf 134702859460773) (lf 1135023662652096540) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610133) (lf 122607358541872) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329415253) (lf 846754802519474190) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2080612377) (lf 107212987695134) (lf 2080612377) (lf 2080612377)) (node (lf 8389107741) (lf 7527109350565335220276) (lf 8389107741) (lf 8389107741)) (node (lf 1728667) (lf 792708304429219848) (lf 1728667) (lf 1728667)) (node (lf 114852675792889672658288700) (lf 6272640672762163413028) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 7231970444888118886438) (lf 13355835527)) (node (lf 24741897609229) (lf 83565568294936) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 122606552645644) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 9445615746041636225032) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 3490133) (lf 8781505959779352690736) (lf 10671480967)) (node (lf 16174686353) (lf 1080958476085461020) (lf 16174686353) (lf 16174686353)) (node (lf 131405532684431) (lf 950367284521107492) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 1044931877552914444) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087049461892) (lf 79169333723152) (lf 9445804925813288452156) (lf 954862087049461892)) (node (lf 135801968418983) (lf 819742000042917918) (lf 135801968418983) (lf 135801968418983)) (node (lf 974919) (lf 950367286131720252) (lf 974919) (lf 974919)) (node (lf 16980549813) (lf 8560027921910960783380) (lf 16980549813) (lf 16980549813))) (node (node (lf 319523) (lf 918844288233209928) (lf 319523) (lf 319523)) (node (lf 4228341791) (lf 918836585008037946) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 6936642379230459625480) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634747998) (lf 8560054952304818077732) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 548883) (lf 8658067553) (lf 9445534696641506197540) (lf 548883)) (node (lf 1026919682631049378) (lf 711647907975233552) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 516157) (lf 8855365009061525962828) (lf 516157) (lf 516157)) (node (lf 106994141370981130044981282) (lf 6567788562548890320904) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187435657) (lf 3309875) (lf 6567833617236861780010) (lf 110511187435657)) (node (lf 846773498580123812) (lf 819738701508034584) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7969930299079227113608) (lf 140752454680588) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 78072573444108) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398541) (lf 3342691) (lf 9445831940813982957616) (lf 44533509398541)) (node (lf 33538661834773) (lf 1135007169977434140) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750395921) (lf 116009617686566) (lf 53331750395921) (lf 53331750395921)) (node (lf 111225898279995991999184944) (lf 1153029265336860684) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10268893321) (lf 1144021517937393688) (lf 1071971067906326608) (lf 10268893321)) (node (lf 103916399648939) (lf 954873077803057192) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385289) (lf 950373883738456132) (lf 5973385289) (lf 5973385289)) (node (lf 2023657) (lf 6936777493816350752788) (lf 2023657) (lf 2023657)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 882795694166409252) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 6862900443329807499280) (lf 26940786663461) (lf 26940786663461)) (node (lf 55531042054213) (lf 1144052852273938528) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 6936768480020026228744) (lf 1876069) (lf 1876069))) (node (node (lf 42332338626571) (lf 3440961) (lf 9445588743135569625130) (lf 42332338626571)) (node (lf 11476983951) (lf 819741997224149020) (lf 11476983951) (lf 11476983951)) (node (lf 59928820162629) (lf 950350790772703252) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630956) (lf 936838887815544844) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3422724115) (lf 3342703) (lf 8781695112063214223410) (lf 3422724115)) (node (lf 103915996995749) (lf 927853678659469340) (lf 103915996995749) (lf 103915996995749)) (node (lf 1080978823360118984) (lf 1098994318964588586) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1085498367650955440) (lf 738668411462385678) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1946329101) (lf 6442737692) (lf 1946329101) (lf 1946329101)) (node (lf 4094124061) (lf 9297996777246626889772) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608356753915930) (lf 130856044576876) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980598971) (lf 9445615752638705991700) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 7010528451209908797478) (lf 13221666949)) (node (lf 12550774955) (lf 918813495263854608) (lf 12550774955) (lf 12550774955)) (node (lf 1630279) (lf 1004407179635572744) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8560136001704948105224) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593097067841052682) (lf 3391821) (lf 801737497943359536) (lf 9961593097067841052682)) (node (lf 26941055115281) (lf 113254932480028) (lf 26941055115281) (lf 26941055115281)) (node (lf 120960239378628) (lf 1153044110086504468) (lf 120960239378628) (lf 120960239378628)) (node (lf 140203907735759) (lf 882798990016725004) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 83418980840616371454885892) (lf 3473789) (lf 8560226102284798001212) (lf 83418980840616371454885892)) (node (lf 1499191) (lf 139646433230876) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 950362887414054962) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329300533) (lf 8781587005880947834894) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 6509813785) (lf 94564442988588) (lf 6509813785) (lf 6509813785)) (node (lf 103916399665325) (lf 954862083492184116) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956932425629850) (lf 936823494652559368) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719069) (lf 7010510435711887654948) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1122313) (lf 3260711) (lf 8781496947082539794470) (lf 1122313)) (node (lf 59926403964941) (lf 837753097467166744) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754491495030974873608) (lf 96762593673228) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13282160193960349040712) (lf 9002947931467330224136) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7600770206283894702214) (lf 3473751) (lf 8560172052492199690288) (lf 7600770206283894702214)) (node (lf 32439284441139) (lf 837768490630152220) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125265038) (lf 116009483468836) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084202601) (lf 1153018270220419084) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 3691175955) (lf 878304191582781456) (lf 8781695118660283990078) (lf 3691175955)) (node (lf 1499289) (lf 900806793335734302) (lf 1499289) (lf 1499289)) (node (lf 1777875) (lf 1044957721713770556) (lf 1777875) (lf 1777875)) (node (lf 139104664461493) (lf 7010510426915794632724) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1368227) (lf 112163273048140) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 9298113878533520130106) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 9002677715489687502856) (lf 794719) (lf 794719)) (node (lf 115457101795695841518534718) (lf 9445498667844487168036) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 17249067249) (lf 8560136017098110894116) (lf 1204357)) (node (lf 1368103) (lf 819734300642738192) (lf 1368103) (lf 1368103)) (node (lf 499761) (lf 1144026463994642508) (lf 499761) (lf 499761)) (node (lf 1876163) (lf 7674593206973476683784) (lf 1876163) (lf 1876163))) (node (node (lf 900803498022609030) (lf 3506485) (lf 792727000153718826) (lf 900803498022609030)) (node (lf 103365905588388) (lf 900803494800850968) (lf 103365905588388) (lf 103365905588388)) (node (lf 8560262142083443753096) (lf 950352989393338382) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 765693303332175884) (lf 15772246187) (lf 15772246187))) (node (node (lf 5436219409) (lf 3309929) (lf 846774593728774194) (lf 5436219409)) (node (lf 64324987412501) (lf 927843783054671900) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843385361) (lf 1004399485335765034) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363561) (lf 127550597431308) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14563877001) (lf 98966985670684) (lf 1071984262045859944) (lf 14563877001)) (node (lf 138001394393259) (lf 116554675683368) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973286937) (lf 1098994320709419076) (lf 5973286937) (lf 5973286937)) (node (lf 2007257) (lf 801722104780570644) (lf 2007257) (lf 2007257)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 9445669804630327558180) (lf 2483101701)) (node (lf 57727649128487) (lf 79171279978512) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 122604673400840) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 792708308456046600) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 3547567) (lf 1044928579286925354) (lf 42334217805837)) (node (lf 16040419471) (lf 927828389891653660) (lf 16040419471) (lf 16040419471)) (node (lf 100344827939109294114947140) (lf 950357387842568212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 1098968476816801804) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3482023) (lf 9445831941913494585394) (lf 12013723795)) (node (lf 134702322573461) (lf 1135019264605519900) (lf 134702322573461) (lf 134702322573461)) (node (lf 1080978823225868432) (lf 1004400585250062384) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7852679219) (lf 6936768483318561112078) (lf 7852679219) (lf 7852679219))) (node (node (lf 85837127663780156267462668) (lf 131952334995484) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064438813) (lf 9371864818334892130348) (lf 33539064438813) (lf 33539064438813)) (node (lf 2056413) (lf 1153052360651571310) (lf 2056413) (lf 2056413)) (node (lf 16846315707) (lf 1044916484659019796) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 8560081975002093977638) (lf 1006706695)) (node (lf 12550758539) (lf 8855364976076177129488) (lf 12550758539) (lf 12550758539)) (node (lf 15503794375) (lf 1044951121154342920) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 9445579717244617195528) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956871) (lf 3457359) (lf 7674692308155511570480) (lf 9731956871)) (node (lf 62125695672337) (lf 138546786926620) (lf 62125695672337) (lf 62125695672337)) (node (lf 100948774286038799349235726) (lf 1004396186398179364) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718443) (lf 1071950177184858124) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516071190661) (lf 3408255) (lf 1044938474891575356) (lf 99516071190661)) (node (lf 11437512784544503578646) (lf 819741997224230942) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8117540287063797563540) (lf 1044951123972915250) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724904574675183108148) (lf 1098956382189486094) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6509797401) (lf 107214464090164) (lf 6509797401) (lf 6509797401)) (node (lf 103916332548268) (lf 837769592691966006) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389402717) (lf 6493893499862860808200) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606975708) (lf 8781397866791225835556) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 79790579942186610048679940) (lf 3195179) (lf 8560145025396877279270) (lf 79790579942186610048679940)) (node (lf 33538393350157) (lf 954846689523630104) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595147973) (lf 103359663538188) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145191) (lf 9003056017858387312648) (lf 16175145191) (lf 16175145191))) (node (node (lf 26939175854093) (lf 3318163) (lf 936845486764720176) (lf 26939175854093)) (node (lf 92487031319406406334308386) (lf 954862082686615580) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750412365) (lf 1153037514090479652) (lf 53331750412365) (lf 53331750412365)) (node (lf 70926084202545) (lf 855787287454646284) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10671562903) (lf 107212048171024) (lf 9445831948510564352062) (lf 10671562903)) (node (lf 34638710399027) (lf 927828391100006430) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777815) (lf 1098994320172548156) (lf 1777815) (lf 1777815)) (node (lf 8523800691) (lf 6494019607249497178132) (lf 8523800691) (lf 8523800691))) (node (node (lf 29140078370853) (lf 116561319559252) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216672799) (lf 7600977402648716738632) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 6567779555349635563528) (lf 2089183) (lf 2089183)) (node (lf 9445881521099733975230) (lf 7231916400593078714404) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 9445579732637779984420) (lf 1204359)) (node (lf 10847144912192706764834) (lf 927820693310242832) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1597507) (lf 954876377143345230) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 9002758780282980319240) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3359035) (lf 9445534699940041080874) (lf 2885787659)) (node (lf 16040468651) (lf 927825092565123096) (lf 16040468651) (lf 16040468651)) (node (lf 15772262603) (lf 1004406080526581774) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478797) (lf 1153002877057400844) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 114910844559497) (lf 3244397) (lf 855781792983531570) (lf 114910844559497)) (node (lf 64324987297813) (lf 1135009369000722460) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178595533) (lf 950363986388828202) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363505) (lf 130849266565132) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3959676955) (lf 102265520603164) (lf 1099009158747635820) (lf 3959676955)) (node (lf 9224227824150620029098) (lf 1135039055815114792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777865) (lf 1071972723750453328) (lf 1777865) (lf 1777865)) (node (lf 1153056760913527000) (lf 846758101054357524) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 4630618117) (lf 3326221) (lf 9445777891021384646692) (lf 4630618117)) (node (lf 57727112224777) (lf 8855247882485865283600) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111478853765) (lf 1004392885984198664) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 7674647250169005228040) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017453136398098442) (lf 3260741) (lf 1098971775352274986) (lf 81000834017453136398098442)) (node (lf 16040583311) (lf 1134993975837704220) (lf 16040583311) (lf 16040583311)) (node (lf 100344827939109294114897932) (lf 1004407180440879124) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503584177088541573222) (lf 846767993437601804) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 29139004497941) (lf 3309941) (lf 855787290541670460) (lf 29139004497941)) (node (lf 12148056213) (lf 1135020364117164060) (lf 12148056213) (lf 12148056213)) (node (lf 1728707) (lf 1004407182319927344) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 801718806245687310) (lf 16577880243) (lf 16577880243))) (node (node (lf 999903581552459926) (lf 138551552344092) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074909) (lf 1144008871808598060) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 639585914816921608) (lf 2056415) (lf 2056415)) (node (lf 70926889558125) (lf 1098959680724369428) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 8560090982201348735014) (lf 10134560903)) (node (lf 33538393350187) (lf 1143993478645809168) (lf 33538393350187) (lf 33538393350187)) (node (lf 8486430125394151096454) (lf 1098994316682887176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 9445588724443871952904) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892722831) (lf 3375445) (lf 9002857881465015205936) (lf 13892722831)) (node (lf 7583703057) (lf 837764092583575580) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967755) (lf 950362886474530852) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040911055) (lf 846773490995822604) (lf 16040911055) (lf 16040911055))) (node (node (lf 810731505810817156) (lf 3539327) (lf 1071960072790048828) (lf 810731505810817156)) (node (lf 12282388631) (lf 774706003769131038) (lf 12282388631) (lf 12282388631)) (node (lf 729159) (lf 1153037515030003762) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 6567779561946705330196) (lf 16443662549) (lf 16443662549))) (node (node (lf 794649) (lf 1135014320695902262) (lf 794649) (lf 794649)) (node (lf 1135011022429913260) (lf 1080963973644025910) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6241820701) (lf 8559928836122088685576) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054572732) (lf 6567806592340562624548) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 79791760605869320014209030) (lf 3326251) (lf 8560226090190170095654) (lf 79791760605869320014209030)) (node (lf 59927477723173) (lf 1143997876691763224) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035269) (lf 122608297689100) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 9445831918823750402056) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361898505) (lf 3473761) (lf 1044931877821808688) (lf 44531361898505)) (node (lf 133603213615283) (lf 1144013269854748700) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843434569) (lf 950357389050527782) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695729) (lf 103361341259788) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546503) (lf 900827138058944536) (lf 9445777908613570691140) (lf 10671546503)) (node (lf 34638576115755) (lf 1144001175227203614) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 1044951124778221630) (lf 1827015) (lf 1827015)) (node (lf 2089207) (lf 6567833605142233874452) (lf 2089207) (lf 2089207))) (node (node (lf 88255274378863047984037892) (lf 139648916504672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 9298077857433082495048) (lf 17114325179) (lf 17114325179)) (node (lf 843877) (lf 7674584199774221926408) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 9002803831672416895012) (lf 2105473) (lf 2105473)))))))
set_option maxRecDepth 524288 in
private def p32707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172426552198eb2053c49fc851127d48363ac84a92419485e3438653242b1abc412c60f1236251448347e1857639623ecc7d90b6e1f82105c8251c9a082c20b8e32a423042c05c520d8a8a15242268e60a3b710942264ba58cb21a0a41ec8bf105724ac49e4825867220ac7378825041638cc9038e610c7e20f43248e691cd61bfc6e784c9096a2e941448e29170b1a240f4920c907b20ac73792071cc218fc21081ed041e084c1448031009a38a46e78e6b1bd607a404f8689096a1524124843510ea251445c482b83da1934415883d1c9a0d1c144820e907b2a7432681ed107a373c735882500a208140268e61099237ac25a81b515e52a7632681ed153920ae32681ed10562a761a0820e9057082c4158292907b0d04109482b9c5239ac344820b105607a41a392071b9e398404f84b50c76476a412cb8504b620f44128e6e907b0c2c0f6883d042601346f58dcf00622e1412d92071cc21084908863f063a39341448e291cd62a7404f84b5049247a48eb483d9b9e2e1412d883d1c52082c71986491cd239ac37f8a9d0c5e0c2c9038e612422483604f84b523b71ac448d881f903e21d41244b85841638cc735920d1709248e0f691da905b20b44915213928a21a2908c1e91c52476441ec825170a20f4737520f9cd6483613d8dcea4171e547345209813e12d48e8824aa40f07b4028864f0425473e31c8421007e12d421a87510d652e16735830b041638cc0f691e7041e39843248e691b9e132437f84b5176a473c5c282bd0e5d2a764128e6f1cd6082c71986870d1239b4714883d23ce39846e784c9056e12d48e7483d861607b41448e4d06220c7471f8deb009a04d41098615049e0c1a412ce6b0616082c0f6864d041e084c00b803100a201346e78e61099237ac41588250d1238a41448e4d061e38fc12783de905739ac71986ff0e0639a43c88e70904b39ac31d84b508420c2c10581ed0d62247c4908825105622f441e843502920514060809f1c520a24726830f1c7e1cf418287950f260dbc3998a9ca40b088402d8ddca3ab47544345203904a21b2487c60f105a243a273c42700ce139c330845ea3bb477471452018d12091a440c869128a22028ffc02504aa0c1a8eccdcf041638cc13d8e6a8417476410551fd928e21da17ac12f05e947ee8f48838a3f31094028864f089147de21280510c9e112a8f7c59b0ab521464158850a3d3251443a44cf90d6251c444400b83d6002c02a82f9069e08b2264c4cf0b6a13228ecc1ed05160a147358e4d1b9e38a48f491d91cc2193c10991d91cc2193c735828b1c9a373c1428e2923d21a2412d830b067e37ac8f783291c7d47d606091f3924247c647b883ca3df00ec0da8425013e07a41bd812f049621d440f8839109603040a784a90a8a11328eccdcf050a38a404f8e6b0d1207a41458e4d04b618ec25a803f23b247bc71f837b049621d440f88391236030435981b50f8a37ac1a58e6ea3df00fc2108333066a37ac73781b50a92030421a91ed907647ae4a088bca3b3373c01f8e6b096a18ec210828b1c9a0a1471491e9013e1a240f4825b03da084c30a864d1cde1f14359891b123e207c4128875117a092c21a837506f6152471f91d91bd547a604f868903d2096c0f6801700620144102804d1cc237ac210863b096a06d406088391076207c4128875117a092c21a837506f6152471f8e6f07bf1cf4183420b83da479c73091eb006201346e78deb0416083c185832906820ce471f8e6f1c9a07ac09787370a9206d40a791e91095082e0268deb1b9e00c400b842103da185431786490c9a082c7348e6b1cde12d42a48435117222f440f882510d221d4483883b123e47b471481e90d12027c137824b01821acc1ba81b50f7a0f7c72651ed853e0a7414c8e6d1bba385c343865300b6079c30782250e6e0d3c1828e3ea3d7479c73081ed041a0844185833f06520d0419c862f1bd638fc7378e4d1cd604bc2a481eb0e6e1f143ac893b23d3207c44382fb06f60ddc714829b1cb1479e0f680510c9e08428f2c91f23c7250443051e18c7a010410151df8d2e02ac12c51dd871e39328edc64d0e7a0c1c00b8214a3b304d41834b859c2e08dc5c251d7907222e406081490869475640f89110ce1474e41289090c1d47463588875128a246a8e7cdcf0596377409280f7147147360f4805b044139ce6ff8e4d063237aa731ce631ce612d46e851cba3963d9c18e9016a3970c6c18f8f9ca34b016432a8220a33f467c37d86e72349467e8cf86ef2345472605585ce919724dc4654def846e08bc7004de39bc637bc1898e069bc70c5c18a8de2a37b17d48de44839ffa12bc7fc4477890611dc2c54c7d98fa31fc2c547b98d1e1b8a3dbc7b90f6e18b28e3d1b7038a125e0d2802e8923125c2b98490a38b10942a9864b08991a3e348868f0b9d470e47d88d992962382417c82f11b147062fa8455093a147427551bf8f5e093c1e983a2a37b115427751bb8f5e1f7a1d9c19d07660e1246dc395015209621cfc8bb128e236a1cec39f0b9a0e728dcc6890d5d46de0be81a3038946d68da8b1b075a2b928dac3af07862eb28d9c1a7037d46c61f282ef06ad46be17783ab064546b637886eb22ad46ae7368e6b0dda38ca8d4c1e906f2091a8d3c13506093ab60f281fe9bfb37f401e80371b9937f675680331bf9) (ReplayFast.packedGroup 6 0x10410188631256213c4308941123e21744a28875064e39340f98c5318aa373c0da91a91c2e48141198e6906da0c2400b802d025a04dc0a785450a9239849188647089611dc32d862ca463184c918844d895211328d4c7e1054a0a8414c8e6d1cb246a47145205865637ac193820b1bfe07941968e6f0c820c2c020820310ba251443487e124a2481432b829f1cd948161058dff03ca0a7490252519b9e21d44348e4d041637fc0f28e29013e0924931860706f2473472c82a71bb948c6342820b1bfe19049185249865a39bc185832b1bd60c9c3aa8e4ca42f1b9c90b524788b200ba3aac735041637fc0f286410082080c431892b127a1d543e28e6aa41b027c06047e183e6082c6ff8c5318aa38cc3f0822f047a385c734835d0cbe08b400f806b00d248349288308a43b10842a48432a41b38cc1058dff0fc208bc70b835d03e608f4734865f045a01a4035801f03ca314c62a9251060a0c2c1958327065a37ac7268e6f00821904138820310ba251443a92471cd51f8671981f3241a0d743f0837524ae38a490e822d041637fc30e86630cbe39b4734863724a948761ba8c5318aa004c00f806b00d2019490e8ddd0e7e1cf417f858b249239ba92bce33241a1f841569256a4ab07cc1058dff03ca0974346824710f2250443081fd03fe0c2c02091a71bd548761ba835d03e6082c6ff801f00ca0c146ee83271c9a487442e894510ea496c71480a324a949261058dff0c82079412e80a3048a21e44a0886103fa0c7c6f5819502bd48b600f83088fc338cc906835d03e6314c62a925f2492007c035806900ca0c041848ddd064e1cfc726858b243a21744a288750fc238a43ce922ca4bf38cc906926106ba07cc1058dff03ca186c30e865f24be0c0c734922d06160c9c31b8e2903fa3934206885d1cb2251415c88751bba1f8605187e0a49348341ae81f3045946a634691a8a45b38cc906835d05620abc1568e59249239a47198e6d0de637740f9820b1bfe0c9c18183010e7a04d47378deb063e1cbc9168dcea4c30d740f9820b1bfe009404d830106560c9c6f58e4d008209c490e885d10c225144a0887510761f8471482af1bba373c907c1b524b91f861058dff04e2079412492550d1a0de43f08e6ca41b38cc1058dff03ca48344a2885d241e48fc922d22703fd48fe10592451bfd48760f9820b1bfe07941d48271243a39bc196873d1cd618f40fe81ff1ce600c402291a7026a39842a9836f02c9489e01e8dcea43b0794320831b03f9483670b8e33041637fc0f2886910ea48fc906830b06560c9c1968deb1c9a39bc138921d1c52498c1bc8e59244e1f047389261246739b432b868d2465498615f87991bba39a432a91cca44f082c6ff81e5008207ec431892b127a190493082490c161d5290ec20b1bfe07947198e4d04e201040fd8861128220ec6e7921d041637fc7198e4d04e201040da922724bb027407b80b8a47f21d4434820b1bfe07941a7923f043a181c32b800900b639b46ee920f04920adc714525984e6373a906ce171c6607cc1058dff241a0c0492e820b1bfe0dd40f2925924c721d44348247048a181c0048220a4b70e6490e524786ea082c6ff81e524024962906c8751c6607cc1058dff03ca009400b802d026e04d46f58041248e496c18186150c421cd439f873d1cde190418f820110c2218c4a0892b123e24f492f920d1c9a39ac93187590f7a0f6a931c20b1bfe19046298c550a8a1524730844b089a11dc2548e690dfe1ac2906c20b1bfe0c7c3208e6b0f8a48343595261813e373a92fc20b1bfe096c12e82591c51496e1058dff24b64976138825d23b9496e1ba820b1bfe07941239258a48f082c6ff88691c2e0794303822100b6491c6ee52599c520e6492bc38f2492396292ac1e504ba0912923d2471cd549262068e4ca48f1a243438e29056e39b291fc20b1bfe07941a7835d1c2e08bc10f51cf90ba082c6ff803d03ca491c91f8e17123622e442e820b1bfe00f46298c55061639ac344863d1d5a08cc73492491cde0c5418f91cf1c7e37ac73084250c8e013c3c787991ce21efc35984a9089211dc1af818d06e5492670b820b1bfe217401e863d24923ab2929c63724154926119920aa48716642c5523f90ba082c6ff803d18a631540f7923f1cd2197c9218e3f24920c2c3ca8e6f063e37ac1ae822d234e01a403592518e7e493e3ce858aa49b013c2a98166a49711dc3415249841637fc0f292478406491631e8e6aa48748fc734885d041637fc01e81e52486080c3209240a48748fc734820b1bfe0c54920c7951cdd48fe48d885d041637fc01e81e50c6e3ab4101823d1c6639ac91f86e7054a39b291bd2371cc148fe344830b03de082c6ff8c5318aa1ac43578b850952398491b8e3f06ba0dcc2d1923b1cde0c7c3df8deb1ce2469c0c6878d0c3a162c91ec06b045948ee1ae81ef0e7a1e2c182801f026e08b491cc6670b1548de1058dff06260c546f58e6f238b013c8e249159282245291ac1ab035200ba919c1e910d221d41108009049148c673587c50d6548be3468e6c903b2074008482190420042916c12501ee28fa915c73d1cdd48a60f3821f04420d4402d8e59244f0acc6ee52258ca6488e3798670a443250448f521f884218fc2a48434a3b316642ac420ba3b2082a90ec40d1cb1221e4a28886a437)) (q (ReplayFast.packedGroup 6 0x482e2a087b10e8547be29e91eea40b037427552018a7a179c2ac51dd8a7a15628e7c4370aa946e6290849d098d46ae29e85549203240c4804e73826a0c0204cc5f708121b443fd4097812e004c04c487b8cfa21ea737c6d70dba18b2736c7a507621f1a735c2ef222139860d280d1037938a64808903116521be1e0886e9c2f23e46eec95512a5373e2f587dc958717cc3bd83ed0fd123064608ac298ab17cc3bd83f70fd125363bd83ed111925264a5894891c7253449e854e91c3238c3e389431299231e470894b118d2e1e1778384927b250c471490987f206048d948c183b62e1a446c5f30f46200c43787e9129222264a5895690f71dfc2fb86770c5a1ecc36187f490ef1d743b1862c90ab252c42a487592aa22aa437c8030f461f1a436c177236507fe02281fe90d3179c21b855690c301ec333c869128a20c2312c7890fed0f360f7866724790bde3c09238848f18843128139060d001e129862c800b0014719800708263962035c88710b900160038e59025a38fc1058dff03ca218473783150c821cdc035837506fe0ddc7148e4d053a0a6414f8ddd1c2e39b402d83510cae0894434886b128a251c42e888905f2001409782031bd60cec918406b825a38fc4308e6f0e6e082c6ff8641062a07946298c5510da38a41238e1703de0a9415188751cda3774051824d10f22504445890905ee0bec1a7800f0c1e1944329822d1cd201ac034878f249d091e4368e29025a38fc4308e6f0e6e082c6ff8315000e39640f2835105ee2234495886f10f60f346ee82ab1cda1a3432b8246879b028c02d83cd049921b60968e3f10c239bc39b820b1bfe0c540038e5903ca0a7414c829f1bba385c736835100b6195c17b84cf04492186430860710ee39b44368e6a90ef1a1c735487585320a949178e2890c3218443a8e6d054a373c70b48758ca6482a430ce6b10da2184736486d800e39640968e3f041637fc0f2829f054a0aac7148e171bba229c1a8805b10f2480c11248619cd6001c72c812d1c7e082c6ff81e510ea251c43b88a71c520a7414c8ddd1c2e016c1a8822510da25044948860914f07941bf8269240121d673580071cb2249c430c7931ce21f9437486be903f1f9437786be848f0894004824c800f082c6ff881f1c52091c003481f914e082c6ff829b055a38cc1178e16800f229c1058dff03ca001c4a0887910ea38cc1178e1705760ae440f4007914e04b471f820b1bfe2184484923f11820a841548e171cda08cc34686571cd249040f283150e6e001c10148c1a47e2184453820b1bfe38cc11e8e69025a38fc1058dff03ca1e547378315244e080a453c12d1c7e082c6ff81e51182385c15082ad05760ae47198e291cda377412e87e110f2250443088a7062a39bc929820b1bfe079492248c1825a38fc1058dff03ca23047148e6b0c7a1a24134893d062a39bc73082ef1ce6250443c8249000600240ff82fd043939ce0f2886110da07fc000821c9cc3082c6ff82690c7a0794900926310f225144a0885d10da07fc00082211b9f1954905493d918238a41058dff114e07f442e8ddd128a0afc9194007800e183a460c12d1c7e082c6ff829b056a38cc7368657245221a44a2891b10ba4964736812d1c7e082c6ff81e5114e39ac8d5863d0d0e1ac40ff84a9008a48da453c20b1bfe079491381fa90eb0aa4917820b1bfe07941538249014637721b3c1f30e7e0d9c916822c866f07cc19b481f9cda37743f0c68d036107f602d81e50fc208842ff860703fa1d540d847e183ca21a44358945128e217443b81fd0c0206c219bc135066e0f7a0d8c0a3049104b60d8835b025a49421e6c60704490e6621084b5086904b60968375071e38a41e68e6b1b9e082c6ff81e507310f36096838f1c52082c1238dfe836304b41058dff1cd606c413f826923b906c6735820b1bfe04b41ba81e51b9e06c4726838f1c520e66344809f049621d44a291ce8363082c6ff8dcf007a39ac0d887351cde1904096837503ca0e643e2820310c2250445383cc8eab47a442e473583e60cb439e8304882323dc46043cd83660f321ccc1f3041637fc185831b24560c1217ed21310b906c6096820b1bfe06c49028e4d071e38a4123c2671b9d06c673581350416091c7398e4d1bd604b41ba8dff03ca47844308941114e0bf473787c503620f3217ec1350416091c7398dff03ca37ac8f088611282247c726820b1bfe18f409687950f2639a473886fb0f8646e42088e2907323962123c20b1bfe04d46f58041025a0bf41ba87e103ca314c62a923f071e38a4123831f1cde39ac9008879128221840ff87950f2e39a491d844d8466385a123c20b1bfe0794101885d128a21d412382450d1a028c73682ab1bb904b63f081f3041637fc0f2812d2492207c18183010c2a189c39a873d002e04d47378deb0c82010418f820310c2218c4a0892b123e24f43aa8e4d07ae0f6c14387bd1c5239ac3ac86890a8a1524359844d1cc11d561058dff025a07cc40f83030e7a39bc18081351bd60c7c9248754903f492409687e1041637fc0f2925507ae0a1c6e78e291cd61a2404f881f239d49561ad92519cb2103c7265249825a48c612d920507ae3932902c20b240a37fa096c20b1bfe0c9c726812d240b09f46e751a98d121aca096d249041637fc0f2832d1cde1904185832b1bd6) (ReplayFast.packedGroup 6 0x4a543ed52ab8942131a954c45109ad4a460258446a387470c2a5526f885a153425b88d111c924e6204920a88d7176c216846b0a9920be4178938a4d305f401752378f461fa2919c64b0891482631b8eaca3ff05f409d51e1905223c28ebc06b05f1471e3238448a34b014432782149bdf126c26a415da35647740ae8448970b013c2244955928a02f24a5c49d09d5251e35c84d4928b208c41d4943808e012c2ab406380c6162a220c4412355233627c86a5096e135446988cc928319dc91949378842475a497c63b2411002e0f7800a925717e48e3487b902e21ea40fc653103d24961378b84923b17d491b4919903249ba0ffc64303fd06c60f381b0873318ec1cc490d846a37ba485c02723fd0bd60f582f4920708e48d245fd83ca478210ec1e704390be60f582f885f707ac17d422183ce0882112c1e70449087e0f3821e849307a4124424583d20912125c1e9049509360f4824c886310842184433884210ca21ac4210869080e0f2820289af17c426b454f8a76153a2a5c53b0a9517be2f785fc8fd317cc3f447eb8be61faa3f3c5f30fcd1fbe2f987ee89bb17c426e44db8be2136a26ac5f109a913662f884d88403079410041fb83ca07ea2d7c9030b5d209e481882690af240c42b48239282208a426c941109920ce4a088329043251c41048bb928e22ea42fc94710bd241e4a3891c91a324dc46848ed928623b244ac943112923be4a588ee919f252c46748939296224a44fc955113d22a6454892e91ef22a448c48c39152230a423c8f7108d20d647b8834909f24ac42748f3928a23ca40ec945103923d64a2892490832514420460f9216183a479c9070c1d23c6486860e8b5f23d42d748ef91e616ba2b6c8ef0ad923b6476856c904f23c42b64011904e0042411c8230021088e0f38222a47717bc91d5259865a1cf409b835f0609473e2cc85e7239d487e0bb81be8fdb17cc3f6443d8bd210f2739c5a1252119960f98e7286cf19941b349238086487a3f0c1e90fc10f7e0f983de866b0cd4491421583da0852109c1ed0425111621284448897109422547438a821d0a46dc1f111b504ee2a1813a841f07b4107421183da0842106c1ed041908b60f7822c8abb14f42ae45578a7a155a2adc53d0ab5129e21484a6888f10942234449884a1122275c5f509d5117e213845e84b307c412c44ed8bea13b2274c5f509d113be2fa84ee89e317d427847fd8bee1ff23fac5f70fe91fe62fb87f89bff082c6ff4e3f825a38fa183c1f3060d0c260f98308860b07cc182430183e60c02181c1f30605469e0f991a6838717e40e141bd8bf206f20dfc5f9037d1fde2fb87f68ff717dc3fd43f987f24962905c7a924d11e163c2920aa3bf07c48ef51b78bf246da953c17503314a960258090838b17e40e252a388ae162a950c90906e54a7e28686a523254a7622a852309294a6e24e84caa533167c40c86810f3d498606d9231834e0ff40e0c5f903814886294848e887b14f43b6843c9cc317d422a858a926717e473048e388fa162a464c5491a910f2e3a883ca917b488445e47c78e2624cc46443cb8a7617941e587c6918f192434147c78f8e0524471446b918e11aa5dcc0d101aa00ba545ca8b02822ee24a9c1ed246122de45b87a924d2102493348b7a4ee498445b81db175a23045df83e9075e2eec16d8807083a22ac4aa895311420dbc5d4529790ea107294ac7ad0f5618b2949c5b90b9a1f7a51dc943119122de93b81db03b2499c51d89cd13a24a2242cc8b710b14a460bb808f0331499e0e49266a4eb1ea42049274a51f25542f989530fd1222e4a0888aa51b0bbc86348a18f4e17cc1f9877b0fd1222644488a0a5171e9c1f983b2a51305dc2fc82e701b606f40d181a524a60482943c1770bf20b9c06d8129037a020c04481a3092d48162fc84550a46481291ec59d247918962fc84070c494a1646988c48a9b14ec2a6528388a211c2499c943126548be2cd922ea50310b4235526183924982414c01111ee20a291ec7712479156629e85e90ab149fe047852d025138762c3819891cf240c4734e059cea38141198e1c91a72554469527d8ece1f6a347c68f0cb21b8a930d26124cd49ee3cf920b10f549d62fb9274a4c3076c93092298bf248a2917c53d245d49e62b1856106b1473e29e91ce90d314f4434527783b6498293ac8150da21fe249ac937126949ce3c086770f3d49c68748ff5062a4322937c67d0e5949b62c5879f0d02117a935c5eb0fad15563d7840124d110f621e8554a4d317dc409877f0fed476629e85e90ee24762436c4010bee21b2933c1db16bd48be3b2922ea4cb206439852638bf221b28d9c5f9236549860ea8a88a4bf41b42598ebea47b14f42f4923ca4b714f491e415582ba055401752598bf206040d381c4a4af17a43ef52558b961332484c5f91211494e0448083005d49460cf8357070a226e44d924f9296228262ac7a318a922664aa8898a4931b5c92248eb92aa23ac2b652458f0a1e1c31645598b3a156245ac8b7116949064ad88d7926e235a91fc52b09950ece17783b2a47b056c2ac523b8b26144c2fe52398f561f6a91bc52509dd48ce33e862d0f5a1f5a918c649041d48be2f48558a383037c8e0522d86ae22764a1889c90a7250c429522b8f021df4316487590ea254a914c3fd10d9489e3d987b10c59))) (q (q (ReplayFast.packedGroup 6 0x80a115c61f045600ba5acc65f04590ae62e085bf189e093c1d183a506ea2d6412d830b065a0ca419582b90836105c6be8ce10f3208f46b742b99a76336c6a58cb51a2e106432080411a9a080c3cc885d19fa47a415c824501463262523cc4f0b8216fc1f1930d148d313e1e78c4f148f0db49e44a3394660f9c5234d058b02160c1938368989f34146274d21835e4972682c3cf0bf217dc65fc36d08151d563aa8202924b18ec4924c4f989e0ce46724c4f96b2096c185833b064e0cf465f8d531b12010439b812f0c82080c42e91e9110e0be41a78d211a7e08f4117823b1b02341462793dd8cbe01841164d2184b615fc2c085830ae20a1c6908c7d1b0a027c9edc6890491475e39b812f23ae080a0e7c5f914fa2afc0e78b4ca7b300f410153c38d0e1ac26a1c03b036a4f0a67eccfd1a86334c11e8d0c9a8708dc1178cec99fb336c6a1823319f94f5e079805700ed4f56230852ea7a317e49e693d127a7076c0ec8a30a7a34f342fc93cf9576078450753cd83a207240e98a22a797105c6b253c98bf24f245b2c3ef07da0fa45b253c98bee17e49e48bd907ce2da29e4c5f70bf20f941f58b6ca78f4c9405c53c5804618b29e1d1f101714f062fc93bba7764efe55493bd83b62d6a9ddc1c92773074c56953b7835e02e29dac1bb01914e9602c93a4a767028c12453b19022201c4068c2e8447016411153af88d219ca9d6c68d04914eae3298672a753016c9d253a780c200ba9d2c65704412a061b58a80a747016c32a8220a74319cc47b887296b30dc4540ca8127422d645694a818bf22a0455453a1838e4e82540c5f916b6075c54053a183962a1a5acc1cf14cd15ae5ac81cb15910d5601e81fa86a70d542b58352a73f00fc21891ed01754e7601b8eaca3cb18f49cd91e50d614d06329863726824e6e01e8eaca73312048fc539780b61954440c2e1110208822ffc5ff0c0e1ac29cac8c3106d4e4e04f8248981f1cf41824c0398062ff427e8c0e97ef14345fb539189f213fc5fd4bf78a02144c5fb4c0389ee141c601529f90164a7a9c7c05f03164dca9c6c59b0bd21d948d5538b890e191c025844aa713164c27e85eea70f164c9c2c5d70bdd485e3189216a7071494174872ea703140435c937f0fce15842b385ef259613529bfc95b12ba235c48084d50abe17ba9bec6b9128e1dec961537b8b3a02240ac8198a6f3164c289928ea6ef3b7c7f9828121b54dd60258647090e11227e4c93511fd38362f485eb23b537d632587d89be337d411e8237048237c26facdf5047e08cc7064df59f9237d2720d00104fa3bba707ce41047e08cc7074e41a0be08c47205373808e02529b8c19102c54d969b893651d9609a4754536584de4d929b8ceff2032099c854536fa6de09ac13e8fe8a6df3b541328eb2a6db09bc8a8536b802a00940b050a1a1424dac856826b1e114dae13682831d99428689f90a104de3bda9b4c233046e3fd29b3c64d041d4d961408fe0a6c717a43b687d6a6c30c547e2535fa0023ae413d90449f9308e47e44fdf9fbe4d7c13482671de54d7e805826f1d4d3f7e84e8fdf05023b229aec02502cd4d6e8d58166a6b3178c05b81b6a6af17542f753558baa141c2f753538e6613943965351809a15729a7c04d00a2155a9a6c5a909a94d2e29691f8894b1294017534989de13b42c385cb038921a62cc886897734cd45dc8497a66a070c0e0817f092d4d1e92287faa68b034c06b802ea4931fdc92487f8a687185418153418ce64cfe47b8866a67b1e9c947533b834e070299cc5770b0e124a06cc45d01b213aa99bc2fd04414cd60d1817d037d4cce3bd8356a5e74bcc21853318a5a04aa8ffc1a323fd4cbe339807b106a245a996d28b11122282995c1a30b9d4ca62728532a64f1ebc1d0526982fe49a24a3c509093611444a344718be21144238530b8f4a1a943e449518b5e2542191c54f26160c8a992d1e310754c7e98f93232642424413e8ec6a63f4c7c7f98ea504d63f7298fd31f1d4609dc7f0532384ba09d413890a8a643099413490daa63f098412f8ea8a63b013498dc64d042949be06f812888d7176c24d846b0df649ba244c48908f2162a32ec65d0cb6162a98cc58d0b22163c54b5317a52a4c5632287d8a6270bbc521528fa51e17ba988c42d0a994c3e0518244a61b093c1d1530b91ce225a984c8a107e605b4177922d8ef648b44ac489b85de0fcc3bd928b11360d5a983c82d0d614c1636887faa51f4a3c47c41698bd613120b1c169002e058a981c59f0d021232980c0ed09e14bfe272853487971e8c1e552fd91e622e297dc04b23b54be632c9226a5ef1ed41d052f5a3da10c2979c8c310cd4bc687985491f194bbe36d86d50c59038e0d280e303794bb622f858aa5d71dec4768958a5d3192c22252e78f6a1ff2972c45509d14b8e3be8742a5c315d42c48198a5bf14ac39952dd8b96132a96dc64b08954b662288deea5af0714073c0e101ce00ba96ad2c10fbd4b4e40987a925a31dfc3fa52378ef648da967c49d09e14b3632791daa597235c47f52c988aa14ca963c6dd0dae21da962c407037d4b0e46b895b0fd94b062e484cca57f100495d52bd803e057a95dc7b50fed4ae64ac816d11d94ade24f862ca56b16a43f348cb84ae0e8a238c56d119611c2959c1a703894ac6012815ea55f115427552ada4e6) (ReplayFast.packedGroup 6 0x3d4a25fc1ed03e20a3225dc4bb0b4a12fa4a7cd33129d471e23f91c6865704d41958304a8071f148cd540180ea06229ffc05d01214ff63c487faa6af13dc9ab53fb81be049a9fcc25507454fde9038490a7eb193410953f388ba13c29f8c6d301be13b2075c0eb005d4b2624992c909214fbe3d1928ea387141c21691c30bdd472627684f108aa14da5ecc5f70f6a47241d14a4d8a0e29325b6c94303312da61f583e717b12d965b28b6916d94fb66a28da70de636ba9f5d3eb215a447c1bd913ea7d74fac854837721394fae1bf8379222d085612c861304294fa6213853f0b154f9e3548710a7bf25a40f089b4a7a3264c0e989b4a54f16740a992a6a79f13d42838b3aa79326c40e98990a7834f349e75397854a0a843fe5393a23a3e9418b9170a723117429752c581ae089c96253818ade15f40cc534d9dda152474c5321a64209ec13090b0a64343c41379092a63b05d409d526f85ce14949375311841e19343eb530b9cbe45cc11f9028a607435486f85491f0138762b98e1ca58b11640364b6987ce2da2957c495091e191c8ed52438f521b4440a87f494ab144428684f914a947964ab924f0709176e29d85db11dd46ce4d589ad005d26764ce899b005d0206417871280ff01fc0008080a3130ff48d950838f5210243fb505781be40ee29192ae9ff70eb416a841c9faf0fa41f28b109ceb060420181c29c6b13e43884e198bb64c425b4c3e507d22da270bc1dd1c0b077c5114a09941207440e98a0a94132a0c0f08a089be30a048f24d89846e4e5a6c0c5e1261530c608f8c30980709849c94bf797ee300a6bcc501272105f60be81bc9ad309749904d178bee345a63ec5d318f9154e325855298f71e8c63d4d65809208326a5c181258907fe0f281fe873300fc1cc4d4786964c7221ec59908790bfe17f87849a771ae49a687ea894b13bc276845d094934de91d851311fe34ce49a87149a5714f492144d589fa114426a48cd893617844664d1d834e06f268bc53f084e168c686c77f0b1534163d3938099db0ec49854ce58ece1f62470c75111c2153a4f6c9ed1c0a08e411f8fd68317062c2c54ce1a30e43d43769188997f17343ee49ed9cea420c118903a921b37c465f890d1fa608ec70c49e9839625a24f3c1f526ca09fc9b7416989e632ec0b489e709ee141c4f449e793da13f44f34169884a10a40b44cd7884a109c04785a1091d334e2128429199f17ac2664cbf9be238d47fd823120ad32ee21284272605327e4088c9e996b166c2ab417b8b4614fc213878302f6162a64fc62d100e280c3bf85f70a7e109c64f85a30b1605dc5404cab839226d264fc989191f07544da4a81950226d2644c81725a131f62c685ee8aa7154c2254c7b90062b0a1c1c3ff25750e061c185ad070131ce70b87ea98b31b34363862c9887362463d8c6704fe322261fc6990c592a060e489c69103016c440490383ce240a035c06b05f515fe2bf8cd319da08e461f457f8afe310c1198c588aff08c411f8d0c8ae3018404842b98b0615c40cc4265a67e19c20e3c5f70bf2351c132833918fa071c65f857f19c9071e63e826527a20ce45408d470bee0f440e38c730571071e6478371038d0ae66c68cf907160ae2647c5f70bf2200c4078b4f18ff07245bf4c7d84ca0cec19e832706722a046a3830b0bf2105463e8cf9199e35846de8c8f057206bc01d812f0e6e31fc1ba829d05f632ac44781bb10a22aec0ef814a98fb09949e88a811a8e17dc63e8c6d18fe0f446394c7f87c6099463f8a8098fb2a0413283e30672351c6338cf104de335c63e83d118ff4f2414c8d0498fb2a049e885f718e70b9c40d457f8afe16042c185711b0231f2636cc7318da09a46444c7384ce0a0469545c198ce335c1378cf0857334cc1338c8e84cb09946a38c7b057233841338d1d1502170414d8d648b8309945408d47057231ec67082671a3a0a7464f85f9037631cc1b883c383aa076c541426585722a046a3840f0786319c63f8265053631b21e1c27d04d6339414d8cd68573351c15c8c7b0786170215cc5b1057217e42b88cb5067e0d048ee8cbb1af2479c0d78d690a922ae40e98b42996b06cc2e0c5c115020ae42df832918e6074c8da83a105360e92639c5f91576077c1b88a649503351c18585f9150231cc9ef8329067e0d049e08d3b196a34dc6a581b3075a00ec097873705f6223c4288d1702954f066a382cd278131ce639841718f5351e15c8d46951307340e98a889a8f17e49338aab03a62b92540c33927d22a0466d82811a8d2a0619c85f70bf2104c13982cd04c2339454093e719ad4fa619c85f70bf231cc6338413059a097463f8a8118da4f9e1c5840aa7cb1cdc17d53dfa7be336c13b8ce0a7c708f49f0c27311814f7e139827d1a754f6601e88b719312f0e5de88091785272e41988789393272c4e49252a79719249e3c049042136266c4828104fa35ca9e2c4b315c1483e41a80769b1333841418cf09b030a046c24d6f8a922d1a618c72705d530ae25a8bb085730ae417193d0950b19049ec422b9862202461541cf84a6094411593c50459071e0e785f9038e2df40eb8a84838f071c0e58aa49aa7198c1164c4f8076483a523d1fb0fc10ae66a982b9148e313c2fb85f906da102c9e54d538572291c2fb85f9197e34fa68bc1df19fb073455d4c99a78e)) (q (ReplayFast.packedGroup 6 0x1fea035c6010c1601ac1014c3f8a7e15042e185c5187d1d6e31f875aa7671a249d95503895e1194218483d88fe11123adc549243a20f43ad543b8a92487441e8756a7a71bac269851a86cb15dc1b28068a23321e48f1888b287540364078bba9f330a2c19c820e879b027c344824a80d30f3411680690b153e3e18f85fc9ed709a42fe4f61a79a4f4c9e04f5f9ebe44647c7831b061a3e627afcf5f1ec2407418b90029ec30c3c18e900c9ebf3d7c7b083111ed53e3e88c8f8f062a3e8288cc31f06320c4c88c536f803a00540485365a6ca4dbc141826d1d45540637693c2a9ff1bac9e1414d825e0532a7ec73705f10806320831f00820802a7dc01504a20842a7cc87310fe53de11080090491136e0c084db29eb17340e254f390065272a78c2cb08394df61fb937c8253037429281289a77377446986b909b206ec69d54ef8f4e0fa43f552ab8236068c0de524782f203540de4053811e16842f3843710d214a4029848f02a64aac9234a0b83b60764505493f83b2076c51e4759825e152439b814d127e1d62a3dc14d28f610d20a5c12f029553b6118823b20b5538ea7194eba59214da989ca45262628f2a74d4e929d63db4187900ea9d70c641868f9aa9d3407c7d183132235539e72b84672299539622b8492a9c7167c29b54e18de61bfc8d052c389f24b0aa6fc3010cca04dc0cc54dd826606b2a6dc5d30baa17645985395879a08b432f849296af072c5ab50eba40e084c3248492a0fb18d4233807f272a10c272fd0eb20fa08dc11a822f22e6397c81494d98092535e3248212a9ab150c29e816696db16740ac8b6ca9471cf4181412982ee24cc0de81290346494aa03c34b280d22ee31a8903086222ec4355377a6ee528a5ecc401034e1ed42fb8bd8a4b7167492d54d3836a053a34ac69504b1357ea4d8d5ea9a3036c1fc44d991a6377426c46cf8d9e1ea46444cb5996a1dca10ac32f05120e3ca598307004a0852a67c03b036a02e2a66c34127e9532e11e939aa993016c11054c780c20252a62c1b515c14ddea62937704e209cc77f5377a98a3ba413e9376a98b09fc14082751dbd528ea6294a31d4a0a0c9bb54a384f2528aa62cffd1d6609dc80c54c38a920c7c5e654c18ef60d62a5fc2e518b21cb2a50c3d3294152f61ea8ce4a9771dec404928ea97317a43d487d6a56b14f42a0877289b71e243fe44d989b613642b392b4a96f05dc0e154b5802e004c182861d045952ce00b8015071e0a2412c8621060d24de31d84b5126d52c60198631096a30a6233843091c31d44470888d8ac22232605c809101e30a25b4c80f181511063b4859b08812d965b48b649c2f075470b4ced901a33b270cc58f1c3105f60d1817ca4db49cc93641cf83de073a235c4ff08d552be2f487d6928320644a04937807e24da9bcc80526f124be0f4892e9a0b20146824ced8bc233b2a56c7c51c7152ae33d845709191b7e36f84f09817202460554a987fe4b9aa53c6d11911529632687729a6f19b469b54a384f63aa2a50c24f05c60a4aa4fc429084a1332a4ec7a30f913a2e74581071e75526e2a18541060934ee3f685671a7552662338d36a92f19dc31654958f461faaa49c2570159524624e93f2a91f1a9c3e4548d8b364802a45c7470e9a23c2a44c2e30581521e25080aca90b09ac84d54838bae1f22a40c4cd0992127429a547f9fde41141378eb8a8fb037c276c521093a13b2a3dc84f117d51e62a185410611512e3d286a7289503ae16982d91181039607280eaa8ef22ec489491d88b6247291fc45528a541fe2f5923e9cd339a4818823120fd51d69a28120a8371ea4a0d43c987924d62961c6b9258637ba465d235119600baa39d1dd0aba16648fc4135826a51c60268166a8df13cc0934553809e154a919c55724664772a36c5eb287d51ae026820ca8d30b8c12782c080a716840ac8052a8cf0724593546585c60482a31c1210256031427984d696d30fbc5b4546183a62c9aa2fc52b0e613f267e48712a58b2be41de8ae4830702140c192c4a8bb07cc0f8839ca8b737d48ed54598a5204aa92bc77124ad515e58b84f71629515615387fca8a7037c369891ca8a30ba414b446d88a213d4236406580ca08b2a27d2a7005d513636887f4929714844a5544b87721f22a24c1270256034c02e802ea88f14ac0954b2b968e2cac2168b36a88b14ac2645443a3e61ac2a20c52b024d50fe24e8521099550f631b8202968b2d1416d8ad0a8770bec301820280a710fc4a1934f00a54b6627a92d8a873074c5a65437839a29e2a1ac1cd03a6072453c5433a40e0a422d4c3bf163d1386270858a896f17843e485a9096d50c62968732a85f093c148542d8d4a2d2aa15c135074d2f665ec85cea8533bbc71d80f31e79509e16c8b9887f71e241fd92e6a84b0b3420e4ffb90ea3fea736c5e11cd9508e8918fa9062640a2a10d20310754f9e16a93e697b31ed45ec83a30d2f1a5c253541fa28612d477d541d87d644fa923c427248d506e3c484050ff950663c484052609505e16d8a868bb7126c2ed5415920601644305413906a01ea3b6c76d0fbd504629191bca81f0bdc116540d9b2e12d46d8540b81be14ba998c08f26614b3602892cca8130cfca03c04d0425501609a830688bb11742c542d78d520b5c05a8ee89a5711646954f53a3be173a699d1710376) (q (ReplayFast.packedGroup 6 0x126c2f1837113ae4a2c452889b0aca16ba356c9b50d5a0dc44eb46ada65a200c66989fc8bb31d444a6450385b6107220fc9c70047008c014416987d25552014c1d303b6264a011c9f12aba557c4f889a902d232ec3d285f90b4605dc9f4802311f237744f088a12ac1008e2eb9389004631f40ed84f31346335c9ef40238bae4e242fc817b03b6175c1d88425003600b40148023138626b44ce89a3129a1d145de91cf1332483c4d34169aabe17e44f8841f140a26340bd89df114225744808169085f17642e9946282d326a49c489eb085e13cc281850102d2335c530442f98fa076ca31441faabe27c44d48425083e4e348d98961131e26043d383e90b1a174cab18c7d29764a3c47c897d0ef21ddc6ee8c212aaa1fac2cf898b0d7625fc40c840322d610b421788f312361ab48ba5563935214040b4898aa36726a42fc817b003600b401480232366076c4ce51b3884a4e3400d802d0052008cab181db2365558e1f2858d0ba6076c9ef89c30f4e52ec27984fd19ae268aaafc8092abe55860ed89c2aabf27c4aaecd171977076c4bd4169935213f42798169197627aaaadc1dd12d14bae0b692eb114155563d386b90fd554fe212953e93c31dd43c189e107d21fa2a9fc9fd271a27daa31c425003600b4014802323664e344df4c8f8efe205c04c49f183be323a4d4c9a913e1345e0bb8d169353076c4d454198b3a155a5dec59d177930863c185f903024fa25c1c5c50b7e162a531c08b0255031e5318b83018e308265fc5b9197d4d5e1738f60a62f4c5c3ee534385162d7a995c5e9235522a640f88a910fd1b0634386c0868b01341a2820c80ff044c234807ea55b18cc233921ca50b0a149e34c038d12300a26bc451085a126c236928509ad2ea61a393f491d74ab4212938c918b17c42b6c4510a7610b4475856d118a235c5d452ad8b364ab2487c1e70cae243a921d34304252b7e024809495b72bac56d83ed24852b6e57295412ab60f6456e926115be05dc06d81bd03364cac1b88adaa6571e9c1d591e489b3140435c84d8a5f349ac2e4907ea487550456e520f85de22844ae890112b222741f9877b26ae158c1ab5115837a172c90250038dc24b4a6c0c033241d2ef60ad855a95d32ba40ed8bbc985310245e1c0db296d20be4178dee97830b74460495192a236025d7c177175b036c0de4ba988da01bca314ba7a69e4c6a5b0c543265522263bd87a7251622243f74b5f868e4d9a544c8992361274601c8c28939b14a426546018efe180497c87f687b31ffc5e1877f24860e0c5d68bc10da2506404c9305289a0f8c3d087b116c2203c1d88b5f033e2a244e889cd10f62ea446083712a7e0f641818ba726ce0bbc8019115070a08ccaaa4b618efe02645b08bbc975b2f0c3bf87ff0706490c5d6880f175d2d860e98b60a4872f0c45b955d0efe490aaaecae510222b9aaadc1df14d1432e17790caaab3013c2234bc3978622dcaac880915d555665e188b715c94ab69c687650bd237d49565557832a06342c55555914622741a95351a6ce1f62928d36726a20832735c3e51cd540361779250978340345de881117814036406900c97872f0c4078803177d554e1c483270605473602d91cd1093032442388708d831bac32b84d3019a1b044548848a8f707a4051805710391d662a4863b025e1d64355947aaaa316748d553a18472195423380390c7622ec48186a927414876021921caa9f017c0c78090aa9b22f435653e5825e4f9203ec8c3106e01f2aa5c655044155262c2879eaa8f1e7c3c1877d06092a6625a8549153148662a48043025e1cdc18b9218aa8b47c405e554383aa2be29a8c05126a1550606d8e74a8c7114424d946289b3136463e527b8efe49eaa9fc5a30efe205c52c879eaa7b1bb437f8da8aa7717ac91952bb8efe4aea920d2411bdd4afe3bf92bea58f1daca464bdf82aa4772586cb0d03b62f7a955c17712664aac92950eda58e4b4a3b4c75f0ed239ba348c42d21d9129e34884a6aa73191c3cf55378b9616e4294843b098d54d62f592d4aa67167c24a54078c9a501a614c635185154c60d387b508020e8aa7bc6570d1a53daa97d21323d2473430381b0a3ab47547e882391cd147560fa823f1cd108868ea82209bfb00e46fe552d881203b43fe85c90b9a13c42c381c4aa57039c1599334a2cb45848b286e722b554a6344809f018247ec12455278a820c1a873c1770379439687190e70dce4392a92d1ed0181548e07d80f51b8d5486233939eaa3f05e4031551d813a03d464c5323896a4e7a64cc2810c7a32627eec26f1fb919766eb81051d09196e32d865d08ee46b62cd844a9fc33f848d6914f0dce45427f0d15322b21bf48af4d699fc24c8c6b490909fc33fcc80c82631fc1546e0d281bca807500c8ce53f9805e48d49fc53f78a5a1a049fb890caa33020c047818f25d954560c89514aa2f0a2c6b25515808e04649ff55138c7a0a049cd502baa2640cc31d902aaa27190c31e9178aa2305dc68e550f91a637746f785670fcd54360238166a3cb0bbc8f288a0aa171e941dd819d070932260d38c88a97b2064a5e55098c4a46fe2e68d4a99130ff48df4a5990f61ec46444a2194b2076c51044d989b223e2a83c3c108393fee1f488071ff6228243ac875114148ce3d783d30fb9250e4a19232aa0b06040df46018efe) (ReplayFast.packedGroup 6 0x8063508d1505c6003a063cc450d42345403f80c7276501fe693807f0402311203fcc45006e08fc33a8865106a47c43508d15001e096c4e78d2513aa34b4488872108c231ac03f84a9017a027464b811d25fd01fe62284671a46118429e857d0ade55646588199030e01fa4eacc45006e18dc11f867510ce23dc3298d290dce19c24e7c469122301ec02b8059192e1f961518cfa8d430b2c00781f505211a6e01b85c70afa19d442e8865242620d429c8c97037a015c07d934d145519d6007825b1d5a190431b8d2f0f2a349a29cc2ab054634b49d28cfa8403041463540c78b8e17142e185790af615f41188cfb05464e5c15282a1192e34b42788d1f038a1f9406386e91a51003e00794b31181003e00793e90e8a17142d9853904021f7a29cc7992995080669493e90b8614f42d98d27046608fc67d8c4503ca32c4100804b18d6348c26682810847152425a8bb28403079403081ef1a5214fc2a1802f01364fa4658831f001e19046358281035e4f640f08ae483cb14f42a1833b2a19003ea6593e927ca171c2e1853f0a8616cc3cc8d270d36003c69481e50402349437e94b3084608cc11f8cfb188a07bc030804b005e078463584cb015a12cc08c8a388847190429c42019a52532c9f2872918d60a04a6587991a4e206ca6988c083cb34a49f294cb0f32349c34d93e90c820794691804508461ca440d94d311820804354853984ca5382211cd23084234a469385c30a7a15e42d9856f1a4a12342628463095e2ffc5d8843117f21a84208948a84034f9434d93e90c8214e42088865122e080433a8cb108c2119c2118c448a73248c4e88431196231142308423823e064404b400fa7ca532c3cc8d270d364fa4694943b0f8a346c2118539001e244234dc6550ca633ec1528d2c8a731a6c34386a11a5a1c7c5dd44238a7a1d2439b87471a320c9c5e7400f910e4fa43e28d1b29961ffc32081e5186614e429e88f30846003c4e789f50d4e1d444fc89d5102e0c9c19d836d06e2280468c8cb113b6261c17d854725d524469f294cb0f32349c9f486410b8614f42d9885d12225384119823f19f631141528d2d0dce19bc23094d310361ca469284631a46132c94854e1aa2631aaa69d3e50b8a15ec119939719f550ee694943b15d1532e69894b307b1531e1ba8cd69177119c45d53e9a7d252ce694943b850231aa9f4cd2f07b21e4c69853e59a2a4f941398c6aa7cb3454460823d045e08ec6938cfb188a4f741b184131a3d4f5e1ba83dca7671e64698407f98d627a464b8cb1035e041403f8a07023a34929bcc5491a5d4d9602b80fd00f5146e2e1853d0b66132c223439f88620e7c28d46c181f21b029a6c1cd00ed4ca626993a910e2211c06652f784be3bfa848d2f721223b1c1368edea1230a0c1379090a5ef3ba484b826b21b5097612e827304f609847f4425d9d463acc12e8ed49d47098c13a8ea2a5e709cc13d8ceea5e347e4a0391aa8a97163c2a5519d896a363a8c9c4b31b252ff628a851917f939fe846919d047239fa8bdd17b0a221434525517b949214645fd4f0fa3263c3c8bd84b32305464e978919309623c8a978c4af096a3c52360c05b013a1b0270bc81b0f221f7a505ce17141629e40f08a06a5d34d34771526d834e4bda222c44525d254e290ec4670865486639093288eb7010c3ad4c99807a3262908c03d2a39483e01d94d29a4300ec69048bb807222ea83ec03920f911ae228846a83ff01140ff49e980664f5a4b7c28913d1044e089896e92ff17944bf48eb903223aa8e1c63f243122261f98888a36718eca814dfd84e6532a384c70929c11ab62ea86ac925f09bc4974def84c64eca66bc31727c9334e1ad9552997701bc6fe4cab8c7e487264fc049298d0cbe19794b298430124a66469781561a5a220c5e708812ef6011926c88d7163c235492f8d1224ba36cc6d90d312a060bb937b17710eee344809f1172104446191e9124220fc12586b3077603020ffc64325e607fa530c04d067e0832502c63d1d5927c601e84b301f202f2198c331072204e41ef49ef86260c5c82449eba5e2443a4f4c33913bd279e31f943a93c317e42e7857d037d277e107820d0c26005412c49ad8ef64de24d4c63d273910d631d954d086926362ad85ec92df04440828ee492d70324420883892d306bc908496388c2117a1e1d435078629940ef8aba8fcf1b84a964557896a45321a5d1ab0696155a3bbc3c71299176635c88070fd900a62ee83c10bb1008e0148a810fce258c011877703b226823bbc963245207643bb4963804625bc914896303aa25a23f3c029004649844f243658b120d922b3c4f70baa15842b385ef259637ba2b2c5d509364dfca8787e711f215842f7402983c200a21c1c77f10260e0a014c0290aca27a44b54565931a00a491485649333327c4dc498f8efe205c1c140298052263601181db1341262e33692828053498401449818efe0e0a4bfc3c729e525f62a48f9e82d3201c0b4496183be32ea4a8c7a50be2126c4a84779a08a3c8c13390c08eef556c4bd46bba1564384131916289b7101c26d46ad8b1a470a2f1cc2113b915964b181d712d110be4f39364883f107c4da85e50bbe54fa20fc5d7085d05ee2e687d68047008c0bd8cab083d05ee01189f11352262468b8a030f4e17e40bd89dd0be226d40ce86ad13de))))) (q (q (q (ReplayFast.packedGroup 6 0x4eb21a3c24305960a4c6ba8d6304c2171c2be83d91af61fcc20582bf03790bee4458cd680d70bec130809f06160d1c01d812f00d6091466f8879067a222c66b8cf480d701ac88c824a868f098404f830b197232b419e803d1996190410183b710b90bee17d833919710bee130809f00760d1c097803b04c2027c18582fb0c16092c39ac1e510f91a6e19c8c4a8ceb00ec4b443b7a3d209121a3c88f03cb47c44b441619a02344c1a38cd0827f16cc21585c3099a14f462d8423187501068fd80bc801f003c66a8161027e010419c94d88083003c66a813f02c2010468a85c30a8214f42a185b31a4e0edc6918c6b184234bc0f283391962152469484cd096a2e445e68237062e33ec68c835d060914e62548922876f14f40078cd523ee04fc24092cd05eb170c2d984ca827f05840208d15001e33546228339027e061417a8d27048231ac6948107076e481c69143b7896a41f217ac00f19aa058419c8c45008234542e1853d0b6619243ca94d71a5e481ca04801318d6348c2668cb11a5212d42a48b91179a08d418b8cfb1a320d745ac413f801e33540b08339188a010468a85c30a7a16cc17a86490f2a535c6978953240e50240188c6b04b6348c2668cb1020e34a425a85491532248c5e688c3027e20fc06142f5801e33540b08339188a010468a8d27048231ac08382f504b634a431886ff076e348c23394b1096a104449089170bfe19ca1dbc00f19aa170c29e85430b664b348fb80510996059429385291962283451f814514410bd6693800f19aa058419c8c450af215bc8d28d230926119c6918c6b008234542e185b31a52133413d8c2a82c3010468a84171a3501fe25492cc8083003c66a807f0516171c2e285410a8601041948307060a026e1ad83a28083003c66a807f1a520a2c68d8c6b008231142e285c30a7a16cc68c809b067e0d046588d2f0fbe06d43e291c31a464b348fb8105099614a4513409b801e335403f828b1a36346404d85c50b8e0e946948c6b0b8616cc9038d23099a12d45e385b30b86481c26683af15e5026e0078cd5061e0c4465894071a5d01fe0078cd5153a34bc03f800f14c2335203fc00f19aa171c2e2853d1962479c691854900fe349c32489531f3231ac1948d1b1a320e940da91c316320ee4571407f9962003c66a91e71a461524020857d0ade06642bc856f008219ac2498c451a46119c29e8187152901060078cd50092171c2e2853d0b6653346978041196201fc6b291e706720ca46918d290fbe346c68c83a50a921f148e18bef076e2ba203fc00f19aa01046588049299a34bc2e285c30a7a16cc1458c6b1a3634a43ef87c5036a2d1c2a48d23259a47dc24084ca8083012429e8543067e06440b2400f801e32c40b0807e801f003c0fa82910b8e15f404d81bd0d3634bc2e285430af619d467d82a1272e347c0208735074e2d92020cd1f054a34b434d8d2f008214e46938637001e096c2e385c5069e0d7468c83a7025e0c4c101885d110e23d417a82f906ee182c68d881f067a34c43e883da8ceb026c64b80410a72349c119865500b64cdc33a409b8136348c63587e5096a34a23f2c7e518d606bc2d9809b0b86133456647e58a72349c11e82330fca3452100c05d0125026e0fa800f00fe1a6c6978911008214e4693863704b6150429e854300964b6c325848123b63494254809b04060c2c1898319256a346468d83d3060d026e03f804b0a72349c43291f1013607bc67d8233139e25b204dc20101351a6e03f800f03ea1a6c431891182320a42431cc970d3603c4007825b008214e46938637063e080c43291f118d602749db469b801e096c02085391a4e18dc18f820310ca47c442e921300fe1a6c691804b10c6244467d82330caa276c4b689d5013701fc007825b0a7e150c02e802f18d6026c05e49db8a72349c32a8233139e2756a648c96939f01fc025805d012612041008d24922301fc02580610126120469282010a7e150c03f804b03de0184017809b001e096c29c8d270c6e080c43291f1017a31aa431c07f0a7a12a494884811a5234942598c6a90a318dc11986550ce51a6e007825b008214e46938637063e080c432841110c6213c03f8549124632ac230869a8d430c9c146469b8a7a1a84510453980fe003c12d853d2716348c02286430a721a6c65887951a5e1524510831f040621942088851124632ac23086a1812e06140a880b318d51a6e29c807f0a7a4e2c6918643008a003c12d85430322011c0b280970616118424582031a4a21942088431096231aa29cc07f0a7a4e2c6918643008a003c12d81f501e231ac0b08cb10a72346c14683190232047c1018c971a4a219404e84b12a8914e60fa800f00fe14e42628d248a7301fc0b08cb118d614f49c58d23035e170c2d984f30962131c29c8b31067a4de20b0c53d0a86064402381608a7301fc29e938b1a461e54a618d2e898b047c1484201821a31aa063c461012d01fe2e185790b6615bc622807f0d36349429c8c9701fe080406386471a521314691848f095e119452440c780fe3114488823119f6197c0f782010d423454063871b187d2446100869b1a4a311429c8c9701fe015c2bc85c309d600dc33a8a35146e219427e94128a7331143508d15054633ec11880370cea217490985388d37311403f86a11a2a1c9c10080c70d35) (ReplayFast.packedGroup 6 0x1cdc62d87df0f8a26f490b44cf8a7a479c571854918a10fd6308806b001e07c429f8543099d0bf6035800f03e20c2c29f854305fa0fd4308865f198a090461d84cf809201841088251005d0fd6185806b001e0bf417c81f10b8a150429f85b307ea30ec1208cc506820ce43248ccb197218b413b8cc70fbe1f141298ae887eb07c42e385c50b8614fc2a1857b0afa16cc0248061005e0abc156825704a21ff40e28cbd23ce331c12184cd04f62eac5ae83f5176d0bf629e8735195a09cc11e823b198a30ec157938b1922330404e80f70c86080c43291f1048602f217cc06b001e0be417e8cad099e08bc30244cf80d6003c17c873505fa32b4139860319220c2c0fd885d10ca21048f884cf0c0b0ac465742fd80d6003c15b82fc876f08bc1db460380d60adc00742fd882e0bf21aac23727450bf617c873500d6003c29e82fd04b60d540f386031926337c1938cdd013a03dc02d812f19de181411a8237187a33ac9c58ce7084212d44aa4605813a181441c8d208c0b016c0f39213103a1824a64460384b60c2c11781fb10ba2194420888723e2133c64e8327067a326c654812f29fa0d4415a8ca0899f027407b805b24ba0e8e0e480c886ab0bf412d82f90e6a01ac00783a3064e0cf41588cd11a2633fc64a8d0f013a03dc7c7885d10ca210444391f1106a335c05e89f1095212d46848d0706aa012c62082b500ae340c1f380c886ab14f48e384471a161184240823d26ca310217ec2f90e6a01ac00782fd06aa0e8e1588d0086ab0c2c193833d0562344c67f8cd1025e09cc320820310ba221ca7e8cd707ca0ad468142fd85f21cd4035800f0b8614f42d982fd045e08d411b8cdf19d630f419e938b19ea4bcc1aa8cee85fb1a4c0f882fd07464f8466f43a38b86150429f853d0b660cf49f08cf519d6196431692f319de191c1aac4cd0846339a17ec30b0caa0bf4193833d06aa4f8c64943558e2e1954a64886b10be37f466e8cf5025e0e8c15a8ce285fb337c64e827303f60bf4a6442f980d6003c15a833906820ca4035800f03e21a4c1aa830b056e0ac426782f9081a340a17cc277081a32846bf82f9046e50849d144cf9a9e35dc65c8d6d1ac63274680812f07470d4411b93a3099e53f21aac5410a7e1964324862c85f3358c65e8c4f1941090e66384b5198107f6139827719bd01ae306806b0c06098412181fd05f20d5419382cb0652337c14681b507b22b9c38e8cf686ab01ac19382430596181403581fd05f2180c130809f0a82150c1948bc119be533c206883919c647a41ad82bf0612324c1ba930e83fb01ac130809f061600f40fe835507461fcc65c832d1782332c320820310ba21948f491f10172222c1bc82448fe700f4130809f061617142d9832d0fbe2ba45e087f31076478c7b582030c8236c23f9d4cf017a1a946b846a1a87a080c3208daa87470c9c035435583ea01ac12182cb0d4107f603583270fe607d4306806b0c06098412182cb0616171c2e2828d07b2218c488887923c60d54117896906ea0e8c15d8d0103fa32ba4b4c5410a860db418449118b8e0984573806b013e090c2e285410a7a150c44583e307460914184837919720dac545488b80d6098404f85410a8609141ba8309075e0d6c6b148638e3a36ca3f9c03d04c2027c185863d040621743f2d1e927b5183603583270c191cd601e803b19591c5e31b863319e918363068cc3197216cc13082430596170c1498cc7099612cc0d98ae08c1b180c130809f04860b2c2e185b300760a4c26583d90c1a06d46b58d711af6043c34484b30e0a02f45da883f0e2e20b46b686310d6118362d985c30996090c165829304c22b843068d6b096635c2306c2610b66090c16582930b86132c570806b0616183419487348eab12c48c947358076098404f853d0e6a043c25884b3299e33bc6c98da710764e2c8f18c5b047607ea39ac53d1b3636746748c99096a041c6c7938b18a5183618582610b66090c16582930b86132c570806b0b8a0ca419687df15d218346ce87c51b41183601d8261013e043c25994cf19de20ec8f1943c8c0b0ca414641e589964f12035c06b196e180c0f28d4f081a3544130809f0216533c41c91e91ab237bc15f8c9a83cb00ec130809f03ca0d1a301c603082e01ac130809f061600ec3028329065a0c9c6ba8cdf1aee4eb432087548c0b098404f8d5b1a9e4eb443c91e3068f0c2c19c833d19ba0d1c6ae460380d6098404f830b196e33249d68329065a21e46568ccb23c62a121a3c64104050be61948cac83fb098404f824510fa0b646a1406b882e098404f830b00d60dfc1a3803d05f232e465e833d19961904101885d23d24eb466482bb195e08bc0fe82bf19210be61a3803d04c2027c0f4830b025e18349d6887910fa478c44581fb040608f411786030c0a190417c8829069e01543f2833d0e691f966808b591ad91cd66d58b591a2518361a38735007a098404f830b0fca00f4130809f047a08bc68587950c1a344a39ac347007a01ac1bf8261013e0c2c39a8d63067a18346c34735868e0aec39a47e583ca0d5239ac03d04c2027c1858d75067a36d4306c641040607960f28864843f195c10f460b8c1a09221a3c347195a00ec130809f0e6a098404f93db19dd0ede11b8cea868f01ac1bf8375067232e41b683390076098404f83470e6a)) (q (ReplayFast.packedGroup 6 0x1bcc329853d19de18c43439223122623dc4838885027e1ac41708ce7095212cc0838ce9187a120494841cf80fe32b40d782cb00fe050417c8cf319de1bb40e7873500162b5467986870dda07f467b83d907aa0cf467a87bf15ad07f63c8872319ea33a431c810f09660796a2180c2839f33bc65685c30b660a5c66f83d9036a33dc573872303ca33a20a0d2f300ff0be400581410672073c20b853d1ae235d46b6953d0d0e194c31886711226241c09f86b100fe359a0e7c27704f635c20b0ccc71b6215246c941418672182400582f90282073c0b08243036a2b540fe8d930a7a2b442a483411b6107f625a86ed1b29058617c800b028205840e7c5b30b8618242668d711aea359c37684b5172905062d985c30c12133400581411ae232e46b384b5035e2b320a0c1410b66182400585c502c2090c3aa81b503fa06ce29e8ad1096a10b46ce848b159505862d985c30c12133400581b3159905062d985c30c12133400582f90282058461d8c5118b606d425a8acc82c31b942d9860900161714083816104861d540da81cf03fb364c6c787230fba36643e18ad6839f18243aa853d096a36745688a11085a14b4565416184ee16cc2e18609099a002c17c8acd036a33246638161198218ec09f4161820e20b444282e0828335c46258cb91aea359c13d8107006618ec25a813f123e24848f5883323e20e6405e80c30012050403b400b82c2002c11a822f05f20b2c2e1853d0b66073c65683b719e630f4677938b099a339c31d84b5027e247c8f5892319ea0cf414b94c519bd073e0e783a902c2002c11b823503ce0be4035800f06520d040fe8cc51b52355c6d581b50cae1cdc30141fd8b6617141d487df0b86182426682fd1876316c62f81b503f90bf62d985c30c1213342e283a90fbe01249e582fd198e35646d88d93036a470c3e087991b650bf60f382fd1992330465b8ccb0cae1a1c210863b027e1cdc41242fd83e214fc2a1803b036a07f46da8d970c7604fc490825123e200bc92e805d195107f60f387c50c7226f459b84b51b2a355432b86ed0d0e1cdc90a41cf801608dc0f382f9067232e46b88d751ada0ca41a086870cae18246a78d771ace1cdc31c8549084223c4208839882c309dc13d92f3067235c2005c00b039e058413b83391a0105860e7800b0b8614f42d98161259a47dc30484cb1a1612041208c4082c3002c68781cf03ea32bc01d82f91a22341c31d84b5027e247c49091eb23e2248c0b081b50216030a0e7c00b195e00ec17c8d11061614f46688273047a08ec6858c412716341c321820310ce20b4687813f8dda1a1c25a86b080170be4035800f061614f417e803b027e073c0fe82af0cbe4bcc1a3823b00164f749c5834f064e17f41d18865194e36548f8809d01ee12d405e43278616364c193833d0c8635648eb8db0874714f49c5830b0c7a17f4376868710ca219c8f8882d0d6212d46908ca280170c2c61c8c5b013a03dc193833d0bfa32646248c5f10ba1cdc420888700160e8a1a3d2f3055e00ec185853d19e6324c1fa892110ca223c67786ed0d0e1034673938b064e0cf41a38cf5025e335ca7e83e5055a108a206c40d0c761ac21fac0f7013a00ec8f883f519ce103497980bc881b12d467743f5908e47c407b809d0a7a4e2c3238c3d00ae033497984d3017a33a4254883c83fb04fc979813f039e0bf417c806b001e07f41fa836d0b8e17142bd857d055e0ab43fe8ce3038a133c1278b6487eb00ec185823d067a1a8443291f124ba0abc65241fd835e0bf20e7c13f05fa0be4035800f061607f41fa86110cbe19440da8605007617142bd860d055a1ff4206857d055e171c15681c50a82150c11e8ca51afe4974267883b039e478c02582030c863642328ccdf047a35b2306c60d06c610362068ce28c1b08f41b1840d1afd1816302823d0476315a302cc3d048233aa1fac13f03fa171c17e82f900d6003c16585c50af615f415782ad0ffa07141b6822d00c2108c14b84cf036a0fd466f44cf95ba2bac1fb8aaa8847338c11d8c4c87eb08ec625413f85fa01ac00781f10b8614f42d983f5027e194412894fb23ce193426683391ae235dc6b3827b084504fe1fa806b001e0d042678c4b18b6317c144827b23ce04fc62844cf87ea0d04035800f05fa090419c803b1ae235dc6b68329055e18246a78c9d1ace07ac097809d00ae10842a4881d11720e621fac06b001e0fd417e82f90c0a0d040da827703e2150429f860d0c5a53ec3288c5f04a6133a328c53f0a8601249d3460d8b6617141d487df036a170c29e864f040e13345718ae915c250342a487c51b2518161208341036a09dc01d86051b560ca415786091aba32a46cb81eb025e027402b925d08422512302c5b30b8a0ea43ef8107036a18141578609036a14f4194860d1ab235543e28d6e8c1b041c03781b500760b2c29e81eb025e18342a481211441183613b8d9319461f1404e805724ba26f44a246098b8614f42d992cd23ee11fc2654605859614f46d48da706521bb43e28d5723862d445138d910e5e14ac96643f585fa0be4328865f07ea09046d4832906820ce46ab8dab1ada07ac39b8277036a180e6b68dab0b8a16cc3ef8da70dda1a1c3e286390d5e26f441243f58cbe0bf417c85c50b660fd462e8c570d360ea413b81b506520d046248c5f03d6) (ReplayFast.packedGroup 6 0x2b8e13c827b04c63b2a56ec20d009204820c9c52509d5062e0c994d503152b2e00f801302cd2a66073849691e3167454c44bb8a1210b425d425d84ba23c254cc5e9234a2e9c995455d8bd2157254acf7704f63a5a545d0991db209ec85f4a85950a09841378f88950b3a641318e9c91e323c451fca3f05023f7251fcea504d23b1a51cc01526b928d675c900104c23fba518c67710ed28362d885bf0fad2826165811501fa3a2a500c2cb26be09d41398f228f631b743c394a88e731ec439c87fc93f31ebc4fac5eb0fbd27c602694050c2a084a4edc77f0fed27563bf82e10fed186e308861b268d273e2f3859b235526f629484c892db17aca40496996ae2b1a4aac4490ab525162d0929c9227172c2dc852101ba131c025812292231ea440987dc920f0fb4a5d48f184ba3ff484b82671dd122f69a7820c8d6718ec33388bd0d650ce619c8b88910b28240ee888491b7236c7a948c1826653741e88166913f227c4608fe304de3aaa460c28104d23b3244fcf09204a099c856488b83b6078450948859412077c0e68a309107100493648638dce4f0a333c63b007e10c217ac0770cce4e920ebc58b03ae047417a47f38c6e08fc75641d78b16075c08e81190fe6013c0cc80db078520f6599882583be29ca3f9c53d255e146a3f8c5fb18251c7611c871c83af046408e858b0fe2314c6c782e70fe6170c2d984c7091e20943e184671b36075c3e0cc1303b62cd20ebc119023a314c1518d091b1e00fc2e185b3098e123c0788b83107a075c6cf8d9d0dd21e643e041d780b203c432c88c719d208c46ce82812a2621948f888350186075c03b483d823a0a8c684811918a620f432c88c719d208c45c9483d8b8613a46cf8c0d0d72515460b4825823a162c173806b0fe51fc62c582e70fe604742e185b3098e046424787f1104a01ac08c8c5108d2364408e85c30b66131c41e8d930e021e646cc4825823a04642e185b3098e12c4232846318ae209441ecc1303a62fdc06e8b74904b046462d87010f3231823f9c11d0b8616cc2638119091e320c61a8c8108ca1fc63e187f1180a35e460080dd28ce2dba3f8cbf70a1a03740e98b708f872fec0ed8b228f8301ac6cc8c611b4636cc01f91b308ca230c5fd883f106e077c0ed8079001202ea3d9c75d0e851d562f584ca8e6b3c8c78a86fd1e391c7601994148e2f179c94d46b586de50d2357cf15020a39c2350d0b31e22099c819469b80b2240c234803510c119461478d6907b1191615781208c1b1ec43d98e6f268d0dfe8a0837f2235182600992bc86ff0dfc855460583220482110c6550c6e08821a3d407068d090e1218e108c070d3c1b944cf802a4ac21dbc01701250b8617084cf0b9a0eda170c2e10b5317f42d48af88bfb076c0e48b628b53074c55644cf85c2133c29fca6b03b62a32267c2e1081b077caa143f586de0f0a1ccc05b2a950ce65c582ef17190b8617083c10f521ed41ed87b107320fd420683c306720dbc1818e6b1616108e0e98aae86734f041e182e107821ea43da83db0f621fc41b783030672203c0e9911b05de2aba19cc3c116160bbc88d880d08360ce45a5440d8f6a2ac40e98b1a87eb0e643da85cd07ea2c6c0ef83b714dd0fd63da87b10b9a352c181839905c20f043d483db07ea077c2048e6b243e29b21fac7b50f6217346a5830307320b841e087a907b62c2c2048e6a873310340dc839907e910363da81db03920e645b543f583aa17343da81db15220ede204921e8487090c835439985c20f043d487b507b61ec42e683991a960c0c0ea81db081239ac90f8a8e8747494c0cc439985c21ea43da83db0786076c7b0836f07821ec43da830316ce39ac17787f12236203420d8b7b06730b9c86342f98cc2117a170c2e105f20ce21a3d2070c9a32d219ec04d29ad0ce63d482fd83b607245be42f985c20be43d487b503b62fca17cc2e103b61ed43d885cd1a960c0c3d481fb07b60be41778be085f317346a587a917c20f94204911085c31ed43d481fb07b61ec42e68b1f05c20c0c58783e505de44443f8911b05f22afc17e8b4c864f227c45542fd8836077c2fd81e1218e29f48898a27023a439a17cc7a928710b868df87a928722afa121c23f1f9907f60c080db038907ee1d585a8839f0f1c1d88aee8367150ca93414187da4a5c91b40b38d4a2b8203fc3fd25ad01ae3aa919d1b39002e03582f900160b2c03f879927d901fe3cc953c80170c2c005807f0e6a05040e781fb10be220c08582e080d701ac20d84171af501ae185800b00fe1cd40a081cf03f6219c47b882d05f223041ea824305fa01ac37b87031b5d01ae17c8141039e0c2c005807f0e6a07ec433882d00d6003c46088f707aa090c17e85c50af61fd442f888310ca07c4165853d03fa1cc42798339198e0cf425483271b260b8408380b30366316a19ec8c1082207c412985410a7e0cf46d889231b26191ca4b433d8a8214fc1a343398a8214fc31e8339067a1ac435a86850f7e36d41a3c645292d0cf629e84a9096a0c9c6ca43398c7a14f4343813f1be21abc25487bf064e0cf46cb43278c8e20f217ec53d1b6e36cc31e86ed0d0e04fc3588d99095212cc323883d1b45090e2e2857b0fea0b2c39682431b5a36dc31b922484870b2c0fe870327d907f65cf88031741073e03f82f9039e33ac0a0800b19e6))) (q (q (ReplayFast.packedGroup 6 0x32a42d181771786550406d893307c606f40cd81a317ce2efc656819913922f144ec89dd24a532b62a281670322013409082e3053622dc1eb842e977f2f544ff8a0317c62e740a4925305de140c456889302420c8417181f7177d2f9e1f18ca917922fd44f189e517ae2e340a492530ef6140c45588ad1bba215409085d905c60aa45f588b728fa4d645f34ca9875e0efc5e44a4187da0fa452045fd92a232a41df9229194e17f2654c95106de25449148ca71ec20b440ed81c916c62d9c5bf81490ef60fb45ad8503115622b46ee88d90bb21fb45bb86b701be51f4a088b731c322dba653c37112a332644a883af03aa076c54849518786326416881d512a23296aa08a0a92a3076c5488aa7151e0f944a888a0993717ac8dc4c9998b2282a2b0c5612a3d10e626484cb08724ada19ccc9906de326416883391936328e0ec81db14b932860d383fd2619326e0ec81db14be0dc451e80291485326619c8a0a978b21d42814a8387ca140a19ccc9915060b441158ca10672076c5f9836f06e22f841e3d32d17a50ce665082d10456326454181db078e328c0ce83e907960dbc64d833906e22f1219cc3e90f4631ec4ab895f249e22d41c2850306e20ce2651c371179200a41b78bd699430b4465081db185d3286168822b19322a0c0ed8bf5185a06743d2837117aa2e7416d832706de2f8a64cca8305a208ac0ea81db15262a945518aa715220fa41e58a8d193232761b68a8e99330fa40ed81d518f625464a8895e992f100ca824a8385a22a0c1b78c96928b211c064488d811e1e644a243cb90060f1c2ef8751111a0f2a64bca830392076c64b922905f9325e64b92291931326e1b88bd099332d9c014837116c5325e9148b7e950707240ed81d524c22a0a115d3b10456203c4018c2c992b0f4c3ec4c9182ee06f42dc87d699071024635933500462a62635c4090fce03b42c481c298c316d434c47f98ff61fe42c494f498bf10040d383a6927f3e8c20d8f8085a30b4449f8c5d86e21dce17094a68c5318a42a286190ee607c40f6829118b913162628198938b076c0e489c498bb07c40f6825d116d21ee1b780230b46205c3bf85f70d021e5443d927b0a820c0400f817525d9315e0a48322927f24fc1684c5383aa2a9249fcc8f07851b7637080231cdd11ae91392d085a3076c23582d10dba3d8449c840918ae21b41ed836f03b224fc99a8a4514860c047354b7b85be0b6c51b446b83b611ac1688c29151307245bd4891877e073a2b0c5c703790c8e17791af064622442b18561151131461b78b668dbb0dc416846d7823e1322235c2d118a631740ed81c918520dc417092d10dc2008c4ea82a90dae1b741b789810b461dfc4e28b6b16ce2d8c5bb814905de317c62890ed0f3e31845b7846b24d62dca630c5a3011e19fca6f87b30c59317e7c6866521a531761688c29102631741e382fc98bb076c62982d106de204c61482fd03921ffc5b38c5d16d606743d28371064e2d8a62ec1c91852204c17e85a30efe17dca5487b10dc20dc45b181490ea21e4c3cc8b5b18ba0b8c93383e103ee3e84530901c98bb35248818bb300d238e411c905898a70b6c1688c2903b607245ad42d194160f0c16881db03aa24e462942d183b60f0c0ea9541154631641688939154913b606e84ec92a322d42818a8685a31ef45478a9107ca0ebc0ce877f0bbe14ec20487e7153e254454d82d1035e3bdc1ee82e3282e3b82168c0db07ca26144c481c303822ee4a9b8a9709fe31741719277150e19b41684c5d82424e3c54382db1f05316693083c2929703744a5469789fe1a5a5c0cb8118a12a4e1d783c71525315e1df83c717a5314e551880d15492e06408880f170131465be880d16f51c4628687108e1f1a94387494f8dc252a2495c0e301d200ba0fec4012675060e0c081fd01b6060ca9b892a85a3512c35382d1129d313e29293f0989b037c8ef82c498974724299432787ca0eac1778327083931260479458988b077c53b4327864e0e12620c81925bd30ee94a8dce987314ac94341ab894206ac069949293f30f4c4fc4937a3d224da619cc2b05d251141c5943297ff14ac5ff4c2ba88a481ca284c1189e2008a600c25305252ffe40c907f0e6649ac24f8a3097f71dfc3fe4bf98b0e4aca598cb3103b630425fbc6d108121fe24c5c08f128924764c5891c97df2fbc5fb901705063ac25fbc27f05023bf25f7cf17207209f48ab4bcba57a02524c5d1f906951a5e2cb807513150e5e1cb83950d2e173a48ed34f25e24fd4a3946cb8d9624720fdc3c103f5073e0e78afd075e2f2a5e7ce9b1f3e09bc7bc4bcd9cae407c11f915c978f3c148b1826f21552f065a7880316992eee43b87d8976f077c4bc4bb58b3a06444a14bb3832e54625d8c31f21a125a66568cdd062e33d22b5c3390ad60bbc4b44bab9e420c5c7794ba7a6361f625d0c0590caa4cba5cac7af074909ce2148272972716d42dc80ac84bf097c85582771db5097e130825f1e0913a6213842909d2008a5c8c45116dd2dd634a87dc96e315ccaa44b5d86824d425abc72d05622432139c4270326008a138c2731c8209c413b8eb884e73c1480f827321c117c6369802318b1176e2f885da95d32ba411b82351ba12ba66e182411d852b9e6e38ebd04723b9a571d09115c62b9c13092f695cf2b8c85482771da9) (ReplayFast.packedGroup 6 0x14f42d194a907fe1ec403482d102f2162c1909469268a139c04792a68643076c0e48b5b16fa2d8c1df8a8924ce0f8410686a703ee40620bcc17502f24d1401788cb04ae52241f042d18dc22ddc4e387690d6e168c0ac82d10ab62dcc215843f172223320fcc36f064205dc2fc83710a7a168c0ed833926f624cc9308ca902de07e42f18b0d13b22f5c5c588070f4e0b6c20e8baf1156068c6ee802f0fd255543ba845d17b507e60ed832106e20ce4930816f02ee4dec3a58ca90fc607e45e88bf105de4cb434587ff175e1d942e694ae83f3076c6548177126607e45d780db0b96068c3a941f9900e07e49968b888ea7201c3bd89e3171a27940178503115637742ec87ed17d61adc9f9433983b607645218a5b147a201c996922914890c861b7817706e2168c0ed81d906722f545f18c2d140627fc52f8b9d077e2a049bd893305b60f8c9308bf50e962ebc06d82ef0b9a068c9298199027a1a2c3b283210ffe3242190c41d115622b444c889306a60c8410b82311c1e1e64723468b903608ac1ed911a86730dc4436833918521a2a3a5c3710b460c0ca5194df0cca18540478747a91a2552345c1db03b2290c52d8a3d148a328c3458b7b064f06743d2832689af308c5bc8a2109ae2e5c5ee8c29184e07e49308bec8b5f076c0ea83c314162a84aa083c31546076c0ea8a8f0b5e2a9c543874703f30fb440381f88e8f272454845af83aa076c1e18a0b06e626244c280db0812320c0e08013002a16e42d74709a1ca1c248b786f722e51c463b2881329711a2e52e880d14b513d627a92a88c53494ca3a462588162d948a042ff85fe17f636e94a8897312e46058803184917961fe80ed17f213aa1e3c3c717e5177e2f287768b5f166c3b58bde87970b7ca13433986720f2a2a7c7850db9151e0a9815901cd135e1b78aa08973302c61343cb90261ea43bf85f90a7a166c2f48765245e4e349b187db0f3e2e1419d847702ee0f2a256c42f07b1110e352871087970b843128372876707bc0f882c086731d9440987a924d50c9629494aa85a3110c3b489ce83f30ebc5e241938b1e13d426b417380464d12050c1f9032605cc050833905a207241b7832508162d940ed8b6316d62d9c0a4932d05de3d8420d82e7219219947c1432586de4ef41d985df05fa20640ed8f6116c605241df83cb0e8a1e542568325112e239c2a7858f16de114e29682e708a512b61df8f6103ea07dc93383d305d2151c147819116ad0f2e5b3877b014a1ebc40c8c9524d622dc5b984ad16de1a0494c8585079512b605b81490bbe386421688df11ca23a46ee88d110b20f242d585ad09721fbc27986b705ce49921e5c08f0a5a54ca1d9c36f03b62d8c05283ca83f30dc40b941b78a0e4a020c9c1c905a202840ed8b7e82e702841e140a587da0fbc5b340a186720b44052819303b202820b7c3ed07d22f5a050c371076648a4256836f03b629042f985df0a764c4c4b88a4312ea28f46548a45146e222444d8149251606743d3816f02e60c8c45188a50ea61d2c44a889d10ae16bc1908353036e1a2c05081f9043647822a6c5f108524c0401144ada4520dc40bb881901b60b9c13981bd0b72173425683d7197d12b640c87d70ec61d743ca8629297d12ae05b8a4e87670dc440c81db177d064e052833905a2064c25681db03b222442ef853b0bfa30bc5f989fd17a627ec52e85f3033a1e9c1f4814906de2f841d9889b114622942b1893d10ae16bc2a68c39036e12ac60a45fd912217f43a383e90796275c4e9928914791d1e5228bc92a8200a45eb45fd8bbe2f545fa8a5f02921d44aa0832317c515860bb85f901c624ac2b0802e895b0dc40524193a45202920a3d14f202a08cc83440a586720b4405284ad03b632940ea8a91075e177c547874703aa051c2fe8a0b151e1dec2f9881905ce064c476c6812861064e54d89851312206406d81930e9b1f5c2b6c8190b9a1eac0de89410aee16243cf419385ce036c54b93190b6a16e40de816b0b0e15b40c98a9e8bfb07545488ca5075e177c54785fd0e8f1d143b38c57151917f640c926b0b9241fc50544ad8672029448484ac8a8f0f4c174893e895b0dcc40c876707a21f62229c8190d021cca052c2d1139202940a381d503b62a945468a9107d20f2a052c9c906720b4405281d503b632720a3c1d50bf902962ef853b03aa282c0ed8a9318a62a4455387a30eee200c63d819d07d217cc3bd895712b2257c4778855249e252445a950b070e25fc17880a50d12314c3a68747152206744c189871526177c29d80db05ce12b40db81470a8e114c43c824904c61072229c82323a605cc22988ec895b12b4093852b153517f60ed8aa6867317f419c82d118fe2a246538aa30ffe177c0bb895110122f440a483bf24522fc40ec8a5b01b655040de8be71619329e1b88aa298ff076416885fd18fe2a241b889512452076c52d8bf117a255049968b0c9513076c5444c7f8bfa2a8e0ea81db154527269308a0a92a3076c61645fd83b20ce416885fd0ffe201c40889c912a22efe2ef8a5f17aa05241df8bbf18fe2fd45ea81772a82036c5f181bd17cf1734191874519212efe9148c7e92a3201c408895093930dc44a8c1d5154d17f64a8833905a217f465381db039227245228a3d14be2776996836f148527264e48b6316d62dfc9968c509393)) (q (ReplayFast.packedGroup 6 0x21a457288950d7521a64348e5691130a342ab81e3111214b4291811d16962cec7a49231157606ec8a0898105522d3c35c916691133c14599889722a90a367828b330aae222444b9155023e4384146889b15c90a362ab8b33112e455408f80f1051a078a444cf0510c62224572889921c2226e13d916291332c9c5998ad3112e4554393915d179a47e4a7348978966458a444c8891e09218e7828b330aae078c5a5886315ca1aa48b148639cae00cc0788862912b0adc3984893830e3e8a448c4b30e0a2cd2444ce570066155c078886303c5155e782855721c2042c511428d849e218c146803f27324532434c03310c7096c1ba824f2156027c12291fb01711dd68b18297096a163a2abc5570ee9216e07a8f4890b3043450e455785ca155a42bc4b3096a45542efc4812299155e5a58b3314461dd428891550a6e155c240914d0bbe2cca2abcb33169614442ab915490ab0a8c839455795a62ccc0f191630d8648cc2f485571e0a458c25a8295259a45322abc285179a3c1423f85568fe71e3c03445e1896617823f7d14d096a041450e46c9856e3d22312c09d01e602e22f0c1091439163e8fc914c87cf163c462438788121b443fc41e387ce1b2406d8b1b0d920f9c7a4862505ce4384aa08b0b02de2d3c450895b11ae256444e8957249e1dec3d387b501e22ccc3728ad3059a2b940f18a7906e605b4a5e8359169a362411a822f0bc225348ae8e57203e1d149ba86810f3a0cfc8a6855b164e10b45a141e381e226c44da81b9030a2ebc93f812903c6066c5938b3b10b60e1c96c91e90fc11b2651187ef0d9243823f7c77505ca18923f4c36f141513a639b84e88f6b3f5c59083ed16011ece12d82ea8f6345342efc5df1e0918961f3862516362d2caa08b0b07ca45042048b4f0ea72f1456946259696189458d83e715a631ac0768b4f1cea0fa45e28b0a8d6b142452746258a66455452a875287cf2aec1f386b50c4a1dcc1b894368ed3043c78243e787ce0f0a3accab5156610b455c4247848e173a1f3c76916362aec1f387588ed31da45a592d324160aa4870877785b62b4a3bacae51666288c05a8f048ed31b0c8b14759a2820dbc2054753949e14cc606850522a91d361f48a2e8e971784a4e46d987de0f9c5f446c982163c12059c6a701651b0e5a6942d16651af615991408d1747ec9d642c5846a3f6a160c251058a354c16046678996048c25092528cb70ba4a2044a389461b62314c76502c51836140910a8c0b38bc0798f3680ff069c03f460380861d62255d37b289d02c605884aa8bc714f469593910b15177e25a91628b5f0ba4a2345ad87da17622b2c90f10e5153627b856489d3010c4f343278f4e0c9a252c4e90949151e0bc928683f707ec0e744f58c62218a273ca3f04f63a8a26bc6352439117608e921886cb15f41b2443f938a4f220bcc42702f10ffe3da8c5e87e30ccc4f843c9806e1fca1e3c4b50ccd0efe3be87b2875f00e48d943a38c6e37f21c2d2d30d861b24367802310ed0d261f8900c8677184432d4339902e49ea193c3f323c90c8605191cc85fb01bc8ea42d183e254aa139c8690692473a0fcc0f71bc1076e20480a483b30b94a1740818d7202044a341c9a3fe06720d4c49b09e906760bb8933074505e630b86270a9905be20486d101b61fe20b5c42708523042052c60d2491028605281c903b602840b7817916f207240ed81a916d60dc45b1877316fe3d841738c5107d21e9c0ce83bf069e479444d82ef0816106c0b590c926f61d2a0d4c1db039207545be81a918a107563b285e910321ebc3eb41a983b607244e2837116c60efc3b98b7f07da0d3c7b082e7100631ec2ef895912b6257c51d889d11ae22d420e8b5b059a499c12781a90da649bc06f82c327ba4e0a0d4c3710e8a07543bd85a316ee07640a981a9254e04ec2ad948d00de023c176842b16e62dbc1ab856308d907661b8874503aa093c1a782e70b4607642d89433235507661b88b77138e4dec9a282e724fe2dbc0ec853d0b46503c00e862883b3093c17382c1058630cc35b92d916e5075617385a3285e481c0c6855a82f3076c0ec817906e2076c0ec922903aa07e451e8a4513ba07640ed81f912ee25cc0ea87ff1006328c3b2922f0bd2151c3a641f983b605dcaa0893326f60b9c06d8baf04e6068c0fc89d90c5107e6914837102ee4dec1738baf0b72173416883db2a821d2c0ec81db03aa32a40fc83c717e62f4c20d928c85a31d9440c87d683f32ebc2dc80db05ce168c2ef87450c0a47720eacc8f13fe297c501928882f327dc4f99289144105be0ed81d5130a02845508a0b07860294aa08a8f02de2a9491788eb0676180a0b7c1db03aa0f0c0528c8f154e272454887a7075e0674505954102de2a3c06d82e71306261c050880318f6177c996895712b6493c4a488d7070e0e144bf868905e618e43ab893b11e6049c295852d0a4a2a6c54b8a9f0d7a4b62052c0a10392076c0ec81d50b5e135c1b781db03920dc40fc8b63077e3d845448b6702f22dfc05288070ef64cb45b58b5b0a0622ac4568ddd10aa31ec56187ed0bb20bf42d686b716ee1d9491785e928fa04f45b991bb07920f4c933417983b607241b881f916c62d9c544871116fa2e045ad82db02f20c9c5b5417983b607240fc83710e222df4170877f0bee271c4e28f611512) (q (ReplayFast.packedGroup 6 0x47a48f8882d114e04fe92e95010d9102ce0c8937280ef02cc72b90e1001212a48b18f05006609ec08380c3107620e441f8915106647a44168c03215601dc8aa84c90e0a01442ff813f03c645743188241275d078e782827b006600242548107018620e441d883323d2300c85580510c9e0ac48398059046a01ec23091f729ae065ea0492c6827f45548b1916729fe18e4a66916880ef12a413d813f22ce21040838033056e3d2402b809d056241cc11a8077039a032209fd50109ea18ec31c915d229a45a4028847f27ea1dac96d40cda9ce2744a3b88ca8167395c87080090952407c01b823b1e0a09c408380c31076478c1d180b32739032e0ef8a7481674574320879522d100268b18f0501664554259800901960334047883c819b032c066800922c63c140599155096604fc0f191f9164645342898463166a457417493ca819b00248b18f0501664554259813f03c6407c1408ae101960ba459a883d0a26023c59140cba2c63c14059915509662162004d1631e0a02cc8aa84b3027e395c2f080cb03fe00248ae84910dfa2cd417491e68013395c06581ff08c202cc8aa8f0522c612cc0f18009229a481c1b88824801319240848033096618ec46f88a3075e096c00488c3042220dc026889300f1032e8b18f0501664554259813f03c607945918513166902ce09f8f0522c6032c08f88e922ba18c4066901f00924e648a684b5143a063c23083c711ca104412d826f122e4f1c855864d05321f648398b370caa02cc337418f8126017442d40cd827e032c474915d1e0a458c14080cd08c2215c24088e522990336474915d023e35ec6be88950dca1c848b380cd0466025c8398197031e018417b822d054639d47b040cd8ca618c41329512819704fc78291631cae00cc066820101e204747a4809d01964574434914d0c9e4b348f392072812151412d830b1f4618940c3883b109a0542065cf05027e080408e8f49013a03c48b180cb08c211fc8a6858f8c764c8a065c13f0e4e080408e8f49019a3c148b191f90a5e453426884b50195139623f91f8840303347828e57006604fc8b182011e9203cc4b38a1d096a45348f3920704b60a1419f83290c4a42ac7d1911b107204bca3d42019cae04fc100915d09ca08e442a455784b60842272c1e30793078450842019cae04fc782916303c61c9c2ab847f0fdd03367828e57006604fc8b181e3203e0a040ff88630aae14bc078811d09a23d2402b809d0c4a20e442080cc83ff04fc782916308c20f240ff914c827f3c148b181e321c209ec09f915509662244398873304024dd48a6863b11a213f43698b2e84033c148b190e1027e455425988910e62080472b8125057a41cc11a8acc827f0804782916321c209ec2728e5702363d242c79399229a00fc31d84b5118a4974570883b107e0a4c901882d027e459c3b4915d06aa0ac483947698e3222622c7c20109ca395c08d8f491e0a458c870827b203e0a5c01e8ae124ba12d441d914d23c64dd41d1915c89cb13cc10080f11e0a458c87081e30ed21394230852d116e453423f915d0dfe23ba272cf0522c613942c747699e0a00cc078916321c209ec80f823b2a2621948f88835017200244754201a1c23c148b1820122aa1da42598a1c84031dd472b90e11e0a458c47982972732453446282010a6d23ce3ba8e571e0a458c870827b14262b8407b84b510ae3d248a685370a624dd49a947759e0a458c870827b0066041c2f08a1d1426455425a877505264534230847f22ba1bfc31882411742289483982b10e5923be1208ad491d7077c03b48e98e4e122c44a428d851a239e2878bfc91971b9c9d5445d813e1a247d186b1007647d21e4ce570066118480f828107924384083823b135221948f888350172002403d43c9a03e0a0472b803308c2232c8aa847f22ba2f341e4886523e218947a4845d22ce1b9c9a048cba03e0a0431e8e57006635ec6be81090966225c06191671076478c7568bcd0462196483983650f1e11da462c46110ae18ec1e3827b116e104446888cb01ee24848aa809f1e92231485548e5878e1044490863b119613d404e916708ba3d22466c09d1199237e1e38411124218ec46594ff013e0274364d1670d9242aa468c03f021e12c497a80c2919b03e444448cb807e549421848c589160adc8ae84f522cd22de01f827b096a0f1c8f680c2914b041406148a3821212c49cf41ffa03e395c01f84b5078e0a040ff88c3046220fc839862505463d2244dc11b012508068b1863b21c209ec01f853104023d2492e883f105a04fc36991668403012410048998cb2231a272d1550066041c13d863b096a030c41d8839107e47ac420882d13a204fc8ae91670e3214bc26884e51e92015c04e80cc851b0a342868a4c9113118c4444897818647cca7f4895823e14da444c4b10c6a4e7a431c6e51cae07948aa87270e42218c8b348698c6212d4a904863a2ba194c3188e5710c645348fc901f179a0a0413289a890c7194c31884672962104448b866e83cb042425981e505ce29220f2c4b302121b94019846908ca45748a6871b23f2459c80f8687050218f40f240cb813a395c02b80f10066078c05d88391082074c06545578a6e455408484b3051b29442898a4883c72ccc782828d03c6215c8b141e3851a3c142ab80f103c62224431852d024a) (ReplayFast.packedGroup 6 0x1b3436986d10d8e008c5dd84348d63077c53e468b96d2301a302c6051dbd1a1e569880915b119460f681f10ca1190e3ec875d262a19640f886931332190a337c76727e9194e328829326a1190e0f8869317751806370802303e20ad4300427184e22d421cdc01d002a02521b1c39b06c5080e0f682028c63167c31880510b3e53940248631a99a49ca2b8d1eb19550e6e08a81071df507fe1cd87410611030e0ff80c30182436c86e80090dd218c45a541ff8186030486d800921ba1ba40ff8b5104e200220ffc0c30182436c00490dd0dd22cd40ff87d90eca4b3486a84b51dbd13960248570868f0d041a343a39732203c5cf40c3801207fc0f687310e5a192433b83a30a3e008c06143a3801207fc06090db21ba1ba434387310e5a139486a86490f2a502486f8f811dbe1efc1d14641a40e18f62f592c10fb918c6407880916a22d4c312c5eb1221030e52c8c3b086902fe02884cc800702fc00180c28bff1e7c3c18372869305c41a445e1801209c45a892d30bbf2d4c4048b4a89eb00cc03d4405880a4ff222ec00b18f110d65e0880f10122d52218c431182e200c60a4431901e202460e441196a62d2c4008b50874712d401f854908690d8e6e4810f04150af615e8dc901ee3762196c29315c60f6215ec0fd020e3a1a13ac093012e168ca8f4271901e2d2a132cd771ace152465c421fa3d253da100c65f0f3a1fca0ffc0cd001107960f28df90482405a0f2c23d0476393a022c643008a10c4a3b8850831f118422440cda6ee0a5c1ec40c18836002203bc4610d05002603b80090952458c0ff915d0c623c140f282011cae03048aa84c90dfa193c8f392852812096c22e90aa8183033403b82011cae0794024800922c63c14254811f05560a7c7a490ab013a09bc9ed887d23e2030405f803f0bbe063a100c1ff22ba099483980091e0a00cc25482011e92027407980bb1076480c481420180ee0aac06641ffa2c6033403b80090e36196478281e5118e07fc03b80cd053e42ac137809f001212a4019820083cb002478291630952407c14082712156027c0f2821e84e301dc14f80cc83ff395c0ff84870991030604f826f0181099606682a500ed08461b68b58827f087c992939a819b459c03b800922c604fc066821104b6458c34384a904e24f2c6b293c70532479c8ae862f0c9a41cc8a6865322d2079c2108a61065209947d140cd827e096c8b3916304ea0334108d0ab04de3c12066ce5722c601dc00484a9053241cc108915d0c6208e48f380cc842301dc14c907300b2079c00484a90c92254c782821123ce00cc026914d1f46108414e8f4901e6027405d883b23d6208c491812f22d20cb488d4275827e09c68b1901f032f0a0478240cd9cae03348a6413fa2ce458c03b80090952065c8ae84f51236247c8f491eb027e09c472b827521564eb404f8f0484eb4a14142864d0c9e45a48a6892314c23e8a138d167001212a427a892123e2246c9098271120641ca138c077001212a414c90ab1e0a027c01980c0827f459c00484a909ea24848f8901f027e42ac782821f807a483209fc009095213d448f91e3203e04fc83982332a263c120cbd16322ce01dc00484a9032e1924782821f1cae536494290ab013e4eb443e91f1018202fc01d803f01e23e8c8a694072716121c2f3925b012d087e03b8f0522ce00242548033043e19243438299050a41cc108895323ce079c32b804d229a3e8c210863b06820ca48b48265a236248c39b92fc832f458c00484a9203e3c1401e8197043f54a48554201818207963f28838832f407c004807722ce458c0cb8e571e0a00f4254829920e60a747a4809d0d8203048aa883b023e122c8f180970f2a06448b48f8f1f45065e80f863d22ce01dc01b8f05032e41cc151813f1e9242ac5238624832f00dc00484a904624e7443291f1114904fe14c80768167027c34580c080ef438400484a922c6065c8ae86ff0c6201dc8aa87331e0a09ec087813f22ce02cc839823715a904fe31884f5112e248400191f1017d02ce8b190e1057a3d2415890ab0d7604fa03bd163032e457431890e10dfe02cc03b800909523c1413d82650402459c10f9073046e19540f290ab056e3d2407b8d88843f01846a9836f193d08068b1800900ee02cc0cb8f0504ca438413d915d0dfe12a4343865309ea246c490921323d223d48f8820120e608dc1aa94f7043e1afc7a490ab07da1af2100c049001212a4030820101263d24078809d017d099603b90e1118a177a101c64d0be1065e059807700121924a6c820303fe13240cb938a840702cc03b94d90c9201240048d7b1afa459c101873109924e2c243868306764e3c9634203a2c64384782807701664f2c12d8049001212a424582011e92027407b80bf107e20b461095010c7245a2100c05d113507fe245876883cb1a2498394f883c7118404940b3a2c6438405991550e0a407c13a863d001212a4782810f007a030c44b883b107e459c8f1882d2a261ac4117868903c641ca09fc68923a237ba059d16321c2407c00484a91e0a04fc83980b322ba1bfc11e8df10d0e1a248b381e3856242aa09fc03d21c209d431e8009095208bc502885d10ca219c8f491f1105a300c09f40b380ee122c80f803d21c209d431e8009095201849ee836306ba450488d80b329d2080c42e886510ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x548c32e4101822204040858dbe8eeb4cd454c4769847e40923a6c6b914e91c8605083ef07da2aba364c0a105b60b7c50846c1978a299a338c37114fd194e1b88a7a8ca30fbc3a644b7919e252425b46319bfe37ac1898e3e8c0b036ca3245e18be61dec95c8c7a8227044c719810d1b8d043e081810f1b7d177e0848e848a7337046e982691b89146e7968e8d05023d4226bc4d704d2099c78f44ad895a3a440848f4e89cb42f476b82811fd5135e820826f1d6912b607f80f31e25117622e8ed101fe3a0a22ec0f302123cd2218c45d08610fc636083f088d702843da445d8bbe194a1a4c77b0f4e0d2220ac03909ad104605089b0880b023c1e14271882a09c21fac13706010fc68a78e4d08ce450a109c04904250f662cd875f0f3d0d9e00b830086c7011c5e54335890e012c341851b271e0cea196d2291ec10bae0bb8f60849302844038811169d079622e8d3882d73a6c77c85491e05030e1b18e2f1dbe042486b40998142288a004c099001103060f28ff31c5e08fc86c40a580c213941b7822c8133030404c8299014902de1fc83f4814b026415280b704b602940b591571dfe42a404f809922be1a341508249115244fa05bc099054a0294854915f0d1a05ac39083d901320cb48f3867122ae030c77f809f0542428440f8929124e47ac8fe824d06ea4fac1b3833507e21fec3ec9161179e14e405b416b8186026419682a508d5030e1728099054a0294854915f0d1a0f6404c832d0186455c77f809f05ce0a841518f610ca242847a381b91ca2207c02b80f3128a24b2061ceff05461c9c7a3915101f20b9439391e70186132417380a11439029604c82a501320cb4052846b0e4202842f040a585ce0294390816b0c6201bc04c82a3095905ae04c832d0c620bac030804903de0a8c0b58405082208aa175c2eb04b6029404c82a105461812318c2e505d70bac05283d901320cb48f386710d9219443ba84671ec20a8415185f9070e18c41b281c28c63184410783410fb218c4329465189ca0dc46b240a5865a0264151816b014a0b94235c1ef0cbe1924151816b08d608ac98b929518c22eea052c32d0c92026415181ef07b2479c9e582a1014a1dd41758727018613243b48a4f1012294a302ce251c9e19447298e490d1222a215ec2bd0c091fde852936d1df51fc60f088548f7f118429b47759b9209bc71244ad895a1c1a3b4c7691df603cc7a14769821203fc74347078142289204cc09901830284060405f80be018a37ac04927e909d63c7879d2a9e238c13a46e1a63a494a27ac05909e919be8f589228133026400444ad895a3a1c07d8dc8882319bc3ec40b7882202dc3b444a38b6e486a23dc77f25a20aa43fb41478b6e4b0204cc14708f602641d18147828e07b404c87d90c9a1d9c3209351240e084c142801b00920b8c251468b814229ea251c68b0a661c1c43b929509451a2e3ca86f501861f020a3c099028e0e8c23dc0a1082b20344088b4c87470284138414781320e8c0a380a115a6204456a41478fb2051c2f587dd0b921d5408f8824828f1f643b287950486047c34586f50fe2051a1d1c7d9065a07c404c82eb0eea094c14e83a3053e05ac23d87650ec62eec915841488f717ac6e785c90eaa1334240804b0f7e024a20ac47b0142105223dc53711d211ec33444158dc21a2c59a409981321054173829b053a0a7c3fc8f60882b10543f246d18b724b7220ac0990fb210541428b5c8d17030c3458df525f5105604c82e508291a2e368925f0d1608c480c84b31d511a2e72884b31b9110561ec829b082a1a2a395c1770389026617382e5065a07b47b0817910c60a9c15580ed0132012499a80e681330cb40f68f6102f2479c42d87e517ee02640ed85b70b9215d42c28649099a124c298872a90b7216c19648639ec20e1c19687e510b72d743ec485981422b5242bc371078521560508b4a904b1e5412147758746090c412878f0f2a0a9c15587d90ff608aa1d1c7ef10661dd41d14833a5a60aa4905482584861e3c3ca87d904563d8420487f7100717340e047f386e2282a3f7c0a10d0d002605080088fcb028421a47bf8a6a524429b4775901a20445cd47699836304c4008c188e633894728826f1b911c86377871ba2ae1ba48ac46ef8dde1bec8af47078a6e19eca7146d18da23932380c51722f51bd637a91510df6453a37ac7010e0e455a370c6e122a61ba48a846e18dea1c048af46d1a02a08c483446518ca2394a364d157214e09bc77e46c18d8245142348e4a8d83118c2328e4e8c87190c407880317390596098818d02c912b607a81051bb1030e0619151095a3bfa338d1471df209bc85146378b460dca300c6550c6e19c499f939a8487180412146bd9e8e3a1c1408f288d17404489f861b85023bda202c4050542186c11646018c0208cc11c8df88ca72da434588031811194671287e11bb1190e5cd88091745180680b8e4f046241aa2efc42d097112b62589146865b0a5425640cda2a240541408efa8187507c25984af1df1030606090db0012194435e85df0186436437d89b9019a43b43ec40cd8012030486d80c321b21bec35e82708187030c2ef8009019a1924300832c8bbf1af406090db0012177c35e80c300121b043ec87670c86194a360c6bd045600222efd0d90df6177a35fc80916a51af600486510186) (ReplayFast.packedGroup 6 0x183c602850b182503f6a1481f901fa041c74948ef8dfa4362475cdbb1b32152466646b38b3e1aca1dac2ef076a446a1b3c367248523a6891837b215d21ee2f48bb490570cfca3942c590f620aca7682c491972b2c0cc48a38c2a1874341487b905638241178e20905738eca7690008e7f1854182432b8e7e0caa031d54f00c602421fbc17107ee48b462a480b8a02146450f4805a8ba4fe23abc27b21ad001e14b8293040e001a1dbc01f076d1b3e9968a2c898b168c1c2877f0d9e13143cf475385d223b23a5c79912191c0691d85130cda3f22365c0dd22291b0637390f88d7f501c903804d26b51ace3c092a28d3f0ba429584a317fd1a6e292926481831e6406046018466180234bc465114502ce13080b28807201c2014603862e180a31cc0a12589136640284d88c1f03c438045e181e2282a075c25b01d50c962cf83248b2302849e8458581423f5a1ecc77d07b1160e91e88f08adb022c92b43658b060d921a6c08b06990f8604583e087af022c1eb43db81160f6a1dfc7ab077d15ae0459516898b19dc43d447182ee1312229c30b0ad510e6a4f843886470eac191408189f20202201c3e91789060e2018182888708e45d0418b808e062a1eec08b15b90eee13783ba87ab2ba4573417982f230e21e8c4b50d650e6611c869a85e70eac7354273846e0e62073c0ed0046039a0aec80b088505063ff800881170dc405082f314f233f4045893906e20f0c1b88a0b06e2028404582f314f255040a1816d169e1dec06d814105ce11c459983d5082208641e887671032114c56983dd164e01d459d8597279e09cc5a185e90b3615b49b1815c88e31fcc2c28471011516161b883c3011624e40a0c08b05e602841ea8ae510aa0b541e88b1b07522d3c1f488070b0a05040a1458581420bcc5a7858506d6282a2c2c37101160bcc42a80a107a22c6c1ea8ae514f2073455d8ffb2a822c2a2b9c69715a514ee2c6859514ed11c63b3881925f10f7617380db0bf2514c62786d30d961d4c2b985850af2477c161840300d10f3e173852527f50bce42b837101160bcc93a81df03c202841ea83d10752281c5378a6914fe550440483e90f4e29b4561895f116a509453342f386e20bca1abc0a110221afa179c1df0142022c53d82f3127229fa179c08b03be02841e88a6f03c2281caa08a6d07ca20441d486c084e714ec1f38471107a19ac96f4141a52e2282045c08b0282226a10dc1d310c905061b880a10d62022e04588cb028222da10cc0a11369050e0508b0a82830dc450588cb02820f3c12d8c5907b90506139836d0142232c045830b06ea1e8c1d48a79135e26cc21a87b516160f74569877b18f605b40a083c312ae256406d894910a6227432d835706b22ccc17882f30432086c11a8e6d0e9618e434f860f10561d5c29d85910bc20624227814328a6478459d81a10bb5231629682e7118a512225bc4b711f523960508ac091c7074c55548cb86e2232a46fc0a103a62ac2465c3c306e2282c93083711196234605081df14dd1f2605087c891970dc41e188cb0116028433848cb941609cc9eb82e910021e941b680a103be29b44bc897b1142257448088d114e214b4340872f0d6e237c5dc88cb247e196c53a854d1079237e17488c491a3175c9c381df01424e242838a75107a037432d460d94024d7c3068eee91970a9c15f872e918f3b6c1408fee918b14b453147538da63134627427384e6226c04582730ea622de0508b4e8ea70dc43a948af81422aea3a9c753078522a62dc9254879f02841e7475386e209cc04583a904562154050875316360f3c16a814112122c2a3a9c2730142022c11583e910aa0ea450595410ea62c2a3b0c0a116a909ce1b882730ec122960508abc8bbb29cc53891c114e9108e0768a1e84e70db4045822b0bba09cc21181df01422c7453d80a103a648a455e44238142229458081e1142e498421148a58f4602842eb83a903be2b0c4ab894929e61a9c1b888a484e7022c13947c983c228a2338c1df14fd17762ee8371114d1776045822b04e6077c05085dd06e229b22eec3e90752077c5e283710142299a139c0a103be19c2138c0a103a62b02045c08b113609cc0c283c304e21774050808b163621b453c45dd830a0284045827113922c6a1e7cb1b079e2b92138c08b01420dc453c8cfd191e09cc0c283c304e209ce04580a106e229e2138c1850f4a0dd404580a107520c2c4d883dd10aa09c45058ad305b60db458583e502da2a0c45688af1292214c6768b3304e62d0c2ee87c91906081420480db05c63fd479c92111dc109ce9638273027a2c9c2cb940081170dc404583c2914f02840ef8a7a81170dc404589c907b91d8605086b087670b3456a408b9416096c050808b03be2292045c0a1191e09c435880db05c610241d9877f0fce323c05083a903be5504641860514f629d4536808b0a020f945338a71270e38a428145fd9f1243c42a4910885ff1dfc2fe876105fd229653483cf14dd226e0508b4c912f30d40058c4683f307e46ea48959cce375425a8e7c912708cc71048918f461e9c58f486981422cfa433c0a116a121960508abe85830ecc160802e90c702844d2485b81422ae2412c0a11561207e0508a188ff7028450747f981422aca3e3c0a1143519762e583a689cb19b43e3869689af135c27241018202)) (q (ReplayFast.packedGroup 6 0x18e24f8c25b279527be12d8c3093cf4e0c44549e584b635924f1c25b1a8d277612d91e69217242c44549d984b6477a102c20511150a2e145888a87a70f4c44542898512222a142c2851115094e129888a850f0a1c44549d784b646d2128c2511115083e12d820e841b096c10642e985d2222a172c2e511150b8e171888a84b3096c12c4297852e222a148c29111150826104888a840f081c44543e184b60f821ebc25b07ad093e127888a84ab09544454007800e222a4e9c0a116a5273e1d88008938f0fb499949c58ffe4afc11549c390aa074c4dfc0a1137e2d4c55e8c290fe21c1a4e0d0fb1f0e0c7c7fc49bf81421ffc55e87f1144a0dc41b7842912572c340509229175e2c7449583b49377546c01748bda0ca392489c913d274244fa1a5c34b11790bbe58d82ef161526e613c8f1682d705ac4dc827704f23c3479085491d3926e62fe828325d126de0d791c2936b285c1778a189327479c4c949899aa626224d8c0a11421087e909821e82d74c0c0b5827b1f3e451c2a4916091e305048b146938d2618b200dc01b11e1001e00d800681cb006c07241c980360722402c01b1009231600d88c48d3f006c34f477580361dd2160c01b0581199e00d86668957006c25541db8036076a0cec01b0339158600d85608307006c0c149af80362eea4d6c01b1461269e00d922a80ff006c03f4129803604a24d2c01b2555268e00d926885a3006c168433980360ce24d0c01b297d267600d92349337006c5dc44978036125a4ccc01b21d9265e00d92ee932b006c94a494180362502463c01b24a521de00d887682ab006c0aa4875803649123dbc01b0f6d18b600d862c805f006c01747798ef251fc13488c6819b033443a827f05063aba4c9c1472621264687f90d905063b9a4c4cb590e591b8600d81910dc1057e0af8163009e4caa2c3c5870aee48824c3c42f053e4dda4c2c0a1156925fe05086c292f346dc1fc8c0e92eb077c533496183a6216a4a5d3b915510ffe99a8909060a0ffa464cd41119232ca123c1b3048d24ee0508b26832f065c80f8eb9050641120cbc93b032e458a49dc27f04fa3c8a43ad03304fa3c423c4c789151606042a48a948f13098c13792e88d77119c38e4617a19e3bcc130909c88e319544ba443f9fda410c1378eb6874f33649798c64852b412c13d8eba83034c84767402b80361acc43b40198822077c0e98019074e02841ed8991245225e200cc3a70c56185c21f893b08e20a540508411005600641e0899f02be074c4c881810d7627021dac19b064d060605081f30302266c40b83b48c2f24ec14a81ed03e6185a21fd45d07fa10fa238c41108e202844cf8bb70142074c91489908c5702844dd4471874e02844dd843f06ea0e9c050802b0032009c0f98021127611c40c083db133a10241794471852a24ec1ba83a703e6206c23883db076911c620881df014225e4050802b0032009c010836f13390e9e21f80a103e207cc238899f034e1ebc1fe83a688e324ec2388295082218ac0508bb7082118ae31583ab01421aee1b7899b064e07840cd8baf12c917ee050899088e324e421f429588361044404880f10221ffc05081f103da00ac00c81f3127627044db89bb052a05040ef843f03c217eca8489790e220ffc4b2899b0b46059c1eb899f05d211c4865429583e207b41d483bd052a222a203c2391be506063c481ef03e6101c0c083688c5702844e0462793de4d847b64617a9d21e4c7af44bf83e207b425f8616851f0a3c30bd31f111516464fc888a8853028457d4427814210960ef8a6a883f02845564337866e50143a087de851b0eb443a942484bf028457c421995da2bbc57887a707e60a32016c25f0d75008e25a8b30803725fc011801b084e252c2c8401b8046086420f80a1134e400c4c280a11372143431386170f7a518c63e88ff126a23e46ee897f138614340508023003610a4016862b084e05cc27886b703a64f9c4c9888b191253bc4d0441f8432107c4c2897f004610944b0881b045602844c389b9134e26fc16586a5253e460c291811f1346526473e4987930a2584115881b014226e44d389bf0d4a442c16d899492c3258468b859092c3258410c4985884e008ca29897e9307164c9aa425f84be5214777497f81424f7a4bdcae305270a4c44549779fe23ffc18b8f5c883310640a0497583760c82217c295085e222a471c17302411d2e3a582c49117028457281df11c62bac534888b03a630a455548e38fc6222c56d88e292e7175c9f7488b91162b92490c2cb1242248a4b8c8550d5225324aac945129a13e44a8c0a1167525360508b32928b1404286893f81422cba49ec0a116260eac578476d8bd21db249dc0a1132d24b673c8231210d24ae57d83ab163924a64848306924f12843aa46c18d8243d487f86eb22011b0636086fd0de2441a360c6c121ed248e67086f90e0a465a490c6f30e16463a226c2fd1cd211346ff423d847a37ea48fc2391d41170663685c09237246c74082831e5d246e13f827d1d1d245ea3e8b3e922b0a0c88548f58b2a164c53846b58bce5542311cb1d0a1a2c52146caed135a2bea0b9c0df02e5041e083828d14961ad452d461fa94648e418146178c2e187c3158623133123ce0508afe91e34a543ee48e78b3a481c9a793f52aa1183e0508a1683f30284536410791ce) (ReplayFast.packedGroup 6 0xb5420e88ab1162377449a85d90fda2cec35b947d01be50444a68971164e1424569866d0e2907561eb87af0142022c00c881903aa0b9c1e7825f16862cec59383e7129a3104935945f0d8e26b212fc2e711d901fe045825f0116028403f841f0b2a0f6a0b4c1690d72256c46b84d480ff107c0dc808b003214fc2aa88f3101215cc917938d009e109c0bb815300fd109e04584268a7f022c0508aef0bba23cc29f881908521094050808b07520dbc5768403158914fe04580a1083e06e42ee88f3101215cc3b285e90fae17340ef81e10a7e2ebc50a45dd883e06e404580a10032204c3888573102210a426284248b2b16540d380a101162ebc212441f83a6107a2b9c41f0ae6028404585dd06de10922eec08b0bba23cc49c83da8bbb022c0508aed15de0f9457b85d30b1a00641d487a703be228448381e114d6257c2798a15175e05dc45a89330346231ca78812a8ae715cc20f459583c228522b9c0a10116077c9148a6a883f022c20f44ed814229ac0ee8a1489a3028457744a194123a2c0798ee48933028458d43a1a21243ec37e9102830702845a683b11635033e0508a44816705f4463402b8142033c32d834b005602cc11581830d6e13b423b85d7074214a44de923b11f2377424c86b924c20f6c4e78b208933036c5a08c7b1cea2c1a1d0c0cf0cb60d2c01581830d6e13b423b80b304560e84250864109a10e8632d834b03061adc2768477095211841d0867103be17721d0c0db03da2ebc0298e7302fa54dc19f81668307036c067865b069600ac059822b03da0e843d1849905c6060c1fc87eb12b228ec09385210a522cec59385950ae629e22cac9a50c090fe61f483ed07f22c6a0c1c65b005602cc1a580cf09320b8c06d946f030512661f086a7078a23c20c1c0cf005602cc0c183e1078a00220c1c1ed005602cc32d822b0696033c1d081830bae1e8c06d82e3024e18144d288f524c255042f787b518e5060e2eb87a301b614a40c1864105c643f409282db011e299c5638595120d0e86067865b069600ac059822b169e12645a0850107422cb4294864105c6179487e464187c20f148aa43a1969e196c1a580b30456033c2eb83a10bcb0b6c56c44d185c6293a24ccb4f0a42127490285e5165a0f6c5908513076245521d0c70115b10d5e9028a74819f02cc32d80a116aa2d341a580db06ae033c35b86b9122d0d5e1ed95110d61033e1ab82e301b600ac059865b045602841a580f1037212a450d80cf05b62b5a067ceef221a3cf4001809d1072210406780c909a2016c371866320b50d5e01580b301420f840049261148902ce32d834b074217ac3de802b01e217e4254835701421acca3684990c820a2c90384cd01661ee416d80032136442c879883f105a25e2059c5f9095213342e185cb0f7202cc84d90c10dfe1bb485d868f218502ce05080f1000620e48f4809f01664f6c8c147b98b96170c7778f230dfe1bb478e868f1e4902ce2e585c301e217e4001803f107220fc4168979221602cc8d087b90cc6036c845952f1eb125e631d91a88d6717ac01589930056126604586b31b9d0d5e32d83570cb6127c1a543a189320e84491d26107ad127e0508807169d0e8624c80db0bd600ac1d0849f0d671f642e485eb0ee213344e691f6893f00ac2f580db093249f41d0ca1d002a28dc3d781a707fa1f6c4bc83a0893317ac01582890fb2373c2e48147139a154c91791f68057127c32d881b005601449c68c9b009a005c2f587ff03da067405084c9099a13cc24c834b124627cc3598a7893e7028452980cb13e6292a529cc7d188927ce05088f911a61354338c6b90ce106762d1819c937b2cb435c8b2492470b6c56980511936248c2f582d505b613345688ad913e612642e98d051591248e16d8ace87f30fe40a146b38b0e2cec5938ad308ee13922c3c4a1167613fc59344a18a261404592449f8056014402495370b0e2eb223bcb4f0d722cea015c65b1036128401589dd14a500ae29485eb0cb607b42fc89bd28da132c493864f09460d2c2e1849f1346269c01586b308ee27d4371828b0d81128649185eb099a172c25081ed01b62942529ca5304192966545910904de3bb230bd08f0c2e09bc76e4a558f1217f2529c5eb01161d9c96a4a51934606f2491c65b23ee206c3b2948d1243193ca0446c18d82248437f89228cb7036c32d89dd2889293e06d8126949b27742644a4b83be29c2263c5f916c207b40178051098d29260178a47867e0ca48ff4a45878a0eb458f4a438c6a119c2214a419dea3a7c18b8f26947f3e348698317221d28f60e9898493a726140e9894c925702844048b388ccb02845a1465386de19921a5c0a110aa0d2c0ef865286971fc442a842913a6202438380a103be074c53d8abd06de24aa12dc25b069528de12d8b749463096c54e499384b6264a445c25b24a11d4e3a9888a900b2014445469f8d3e222a0ecc1d911151816302888a85830b044454a2f84b651aa2c1c25b0b05196e32d888a8b5f16bc4454a2da85e222a50fcca11115287612d8ba6943730044454a139856222a1eec25b07b9236e12d88da93bf096c4ef4a0584b629821a2c25b0689280e12d8b5e93ff096c9e349fd84b646924fdd53b1115254e12d895293f3096c9b349f79912222a4f9d4a111151a5612d869493432684445463984b6))) (q (q (ReplayFast.packedGroup 6 0xf0c2948933037a0354263454d814229da2a3c04d29a9148632b8564816302c459980b5144514060a0916889db1d3453f44299ff208d47e844258f3a162c1af83f482b7056ca0c427da04a3c2413e913e84331bf4378821880fb119c4e8803900f91036788826b21650e161c28ed3050642da1c2c26d04d63c5a10ccf1f22be09f482041a392361af20cec20d041e005c39f416f8012245477741698e4e1d0a071c21727ed03062f8872c80a716a40508af9084a014c0d38baf01c5014e05080e300a610a42068a6b05ce02840b480e300a610a400c807f02ee2ebc49985b90346231c40c85a3033a073c56286bf018105a60508af9084a05a4071807f197e2eba0b4c0a115f205a40718053085213b4576801915fa175c0ef8a6b0a8e05bc06d8bc32a2213cc2968aff07c61344578877b0b264cf20b4c0a115f21ffc0298429003201fc050880f10122bf457f83850fb1038e050876880a7028402980e314d503663bd85ac80a702842768aed245213443c58aff100e22844ae890100a62bd43b4817701421b2c57c80d915e1014e91480a109da1e2c57f8521142a2be435c84d101422bb440388a112ba24043d386e5003214042a68c7d15e62bdc029821915e216940b44521814214823c5c0a118521da650a852183c22be2276d54106de13b2071c1df15f103660718019014207844c18a1515e60374290849d037a05f406c8913005d15962b282248e8f2d0c9178b4c836f164c0db413f84ce04fa331c59b0e8d0ffe20083fe851b0f9414644ff900225ca262c03914850d860f8866284bb0974148432b86c20caa1adc7a9102a276c1c283390fb20e24045835b098a0dca272c4ff09c91d0e9bb82968d1b0b9400345df8f460f0447044a58466384a250d2070991043e8de83b70949040e25080050206043c6eb44a18942177a339cf1104f23b92126c68d0146093216bc90310e623dc43888350caa016431a8467117619cc16b807a8df730d461b85ce852b3b6c1318f22821f2824087418184c60a540c08ed327423712349c1a707ad198e32c869289bf0ef41d684d0894f137c2534601856e049a19ac6470669114e1b785a30116006403f83db29461d743e887630f2a1e2c3dc920b16ca180433189a106961da437d87ef08a6448a37dc08b0e860a2c39e8e5f0df641e23b4d17322da396c83b87ef0e0608c4871828b20451d0e98586fb0ed2397239ec239046e38c2331c08b003226841a586630e130b8c7b046638e121cf43a1866300d118061b783db011600643dc920b16ca1e543b187d10eba18040308d531ec22684171870906951ee64cc840a8c03064404586f50f2a0f6c3e8836f294601fc90594230f72417488f9005223a1bec3008ef08f733d8403f84530f7240947e7902326d21bec174834a8f730c4c7d282331edd1dde4c0822a8e87360c6c587031a791cf66c68d850e0634fa38bc36f0c6f18dc3cf409588c202521cfc463007e18d4258839e8e1f06340ca82f68d8724340c883728d670784569450f9662288428784fb183d040e08180f91b8d128607f84a08bbf3a2c08a85de8d6306ac515469192ee15562aa8f7f062a3e2a2aac3131761152e2aa854a8663022c669933512520c120dfd2590e7a0cc466981be8d1f168c0cc4671931a173a2f2c07f011617946af4641a002443c18a90d28c4f022c1b945f59dde041471d45e599ee0c546dd45dd90222cd2270c5f509c1087e10f885c8723358467c83151b7904e6045839102720c022d7c1211895132e313900f099644da2cacb65081645dc81483152245161ea0585368ae7447418a91708aab155481383172009155618f83132241152e7c88f63062a3e9a29fd17720520c7c7d444f9a452272224fc49f206a401c18b8f64893f127c89583131f65135681b9195063e3ed2265c31f1f35127e18a831f1f2511ee91483da888b0284213c1ab156d107e050858687ef06ac5c0434981164a841e142ed9fb23d6c18b8fca84bf378c6fb41d583aa3f9c1408ed283ab09a41378eb08357074c0d58143014207341b78a788357074c12f81d500fe05c41f580a1011600641d48b4f06922c6c1e98435169a073462a83f7005229e44ac895f05da4f345a1889d116a168ca60841d042e0b2c20f885515a608d411b81ab0e9616bc903894d0256398c39188948357093c0478089010606444ce931d0dc205cc0d58b931285107e050877687cf054c017425f83aa0284045801905c2074ca1a93cd0efe097c1ed83e7083e263c42a84271676262c446867f13b6265c1c487950e85109e05081d307d60754a1a93cd04be0f9c20f8ad30d6e2d341d486e5101a0b6c28188b1126a0b8c62486c31c6a253220fc1d303aa50d49e6825f07b61dfca5443e78142074c0ea9435279a097c5a683db0efe0fac1f394a9102e270c3ff80a10d6e2b4c0508b2700fe0ea416d85030cda22b445888d9126a1c3c389894d09e6161c24e84cb0e2e13242e88b4308561d442a543e784be26041ed43cfa11a3f6c18a906284bf168c3bf808b05c20d3c050801907a64b4c4098711289a2d0c42a9003133211ec59d926b0f3e253456984f905b6097c59384450a5e1a4212fc5a30032023c33f94df0a9d07560e981d50f7a0f820eac3e103aa02841eb8383169d07563bd87e302e20fac05083a9169a4f340ea834b093e) (ReplayFast.packedGroup 6 0x1cac65f87e48ac71cac7b044238816108a2b0c2391f8d14e643a87f489bb05dc15182a10385131e993829b17290ffe1de8052813302641b883fe894b129482882311c55129611f82331c15123e24790770462396a247c23f094910ce11f82331c350a36146902287db1524598428d9f9e08e46fd409985ca083c219809903c20b9417383f300a6083c219814101421dcc0a18b4f15a60fb414681f720223d841fe84988133014c24782e701320fcc17382e50282131c80f81f71361131e050881702c3289c0b08a28891f0fcc17382e51032050480f81f701420994508443380a60ef4172442396ca428213ec27d082b1054141827f1d55105630d9010880f0a6433443ff85ce282a1f9d35705ca0f5c349808b07a3325c9148372877740fc7ed82391c11091e12388da874b290413791a3070344d418b8fc086f7427c7be831721890da65d58e9c86a700644d38716833f07840cf87c883cb07940ea826f080e3f1a187c19f14510c1697086368597077c0d0426581421aca10acfd5207208e470141e59d623a8411c8538839f3f941378eae8397435471790d9117641520d9c3c107562f920d0c0a1140d05860e985d70f4602840b080af14161fec0bb836f142e1dec1f68c7b12ae25644ad895f249e252444e88d7116a0dc402983c12a0e21bca4187490e9e48a450c89b523620c9c1a983810ad2066c2d581a104c61a249ed81bd10fe0314211890f09b9067e04c80a1033e077c503419f8132067c0e992290ff5067e40f87a70fd2026403f83a902c21f8c0cf81b30142183c3bd930911420c9c1f98a0712b2257c0cd85a7113a22d41ed91b10ac61074947921f21ce0b2c07682bf09e6202c932834a833f207c3f4809900fe0ea40b0819f03960c9c50b41b382c21b3c50741618142202451140af8142259a056c42d014251843fc409b8842010c20a947b117101ae29e800b23ee171c2e185410afa16cc05684cd00d601fc14593430ad628bc4a9809b015e0544137800f042a0e2c14e85f1038a12d44e9415180fe171c2e285c30a82150c2d98c810d7a1bec642830506ba4e8463440af8a7a002c8fb85410a86364c33c8c5b02c2369c182835d08ce343c11c8b8e813728bc03f85410a860c1c4b786790d7a09bc007406b815a14f42a1809b28e201aa04dc5c50b66193495a87930fb901ae2e185b30a7a002c8fb80ad099a171c2e285410a8601ac1b481b3060a0a1404d40ad81160cfc194834100d716cc2e3853d001647dc2e285c3099a1f7c1b48285001e0e9403580ad07a20eec6bb85a51aba0dec58a40ad8a7a35c40578d5902c20dec58c406b814214f400591f7168e2cac58f826506f63552005c00b240e0dc429e800b098e4b32005c0ad067e002a006c0a1166d002e0568341015a022c2d4846100d6073c1878897091e10cc24781e5061614f400580331966350465581b5117e230c1ff884f107e2c649078151075a0034a67807115a1123e645800b1a910c3e035830e886714f42d985c50fbe321c1dd80a1168d073e056806b039e0c3c46441cf8596073c0058c8a87ff0dd46a48cb31a8232ac45c888719ae0ca469a41e5811607920e7c8c90016073a035c0a100d50eee29e83d10f8a099459840af990e35c40da8cc680d702b42d4808b06d217142d987df08c214f41dd8b31168e0f446438d711b2636c4005806b076200fc31f84331a8a047c45c8285144247a400780af04890f461e884b51b2e1f146b343d198f21f1464543bb8b5202b4045836908c205841dd81cf0b8a16cc056808b0fbe16a4132816108c20da41dd87c5166e002c03588c9023e1fca1ddc08b04ca365c645803f078e18ec25a800b07762324142800e86d317142d987df01420f44132816106d20a0c64543d18a7a2cc45a386ab078a35c21b4c26502c20a0c0e7cc630a923202056c3ff13ca07b41ff80490af215bca6c848d039e0a24056800f1842151c2d4846107a20dd4505807f0a82150c2bd856f1ec2158419885330be21af433c86e5125d02b62e385c30a86021408d80ad005d073e1ff8c21039e151c2d983ff009207b42e2854312f61f7c2478087005e09541b445a59996322c0da8d76891f0ffca6c85c70af215bc24680490afa0f0c0de811b27fd0ffe3788547270215bc2bc84930c92123c23081ed0a821afc144800f0b4a1b2c1e883c30bc20f4c1ff89c5103602842d646cb8ade15e43ca84928d7f15bc2bc84930c9207b42d986cb0a8e4e042b785790926073c2e385c50a7a16cc35f83730d021e643ed80a1168a23ac1e18d4b04551bc62b7857912a6124a365d2b50f2219ec00d46bf8a7a32cc69c8c711192352418e81b515ed0da62a18541060e0da21e8c07f0a82150c1ed83070f7a17c433c86bd0d120f4235ecc6319160c5c63a4679998e36c418b8d588be3365c66083171aa916b66468d991b66027c2c745a58e3219e461f41cf8a7a150ca3881cf061d0da602981fb0b490c3e2d985c70b8a170c2be93810786278415381bc839f171c2bc857d0ade0124a6c848d023e073c9ff81bd1109073e02485c713ca0a142e181ed0a86021c01780ad05460aac2b585c50b661bd43ef85410af615f415380e7100a1ff4183836916ca358c65e8d51061e073a2d4c5c30b6613322d2ccb91aee0c5c6a743cb8796288a263c5c70b8a170c2be85b31416)) (q (ReplayFast.packedGroup 6 0x1f343e9879901160dbc930826713a6057c0ca81d50dfa19b40e78529066106564fe819d0cba13320afc34b0d5249844e9943f04ce022c00c8389071a0a9c15480a1263a109c3338529066219b40af86b903562b020afcf1904de42e2023c0790f32011c40c881306960d140ea82a90dce135a023c09900f21f441a287990766011c00b815f24c64eec0f285c1103206521d9c79900f208341a281d50132022c00c899b07864eec40c89c30dfa1b9c0e784d7023e0a940f243a5921a4eea123c54904c508362f88079048e022c3e887d30f9a01e404c8a2f0419091e1af84e6841b01fc04583a504f60ecc1d384e719b61a4410682468767022c4fe855d06be27f4137827b0f12288408289e51c450e9603f81f506be0f5c0c083991dda3a641c483171db90d7e1eb820d87160e620fac07f01163adc63383a709ce3a5418b843f1d4d02663e8820d03ea0262106c3d700fe07dc133407980fe01e40fb820d07ae099e93093ba849b498c9dd415f8116058c0af85512719083603c820d0fa2026603f83d707320e241c58fdf062a099a03cc20d076609742f883d718b2248c10680790fa201fc1eb8389062606442384079830a03c410683b31fd209741eb83750f3240e475987d10fa6227c93184dd1ed2156401d81af09c6380c1af93bb01320a9415183a509ae3cbc336824d00ae272c03c44e381e23acc7f4809f04ba047c08c8089011e073c79793bb111206ec81788af0ff2111c33684fd013250fc59e44dd83220f5c9318471841a0ecc12e83d70f3233bc6788099277608540cac1950e1e138c3c6806887670f5c106879920723acc3e8807f071e0e2c189839901e249841e181850322380c1ee8fd5042a01641d9890287bb0a6432243999ec20da69318a0a86bf03c47ea9039042a0e64238811d1e5d0c4e1af836922660c4c7df4369863e0c547cb435fa0863da418b900a866306ac3fc4223899e160c51c420d811627f43e987d10f3201fc1a2820f11161854111820d233245f47db83170a9244b419882638356216a111c0f10b5108361eb808b041a0674484835f0b4e0f0a106c3d70116083c30889e5068a27f43e887bd00fe0da429085430d76088c1b29189041a098c0c08241055e0f74358420d8f7a1f441a2808b00fe0da44fe854304460a6410642239eea42244db9060841b17c41a2807f0fa2022c4fe854313ca14841b4820f0c5e083401887bd044618a4050809f0d2e1372314c3d70be24984045820f0c220d147ba83c306ca169a26ec46701e2108426e9191226604740c3812f1eae015ca3d883100f1137623391c3255a41844618187054620dc26e8f3e8a8746047d68317224d0e6670190331faa0e647b445219cf637b418b8e4289c71ecc176c36f29a20f0a12fc25f05da08e481e8f67062e402221fc38f048f276412343e787562e1a0fcc1df03f109a60ac83e684cf10fc1348267050242fa22fc5491441045e323924a80cf019c24484e308bd044e08b811289f70cac970430f81420c3a12fc25f1bc6391418f8de489bb015c03c444d915e14344c243b39b0221c21d2c1ab137d0cbe02b84210e6e0d442904295814206ac55e894515750986500829504f609dc1309163218201fc50191a3074a01341978380874b09ec13b91630116083214ac2951e4609e47828a0300fe022c1068345065e29021a1c0a105aa0eca16bca851eed098e8848f89062e433a0c0c08b13fa280c03f834303022a141318bab1e1a010c4f28dd3069e3b1411a82d712a63c5a1a7c35d033906065018343011627f403f8ed515163a5c18b8ec913ca254c0ce835d03010d0e03f826104f6088a191c3a506f5073e35083230502073a111d0bf04460d147bd4223861627f48588317213a27947168953033a42dc1a7835d255a414c45c86550472484c11142699db209a479043239d5e3c441348ed0850f1a2c0ef8854827f0b440be41078c761f441a180190eba1d8c4cc879501820d2c12483430c761d940b184fb07ae501c1b781910f2a00644cc87d10e8a04f405087b5020e04cc162930b055a0a42099c07f0c1e2b1c5648ad10ba60c8a083c3430c761d940b184fb07ae114c00c89990142501c3e8875d0ec61e54060834b03221e5c3ea84dd0b4a0a1c17185cb0266493426692c929d6041c85a8f0f206e40ac39a844d027d13ee31d87d100fe0d0c00c83d313c6150c31492290eba1d8c4cc879501820d2c124860d0ef20a6427d40c185ca030227dc4fb277518a631d83430c51150e31d8343032218a2098c01f0a8604c4a074669820e1aba31dc3db07c218ec1718651865a282a31dc3db07c2501c516461b90e2211c9da460f81422b4a2f8c2e50f6516b617188e2861b0c346fc8e07062237da186c30d1c8a0c6c71e430d861a0c5472a421f843e26a219bd1bb066d123e247828c81cb03949f9802e85cf0964171416183c20582172c2e501320b9c2d4cf610b52282a2b4c651146513ee0fb83ba87e71ebc34a43878f961eea04cc3f305ce0b941c3871f0e5210bc066829b053a09f45058f6102ee54440e29349034a1b4412c86130132136c05084fb07f20fa4a2b44fb968228a427d8b38870f0fcc17382e51416065c2178f6105360a741c385688b570dc402945a982ee169e2d18371140a27940cc45a582ee06f4153921e8ad7069407081bc8ad3) (q (ReplayFast.packedGroup 6 0x196408b8ff7174a122424180a10bba253204ccfff0cb201fc04586911eba0c0c1fa8615022e2e947fb84890a92120c598406780ce026400781730b490266419809880d3003c03f83bb1cfe0c547074067801e05cc506836f0bca011c2d1807f00ce132c320818d032202d43a582f7001e0dbc2f285a300ca01a40de877f013102d69dd8859037a036c3644067801e28341b785e5008e168c03f808b06061d0432986150c3a18843be926b06a61094034868308aa11f423c82c509aa183c4a28858808f003c2d1808b003249cc1ad8047016a04ec1eb8067013104ee00783d3016a011c172860c816b011c007836f00fe022c05a83d3033a28bc13082e5147d02d62d1800f24e60f5c09d406782f628340b9817700cd0266007836f08162d9403f808b0b2a194c29f40478142003c11e83d70f5e49ac04580190b460d6c1b7868701320b34172926100fe1a1c0fb830f008e02c405a892a808f01fc0458ea5033a28bc0234099813206ac40488e4847b168c00792730277283409d817702e605ec033c1bd05ca022c00c800f05660afc396891924ca1e3c61f80670b1505ee007813b243e05ce2dc817a82773d840078a0d07a6022c00c85a306b649cc1b7807f05d204ec30a8541077e1df43d5806902720d9c32983010fae52bc5d780171c1a2d9420593bb02e63fd4874831f1f0505ce0b9822f04c641d483d85491edd05ce8139021048e3d8a09dc08b00321a7c007875305d20f4c2d1835b06de01fc181825f0276020c0b98acb295e17a448e85cd175e2d9420593bb24e208f42b99022847b090411e41738276020c007825f06de022c182413b801e0ba412f83d306de022c18180190b460d6c93986e500fe08b413387d70b9a2ebc5b2840b02e604ec2a54173811606449dd86c312de481c0b9825684cf003c1b785a324e608b4174825f07a6022c181801906b601fc2dc8baf16ca102c133854b0d864eea133c3d3011600642d1835b001e0dbc2dc8baf08162d94939822d05d2097c372896f240e04ec0c88257277605ce39e8e5b046a438a09dc3d3011600642d1835b001e0dbc5d7840b05d2097c31b85890e5a0c0c09d86c706a608240b982c084bf0f4c007836f01160c0c1748a0d0032168c1ad927300fe1e3c4a0867d0b6616d42db85b90bd218b45d78b650816097c5d98267177a0634095854b0e3225bc34c426780fe022c0098acb29ae152a12fc6c50d35088e111822a84af413c83a9079124a3b02111c7ff04461dfc9824223a4160e8c40887ff2576482c1ed920b0ffe4aec0c1814080471b9c86e82830045083686f827b1e0507d613b8dd283cb09e41418dc683af075c38288ee83af453c37f90d683ab436c8ab86f322bd073e0b191cf06c504d61998134832b028456b418b8dfa1c2c86d415d899e1ad451c40e38c021cba04cc1ab115d01ae713826f1b99003e00783db0692028404c81ab0f32003c1f0836f155e2aec43287ff1ec201ac40d8ac10e4231ec4ac895d113a24044a580e3088a1b4c4f340e38ef63d8417485d70116062c9c484ff066249e404780e280d702647b08799001e0f842d181ab157621942eb83db07521ffc40b877f157a252c16d82e3129e52a421386b703161c04198808f18922ad4352815d00d620ba0c5c4f709fa274c62483308303498c1ed415f834e05dc0458019248e24cc93184ab07121b8204cc00f08f501ae2eb844f0abe124c2f7842b096d003e409800f0132282c007c00f05c6204c03583c300d6003c1e9881906de01e41a5406b9026022c00c815f00d6026604c830e82bf189c0a8d5410fd102ce1da8bae813307840d580a1001e0f4c03f83a90ffe12645a78abb07d220641b78143064e22840cd895f175e22d41e5841c80f302840d583a915622b045578403129501ae0bb80db126602cc09040479dba3bb418b8e9880471b9c775400f87ae083404c80790fa61f443cc807f0116011c2b7857d0af615e42dd85c7004601ac0eb8c6519d606f4649826f0786003c1c7838b12d2338ca6a818b0376013c61e849319ce119c3fc40238b8614f404583a713fa13342a389e502a209ec46480231a81011e0e787990fa21f341068047032a01e40af8181068a0f0c0c883dd0749073e3e887cd00f2011c0ca815f03020e3c04c87d300fe073c348827b03e9073e0ca83c3041a022c4fe89e50fa61f443e68079008e06540af81810aba098c0d580a1115e048415c92e1018a0adc06f92e7072e109c472944509b20d2a0c0c08b09ce0f0c4fe8583039e060452a8262839f022c0268223118250ac0b3415f808e01e43e8838b0712139c1a2815e832b4984106415f80fe060452c8617062e0b5a023c20d24c2011c1ca838b071e083404c80790f9a1f4c3e8808b00321e6403f881910260d2c34e86a90d460f0c4e9836f05324eec14e8257053e057c917931d118e199c12f852913fa06543368330832b0e2c1c7807f272607540e78195225e0c5c7dc41d59ee6417c18b9084832b01fc1c7838b2726073c0ca805b00b2377a0e7cf1b22623eec69981af06a22aba0cac38f00fe06547ca82472249065632b83170e6e0d440ca8faa82bf1a8c34e834502be173c0c8828d13da048c37384c120123f4c28d902d1c020cbc81e4195884215920afc5bd0afe047c3aa4047808e083462c80791032204c1a586a9041a) (ReplayFast.packedGroup 6 0x3c3b1875d0182007c3ca836f0b46022c033834b008e0f4c4fc8107025a022c00c800f00fe07240bd9423071601940fb93ba80cb40fc8228a350dce0aa48234047803e168c045801900ca501c02340658b46007c1b7806700d21d943ca8745001e01e409e8191025a0194235930a80f3168c0458019008f072402340698116006420581070391019e00f808b00322662032c0a10265011e00f83d708a5007e03c93bb00ca085c04c8079003e011c1f0800f00ce064438482c480cb01a4032801f06de019c007807f0bca0e4410083ce80cf01e402383f700ca019a04cc00f00ca007c02383db1302003c03f87e5099501e6023847a80d3168c007836f008e007c032808b0c6e1e043bf806907b63d840d383d080d316041ed800f00fe1f94265813d032201a430793bb032a498c0af80a10bae0f8c56885df15b101a603f800f09960f84045801900d208b409880130b59019600f804707c20f6c007836f0b46022c1c783892576019431b9547065601e404c9263015a08ac1748290815b003c03f817b0a7d02661db84fa80f3011c1ed83890132003c1b7808b00ca18dc04784fa80cb011c1ed800f07124aec045836f293604e4032822300f2469c30a861d0efa1a0c0c6921f015a05ec6c640ad801e045c24484c91e1e274a03cc07f003e011c1ed838900ca088c007853f25760dbc1174065808e0f6c1c483e100ca0ba41cc83da80cb011c1ed838f003e01061f08290803f011c1f083db0b46003c03f808b240e0a2c0328389257601041158643086a49cc056830f0ea6511400f807929b20cf42ad84b9086205247c28de9046a3dc203cc04707b6003c032838925760104115808b240e0f84056830f288a0dbca4d839302720a2c2d18078803f003c1b785a3011608b4a5a801f29ae551a056c0f1008e0f6c0328389013306047b0404180ca0104078804707b60e249318f608083011c1ed800f00ca0e2495d808b06de0f84144920706ea498c0bd804080f318dcaa3872d0e6616041958025094e19c2020cf0b22ea45ac02090ae80cb011c1f082890516022c90383db06ea003c1b7807901320cf431b81910f021dfc1a5822b015a0c3c090806501de05740b3813b1e461bfc78e4167a1821bfc85d415da3061bfc8bf413b8082422c73e86bb233503be8858eef21e6010484d40ad801e0b7c2fa409980f2011c1f0828b001e01fc056809901e2011c1ed89c51ec102b603c804707c20a24045920707b60dd40078777001e01fc1bd8a41015a03bc1e6804110f23ebc17d912881df003c1c0807e808300fc04f83cd096a0102056c09f001e01fc8d191851f8a24dc1e64079808e0f84144828b01160f6c1ba800f0b46006403f927300ce01e4324833d29ae1edc1bd8a4100624b8c04f862d0d0a092c43e91f1015a02d605080b880f3019c04580190b460ce402383e10516481c1ed800f0e6601e435a852b0a3e0c3c056804d032205745658167020203bc1fe9334815b003c03f80999482042c51f4079801e011c1f0828b16e20dbc045863700ce00642d183390512481c1ed837500fe01e42ad837b148228fc04f810b061e07243a9826313a6091443e91f10cea02b47d74079801e0f84145872d0b12022c9038019009a064487580a100f20c3c09080db01a6035c0d5817b057e12ac3ac916a80f3003c39980f10a624d4c0804067808e022c00c85a306721f92023c08b00ce003c1b7809906ce0efc03c80470b46006411d812c8133026403cc08b00ce003c1b7807907a627944a98a2f060901e602380b524160d2c007836f02e6487c03c40b58116019c9038047001e0dbc2d1813b02e602d40c8833d009a18dc5b890eb0efe102c5d7830f12da14dc33440b5801e019c09d896f01160dbc1b380b502e60a2c023807f147e08f41a5840b175e1b2211ec08b00ce003c1b78367077e168c00c823b8efe4b4c3cf86490db902d6007807f011602d209dc00f00fe022c1e98389071602d6517832280cf019c1e9813b016a0e2c0078778816b01fc03383d3016a07dc09d800f06de022c4ea9029045f498c0bdc1ab0e42239205ac13b00ce011c126800f00fe0e341c484cb031a02d49dd85a50c8104ee0338099808e003c04c89810491026600789810695019e04c883300ce011c096409980ce011c04c812d84920d2a04cc00f141a168c04580190efe4b4c3d487110f3e1f5c2d98099031a194c565858b027619fc2a7409981324b4c00785a30efe1e7c32c87a924d6019c023836f011601fc09686830c2a0c0c189870310aa1f04905807f0812400c0bd852f093d04b604c800f0f521f5c2d992d30b461dfc3cf865924d6482c15d8a0d00ce011c1b7808b003219fc2a7900307ea109408b848908fa022c00c84090a9e04b411787030e1a40ca117c07f10b221543e0817b085218c20bdc4f7088904b603f817b10b21f0411d822f025a38542578e1a82f71c0c3869191063e3ec204cc00f0f521f5c2d992d30b461dfc3cf926b24162834023836f00fe022c04c817b0aaa0c0c1fa8615174a398424489c108120a520bdc3d7001e1ea43eb85b325a6168c3bf879f01161c44506818d0ca62b2c2c583bf027619fc1b08290827705ec9694099801e1ea43eb85b324d64b4c2d1877f0f3e0dbc0458711141a019c0238099031a2b2c2c5813b0cfe05ee80182f88277))))) (q (q (q (ReplayFast.packedGroup 6 0x4404b87990f2a0dc48b189d50fb24ec201ec00f085e1d0c80c9157017a003c21787430532003c80c91571dfe00f43a1801120da4ea4435885f0be24822021c4610aa500e600781f11e8e3bfc35b915101f2134c01c8e5102be455c7f0839f228e012c008810f05ca295a01cc00f1e8e454477f80f9013a003c8a880390462026a01cc00f1e8e00e404d4011801e004403d8e50806b015c0dd8849120500460078011006a10bc07880431e8e3bfc04e814d023e45440a7906d00720a7c8af414f801e004401a8299085d0536007815f22ae00d42179019002202f6119809b853241b203dc00f00863d1c01a842f00220a64836805b053644fc14f915f20323bfc04e80f1008b08c430d93a4806b003c01a8f9f00222814171403980b64ca201ac00f0072004401a809b0532053c022811f054a01ea022c00f1ca2004404d8299029e455c8548043008a3d1a04dc00f0072010c7a38eff013a0044078906d00b6026c8a8811f1ca2061c4f48831242621049d4915f05520874a0e80c88137010c2798123001e010c7a38eff013a004407881af05c627c44ee91571112451a01cc01105c6003c008809b1ca2047c8a88eff00863d1c4f889dd22ae451c46681af0071026e00780431e8e3bfc04e801100ae00cc05e91570c92026c854828505320a7c4ee89530aae41b48af9147002a01340f3865708423e7c518832922c2445c31f812f0e6e47844148685111e531c12c409b801e02f48ab86491dfe00cc0218f4700ae027407894091f3e05342a2879522c215248a39207259a0ca42549117025e27740f4809a829b05341718010829b003c05e91570c9250247cf81e91dfe00cc0218f4700ae02744ee89531462451c185832922c2108488b812f103a212c45c814d00ea32aa0a7c01105c602b43c88166817b003c0218f47002208e483682992152011602282e2813702f441d8839104647a43054045801e27745188a05228e45847cf8549013604bc88b803786520d3a008c149001e010c7a390db006e41b40f3805b008a08d411b8e5122ae0124a6c8c21067e192477f809d0022451c24386632715011600790db008a457c0a7800f21b6010c7a3804522be03c432b8881006a0d0a01bc00f006d053e37b81d50f32458a022c00f008a41b4158897a8293003c3a1413b88c22262022c13b001e25ec0079157001e436c0218f4706aa21c4423805b01e23bfc04e80c903760ad489f4043801e011486d8043057e0572021c00f029e046c7288eff006601144bd874321b603c48af814903aa1924157906d008608d402c82f482771e6409d414f801e011409d91510292062c3cc91568293011409d803510aa074c0ef89bf0d1504ee00790db0836458a03dcfe110b1011614e800f1dfe04748a8842f05c6036c4ee9147099212c44e94043830e50247cf403585ca003c01a803792f6436c156815c806b003c09d906d006a394401b914726ea0b94021872f22ae436c11b86550dca03c43a1897b13ba220415b8f468087003c9cc8742806f003c83680351ca21b940af9157006e0ba408c811f1dfe3d1c8a884b108c6233402281af203200e65028f9e806f003c8ab80351ca2436c01b8f470236038c4bd40378c6a1b941394011801e0c2c2108329067e00dc88b8f9f025e010c008884f0142053a01bc00f18420cfc4be9160806b003c01a82350472436c8ab872511e100d6007805902761b9401a807b08c200dc8a391f9203200e411091568073003c09d91f902ce1c943a14037801e1b9407884c508ca455c0a49150806b003c01c8037006a451c80c89211f3d01ee00780590dca03c403d883711ee057c8ab84c510a2110c8a390190c66481c1a0916082cf003c478415f801e1e64478415d882644fa0a4c00f0e4623c209dc00f02760b943a1413b8cb614ac42b84a08273003c11a8133855e41b2098c00f041a4582096c00f032d041e1b78142808f003c02340ef801e1062056c00f12f60b94007842f12a602b43cc8ce4815b003c217864912a602b43cc80cf001102b6007842f03da0bfc40d800f0fb200243bb8099813243041418eda813309ac1368f2281174b6403fd2cb1305007e15b82b50385003e045800f06e6054400f40799f823f0c3738fbc80d3187430a899513e9019e3cc9036808f17c43a1404184c205ba018c7f7081a0a0c1368ed0803f0f0c007c36f008e00c400f800f0116528c607838f0712005c95d93f500820f4c0bd889e8083007c0458031181e005c9fa94a3071e019c1f082e30081019e7b08047806206fc00f4031803e011c01885a301161bd4a0382eb0331019608289b0808f0194023801f0f2a022c00c800f03b20b94148872d04a61b3443b83da80cb0194018832d07b5019600f8031008e0dbc045801907520f4c4cc830f069602840cf82650932050c2018b4e808f00c42f8835f04b900c62d1808b0032011c03281c900ce00c41f082e3145900c6007898101e2007c3ca836f0b46022c903864d041e4d0c37a8ba9051200c49dd809907aa01fc03480791c46425435d909281332ea4009808b0dea4d0c903800f045a26246a993950c3a0d2c3608347294a16d42f385870b5d01fe1ba80f1003e1e541ea809f048a21f48f880b480f308dc11a8e2a80d3382c82882412095019e02383da80cb011c31d801e808f007c3ca808b0032) (ReplayFast.packedGroup 6 0x2be13d828300221c8c19581490a5a47e412380af064e25340508b2308ce053c41e81d3134a2612057c149095212cc1c4934b014b02bc0528000872b143428987c2872725c44eb80008723107c0508b29167a13f442a430186e20bce029830105e50e3e5d7837103360f9c029406580b201921c6ca3102910e2e14687950cf626541324389896a0a0c13d824682633c84776827902610836106800086c327745028a3102d5083608686e704190d7e1af836087030e848c586ff23210dee7768ee90f8a0572034c35d0496072c1bd83ec801f003c034437f801e0fc21bdc00f0f61075e00781d68083003c0204023801e008a1b9c00f0e610d8e007841486c3003c38d435f801e1bba1aec00f0a01090e0078242861b003c1864031801e00c21adc00f08450d56007945a866f003c19b4353801e18f21a8c00f098d05a60078168869f003c31241a3801e068a13ec00f04f9086600782188693003c3464347801e32fa1a2c00f1b9d0d0e00788bc82d7003c0b54339801e287a199c00f14250cc60079534865f003c4fa432d801e261a066c00f01990cae0078990864f003c25f4323801e1db2190c00f0c3d006e007801a800f003c0034297801e0a5a0a0c00f02810af600782bc862f003c9814315801e4a4a016c00f00590a4e00782928627003c5f7430f801e2f3a182c00f14350bee00789ae85f3003c48842f3801e0bca17bc00f06fd0bd6007897a85d7003c44142e9801e385a16fc00f22c90b5e0079530858b003c7af42bf801e3f8215dc00f29d10ae60078bd8856b003c8dd4295801e5172148c00f18850a3e00790a0851b003c98a428b801e472a144c00f18ed09d60078ebe84db003c77e426b801e41aa133c00f20e1099600787da84c7003c77b4261801e452a12fc00f1df1095e0078f40849b003c89c424b801e4532124c00f1c95091e00790d4848b003c8a24241801e419a11ec00f0fbd08ee00787d8846b003c3ee422f801e3d0a115c00f2291089600790dc8447003c7294221801e456210ec00f1e01083600791668403003c83741f7801e407a0f5c00f203507a60078ea883b3003c80941d5801e37e20e8c00f2275072e0078fa28393003c6f341bf801e431a0d8c00f1c9106ae0078e4e834f003c86c419f801e456a0cbc00f21bd06560078e548317003c86b4181801e3bea0bdc00f1b9105ce0078e4c82df003c7ce4167801e3cc20afc00f1c2105760078ede829f003c717414d801e3d120a5c00f1d0d04e6007839c8267003c853412f801e3762087c00f22a90436007915c8217003c72b40c3801e438205ec27704f6000205cc1e51c6d027e00780010d52027c37f81ca815f003c05787571df502be1418672814b43dc13b8f1081471a9c000409f801e3bf413d89908133003c04c8bc68137003c4ca8dce812705d40174091801e10ba03ec0a11591019611c807c80ab1e1c9cb4045801e1e543cc87d8807b05f4153933480734e2c96393748013003c06187230011004600780088007003c75f826f20990006007800122be23c401c913f056a42a415f8f47057641b415490db000600443cc9157046e19549e683208073003c20990db000600048af82ab054a0a7c7a3906d215206ec02d80a3007a03244228843240647f40d8930f0c0e0f941124033813a016c42483548007003c001803321b5000e00780031e8e0004155915e8007003c07a8efe8003003c00191511dfe04340004003801e000c86d80010067042c77f4001800200444d840038072000c01e82848007003c854800f0006394400780010022019477f4003801e000401c81ed002201242f88eff00663d1c05080028067028450881d1277e0a9c3ba4003801e027c01c87e101ea21f48f880b9000600fc2549399228d00060078011006617c40228f4700720a1485487e110fa47c477f809d01ea015400080b480ab003c0198011008a3d1c01c8eff01ea17c414290a90fc221f4423809d279a0322019c00f007200cc7288049008a3d1c86d8eff0022024c04d821328120c2c1948f9f222e06bc09781eb007603dc057809d24ba20ec4268823029601540c280908137003c01c80451e8e436c77f80f70066394404986b700221844324915703aa3624052906c8127003c16690da8067003c0228f4721b63bfc07b897b0072015c12082350066455c83686490cbe0ab4a0482cd001e3e7c0228f471dfe027401c81ed0d6e093c129862d01260ca41ae83668127003c89f8011015e445c0f5812f1042210c06481b90ad21ce43c24045801e024c728804521b604e44bd404582be003c0498e5122ae08e40224093801e3bfc01c8093013600442f882852152027c8a893ad10fa47c400795151f3e00ec08693b68137003c00880491ae235cc86d897b055e41b411b827522ad024e0078eff002200e4024805d0126122c8ab809b21b625ec11b81328137003c01c80110be20a14854809f001e00e400885f1050a42a402e8049012612048a38461275a3084a8a887922c215c47cf4039807201ec007803921b60a3c00782b302b901ee007829d085d0116151906c807b00442f84039801e3d1c80c8eff0e8610bc01c803d1ca2003c02b80f3013a0a6c14c913f008a41b201ec00f0e8600f4393842f0022122c14c8097076e228c83689ef049e0a6c1b7913f0612445c1a88b0d001e)) (q (ReplayFast.packedGroup 6 0x47412b809d006a0a6c1264003867a00040068003007e02bc11c807c801b07b404f82990be202ec04c82a100aa0a9400982270eea00dc09c835b24160032057c13304de09b202ac09f053217c405d8099023a0154308822d1cea193415282a1051e00040b9803702720d3c00686a928360cc436c898480ab027c15282990be202ec04c811d000207b401f820f0aae01341878187006e0d04150834f02721aa40068315038202bc1ad822d0f520152057c22906d602bc1d1400d80020d3c35486a702e600340a38bfb030102663948141013102ee0b9837f0c92254c2ab8013042100fe1b9809f021605cc0bd8001063600fc1bf872903560a642f8829f04020d3a01fc09f0502075414c815f02e6092401f86490be2155c14d829d01e201340d8812f0392016c04e81af037625ac05d410b8282042a0b9c09f043617c20a5c0ff0212052a0a7c173029e08ba10dc09f05ca086c10e89dd0476024404f829900fa1e6410a421d80020d3c35386a9001a027c0c089dd0122087408e8529034605fc43281bb05360d8a10ec001019a1bac10e421b80020d3c4ee821b043b0cb40f5421b8dce1ba41898791025907ae10e828103d5060640d8010829f03fc0798180820b124c05940af932a0cba04fc105000209ec112809f0166053c0a08041043651140578723063e097a10dc141008208940008105069e1a9c1108147071a0cbc40d889b00021a9c04f817f043508860008105069e1aa40a7809f0a5e25c409080dd1479027e082812b020a14b41a7822502920bd4000822b12a60884158809e8457000435481050a5208ac5988361029108ae00086a90d4e041429482250b321dac995800c844b000417a8105044a053c296847f069e088415b8120844b05248fc91f70bce27f4082838d24b60f0c0bf802a829f04ac08241118bd60fcc11e410582c2053c088810502c1053e169814e8447149c05942018dce088c10093a1045508861cb82250dfe0882082c10502b909ee0a7827b02f50f2e1a0882a8793105c13a43b997f6206a090c12107710efe1ee82af077304040b043b782ee07121dac5a107850ece3c6805e8317062c0d38463048d0e5e37686e7034d09ae0af824108ce09aa1bfc49106fe02ca180c52d016507160be89ba8367119c05941a188aa02ca0b0c1c50142288c0b08651103e1fcc1cb83a900a60c040d981a08603028470241b3838a0eac0508a2906de06ca0e2cf610602071440f430194160ecc00b840906de0dd40508301142d0ece050896519050b8635382e0836706cc50b41f989e614240fc43a9869e1c1a1d3c2b7055609721d2c0a1156d0d3e42a88a7074a2294614834a850f0d2c05083a5074e2c741a7886707620a1c4df8010874f215405083a5157a0d2c43688a6874b074c42a43a3814229ca1d0c0a11681044e08980a480d70dfc018838508c611a40358e64873f243403e439983da07c4048427f93ba030210ac3130486085413f8432842b090c18982150506247c6e043918b3e46b2005c53d001647da1c7c36f0bc10da604780b285c30f1400042cb892202ca160c0a1162d08162da85c9046907f624e81f9a5ca02ca0e8c1f902850716200836882ff323c0e8817f18520a1a0bfcc6b072203bc0fe81d10732028405984091852036c1cf817f167629e40e286b7059507164018bfa82ff10243de85930bae4e1447d8949071e2fec3d0817f019e523a0bfc0db08122fec2e681c502fe0b8426d933505c60b041028148871f175c35b838e8597139403e41fd88024cec06d81d18fd2282c1cc81d1078216aa0e8c77f0142074450b82cb03fa207a165c1410732028451185d701660b2c62e8a252476241445a83e50a0601f2165c0a10596288a0e8c77f03a207f620082d703fa0adc97341d18142078458580b3093207741f28a7918ba215428b877f08121f9c29a81d087330e64050893916990e6605081df03c224e453e8c29144d0e3e380807c816702cc3e381e1127502ce05080b3165a24ec0ef81d314e230a43fc40b39276077c1c780b3014229c4594881906e200221c7c39901422c4c5388371127a0dbc58181b3880601f2059c0ef073202841c78053074229c40508b1303661f8c49d81d302c21fe41b780b316050e860ef893a873f0b6c03e439d877200021ccc93b03a613e43fc438f927602841c74397903200221c7c37114950d76355800080fb01f41cb80a10c1e4eec0f09541142101f6050860f12ea0284307839900fa0d7456c86871142074c5548957249e0fa43d381e1071e28421ccc4f927750d76050860f12ea183c05081d3155230a41e4433d8f320042199c4b5063f119c136431b849212d40bd4237a99a0c6c18f87c5035608dc0af431f9c3e08dc73b431ba95a053a149c0490291092e05093ce8407072c18f835c80130024060c2e5029101a618d81f680130e6417280090e5a1b3400c86c705f60bd412781fb00210026060839905ca006433b94d9240e0a4c19e8253049e0bec0fd81410012092c0e5879500d20d74199845e81830e6417280190b36030433e86770526481c19e82530ab61d7c31640c18032166c1cc82e50e5a1ccc1ec86d30182080c22082090c9e156c5b885ff02a6064487585ad0a610e6617283ff0282010218dc31b06323f120fbd04903ee0c747b6438b8f320e2a1cbc0a1158d) (q (ReplayFast.packedGroup 6 0x1f49b782cf030a010405881391dd10116018802d13ca0522020c131032e0a0c884402d8062052401681ed005600c4011838d008208f450587ad028e128c2c181770b46193c8fb8475134e2e0a020c02b1ec100b600480030056058401882f50172010415b8045005a029408481151dd23bac375834a805b0114011803105ea010405383f3047a00b4004802b05d21d9c4fe94e2808b008c17c4041805605840188100805b00b401581610062008c077838d01fa099405383f2805b00c4077802c805700c4011802b071a08f2015c0ad006203bc02082f5008a0c9c01185cd0f521ebc1f987cb175e00ac06d801d004a24cc09381210aee4e6412d936b02d6153405e88c515bd02f60ef8392815b00c417a8045064e008c1e18a31047a0fcc00a802511c627c4047807d01c602cc3368140808b00c40a44037877e0e7a018c2e5015a03340598045006e00c409a8003070a02f42f840ad808a19ac05640cd8be2011401b80310222011408f80030122047401189dd267220cc0668315056a06f426f836d06b50446022809103da008c1c5406780ce08c43cc9080808b011414e829b0046033418a82b50382215c4ef40cd8ece27e2022c299006e03342f8811f00fa011410a40ad806e00c40488135015a0e1400140bd869e011e336807c806f011c059803702c2145c28a82e510a900de01b82e5008e04bc1a740ad92a61d9c056403785ca04a401b829f017a0c4c10c8286817b13cc49380370222011c05e84c8806f04a4279809113ba1b5c01b412989e6249c0948a4d012104a6011811107e61e4411a4113875a000a05ed1f70ee227f2023c5f1008e044c05e8457064a19ec3c089dd01220a7c203411380461eac3ae823c817b13cc0238399004610e2023c5f105ca0d3c4aa84f3008e40ec8de85cb055207042028122808f0b941a780df12a9008e2da85eb0046044c02382e5069e255482b812e809b04cc02680bd048d038e19580bd137209b2023c5eb0046011c08985b505ea13cc071812702520d3a0a0c009069d02e605c81e503e9013609980bd050643c2023c04713e2000c32485e90bd64b3401180ef0f7a01f42ab8041009a1f3c0b5814b166204cc16684af1dd1044e2f485eb008e008c27981610be205044f88112828305840a080b309e64b342f88a0b0b42123422a83610a1d050628a850b1299011e0a480230bd616d402384f305ca0d3c4aa812f065a4b92097c0b3072a14244a6412992aa0adc06e81f913a5008e07785eb0b6a0504011812d02920244094811f0006015614d805482531ca4097402394620114011814104761ca42f8811d069e050401185f1026a000c094832909be0bb40ce41298b7217ac2f481290046050409a8003050608ec39485d1017a4b3403e8a0501de0d441c98d3701664ce40de83c3076a066209ac11f0be1008e2f485eb025202f40a080ef0b721ef40208009029a1f3c14989f101620d3c08d82f5259a07b419581350712008c4e98b3100ae439c9b5816a826b4b3409a8000829b04a407780410f9e17a42f592cd0f7a000c13b8283026b44240a58135219e0c4419f8052829709dc141910921e23e240da831d2386014c19490ce816305840f080b0828304a42f485eb0f7a029401880cd259a05044f2928513e20c2c03e85f10ede0b941a7829f057e0a0c8bc9187232219b419f875b1f6105062f485eb02520334966800304160a0c8bc8045092206cc8c341339dc63c3413c825e825303bc2f485eb02520584169813302ba3bbc1de87cf00a605247748a0b1dda4b340c28ee302730ca419f8edd0c063a62099c1290be104be299829d053e4722094c009025204bc2f584f9072504be09485eb12e20f0c00083710c7104a61a785e9025e04a44b0412f869e16e45d780a101de17a42f585d10b6a14ec2f788fb119e077c41e854d0d5212ec25e80b309360d5a094c3c301de31f447f893511f6233c16a85eb0ba2074c4e986a9097612f438a80b3093619ac4c583a4821702845a6810b03a621940f0816103be29f40bb89330c5630a491480db02fa231c0c080cf0c09042e0f0816103a621940ef8a7d0c5605e40e988650c56077c53e81e102c20b940948869166e175427b810b016605fc2c987612a8248a45878891120d042e0ef8a7d03c2058417293308197094c12e406981de07dc03482028013206406487670011032640c823a817703c47b040af8b4202ca04fc2c500a502660508aae80d70284532405982fa0f0a02bc9a3003d0156207827c807f02840654037892201ac059403581422c02006c35f0419000e01f8173000632ec04f80010122003401a80cd08ca015414e814b0346015c01b40558002024402a829d0345015608483af23d6237423284af27a60a7c0f5403783d202440008299053e09d40f5823110c24e9201ac33d02e6000c189803f000200342338091013e0a6402a400d84be0a040ec4003801a00fc0b9809f0002000c19e837f00aa09ac02c803508ce0ccc2f8826d01e204740a6809d05360d0c0dd80c9140a28c4422816f0cde067a01ac03f001a05cc19e809f0002000c1bf805504d6097c1228035006d015602a825f0482091401b80f10e3901562f880f1023a01541e388c3106e02640a68167047213d204cc09d0142163a02ac26d274209d201bc16101e60a7412b403581e2) (ReplayFast.packedGroup 6 0x69c3e2910284170a9c17a420382665334a04920084031464282895083f30b940bf41f78e5205fa00cc0190035028605084ec83eb02843a341f3814211da0f5c0a105dd07a605083f883cf02845a241d9814220f20e7c0a1242105360508b08829702844d54139814229e209bc0a11691049605089b2819307cc0f8829500520bdc064837906ee427a064c1f303e20a5401488e905ed02fe3248168814705fc004810b07fe028a04dc66d0a2e4632021c191039d0026004804309460d12021c0090eaa003e3c98140801302fc004814b0086003c05f87650ec6058c3c98345013617142df87810192555c09a80f28193116caab4043801e02fc08a80430271003e05f800f00a603bc3c982ba817f02fc9038330817f0524064823b024a0334029832f017e003c011828506620b1408c81090f1a04da064c07d047602fc007802303ca03240bf814d0662481c0b2c1670291053603e805300e60b740a68285058a0c340c880c6829b1e640d39103062243320a5d20702731e4c1a9413782ca2e0a05fc0bf028202449038cce817f1e4c04885eb0476081405f93f4801f003c0a5813907be04dc1a287ad0bd60c840a6801903b21e0c17d80f3170507660a68115015e17820a6c00f03b21ebc3d687a9029a0d4c0ec87af001e0f7c00b864b0eca04ca0ecc34502971e4c007c23b0f360064007814b060607641c7811483b317ac19b91dd0032003c0a58307002e0764099833083b308ec3cc81d90c9e0cc20f2c66d03c700240bf41d980a6008c0eb829705ca011c0bf41d78516067c7dd83192079071604681c4800f184430a800683ab059c0e4c0db024d039e01e81770ad61dd401780e70542021c07c806c838b021c01741c38c2218541a441bd849e00a20a0c5b50b9208f2022c141005101060228040837719844b141b581e602ca01cc335007106ce02f809482bb05740bf41b1876200a20d5c6c10e5e05fa026c0ef292a01320d0c49d02f500a624c81df005102e606d8e74805300a405c4125824a4e3201ac16f02fd000e0678002805300a41b78034833b020c044817701b607120acc0d1038903963258132805312640f081b1017200a4072837103f5039624c88d10932074c412808f03561e4c1a340978eca023e18a81aa80531264014819d0366023c0f081ab06e216e447380c0811f06cc0ce8499005207840d0817f011e16740bb85f90a7a03bc03e8503115622cc6ee890101ca042c2eb8c7b2476025c0b5877f0332162c0ac80f9076e034413440e582ee023c2f48711245e2db404b81ab02a61dec2ec87ed0b96069416086b701c906ce05c81b183be12620d7cc5d02fd067646f84988053126446f849903c2126401481df017205dc0ce402981422c6424c809703be02e40d7810b00520dc426841af8932077c05c807d035617340508b190342174c2c680ef001205fc28188b3120206bc2f7832f0c4506be3c98010835705dc06d81bc833b10240ce41a382d600aa0d0c3e30932077c05c817703c2067606d81c2830f0684277417f8fe20ea20bdc1a109d503c607881e282f303c43df413581e204d20b9c0f10a65031e07880c682c303c42f8412b82560582091c12302c1049e0938160822b04540b04111822205820b7c30102c105ae1b4816082cf0b8c0b0415f8a5605820aec52502c1047608e81608237046c0b0411f823e058206fc0df02c1036e06d816081ab03540b040d781ae058206ec0dd02c1034606881608107020c0b0408981120582069c0d302c1019e03382fc80af07c402b415587ca0f9a07bc299077d00ce07b803281370e6404d414d8e760e1a09fc017027d052e01185908283008c4fb4139804627ea067c023019d04d623085348267118422540b3892a02ca098c51d016504be23f80b2825312040594125886e02ca08cc43b0165045629480b28223148c059410988ea02ca080c681016503fe33d80b281fb121c0594087810e02ca046c08d016503e622c80b281e7115c05940cd8b3e02ca05ec0a1160902e60508a6e816b028453a40b181422c1a056c0a11671027e0508a7e813b0284588409781422c82047c0a1133d001e1938006810b0f14001406388b61b7a02dc05b03ce027440e8839016901661dd892d047e224a026c009021501160228dcb01f2376a022c0ff02123a22020cf4b1e0e03cc72c403180a2193c9668e0d0796481a016c1d7000100ae09281608043012c010802b0c9e4b34706923d11cd00ae025802b238a192c91791da80570084011831500560a5c048808f05360a742b1402b804221ec94840218096008c0158021005a476c22386150c9600c40b180911216027a018ca0b00320214017814902320162016c02b0062008c016403180424a94304922e804300ac025802108924a4419187af00961124309839b012e02441738148804300ac0258485004216cc2f4835500461e340a481c705c6018a010c485038e00ac02580230042476c1aa876f047a17143c68063005b0b8c0a440218ada476421e853d090a071c01580230042021404881f104a20552010c7ad009600844d3806280430084952402b8096193c70692cd0796084a011c031005a0524011864f13fd008e0188149005a0a4c011802b028e08f43268556805700b4018814913fe00c417a80230292193411e83f3009a00b40158161008a)))) (q (q (ReplayFast.packedGroup 6 0x1e7c082877f00861b8c03c800d063a467a01ec07b029100c6001800f1152001c2f090e70175009ea01810c804b000c007806d01de001c02482e5004a0a9c155802701761784018921f0b9a0ee2013c049004a0a9c17280ef000e206c0648027026a02ec2f0806901c200f43ba81770119009e0128071000d0096024807d05ca05fc077800700b2206c0138131093a018c33680770049009e02482e500b2001c09a80bb05ca48c40be85e1009e009c0bb80e7011b02bc0e281990302055c0fd4059800e02142048058810b02ec003407181da02ea024c007017601240a4405f811a1782024c3270006003c003805f028e22a417a833904a207ec03880490bc20af4159921e80e30b44528405f8422001a018c1db0812032200ec06d1035000e01880030046042c00380690052017c0bf822302920a4c03482f500e20074078407184b2184c4ff4003800e000c034c4f90175017e353839c80630584003c031000e008c03840078062001c08f805f02cd001e0428327006204540af817f00fa19b4085806901de0b6c0d383c1220a0ec4029881b0052001c17f4085806204540af817f00fa19b4071806980d2059c0a480850216024c018815f02760452049c06902ce0c141938031001e057c0a3814905ea192412780930f3214e2049c7bd02ce206c0d880ef00fa05fc16d80c2810b00c40348071801e01b61988767001101a603489f100bd01a60a48031023e017a033c9dd0015018604483c280ab002c26440418eaa00243b38140806300c402084c913ba008c08582e502fe1a9c04880550001017e0118085021500c6020803104fe1322018c0410046042c1e2817f006200b2028c2ab034100c6018804182ce00e606a84c88063008c08584c904fe2774051829100720212009c05d01e100160188005054e004c0b380bb009e1dd2002c03102ce001405d401fa06e4204119918c800b00c4172817f02ce003c020803102ce004c00282e500a2007c007800b006f17e407782e502fe01f42f0804f076e039c336809b20621e6c01b40518bf2191c07e938b00ee031c29e81770675001600f803102ce003c0058051000a017c07d8f331e563d3c7a68f350462087a02fc013006203940b3405180620b940bf8167001e010628b85050a32061c4a84037806e366c1d94037846634241d9401f80620a6400f4013801e00c40b380370532012c15182a10082004c172817f00fa0144002814f00e201cc256845d030e0de4014805f16b20dbc1fd80a080bf03340da80b7045900de025803105ca05fc0b3800f001603bc03e803700a3145c28885190232253201bc067000900c600781ab01de002c03e800f006e014403480610e96003c01b80510016032c19389a704ba09441c880ef01fa4e2c29e806d0c5a19dc01881b300be024c19d403182fe1e64018406d8c3a030403b40618016032c193825d04a20e44007865f055e18b4023806101fa4e2c017809502a61d7c900406980a2003c01b80ef0016032c8ed818f0a7a03fc080806903de269c0bf879906ca00c408b4069a6ea03bc03e800b0e950146077807d001e002c025874b009609741578047820600aa01bc647035500564868243091e0a7c1bc8014801f003c03e4015894a37cc2b08fe6801f014400a812f0252002c01b890d008e01ec034800f05360242034c2a900b352dc2f0400f802a04bc094800b006e243402380ef00b21ca408482c9236e07c4128800f02e6046401789a300d9003e2788c6b001e206a01bc047002a07bc01b82e505460a941508051021207043ba85cb023213c40b940518176011a01bc00b002a04a401b404f83c21042023c015025e04a4005804702ce0e7a023c0150252002c0b3803781ee0972012cf5501ea3c7200ac015003f002c0484015849e005409f870901a9005600580150096007c0b482e5006d007e00a804b009e03540b38179026a0a7414f92cf1c3a178200ac00b02920b9400a8025098205e40b34015802a0b940f8802f035a268c00f816702f204d40749490804b013c005805100a600940b7804703ed0096077806907be0aea00ac04f01de002c00a802501a205fc0538149012204740558255015201f4336816f0022069432391c702661e54a4641a59e3a3d547de919b207e0c640e7416f80a2014c0b78647238e1e44a46813280a3071c028834d06da51e40ff83090b9e1854261818e82df1e4c0eb40a7801602440538027804e005400e85e1076e02ea068c2e501a9013e027800b01a2035404880e583e20a6c14e849701750356005814881a3002c0b240518ed60392018cda51a9a1be46dc400ba40e0dc42f083c3001600c4085864f00a2063c0ec80d102fe1a9403e82db01de059c06a800b0062042c19482eb00520ec400040f9880200a206ac81b221503461e1816f03a9002e1b883c304260a14108805103da002c4d181a501a2521a005c21101aa07b40288215038e0144327800b03da50245238391258e00bc2c5813301f1035602881ed0b12085410180d51491080e0f680510b1208542ba864f14a21b441018114842b00740ac421386e20f0c10881c700a2193c00581ed0722084c10c80d11346085210cc127024206cc08a42158016071c028864f072208540f681591491085602f80d50241084e18289a684230dc42f0420f88de157c239420da1fe) (ReplayFast.packedGroup 6 0x40178013005a015c2cd80592356077c2d8802b032206341bf806d0efe012c134815900d1004e085800d003e081c02983c1000200bc03e803500ee1514009875126e2058c0208261032a065c0cf8185054a0194133401f81025024009c545002e03bc085807700fa00d4043820d0bfa23244f583170036009c1e083b10f8a16ac0308111003e0f0c0188012810f005c00681668103042c03b940900af003400b91ef005a00bc00083c100a60ca403e805702ce43fc88490cf21e202047c4408583be1992040c01b09d101fe01a807c80ef03bc03b83410f260524096807b802e059a03bc79300a602a4085401982f6018a005c00b020a2dc407987670ec60062039c7210139005e0f08016804705043c88204802f17842d5836f06e2050c03e8411017601ec1d58047116e320c20480170129001e011800d0215000e0038003014501c600180ac8043000c010406f800602f2036c0a1000d01a600189d280c7001c001895480c30e04003405f800e000c226405d81b2001a02dc1f3000d0166001806d000d015e031800680ab000c4a640518006536a027c701000d013600188628097001c00180588093020400340478806001a021d37d000d010616f80068063000c018403f9a76001a01ed2c3000d00ee68280068073251c0034037a476001a01ac2db000d00ce35c8006805f1a94003402d80062cc2015c003074500a62848006804f1bf4003401f800617b200dc66d000d005638980068027004c003400d85c2001a005c28d01fe006a003c0070016178401481e300e207e4005800706de0dc42d5807700fa023416c8043037d002e0f080078016001c0d783c280170124003c00d0786000c0058027002a007c208894d000e031406f80d301ae254401781a902ea4a9c46a866511b2386409e868e8017000c0138015003e10444a68007018a07e4037811b00ba00ac06f80d312a2092c017837103260294046866500161bd40a991ee805700341e14027801a01840018015003e22dc00688af129a001c062802702ba25440d488d712b6073409c81e3021631ec083402783f204aa00ac035001a07e401b83c2801b036c003c01f116e000c00f81f90be603bc4a681250822001c0f4803d12a2126c73a8027028622843bd895912b625744af8a3b10a6227446b88b5005a13cc01a92a908a2003400a806f033a04e40b68597298210744e38827031201cc1788c6f0076016a00ac1f90241003601a8e75007a25440f481f90242114427981430ef606e420885f300de067409c816d0b2e530441392830066105c1444007800607e4077801f115e50d401e8951129a005412583ef08a200ac35b800d06e2001a006c1e302160dbc457814302e231544ac889d2982085c16182c7001a06f2015d2410099007e001801f13a6000c00f81d90172000c00f80ad007e05dc00e87a721ce066c2dc80150b2600e449f84fd10c603bc0fc80bd033a2284483802b0226255ca6d800f249e056c0aa8052807f036c001801f147900e6001801f007a03744e9402d83f2049a00fc03904e200e400f815d01de07e40e983c3006e260c47c8ddd0059007e01c801f03a60e9201cc01f0baa036c73a8027007e0e8401c80b10f4e141c2c98906807f036c01ec1f902ba049a01cc015007d007e00f8039018a07e4090806f024e00d42c980ef130623f451d846d09ee4a0c73a80270b0a18d407780c503f2049c01a898311f625240f1810b0f4a0ec473694830e8a12d417a837b04c60ab413983c8803f007c1e14039803e13dc07781f9000a00d41e180db1e76105c117401f81de07e400f80c5000a00d401bc16b0255007e27b80ef03f200544c188f911fa377451d801e805b078c1b7810b18f6026200fc3270b260484037808901064a0c03e83b703ca074c08588e518f60dbc04c401583f200d40d1400780460ffc1ae810a800b01fc0d44003810a00e401680ab0082000c003801f009e002c00283a7008e0a7c15282a900fa004c635803d040200540258036808f00b4027800500160e9c001825d008e09440258056807300b400181f90071013e00184c8803f000c0168055005a000c00f80050991007e07780ab0006001c02881f9054a01f404d801f009e0802028c02d000600e2027c00300a207f2016c00702c202dc001802d012602ac1658069010e001c02f804f01760edc52682d1012102de05b802d012602ac00180bf078a062a05fc0eb000d02de020810a805b02ac020800302160f1401640ab815601a2057d10f01861f1488540ab8082042c3cc85ab01530f04008404180060102034c5e1000d00a60348028809b01340bf40a7870600a2051c6e527a902863728180812b0dd4179409384fe05fa046c0c102fd01ee27c802880f33264014407786ea07aa039c375019d01c61ba818280db1b944bf40638dca079a02cc6e50bc50126647817e80870dd41b3403d85ae00a2018c2b90051009e9188028804b4624014401d9a3a00a2009c6e5103500361ba840a801317dc68640038006001c01286190062003411180bf00fa01cc0e182e50012052417a810b0412093c15781fb0002004c11b400d8062003415b82ab05e90036001800f001a0074018814717f60acc105400d8006003c1a9810b02fe00c401286130c2203bc03e803d0c92081c3268053004e19b40988b71019a)) (q (ReplayFast.packedGroup 5 0x58c029881301de00240e5814501090026000800300a6482c1d580f9078500160008003002e001400a80b50272002c0358045001a24e404f4005800e0004001813901de002c0358017008623e44698005013e00b405a801901ba003c9c6854d02ce006a002c0010006002c49c806a8007002c00080ef0006001445780110bf6007400492d3074a1adc01b401d8002001c077801100060014457804311f2234c472802d074a0064007938d10b6005c0b380df0037006c03e401180060014457802700be03bc00b8015074a00a400888e500664dfc01c87ed00ba0dbc0394011814e0002002c1770049000e0088005003a008c00189510002007c077837100fa014c01a81e5075601040878813116d008e0038017003a059c0038019001e00049c6837100fa1994029803500560eac123401d800e000400e80190046003c9c6807d02960dc4004805306de04dc1d5804702990076003801702ce005c00181c8800b001c00880ef002e22bc00e8003074a00140628167024d00760038001002222bc00c800f003a008e00380010032003c077804311fa28ec0138017005600bc3a2807d006a079402780490d6e113c0a084f1023a091c1d585aa8037001c0008019001e00ac077804311fa28ec013803503ca013c02490ef0d6e113c01184f080230dc4000801700a60eac0088015102600c400d88ae806300043c9808e8037239400683a4802b044400c400b803650d40e98107000e168c4a8841100c6005c07783eb009622dc02d803b0ef600fc0b580311262113c005866b00fe0052025c0011026266411d401b8002001c00c800f002e04449c680ef03a6059c332802b00fa00d400d90ef0f3243ca004c00125a6204c36a86db05f5001600280088027004c0fa4049836e0022021c983001101060248008807b176c004403b8086002201cc567001100de0458008806300f4004402f8d5a0022016c039001100ae21680088053126c00440278baa002200fc0290011006600b8018803b4e3442d401981be049c0038166801b00242ea849b0075002e059800f0209002600b806901b601a4006806f003e00ac0bb804d000e004c08580ef21ce00742dc85c70b961734013801911f237744508071005a0edc0448123001e168c3bf881325a2002427081bb001500b604185a306e2232a013c069003e00ac00980970215003600f800c80330154077802d00a231f401b84f30031007e0ef805480271ef4000400d86de00aa000c001000e01ea000c077021603bc000879900fe02ba000c007000201ec033814880030004085800d002e0592000c10b001a005c03b81ed003e082410380530782) (q (ReplayFast.packedGroup 2 0xd641be8217002a004c332833f271a00843a540158006000400280ef001e004400681d11142256451d89570f4e077c01e8951002a079403a802b041d004600281df001222da007c00300f100360a8800c801713cc00c80628013002c004400d80060f0a005c0010efe204c84188568013000400180050e22) (ReplayFast.packedGroup 1 0x503ba001c0b3800b00060014000807d00220034004800f0b0a077c07781d102da4c243bd88a1008e014c4ac889d138e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32707 : (runProg 6 (evenMask 217) (s32707,get4 s32707 0) p32707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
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
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h78 h84 h87 h92 h96 h112 h118 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32707 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3267,Z7433,(R u1 Z3 1)⟩,⟨Z907,(R Z4707 u112 112),Z907,Z907⟩,⟨Z1614,(R Z5797 u112 112),Z1614,Z1614⟩,⟨(R u49 Z2491 49),Z6788,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z167,Z3545,Z7556,Z167⟩,⟨Z1114,(R Z4921 u84 84),Z1114,Z1114⟩,⟨Z1876,(R Z6074 u70 70),Z1876,Z1876⟩,⟨(R u124 Z2671 124),(R Z6886 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u16 Z361 16),Z3762,Z7679,(R u16 Z361 16)⟩,⟨Z1301,(R Z5127 u78 78),Z1301,Z1301⟩,⟨Z2057,Z6366,Z2057,Z2057⟩,⟨Z2854,(R Z7006 u70 70),Z2854,Z2854⟩⟩,⟨⟨(R u107 Z557 107),Z4100,(R Z7828 u118 118),(R u107 Z557 107)⟩,⟨Z1487,Z5308,Z1487,Z1487⟩,⟨(R u107 Z2236 107),Z6612,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7229,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3319,Z7461,(R u65 Z26 65)⟩,⟨(R Z959 u23 23),(R Z4762 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5849,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z6805,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3591,Z7597,(R u1 Z201 1)⟩,⟨(R u87 Z1179 87),(R Z5042 u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 Z1925 109),Z6138,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2743,(R Z6932 u70 70),Z2743,Z2743⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3816,Z7710,(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1328 u28 28),(R Z5147 u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2079,Z6420,Z2079,Z2079⟩,⟨Z2876,(R (R Z7032 u70 70) u118 118),Z2876,Z2876⟩⟩,⟨⟨(R u45 Z638 45),(R Z4148 u78 78),(R Z7850 u118 118),(R u45 Z638 45)⟩,⟨Z1515,(R Z5414 u84 84),Z1515,Z1515⟩,⟨(R u107 Z2277 107),Z6666,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3105,Z7263,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,(R Z7483 u118 118),(R u1 Z43 1)⟩,⟨Z1008,Z4838,Z1008,Z1008⟩,⟨Z1774,Z5974,Z1774,Z1774⟩,⟨(R u49 Z2531 49),Z6834,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z272,Z3639,(R Z7629 u118 118),Z272⟩,⟨(R u87 Z1195 87),(R Z5072 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1970,Z6206,Z1970,Z1970⟩,⟨(R Z2810 u23 23),(R Z6951 u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z472,Z3854,Z7775,Z472⟩,⟨(R u92 Z1348 92),(R Z5177 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6466,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),Z7138,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4186 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u32 Z1532 32),Z5504,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u109 Z2321 109),(R Z6716 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3171,(R Z7289 u118 118),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R Z7518 u118 118),(R u65 Z117 65)⟩,⟨Z1098,Z4899,Z1098,Z1098⟩,⟨Z1837,Z6026,Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z6863,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3708,Z7659,(R u87 Z340 87)⟩,⟨(R Z1224 u23 23),(R Z5094 u78 78),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2028,Z6316,Z2028,Z2028⟩,⟨(R u87 Z2833 87),(R Z6974 u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z507 u78 78),Z3898,(R Z7792 u118 118),(R Z507 u78 78)⟩,⟨(R u92 Z1390 92),Z5220,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2213 43),Z6532,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2976 124),Z7193,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4512,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5700 u112 112),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 Z2337 45),Z6747,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3210 u118 118),Z7414,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u32 Z3274 32),Z7439,(R u1 Z8 1)⟩,⟨Z928,Z4734,Z928,Z928⟩,⟨(R u87 Z1618 87),(R Z5810 u112 112),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2497 49),Z6792,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z178,Z3555,(R Z7562 u118 118),Z178⟩,⟨Z1126,(R Z4961 u112 112),Z1126,Z1126⟩,⟨Z1880,(R (R Z6088 u70 70) u118 118),Z1880,Z1880⟩,⟨(R u49 Z2688 49),(R Z6893 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z366,Z3769,(R Z7683 u118 118),Z366⟩,⟨Z1306,(R Z5132 u78 78),Z1306,Z1306⟩,⟨Z2061,Z6378,Z2061,Z2061⟩,⟨Z2858,(R (R Z7012 u70 70) u118 118),Z2858,Z2858⟩⟩,⟨⟨(R Z589 u28 28),(R Z4104 u112 112),Z7834,(R Z589 u28 28)⟩,⟨Z1493,(R (R Z5347 u84 84) u112 112),Z1493,Z1493⟩,⟨(R u107 Z2240 107),Z6624,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3044 107),(R Z7234 u118 118),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,Z7467,(R u65 Z30 65)⟩,⟨(R u87 Z980 87),(R Z4767 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5862,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),Z6812,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,(R Z7601 u118 118),(R u65 Z237 65)⟩,⟨(R u87 Z1183 87),(R (R Z5057 u78 78) u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1943,Z6162,Z1943,Z1943⟩,⟨Z2750,(R Z6937 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z404 u80 80),Z3821,Z7717,(R Z404 u80 80)⟩,⟨(R u92 Z1335 92),(R Z5161 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2088,(R Z6434 u118 118),Z2088,Z2088⟩,⟨Z2886,Z7073,Z2886,Z2886⟩⟩,⟨⟨(R u109 Z663 109),(R Z4164 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1519,(R Z5449 u112 112),Z1519,Z1519⟩,⟨(R u45 Z2309 45),Z6678,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3134 109),Z7271,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3390,Z7488,(R u65 Z64 65)⟩,⟨(R Z1065 u23 23),Z4868,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1780,Z5986,Z1780,Z1780⟩,⟨(R u113 Z2552 113),Z6848,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3654,Z7635,(R Z321 u23 23)⟩,⟨(R u87 Z1200 87),(R (R Z5077 u78 78) u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R (R Z1992 u70 70) u118 118),Z6222,(R (R Z1992 u70 70) u118 118),(R (R Z1992 u70 70) u118 118)⟩,⟨Z2818,(R Z6960 u70 70),Z2818,Z2818⟩⟩,⟨⟨Z478,Z3874,Z7779,Z478⟩,⟨Z1352,(R Z5182 u78 78),Z1352,Z1352⟩,⟨Z2175,Z6486,Z2175,Z2175⟩,⟨Z2953,Z7144,Z2953,Z2953⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R (R Z4294 u84 84) u112 112),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨Z1536,(R Z5603 u112 112),Z1536,Z1536⟩,⟨(R u109 Z2325 109),(R Z6722 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3182,Z7399,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,Z7533,(R u65 Z128 65)⟩,⟨Z1102,(R Z4906 u78 78),Z1102,Z1102⟩,⟨Z1856,(R Z6046 u70 70),Z1856,Z1856⟩,⟨Z2626,Z6869,Z2626,Z2626⟩⟩,⟨⟨Z344,Z3715,Z7665,Z344⟩,⟨Z1243,(R Z5100 u78 78),Z1243,Z1243⟩,⟨Z2043,Z6326,Z2043,Z2043⟩,⟨Z2842,(R (R Z6978 u70 70) u118 118),Z2842,Z2842⟩⟩,⟨⟨(R Z511 u78 78),(R Z3980 u78 78),Z7796,(R Z511 u78 78)⟩,⟨Z1412,Z5257,Z1412,Z1412⟩,⟨(R u43 Z2223 43),Z6576,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2986 124),(R Z7198 u118 118),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4596,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u32 Z1576 32),Z5731,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 Z2361 109),Z6757,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3234,(R Z7419 u118 118),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u32 Z3284 32),Z7453,(R u1 Z18 1)⟩,⟨(R Z932 u84 84),(R (R Z4752 u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u32 Z1629 32),(R Z5823 u112 112),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2506 113),Z6797,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3563,Z7569,(R Z188 u84 84)⟩,⟨(R (R Z1144 u70 70) u118 118),(R Z5007 u112 112),(R (R Z1144 u70 70) u118 118),(R (R Z1144 u70 70) u118 118)⟩,⟨Z1886,Z6102,Z1886,Z1886⟩,⟨(R u113 Z2719 113),(R Z6898 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3793,Z7697,(R u16 Z370 16)⟩,⟨Z1314,(R Z5137 u78 78),Z1314,Z1314⟩,⟨Z2065,Z6390,Z2065,Z2065⟩,⟨Z2864,(R (R Z7023 u70 70) u118 118),Z2864,Z2864⟩⟩,⟨⟨(R u92 Z605 92),(R Z4122 u78 78),(R Z7838 u118 118),(R u92 Z605 92)⟩,⟨Z1498,(R Z5391 u84 84),Z1498,Z1498⟩,⟨(R u43 Z2246 43),Z6634,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3089 124),Z7240,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨Z35,Z3351,Z7474,Z35⟩,⟨Z992,(R Z4779 u112 112),Z992,Z992⟩,⟨Z1754,Z5871,Z1754,Z1754⟩,⟨(R u49 Z2523 49),Z6821,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z261,Z3617,(R Z7614 u118 118),Z261⟩,⟨(R u87 Z1187 87),(R Z5062 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1956,Z6182,Z1956,Z1956⟩,⟨Z2757,(R Z6941 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z434 65),Z3826,Z7725,(R u65 Z434 65)⟩,⟨Z1340,(R Z5166 u78 78),Z1340,Z1340⟩,⟨(R Z2097 u112 112),Z6446,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z2890 u118 118),Z7086,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4170 u78 78) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u32 Z1523 32),Z5473,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u109 Z2313 109),(R Z6694 u118 118),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3143 109),(R Z7279 u118 118),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3418,Z7496,(R u65 Z71 65)⟩,⟨(R u87 Z1071 87),Z4879,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u43 Z1789 43),Z6002,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,(R Z6852 u118 118),Z2575,Z2575⟩⟩,⟨⟨Z328,Z3675,Z7641,Z328⟩,⟨Z1214,(R (R Z5082 u78 78) u84 84),Z1214,Z1214⟩,⟨Z1996,Z6294,Z1996,Z1996⟩,⟨(R u87 Z2822 87),(R Z6965 u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z485,Z3878,(R Z7783 u118 118),Z485⟩,⟨Z1371,(R Z5188 u78 78),Z1371,Z1371⟩,⟨Z2196,Z6502,Z2196,Z2196⟩,⟨Z2965,(R Z7163 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R Z4352 u112 112),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1552,(R Z5643 u112 112),Z1552,Z1552⟩,⟨Z2329,(R Z6726 u70 70),Z2329,Z2329⟩,⟨Z3197,Z7405,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z158,Z3505,Z7537,Z158⟩,⟨Z1106,(R Z4912 u78 78),Z1106,Z1106⟩,⟨Z1862,(R Z6054 u70 70),Z1862,Z1862⟩,⟨(R Z2650 u60 60),Z6873,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z353,Z3722,(R Z7669 u118 118),Z353⟩,⟨Z1266,(R Z5118 u78 78),Z1266,Z1266⟩,⟨Z2048,(R Z6336 u118 118),Z2048,Z2048⟩,⟨Z2846,(R Z6984 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z531 43),(R Z4029 u112 112),Z7810,(R u43 Z531 43)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5281,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u107 Z2227 107),(R Z6586 u118 118),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2991,Z7208,Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4656 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1584,(R Z5743 u112 112),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6779,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3241,Z7423,Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3301 124),(R Z7457 u118 118),(R u65 Z22 65)⟩,⟨Z944,(R Z4757 u78 78),Z944,Z944⟩,⟨(R u32 (R u16 Z1641 16) 32),Z5833,(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u113 Z2510 113),Z6801,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3572,Z7576,(R Z193 u84 84)⟩,⟨(R u87 Z1175 87),Z5030,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1890,Z6124,Z1890,Z1890⟩,⟨(R Z2731 u118 118),(R Z6905 u70 70),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z385,Z3800,Z7703,Z385⟩,⟨Z1324,(R Z5142 u78 78),Z1324,Z1324⟩,⟨Z2069,Z6406,Z2069,Z2069⟩,⟨Z2872,(R Z7028 u70 70),Z2872,Z2872⟩⟩,⟨⟨(R Z613 u80 80),(R Z4140 u78 78),(R Z7844 u118 118),(R Z613 u80 80)⟩,⟨Z1503,(R (R Z5408 u84 84) u112 112),Z1503,Z1503⟩,⟨(R u107 Z2270 107),Z6650,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7246,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,(R Z7479 u118 118),(R u1 Z39 1)⟩,⟨Z999,Z4805,Z999,Z999⟩,⟨Z1769,Z5958,Z1769,Z1769⟩,⟨(R u49 Z2527 49),Z6827,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z268,Z3632,Z7624,Z268⟩,⟨(R u87 Z1191 87),(R Z5067 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1965,Z6198,Z1965,Z1965⟩,⟨Z2795,(R Z6945 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z449 65),Z3831,Z7769,(R u65 Z449 65)⟩,⟨(R u92 Z1344 92),(R Z5171 u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2102,Z6458,Z2102,Z2102⟩,⟨(R u113 Z2921 113),Z7110,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z724,(R Z4176 u78 78),Z724,Z724⟩,⟨Z1528,Z5495,Z1528,Z1528⟩,⟨(R u109 Z2317 109),Z6708,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3151 109),Z7284,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,Z7510,(R u1 Z91 1)⟩,⟨Z1093,(R Z4889 u112 112),Z1093,Z1093⟩,⟨(R u107 Z1819 107),Z6012,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),Z6857,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z333,Z3686,Z7655,Z333⟩,⟨(R u32 Z1218 32),(R (R Z5087 u78 78) u84 84),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2020,Z6302,Z2020,Z2020⟩,⟨(R u87 Z2829 87),(R Z6969 u70 70),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z500,Z3883,Z7788,Z500⟩,⟨(R Z1385 u28 28),(R Z5197 u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2204,(R Z6518 u118 118),Z2204,Z2204⟩,⟨Z2971,(R Z7169 u118 118),Z2971,Z2971⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(R Z4494 u112 112),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R Z1567 u96 96),Z5662,(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u45 Z2333 45),Z6739,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3206 u118 118),Z7409,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z163,Z3521,(R Z7542 u118 118),Z163⟩,⟨Z1110,(R (R Z4916 u78 78) u112 112),Z1110,Z1110⟩,⟨Z1869,(R Z6066 u70 70),Z1869,Z1869⟩,⟨Z2660,Z6877,Z2660,Z2660⟩⟩,⟨⟨Z357,Z3758,Z7675,Z357⟩,⟨Z1278,(R (R Z5122 u78 78) u112 112),Z1278,Z1278⟩,⟨Z2052,Z6348,Z2052,Z2052⟩,⟨Z2850,(R Z7002 u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z547 107),(R Z4050 u78 78),(R Z7819 u118 118),(R u107 Z547 107)⟩,⟨Z1468,(R Z5298 u112 112),Z1468,Z1468⟩,⟨(R u107 Z2232 107),Z6596,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3016 43),Z7218,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z897,(R Z4695 u112 112),Z897,Z897⟩,⟨Z1610,Z5790,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6784,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3261,Z7428,Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u32 Z3268 32),Z7435,(R u1 Z4 1)⟩,⟨Z908,(R Z4708 u112 112),Z908,Z908⟩,⟨(R u87 Z1615 87),Z5798,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2492 49),(R Z6789 u118 118),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z172,Z3546,Z7558,Z172⟩,⟨Z1115,(R Z4932 u112 112),Z1115,Z1115⟩,⟨Z1877,(R Z6078 u70 70),Z1877,Z1877⟩,⟨(R Z2677 u84 84),(R Z6888 u70 70),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z363,Z3763,Z7680,Z363⟩,⟨Z1302,(R Z5129 u78 78),Z1302,Z1302⟩,⟨Z2058,Z6370,Z2058,Z2058⟩,⟨Z2855,(R Z7007 u70 70),Z2855,Z2855⟩⟩,⟨⟨(R u107 Z558 107),(R Z4101 u112 112),(R Z7829 u118 118),(R u107 Z558 107)⟩,⟨Z1488,Z5309,Z1488,Z1488⟩,⟨(R u107 Z2237 107),(R Z6614 u118 118),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7230,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3321,Z7463,(R u65 Z27 65)⟩,⟨Z960,(R (R Z4763 u78 78) u112 112),Z960,Z960⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5853 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),Z6806,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3593,Z7598,(R u1 Z206 1)⟩,⟨(R u87 Z1180 87),(R Z5047 u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 Z1930 109),Z6142,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2747,(R Z6933 u70 70),Z2747,Z2747⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3817,Z7711,(R (R Z401 u70 70) u80 80)⟩,⟨(R Z1330 u28 28),(R Z5157 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2082,Z6422,Z2082,Z2082⟩,⟨Z2883,(R (R Z7033 u70 70) u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u109 Z657 109),(R Z4156 u78 78),(R Z7851 u118 118),(R u109 Z657 109)⟩,⟨Z1516,(R Z5417 u84 84),Z1516,Z1516⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6670,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u45 Z3108 45),Z7264,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,(R Z7484 u118 118),(R u1 Z44 1)⟩,⟨Z1042,(R Z4844 u112 112),Z1042,Z1042⟩,⟨Z1775,Z5976,Z1775,Z1775⟩,⟨(R u49 Z2532 49),(R Z6835 u118 118),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z273,Z3641,Z7631,Z273⟩,⟨(R u87 Z1197 87),(R (R Z5073 u78 78) u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1980,Z6210,Z1980,Z1980⟩,⟨Z2815,(R Z6954 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z474,Z3861,Z7776,Z474⟩,⟨(R u92 Z1349 92),(R (R Z5178 u78 78) u112 112),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6476,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,Z7139,Z2942,Z2942⟩⟩,⟨⟨(R Z775 u80 80),(R Z4188 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 Z1533 32),Z5508,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u109 Z2322 109),(R Z6717 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3173,Z7291,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,Z7521,(R u65 Z118 65)⟩,⟨Z1099,Z4900,Z1099,Z1099⟩,⟨Z1849,(R Z6034 u70 70),Z1849,Z1849⟩,⟨(R u113 Z2614 113),Z6864,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z3710,Z7662,Z341⟩,⟨(R u87 Z1230 87),(R Z5096 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2029,Z6318,Z2029,Z2029⟩,⟨Z2834,(R Z6975 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R Z508 u78 78),Z3976,(R Z7793 u118 118),(R Z508 u78 78)⟩,⟨(R u92 Z1391 92),(R Z5242 u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2214 43),Z6570,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2983 124),Z7194,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 Z799 16),(R Z4534 u112 112),(R u16 Z799 16),(R u16 Z799 16)⟩,⟨Z1572,(R Z5701 u112 112),Z1572,Z1572⟩,⟨(R u45 Z2338 45),Z6749,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3211,Z7415,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3278,(R Z7440 u118 118),(R u1 Z9 1)⟩,⟨Z929,(R Z4746 u112 112),Z929,Z929⟩,⟨(R Z1621 u96 96),Z5816,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2499 49),Z6793,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z180,Z3557,(R Z7563 u118 118),Z180⟩,⟨Z1132,Z4962,Z1132,Z1132⟩,⟨Z1882,(R Z6094 u70 70),Z1882,Z1882⟩,⟨(R u49 Z2693 49),(R Z6895 u70 70),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3771,(R Z7684 u118 118),(R u16 Z367 16)⟩,⟨Z1307,(R (R Z5133 u78 78) u112 112),Z1307,Z1307⟩,⟨Z2062,Z6382,Z2062,Z2062⟩,⟨Z2859,(R Z7015 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z593,Z4108,Z7835,Z593⟩,⟨Z1494,(R (R Z5358 u84 84) u112 112),Z1494,Z1494⟩,⟨(R u107 Z2241 107),Z6626,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7236,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,Z7468,(R u65 Z31 65)⟩,⟨(R u87 Z981 87),(R Z4768 u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1731,(R Z5864 u112 112),Z1731,Z1731⟩,⟨(R u113 Z2520 113),Z6813,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3614,Z7604,(R u65 Z239 65)⟩,⟨(R u87 Z1184 87),(R Z5058 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1950,Z6168,Z1950,Z1950⟩,⟨Z2754,(R Z6938 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3823,Z7721,(R (R Z405 u70 70) u80 80)⟩,⟨(R u92 Z1336 92),(R Z5163 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2091,(R Z6436 u118 118),Z2091,Z2091⟩,⟨(R Z2887 u118 118),Z7076,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4166 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u32 Z1520 32),Z5456,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u45 Z2310 45),Z6682,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3137 109),Z7273,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3412,Z7489,(R u65 Z65 65)⟩,⟨Z1067,(R Z4871 u112 112),Z1067,Z1067⟩,⟨Z1781,Z5994,Z1781,Z1781⟩,⟨(R u113 Z2556 113),Z6849,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z322,Z3656,Z7637,Z322⟩,⟨Z1201,(R (R Z5079 u78 78) u84 84),Z1201,Z1201⟩,⟨(R (R Z1993 u70 70) u118 118),Z6226,(R (R Z1993 u70 70) u118 118),(R (R Z1993 u70 70) u118 118)⟩,⟨Z2819,(R Z6962 u70 70),Z2819,Z2819⟩⟩,⟨⟨Z480,Z3875,Z7780,Z480⟩,⟨Z1353,(R (R Z5183 u78 78) u112 112),Z1353,Z1353⟩,⟨Z2176,Z6488,Z2176,Z2176⟩,⟨Z2956,Z7146,Z2956,Z2956⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4296 u84 84) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1538,Z5606,Z1538,Z1538⟩,⟨(R u109 Z2326 109),(R Z6723 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3185,Z7400,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,Z7534,(R u65 Z130 65)⟩,⟨Z1103,(R Z4908 u78 78),Z1103,Z1103⟩,⟨Z1858,(R Z6050 u70 70),Z1858,Z1858⟩,⟨Z2628,(R Z6870 u118 118),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z345 87),Z3716,Z7666,(R u87 Z345 87)⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z5101 u78 78),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2044,Z6330,Z2044,Z2044⟩,⟨Z2843,(R Z6979 u70 70),Z2843,Z2843⟩⟩,⟨⟨Z512,Z3984,Z7802,Z512⟩,⟨(R u92 Z1442 92),(R Z5263 u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2224 43),Z6578,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2988 124),Z7200,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4616,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1578 32),(R Z5733 u112 112),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2363 109),Z6758,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3235,Z7420,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3291 124),Z7454,(R u65 Z19 65)⟩,⟨(R Z933 u84 84),(R Z4753 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u32 (R u16 Z1633 16) 32),(R Z5828 u112 112),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u113 Z2507 113),Z6798,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3564,Z7571,(R Z190 u84 84)⟩,⟨(R (R Z1145 u70 70) u118 118),Z5010,(R (R Z1145 u70 70) u118 118),(R (R Z1145 u70 70) u118 118)⟩,⟨Z1887,Z6110,Z1887,Z1887⟩,⟨(R u113 Z2720 113),(R Z6900 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3794,Z7699,(R u16 Z371 16)⟩,⟨Z1315,(R Z5139 u78 78),Z1315,Z1315⟩,⟨Z2066,Z6394,Z2066,Z2066⟩,⟨Z2865,(R Z7024 u70 70),Z2865,Z2865⟩⟩,⟨⟨Z606,(R Z4124 u78 78),(R Z7839 u118 118),Z606⟩,⟨Z1499,(R (R Z5392 u84 84) u112 112),Z1499,Z1499⟩,⟨(R u43 Z2247 43),(R Z6638 u118 118),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7242,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3353,(R Z7475 u118 118),(R u1 Z36 1)⟩,⟨Z993,Z4783,Z993,Z993⟩,⟨Z1755,Z5903,Z1755,Z1755⟩,⟨(R u49 Z2524 49),Z6823,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z262,Z3618,(R Z7619 u118 118),Z262⟩,⟨(R u87 Z1188 87),(R Z5064 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1959,Z6186,Z1959,Z1959⟩,⟨Z2759,(R (R Z6942 u70 70) u118 118),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z437 65),Z3828,(R Z7728 u118 118),(R u65 Z437 65)⟩,⟨Z1341,(R (R Z5167 u78 78) u112 112),Z1341,Z1341⟩,⟨(R Z2099 u112 112),Z6448,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R Z2892 u118 118),Z7089,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4171 u78 78) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1525,Z5482,Z1525,Z1525⟩,⟨(R u109 Z2314 109),(R Z6698 u118 118),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3145 109),Z7281,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3434,(R Z7497 u118 118),(R Z87 u70 70)⟩,⟨(R u87 Z1072 87),Z4882,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u43 Z1804 43),Z6006,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2576 49),Z6853,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3680,Z7642,(R u87 Z329 87)⟩,⟨(R u32 Z1215 32),(R (R (R Z5083 u78 78) u84 84) u112 112),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2006,Z6296,Z2006,Z2006⟩,⟨(R u87 Z2823 87),(R Z6966 u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z489,Z3880,Z7784,Z489⟩,⟨(R Z1381 u28 28),(R Z5189 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2201,Z6504,Z2201,Z2201⟩,⟨Z2966,Z7165,Z2966,Z2966⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R Z4450 u112 112),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z1554,(R Z5645 u112 112),Z1554,Z1554⟩,⟨(R u45 Z2330 45),(R (R Z6727 u70 70) u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3200,Z7406,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z160,Z3506,Z7538,Z160⟩,⟨Z1107,(R Z4913 u78 78),Z1107,Z1107⟩,⟨Z1863,(R Z6056 u70 70),Z1863,Z1863⟩,⟨Z2651,(R Z6874 u118 118),Z2651,Z2651⟩⟩,⟨⟨Z354,Z3735,Z7672,Z354⟩,⟨Z1267,(R Z5119 u78 78),Z1267,Z1267⟩,⟨Z2049,Z6338,Z2049,Z2049⟩,⟨Z2847,(R (R Z6988 u70 70) u118 118),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z532 43),(R Z4030 u112 112),Z7811,(R u43 Z532 43)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R Z5287 u112 112),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u107 Z2228 107),(R Z6588 u118 118),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2997,Z7210,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4674 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1585,(R Z5745 u112 112),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6780,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3246,Z7425,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3314 u96 96) u112 112),Z7458,(R u65 Z23 65)⟩,⟨Z945,(R Z4759 u78 78),Z945,Z945⟩,⟨(R u32 (R u16 Z1645 16) 32),Z5834,(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u113 Z2511 113),(R Z6802 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3574,Z7577,Z194⟩,⟨(R u87 Z1176 87),(R Z5031 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u45 Z1892 45),Z6126,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2736,(R Z6908 u70 70),Z2736,Z2736⟩⟩,⟨⟨Z386,Z3810,Z7704,Z386⟩,⟨Z1325,(R (R Z5143 u78 78) u112 112),Z1325,Z1325⟩,⟨Z2072,Z6414,Z2072,Z2072⟩,⟨Z2873,(R Z7029 u70 70),Z2873,Z2873⟩⟩,⟨⟨Z618,(R Z4142 u78 78),(R Z7845 u118 118),Z618⟩,⟨Z1510,(R (R Z5410 u84 84) u112 112),Z1510,Z1510⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6654,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7247,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,Z7480,(R u1 Z40 1)⟩,⟨Z1001,(R Z4808 u112 112),Z1001,Z1001⟩,⟨Z1770,Z5962,Z1770,Z1770⟩,⟨(R u49 Z2528 49),Z6828,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z269,Z3633,Z7626,Z269⟩,⟨(R u87 Z1192 87),(R (R Z5068 u78 78) u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1966,Z6200,Z1966,Z1966⟩,⟨Z2801,(R Z6946 u70 70),Z2801,Z2801⟩⟩,⟨⟨Z455,Z3842,Z7770,Z455⟩,⟨(R u92 Z1345 92),(R (R Z5173 u78 78) u112 112),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6460,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),Z7112,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4182 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1529,(R Z5499 u112 112),Z1529,Z1529⟩,⟨(R u109 Z2318 109),Z6710,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3153,Z7285,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3469,Z7511,(R u1 Z100 1)⟩,⟨Z1095,(R Z4894 u112 112),Z1095,Z1095⟩,⟨(R u107 Z1827 107),(R Z6014 u118 118),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),Z6858,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3690,(R Z7656 u118 118),(R u87 Z334 87)⟩,⟨(R u32 Z1219 32),(R Z5089 u78 78),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2021,Z6304,Z2021,Z2021⟩,⟨Z2830,(R Z6970 u70 70),Z2830,Z2830⟩⟩,⟨⟨Z501,Z3884,Z7789,Z501⟩,⟨(R u92 Z1387 92),(R (R Z5203 u84 84) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2205,Z6522,Z2205,Z2205⟩,⟨(R Z2972 u60 60),Z7188,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R Z4495 u112 112),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z5688 u112 112),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 Z2334 45),Z6740,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3207,Z7410,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z164,Z3522,Z7544,Z164⟩,⟨Z1111,(R Z4917 u78 78),Z1111,Z1111⟩,⟨Z1870,(R Z6068 u70 70),Z1870,Z1870⟩,⟨(R u124 Z2662 124),(R Z6879 u118 118),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 Z358 16),Z3759,Z7676,(R u16 Z358 16)⟩,⟨Z1279,(R Z5123 u78 78),Z1279,Z1279⟩,⟨Z2053,Z6350,Z2053,Z2053⟩,⟨Z2851,(R Z7003 u70 70),Z2851,Z2851⟩⟩,⟨⟨(R u107 Z548 107),(R Z4052 u78 78),Z7822,(R u107 Z548 107)⟩,⟨Z1471,(R Z5303 u112 112),Z1471,Z1471⟩,⟨(R u107 Z2233 107),Z6598,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3018 43),(R Z7223 u118 118),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z904,(R Z4702 u112 112),Z904,Z904⟩,⟨Z1611,(R Z5791 u112 112),Z1611,Z1611⟩,⟨(R u16 Z2455 16),Z6785,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3262,Z7429,Z3262,Z3262⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3272,Z7436,(R u1 Z5 1)⟩,⟨Z926,Z4732,Z926,Z926⟩,⟨(R u87 Z1616 87),(R Z5807 u112 112),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2493 49),Z6790,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z174,Z3551,Z7559,Z174⟩,⟨Z1122,Z4935,Z1122,Z1122⟩,⟨Z1878,(R Z6082 u70 70),Z1878,Z1878⟩,⟨Z2681,(R Z6889 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z364 16),Z3764,Z7681,(R u16 Z364 16)⟩,⟨Z1304,(R Z5130 u78 78),Z1304,Z1304⟩,⟨Z2059,Z6372,Z2059,Z2059⟩,⟨Z2856,(R Z7008 u70 70),Z2856,Z2856⟩⟩,⟨⟨Z565,(R Z4102 u112 112),Z7832,Z565⟩,⟨Z1489,(R Z5319 u84 84),Z1489,Z1489⟩,⟨(R u107 Z2238 107),(R Z6616 u118 118),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3037 107),Z7231,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3322,(R Z7464 u118 118),(R u65 Z28 65)⟩,⟨(R Z962 u23 23),(R Z4764 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5855 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),Z6809,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3595,Z7599,(R u1 Z213 1)⟩,⟨(R u87 Z1181 87),(R Z5049 u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 Z1931 109),Z6150,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2748,(R Z6934 u70 70),Z2748,Z2748⟩⟩,⟨⟨(R Z402 u70 70),Z3818,Z7713,(R Z402 u70 70)⟩,⟨(R Z1333 u28 28),(R Z5158 u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2085,Z6426,Z2085,Z2085⟩,⟨Z2884,(R Z7035 u70 70),Z2884,Z2884⟩⟩,⟨⟨(R u109 Z659 109),(R Z4158 u78 78),Z7852,(R u109 Z659 109)⟩,⟨Z1517,Z5435,Z1517,Z1517⟩,⟨(R u45 Z2299 45),Z6672,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3115 45),Z7267,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,(R Z7485 u118 118),(R u1 Z45 1)⟩,⟨(R Z1063 u23 23),(R Z4854 u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1778,Z5978,Z1778,Z1778⟩,⟨(R u113 Z2550 113),Z6837,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3652,Z7632,Z300⟩,⟨(R u87 Z1198 87),(R (R Z5075 u78 78) u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z1990 u118 118),Z6214,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2816,(R (R Z6955 u70 70) u118 118),Z2816,Z2816⟩⟩,⟨⟨Z475,Z3866,Z7777,Z475⟩,⟨Z1350,(R Z5179 u78 78),Z1350,Z1350⟩,⟨Z2155,(R Z6478 u118 118),Z2155,Z2155⟩,⟨Z2946,Z7140,Z2946,Z2946⟩⟩,⟨⟨Z776,(R Z4234 u112 112),Z776,Z776⟩,⟨(R u32 Z1534 32),(R Z5593 u112 112),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u109 Z2323 109),(R Z6718 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3176,Z7292,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z7531,(R u65 Z126 65)⟩,⟨Z1100,(R Z4904 u78 78),Z1100,Z1100⟩,⟨Z1850,(R Z6042 u70 70),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R Z6865 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3712,(R Z7663 u118 118),(R u87 Z342 87)⟩,⟨(R u87 Z1231 87),(R (R Z5097 u78 78) u112 112),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2032,Z6320,Z2032,Z2032⟩,⟨Z2840,(R Z6976 u70 70),Z2840,Z2840⟩⟩,⟨⟨Z509,(R Z3978 u78 78),Z7794,Z509⟩,⟨(R u92 Z1394 92),Z5247,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2218 43),Z6572,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z2984 124),Z7196,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4536 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1573 32),Z5723,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 Z2339 45),Z6753,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3220,Z7417,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u32 Z3279 32),Z7442,(R u1 Z12 1)⟩,⟨(R Z930 u84 84),Z4747,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u32 Z1627 32),(R Z5818 u112 112),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u49 Z2500 49),Z6794,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z182,Z3559,Z7566,Z182⟩,⟨(R Z1142 u70 70),(R Z4986 u112 112),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1884,(R Z6098 u70 70),Z1884,Z1884⟩,⟨(R u49 Z2694 49),(R Z6896 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3773,Z7686,(R u16 Z368 16)⟩,⟨Z1312,(R Z5134 u78 78),Z1312,Z1312⟩,⟨Z2063,Z6384,Z2063,Z2063⟩,⟨Z2860,(R (R Z7018 u70 70) u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u92 Z594 92),Z4116,Z7836,(R u92 Z594 92)⟩,⟨Z1495,(R (R Z5368 u84 84) u112 112),Z1495,Z1495⟩,⟨(R u43 Z2243 43),Z6628,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7237,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3328,Z7469,(R u65 Z32 65)⟩,⟨(R Z986 u84 84),Z4772,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1742,(R Z5865 u112 112),Z1742,Z1742⟩,⟨(R u113 Z2521 113),(R Z6814 u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3615,(R Z7608 u118 118),(R Z244 u70 70)⟩,⟨(R u87 Z1185 87),(R Z5060 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1953,Z6174,Z1953,Z1953⟩,⟨Z2755,(R Z6939 u70 70),Z2755,Z2755⟩⟩,⟨⟨Z406,Z3824,(R Z7723 u118 118),Z406⟩,⟨(R u92 Z1337 92),(R Z5164 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2094,Z6438,Z2094,Z2094⟩,⟨(R Z2888 u118 118),Z7077,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4168 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u32 Z1521 32),(R Z5459 u112 112),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u45 Z2311 45),Z6686,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3139 109),(R Z7274 u118 118),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3415,Z7492,(R u65 Z69 65)⟩,⟨(R Z1068 u23 23),Z4872,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1782,Z5998,Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z6850,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3671,Z7638,(R Z323 u23 23)⟩,⟨(R u32 Z1212 32),(R (R Z5080 u78 78) u84 84),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z1994 u70 70) u118 118),Z6230,(R (R Z1994 u70 70) u118 118),(R (R Z1994 u70 70) u118 118)⟩,⟨(R u87 Z2820 87),(R Z6963 u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z483,Z3876,Z7781,Z483⟩,⟨Z1358,(R (R Z5185 u78 78) u112 112),Z1358,Z1358⟩,⟨Z2177,Z6492,Z2177,Z2177⟩,⟨Z2963,(R Z7159 u118 118),Z2963,Z2963⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R Z4350 u112 112),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1544,Z5626,Z1544,Z1544⟩,⟨(R u109 Z2327 109),(R Z6724 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3188,Z7402,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z139,Z3501,(R Z7535 u118 118),Z139⟩,⟨Z1104,(R Z4909 u78 78),Z1104,Z1104⟩,⟨Z1859,(R Z6052 u70 70),Z1859,Z1859⟩,⟨Z2647,Z6871,Z2647,Z2647⟩⟩,⟨⟨(R u87 Z346 87),Z3719,Z7667,(R u87 Z346 87)⟩,⟨Z1254,(R Z5115 u78 78),Z1254,Z1254⟩,⟨Z2046,Z6332,Z2046,Z2046⟩,⟨Z2844,(R Z6980 u70 70),Z2844,Z2844⟩⟩,⟨⟨(R u43 Z522 43),(R Z3986 u84 84),(R Z7808 u118 118),(R u43 Z522 43)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5267,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u43 Z2225 43),Z6582,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2989,Z7201,Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4624,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1579 32),(R Z5738 u112 112),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6760 u118 118),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3236,Z7421,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3292,Z7455,(R u65 Z20 65)⟩,⟨Z934,(R Z4755 u78 78),Z934,Z934⟩,⟨(R u32 (R u16 Z1635 16) 32),(R Z5830 u112 112),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u113 Z2508 113),Z6799,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3566,Z7573,(R Z191 u84 84)⟩,⟨(R (R Z1146 u70 70) u118 118),Z5023,(R (R Z1146 u70 70) u118 118),(R (R Z1146 u70 70) u118 118)⟩,⟨Z1888,Z6114,Z1888,Z1888⟩,⟨(R u113 Z2725 113),(R Z6902 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z372,Z3795,Z7700,Z372⟩,⟨Z1316,(R Z5140 u78 78),Z1316,Z1316⟩,⟨Z2067,Z6402,Z2067,Z2067⟩,⟨Z2866,(R Z7026 u70 70),Z2866,Z2866⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4128 u78 78) u84 84),Z7842,(R u92 Z607 92)⟩,⟨Z1500,(R Z5393 u84 84),Z1500,Z1500⟩,⟨(R u43 Z2249 43),Z6642,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7243,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,Z7477,(R u1 Z37 1)⟩,⟨Z995,(R Z4792 u84 84),Z995,Z995⟩,⟨Z1756,(R Z5954 u70 70),Z1756,Z1756⟩,⟨(R u49 Z2525 49),Z6824,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z263,Z3619,Z7622,Z263⟩,⟨(R u87 Z1189 87),(R Z5065 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1962,Z6188,Z1962,Z1962⟩,⟨Z2760,(R Z6943 u70 70),Z2760,Z2760⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R Z7729 u118 118),(R u65 Z440 65)⟩,⟨Z1342,(R Z5168 u78 78),Z1342,Z1342⟩,⟨(R Z2100 u112 112),Z6450,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2893,Z7101,Z2893,Z2893⟩⟩,⟨⟨Z688,(R (R Z4172 u78 78) u112 112),Z688,Z688⟩,⟨Z1526,Z5484,Z1526,Z1526⟩,⟨(R u109 Z2315 109),Z6702,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3147 109),Z7282,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z88,Z3452,Z7503,Z88⟩,⟨Z1076,(R Z4884 u112 112),Z1076,Z1076⟩,⟨(R u107 Z1815 107),Z6008,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),Z6854,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z331,Z3682,Z7653,Z331⟩,⟨(R u32 Z1216 32),(R (R Z5084 u78 78) u84 84),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2017,Z6298,Z2017,Z2017⟩,⟨Z2827,(R (R Z6967 u70 70) u118 118),Z2827,Z2827⟩⟩,⟨⟨Z495,Z3881,Z7786,Z495⟩,⟨(R Z1382 u28 28),(R Z5192 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2202,Z6506,Z2202,Z2202⟩,⟨(R Z2968 u60 60),Z7166,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R Z4451 u112 112),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1563,(R Z5646 u112 112),Z1563,Z1563⟩,⟨(R u45 Z2331 45),(R Z6730 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3203,(R Z7407 u118 118),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z161,Z3517,Z7539,Z161⟩,⟨Z1108,(R Z4914 u78 78),Z1108,Z1108⟩,⟨Z1864,(R Z6058 u70 70),Z1864,Z1864⟩,⟨(R Z2652 u60 60),Z6875,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u16 Z355 16),Z3739,Z7673,(R u16 Z355 16)⟩,⟨Z1275,(R Z5120 u78 78),Z1275,Z1275⟩,⟨Z2050,Z6342,Z2050,Z2050⟩,⟨Z2848,(R Z6991 u70 70),Z2848,Z2848⟩⟩,⟨⟨(R u107 Z542 107),(R Z4031 u112 112),(R Z7814 u118 118),(R u107 Z542 107)⟩,⟨Z1466,Z5288,Z1466,Z1466⟩,⟨(R u107 Z2229 107),Z6590,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,(R Z7211 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z883,(R Z4675 u112 112),Z883,Z883⟩,⟨Z1588,(R Z5746 u112 112),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6781,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3258,Z7426,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,Z7459,(R u65 Z24 65)⟩,⟨(R Z957 u23 23),(R Z4760 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u32 (R Z1647 u28 28) 32),Z5837,(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨(R u113 Z2512 113),Z6803,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,(R Z7584 u118 118),(R u1 Z195 1)⟩,⟨(R u87 Z1177 87),Z5032,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 Z1918 109),Z6134,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2738,(R (R Z6913 u70 70) u118 118),Z2738,Z2738⟩⟩,⟨⟨Z389,Z3811,Z7707,Z389⟩,⟨Z1326,(R Z5144 u78 78),Z1326,Z1326⟩,⟨Z2076,Z6416,Z2076,Z2076⟩,⟨Z2874,(R Z7030 u70 70),Z2874,Z2874⟩⟩,⟨⟨(R u45 Z628 45),(R Z4144 u78 78),Z7848,(R u45 Z628 45)⟩,⟨Z1513,(R (R Z5411 u84 84) u112 112),Z1513,Z1513⟩,⟨(R u107 Z2272 107),(R Z6658 u118 118),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7260,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,Z7481,(R u1 Z41 1)⟩,⟨Z1002,(R Z4833 u112 112),Z1002,Z1002⟩,⟨Z1771,Z5970,Z1771,Z1771⟩,⟨(R u49 Z2529 49),Z6830,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3635,(R Z7627 u118 118),Z270⟩,⟨(R u87 Z1193 87),(R Z5069 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1967,Z6202,Z1967,Z1967⟩,⟨Z2804,(R Z6947 u70 70),Z2804,Z2804⟩⟩,⟨⟨Z459,Z3847,Z7771,Z459⟩,⟨(R u92 Z1346 92),(R Z5174 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6462,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),Z7117,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4183 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u32 Z1530 32),(R Z5501 u112 112),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u109 Z2319 109),Z6712,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,Z7286,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,Z7514,(R u65 Z115 65)⟩,⟨Z1096,(R Z4896 u112 112),Z1096,Z1096⟩,⟨(R u107 Z1828 107),Z6018,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),(R Z6859 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z335,Z3691,Z7657,Z335⟩,⟨Z1220,(R Z5090 u78 78),Z1220,Z1220⟩,⟨Z2022,Z6306,Z2022,Z2022⟩,⟨(R u87 Z2831 87),(R Z6971 u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z505,Z3885,Z7790,Z505⟩,⟨(R u92 Z1388 92),Z5214,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2206,Z6526,Z2206,Z2206⟩,⟨(R u124 Z2973 124),Z7190,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R Z4496 u112 112),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5693 u112 112),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u45 Z2335 45),Z6742,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3208 u118 118),Z7411,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z165,Z3524,Z7545,Z165⟩,⟨Z1112,(R Z4919 u78 78),Z1112,Z1112⟩,⟨Z1873,(R Z6070 u70 70),Z1873,Z1873⟩,⟨(R u124 Z2665 124),(R Z6880 u118 118),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z359,Z3760,Z7677,Z359⟩,⟨Z1286,(R Z5125 u78 78),Z1286,Z1286⟩,⟨Z2054,Z6356,Z2054,Z2054⟩,⟨Z2852,(R Z7004 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z551 107),Z4076,(R Z7823 u118 118),(R u107 Z551 107)⟩,⟨Z1472,(R Z5305 u112 112),Z1472,Z1472⟩,⟨(R u107 Z2234 107),Z6600,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7226,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z905,(R Z4704 u112 112),Z905,Z905⟩,⟨(R u87 Z1612 87),Z5792,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2456,Z6786,Z2456,Z2456⟩,⟨Z3263,(R Z7430 u118 118),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u32 Z3273 32),Z7438,(R u1 Z7 1)⟩,⟨Z927,(R Z4733 u78 78),Z927,Z927⟩,⟨Z1617,(R Z5809 u112 112),Z1617,Z1617⟩,⟨(R u49 Z2495 49),Z6791,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z176,Z3553,Z7560,Z176⟩,⟨Z1123,(R (R Z4947 u84 84) u112 112),Z1123,Z1123⟩,⟨Z1879,(R (R Z6086 u70 70) u118 118),Z1879,Z1879⟩,⟨(R u49 Z2682 49),(R Z6892 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z365,Z3765,(R Z7682 u118 118),Z365⟩,⟨Z1305,(R Z5131 u78 78),Z1305,Z1305⟩,⟨Z2060,Z6374,Z2060,Z2060⟩,⟨Z2857,(R Z7010 u70 70),Z2857,Z2857⟩⟩,⟨⟨(R u16 Z576 16),(R Z4103 u112 112),(R Z7833 u118 118),(R u16 Z576 16)⟩,⟨Z1490,(R (R Z5322 u84 84) u112 112),Z1490,Z1490⟩,⟨(R u107 Z2239 107),Z6622,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3042 107),Z7232,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3323,Z7466,(R u65 Z29 65)⟩,⟨(R u87 Z979 87),(R Z4766 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5856 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),Z6811,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3601,Z7600,(R u65 Z232 65)⟩,⟨(R u87 Z1182 87),(R Z5050 u112 112),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1939,Z6158,Z1939,Z1939⟩,⟨Z2749,(R Z6935 u70 70),Z2749,Z2749⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3820,(R Z7714 u118 118),(R (R Z403 u70 70) u80 80)⟩,⟨(R u92 Z1334 92),(R (R Z5160 u78 78) u112 112),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2087,Z6430,Z2087,Z2087⟩,⟨Z2885,(R Z7036 u70 70),Z2885,Z2885⟩⟩,⟨⟨(R u109 Z660 109),(R Z4160 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1518,(R Z5438 u112 112),Z1518,Z1518⟩,⟨(R u45 Z2301 45),(R Z6674 u118 118),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3121 45),Z7270,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3388,Z7487,(R u65 Z63 65)⟩,⟨(R Z1064 u23 23),Z4858,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1779,Z5982,Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z6838,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z309,Z3653,Z7634,Z309⟩,⟨(R u87 Z1199 87),(R (R Z5076 u78 78) u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z1991 u70 70),(R Z6218 u118 118),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u87 Z2817 87),(R Z6959 u70 70),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z477,Z3868,(R Z7778 u118 118),Z477⟩,⟨Z1351,(R Z5181 u78 78),Z1351,Z1351⟩,⟨Z2171,(R Z6480 u118 118),Z2171,Z2171⟩,⟨Z2952,(R Z7141 u118 118),Z2952,Z2952⟩⟩,⟨⟨(R u16 Z778 16),(R Z4236 u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u32 Z1535 32),Z5600,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u109 Z2324 109),(R Z6719 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3181,Z7398,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,Z7532,(R u65 Z127 65)⟩,⟨Z1101,(R (R Z4905 u78 78) u84 84),Z1101,Z1101⟩,⟨Z1853,(R Z6044 u70 70),Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6868,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3713,Z7664,(R u87 Z343 87)⟩,⟨(R u87 Z1237 87),(R Z5098 u78 78),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2041,Z6322,Z2041,Z2041⟩,⟨Z2841,(R Z6977 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R Z510 u78 78),(R Z3979 u78 78),Z7795,(R Z510 u78 78)⟩,⟨Z1401,(R Z5253 u112 112),Z1401,Z1401⟩,⟨(R u43 Z2222 43),Z6574,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2985 124),Z7197,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4592,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1575 32),(R Z5727 u112 112),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2360 109),Z6755,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3232,Z7418,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u32 Z3280 32),Z7443,(R u1 Z16 1)⟩,⟨(R Z931 u84 84),(R Z4751 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u32 (R u16 Z1628 16) 32),Z5819,(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u49 Z2505 49),Z6795,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,Z3560,Z7567,Z185⟩,⟨(R Z1143 u118 118),(R Z4997 u112 112),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1885,(R Z6100 u70 70),Z1885,Z1885⟩,⟨(R u113 Z2718 113),(R (R Z6897 u70 70) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z369,Z3774,Z7687,Z369⟩,⟨Z1313,(R Z5136 u78 78),Z1313,Z1313⟩,⟨Z2064,(R Z6386 u118 118),Z2064,Z2064⟩,⟨Z2862,(R Z7021 u70 70),Z2862,Z2862⟩⟩,⟨⟨(R u92 Z599 92),Z4120,(R Z7837 u118 118),(R u92 Z599 92)⟩,⟨Z1497,(R Z5384 u84 84),Z1497,Z1497⟩,⟨(R u43 Z2244 43),Z6630,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7239,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3337,(R Z7470 u118 118),(R u65 Z34 65)⟩,⟨Z990,Z4773,Z990,Z990⟩,⟨Z1745,(R Z5868 u112 112),Z1745,Z1745⟩,⟨Z2522,Z6820,Z2522,Z2522⟩⟩,⟨⟨Z251,Z3616,Z7611,Z251⟩,⟨(R u87 Z1186 87),(R Z5061 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1955,Z6178,Z1955,Z1955⟩,⟨Z2756,(R Z6940 u70 70),Z2756,Z2756⟩⟩,⟨⟨(R u1 Z414 1),Z3825,Z7724,(R u1 Z414 1)⟩,⟨Z1338,(R Z5165 u78 78),Z1338,Z1338⟩,⟨(R Z2096 u112 112),Z6442,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2889 u118 118),(R Z7078 u118 118),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4169 u78 78) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u32 Z1522 32),Z5462,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u45 Z2312 45),(R Z6690 u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3141 109),Z7277,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,Z7493,(R u65 Z70 65)⟩,⟨(R u87 Z1070 87),(R Z4878 u112 112),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1784,Z6000,Z1784,Z1784⟩,⟨(R u113 Z2558 113),Z6851,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3672,(R Z7639 u118 118),(R Z324 u23 23)⟩,⟨Z1213,(R (R Z5081 u78 78) u84 84),Z1213,Z1213⟩,⟨(R (R Z1995 u70 70) u118 118),Z6232,(R (R Z1995 u70 70) u118 118),(R (R Z1995 u70 70) u118 118)⟩,⟨Z2821,(R Z6964 u70 70),Z2821,Z2821⟩⟩,⟨⟨Z484,Z3877,Z7782,Z484⟩,⟨Z1360,(R (R Z5186 u78 78) u112 112),Z1360,Z1360⟩,⟨Z2178,Z6498,Z2178,Z2178⟩,⟨Z2964,Z7160,Z2964,Z2964⟩⟩,⟨⟨(R u16 Z784 16),(R Z4351 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1550,(R Z5638 u112 112),Z1550,Z1550⟩,⟨(R u109 Z2328 109),(R Z6725 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3196,Z7403,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z141,Z3503,Z7536,Z141⟩,⟨Z1105,(R Z4910 u78 78),Z1105,Z1105⟩,⟨Z1860,(R Z6053 u70 70),Z1860,Z1860⟩,⟨(R Z2649 u60 60),Z6872,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z348,Z3721,Z7668,Z348⟩,⟨Z1255,(R Z5116 u78 78),Z1255,Z1255⟩,⟨Z2047,(R Z6334 u118 118),Z2047,Z2047⟩,⟨Z2845,(R Z6981 u70 70),Z2845,Z2845⟩⟩,⟨⟨(R u43 Z528 43),Z4008,Z7809,(R u43 Z528 43)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5280 u112 112),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u107 Z2226 107),Z6584,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2990,Z7207,Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4632 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1582 32),Z5741,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6762,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3237,Z7422,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3295 124),Z7456,(R u65 Z21 65)⟩,⟨Z936,(R Z4756 u78 78),Z936,Z936⟩,⟨(R u32 (R u16 Z1639 16) 32),(R Z5831 u112 112),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u113 Z2509 113),Z6800,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3569,(R Z7574 u118 118),(R Z192 u84 84)⟩,⟨(R (R Z1147 u70 70) u118 118),(R Z5024 u112 112),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z1889,Z6118,Z1889,Z1889⟩,⟨(R u113 Z2726 113),(R Z6904 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3799,(R Z7701 u118 118),(R u16 Z373 16)⟩,⟨Z1317,(R Z5141 u78 78),Z1317,Z1317⟩,⟨Z2068,Z6404,Z2068,Z2068⟩,⟨Z2871,(R (R Z7027 u70 70) u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u92 Z611 92),(R Z4138 u78 78),(R Z7843 u118 118),(R u92 Z611 92)⟩,⟨Z1501,(R (R Z5403 u84 84) u112 112),Z1501,Z1501⟩,⟨(R u43 Z2251 43),Z6646,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R Z7244 u118 118),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,Z7478,(R u1 Z38 1)⟩,⟨Z996,(R (R Z4794 u84 84) u112 112),Z996,Z996⟩,⟨Z1768,(R Z5956 u70 70),Z1768,Z1768⟩,⟨(R u49 Z2526 49),(R Z6825 u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,Z3620,(R Z7623 u118 118),Z267⟩,⟨(R u87 Z1190 87),(R Z5066 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1964,Z6190,Z1964,Z1964⟩,⟨Z2787,(R Z6944 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z3830,Z7732,(R u65 Z446 65)⟩,⟨Z1343,(R Z5170 u78 78),Z1343,Z1343⟩,⟨(R Z2101 u112 112),Z6452,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u49 Z2902 49),Z7109,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z696,(R Z4174 u78 78),Z696,Z696⟩,⟨Z1527,Z5487,Z1527,Z1527⟩,⟨(R u109 Z2316 109),Z6706,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3150 109),(R Z7283 u118 118),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,Z7507,(R u1 Z89 1)⟩,⟨(R u87 Z1082 87),Z4885,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1818 107),Z6010,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),Z6855,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3684,Z7654,(R u87 Z332 87)⟩,⟨Z1217,(R (R Z5086 u78 78) u84 84),Z1217,Z1217⟩,⟨Z2018,Z6300,Z2018,Z2018⟩,⟨(R u87 Z2828 87),(R Z6968 u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z499,Z3882,(R Z7787 u118 118),Z499⟩,⟨(R Z1383 u28 28),(R Z5196 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2203,Z6514,Z2203,Z2203⟩,⟨(R Z2970 u60 60),(R Z7168 u118 118),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4452 u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5658 u112 112),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 Z2332 45),Z6736,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3205 u118 118),Z7408,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨Z162,Z3519,Z7541,Z162⟩,⟨Z1109,(R Z4915 u78 78),Z1109,Z1109⟩,⟨Z1866,(R Z6065 u70 70),Z1866,Z1866⟩,⟨(R u124 Z2659 124),Z6876,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z356,Z3756,(R Z7674 u118 118),Z356⟩,⟨Z1276,(R Z5121 u78 78),Z1276,Z1276⟩,⟨Z2051,Z6346,Z2051,Z2051⟩,⟨Z2849,(R Z7001 u70 70),Z2849,Z2849⟩⟩,⟨⟨(R u107 Z545 107),(R Z4032 u112 112),Z7817,(R u107 Z545 107)⟩,⟨Z1467,(R Z5293 u112 112),Z1467,Z1467⟩,⟨(R u107 Z2230 107),Z6594,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3011 43),Z7215,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z894,(R Z4676 u112 112),Z894,Z894⟩,⟨Z1591,Z5789,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6782,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3260,Z7427,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,Z7460,(R u65 Z25 65)⟩,⟨(R Z958 u23 23),(R Z4761 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1678,(R Z5838 u112 112),Z1678,Z1678⟩,⟨(R u113 Z2513 113),Z6804,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3589,Z7587,(R u1 Z200 1)⟩,⟨(R u87 Z1178 87),(R Z5037 u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 Z1924 109),Z6136,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2742,(R Z6916 u70 70),Z2742,Z2742⟩⟩,⟨⟨Z398,Z3813,(R Z7708 u118 118),Z398⟩,⟨Z1327,(R Z5146 u78 78),Z1327,Z1327⟩,⟨Z2078,Z6418,Z2078,Z2078⟩,⟨Z2875,(R (R Z7031 u70 70) u118 118),Z2875,Z2875⟩⟩,⟨⟨(R u45 Z634 45),(R Z4146 u78 78),(R Z7849 u118 118),(R u45 Z634 45)⟩,⟨Z1514,(R Z5413 u84 84),Z1514,Z1514⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6662,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3099 124),(R Z7261 u118 118),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3380,Z7482,(R u1 Z42 1)⟩,⟨Z1005,Z4834,Z1005,Z1005⟩,⟨Z1772,Z5972,Z1772,Z1772⟩,⟨(R u49 Z2530 49),Z6833,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z271,Z3637,(R Z7628 u118 118),Z271⟩,⟨(R u87 Z1194 87),(R Z5071 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1969,Z6204,Z1969,Z1969⟩,⟨(R Z2809 u23 23),(R Z6950 u70 70),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z471,Z3848,(R Z7772 u118 118),Z471⟩,⟨(R u92 Z1347 92),(R Z5176 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6464,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7124 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4184 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u32 Z1531 32),(R Z5502 u112 112),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u109 Z2320 109),(R Z6713 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3169,(R Z7288 u118 118),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,Z7517,(R u65 Z116 65)⟩,⟨Z1097,(R Z4897 u112 112),Z1097,Z1097⟩,⟨Z1833,Z6022,Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z6862,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3707,Z7658,(R u87 Z336 87)⟩,⟨(R u32 Z1221 32),(R Z5091 u78 78),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2025,Z6314,Z2025,Z2025⟩,⟨(R u87 Z2832 87),(R Z6973 u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z506 u78 78),Z3886,(R Z7791 u118 118),(R Z506 u78 78)⟩,⟨(R u92 Z1389 92),(R Z5217 u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2212 43),Z6530,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2975 124),Z7191,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4508,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R Z1570 u78 78),(R Z5698 u112 112),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2336 45),Z6743,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3209 u118 118),Z7412,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨Z166,Z3525,Z7552,Z166⟩,⟨Z1113,(R Z4920 u78 78),Z1113,Z1113⟩,⟨Z1875,(R Z6072 u70 70),Z1875,Z1875⟩,⟨(R u124 Z2668 124),Z6883,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z360,Z3761,(R Z7678 u118 118),Z360⟩,⟨Z1287,(R Z5126 u78 78),Z1287,Z1287⟩,⟨Z2055,Z6358,Z2055,Z2055⟩,⟨Z2853,(R (R Z7005 u70 70) u118 118),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z556 107),Z4088,Z7826,(R u107 Z556 107)⟩,⟨Z1477,(R Z5306 u112 112),Z1477,Z1477⟩,⟨(R u107 Z2235 107),Z6610,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7227,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z906,(R Z4706 u112 112),Z906,Z906⟩,⟨(R u87 Z1613 87),Z5794,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2490 49),Z6787,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3264,Z7432,Z3264,Z3264⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32707 ok32707)
