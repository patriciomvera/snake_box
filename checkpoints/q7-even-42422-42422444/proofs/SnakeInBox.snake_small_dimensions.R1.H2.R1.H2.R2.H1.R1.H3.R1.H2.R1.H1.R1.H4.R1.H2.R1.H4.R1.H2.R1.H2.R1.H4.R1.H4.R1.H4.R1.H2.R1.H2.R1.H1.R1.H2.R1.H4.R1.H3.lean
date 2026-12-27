import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s25244 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9150566931048665137180) (lf 1106053) (lf 1106053)) (node (lf 8560118009301034123400) (lf 7748326146669990330388) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 130306960629957) (lf 2039929)) (node (node (lf 112710479093899) (lf 909815644542287880) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702697) (lf 16510140438) (lf 11879702697) (lf 11879702697)) (lf 119311307415701) (lf 3227941)) (node (node (lf 46732801187861) (lf 1125988427864424474) (lf 46732801187861) (lf 46732801187861)) (node (lf 16845889723) (lf 1062977065743908890) (lf 16845889723) (lf 16845889723)) (lf 9224371956382669815962) (lf 981891930814890000)) (node (node (lf 121506572181645) (lf 127554490040332) (lf 121506572181645) (lf 121506572181645)) (node (lf 118211393167559) (lf 135255769268332) (lf 118211393167559) (lf 118211393167559)) (lf 1117020815994978472) (lf 8043708236831480463376))) (node (node (node (lf 13221798021) (lf 8043600158137004769310) (lf 13221798021) (lf 13221798021)) (node (lf 1053944579064422538) (lf 7231889370199221420052) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 122609439695047) (lf 16846250203)) (node (node (lf 43433863667727) (lf 725160913396727822) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 15570878486) (lf 64324987297813) (lf 64324987297813)) (lf 135804653068499) (lf 3473729)) (node (node (lf 5838725143) (lf 909834887673495620) (lf 5838725143) (lf 5838725143)) (node (lf 1548469) (lf 909835987386449956) (lf 1548469) (lf 1548469)) (lf 8523604055) (lf 7822104113566684741648)) (node (node (lf 122606218076303) (lf 1099005861823414284) (lf 122606218076303) (lf 122606218076303)) (node (lf 128107668906183) (lf 135255500865578) (lf 128107668906183) (lf 128107668906183)) (lf 16175177957) (lf 6420241640352802766872))) (node (node (node (lf 92919001325703) (lf 9372026940224896368670) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739125901) (lf 1107996568940265492) (lf 130303739125901) (lf 130303739125901)) (lf 14027448521) (lf 140204511772894)) (node (node (lf 7600842263877932630150) (lf 91270270844948) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639143) (lf 1126029657402867734) (lf 12416639143) (lf 12416639143)) (lf 14564384921) (lf 3490125)) (node (node (lf 6107144219) (lf 1044950571398348808) (lf 6107144219) (lf 6107144219)) (node (lf 17114325175) (lf 909820594357878826) (lf 17114325175) (lf 17114325175)) (lf 1827037) (lf 6346391609265000529936)) (node (node (lf 160532187676709) (lf 891802895702589454) (lf 160532187676709) (lf 160532187676709)) (node (lf 181424653697099) (lf 1098989373041311818) (lf 181424653697099) (lf 181424653697099)) (lf 1974385) (lf 6862900449926877265948))) (node (node (node (lf 11476787339) (lf 8043618185729653817398) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510375) (lf 135250265194518) (lf 97318524510375) (lf 97318524510375)) (lf 119861130453186) (lf 3162383)) (node (node (lf 114908697043081) (lf 115459526115350) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416622745) (lf 135251071549466) (lf 12416622745) (lf 12416622745)) (lf 138003542139091) (lf 3482023)) (node (node (lf 981886983818403978) (lf 1062926485121318924) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1614019) (lf 129755660992620) (lf 1614019) (lf 1614019)) (lf 15638241477) (lf 8043555114444149587984)) (node (node (lf 1384489) (lf 1108000966584188942) (lf 1384489) (lf 1384489)) (node (lf 59929625469003) (lf 1099005865984163914) (lf 59929625469003) (lf 59929625469003)) (lf 16712114357) (lf 9371720694350722990108)))) (node (node (node (node (lf 1597575) (lf 7527046288075924013086) (lf 1597575) (lf 1597575)) (node (lf 1342104577880981547) (lf 891802896105242644) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 8707854109071898132676) (lf 136905641238745)) (node (node (lf 112710479093893) (lf 88520081457164) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686289) (lf 945849385739436054) (lf 11879686289) (lf 11879686289)) (lf 9003002018649834406084) (lf 3195179)) (node (node (lf 117110136283269) (lf 945846092506480676) (lf 117110136283269) (lf 117110136283269)) (node (lf 138001260044443) (lf 1108015261040869402) (lf 138001260044443) (lf 138001260044443)) (lf 6241755165) (lf 1080971123556745246)) (node (node (lf 8117414157133615939724) (lf 7748398199865981878284) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 963883583378350274) (lf 7748515309948968140842) (lf 963883583378350274) (lf 963883583378350274)) (lf 15906726059) (lf 7526974227183351070744))) (node (node (node (lf 13355786375) (lf 8043681222930297585694) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 1044928581970771988) (lf 59926403964941) (lf 59926403964941)) (lf 999913480378728646) (lf 140204578791611)) (node (node (lf 1216014783430770703) (lf 91270270795790) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12685058213) (lf 137452242026518) (lf 12685058213) (lf 12685058213)) (lf 1108007568621101266) (lf 3178821)) (node (node (lf 84628054252200188107210760) (lf 16510402689) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 135253219115044) (lf 4228341815) (lf 4228341815)) (lf 14967070927) (lf 6346382602065745772560)) (node (node (lf 1318945) (lf 1107966881723219982) (lf 1318945) (lf 1318945)) (node (lf 114912455598217) (lf 909835989533933636) (lf 114912455598217) (lf 114912455598217)) (lf 15906676941) (lf 7379481339386699038744))) (node (node (node (lf 110512261111941) (lf 9371729710346070769708) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915460010125) (lf 1108000966986842132) (lf 103915460010125) (lf 103915460010125)) (lf 16174948557) (lf 1056895)) (node (node (lf 1187857) (lf 909815645347594260) (lf 1187857) (lf 1187857)) (node (lf 16577454263) (lf 6272631660065350516762) (lf 16577454263) (lf 16577454263)) (lf 16711885001) (lf 3375457)) (node (node (lf 50031738740763) (lf 1099005861554978824) (lf 50031738740763) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 135251340083242) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1810649) (lf 7600770206279531741200)) (node (node (lf 125906229502117) (lf 909818393724010510) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206509478091) (lf 1062964974068793426) (lf 129206509478091) (lf 129206509478091)) (lf 132507057856721) (lf 7895918118056491204636))) (node (node (node (lf 13624500363) (lf 8043735281518988918842) (lf 13624500363) (lf 13624500363)) (node (lf 105015105872015) (lf 108862657298454) (lf 105015105872015) (lf 105015105872015)) (lf 64327135158293) (lf 3440913)) (node (node (lf 7674638256168252850312) (lf 16510099478) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622809) (lf 891820488694202394) (lf 16711622809) (lf 16711622809)) (lf 138003676356819) (lf 3309941)) (node (node (lf 33537051025429) (lf 1044919785340747788) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 945866983562952778) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 8043564121643404345360)) (node (node (lf 128104447402149) (lf 9003074035555431710734) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 1062977069502005330) (lf 114912724082885) (lf 114912724082885)) (lf 16443547829) (lf 9371729701549977747484)))) (node (node (node (node (lf 10000343173) (lf 9371720695450234617886) (lf 10000343173) (lf 10000343173)) (node (lf 163831125229611) (lf 882796796362391572) (lf 163831125229611) (lf 163831125229611)) (lf 1695823) (lf 1121531562716496056)) (node (node (lf 7527046280383705464964) (lf 882794047046451212) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 108864805044246) (lf 16174686353) (lf 16174686353)) (lf 9003002017000365523092) (lf 3326251)) (node (node (lf 954862087250813060) (lf 115459862306898) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4094074909) (lf 909818395200405540) (lf 4094074909) (lf 4094074909)) (lf 14832853149) (lf 981891933633462330)) (node (node (lf 34636696870935) (lf 945864782794866700) (lf 34636696870935) (lf 34636696870935)) (node (lf 963883583311200390) (lf 1062958375119978538) (lf 963883583311200390) (lf 963883583311200390)) (lf 1126029664986939562) (lf 6420178589958019465240))) (node (node (node (lf 891803995215036551) (lf 8855355976573503766558) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 59927477723149) (lf 9224137730163476873236) (lf 59927477723149) (lf 59927477723149)) (lf 999913480378695822) (lf 16846266589)) (node (node (lf 113809185431687) (lf 909815644944941070) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443154597) (lf 1062964968028782614) (lf 16443154597) (lf 16443154597)) (lf 1777753) (lf 3342661)) (node (node (lf 828750302635262088) (lf 91268592091144) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4228243487) (lf 1108000968060583972) (lf 4228243487) (lf 4228243487)) (lf 17114587351) (lf 7379400270195359711248)) (node (node (lf 270353) (lf 127552878460942) (lf 270353) (lf 270353)) (node (lf 7969930299079227113608) (lf 8707809066472044118084) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8855504637150434525356) (lf 7527091320773662916632))) (node (node (node (lf 7379454317793297612932) (lf 9371864818334892130348) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6936768500368374268044) (lf 9003074038853966594068) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16174948497) (lf 3350935)) (node (node (lf 82209907429036952849055752) (lf 135250735955988) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825639449) (lf 1107975678621679642) (lf 3825639449) (lf 3825639449)) (lf 1794139) (lf 3539297)) (node (node (lf 102814874558603) (lf 7748299120674179547148) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564833) (lf 945863685028069444) (lf 1564833) (lf 1564833)) (lf 1777825) (lf 6420223621556246741008)) (node (node (lf 1026919682362613892) (lf 891806194237521934) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8043708269824413548682) (lf 129757942956140) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132506990543024) (lf 6862963500321660567580))) (node (node (node (lf 42333143965709) (lf 88520082333708) (lf 42333143965709) (lf 42333143965709)) (node (lf 855780697969082510) (lf 93469628776470) (lf 855780697969082510) (lf 855780697969082510)) (lf 134704738771155) (lf 3490073)) (node (node (lf 679957) (lf 765700457674129434) (lf 679957) (lf 679957)) (node (lf 11585104751533025091610) (lf 127556637638682) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 138003407855819) (lf 3187075)) (node (node (lf 85837127663781805736280084) (lf 891802895568371724) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747322053) (lf 1062964971921309778) (lf 117111747322053) (lf 117111747322053)) (lf 9003074085041038983332) (lf 7600896307069098344464)) (node (node (lf 128105521160359) (lf 882786895388655636) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871749) (lf 1108015264798965842) (lf 130305886871749) (lf 130305886871749)) (lf 140204444672183) (lf 9371783744745506291740)))) (node (node (node (node (lf 11074117765) (lf 8855220868584682405918) (lf 11074117765) (lf 11074117765)) (node (lf 837765199746654346) (lf 127554490105876) (lf 837765199746654346) (lf 837765199746654346)) (lf 6375989263) (lf 1702429936633724986)) (node (node (lf 1171471) (lf 127554154496012) (lf 1171471) (lf 1171471)) (node (lf 1491124) (lf 135253084110870) (lf 1491124) (lf 1491124)) (lf 119311441748167) (lf 3522875)) (node (node (lf 5838675991) (lf 909820594022334506) (lf 5838675991) (lf 5838675991)) (node (lf 12685107357) (lf 135251071631396) (lf 12685107357) (lf 12685107357)) (lf 1810637) (lf 6420151563962208682000)) (node (node (lf 52231030431771) (lf 1044950571666784268) (lf 52231030431771) (lf 52231030431771)) (node (lf 128106595147973) (lf 8707809052178392956970) (lf 128106595147973) (lf 128106595147973)) (lf 200118431744044) (lf 8043492068447412797464))) (node (node (node (lf 40134926016521) (lf 8043744273325080887326) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577771) (lf 945864783331737620) (lf 130304007577771) (lf 130304007577771)) (lf 5436448785) (lf 137455329837244)) (node (node (lf 113810124955783) (lf 135250735906830) (lf 113810124955783) (lf 113810124955783)) (node (lf 103915996881045) (lf 134155988795414) (lf 103915996881045) (lf 103915996881045)) (lf 8120901657) (lf 3293515)) (node (node (lf 2080612379) (lf 945847190340386824) (lf 2080612379) (lf 2080612379)) (node (lf 12819325087) (lf 9003074047650059616292) (lf 12819325087) (lf 12819325087)) (lf 17114587295) (lf 7895909104260166680592)) (node (node (lf 1319057) (lf 747682210068512782) (lf 1319057) (lf 1319057)) (node (lf 8560262142083443753096) (lf 135255501078596) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8523751471) (lf 7896125281440327368728))) (node (node (node (lf 10403029131) (lf 8043708253324154880046) (lf 10403029131) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 108861986127894) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 120410953392339) (lf 3178765)) (node (node (lf 97316511015049) (lf 93469293232150) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639145) (lf 909818394529316890) (lf 12416639145) (lf 12416639145)) (lf 67626072694811) (lf 3342701)) (node (node (lf 120409073868939) (lf 765688905285681164) (lf 120409073868939) (lf 120409073868939)) (node (lf 1515697) (lf 135253084913732) (lf 1515697) (lf 1515697)) (lf 1876163) (lf 7379472327789397770256)) (node (node (lf 100067236446375) (lf 1098987170259959822) (lf 100067236446375) (lf 100067236446375)) (node (lf 1679437) (lf 135255769530476) (lf 1679437) (lf 1679437)) (lf 204517216788532) (lf 7822194192156302082076))) (node (node (node (lf 1207006483456327693) (lf 725160912994074632) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3288702993) (lf 115459861659670) (lf 3288702993) (lf 3288702993)) (lf 121510330785941) (lf 3359007)) (node (node (lf 1220629) (lf 945844442769276954) (lf 1220629) (lf 1220629)) (node (lf 16845873339) (lf 7748542322750639390746) (lf 16845873339) (lf 16845873339)) (lf 9224371956933029675210) (lf 3416479)) (node (node (lf 121506572230805) (lf 882796795825520652) (lf 121506572230805) (lf 121506572230805)) (node (lf 7822338331541218279556) (lf 129757942693996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136904835670185) (lf 7896125277042280857616)) (node (node (lf 6789194545579406164104) (lf 135249862508564) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 130305886871693) (lf 139654621749430) (lf 8855355975473992138780))))) (node (node (node (node (node (lf 1138821) (lf 9371927859933582409756) (lf 1138821) (lf 1138821)) (node (lf 8560118009301034107016) (lf 1107970180660805652) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 121509793800333) (lf 136905775554793)) (node (node (lf 112711552835723) (lf 945844441561317384) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702673) (lf 137450094542870) (lf 11879702673) (lf 11879702673)) (lf 134704738771093) (lf 3309861)) (node (node (lf 117110136316053) (lf 765702107411333156) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550758555) (lf 1099005862762938394) (lf 12550758555) (lf 12550758555)) (lf 6241869909) (lf 878288799225069596)) (node (node (lf 121508719730837) (lf 1062940780920668172) (lf 121508719730837) (lf 121508719730837)) (node (lf 113812943986823) (lf 135256306139252) (lf 113812943986823) (lf 113812943986823)) (lf 1117024664621220008) (lf 8043744265628499492880))) (node (node (node (lf 7231862348606289805445) (lf 8043618172535514284062) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 891806194640175124) (lf 1417261) (lf 1417261)) (lf 113813078204559) (lf 16846250171)) (node (node (lf 1215997190170869775) (lf 88520215674894) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416622757) (lf 129755660517398) (lf 12416622757) (lf 12416622757)) (lf 135804116164807) (lf 3506497)) (node (node (lf 13745439023113) (lf 945863684692525124) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684992669) (lf 945864784405479460) (lf 12684992669) (lf 12684992669)) (lf 6376054815) (lf 7895891089861657165840)) (node (node (lf 999887088878043278) (lf 135255500619788) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 119310502125705) (lf 9003074050948594499626) (lf 119310502125705) (lf 119310502125705)) (lf 132507057823917) (lf 6715389545532692463640))) (node (node (node (lf 110511187370119) (lf 7379481348182792060968) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390243469) (lf 1044950572203655188) (lf 97318390243469) (lf 97318390243469)) (lf 16174948559) (lf 140204511772862)) (node (node (lf 7600842271574581174410) (lf 765700457271476244) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16577405111) (lf 135256305729558) (lf 16577405111) (lf 16577405111)) (lf 14564368585) (lf 3359067)) (node (node (lf 50031738724379) (lf 8707809033486695284744) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 945849391376908330) (lf 12819226783) (lf 12819226783)) (lf 1827033) (lf 6420178585559972954128)) (node (node (lf 99517413531813) (lf 7748371179367729233934) (lf 99517413531813) (lf 99517413531813)) (node (lf 181425459003467) (lf 135253487829066) (lf 181425459003467) (lf 181425459003467)) (lf 7584194641) (lf 7526983236581629083676))) (node (node (node (lf 13624270987) (lf 8043744286519220420662) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 91270471254038) (lf 97318524477583) (lf 97318524477583)) (lf 1744981) (lf 3211535)) (node (node (lf 114910844559501) (lf 15570575382) (lf 114910844559501) (lf 114910844559501)) (node (lf 16711622837) (lf 891806195042828314) (lf 16711622837) (lf 16711622837)) (lf 121510733439131) (lf 3506545)) (node (node (lf 981886983952621706) (lf 135249325637644) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1630403) (lf 134153707503732) (lf 1630403) (lf 1630403)) (lf 15638241445) (lf 9371720687753653223440)) (node (node (lf 97318121824421) (lf 1062977064938602510) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710733) (lf 135255501127754) (lf 59928551710733) (lf 59928551710733)) (lf 136905641205941) (lf 7527055294175667142684)))) (node (node (node (node (lf 1597579) (lf 7600833264370896437278) (lf 1597579) (lf 1597579)) (node (lf 1342104577880981547) (lf 7748371182666264117268) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 8117504253868195217548) (lf 136905641238713)) (node (node (lf 112711552835717) (lf 725164211797442572) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686381) (lf 127554757672982) (lf 16174686381) (lf 16174686381)) (lf 8117540287063797563540) (lf 3244331)) (node (node (lf 810733705035423876) (lf 93469629751338) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9224227824150619963546) (lf 1108019659087446042) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14832853205) (lf 927848737299611694)) (node (node (lf 8117414157133615890572) (lf 1107978976217088012) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7896134315035445444742) (lf 909835987789103146) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846250187) (lf 7895909108658213191704))) (node (node (node (lf 11208351879) (lf 7600977379558972555294) (lf 11208351879) (lf 11208351879)) (node (lf 26941055082509) (lf 8707628896098669903892) (lf 26941055082509) (lf 26941055082509)) (lf 8191291231262545068174) (lf 140204578660539)) (node (node (lf 96216999387275) (lf 765700456868823054) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058197) (lf 127556905418774) (lf 12685058197) (lf 12685058197)) (lf 1108004270019068102) (lf 3195205)) (node (node (lf 84628054252200188107194376) (lf 1062960573539254346) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341791) (lf 1107996570014007332) (lf 4228341791) (lf 4228341791)) (lf 17114587355) (lf 6420169578360718196752)) (node (node (lf 270367) (lf 91268994744334) (lf 270367) (lf 270367)) (node (lf 128107668906181) (lf 945864786552963140) (lf 128107668906181) (lf 128107668906181)) (lf 15906676909) (lf 7600842268271616311320))) (node (node (node (lf 6198790635083801870468) (lf 7527109346167288709164) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304812884133) (lf 1062977065341255700) (lf 130304812884133) (lf 130304812884133)) (lf 14027432081) (lf 1056881)) (node (node (lf 9346855575561) (lf 945844442366623764) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577388711) (lf 891802896507895834) (lf 16577388711) (lf 16577388711)) (lf 14564270233) (lf 3408225)) (node (node (lf 6107389979) (lf 9003074032256896827400) (lf 6107389979) (lf 6107389979)) (node (lf 1564861) (lf 1125993376472055850) (lf 1564861) (lf 1564861)) (lf 1810641) (lf 7895918111459421437968)) (node (node (lf 810742502202318980) (lf 945847190743040014) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 129207314784459) (lf 1098993771087822930) (lf 129207314784459) (lf 129207314784459)) (lf 132507057856689) (lf 8043492070646436053020))) (node (node (node (lf 7453250302387237781643) (lf 8855419042361449857082) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 945846087204503574) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 64327403610181) (lf 3457297)) (node (node (lf 7674638256168252833928) (lf 137449758998550) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 1107993270807986202) (lf 1531963) (lf 1531963)) (lf 122610245066907) (lf 3342709)) (node (node (lf 51129237069845) (lf 1107970180123934732) (lf 51129237069845) (lf 51129237069845)) (node (lf 178125984563269) (lf 127556906172490) (lf 178125984563269) (lf 178125984563269)) (lf 16443547845) (lf 7822230214356251344912)) (node (node (lf 97318121824393) (lf 693635708220522516) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323595) (lf 1099005866521034834) (lf 130306155323595) (lf 130306155323595)) (lf 16443416757) (lf 7822230220953321111580)))) (node (node (node (node (lf 11074084997) (lf 6862972508620426952734) (lf 11074084997) (lf 11074084997)) (node (lf 102816082665643) (lf 108862792433684) (lf 102816082665643) (lf 102816082665643)) (lf 6375989323) (lf 1121530463204868280)) (node (node (lf 7527046286980976582794) (lf 108862456823820) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550856885) (lf 945863679390810134) (lf 12550856885) (lf 12550856885)) (lf 9003002018649834291348) (lf 3391789)) (node (node (lf 954862087519248516) (lf 15570616481) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094009373) (lf 945847192219435044) (lf 4094009373) (lf 4094009373)) (lf 14832804045) (lf 5756068777307456864272)) (node (node (lf 52228882915351) (lf 1062958373106712588) (lf 52228882915351) (lf 52228882915351)) (node (lf 1646665) (lf 135253219164202) (lf 1646665) (lf 1646665)) (lf 1941613) (lf 6862900447727854010392))) (node (node (node (lf 1122313) (lf 8043708244528061857822) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 7748515297854340235284) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 999912930287337614) (lf 16846266557)) (node (node (lf 113811198713999) (lf 945844441963970574) (lf 113811198713999) (lf 113811198713999)) (node (lf 16443154581) (lf 1098993765584617494) (lf 16443154581) (lf 16443154581)) (lf 5973401625) (lf 3162443)) (node (node (lf 972878685320454292) (lf 135249057202184) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8523341855) (lf 1062977066414997540) (lf 8523341855) (lf 8523341855)) (lf 14967038111) (lf 7526974222785304559632)) (node (node (lf 1319071) (lf 1098956382188781582) (lf 1319071) (lf 1319071)) (node (lf 8560226109437932765320) (lf 1108000970208067652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1040497) (lf 7600878297068635340824))) (node (node (node (lf 7379454317793767399558) (lf 8043744281021662281772) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8707709976289488486564) (lf 1108015260638216212) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8855378520966094717072) (lf 3482023)) (node (node (lf 79724190736521) (lf 88521021014038) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825541145) (lf 765703206453198874) (lf 3825541145) (lf 3825541145)) (lf 51133398278219) (lf 3178861)) (node (node (lf 120409073885339) (lf 1107966881589002252) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548473) (lf 127556503519300) (lf 1548473) (lf 1548473)) (lf 1712289) (lf 6420241635954756255760)) (node (node (lf 1026919682631049348) (lf 7748515294555805351950) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8634004080183119200394) (lf 134155989467252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132506722107568) (lf 7379472334386467536924))) (node (node (node (lf 42334217707533) (lf 10805583894) (lf 42334217707533) (lf 42334217707533)) (node (lf 855780697969049742) (lf 107763280150550) (lf 855780697969049742) (lf 855780697969049742)) (lf 119311307530389) (lf 3375389)) (node (node (lf 221207) (lf 882794047985975322) (lf 221207) (lf 221207)) (node (lf 94905178124558541550600218) (lf 1062958374046236698) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 120410684874907) (lf 3219847)) (node (node (lf 85837127663781805736280076) (lf 7453223273088327909388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125908377215173) (lf 1098993768940339282) (lf 125908377215173) (lf 125908377215173)) (lf 136904835899561) (lf 8043618164838932889616)) (node (node (lf 128104447402121) (lf 108861583441940) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713566560397) (lf 1126035160866701394) (lf 112713566560397) (lf 112713566560397)) (lf 136905775308983) (lf 7600977378459460927516)))) (node (node (node (node (lf 13221601413) (lf 9371729702649489375262) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064430763) (lf 1062940781457539092) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 114912858300615) (lf 17114816747)) (node (node (lf 25840603766799) (lf 1062938032141598732) (lf 25840603766799) (lf 25840603766799)) (node (lf 1523892) (lf 1126007667169984534) (lf 1523892) (lf 1523892)) (lf 135804250415315) (lf 3350935)) (node (node (lf 30238650343447) (lf 945849391041364010) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548475) (lf 891806195713916964) (lf 1548475) (lf 1548475)) (lf 14832738461) (lf 6862873421732043227152)) (node (node (lf 86441664369572614550798358) (lf 8707809035685718540300) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 110514274869385) (lf 1108000968463237162) (lf 110514274869385) (lf 110514274869385)) (lf 132507057873069) (lf 8855148807692109463576))) (node (node (node (lf 40134926082057) (lf 8855419026968287068190) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119232770189) (lf 127556637589524) (lf 95119232770189) (lf 95119232770189)) (lf 5436416017) (lf 137454792966332)) (node (node (lf 113811198828687) (lf 88520618328084) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702859460773) (lf 16510681110) (lf 134702859460773) (lf 134702859460773)) (lf 14564384981) (lf 3342667)) (node (node (lf 32437673631771) (lf 127554490007560) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 1108015261711958052) (lf 17114325179) (lf 17114325179)) (lf 778333) (lf 8043483056850111528976)) (node (node (lf 1351717) (lf 891797398144368654) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 9003074065242245660740) (lf 1663051) (lf 1663051)) (lf 1040463) (lf 8043699234030272217112))) (node (node (node (lf 11476770955) (lf 8043618184630142189620) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 909811792090447894) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 981902380739748034) (lf 3244301)) (node (node (lf 114908697059465) (lf 107762944606230) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639129) (lf 945847191548346394) (lf 12416639129) (lf 12416639129)) (lf 67626072629275) (lf 3285391)) (node (node (lf 837756402579759242) (lf 108861046571020) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1515681) (lf 111063963320394) (lf 1515681) (lf 1515681)) (lf 15705342146) (lf 7527046280379342618640)) (node (node (lf 95668787273862) (lf 135253218934798) (lf 95668787273862) (lf 95668787273862)) (node (lf 59928820162635) (lf 8707809069770579001418) (lf 59928820162635) (lf 59928820162635)) (lf 1675405039931916340) (lf 7895981168451274506268))) (node (node (node (lf 1207006484530069517) (lf 88519813021704) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3288670225) (lf 15570616342) (lf 3288670225) (lf 3288670225)) (lf 134704470319301) (lf 3490079)) (node (node (lf 1946361877) (lf 127554154610714) (lf 1946361877) (lf 1946361877)) (node (lf 103916399583387) (lf 1107996569342918682) (lf 103916399583387) (lf 103916399583387)) (lf 9224371956933029675162) (lf 3383707)) (node (node (lf 121506572230797) (lf 108862792368140) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412634141899923931268) (lf 134155989205108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1117024664621449416) (lf 8043699229632225706000)) (node (node (lf 8560118009301034123428) (lf 747682210471165972) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 130306155323589) (lf 1144050661371592886) (lf 9371864809538799108124))))) (node (node (node (node (node (lf 1597573) (lf 8043537107742221467678) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 747687708029386772) (lf 1400875) (lf 1400875)) (lf 130305886822541) (lf 136905775456473)) (node (node (lf 86321394720901) (lf 725157614727577612) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174686383) (lf 882798990016725014) (lf 16174686383) (lf 16174686383)) (lf 121510330671253) (lf 3326245)) (node (node (lf 99516339626117) (lf 882795697723179044) (lf 99516339626117) (lf 99516339626117)) (node (lf 16845856939) (lf 135255500734490) (lf 16845856939) (lf 16845856939)) (lf 6241869853) (lf 918841536971112478)) (node (node (lf 8117288054694580748428) (lf 135251071434764) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118210990497927) (lf 137455463612538) (lf 118210990497927) (lf 118210990497927)) (lf 16846266603) (lf 5829873772398985314328))) (node (node (node (lf 9597689991) (lf 8855274911780210950174) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 7453250299084138692628) (lf 24741897609229) (lf 24741897609229)) (lf 122609439694991) (lf 16846119099)) (node (node (lf 1216014782356914191) (lf 725164211931660302) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416622741) (lf 134153707094038) (lf 12416622741) (lf 12416622741)) (lf 135804653068487) (lf 3522881)) (node (node (lf 48929945346057) (lf 111063963279434) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548461) (lf 127556637720612) (lf 1548461) (lf 1548461)) (lf 6375989279) (lf 8043465042451602014224)) (node (node (lf 999903581619609754) (lf 9003074034455920082956) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 128106595147913) (lf 1108019660161187882) (lf 128106595147913) (lf 128106595147913)) (lf 16175177933) (lf 7527046284777389129752))) (node (node (node (lf 92918464454789) (lf 8043618178033072422952) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304007577765) (lf 8707809040083765051412) (lf 130304007577765) (lf 130304007577765)) (lf 14027448465) (lf 140204511576254)) (node (node (lf 7600842271574581174406) (lf 882794047583322132) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 135802102669479) (lf 137455463251990) (lf 135802102669479) (lf 135802102669479)) (lf 16711885013) (lf 3539291)) (node (node (lf 3959676955) (lf 1108000966181535752) (lf 3959676955) (lf 3959676955)) (node (lf 17114325167) (lf 127554758688810) (lf 17114325167) (lf 17114325167)) (lf 1827025) (lf 6862900443329807499280)) (node (node (lf 99517145063557) (lf 882796795959738382) (lf 99517145063557) (lf 99517145063557)) (node (lf 181425459019851) (lf 1126010970805583946) (lf 181425459019851) (lf 181425459019851)) (lf 7584194609) (lf 7600770212876601507868))) (node (node (node (lf 11476885643) (lf 8043681238323460374586) (lf 11476885643) (lf 11476885643)) (node (lf 105015105904807) (lf 765702099425329174) (lf 105015105904807) (lf 105015105904807)) (lf 64327135158341) (lf 3244303)) (node (node (lf 7674566190327676371080) (lf 129753177489430) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416524441) (lf 7748398207562563272730) (lf 12416524441) (lf 12416524441)) (lf 121510733373595) (lf 3178869)) (node (node (lf 1286173) (lf 6051225687487578062860) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 16510402726) (lf 1663171) (lf 1663171)) (lf 16443613413) (lf 7379481334988652527632)) (node (node (lf 101716168335525) (lf 1099005861957632014) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551661581) (lf 9003074068540780544074) (lf 59928551661581) (lf 59928551661581)) (lf 136905641074869) (lf 7600842270470639566876)))) (node (node (node (node (lf 106661890015364) (lf 8043555122140730982430) (lf 106661890015364) (lf 106661890015364)) (node (lf 163830319906859) (lf 1107975678219026452) (lf 163830319906859) (lf 163830319906859)) (lf 8707854109071898132620) (lf 1121531563521933528)) (node (node (lf 6346382602072256233604) (lf 738678858970333196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879653521) (lf 135251339067414) (lf 11879653521) (lf 11879653521)) (lf 9003002018649834406036) (lf 3260715)) (node (node (lf 954848893111279748) (lf 13288915105) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 4094124085) (lf 882796797436133412) (lf 4094124085) (lf 4094124085)) (lf 14832853197) (lf 954870335063883822)) (node (node (lf 1302559) (lf 7748515293456293724172) (lf 1302559) (lf 1302559)) (node (lf 927851487757353094) (lf 945864784808132650) (lf 927851487757353094) (lf 927851487757353094)) (lf 16846250155) (lf 8043483061248158040088))) (node (node (node (lf 13355835527) (lf 7896125284738862252062) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 9002776801278559600660) (lf 33538124849165) (lf 33538124849165)) (lf 936862535504150670) (lf 1144052309766652090)) (node (node (lf 113809185431691) (lf 882794047180668942) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443220149) (lf 135253486813206) (lf 16443220149) (lf 16443220149)) (lf 1108007568621101254) (lf 3227973)) (node (node (lf 101715094446217) (lf 135253487525962) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341883) (lf 1044950573277397028) (lf 8523341883) (lf 8523341883)) (lf 14967070879) (lf 6641530507245635469328)) (node (node (lf 270365) (lf 882783596853772302) (lf 270365) (lf 270365)) (node (lf 128106595131529) (lf 135253219377220) (lf 128106595131529) (lf 128106595131529)) (lf 130307497500845) (lf 8043564126041450856472))) (node (node (node (lf 7379382255801213173892) (lf 8043618180232095678508) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739076749) (lf 1099005862360285204) (lf 130303739076749) (lf 130303739076749)) (lf 16174948553) (lf 3187075)) (node (node (lf 82209907429036952849072140) (lf 127554154561556) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974287311014) (lf 1044925283838492698) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16711884953) (lf 3490145)) (node (node (lf 102815008792731) (lf 747678911399362572) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 108864805847108) (lf 1564857) (lf 1564857)) (lf 1810593) (lf 8043492064049366286352)) (node (node (lf 1026919682631073957) (lf 127554490056718) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 120410416439435) (lf 135254024699986) (lf 120410416439435) (lf 120410416439435)) (lf 132507057660081) (lf 8855148809891132719132))) (node (node (node (lf 1155085) (lf 9150566947541339553850) (lf 1155085) (lf 1155085)) (node (lf 855780697969082534) (lf 127554354970646) (lf 855780697969082534) (lf 855780697969082534)) (lf 64327135043605) (lf 3490065)) (node (node (lf 188437) (lf 738678859909857306) (lf 188437) (lf 188437)) (node (lf 34638576050203) (lf 909835986715361306) (lf 34638576050203) (lf 34638576050203)) (lf 122610245001371) (lf 3252619)) (node (node (lf 33537051025421) (lf 747687707492515852) (lf 33537051025421) (lf 33537051025421)) (node (lf 178126521434181) (lf 135253487566922) (lf 178126521434181) (lf 178126521434181)) (lf 16443547813) (lf 8043600150440423374864)) (node (node (lf 128104984289447) (lf 91269397397524) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724082829) (lf 135255501193298) (lf 114912724082829) (lf 114912724082829)) (lf 1117027413064843444) (lf 7527109337371195686940)))) (node (node (node (node (lf 13221568645) (lf 7600842271570151194654) (lf 13221568645) (lf 13221568645)) (node (lf 129204361732267) (lf 909818394126663700) (lf 129204361732267) (lf 129204361732267)) (lf 52232104534031) (lf 2056315)) (node (node (lf 7527046286980775231620) (lf 909815644810723340) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12483739828) (lf 127556502716438) (lf 12483739828) (lf 12483739828)) (lf 1761367) (lf 3359035)) (node (node (lf 2080579607) (lf 882798996258062378) (lf 2080579607) (lf 2080579607)) (node (lf 12685107381) (lf 127554490236964) (lf 12685107381) (lf 12685107381)) (lf 1810645) (lf 5829855753602429288464)) (node (node (lf 34636696870927) (lf 135253218918412) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912455614661) (lf 7748542331546732412970) (lf 114912455614661) (lf 114912455614661)) (lf 200118633341004) (lf 7526983234382605828120))) (node (node (node (lf 22541666230281) (lf 8855364983772758523934) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390292645) (lf 1107993270405333012) (lf 97318390292645) (lf 97318390292645)) (lf 1712209) (lf 16443482301)) (node (node (lf 113811198697611) (lf 1062938032275816462) (lf 113811198697611) (lf 113811198697611)) (node (lf 101716973625493) (lf 135254023749654) (lf 101716973625493) (lf 101716973625493)) (lf 5973385241) (lf 3195211)) (node (node (lf 972878685320454280) (lf 882796795557085192) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325111) (lf 1099005863434027044) (lf 12819325111) (lf 12819325111)) (lf 17114587343) (lf 7600761199080276983824)) (node (node (lf 1319069) (lf 135249459855374) (lf 1319069) (lf 1319069)) (node (lf 8560262138234951729288) (lf 1062977068562481220) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 925743) (lf 8043618169236979400728))) (node (node (node (lf 7379454317793767399556) (lf 7600878309163263246382) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8707655931444491223180) (lf 91269800083478) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1728595) (lf 3514795)) (node (node (lf 97316511015053) (lf 90170758299670) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639513) (lf 882796796765044762) (lf 8120639513) (lf 8120639513)) (lf 67626072694859) (lf 3244397)) (node (node (lf 102815008776331) (lf 738667307118805004) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548465) (lf 1062957275339915332) (lf 1548465) (lf 1548465)) (lf 999920078052524192) (lf 6715389541134645952528)) (node (node (lf 100617059377319) (lf 945864782929084430) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058123378647646346) (lf 16510681286) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1085497268139327664) (lf 7527046286976412385308))) (node (node (node (lf 42334217805837) (lf 88521021857818) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780147877691534) (lf 13288914966) (lf 855780147877691534) (lf 855780147877691534)) (lf 121510330785989) (lf 3391773)) (node (node (lf 679959) (lf 108862456938522) (lf 679959) (lf 679959)) (node (lf 12685107371) (lf 135253219033114) (lf 12685107371) (lf 12685107371)) (lf 138003407855771) (lf 3244411)) (node (node (lf 86322065875085) (lf 7748371178268217606156) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377247941) (lf 135254024437842) (lf 125908377247941) (lf 125908377247941)) (lf 136905372803241) (lf 7600977371862391160848)) (node (node (lf 97318121808009) (lf 945837291111366676) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306960629963) (lf 1099008067020685420) (lf 130306960629963) (lf 130306960629963)) (lf 140204310192311) (lf 7822338307344378200092)))) (node (node (node (node (lf 11074183301) (lf 8043591150937750011934) (lf 11074183301) (lf 11074183301)) (node (lf 1053937981860438154) (lf 1098969578476568596) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 114912858300559) (lf 17114816731)) (node (node (lf 43432789811215) (lf 1098966829160628236) (lf 43432789811215) (lf 43432789811215)) (node (lf 1523894) (lf 111063962566678) (lf 1523894) (lf 1523894)) (lf 135804250415303) (lf 3375425)) (node (node (lf 47830836387863) (lf 135251340042282) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 1107978977827700772) (lf 12685058221) (lf 12685058221)) (lf 1810589) (lf 7526956208386795044880)) (node (node (lf 86441664369572614550798350) (lf 1108000966449971212) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128107132035271) (lf 1062977066817650730) (lf 128107132035271) (lf 128107132035271)) (lf 15906726093) (lf 9371657641756916432920))) (node (node (node (lf 84122371432583) (lf 9150566932148176764958) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739125925) (lf 135253218983956) (lf 130303739125925) (lf 130303739125925)) (lf 7583965201) (lf 134156258083004)) (node (node (lf 6420178585566483398790) (lf 725164212334313492) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 1099008059235991574) (lf 134702322458773) (lf 134702322458773)) (lf 14564384969) (lf 3391821)) (node (node (lf 50029859676187) (lf 1062940780652232712) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 882798996593606698) (lf 12819292335) (lf 12819292335)) (lf 778329) (lf 8855139796094808195088)) (node (node (lf 160531650773029) (lf 8707556835206096961550) (lf 160531650773029) (lf 160531650773029)) (node (lf 50033081294923) (lf 945866985710436426) (lf 50033081294923) (lf 50033081294923)) (lf 647215) (lf 8043744270026546003992))) (node (node (node (lf 13624254603) (lf 7822338320538517733428) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 945840589646282774) (lf 1433647) (lf 1433647)) (lf 117661972979906) (lf 3293453)) (node (node (lf 114910844559503) (lf 13288874006) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622839) (lf 127554490155034) (lf 16711622839) (lf 16711622839)) (lf 104576584825608357357895706) (lf 3408241)) (node (node (lf 981871590655615114) (lf 945832893064855564) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1450145) (lf 115462009831506) (lf 1450145) (lf 1450145)) (lf 15906709733) (lf 7600833256674315042832)) (node (node (lf 100066833784966) (lf 1044950571801001998) (lf 100066833784966) (lf 100066833784966)) (node (lf 59928551710789) (lf 1108000970610720842) (lf 59928551710789) (lf 59928551710789)) (lf 204517015191604) (lf 8043555121041219354652))) (node (node (node (lf 1207006484530167821) (lf 725164211529007112) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 7583703057) (lf 129753513033750) (lf 7583703057) (lf 7583703057)) (lf 117112149942421) (lf 3178789)) (node (node (lf 29139004497941) (lf 1062938033081122842) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325099) (lf 1044950572606308378) (lf 12819325099) (lf 12819325099)) (lf 9224371956933029609626) (lf 3539327)) (node (node (lf 121508719730843) (lf 909818393589792780) (lf 121508719730843) (lf 121508719730843)) (node (lf 8412670170696942895236) (lf 16510681254) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1117024664621449384) (lf 9371864802941729341456)) (node (node (lf 8560081976655523119240) (lf 6272586620770541846548) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 114912724033677) (lf 136356019486902) (lf 8043744272225569259548))))) (node (node (node (node (node (lf 1138823) (lf 6862963501421172195358) (lf 1138823) (lf 1138823)) (node (lf 32438747504683) (lf 7231862348601457147924) (lf 32438747504683) (lf 32438747504683)) (lf 130306960629901) (lf 136905775456441)) (node (node (lf 112709673787525) (lf 725160913262510092) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686313) (lf 108863060000790) (lf 11879686313) (lf 11879686313)) (lf 134704470204565) (lf 3162411)) (node (node (lf 117110136348821) (lf 909817295487451172) (lf 117110136348821) (lf 117110136348821)) (node (lf 16845856923) (lf 9003074042152501477402) (lf 16845856923) (lf 16845856923)) (lf 6241820701) (lf 981891931754414110)) (node (node (lf 8117414157133615939732) (lf 891806194103304204) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393151111) (lf 891820489767944234) (lf 118211393151111) (lf 118211393151111)) (lf 15906726091) (lf 6346382606463792283672))) (node (node (node (lf 11208302727) (lf 9371783745845017919518) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 7748398204264028389396) (lf 59926403964965) (lf 59926403964965)) (lf 122609439662223) (lf 140204578791643)) (node (node (lf 1216014783430656015) (lf 738678859104550926) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16443187381) (lf 16510402582) (lf 16443187381) (lf 16443187381)) (lf 999917878962176198) (lf 3547567)) (node (node (lf 84628054252200188107210772) (lf 115462009790546) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548445) (lf 1062958374717325348) (lf 1548445) (lf 1548445)) (lf 14967070935) (lf 5829873768000938803216)) (node (node (lf 999903581619609742) (lf 1108015260101345292) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 128107132035269) (lf 1126035158182346794) (lf 128107132035269) (lf 128107132035269)) (lf 16175177901) (lf 8043555118842196099096))) (node (node (node (lf 110510650499205) (lf 7527055302971760164908) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304007577741) (lf 9002956945263654748180) (lf 130304007577741) (lf 130304007577741)) (lf 14027432137) (lf 140204243140798)) (node (node (lf 7600842271574514024582) (lf 108862456889364) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819292327) (lf 747687708432039962) (lf 12819292327) (lf 12819292327)) (lf 14564368537) (lf 3318163)) (node (node (lf 6107160603) (lf 1062977064535949320) (lf 6107160603) (lf 6107160603)) (node (lf 17114325151) (lf 1062942981688754218) (lf 17114325151) (lf 17114325151)) (lf 1826977) (lf 7526983229984559317008)) (node (node (lf 99517413499013) (lf 108862792384526) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 127557443305554) (lf 120410416455883) (lf 120410416455883)) (lf 13577380161132188794928) (lf 7822131141761518780444))) (node (node (node (lf 13624369291) (lf 8043699252721969889338) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 882795691481792534) (lf 96218744414351) (lf 96218744414351)) (lf 46734814781461) (lf 3293455)) (node (node (lf 7674638256168252850316) (lf 134151224066070) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622825) (lf 1107978977156612122) (lf 16711622825) (lf 16711622825)) (lf 122610245066955) (lf 3228021)) (node (node (lf 15944730714125) (lf 6272586616372495335436) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 137452242387066) (lf 1728707) (lf 1728707)) (lf 15906676933) (lf 7527055287578597376016)) (node (node (lf 92919941079177) (lf 135255500636174) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947084) (lf 1108019662308671562) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443547861) (lf 7822203199355556839452)))) (node (node (node (node (lf 9463472261) (lf 8855211861385427648542) (lf 9463472261) (lf 9463472261)) (node (lf 163831125213227) (lf 765703206050545684) (lf 163831125213227) (lf 163831125213227)) (lf 8707854109071898083468) (lf 1121531563521802424)) (node (node (lf 7526974222789667537028) (lf 765700456734605324) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686377) (lf 1125993373518610454) (lf 16174686377) (lf 16174686377)) (lf 9002984002601856041108) (lf 3309867)) (node (node (lf 954862087519273109) (lf 111061815795786) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094124061) (lf 108862792564772) (lf 4094124061) (lf 4094124061)) (lf 1810651) (lf 954870335869190202)) (node (node (lf 17044242358287) (lf 1107993269868462092) (lf 17044242358287) (lf 17044242358287)) (node (lf 963880284776317062) (lf 127556637769770) (lf 963880284776317062) (lf 963880284776317062)) (lf 15772246187) (lf 6346391613663047041048))) (node (node (node (lf 13356032135) (lf 8043699237328807100446) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 1107978976753958932) (lf 59926403915789) (lf 59926403915789)) (lf 999913480378728590) (lf 16846332141)) (node (node (lf 87420906365063) (lf 108862456840206) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148056213) (lf 127557442355222) (lf 12148056213) (lf 12148056213)) (lf 1108007568553951430) (lf 3293509)) (node (node (lf 119307280490633) (lf 1062964971585765458) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309023) (lf 8707809048879858073636) (lf 4228309023) (lf 4228309023)) (lf 14967038159) (lf 6715317483540607893520)) (node (node (lf 270361) (lf 108861180788750) (lf 270361) (lf 270361)) (node (lf 128107132035209) (lf 1044950575424880708) (lf 128107132035209) (lf 128107132035209)) (lf 15906480301) (lf 7822230218754297856024))) (node (node (node (lf 7379454313395251101828) (lf 7600977387255553949740) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812884109) (lf 135255500685332) (lf 130304812884109) (lf 130304812884109)) (lf 14027399313) (lf 3252619)) (node (node (lf 82209907429036952849072136) (lf 1062938032678469652) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 8707601877799440515098) (lf 3825655833) (lf 3825655833)) (lf 9150562459341049888920) (lf 3514795)) (node (node (lf 120407194837147) (lf 6272559594774731063308) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564849) (lf 909834888009039940) (lf 1564849) (lf 1564849)) (lf 1777873) (lf 9371657637358869921808)) (node (node (lf 1026915284316102788) (lf 1062940781054885902) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8634058124478226456770) (lf 1126015368852095058) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 132506789224625) (lf 9371657643955939688476))) (node (node (node (lf 24740957921293) (lf 9371927876426256826426) (lf 24740957921293) (lf 24740957921293)) (node (lf 792729753094504590) (lf 135250936365078) (lf 792729753094504590) (lf 792729753094504590)) (lf 119311307530437) (lf 3424537)) (node (node (lf 221205) (lf 91270270894106) (lf 221205) (lf 221205)) (node (lf 67623924883483) (lf 945864783734390810) (lf 67623924883483) (lf 67623924883483)) (lf 138003676356763) (lf 3449251)) (node (node (lf 51129237069837) (lf 7231862344203410636812) (lf 51129237069837) (lf 51129237069837)) (node (lf 178126521466949) (lf 127557443043410) (lf 178126521466949) (lf 178126521466949)) (lf 15369543845) (lf 7527109330774125920272)) (node (node (lf 101716168335497) (lf 765693303332192276) (lf 101716168335497) (lf 101716168335497)) (node (lf 121509793849541) (lf 9003074072938827055186) (lf 121509793849541) (lf 121509793849541)) (lf 140204444672215) (lf 8043618171436002656284)))) (node (node (node (node (lf 10000375941) (lf 8043564129339985739806) (lf 10000375941) (lf 10000375941)) (node (lf 129205167055019) (lf 945847191145693204) (lf 129205167055019) (lf 129205167055019)) (lf 5302214671) (lf 207815952777274)) (node (node (lf 7527046286980976582788) (lf 945844441829752844) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12483739828) (lf 1062957271447273494) (lf 12483739828) (lf 12483739828)) (lf 48934106587159) (lf 3506491)) (node (node (lf 3691192343) (lf 108863060975658) (lf 3691192343) (lf 3691192343)) (node (lf 12685107373) (lf 1062940782531280932) (lf 12685107373) (lf 12685107373)) (lf 14832803997) (lf 6346364587667236257808)) (node (node (lf 52228882915343) (lf 1107996568403394572) (lf 52228882915343) (lf 52228882915343)) (node (lf 119310502125765) (lf 1044950573680050218) (lf 119310502125765) (lf 119310502125765)) (lf 1639371844329504812) (lf 7822131139562495524888))) (node (node (node (lf 40133852274697) (lf 8043735266125826129950) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292621) (lf 909835986312708116) (lf 97318390292621) (lf 97318390292621)) (lf 5436465229) (lf 137455329968316)) (node (node (lf 96217938911367) (lf 1098966829294845966) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 129757942218774) (lf 134702591025301) (lf 134702591025301)) (lf 5973286937) (lf 3244363)) (node (node (lf 1269787) (lf 909818393321357320) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 135255500816420) (lf 12819325103) (lf 12819325103)) (lf 14966972575) (lf 7822122127965194256400)) (node (node (lf 1319065) (lf 6051225688587089690638) (lf 1319065) (lf 1319065)) (node (lf 8560262142083443769480) (lf 1099005865581510724) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8523751503) (lf 7822338305145354944536))) (node (node (node (lf 9597722763) (lf 8043618181331607306286) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 882790193923571734) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6107603027) (lf 3547567)) (node (node (lf 114908697059469) (lf 11141390358) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639157) (lf 108862792482842) (lf 12416639157) (lf 12416639157)) (lf 50033349713947) (lf 3309933)) (node (node (lf 120409073901723) (lf 91268860526604) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548449) (lf 1098986072358944836) (lf 1548449) (lf 1548449)) (lf 1925349) (lf 6862963493724590800912)) (node (node (lf 819750800968704134) (lf 127556637540366) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8634058124478159274122) (lf 1099008064738984044) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007157) (lf 7600833263271384809500))) (node (node (node (lf 1206988891270283277) (lf 725157614459142152) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1450033) (lf 111061815083030) (lf 1450033) (lf 1450033)) (lf 134705007206611) (lf 3473693)) (node (node (lf 679963) (lf 909815645750247450) (lf 679963) (lf 679963)) (node (lf 12685107355) (lf 1126008768829538330) (lf 12685107355) (lf 12685107355)) (lf 138003407790235) (lf 3277179)) (node (node (lf 103914386186389) (lf 765703205513674764) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412670172896167502018) (lf 1126015366704611410) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132506789159081) (lf 7822338300747308433424)) (node (node (lf 128104984289445) (lf 127553281114132) (lf 128104984289445) (lf 128104984289445)) (node (lf 121509793849485) (lf 135255769809004) (lf 121509793849485) (lf 121509793849485)) (lf 139654621749462) (lf 8043699236229295472668)))) (node (node (node (node (lf 13221666949) (lf 7527091324072197799966) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578930204810) (lf 135251071500308) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 114912858267791) (lf 17114816699)) (node (node (lf 43433863553039) (lf 1125988426924900364) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 115462009143318) (lf 1482805) (lf 1482805)) (lf 122609976631495) (lf 3440961)) (node (node (lf 3691241495) (lf 108864805806148) (lf 3691241495) (lf 3691241495)) (node (lf 12685058205) (lf 1107993271479074852) (lf 12685058205) (lf 12685058205)) (lf 6376087583) (lf 7600743184681767469072)) (node (node (lf 86441664369572614550765582) (lf 1062977064804384780) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912455614601) (lf 1099005863836680234) (lf 114912455614601) (lf 114912455614601)) (lf 130307900154029) (lf 6420223625954293252120))) (node (node (node (lf 110510650499207) (lf 9371927861033094037534) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304812884139) (lf 1126008768426885140) (lf 130304812884139) (lf 130304812884139)) (lf 14027448525) (lf 14093889002893577273406)) (node (node (lf 7600770206283894702214) (lf 738678859507204116) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002857885867424645268) (lf 135255768793110) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16711885015) (lf 3457357)) (node (node (lf 3959660571) (lf 135251071401992) (lf 3959660571) (lf 3959660571)) (node (lf 12819292319) (lf 108863061016618) (lf 12819292319) (lf 12819292319)) (lf 106390194915959185433296928) (lf 9371648630159615164432)) (node (node (lf 160532187643941) (lf 747687707626733582) (lf 160532187643941) (lf 160532187643941)) (node (lf 1486237360290627659) (lf 127556906434634) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 8523472943) (lf 6346391615862070296604))) (node (node (node (lf 10403045515) (lf 8043744285419708792884) (lf 10403045515) (lf 10403045515)) (node (lf 3154468879) (lf 127553683800086) (lf 3154468879) (lf 3154468879)) (lf 119860996235458) (lf 3326221)) (node (node (lf 97316510998665) (lf 111061479538710) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622761) (lf 1062940781860192282) (lf 12416622761) (lf 12416622761)) (lf 121510733439179) (lf 3457393)) (node (node (lf 981886983952629915) (lf 127552744243212) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855787295642878112) (lf 15570878630) (lf 855787295642878112) (lf 855787295642878112)) (lf 16443580645) (lf 7822194185559232315408)) (node (node (lf 100067236438150) (lf 9002956941965119864846) (lf 100067236438150) (lf 100067236438150)) (node (lf 42336231399437) (lf 1062977068965134410) (lf 42336231399437) (lf 42336231399437)) (lf 16712114389) (lf 9150359765465805717532))) (node (node (node (lf 112709673787531) (lf 765700456466169864) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702701) (lf 134151559610390) (lf 11879702701) (lf 11879702701)) (lf 134704470319253) (lf 3195173)) (node (node (lf 46731190542357) (lf 135250736005146) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325083) (lf 1108000967389495322) (lf 12819325083) (lf 12819325083)) (lf 9224362949183415074970) (lf 918841536031588368)) (node (node (lf 103914386137229) (lf 945847190608822284) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412670172895966150788) (lf 1099008062591500396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1080992018976014504) (lf 7822347307946563190800)) (node (node (lf 8560118005452542083208) (lf 891797398547021844) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 130306155323533) (lf 139654554370230) (lf 8855419025868775440412))))))
set_option maxRecDepth 524288 in
private def p25244 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c089437d86c20df2365c05f18d51b1e03386f68d4f12d4673404185ca010209ac01102691a6e00a8cbc8c7f0b7c62c4173835a05ca0b8c1ad02e1171e324863e81a306c406840cd836203320d7c64b0b8d04ae0d7812a824f06bc0934129835e04a234cc6a70d3119ee367867a8cbf1a6c32f465d8d8e197235fc6e10d7d1af637c86bc8d871bec36146c98dda1b5232dc6ed0cb51a8e37886e48a7f1b2c29f46a18d9214fa1a4c6a306911a46350834883570d84348419b8356066a0cec1ab0339033e0d880ce833f06ac0cf4cdf8a663382637c52918dd336e0dc8cde998f006c6634cd1836e334265bc021196d33661b08cd884270c5c1094cd786c2335a662c1b1198932b60098cac995f0d846574c7386c231ca61ec0191879319e1b08c66856b007415a40eb837203aa072c1b901c903a60dc80e8830f06d40c3437b86c20dea073c1b901cd06160da8184831306d40c443d386ca0f4a0d3c1b3034d06960d981a486f30d841bc437f86c20dfa22ec36708b9116e1b3845a86ef0d841bb438f86c60e3a1c5c36307150e361b1838c88bf0d9c22f43cf86ca0f3a1ebc36507ad04ce0db813287a30d941e843d586ca0f520d1c1b30345329e02d8d00988f0d8465346a5836e336a34ec069188d195e1a4853f0cae1a9234ac34905e21a5434e443386921a9c352442d805a0e4213ac4330a8a10b2137c26f069e09d2685c18f10653426149810a9a0f007c0064d0580c2099c01580c6999f01846674d0380ca0c0c110446186ce1182680c5890482087a67fc2670056077a67ec061018d33ee0078c8499f311941b646678d8e199a37bc4f307ad1b6e36d86f699ef004c014800c99eb009c0064cf3844e083a678c021039d33be26d83c499db00640e747d190961f44038875699d7097c1064ce984be08423b4c1e7039d1d9e3b3877501421d1a02ac0550e9a02843b44055813a027c40b405380aa00040294ce7835a03fc169812a8bcf179c2ad43b58a56191a09ac12d02210106020813487670ecc2a783b499cb0c9c31d4c6f887e31ba671c4470a1a1552670c1b7034d337e22780e699bb17ac28a8638831706d40c54213842631d2653c0150ac2329a66dc2db19a133662b3837a99af159c1bf4cd58a8215142064bff897a14bc220855482ab00442a68541067206940d3815517fd31de00e8c7699a70d9c23f845e99a31304099437d86f20df42b3840c999f099c1104cb5873232d264dcc9b06d9333600b8ccb80b60032664c0170221331e1f9805d011d19b6367866c998b09f421e80cc998711640ae4cc18022003265dc55f0ab521be2c7855a9007016464b47f186c600541cd837a829321bc40187f102921f3a437ccbb104e04f44374cbf86c6156a36fc6df0b8d32f61cd804e9977050c09d883e997315ac2ad47e185de083a3b1c7e10e7e01d43b147e180e201cc3f04cb78ade0df2377c063001919be377866e8d3f1a7c1a44cb58ac215ea659c1af02560344334c66f0dde19a233ac67502e519c63678670993f018c64f466b88c60432329c6530cd519e637d8678996301a40064caf803e0dfa656c1e7195132ae02e800c995315b40e84ca7875a0dea652c36f192332440df4ca380c22ffa650c05f193f00ac0064c9d86d6326e64881bc9933006415f4c97802e003264ac067001919f664a836e8c9b193433e81c0992b1ac4649c6850381324634186af8d8e1aba647c1c303f53236181829499170c1c14e4c8980be058a643c30702b5321602c800c99070f7c11280cb0eb5320602f800c98ff0a840e0439186c60e420a8c151001931f602c809098f706d418c8c79866a0d7a63bc56303a131d613f82568da30d84220852918e61b442aa83c709860dfa639c50b0a1a0dfa638c8bf06bd31be1e3842a8da31104368855498db0f1c2064c6b80ce10ba634c36106f91b461cb842a8d9b016404646578cae1b4233ac53f0cea1be436546938df21a4a32ac6550d9a14fa360c6cf0d81319e2b0837c852f0b1c14b4c658602318e163829c98c315e43094c5f8b0a16c262ec58d0ab5316e2ae855a98b30c74143835e826306dc0984c578986111c1b883b898ab16142ad48c191820d7a485c90b06bd314e017800c856b0ad40f281d098830d846204c51898e1bca627c2af02153136461835e98970f04609cc13041d31260db84cb02691bce0db81348cc7198c37986b48ccb1bb43324c4786ca163c1eb4c458b1a311234ac6fb0d293116182822087130d8c1c44c438df219d236fc3490dbe1b843504c4188fa117a37ac6ed0de930fe1b08399071130f602d823b011930ee2b6855a8da71bc4369468b8d0e193436985988b2b193436985948c9f193c3454c2184ba0842348c05718411946328869098731a441b586510d6130de1e28c3598260842619c6f30cc530c600981ce985f00740064c2d802a2ffa35bc6ed0d6d1a16328868498570d9400d83f306fd30a60e08c27983e1a1a612c46506dd308e1cc857a9843006c0064c1f8de219f232cc6f10cb1307600f847d0225306e02b80c098331ae41e24c1787ba0f0c60acc0706d5304e34786b98d8e1ae2608c057181f00b40064c0d87ba302e1e18c0986de301e35986a98de21aa2602c22f07c6300e0b3807c9803015c5ffc02500192ff602b800c97f70f741b7468b8d16083a5fcc6ed0d15) (q (ReplayFast.packedGroup 6 0x8ec00c8ced05be074a75bc46108be12ec2564eb5805e0e32759c44d0ba53abe00981e71d5d3ac628985549d5f073c18e81d09d5b07a40e78eab80020772754c02f07213a9e03483d29d4b079c0ee4ea3887e10ba656c01319593a862fc85ff097e184a74fc5350c893a7629a86469d3714a429784609d3313c42304e9784420c5c10e4e9583e6379a749c4bd19c53a4620b83c49d1b00bc7464e8f85ba381c3094e8d83b63a1c1104e8b87de0e5c2aa4e8980d2163c0178e1903b63a1e10e83351d0b0b6473c4e83844239e410e4e81867e14cc0d34e7f882e0f1473ec663015139ee19c81a69c3b163c70e4e79850e0c5c1af4e7783d21602736c02b1cd939d646a887b1ce306e40db8027002639c2739c1b3036a0c0c0ad4e7183ce012a737c1b9036639b2627c01d036a06dc6274e6d84ce02f2735c01f021939a60da81b70219399e22182850ba5068e29981a29ccb12ec731c52f0aa9398627883d49cbf0f741e04e5d867214b40ab81a4830f0c8c0c34e5b8be6365a72cc4a908fe04ca72bc31d1be30c5c14d4c6185ce31823e9c0c5018214cc19f8df08eb30fc46f147318e6201c403a87588e631f4c03987309cab166c2e8417f82fe355600b810a9a3f08a46aa8d1f0419394e26686129ca3158c0e64e4f89e2117a6bac4051ae9393602d821d066e087a725c51708bd3926286851308bd391e04a808f051203a2722c5490302390e23c8e418226043417086f29c7f161462d42c583e20b140ee42398472087271ec1c3053138ee32781c09c730dbc71bc6af0dd13246648836c9c6b108c1eb48678b6e16e46a6484b8fee20bc09d8866901b13d40ae480790961f5409d880882871efc4068143100d38ce04e809b1a9938c62c68309043d19de0b98cc50ca619da717c00f190937de2c68df69c5b01940b14e2b89fa117a714c4db05de30da713c05b0121389601781dc9c4701640ba80949c431b242cb4e1f80ce13cc1ea46678422199c0544e1d80d2087a70dc08701d5386603482209c2f103c1ea4e1588fa1172709c02f071d33b611d8cec9c23007c1bd476980261da233ac02d071906b60d6831300ea19d234dc0290d35383e2b38e0498ff089463f4e0d8482102a705c42f071938261b38e078aca156a6a6cd4d078138162c4855a9c0716246f24e01844a08326ffc6db0d1937f6014838e9bf700a46604d199a32083a6fccc190d1d37de0328309044137d61e384f89be703040628df180be06926f7c02b035537b6010829303a537ae0f38de69bd3161c02e83f907a5379e01381da9bcb15a42ad4de38b0e0f4a6f0c2dd0c2106160c28189063e04426efc3190311377628584fc9bb70c8c12b4dd98aae0e841c784bf0af5375e14285d09bab00bc0ef4dd3898612ec1c44dd1872615fa6e7c0c7017e373614180ea9b9729cc0768a109b9314d42144dc791c60d7a6cac4631b293716157829a9b330a6c6328db91b3215043234dc389ea11826e0c0f314e536461ee8d90990b0d9c6424dbf86ce32026dec1a5018d36ee18e827f06bd36e6316850f1b3136de44b835e9b6b23e41af4db389a20f0a6d8c2b103a536be23285dc943b119450e4dad87c60f744bc4dab85520be26d4c28b0ba1369e002855a9b4b110c1c64da383d2076a6d0c2b10531367e35986a917f52ff600c8bfc9aab08a403d49bf805e00b44df4d4d9aaa1aea533c02f005a272a503c3ad1a99025e50380ed14cd024e04b80030125367622f845d093235e26cdcae901e62a426ccc3210c79365e16e860e9b2b134422f447788ee117a64ec39303c23272327c64f0d01364e57e80f3155d36461e18d8f89a2117c231836e9b1b0e741d08d7908c2117c24f84770aa9362e2b0839906f5362627a845e9b0f11e422f4d8588fa117422f837909320e546bc4d838d1e347635786b906d634741e04d8194ea35fe0768a129afb0b9c3074d7b8a6211826bcc4e109d215526bbc4bd08b935d600d837a9ae7145422f4d7188ea117a6b7c47b08b9115e22b836e9adb03540464d6b889217426b4c65d00f9359e18386fa9acb110c2e84d63897e12a26b0c0f5135d357e07a8a909abb07b40ed4d5b82ba06d40bd85548ccf199c3474d59805e35226abc36b00f6197c3584d558ca208326a9c395071935461cc838c9a9f03d453a4d4d802a319a6a5c43f06f519ee33d83488d2f19ec34b4d4987320e3a6a3c57f0af60b9c6a2c4bf0c1d350e07a8a62984f309c1064d4186c215842ad4d3f850e07e269ec179004534ee1138d209a732fe41064d37877215142544cad83ce072a15dccad03ce0aec0ed81dd067a0d7a17cc2f9053531662b78c589a6b112c0744d33899a044215cc2b903a534c628e83270315297e07a8a5e9a5f0bac1074d2d83c6076a695c33f034d34a61f18d27819601ea692c2b318d5348e07a8aa09a43083c0e086e185d61b8268fc65d0d1d346e0ef81dd04ba078468d4d1d872610441c64d1b841a346661381bc9a2f1a0c3478d16982b30541e04d17837a083468ac1e104ba076a689c059003634461b0800c9a1f0d8465c4d0d81ee340607a8a5499cf0ac46354ce18ade00841bf4cbd84520f8c2cc4c6b860e0a6a62cc02103a51bee02c817502c11be61cd802900991bde1f183c08de3006464246ed85ae0b32372c0f514f51b8614f829a8dab0a7c0e046cf82ea) (ReplayFast.packedGroup 6 0x18f42ab85c10a8e154c21480b5032e0e64794857b03aa178414a419791e223dc47e81b90366154c2a688f308123c941ee87471116064e037886682d323f447d88f111ee17142a683570c7a170443a8547036606a42a9835d06a206dc3cc883f065a16e42db881710660f140b4827108521acc40e80b50da6178465e857b11160e6479241918a9a0d5c31d412784ba06e40d98411024d05b61ab854d0c7605b401981b3036a057c0c8416d82da00cc0d981b502be151c0dc83570aa60d7431685d10b161634412883511e210a4217802d0326206405e820700ae095c407419391ee23f40dc81b5016a064c1ec83dd1eba3d7c479419387821654359416d806606cc0da815f0aa615341ae83510822064431685d10b16163441d88410b7e23dc40c83bd04e205b441841918aa60d742e881b306ae1534384818f8c7a3da447d41278186049a0b6c40d00ae3c720b5c1b3036a154c1ae816b0ba21f320b5c1b3036a057c01988fb0e060d5c2a6863b0c7a3da42d987ce82d30c341688694824f027c4524033824e052c019413f997618f2093c033036606d409381410f81049e0a38033827e154c1ae8575036e04fc3da827b10da12e416a86a70e2206d43f781b90ee606cc41181a906ae15341ae827d087a18ec31e8033024e0c44189816902da216c4268cb30bd200d442281c318ba094a019c711036e1ed40dc87730366208c0da8333032a0644198832f0292033c42b88611ed200cc01a8ef71089049e0c9843d04fa195c1a4816b02de19b43388cc5031e049a0c9c27d0332065c0c983490cda19c441e427b8d4e04fc0db87b506ae153413d82d108751a9e09f855306ba192c2bac5d110d509ee09f8865100a09ec0db87b5036a1fbc0dc877303520d5c2a683490ce215d442280350d4e21a42ef863c8aeb04fc432880504f606e43b985750dfa10f443548658366208c0da8333065e05240958860900b06d409f87ef06ae1534188843b8876216a37ec1b70f6a06d43f781b90ee606cc411855103520d2433880d110ca31842ef88690a0e12d407f86570326049a068c6710cda12dc068427b83721dcc13d827d108a15d443542d38aa206cc16982d1100a20742f28c608b8f1bf42e345ef8a8e0d442f78646865306cc0da8329065a208409581488877178431e412b8a8e0d442f8864681a300dc21d812b02ce034209fc13f1ecd3da630d8cba9ecf06cc0da87cb828a1f2a41eccc502ce049a400c801027620f22eac1b3036a06dc3cc813b0f1915d62a9835d0aea17527b2c54d06ae19ee30a863a833f046c167867b033d3d8e2a3855300c201a42174f61837206d41ab835d04a6096c02d8f5f8036023a7aec8f711160f8c47e410182020dba7adc27f04b5061e28881869eb30bdc14d4f5785ea0a6a7aac22503793b5e7a38ed69ea7099c0ed4f518a2206227a7c53303493a9e2c78ea69e9b0b8c2f286129e97131c2444f4987e20f527a3c38f08820e427a2c5850c593d0e1ea843f07ad3d06154829a9e7f00541bc4f3d84520f8c34f4dfd873637f279dc3031b893ce623181129e6f0c0c70e4f358026328a799c4f308c13cc614d82d705393aee1f983d09d0b16242b48eba99530cd40e98e8519513cbe1cb8c689ccb10fc72484611cca117a796c46f18cd32de1b08cb69e570c04164829c9803003c60046978eb214a41ea42f386560bcc34b819c9e530e642b0857e9e4f07a42bf4f25837206d41ab85530a9a0d7420480931e42094a791c22f03793c860dc81b50032023a78fc2b119513c760dc81b306ba0d4406180bf005609b278dc5530a9a35042ad855d081d3c4e78989269e3306e40d98f17805a108c05f4f1588da0a842ee4f1389e623d2609c017011d1a7e60983c282e305c40cd86790ce519be093866f0d3d3c4616588d09e1f077446b4f0d81da236a785c0ed110d3c26231810e9e0f221c07688889e0b0b6c0ee4ecd888a3b32781c2df05ae0772780c019049a074a062c2af18ed030e061800701893bfe17b835e9dfb056c77dc5110315355e1d28029071919a614c8259862a0a7212ac25506aa0962257c3df1aad04a61ac835305ae07440e5856904ad033e16a84b9025219a406744ab895e150c2554ef986c20d9428c862f08113bde16c828103aa080277ac539034d3bce0ef81dd05320a7419b828105be0ab41af4ef1898612ec1c74eef805e13fc27e85291ddb127c1c84eeb8a82152c2174245849609141af4249848609241af4cdd86423372774c5871bc93b9e031842307a53b967598da50ba53b8e0178eb5072212f41dc4e67850a399c7598eb49dc314a42184edf83ce004c01385631b4607443b48edd83ba0cf416b8dba9db715bc0e84ed98c6e18f42a0850f0c8e18b276bc3b9071d3b56287863a9da70d0432241c5800207140ed4ed1843a001c0ed4eab83d2158c17182dd1d560742676c23b19d93b3e11e85690b6133b610e821f1c9a33b2766c2830166039a765c23b047a103a764c58f068a0cec70c4ec78992131465b4ec58b1e0cf419a8e189d3b0d1474e4ec18b1e3a9c34e838d07223a4e2938e929d73112c0754ced803208ec6768eb91d82074a761c065043d3aee0038001043e08740e781d31d760c547614ec1862a3b02761c3371d830a041af4ebf8a36062a75ec51703153aee0e982df039d197e32f86d89d73))) (q (ReplayFast.packedGroup 6 0xcc0da8439087a212c2d28198842b04940d981391045067e13e843d0dbd066e21c80710a7e1af41f34199836606d43ff813b10750646092886d036606d440041738b0a16a42ad416b837206d43b080710fb904fe0dc81b310661e0404d8858824f128c2304125836606d40af88ef036606d40af829d059623fa080c3670ab502d623d845e8067154c0da816b037202d411181b302be00cc47e810111e2089c4768019011a017402b8547024a10bc0da80b5044605ac0dc81b302be00cc47e810111e2089c4768019011a017447b809307b20f0435a8c3300ae22940938771040e029a092c1b3036a057c019816b016a088c0dc88fd020223c411388ed0032023402b88a500ba105c47b40b582d601b40938101016a06cc0da815f006623f443a81b903520d5c1ae81b70322094c09f83d91e42017447b83db07c20f74479856f03321cec3928773061e0cac0cf81730f0219cc62185250cf214fc47a819b0fe2049443e4199806606cc0da815f02d604041ab835d0322094c09f83d91e42017447b83bd11fa0f840368127016a06e40db819f0e6a1c7c0cc8770833f04041ab835d0322094c09f816b07b23c8402e8057033b151c2a9842e83330cac28f830f02e619cc33c8115033504fe080835706ba0644129816b024e00cc0d981b502be06e409f876f0ef63c84399805d046223da09fc3570a9a04fc31d416d8aa615341b28361081104fe0b68199024e06e438081b3036a057c019858b027e23ea0ccc16d032205ac0418101036606d40af803311e223dc1e186bb0ca2083412e81b9036605a40cc88a482db04040d981b502be00cc478816d11fa1a2c107416d816a147c30a816b00da049c01981b3036a057c08088f1037206dc195816d0e261414187821502e505b601981b3036a057c0ce88f70b1618b40b688f6833b04041ab835d0322094c0938033036606d40af835b0372154c2a6835107761024118819f033a140c26987371b6a11ec31e419f837206d41ab854d061a1cb4158863c833b08c405a851f016a0cac0938033036606d40af810111e223f443a8547037206a42a9835d06a2067433c85d10e7a05a443385c30b8a067c39f86a10e5e191c25985f50e71067601981b3036a057c08088f1033a02d2118c0b50656147c0b5806d006606cc0da815f020223c4282830f02e619cc33c819d82d206720c8c16b00da049c01981b3036a057c08088f1016a06e404987570ec21ca41ec832b0a3e0644282830f02e6185410ac6730cf21b0c0ce816909b905ae0938033036606d40af810111e223f40dc83570aa615341ae888b04ae08a40b5840d1eba1d6a0b5c1b3036a057c019812702020d741ab825711fa23c4445822903721d5c3b081910c2a1ca41878505016a147c19583bb09ba1b1434c82f0824f00cc0d981b502be040447e812707b205ac47b823100ba0854445887d07ca23cc62388fa84630f641ab854d07aa162c31d421580ba018c44580cb114905ae1ec81b9036a0d5c1ae83bb1eba024c0b58252824f06cc0da815f006623f408088f1024e089c0e1c8ed02d7234c0768c4f1179049e01981b3036a057c08088fd02d623dc47885990dae1b6435c86510782049c106418f80c63c6447a416b836606d40af803311fa0404478818f114a05ac03181b9036609740ccc0bd005623ba0c7c033036606d40af810111e202d447e809b02d71a2c106410182020d5c2a6867b016a063c0d981b502be00cc0b581990372088c049888b038601bc3fb851f0fda23f4118820512020bcc2c6809d043e3d8c3f941c39eca06cc0da815f006605ac0cc818f03721bfc47e82230126222c11788ed06ae15340e14101836606d40af803311fa05ac47b8199016a06e408088ed187a222c2cc86d70cba1ae41e0807b082206cc04e88a51a0a23ba0e1c9010b1a30ec31e410186ae1534080863c832f157c301857a8203063c0d981b502be00cc47e816b11ee06640dc83570a9a06dc31d85990dae1b643578685032e23cc5fd836b037a0704231839303c20a7c029810f10fa22f401c81010e65065e2c68d0e831f15340b585530812063c2b581b5081a006c0dc805b011a06cc0af803306c2156c10a88ff11de23d41658dd4831f15341ab863c82d706cc0da815f00660d5c2a6863d0b1e0d942ad855f11f502d601981b3036a057c0c880b502d605b61b2854d06ae063a0b5c54d06ae18f405a819102da06cc0da815f0066154c0b588f1033223ec0cb8f68833323dc47e81b9036a0f647ae83dd012630f47b088f2832f3be4382416b8c3615341ab863d0b8223f42a381b9036a154c1a8864711f6157c301857b032e05ac1118227045223b44458c3b1df2024a0cbc8f711fa0f746a088f282d7081447b855302d205ac45280571e3a3c941cc8dc88327097405e416b83660d5c2a9854d06ba103412b880882d3105c12f8d4c827f0d5c2a6813e816b06440b6816b006606cc0da815f0c5a162c2c68169104e16e405a881282d306cc0da815f006605b40c888fb06ae18b42c6858b0aae18540b581b906ba0d4418781690a0a16cc3a7819304e2026433b806d00de095c408419391e206cc1ab835d1036097c10388a511de20440158da304a502d62db88f111ee06e40d9835d06a209c405a87491e3a015c4458f5d032502d61ae835104da09c447d854d06ae) (q (ReplayFast.packedGroup 6 0x2002436c227041921ae6cf8e5e906f20dc2b2855d173d21a643489e30abe27a2434c5650aba2792433c3dd1a392196111806f043a0974051486189460e4242dc85b0aca15745e9485b97a2157c5eb4427884e107c2aa48599a3a1a0a42bc4f707a9066e284819a8d171a2c2db484d893a0e8c1c743c787ae0f1c1e941838306043a425c5fd108b0d0474f43c7878e3ad47498ea8908312741c7483f85ba184a41ec33903491ffe3ff856b0ac2159c5fa483b8a86069a419c8330ad215942ae8b34906320c42b2855d157120d641d85650aba2dea419c835106520c64188ab690772de42af8b7e906f2e742af8ba2906b158c2b68bf490672ce42af8b32902f205c2b2855d17d5205e40b8be89063157c55e4829905215942ae8a4c905329442af8a4a904f209c2ae855f17c9209e5ef856517c1209632e8682904708a410748218aca15744d0481d845e324a40dc5370349206640c855d0abe2c1a40ccb030aca2c0240bc55f17dd0c8e191821e9027012c66d8050901f119c4074811930215744c1480f88ca28b2402c4f707ad20061138d168fff1ffc5dd855d176d1ffe2af856517691fde0ef82d903b51fbe2ab826719fe12d47438cce8fdb076c0ef82d904051f760268c9d00951f3e0ea87cd8ef6012a3e5ce210d591f06141835e8f6b0b2c2fe4781868606923bdc1310266132c02747738a8215242534407880e15523b8c5291bb91d6e1c984111d691a2e0178d5703e6379c0ee827b0d1516962d289dc8eaf05d4086474f8aae0bf414e833d04411d2617a831d043d1cfe0468d3501291cee18e82528e730b8c309472d85c21c4626086f28e1310c41e94707836a06e4046470585960762381c305043d1c060e086ff8b321b2434046fd867a36ea0c0c18101291b8e2a784ac8b430fb42d046df88423bb236ec335066e375236cc54b1dd63b8a363c6250d8d1b4e24c8ef108b91b1e18d86388d8b0f5c7a18e628d8715042a184928d83152c2a784928d7f009c0ee46bd804e38ba35ac343034d1a860db81b502151a2e1c0868b0d411a9e289850d08b51a861c08d650b051a6622e84610a16124a34bc4990742384a34ac8a30d2703b44504691868a1912345c2850b0519ee2b985f8849f093c123835e8cf317f42fc84c10a62129a339c27b0b0519c616582988cdb3b4c2fe46579ac2275229dc53b13951956285851307a916ce2d989de8ca711742ea845e8c970c1414d45ef81ea26d22eac5270959171e27883e11cca0f5a2e2ce8f0b87131422e45bf8a1615522dbc029074a0e3a2d9c0f513651246181829a891f12442a4848e8b5f128c22e45a79a5e0a6a2d2c0f51361168e1138c2919e516861fb85548b2b3a4c1eb457581e626f229fc6f3189213041c4453d82163144089453b81ea26aa0d8c0f31149066e0d8819a8a4b0cd477f451f898239620d6c50903590aee01382ba8a0b01646ad419f8ad2067a281c56d195114061ca8e8a89ff3a346ea44dd802e3912269c01f1b0904a616c812889730fc434b44b79d12375225ac02b1ea512ce2c38f4883ff15ac00f848718d107f60ff835903f910f61d58f2c887708f4742443980c63c5a219c0171c45106602e8eba882b0b6c09943e784fe39521f0c58b1cc10f6e0138ea4877b158c756434980c239ba1a3c22904190cce0308e6c8663158c73b432f860638b2196c3670d8d01060db804082e7163c0b9412b8ad204aa092c33b02490ca619f8f4e862313147a6430d80c63c62179c5691e010bc61a38ef485db39c476f42d580ca39ca169c4c918c10b461748e5284fb0d84763427b897e396a13cc5671ae908ce0328e308463163c70c42158a3a33920d7c36510dd067e2c4823d039a074c0018013043a3bdc14c4199839e000c10f4191888a039a0b9c06907a9052e28a863a82933c0c14c41438a02150427f41418a1e18e2095c019049a073a092c62b01a314ac32240cd8aa20d6c2a9835d04023aa41db4033824a00cc0a58033024a05040928033036606d40a387c0806706d401987ef024a06cc3e54033824a08542ea813b025605cc0688329032212e40d981b5065a052417681b90e9a0c3c01985930a8e06a42a9819f033210f411881430b5e20bc0388509035e1b8c33686c10caa03341f3841501320eec2178832835f06e40d9874d087a06ba118c43d00de08cc34986dd035d067e0d9870703721d342a381b506a216942d085a7105e024c322807118ba223a0b9c1b90366049410a813b0e9a00cc0da864b033216942d3882f012601c4438412b837206cc092821502761d3413e8199006606d413c81430b46166c383855a81a306cc092821502760c3c2ea81a9036a0d5c2a680d10a7a12cc25a84b9096e20e441b8191105217bc16981490866171c30a85df0c7103460d98125042a04ec2ea80d1059e0b54168882103222074095803306ae15342f08f450c7103460dc81b3024a085409d874d061e17540198593035206d434883490d7e0344118827b02e6195c284884b0b4a067c0cc4173824a085409d81b3105214ec04c81b3024a085409d870703721d3401985930a8e06d42a98351083220cc217843107760e0441c8521029219140b9882f00e20f9a13dc1a9042a0c3c11886910ca606e40d9812502761d3401981b5019a01bc03881430b5e212a118c1b90366049410a813b0e9a) (ReplayFast.packedGroup 6 0xbc7a48f4c9e9f03d44414f4d80d20d94006802f05aa23ba7a4c0f311ad19ae335836e9e8b0b5447a80f311b93cb607988d49e433b1c1b48e0d8aa6153470684089e3303dc4704f1781e623ba12dc35706ba096c2d681ae9e0303d444b4eff81ea22ca460c01d11813be62a984309d8f020c2a6855306d2102c1ae835704a2095c1b2859f1bc93aee185829a8ddf0d9437748c1857a1a820e4c0ed01de234a0b6c35b06ae0d741a888c081073aec0418369049a3c94763816d011615442a68ef91dfe072422f8c3b09253b4e01985510a8e06cc1ab855306a23b4a0e4c369049a3c941ab835109e613c4185829b0392156a77fcc4f1d753be61b48edb0aa206d42a681b70d42043415e84889ddb313c76dcedb1da222ea76dced101e22382768c0f501da232a763c5510a8e06cc1ab855306a20f2c2c58eda9d77020c0458ec706ae0d7412983f91d753b1e1b4822307b2154c2a683bb0812102c12682410b3e16b404580831d8e314c7768ed10a8e06e40d9855300563bd621480be9ddb314c2ad80090776151c2a9835d06a210a478e827103b607840de86830d02245c35c8bf907863b7e10784d105d600ca76ec8d902d2228a76dc0331da714141854ec78a9a154c1b483bb0816020c204824107b20eec2a381b90366154c1ae835104da3b1c05e80c3005a10a2763c2231d8d3b464818169114d3b1e1ae835106b60d5c485816911511f760dc81b70fb93aee487892518a70d8c62942d3890212142aa427d84fa0b4c1cc87391b491bbe01286ee9d630cec1854eaf85ca3342756c2a305313a962b085809d2714bc2544e8f890e15ac2f643439ce6077c1a1835e9d1b0ac42b685ec9ac70f7c60543398672358a099ce6102653a2e0108da51cf2074a12cc2cb04b219c2744c4f308bd35ce230845f097614bc256463d859639ca31bc6370c7a13846b94e87895a1a62742c063018d39de0ef8027040539ce0ee828103bd39be0f582631bcd39b631b8ed508ee18ea732c31b061535ee32383b51af5398e17082989cc31304263845c9b93131c6e44e5f8bf22d5c72dc4bf0e7131de0f48c769cb30a340754e55897614542aa4af780b2017427e44d9864218e226bc4d715da13645de44d789ae2f3c26d8aee89af135c26a8af6992b0d9464a4e53863a0a6a38dc7190e2e081c38d47c1867a1f02722c56f039d38c667a82728a3b147431e4d2f856234ba6edc2871bb538be28b848c9c5b0a4c230845f020e057c0b0805f1d01388e18f818a9c43057c70cc31f1d791c4616d87109a5b0b6c379418180ba1c1c2aa85a1030131e616b8c78988b00ac1318d2c8dfb0b5c38186fd18891d262ab805b0e923d5a161c2c3054a0a626fdc10b0222145c0c44dd7848a084a6e4c103026536d616381a48443163c03482fd04ca08826d2c0211db5339632a8ce49b3f110c6eb4d85856215b40e64be184c22f825abc2cb0bfd287614e86ed05350c8e032832302b5119e2338b5116ae11a4508446788ce287450b446788da119c5b944ab895612a425e838c9aeb056c6b1c33f05392f860f18be0903702f440d80c09ac3096c2c482209a6b14740c44be1846a34d42ab8be09ab70c0c03282189a6b08d41308ed09a67000415882991a5f140c14d4d1788ba00042b58cb099e70cf4142835e87cf07a42b181d1039a00041f38da299db023c22280b11c8d339625d86c4999f142c25d85270aa932c66588c68998b34cc2f64cbd87be0f0a659c17502b932c61bf8e9308bd32a62958460993f14a42aa4c9d8a5e10ba649cc6906f612ec7584c61873a36942bd4c5182b614b40b041058172058a044c089020a3afa5d1c01917452af60338abc857715b415d48fd86ca23f23b4c0270ed1171e2c585c698870d9c62e47038b1a1c0a25cc58709711be600a86f890af019c42b480580ce201211fc065047d034e00780d3004a013a614c365005a1bba608c17502b502a605484d105d606340b14bf586ca32c25f7c3631821011602287ec936316142b28cbe869300bc1a4806113612fae20783d097d30e942c04be5889a36a25f0c1cd038a073a3f7c02b06921fba5efcbdf0abe2f824e5c56313952f86345855d17bf355c2db83a503e614bc6b185808d7f07cc35f4bd780b633b25e9c3631bf52dee0178b7a97a31bcc2a48188978b004c0e847ef80c21fba2cac063084600b42ca4b7b9aae0e940f9801116f52eee1b28c9e885b108c2164675884619d242bc58b10ad20162c58804976f07a40ee4bb5897617f25d1c1d103a607941244b9d88922e725cfc581173b0a3c2e84b7f8a8a13ea26cc4d9178908fe2c4823f05f6087a5bdc1db1d9a013a59cc5310c812af62c38abc908b180c4224b35889e0ee21d1c3a307152cce1ef8982960f07a40e74b038b12381a55ec41b084215541fa84e507a92ae61ef82250d3d29466f085ec949b14c43224a4b874218242bd4595871a16541c8484b909617da4f4c25f0ccd1da6738876893cb180c2f64595861a108c2ca8ee693c708ec0e949df8c0617da4eec4db07851da67578deb03ce1da40ee81d104fe0cf4781835e9397368c0f481d11dba073a4dec4471dc526ce7818dba908b17f42fb8845072126c613384fe9343195422d48fd8b16156a15dc7691bd609fc15d48758d1615c2438c0710fd521be2a28408880f0ffc203480190ce)))) (q (q (ReplayFast.packedGroup 6 0x1ebc4518f7d1ed2236c2eb8551036a15340db81c9021e3d8c24488890d420dbc0018011003a1aac356887b11aa30cc32d80cb1a4e01e4111822511b2163c10e886504ba04e405388d308220cb20e4c5d70aa215347b48493117607247448eda8f5f3df47b485d70aa2154c2a687af00da3dfc45d84930fb2217420587eb1ee63aea42ec1b5036e21743fa80fd0f6d3aee7b48f7d0f5e3dfc76d47eb9ed23df43d78f7f04b51f662eb8f6911b63df43d78f7f117615442a684930ed606d41ab835107be0f94038807311be23943f587d90542235411e80f111c23dcc7278eba9eff236c0dc81b30d42000c00080bf08223dfc1ef8f7b11bd3dfe1b786ad0d6e237418683c111bd3df67b488db036a06dc231846d021e22ea3d7cf6911b622247b1805711763ddc46a82a10f5e3dee18688dc9ef3023c04587069eef06e40da8019187a020a3d7c5d71ed23d8c45d85510a9a124c46d846d0ed6015c0dc81b5036e1ebc7ae80cd0106024c00c800f07b2235443d803519493dd60dc81b30666235a7b6c1b3036a3db27b9c4f31db93da67b28f7304b622247b488e105360bac7b288bb06ae0d7416a88d918fe23542b7802103a6033412b84f300ce12ca63fcc7f044a193a7b9cf65117606e40da8cc7003607247b8c2d5019a1b327b7c7eb01f61eba7b6c05f02b53dae279806702b93da67b280f111751dae0dc81b5036e1dac39b80fd0e413d9e66380cc9ecb007c3504f63802e1a827b0c35d06a20d6c1ab8dc69ebf03d407988f89ebb06e40d9833311ae0b5478b4f5381e623ca7a7c30505393bd62a381b90366154c77a4f4d9e9e21ea7a4c88701962282484c909189e232a76ec1b3036a3b72421c22518951e7e1ad835d03a6072c2b182008ea3210c3a880370f3d1eae01d87148ea7032c11287528ecf06e40d981b50f561d9c7a4884700de1f8a7a4c09b013e20aa7a2c4d107860f1420887aa810706e40da87070106023a583c563160d2fd62a3854d00ca2fd427e4f3d819a024a792c1b3036a01940ae4f1f836a06dc23e8e6a99b30fc466c4e3d8732319a48fc06702b5234679e859e8f5706e40d987ab11a2247c03a874101421d4a48fc1b9036606d439580a10e4d23460d981b500e6027403887be8f571d7403887aa8ebb06e40da875d00ea1cd209fc4f902b9033648f80cd005e234409f82cb1c7a0772776c547036606d42a6827d09f23b7602f815c993703b464d4df981e623da64dc35b06ae0d741a888c9186e3132468c8e9027e313c07688d0923f04fc6278902923b3b7446f41d983d2076248bc3d90d3d242e18384f50065167e2cf88d89207231c07688dc819b033448648cd81da231a422cc4f04b51f9662785788f8b23dc07988de8e3300ec01c87188f5706cc0da87e501361f1213ec54706ae15341a8827c8b3f03b4461457981da232213ec30b09fa00ca066c13f189e09f4066805f04b50336066813f189e1a5213ec0cd027e313c13e835d06a209b40dc81b3017a1a5213ec02d0d29033609f85470aa60264217859f189e15e476d8363027e15442a984a307120e442308007000200a43d58845019a0ee43138f1f04fa17da2bcc59f0a8e154c04c842f06c604fc0d981b50a9a0d4432288cd09460e241c885ff0bee11840038001005213f4422815b0aae0a4c0e8857901992336776813e915f16146f24845827e0d5c1ae8de50ab6095c2b78f248f570d8c1ab835d1c7e0e6479282568b3f0d442a3859f0aa60264217835d04da0d6c0d981b7059a22bc3d5881510aa046c474459f86b60d5c1ae8351108904fe0dc81b506ae0d7412982510b3e16ac1b08567003604fc04748af882e24b2422c25f121516b645789248b57167c1ae835704a2094c0dc81b50b562114047800b027f016462a85ac80ab06e40d98055027d22be20b88ae908b0d741ab8251002e211446480ed11bd21162d5800506ba0d5c1288003119a3d14268822304a600042a381b3036a154c2a6891f122e156c71f859b0b5a056c1758903108a10bc1c884f909a2128c48e820f0d1e1ae41e28417117121160dc81b3017e02f4208838104ba211461b891c9207151c0dc81b30aa60e342bf8411085e07841e280bd0d66097460f8c37037a240a48bc0010006151c0dc81b30aa610a405f8917115e097c20b8df90419247e2d5800506ba0d5c128800f119a3d1400b82530aa2151c1ad85530a9a0afc48f855b1c7e166c27c8699094619c41d881f90afd247e1ad835d06ae094400b85ab000a003c00188cd1e8a13441118253123e00042a88547037206cc2a9854d0c1e3d2427c86991b4e166c2bd857d07260ec41c081e1017e326c45f80ed11a9326e64d81bd116e1a0c20b8c189e930d741ab8253000a38fa7a2c35d06ae094c1288e3f1da53b7e0e086830d021ae45fc8edf078923361ae835704a2005c466835b06ae0d741a880ed1b8d16ae1ae83570b56094a45bc8b708da228248fc59f06ba0d5c128891f00b23c3647980f311b5247e0dc81b5011e005c78688c48b5b151c2a684fd1da5167e045835d06ae094c12884050b3e16b465f891e9e5b151c0d981b50a9a05740ad830909f13c8612d8ecb00223b1a765cf2d11d93b1e0da81b70d42043414f84630cf9096e0e488bb01e622f2045cec706d2154c2a68ecb1e42096c7908ec700d20d94045800d1e8a) (q (ReplayFast.packedGroup 6 0x28620b83c0810700846d84079890e3b6a03bc35b037206d41ab85d7039201dc444808300f2016c61e808f0e0e0afc04582d511b6234c78f8f1880f3175c0e480771112020c14f81b9036a06dc03c800700b2017446988df019a024c1ec80a1021a118c07b88e11e3e236c62788d5194a302c0f084d100660a4c78740a180ee22242eb81c9010601e402c825a81070d6c1ab8017193101e60dc81b501061c1c7b388da80ef01dc45185470aa601e446a884500be313c16a8edb1ee602840108dbf005a10a478e40a180f2235442280771146313c76d8f731176175c2a8854d092616aa03cc0771146072414f85d706b60d5c0dd82bf00f2234c07b88e11e3e3dec05040a38f8601bc40440a191b6234c0dd806d036606d41ab85530a9a0d7446f840b07be028405187c300de20247ae82508147237c4698145028e2ae47ae88d8814306e40d981b5032901e602f867e80ef01b40e4829f037206cc1ab835d0e1201dc052816711aa01e446d8f1f11c203dc46982d511b2094411281c10e821a040508d3880f3175c0e4816711aa03ec052807708221c241b4810903520b542c78ea700d2234c1ec808b043a0dbc12e86ab0d5a30cc32d80a3027201e20d4c8d500da15440dc83570a9a0d7446c8251044a1d7c0e384890ed6234a084c36900da06e40d981b50aa6153446f840b07be1ccc3bb8747021204e476388d3044a0b5446c4167989e029207dc0a5036a06dc23180fb11c2119473588da81f7118c05280f900ee104438481c9053e06e40d981b5036e3c7c08688db00060074008846b11aa21ec33f88d301f6059c0cac73302721d1a0b3c3df07ca237c6f188e481f7236c036829f10e606e40d481b50aa615340db83d90116102c20781c70b0e08ac112822d11b2387410e829304ba03ec33080a3032a04e4389872f059e19ba07dc1b9036606dc32c8c1f0d5201e40df836b02721eaa052c25b1db601dc3b5841711bd01de07d8077014a175c2a685510926235c01088bb04b6059c5838f6088d3128c5ab40a5989e01de0e4829f11aa01dc16a867f11b2019c1128edf11bd01de46a85d706b607241ab82bf01f61c24036829f0aa206e40d9854d06ba234c38f81c10d061a0432e8bf900ee01ec3fa88db09120f7c46f80a511b209443f0874111d604f42788760814b1c7c38488d503920a7c0e086830cba01ec07d85d706b60d5c15f88d30fea236c1ef88df00d20294234471f91aa088c112822f11b22394234800b11c61c0e2ae8e0488d3175c1ab854d0e0618e207dc70903920a7c2eb835b06ae03ec46a82bf1cd2000c00080a50cfe11a4469467f836606d416a815b11b20bac1128e3a88d3235414f81c7044a08bc46c88e50b12087410f825d0526029c3308c1f037e078478741c7837206cc0da874102721ca2052c8d500da0d5c1ae822304a2070416a867f0d06234c619865d014a04e403b40fb839206d40db80fb038e11a408688ba88d303e412d816781f20b5406680ff8ed63b6a07dc709037206d40db87e7117603ec39a871f01fe1dfa07dc70902ce1f9c45d81b9036e1cdc23480fb0e411cde38481b9036a06dc39b87af08d322ec234846d11c2236c22e8381196d059e3848099037206d43e381670e6e1f9c45d846908da238446d845f18de33820b3c709037206d40db81670e2e1edc3af41678aa602642a3842b0e1206e40d981b500ea1f9c45d816711a61dac03388e102ba11a463787768fcf06d40db87ae8f8f1c240dc81b5036e1cd438f877f0f6f03fc45d87af803a0432384c1b5036e032c43d87af0022043438487af0392118c065887b00220a7c0dc81b70df200a446d804b009a07841c98c910f6d1c263e387af019621ec00880990e12313c111836506ba0d4446a822511b201a42c78e3104391c263e387af0392118c065887b0022026414f85470372154c0db87e708fa236c3f583d907ca23942c38c4f11aa070434186af06da0e4c02680070e111f9e3f387c706ca1ebc065887b0022019c67a88d68feb11f478c47eb90f6004476387b68f8f032c43d81b9036e1f1c37c88dc8fcf238407b88d28f8f237c3d781c908c6032c43d8011013201b414f8547037206cc0da85530a9a06dc46d840b07be1edc7638ca500de07843e1804b013a00a421587f28f6f313c46a47af819621ec0e485d706b60d5c15f8e7111ad1dae0d981b51ed516ae46d846d00da06d42a9854d036e237c20583df0fea03ec3db41c98bae15440d981b50a9a0d741a88f6911b63df43d788a303921fac44483e511ca16ac0dd856910ba074c11e86a109261dac03880cb0f8e39d404d826b0fcd1dae2a8854d1176124c3b5485d8aa2153400e80131176124c43d80cb0ed516ae7b481c90b560f642eb8551036a0d5c2a681b711aa217408784890d42000c1f0863890bb1fac44481c91efa3da42eb8551036a153445d8493054221c43b547eb9ed207242d58f7d11b6175c2a881b50a9a06dc7b1805d1176124c7bb88648b570f6446d81b9036a237c1ef83dd1112239404982f3048309042d541c99efa3da42eb8551036a154c2a681b703921fac45d849310ba102420582f310cb23541508f6e8fd71ebc0e488a31efa3da446d81b90366154c2a68f631112102c350836f00220074356887b11aa196c0658d2700f21d1c112813911b21f6616a88d28393) (ReplayFast.packedGroup 6 0x6d40db82110cce1a2408a8c33014e0904039856c848306d40db878700e21e920d8c16700da081403c800506ba0d440db8365048219341088689186606c420886610cce03cc05385ab022a032c07a80ed014a313c167876b00ce2424441822501fe09ac3d041b180da08141ab835d06a2196c0d8858704e2095c45a822907ca211a0d8c00507a6019c0d8465b840a0d741a882710cb5193e07989008c9b0974120816700f21934327465b80da16ac3b3464f80da001407a80f3014a16ac62787670cb60b3e47682250c9e0b3a337c9270ed623d2335c00501ea03cc488876b11dd1986120800501e603d4452865b8ed622ca2d5c20506ae0d742d5464d84ba09042a385530862097c4548dd5059622e2310c0750e2516ae1288c4f01490906102830d000a03d40798f1304810b3e102835706a20c2c476829b044a1b52120c35706a200cc76e830a82cf01e40b38241110a224c10281b903660c34016827d112a017c76e80bf017a1344208825d186d090610281b9036a024c07d80cc82cf01e40b3865119d1059e0b380fb81f606a600280f501e6225c3b5888a82cf1aec04c8205037206d4066827d0126227c44a8e91112a1ac42a381b3036a154c26884d502ba225c003845f08c60db41c98e0b112501e600285470a9a0bac01981a915ee059c03c888d189e3c2a03cc2eb0066064c14d85470a9a06a457b8003000e2fd403c876b1eda13440e181670482033416783df0b56229c62782b1116e302a2d5c1b3036a028e23580a308d600140da81b7022a38cc2b6c06f0f1111ae00281b9036606dc3a381150e390b3e00287e5120d09060028905189e082607688c482cf0bac01984d1032606a400185470a9a2bdc0038bf500f21dac7b681c3019a0a6c1ae8351041222444568921044a059c116c29f0457193435942098ed6151c2a68af700060a7c26881b5036e082444a88851e0e0acc086889d08c6302c1ee889b082e0f143598c1f0d521a8c0df836d0bb622640f083930c02085e2ae858084131dac268822503821a0c35c8cbd1162000c0038bf50a8e153457b85530d9607220e1c1b5036e2454447891907be0f0c35986a90cd6167a03cc2eb006606a4001800717ea151c2a68af7000a13f403183cd00f20bac14d800501e60a7c44588a5038607261ab835d0376089412881c10ece1a0412e8d3883530bac0d441c781e600120d4c1b3036a056c0d48f17000906a60d981b502b60a7400282cb01e623fa0cac0ed0009064e0198547036606d42a684fb123e13e20b5c1b3036a057209ec005036606dc09c881f022a1ec209cc005036606dc08f81170f2904260dc81b500ba304a07fc01119e9020e2318c0a80f303cc4784077844a1f42002c13900ee239c002847b00f1001609c807711ce15ac00283d9010632bc45d80ef0fb1020e03b88e7027215ac07f800507b206e40da88d9019a024c4448109044a020c46a410980ee239c00283d9027215ac07f80cd11be06e40da809311120f8c472862f11d6151c2a6810900060dfc23d88e109f213540b5410981fe01dc473800507b204e406688df037206d4049888907c62394317827d11d6042445188d903660d741a8813d02ba1a3c35c816784e23d1209cc0ff11be00141ec81b9036a236c1ef83dd11122394049824d0481042607f8f7500ee239c2b588df000a0f642a381b9036606d42a980cd012622241f188e50c5e09f4776805f08f635bc1bf8377000202fc1c0842881ff03fc03b88e70212121c052410980ee239c2b5800507b232bc05240ff800a03fc44488db07ca23942c3836500ee239c444800511b60f9470388e481f706e40da805d01f6023a002c1091112001446f807711ce06e40d980a50272230446c88d5044a0acc14d86a102ce0bac001800100221ab443d865b17f2349c10481931145059e00288df014a06d40db86a1021e007c231836f11b504f60d981b5041e1f84175815b11a504e603b88e7036a06dc05282d511a603dc47082b308fe043a084c00511be03fe0dc81b5198e017446d805501f7005c052c0ff04b501560dc81b51ef1001603b88e7037206d41dd8055019a029407d8093000a04243118621006504262a9854d0ab6343c2b28408800b002c002870681f7029402a88d90776033403b88e7037206cc0da80fb021204e440487d502ce030c12e820d0d1e1ae41e184d1027a00cc18388d282cf03ec1dd8055019a01dc47380a5021204e40da87d50366202446c841118960bac09d8f6d11a504e62a9854d081a102c2c28d0e821303ec1dd8055123903ee44480a500aa236403b88e7045218bc47240a58776015406688d900ee239c0d981b504fa0294769888902ba000c07d8055077609f40528edd1239029602a83bb04fa23640668547037206cc0da854d036e13441e186b30d761964328810902b63db4001800715ee228c44480a5044a0834693807b10f638cc04f87dd1012202c46d86f918dd029603b80a511cd042603b88e704fa033446c81b903660bac0ac820f0422097412f88a3017a0004383888901f70894052c8d50ada36c202ac8dd00aa13440528033060a23aa02ac3631eba03ec62e8055005e235a07dc07711ce0d6c1ab835d06a2157c6e3405591460eec2a38553085e23a41b185470a9a156c1c884a309f200cc10b8054814b134426d8f2511a5))) (q (q (ReplayFast.packedGroup 6 0x3340ca88c9118621e405280330a0a0bac4438f4911a21d343b08725119e046c11285670eda37b463840a5807601e478f8195036e06e437c88791186033402a835d06a206c47a480a502b205b4135803b1e3e3c4414e416d800a06e40d981b70e3604543a28743040e1d02052c03b1e3e06dc0dc86f906c2151c2a9835d06a205b4017800d004209c421780a4836300ec2a3854d00362bdc383418180de221209ec05500f200ec78f8005037206cc02f8f6d05d6240c01680bf017a104412e8c9b022f0b5402a4079836e00ec0dc85470aa201e425386f90a9a13e402a81b30aa60b5476e8505019a3b6c07c80fd031e225c48d88831212032c112876081fb3bfc00240798a8e153427c81b70f7a00140d988390236218c0da87fd03721e0c01980550aa2151c2a9829305aa141403c885f019a03f4429806f110d03ee2b383f10eb2000c1bd40a59aa21fb2045c007009901e67b2803a80ab070c01d8f1f04b500ee03c8055027a0d9401d8f1b0a9a154c01d840f00aa06cc0da811700ce1dac6438193027a0d942a8835b06ba06dc0458c4f0ab61594244810d021e0004008829304060774335408b814a015203cc055007601e404585510a8e154c07d417380ce05aa09ec0550076154c2a6858b0b0e163c1e58ed3081d045e00280f311f6015408b858700760fe41b28f1a822f015401d8079011615442a385530a9a103c07dc0a5002e060202ac055000a15e408b80fb09a200ec1ec83c3022e15342a9803b0816016409e81b3036a056c17581b900f2022c366800100aa0f642a3835b06ae0d741a886b30d761aa4328836b07260654626821104ba231c05e8e0a827b0b5408bc25b00ab045c2a685530076102c03c801700aa015c0db81b5021a118c0dc808b0d9a0f64002836f0d5a03cc35b80a11149045e0da854d0aa600ec205801700f206e404586cd0f8903ee01d85510a8e06cc2a9854d0a0a102a03cc079000a045c44880fb002e082207dc03b01f6045c4488005037206d43668f52822f15342a9803b00da01e420540fb9c1a0332051c13d014601c403a8716814706e40da81b7027a1e1c0398712807700140518f530076028c002890b0361028e00280f3000a03ec0b9806d0076028c42b835706ba06dc47881c707c213c40018033014a045c62786a11d9609441498225033a04543d141c78076028c42b81c282e700ec051885702e613c40e1cf5f000903ee07d80a3837206d40e380a304fa222c04981c3019909f6051803b0212033448581b9036a024c0b3cf01000904260d981b50211028e01d81b3036a059c051810980ca203479640a382ce3d7405181c7000a23dc45283df08d6032c627887d1e42088c13e810882cf0014066819d02ce09f608a813c82cf028c0e3803b07be0f9447b892b0c5e242c2a881b3036a15340db8489021a000c64340a3838e00ec00280a301da059a0cec109033904f60da81b7027a1e220b3c005036606d445e805f101a3b42051c1c70d2a065445e82d51192033405188c2827b06e40db87a500de1c72084c1b9036606d408487c300de1d1a084c1b9036606d403a80730e4d00ee0e3813d01f604f4084803b02ce0b5444581c380b6015400b825a82cf06e40da8f3d111d04f62a3854d02ce070c27e803304fa0424036835b037206cc1ab8351036e0b3c1998061038e23dc48083df08d2135447c846104b604f414982cd1bf6128c0008ef4859f001416783df1bf10b3e0028df90a8e153427e8033059e13ec45284db08d113ee036800506ae06dc079825b027a11ac14980cb1bf6004443e4469800a06cc0db882f022a1eea167c64f0009070e01d816705aa246408483df036a06dc16784d107861acc35481c31eda167c09e82931e120dba0e1c03b02ce0b5448c810907be01b445581c30b3e004423580cb10fd0b3e16a800506b606cc0da835706ba0d440db803302ba000c076813d1a1231320b3c03b000a059c16a876b01ea246a0c7c0f50009059e167800501e6063a09cc0110ddd045e00281b9036606d40db811f022e059c09c42cf8076151c2a68351038e23c40b984fb059e1914477846911fd0b3e01d81c711e2151c77c8ea684831e540b3c71500e21e12084c03b122a0b54786403b800a06e40da82050076059c4488093019a04241044167807608140b380cd000a06e40db80ed118a313c4828225033a04541208716836303d4491419d837206cc0da88090f7e01c43a0409d800a06e40da81b7013a11ac08a86210e2d059e01d8079800a03d407989230ed623ca01dc20500f206e40d98167036209f401d819d1162017c16780bd04ba08443438c1f000a03b44648c4f120e08940e0829f121e19c449642cf805a24920cec20504fa03341ef82cf0ada0f040e486bb033a1944610456d837206cc208856d1dba030c268825d186a32f22b6c225000a229c6278692859f00140d981b70f4a045440441c9837206d43ba884f00de1fca0cec20504fa033400281b903661044421819d1eda017c05e800100560094076813d05261a843cf88be807706c410280cd02ce01e42a38553013200ec12e842f0ecd00ee0028205019a01b40dc81b5036e0844167868f0d0e03b420886af183e028c4648c4f120e08940e48f55053e1a84087801108c622041b680cb00761c5a051c1b3036a0f7c05142cf800a) (ReplayFast.packedGroup 6 0xb6407e40e9861e04ec08e8170807f113c01f80e88aab12f41c085548d430c043168341053910c62a784bf1c2610c234ac34b06aa09c2349c02907360e3233fc28301cd19de294842e8cdf0f3c1e8855700060dfa335c5611c7a308c794800105ce35146a44661897a042232dc33501f9193e19a819a8c9b0a6419a829a800b00146d042559eb637dc12a464988fe11722bbc28f0aed18fe30281088aef15dc759462185d213343794043808631222e9c513088e04222e3c5d30b8e2e4411789868ba72c9c4b882291635171e1138225132516fe21f8c6c8b5b128423045ab862a0cdc07e45a1804200bc0ed8e251b4a391419e835e8b3f1cb4086457988de04222b6c5571a8d155622083b6861b11ec1864553888a39622a8c355069609cc10c454d888204222a3c2271a9914961ce81088a43130c6bb450981ee27f2283c2e10261141600f847d078d140e27a8c8b1c5a31aa280cea91e8e14a408441198a52142c23781dd021204646a544ff844a070227dc52d0a661182269c58d0c890c8e181829c85f70bec19141ef83d607bc07e44b7887e125e1d3837a892b14bc1bd843f06b5122e22e877108c111ae23d83c688d30d9c71f41b1803a06c221dc35305be37ea215c58b0b290f1e1e3845c884f0a7414c86dd062a03f2203c0f514c900160028d2e87c3001469943c7800a32c21afc00513650d7600287c086b7001464942d3800a0b4a1abc0051ca90d460028cf2868700146724313800a1b12186c0051a2d0b5600286fc859f001466742bb800a375a13ec00518f109b60028e8a84d700141a1425b800a2e8a12bc005080d093e00289ca8493001455e4245800a0aea120c00517ad082600283c683bb001421341c9800a171a0e3c0050b41070e002824e8373001412441b7800a14920dac005048906ce002843a8363001428141a9800a3bca0cec0051d05066e0028e78832b00142804193800a3b020c7c005096d060600284fe82e700146dd416d800a134a0b5c0051b19059e0028d9c82b300146bc413d800a338a090c00517fd046600286d0822f001431f4109800a155207ec00506bd03362328c0a813b00141c885291e8e117436985be80f3001404d8d51187e001c03c409b872a0fa41e98007071901e666783d680ab00141f8856719ae0ddc0018397072a12e4259850f0aa900ee02f81a11b9d00ce002850b0916128c7a38c9f072100160da81b900760154002801b198e3dc2002c0550136017c033803b0aa2151c002890b00f211ec6b7845f092a13440ac8033053a12b4165890c80f30154002890b06ae153431c4005800a03b407a80550136017c03280070006027403c83d9007606e40da81b71db6242448d88b302160434112829f06e2013444181c101472094693409d813a001203cc11700f10276780803b013a001203cc0790076001404e816700f301e408480550aa2151c0dc81b3036a028c3b584a7019a046407e882d0f9201c43a54119837206cc0da81b7048103360dc81b7019a04f439181b5036e1e2c03887b8819b045400240a38a8e154c066842b0b5a046203cc00501ea00ec0028079112e027678f8f0a80f3028c084807909a20484066819d0a8e154c04e842f0231028e0db803b03721be4084888510ee063c05188b2824305cc02a40a380aa00ec00281b9036e1dac78f80cd1142048c0514119836a07243ae807300e21f5a084c05500be026e04d84d100f1026e0b5805480f301e401d8005013603d407689271e3e231a04dc005023212540908ea90822015404d806700ca033402f8059037206cc0da81b7027a1e143cc87150f1e05640378793110a223c08482071cf9048604d803b092a001c6a4891281fb0464002409b800a04642a3855301fa026c217803b092a3aa461f8912813701540d981b502b606d408b80fd036e00140d9835d06a209c404d816d02421e120b6c125007600140b6859307e2048402a876b007606d40dc8cc7077600141ad81b306ae0d741a881b70e2a1e743ca86490a4201c40cd84971b6d05b6092835d06a209c40d98553036e174409e879b0f2216e43ce413d8242001204dc03b036a06e466381b306ae0d740db84b30e4a1e643c687ad04ae026c0c087a681fb045c07e411b8ade33c207ec1b9036600b401d84951a92154c1ae85d3017a0c3404c8005024203f2084c3c5112903f60d981b70f3606e40d981b70e2a06d43c28055026e00ec1ae8351019a09b43c78e1300de0c4c33b85070a121e5c1b8879480f3001402a813700f203f407a866e81fb045c02a807900ce1dac01d81b50372331c00281b70df20c3407e813d1e9a0424065812300aa00ec00281b9036606d41ab835d036e321c0c9818f1236232c484801f0216313c112829304a21d5408d8740827b00ec0da81b9198e06a2084c0550ed60c3407e80cb000a03d402a876b036a06dc0dc87130076331c48d85ab0e2e08a403a892f07e21c7203cc055027a042403c413d80f201540d981b5027a017c643413d80f2065409e816d031e249a0b6c03b000a06e40db86f91da2033402a803b000a06e40d981b5036e007c366818f123622cc44b8883019624241128717022a1d0209ec90b00a902962518dc280f300ec00280791e3e04f44668033822e06dc01d81b90df2015403c8f1f000a15442a3835b03660d5c2a9835d06a2)) (q (ReplayFast.packedGroup 6 0x3d5a068c60313be17f41a080d0917f03b451348bd81e62b9245dc02f10f522e62868cd509f922de14081d503f114062858ef10a0122d60f48e248f5b1eb414d464f803a158c1578dc5018a0a6432781d29167007c23e8c66856f0adc09a432b8bc6396a074c32b01d122c62418cc488631324218478385b21e0a36ac0590da900ee2a2803a915b0b2c72f48ab850e323a2e2c5650b8908061a6820085d3121c1744501805e1402404c2ff1ae90aee19b82ba84db15bc13645778ade15da3fac8090ed51d5622387f48e47005c39141d78056075a3a1c0150ea916fe2b08742896f14342df42bd8ac212da0d8c2bd036122a62c48ece914f0acc74748a585ea3d023b4c0130ed1228e2af89e48c9f0b6432747f386361fca3b5c50d0ed5174e26185d28d8f143c363484d8052213244fc2271a3514c62fe85310bf115de13c8405049a04ac179857718be227a11cc261047122867338824913f008466e8cd6913b0d84683489b8fd60b3a3b9c5ff0bf21dcc3f58533113312fc0844897889e03920fec20303fa0b646ea440d88961034204808718d122565cf857a87ff0ffc0484893888610ba448c4bd089e042224ec49d0211223e07a899c911b0564230488b866e05ca444c50d0a4e0422443c529085122164fa80ef14b9220e0798afe9103128c1c4487f8f6e13ac084487d8d7619443598c1f1a7521ee33887d785961f5a43cc527095a152427e48779e9e0b5616a864a8d8b01941818d030d8a087a439c17705ee056a2cfc59f08b90a9e15382ad01f921c60078bee90cb36242f58c6a8f770acc14d864908fe334c0878cc90f7614446ef4861805a218242ec58b09e20f3a25cc56707e21d6425c885c8c37186c6a0486380d2163c2518e991096217c26f89a090bf108420d8109098a1cda42eccaf1c221104169485385c23722427c4171355211e07e81b9108b07d40e5484387be0332420c36314e920e60778a54905f03c44f6482d86061cb2412c02f03b51c8e0ba86cc8cd713cc03383d10842106c22f84610e2e12ec28b81088c0b0e642b0857b14961814262866a832b108420d801f05a61c8c0ca837e8ec30e643b04781817e1e04060481f800611ae2b5846a901b1964354807d06de059479c480b845e34a2404c5430a9237d23fece7703f5022e001808a8c3f002c62845f18be2187c14e459d867e03f228cc5190b3a18ea3fac0471c351fce3128ed481130c7c04447f18042093a3f5c5450a9e129a3f3c12106f51f9620f802d072a0e2a3f0c3e902111ebe3d78dc48fbb000400185290a5a031a0cbc6030aae065c2c0828f03f11f6614c87d78b560a723eac3430a091f2627385450a821b2c23085870a5e2faa04dc41b01351f1e6d08de11d1917162ae85590aae09ec2e247c58bfa17e419d8a4c8b5739cc0ef8f030b551f0e2b085048f830aac17c47bd82ea35523ddc45902a6043a3dcc06303911ede230845f0f6b127c23a81088f63007c2b787af855e1eb60cd82988f570fbc1f48421032a21040844187811e061c048475b8596322a1e3c47b003615ac1e343bf86d61d6c1df47a78ce20b2c14e81251cbd1e9620e83d28ec315841c7838d096e15843b047a3871e3a4c1c640bb8a6e02ec35a47a188920d6a3cfce61038d1e7627986ca8f3730ac1f9805d0f33155c1e947978daa0f4a3cac51709110c66159829884871e343c282af05360a6429e833503360c6463d85690f062f840e581db048631d233cc2b30ce10b4616886788f1b0abc338478980ae35b20fbc1f7039d1e0e16681e301f908061a782c70401190e5c483b581ea2a121a2c789068a1e141da8645149a190c2a182cb0f6a0ef46d08612876b187c1da4647946e03b454e43b5868a1e143c4829b055e0aa415880fd0502098c14e82cb0c8e0ed474e8d7b0f060bc429881cf1d52000c0b1878c8f2703d407889ea8f1b1e3407980f7153d1e467a080fc8f1f03dc07780f313e91e3652c878b81da27fa3c4c3450f0a09fc19280fc8f0b0b0475647838aae15a476c407f83e601fa3bfc0631c691dde0008775894602723b8c3911e8e14a42858ef102111db62518698862b0c640a98d348473162411c427d862a09f230ec61d0bed1dae294843f02111d9e264860e8ec314bc1ad475f8ac200542db8a070fe2355c25d85130a5e12dc084411987321584251838f0712000471e811908c11d7602e81c883370cd40e981d105b2066a3aac56f0ed11d362628bb480ff379c0138361075a0054623804f089633d4055807f0cfd075e13181d68e9704cc26384151cc51d16182872d85361cb414e47439a9235441cc852f0e451cde22f845d09be126c084473589e60fcc1f483ef00ce11f423781090e5e1cce2998f328e5f058c0ae83191d7d0ba62b585ed06c2007c0ff81110536044c174831b1a6a010c0a8472d85ae08c470e8ec502e51c9e06583e31a3d1c961ef8c148e47007c1bd8c69087e0b4a38fc02f14b11c6e230845d09a2118c606471782ba39ec0b04715934e15744d1408388ba134404146d580021b521a1c4f306861182389c0d7011d1c262718d868b5f11f42d7409d813a1182383c47d1b111bf655684a3153906160c2810c8687155c279806706851b560ba8cec8da3117426f81208d9711841a1c34308bd1b1614d8f3102e51aae0328c8b05aa1242187c28f02e3) (ReplayFast.packedGroup 6 0x6c23a8402887f0e546348377000210fa252c39500523cfc21fc43f1aa51276252849c91f30e642b088948a9b0fbc23a885d0a9a0dea47bc68f0cba300a3f0c78101d637341a78dbc87df0fbc3f0424980ce0fd42c3806704920f4a1fac58707ea0fac444831291eb15742e48d46859f161c02a83f101360b3c25983cf00060e0466c48f18a4e14bc1e747a580c61e92474cd710211239e773850d0efd1ac635d86b08107128c041812691cb0bc43b948c388ba140423047ff9e8e1ffc1c748bd824e128c280845c911f03d4545453f81ea03c44f8410d822614fc086434787ca0d1a43ac22f044e26223e5c7cb06d5215e0768a4290a7117c422c4e711851e3e3c78a00907b03b455a450981e2142241bc109081e149c1e7434798720d1a41ac0f501ee295a408c8bd151114fe170853e83ef07dc07e47ff874204223ebc33d066a0d3c1a58d6104311f3e0f181e501f91e9e16087ce8f2709ec16e8767071d169e1ee859886df0dbc33e86ad053e2fe42d3477b85660a6a368c68f0d0e19743578c1f00f60dac01c81bc8cff070433e868308c61ae46d9845e8cab001c3eb43418aae1952180c55706020a7414d83410cab17a46dc451d8aae3a6c214851d0da2117a28ec655098604221b9c4fb1079082e07b879282a3004c11a8844825f255c07a897e81cf1e0c0e5404f804e013c74a87fe815720444b1404f804e1f64165812f05360b040278e6f036e1e9c4b1404f804e1f6416382c1025e0a6c34d81d50302164c2ac8557041615ac00a8cf5009602ac0a8806b0a3a044c1b9837508fa12140278ecd0506039c1e788cb16fd054600a829b004e1f640ea82c10ab220840a8835d02260dcc027420b825e0a6c175825d0302164c41480270fb219fc105896f12aa084407a80f30d1e25d44b286af0d7236441a189728417060401387d9025e19fc113820b004e1f64165898e84170974097829b05d6060401387d90cfe082c34786b90d5e0b2c4b180f501e626744b58d910686265a34dc26105ea03f233fc29b05960b04163867f01fa06dc17a896701e6256233fc261131504be2ac812f0aae009c3ec82c7058205cc149821f01fe0a7c12e81810b2620a4165881112aa25640c08653844e309c0e0412f804e1f640ea81810b2620a416582c10096214c055812f05660aac1ae867f0ca61f64165888f12b519fe34d88748157000c20a877b0a9e02ac33f4829804e1f6416088371bd6079c009883510520abc154835d0ef520a6656821384260a6a121c01d0485140601785008fdf00a41cf838d088a014c02788d70fdd20460768952881710fc20547ef8022334238ac29b053a287416b834b057d15e627384df0af211720c0c7ef0e2a06020c1c2ab08f2060a38ac98311761c523f7c8110aba060401787fe877f13d43f7418183020efc414855d10ad06060c089948f4f03cc4b5474d804e21ea0c0c181132615744b480f312bd1ce622c812516ad0606408867104b21e9c47182cb0e9a21ec01580070302264c2ae88ad0e720bc466185fc91c7041c75e47a7932620442ae845f03021e9a434c94d01da255a42dc0690d95215e07a895e906f15640098cf4906b37ac0f3804a8f2b04440858ef10f2920ce00387748303175c0c0456588be15943f9829a90630a9c465482981ea2582025c0070006014402580ab0506336a31bc0d108c10be631b832105f10ba615982e88113000c1838c6b10ae13dc0448160904f07ac0eb47ff8fb20b2c4d147ef860e1ffc02f87ee90430aac7ac4819805a36fa40bc45f053a0a6c0b08e2d1c311ffe281830709ea34c40b047ef88be118414e829b1d0238b471043bf933215744cd418190b620d40178819030220842ac8803105106063f7886911d2209c3ff883307be06044718837044a216c01488e71a4e19744784181906a216c41987ff11d2209c40b8859106e0f7c2ab83bf0302019440c43bf8fb209841328833077e1a0c0df829f05823d5c07e481783c2076c12e883111c90efe47488270ffe1abc35c836f08c6216c40b83be906323a441387ff07be20cc70088f50d1d1fbe41988350fde00ac41b88f70d061a3c41888211eaa34547004831906a00ac2ac883091ef23a4413883500561ffc2ac88f707be2084418c0571062003247bc8e9104e20d401587ff11eb347442d48f384ba3802478c68f0d0620cc477c2251a41205e268845708be205a42cc3df10b23d52418c017105320a4076883091db003c46848eb83c2097441248e990320d0c40b80f51061239e473855f0aca251a473c9490aba252a472c8e3106d208641089a50abe267a471c74f1033206407988308e9f155c032874f0d89238601585aa8d631ac46c848df80360ff41bc48dd807a34b246dc2d905be0a6245bc2d9116d129e25e84a681470f9411780a31e45231e1a788c691b307bc6f348d785b6398a46ac6d51005234e02c8c1091a30d94655408d811a023c1118916919f105c12f8c36919b0bf416180fc829b306c0618001107a05340474149805e39cc0a4842691970be414c88c9858203f2212c42502111ea61cb8499071d04c63d48130918f0a3440d47a985ca3c12201c40306f11476193851c8ecb15742af868a8ea33b2432247198b022e742bd40358ea21c643b280350f5123164e2825f1679167e2cf81129187137c08448c18556))))) (q (q (q (ReplayFast.packedGroup 6 0x642040c02f14c203b4501801f08fa05b444e87c1094a02042cf400990f600242ad41a3834609ec0ff871f81ea1c7c43d463d8056098c6ae427b924e068e0ff827b03460b1657e8aef059600bc162863d084d2056165887b04b20a7401388150615068e418827b03461dc45784815869a0d3c19b82030e09068e418827b034607fc303c2cb04b20a7437f82fd0c0e03f434d81ed0e09068e418827b03fe22f448d8ae314b20b2c43d82590bfe0a7401581a3061609d44dd833704be105c42a811f102920c613d883103fe22f45744831906207fc45e8af09063246c0ff883110ce244e1658f4e90cf22f41b38e3f12be246a418cacd06ce38fc56789130ca21ac2022c33304ce018425a828d008a003213dc27b1609200616088c318ca1f0407e80dd0fa713846c346e19256310a2b2c2b308fe159206ec49f09320424017883f04c603743e9421b8b0a21dc182864b18ca001c78186e103b6045c10d46e184c218cc07e46d781ae1e0213dcaf504f62bfa2d3c02f100109ee0ff896515a2246c575827b106209ec584891b005e0d8c43386d70dd21b845858f150b4d09ee48d86e10aba1a5c017836311861c0c3ec849f04f62b9c630867f021225ac4b3896983e62fa24b3ca6109ba24ba370ca6112ce24ba33fc3df044a360c10786e10cfd259e669850f1ddd259657f896508d20be24b2cad115fe157c48d846918862bac58485fd15cd20c60178aeb16122004573416b8d2e157c63288c302d6245424f8eb50212110c2bf81ed106123a6084839d071d07fe68081fe90c3083c6ff861683ff07fc56d88e915b907fe68081ff15b5129e5fd8e370bb907fe5708ad503fe2b5c251891b08c2117424584d108c6218444089b907263a44603836c83ff340456e8adb158e246c52a81ff15aa1f0c25341ff88d22b7c1b385fd15a6163465d82f8822300541b082c303fe0ba4088804319991936159877b0c9a39924b0c6230ef519be186881f0cdd14ae20184a3024e11742378ddd0a5617da37fc7c50539134e2b0850505320a7433484d2837b08bc37f81bc92bf2bcc2fe8ae281a3128c06881268ee3128c230845d091637743b888811ba6151401483b8925717a432545818b0211342e842d585aa3d3a474c5610a0a27ec0768a549163255449548a7940603b453042b78ad6007c243890f114e0acc45882b70c210eb60ff83ad121d1296086847d1bfa00a425286d3093e2224474492b88fa24ac6204955821a11f46208e4908ba127c27e46059e5232d43028d7c92a70d847074495802a00a46fe839b092a0e324a6c92715fd10fe21f81668807100c6b7494b86c2159c62a4949866a0c2c1a982cc928f0f7c68e45a79406169c666822f12d524be0768a028deb1bd4373492d88be24ae43c845c924f03d4530491d800e219a3f5c0f514b11a4602b8c968bfb0f742fe42d598ba002c16a45fd844e21f41b78d9507850e3e016891d071d17e6621830506022872298c3631c7d129e07689fa86b71e140da8d8483bf17e42fe85310d22077c3f584a706b5249663288309247005c5f747b1854e0a6a30dc7b11b89065e1b086031976065c752834d05b214c42fc861b0c89134e6a084d30c06248a269c53109a5044624382b30221243e00f88a70566121c48749238c0e0afa451c14b1145246e48d80f514b50aee0f48785056200141f08d850536006415d8da28f5f00743d745ff88c20a7409285fe9243004c00241d983b2222c1de491b92362bb248fc30d035118a6030887689a717e419d862909a63ac2201c49f093215ac23d8403087e042248ec83f0719246e57c8ad9117a2bea48cc6c31bb908061588da104021e0c18dc31b0535245e2af8cbe922b138423b473988c21ce422e491385960a74175887b005626dc7a78ce91591020628d80810311244607e81ed0599226629388988cc3149c330490f8c420442486c52f0a9e107c256483f893207723f3c52f021115ce2b9832a8f330e7c08445f78bee20fc2ff409b872a106c04d89090fcd1cde216842300c611641e846938e6e139c22f4419867619120a5c31b029503ee221844d01f50de62b5847b1ade04841bb4325803e0c9204ac01b01290c9670a847d02420de2189c5670b0e12cc19285b0830f017423a869308fa0c4c4298187089e11143cc837a862711bc23a84610626106409087e78aae0dea349c4f3068611843f384188a3b0de41bf84410a3910961d38376872f10742124325864a0502169c6931bfa1084169410d803e11f470a837907360432169c01f08360e041698378821b007c1cb847d093e0de41ca83810f6e0424288810c9217272412f8b40921300041c6466b80ce13cc33583d0920f137c6b8488d88ea1ed4446887f09160e221cbc46f072e0de400086d290bf0ce40d2485388de211237cc85f109519be00a8d1086b700041ad43cf8932127c1f786f9079e155c33746f98932106c3da88528cdf127c24c83ef0cde0e5437c8d528cdf127c24c83ef0f6a211433743cf813621141e74905920a266c1128b2e920b08a443a89749207018c4228109120339241e848ff80322342335c4230cd523ee031802d0f0222441c648df844203f21d4c015004a0ea406d804c8df300041bd44038a1e02d21bec015073612941bc8e4906f9038624c849f0736100c08488df01c211f475786f88807) (q (ReplayFast.packedGroup 6 0x5ec22f84631b9602044c240158776025c0268015020a01dc4618381082200bc24f88bd077625ac2178eeb1dde117c231817f11ea21aa03bc02f1186127c24c838d073a1372035c0f3156d005604b83bb009a01dc01787d9058e0b04461849f093222f4102839f1d6a10bc7758ea3088a3bbc22f8015134e147c02981eb03de0a9c18d40159dde117c01787d9058e0b04461849903fa00544cb849304a22f4c0358639064e024a0fec17303f90e7e4618499005e1f6445e80970776013403b849f08ee0e7c4d344779186127c24c8477073f0e7c26ec3b9021111de4618499117a08141dd818311622692128ce570386094413f88d88773143c4c941838772152c0c181fd904a07f41aa863883070ee42a581738d2a18e203bc02f0fb2230c24f8499117a0eec4b58077070210bc77584431dde117c0bf88f502e61a2c696417f8abe177c6304173805e1f6416382c11186126445e8495092631842c181e112220aac0bf829b05d63464087c227044a060203bc8bd005e1f64461849f09320e346ab839d1a5a042403b850f08ed01de24a807701e62b1203bce490fb20b1c160820505de145c26e84791b0e060c44b851112220c2c08781db053e09741a881730ca615f403b81808a2f0bbc26d88cf136a03b44d44097917a261c59b802f0a2e354404b4517805e1f6416382c11186127c24c88bd07760e0421784430a2e263e16382c1131d145e24a858312222084108ca6f01da283204bc02f0fb20b1c16088c31d02127c24c88bd071a355c1c9839d021205e4271845f08c6145c0af82eb05ee24440ed825d04221a3c357836d012d261e4c389b30776230c1c08499005e1f6445e82c705823a0424f8eeb085e11144cf89a70d7a022c17b81ef0fdd022e14d877b1c4604cc045815a934f34b44d349b3930e00bc45e87d9118612641c682831a5a268c4d089a78f76269655d80ed149d268e4618499005e354c43fc87f09c61eda4d0c3b90a96267e4cf84d905350a0e01787d9058e0b044618e81093e12641cf810909c6361c22f851702be1c5c17b81b70006236414187a6933f0bdc31c49978ae2164465f4987805e230c24f8499130e0e341ce810909c6264e1ab845e930f00bc3ec82c70582230c740849f093222f41dd8381085e110c4c38d97131f157c2bf8911055a3d624c3c4110886160c0f0891105ee3d6414f831f037e057c34184d1183121ae58f886b167525d60798a7a92d700bc4b5497393f2200c4b1417986ce200c08484e302f2000c4b941f18c1e365c0f88e2482f305e47214973801a34f438b445b8212138c22d85170e2d25c6271847692df138c725871692d735646a8849f1dd63a8c217844306f218120bdc0590a8205ec271871692cf107c6a949658bf22586079804c92bf148459a849f0f01194607789f688af234432886af08ad23a624f88e892bb234c057872292ab20240e1878901f9254614f8c6a929b0d8c607492d80be13bc0d0815c924f249c4a8490f921e289a47bc0f111ed24ae0768a9e924f03b44ae491f946603b4549490f81da2a2247bc0f513dd23be07a8a9c91db089447b8e0091a31a3c34188ee901b2034343488d810236543284877805a3522433c36118591aee0798aac8ca332f435986bb183e1944477485d81ee01322dfc02d0b7d215613c8405074e391a426c4ef1a5520ce07a8aba8e1730241e04625882e1c2a2fcc86518d6322c28182d7057e18cc17c416d99a618943bd416788fa05b41fe81668b9f159c282444990ee20cc2fc443f88d2158408c8399087e11ec2378605111a173c2248d651b1600046a846778946049c3b6845d0a9e19dc6e9403393e627e401984a31bf900ce014812709462134019845c86830d0414d483192c2343a40acbf919d5201611b80fc8a6b159c1bb44f78ac20dda082c0f314d9022629a84f7100a018c1b28089060e0414640471f81ea2a1a29ac80500ce13dc2c583070e3e14d4316471f99160c1c69581628bcf10440534079803e158403c8e3c8b53159c2b582f8876f13c41db80b505f101e60ca80788a9b005c46844c98c5e0afa012c02519810ede278846108be12ec2c586cb00060fc4478854c862300a447641ff91fa3a6424f8e4f0b160d942f382f906ae16a420d885c834703cc54f41118222243a0c8c3e30785020611283df06dd014626882eb119d01360ff81a3010201443158191009a0b2c18880270fb10c46165887b05320a7437f800700020b8c18882fd0d361c140ce855718d20dfc22384c9076d18ae0ff8051009a181c04040ad8ac202b2269ceb50f4614bc2a7842e892b183c6cb82e305310cce07e82f51ca60862162c4b519fe107c72c83290665013604081ff122601320efc1ff117607fc0d180810b1a343c1a481df058a297c57f42c58b1a343c4a982f884f7159c24a41df805e18146ac8d5108863272056c60303bd02060c887eb032202b402881a303fe0204577419180a222ec0ff40e189a23102056c05103fe1c7c02881ff058a068c02881ff059621ec3388f2b04b2134c14e891f005622b43158c41057e0d6446d82710e09020616584d3102901464938051009a068c57f892d14c211f44974051809a068c4a68955114d01364938af503fe068c0408afe802b00bc3ec88c30f520d8400a84a50736003420a8eb5009a014414680ad01c2) (ReplayFast.packedGroup 6 0xcbe18180651e760cbc4528efc82db03bc4fc410581da03cc501406b80d62c02052c1050aa202940b681050aa2128c2ff812706c617842c2855b0b8a18722f0c3bb011604142a880a50bc216bc28f45e18946117409383630cee11cc2fb8627024a156c6e2857082db05b428f44498bf222bc2244105820a022c1dd85510a56128c09384eb0eea0da42ef867707c200522efc45d0586192423986130cda17da292c46108ba0e2428584eb1ba604241ca8698820b022c53d8525020915b612f8e7e82f305e4540456588fe192424c8564812f025c57045658aca0c641598a508a5714ac3b8455181162df2292c08b002a186c5a94523821a31043b58d5287cf0064642408b8776022c21f83e68a3f145c41c89ec8a2f03b407989fa8893339c17c43e7811607c41f380ed15010f9e2b187af143d07c62b1836303d21a5c01788b503b6093c3bb82bb0f0a156c0f88c610afa0f9c1548350887f04643bb85630f5e001433b416b80320012045c015011611a40b582f88117005423483bb087e145c0798a7d14c61124045817a8a2f0eec2fc862a840307a4100414d80ae0532288c54112dd143e418864c89870b6448841878036061a245c20512090c4e1f8831288770bd446643b98502231a074c52301d10eb6172843a856f15041dc41f183e21832088c111075a0ada23bc2650d35114e2b48828886311bc3da43ff98ca232a1f4c54308610e861b3800c873f164c0c043878b1e216a1c2c36718750b7e16f88aa8707116444d43278ac63c9a04dc3e901350c7618f88e2857b1264474425180ca22720f6c1ed0002224c6a841ed873215843d08d8a8107181447c8d6506b2183a03bc39d0742116a00ac015077601dc0f68b45010625d4026408386060194248874f1e62020c5a9850508060afc18e8550842b0c8c362833d1a05020e04183df07ba26046538b788107020c5be41f981e62a2a0f6c02f0fb2230c74088bd07762e8408781eb809a05fe0798aba821f0d9c18180650e9e056c702821480ef043c08c801500ee0eec0bf87c3023207ac181806509220c8c50e8f3106961f5c15f830d1a2507ae3e18a7101da283a0bdc0f314e1043e00a8077077605ec25180d10cee11843ba845d09a2001c23181eb009a122c08741eb88ba118c26885b707760d9c04984eb1d4623540c68b3d1ac625da0c6c30309220c8c0838d2b02b505ee00a8077077605ec0bfc097009905ee0bd845d08c216dc04e809309a213ac2318b591ac62a041dd8ea301da287c36a898482f705ec1918b4882f73a045408b490606019450e815b0fae05d40bcc0ed143d01de1dd88bd12d601dc0bc804d01e629ba0bcc8bd163a00bc3ec82c71186127c34b88bd00ca1b144b7852502f501de45e83bb00ee01340bc80f3136905e645e83bb06ce03cc0bf8eb508223bac777845f08c605e45478a9b0e062b041ee8bfb180e02820bcccef0d661aa454c8bfb02f105fe461802f0fb203cc740849f0d2e22f41b3839307020e740848e4902fe2a3c54d8703082e2b0460b83dd028e20aa0bfc4db1532305c0bccabf0e062a3203bc077005e1f6416382c111863a0424f8697117a0eec0bc8eb502f610bc22189170d8a23d40f8858303c207b448881b71eb2208414f831f037e056c076868314422474515417980ee00bc3ec88c31d02127c34b839d074a04240bc84e3065e22f4040c0ed145d01de01787d91186127c45e83bb010205ec03b89b482f73ad42178443131e15b2040ccbf0e9e2a3203bc8c3005e1f64740849f0d2e0e4c1ce810909c605ec1978959150a105c3924015802a01dc040817f08ba11f450c80ed14f5020600a8077139a2c541dd8b5303d611742318081130229ec079804d08c2134412f88cf1cfe0bac076818d11a628620f5c01500ee05fe2518b7c820b03b450c4077802a0eec03b8a6301e60134531810508c2138c0768a051042192431c410589462c6203bc3bb002a01dc026810508ba1184245846309a230fc087c3891b820e4c1b686ad0d6e03cc42783c4820b128c04bc0f31501022e2fe8dc080ef005403b808b013a16dc1c1800108c213ac1dd842f0a9e110c15e80970abe18dc2bd857f0c1604140fc409788c2138c34c88210c71022e00a807707020e1c251849f077610bc77584450886022c302809681170d9c2af857b0afe182c08281f919f6022c14e829905fe0a9a045ce81036e022a082c34f059a178414c4097802a01dc1dd849f085e110c1c08387094612641b3849511ea31842c181e111b6025c0fc8cfb16b217f442c8982812f0d9c1a78355059a287414c82eb057e3464401810e80ef024c2518499040a0eec03b83991aa2350443f830d11ea164203bc0930946127c24c8d57077608141b380770abe32ec4b88591021217241ce857b071a15fc3058621000e00040fc87bb069e0a1c14681a7143a114c1ff82eb07b21cbc268869f044a21a2049c45d08c20e2426184eb09c6149203bcd570932127c2518077071a001c4b7810911ea024c14c829f012e17f45c04097840a23143298b548127001c4b78109000212541028d2b1a5a025c166834b069e0bfc0fc82530e2a160c46984511ad6024a04bc20506b20d4c16c82530b0611446b58c7d0127024c2fe89cf127a320c4c1409384de24d4462803480ef128c24f8499073a0e14084817909c6))) (q (q (ReplayFast.packedGroup 6 0xe2600a8057005a126424f883f0dae04221c2c015005a257a1a9c015005a1f641608c650bc20d0e016826307722092124c015005a1f6412488c2865b005401686df0846230c1e48ee30a9623ea124c91501ba24920f8c1f1002900d601687d903e63a545bd86a50069091643e86f683e3018c2c381f084830054016867e83ff230c04981f98a960ada041c01500c2020c01684230b1e3b9c3bf88e709ce0cb420780db0f0106ce00c89e2824f06cc09341f1802a00b4211832d03e107d62a980bc8107219c00a406b88060054016806b014a0e646a48d51086213dc041838e82cf007c0b3835283e30f4c3bf8de907d6139c42287e109320e8a0d9c971002a13cc3358093071e315c22f418d83ea30c2049c015005a024a093c01500c6108c216849f024e23ea0c1c76512d1049e26f890081071004041409381260272059c5870b29029601689668127127c24c80150f320e3a03bc3df10b223ac47640358166014a00ac035002a01dc04981f1024e149404b81830a3d024e03b8093024e02945704077814a049c0f88015006a00bc03b88ff0486229a052c0a5024f07c400a8097006a128c3bb818d024e117400284df09ce1be42ef8dd30ed9029601a81f10366149405241f183fe00520d9c035002a00bc45e88ff03fe090c0524183802a01a42c7803509e619ac1a1832d1e86090421087170a36103c08481b30da5024e00a8f33002a0d0c033866b09e600d424c849f0492071c38b851b0212106c223838d08be000418e824680ef0f2400ac03500ee07c400a8a77002a00d403b81f10ac61ebc0494077806a005403b818303f22db20c1c015117a2f8a08cc7850aa20e14122859104020d6a03bc01506c6112448d80f3155500d601a8097002a060c08c8b6d005e230c3d486fd01e6013443f852300ed060e01a8097002a17e4026818316da29dc2d785168307025c017887b0d75025e04d83cf0af2118201ac097006a07fc0c18b19024e06342798612830700d404b83c9005e21ec53780f315a104f62c3855d197d025e01a813d0306063404b8a8103060634461869702fe127c08488451b0e05b60b68a6083070634279866b00ce0d0c1e4845f08c2126424f82490e2e174c0e38719063a205c24a860b05320bfc1664097831a060c04b418d83fe128c093845d09be1be44408dd30711060e017887b11861a5c079817f093e04244228d87125d05fe20d839d1d6904f601a817f0306163c10a813d012d060e0c6817f030600d430984f30cd6019c22f8461024e0f64231849907ea2d245c0822706dd184e04b84a3024e139c2ef851e8bef2ce465486408a5713cc03386ca831b05fc01a8a7301e62d6409384f315b905fe01a802f10f605fc1e48b04830707fc01a40d180ee2ab2049c0ed142901de0768a40806b005401a8b11002a00bc43d8b2a806b00540c189c9002a14ac2fc818316da128c3ba812708ba001c01484eb126e2dac068809300ee19dc425842f1d461114161818d0daa1884137890b168225f401a8d3f0ea5060e461849f005e1f6416382c1093221ec00a852b06c62ab40c180ed0bee29020c1c02f10f600542fc80ed030629022fbc82110061c2426180fd16f6042441282850e220e743dd86728a57013400a852b009a03cc53b452b802a230c07986fc8683310c10d830506810f261a1866b09e6230c65f845f093e0f242e98eb487130e74422413d8946049c431845d09ce3a9c1c48dd302790c063b3857c84871ebc292802f08a6090a0c4c54b0d8238aa094c4530ed1039e6d587af055e1f4c2b483010532192c0c480e702521e0c29e8c751bce0b320c1c5650305116e4a482990cd20afc1a6830a872b118448c845c86a71f4c383847d188211742cf818509323d441a986f28233046429584a31ade04643ba812708ba001c275846f08b617dc1ca88810c8a212c1a6861281cf0abc00e80e7053110fe6d082b105360cd416683531cd907e63bb8005087e07e230ec589042914963d782af1b8a00742ab8299066a0b341a988db11ae072c30e801d055e0854292408b81162a6230ec30b0f7a04a2292c23b1bf50f9e26888ce848f07446ed81d283f3128c093852b09d6177c22e86770a4a11bc42585f70c260d3474f40a581e605b2045c0ed146900fe123803e80d715242a184990ffd005604580a5005e22f446187d909320b1c16081f9002a0e1415887c7048a0a6c100862306b6052a00ac1f900d626c400a406b83f2100c1dd8363002a1124370806b009907f60768a5283f3029401787d905820b1c0fe81f91b561f3c0ed835d0c3a004c1f387a68c3b02940fc802f048607f41b18449117a022c082865114c1183616082c70bc30ffc19080fc87cf00bc3ec82c71186127c24c87c10fa607bc3f7810883f302940fe88bd06c611241dd804d011605fa035c08b00d607e40798a950bfa29b20fec0a5005e1f6416388bd01160d8c1f381fd002a380c2f0460582560bcc15487ce85070a1c0ed41fd87ce029445e808b0776060c2b487af1349060e0c182831d6a3bac4cf4183805e230c3ec8e81021e12640fe8eb51346060a0feceeb03f90f9e052802f0fb20b0416388bd011600541f385510bc3269412182af1b8a32b418b830a8aa32f8445280fc87cf00541dd80a5118600bc3ec8e81117a022c1f3832f0b2232fc22982431349) (ReplayFast.packedGroup 6 0x5d440487d910420b0407e826305061e22189c11700c2099c0158cff096a1fdc16383b906650bee01582fb10f6292417d802b10f620f2180c87b17b90bee07880f5005621ec4fc403b80760112167c0f515510b1647b890e857b03cc57a4261858a03d415e41a984c206a2162c9f301e22a7a15ec0ed14710ade0768a4884c30b1c16083c883db0c042bf40db8a9e0ebc06d841500a5064e07a8a98831f15a40da85b0817728240768a68814b00bc1cc8d411a9235443d1852f03da3762042c561014a0e6443b8895097e1e8a023c02f031e163c1108f37032609841af80bb191a0bec4644045805e21ec614842d0846018c75a87d9097a0ca425483430872149c3aa83d0807700bc43d805f06c6320421684231d6a011425e8047095213b40d0803b010a057214ac321099109ce2a281a4849300bc450828f1dc9015616784b30a020152121c3030646124471688d309d634aa120c6ff0bc622b2108c607059619c45ab800980120cac37f411784ce0c8c2488d5b058e045c25a420f87fa125a0ffc4eb085107f600d8cca83e3163c034834b06aa09cc74b4147800e21ea0a2c147028a233a0f7c02b10f503fe03380fe83d70a9c14c41dd8a861c5a0cfc3650b0e316a0c8c00300021f7442f80c683130e0c256853302b9029e5fc86b7014d03ee08783f10eb212cc18980fb108a214c29a83ab0aaa11720c3c01f116610f41d388451881060e2b5850482fb15ac2a783ab0c1222520acc29902b21bfa0bcc2ff052905b62d483b6821f0fc440f8907021d041602e810482cf0c0c6534159853e18042ec412781ea29ba08cc4730d25043e1bc875881cf13cc22f84610976019c23a873501cd043650580ed14d504161f9801b030e14743cd40918002001c39683870876037c11b84e700a61e7c04840e7872e0f4206ec003000e1d82051c0cb014608bc0f08597095e17046e840d38b1a0d22068c015131a169c4cd40a9802a28cc2d38a44814f3a4420b825f015233a2041c663014d0126024808281170f7c04540ab87be08940b4409d81ea29da04bc363115d024e112820e809316dc35f85f30305011602f8015072202fc0d084aa806b00d41b18ca3005212d467f804500920ca4709408b90b234740f0868f11e6209201ac3a503e6034c2db83a5006a355a041c01517bd02060788a1a80ef0eb4409406b81e629e2019cdad1665005600a802d0eea024c019806b00ee00540168061074200840414077806602040108015103201dc045408180ee00cc04b80d1002a00cc04080e70932029443f408181ba00cc04b804d002a00b40d5809300ee230c3d48403014a127c3db8431111202ac10884d102b202740408a8d13f22b1456182ef18fd020604081fd10fa0642073c01508ba1f94237887e81bb01dc0198015005a1ea420180a50e2a21fc3db815908b502760168cd70a6a000c1c087e0812701dc00a802d006606ac04b837d073611d4237874b03ba0ea4218838a80ef005401680330356025c282889d094a0434620856700be059c45c403380660054016809d03f20af2019c03301ce01dc19c8083058a05e2041c0dd067100ce0738015005a01dc03083a1067218a40098093021e020c00a802d00c20e84009804d01e603bc01940e7802a01dc016806106c630bc19c802501bb05f45be408b820a05b203bc08b01ce037400a802d06c62ff403b8119024e10040f781f0824f046404580e7002a01dc0bc88c3070a126424f818909b9046604580e7002a0dcc0bc40e7802a00b41b18bfd04860efc07340dd802a00b41b1808b17fa01dc0098129103230a41f580e716b226145c18ae116da2e1420d8a1e8117022c06e832d16f903765dc80dd02f22e8408c82110156223406841199186126400a808b00ee015c08c838913423ad41c7841f056d04662fc835281bb2df40f580dd1186126400a808b00ee1c244d0838e81bb005401688010fb1022e0ff8b7c80ef00540168565048201dc030862906720e84045817d0046043c1ce408b802a01dc31481270116067a03bc1270aca01dc0bc808b85620a6c6d083350492046203bc56502f2049c2b28015005a03741d1804d0422022c0798a8d155a258c03b89f8874703741d14241824e159400a836310e2248412086290672024c087804d0c522d645b68b19143e26145c283df13ba1acc32c8c0516062e02120c921002a21c409381ff16922d645b68b1904822612073c015005a0d8c5fe80e704850b1624f801506c63cd40168bfd04ce05241c282c51b6a33f220dc4db08da358a0f7c01500c6108c61481ef12111006799849f093200542118127120613cc1fac6c108bd07c600a846108ba0e5426f87370d8207c4207419f8562067c21f40e7803a039a1f5c01306c6001445782f8870b00b43c287d9188a06dc163879086e736ac3c28c65188a03f219cc015005a02720f7c3810709020e00a802d00c20e84211858f1d4e1a740f8872d042a139c1b987811d0a021c22580831b99043e1818a1d0672043a0bec015005a0d8c1338149096a01143f68329050e356a049c015005a0d8c0a484b5008a024c16381ef0652017c27182f702fa05821e7c02d0fb20b0426180fd04c620921c4c015005a230c24f836300ae325c1c48189056d037600a802d0fb20b1c16088c312e203741e4c1b70f610e8e461839d83f2)) (q (ReplayFast.packedGroup 6 0x134c70940558092011c02a8bcd014a2a7a02ac049015a00ec0248055008e00bc0bf85a7011603cc026875b18d6267478181590c5e2fc20acc02f06c6200c6358159057d015602a802f10f62e6a0bfc02f060105661908c6a8093012407a89af005e21ec02485ee80ab00bc43d830505aa0a6c2f4821a8093011c024820500aa03d40ac82cb10f600bc10f8aa882b303d4553803b008e056402480f506c600bc04580f701e225cc0264055808e015401d8159009203d455380f50b4e2afc2988aba82b3011c07a814382862a72051cbe711762f02024c0a30e9a03d455380f50e9a012455d40a3814603d4543802f10f62a32051c04701ea028c0bf8aa6814700ec0238363005e21ec0ac8933155a03dc02680f10e9e068c4fc8abf199a028c4b14159805e21ec55d4143805e21ec556410d853a050c14c4047808e04344ea8047021a03fe017887b13c1011e023810d153e0434056c02f04cd011e086803b015a011c07f8bcd059619c414e829f05d6168c5e4819f178d03fe017887b01e62bfc07f8bf1027a2fb207fc25f044e21b40768a4901fe15344a283791339011e0238bcd171a0b2c0ac414985c60522023c02f10f62e6c0238882815b04340448883117602b2086c10d05960a741758299053e21ec017800703261bfc171814901ea2a1c0cec5a31546067c55041498442163c0a4419390f600bc1c2410d8bde03d4553803b01ea064c07b825f005e0d94530806701e227e407f88031266258c086822501960f946758abf0d12161c61985e70411064e07b8a61008e2a320acc0690442163c37f8299053a0b8c0a4c477033a1c120a1c29f05d6168a052c75b12c101563ad885c807700ec32b803b029222ec0a180550149050e01d81428293274c07a89ac828722ec4f341178a5a069a056c0f315dd00ee01d8117032605640a181df179e2eac5de8b8d06c201fc2b080d304be38a40268bcd059621ec2ad8671015a001c2c8829f0292029c4c8868109fd077e08b803b028605640ef82cb059e087e14e82eb11de135407a88cf150d050e08b815904ea00ec10f8bbd01a62f341658a9f11ca0c8c026814309ae342a10fc159022e0cb40bfc2cb064621720acc193022e00ec0bf82cb033e087c11c8bab171a2f24056825f179605644364239822e064c0bf803b043e357c16580ad053a0bac07a8a87154a33a40acc6870d46056210fc58f1a820e2a0efc1170659064e08b82c482ff045c1968bcc822f00bc43d817f022e02940c98bb283471624017830300ca08fc681821f047209941af80fd058232320bfc11700aa22ec5d9819300ab05fc017856101ba35441cc88bb00aa1e8c1f48894822f22ec5f688bb106500ee0d1803b022e0e2c298827307022a4c5d880f304be077c4a88652870300bc07a8a9715320b2c44f42738c8622ec29883630b1a32ec1c441179a82252c2c68381071e045c54f8bc904be03cc1398652822f03d407b8117154d0e3e38f8b8c870322ec052403b834600ec5d780f51529086e10d8388807700ec162cd23178d045e3ad804c80770b14102894b117600bc4198ab501e6077c6358d13053e0e0408b803a858b0e3c68788310b1a0b121c7c94b11760e245cb894b1176223c1c4c3050b1a36620d1c58b0112068c6a08d9b0b16350445d83891765068e0d18089117620cc6c9438b9abe2eaa1c4c0891069068e04481a3070b022407b87ea814f199405340ff86ca03fa1c0c87509162e621bec0670b0e1e721bcc3e50da10dce2ab850486a70d9c666434989a21c5a1a1c4630b3d07f61b081fc81470f7c405865f01450ce623f859e866701743cb432982ba1ccc38b42fb845e0f9403d417780ce2f4a0a4c01b00b209e420288550756335c0ba8e2e822f2054340410d844a1b4467540d3882e2752068c81d0d6102a61b38cba810b0f2c2128844806b00d41998085022e22ec2988bec810b00ac43d8085006a0ccc21580d306c600ac0bb810d02922e645ed8bb10116034402b8c97156203b4054414982ee021408680350666034c0a48b8915120bec49188be85f7034c2158b95005621d44c489470d06070414f8b970c7a0ffa0a4c10d02ee021401a833308562f742d38bb2821b05dc01a8333021a05243e082c7079e2cb20bbc2fb006a05dc5fb42fb866600d4069832905f62e82194c333024e021419485a703250ca601a833308562f8c17dc1770069021619988bb06660bec0428bec85f70ccc45d833310660216015808484e70a7c635804c84cf21ec55a41a383462bba0bbc02b0c7a18343ec4093956203b4522404582ee058201dc1c1044a266201ac02b05f600ec08b827312460114194809300c200d467f82670969024e026887b173621ec5f98301133a136c17780930d1e1a3435c86db19de16ec30c4329822e00ac43d8b30808b011413942678fae099a139c117005621ec5e641178076217408b804580760112133c06104ce00ac40d85531cb209cc6824117807600ac07b887b15e900ee17d802b022e21ec141833306520ce45988b9b007600ac43d8bdd0116267219cc32905f600ac43d805f113a2eca194c02b10f60bec1418333022e00ec1948339068603d4546434381ea2ab40458962867300ac43d8126865300ac02f889d06510cce015887b179a00ac43d832d81ea2a9a194c87b03250a0e02f802b002e) (ReplayFast.packedGroup 6 0xf741ef8180829306e40e74147803e1204797414580ae0ff43894143836a07da093c4ad0d4d049607b8adc820b121c17482b30d9e0412030c0611299026e123853c8107007c71e848501360654041403f86c200fa019c3690065047e0f38200822b00543d14111802a3ada086c7850aa10416088850e81ff00546b940fb86ce1122070c0170ead034e00a8a66815b00d458940098376002201ac035007502ae2328c0c80930124055803b162502ae01d8d42814b005c02c81750f7a2f4c16d853c807f200c13c840502ea0164047803f0865022e64583071ace21344694083893a30fa02ac083078901461b38cb880930054587803b809200ec45d800914d203d404540498092002400a80bb0f862c92024c0490076012400480151651012602a80090092270c00480151381012602a8009009229ac00a8a6880930b2c02a80090116005414e805101761284161867900922c6c7a7860708323a82024c2cb00120154045829d05d619c432a801501e62b2c3ad804901f60f9c590408b91762c8a02ac00900aa03d445d8a6880ab0024093403b8012049c598400980760294165829d10f6000433886550e9a0964004801500a2022c2fc87c505c6015407d845902a6167c15f860313ad022e01d80a505960a74338874d04b2002400a80ad0f8a0b8c045870501560814185834f040626bc069819f12c1034e165810d0ae902ae05282cb00760a7405687c50ce2014412c82e301161c142b98009002a02ac0d789d0815b00ec05286710caa002400a81c90157013407989ae814f0b040f540a5801200ec00a89da81170cdc23b830a80ab0b8c18682bf0f86396a028c2cb0e720a72024c6710caa072400a84f30a2216b407d87171882041471140098076015405280ad0092047c045836900120eec20b825f1c52013402880a2814b0154024808b00120eec01d80f3009a0da400a80a50ce221ec165874d0caa000414e80fb05d613440928153119e2d5c07683830b3e288a052c417002a0d9c5c985fd01562f644ca86bd00b2029c35680ed147a005c0ba859f0672118c239870b06da12545ea83d907261574219857b0b36156a02ac04900aa00ec00a8aa70c0e2a8202ac08b00120eec01d8961002a0c8c10a84910596162414f8bd901a203b44ca82431479012601d8009077617e402680d301e602b402482cb053a0bac0a2805480930eec2fc80488117002401d808b014a045407f80ad014619c412c887b05961bfc186829d05c60bac15f80e1119d047e00a8aa8822b005454840ff802a047c55340a580120eec01d808b01fe03cc0268115014a00545d680518ce20b2c32a829d00a203ea052c03b014a050c00a87c317a9050e00a8142822b00545c98b870ce2096443d82cb0dfe0c341718115057d03fe00a80ff064608541658bad06e6050e0768a3c823f19c443d82cb0dfe181c1868e5b0bfd045600a87c3171d03fe1dd8960811700ec00a80090116034c05680a30ce22a4414f894b04be194c55140d39226034a024cc651af601340a2804881a731946bd834081170eec4b24055882e27a2024c41704be15b433384d105d6117c14d862d0bd6161417c400980760054004804900aa2a741b48015011613cc03380fb154d022e04580ad002a028c3388aa914b20a7c177819c81470054553408b802a0e1c396858f024a08445534055809200241b4803b002a01545e1867104b221ec165874d0dfe0a7c32a8001053a180417182eb177e181c3018b8b01460afc0798ce9009a1a1c07d86a302a60d0c2ed4055809200241b4803b002a034c02a84f30a56019c22f858708c603ec5c98d7317b20f44113808a81f7118422f84bb0a2219c416586ff0b5a179438b849302ea0c7202ac01501a6015415e867104b20b2c37f829f053a0b8c175830b0b460d3c19b80f30e0a1ff40cf8af281a700541c3872d00d213cc0798af50ce20b2c0a486fe8093002401d8049028607240a3801509e2393c3ae858b0e8a3a642318eb712b62a1c478822501170f641b740498bf225840e4814706d200542788e4f0eba162c74c8eb71ae612ec28a8545106e11a45ea400980760054024808b153a2a4401d8009015a00545548aa701a619c43a68a59053e195407d82ef0b462a8a004c015070e1cb42c7812515222a9c5ab8d410ce20b2c00440ad802a2a1a045c0490076005454e801502da2a42024c03b002a01240458ba917860296338825910f60b2c37f830d05c60afc23e87c30a0a0cac22e408b8076022c05280d301e602b2069c4f300ce117c069867104b20b2c37f85ad05c6179438b8107057d034e279845f00ce00545d68d730e6a0f42056c01515d22bd433882cb0e9a0a7c32a829d01f60bac2d18af2814b00545c38b930ce2096443d82cb0dfe0c3417182bf030e2e3a045c0f30e5a0e1c09284f30b1e00545748af51a8206bc33882cb0481015600a80f315c501262fc80490ce219540e48960809300545d6816d178500ee01d804913aa012401d80fe808f037c391403b8092011c02a803b179a2a7c5de82cb01a609d40798aef06461d3437f829d171a1884175825f0cce045408f87b2807700bc43d8049156a00bc02480470076029443d817f005e0d8c5cd80f3011601344ce8803056d029601d8047009205fc017887b005e105c079804d03462fc41ee8c150726)))) (q (q (ReplayFast.packedGroup 6 0x344c01f82b6812b02541448252856f0654024814d077608ec14f808b04860bac15b8b430b462dc215bc2b70b46083a1a0c14d01c205d402c80170a9e120472383d900aa03842a1846302ea01641a48c0a867b005c18981a68673040c0ba801705261bec469850d0a5a1024695854f0627003c720428982ea016400b808f051210ca141c2990f7a0b6c36784c70536065402c86f30426003c0aa8267008e21bc695424382ea016400b86fb11a614b427c85490a161434070808f007a390211dc1750d560c0c11c88d30a5a13e4285850d0d9e10cc1558237047508ae006804907b2088c11583c2831301640ba880906ce200c1898242829b0654141803a80bb11cc0ba8059002a13cc02e8461029a0622197c015167d0c8e00a82e2863f36bc37386c90b310c76470803a801b0164391803d00190c6e07a801a85df0bbc56b43139042124418182a5100a2572170c4eb0342322214bc2e10de509d64a388d084df29fc5b1801504dd068e010856f00ca0c0c19781a3047509c6295851e84df03d45b9419d855e067204ec09d16d200545ad400f84263002006c00f042600320adc6e516dd045e0b0811702b5002e0058cb284c309bc1b1836504ea0c541b08b4f118a189211ec36316c9084e1b3821306c62d7407a8840842715643b4803483cf0aa4158831d115a0c7c14e40278a9e183c19840138f0a004c01381e703720abc15487cd07b61e141ae81da83731e141898299195a114c16381b8822b3b5c69b811482d70ac40f48da31ca205ac10941c58db200bc771842f0a861f9c76b4173838a00ec0b9823d0493000443d811f9b42047c163835a838b00ec19c8173807608d42eb832304c20714138803b0ad21da436c817309b2074436e8296838b00ec0ccc8b5059606620b9c03b0646098413885d70ad21da4124833d0db205cc0e2831b0c7105ce01d88a902e50cf601783411d4614bc2a18ed68647098401d802f0fe200542d2427186c622bc01d4199805e00ec2b481e9033222d46d18793067a09c2130c9db068600ec191878d04c10d0e01d831d13b503160f480c4857300742b482b5036a0ae40e74341937a3ad219dc1750d9e1ef426384890a82139438b4339800a08f218ac3150a750cde0cf855f0ef60acc47e88a2863b07a418e433585da00ea195cd6f016a0e9c0fc8660865335142e1860e864700544eb42bb9b420ac47ac82bb05960b1c0a5811f06b509c613885cb0af908f64ec80150b6506660f48be1047a16240cc83bd04fa073218fc34506761f3c382431d8f0a21ec16586710e0a0f8414e834503b222b218ac015138d0c4e0f38bc4849729d407a8b5c83a729d40c0c0f315ad05e60c082c702f107462b481d103a6092c3e7405580aa2d42172c62f08cd0ae62b482b885c30b8417281d0860b0b64180cbe1114a1e1446f407780ee2b7a174c2e916ed04b65b0822f12f501de07b8b70802300441ac812d00ed0be61fa845f08c21b0c1ab42b98f9e06d415c42f58076009c3ec8e6f0c190ba607a8a8285c7083c5a142d9862600ea16ac05f01810b0e07a882e84f3284c12fc0ef15ad083e07a8a70820b01e450b40dd80d62b6a03cc0ed14f1015607a8a728037005453c875f01ba15841cc893100f229c408289ab003629dc140895704be032c07889ed1c2212e41ec8d1f14f9006e1dd875f020a26ac03c8a7112620e6400a8a79082e097c00d8a8309aa01540658d4112ae09e42c8401b80f229c408289ab04be105c3af89310732158400a853114fa1c9c4ab801b041e31a41bd88f907b2144c262854714c6001430d848c820b037400a810514f101e606e801514f201e4082c02d058501e603c8a7713560e642b080dd002a29e407b8a5501e20b0c35589ed00022a0c0828c6909aa29fc2318e910d661a8c248829f0bb901e600a8a790b1e01e441742c381e222744f641198d26046423c82c302110b3e1ea8ee107a50b261f68119038e0b0e42285ac857b2dc415bc0f514f900961b380248503006c1f98d8a84e7167c23984630e36062425382c3053e14f2102c20513e603bc52c405d80ba05d4279832882270c6408987bb0c9200443884267808e05d400b8433011e037c12c41138ef60acc23f8cd3062a044a023c047054a04b43de4047904205d440480fd0386011a132c3fb08490966129873b1be1082e1058258829b0b0c1b3869100c613cc101882102ea118437d85ad01fa057424d80d5016e02e40e3814c82e33b140b841498032052212cc78f01da22120a5c2b10536052c31d85490f8d090626a8842847f0c0c761423b86060c8c798859c84730c0c0328160846b0d94774422181da2aca10fc0f101ea27da10ec857155d0866010856f048e0c7c10c421b98e613e210ccebd1d7e0dfa0c6c5690319084651f80ed155108261548f58831b03f40da818c840b03cc3c542038592077a100c1f7002a21e41ca41f788be1b0c08841eb802a3a1a0efc2ff0539072e010846a83670074157819d1e760a6c14c82f51bf60b6c0c041a3846a073c1408218833b06cc11d805b0e92155c2b181cb1c9a087414c82d9108e3bda0c0c1811bf50656157829905360cd400e817510421ef446b88470a79064e1758dc4830f13546b1417f87ca05fa0c0cbd10a7905fe114880d104505b635786b907be363c65e415982c2057c02f82f082a7) (q (ReplayFast.packedGroup 6 0x322c16b808f18ca06d43e78da7039d025635986a301e236bc508408d811a04ac6d58c8b0f063194047c23d115d023600c8dab18d6322c16b82030eb6025c0a18b5e80b316140428c6b19160b5c183862f0c5a1a8424786310c660afc2b4818d0116062c02c80190256058c0a1830f0a72063c12b808d0be217d404b85070766133a046cc6b0dda322a045c30702b1021643284f505f1017600a8a1701ea27b2029ceab0af9011e023830d002a014c43d8bd480a7022c028c01501da29d2023c47b011a0ab402986150ad6011c29083770a320142023c05d010a11ec023845e811b11ec22f845d0ad617b414d829903f212fc44c87f305ba17cc132861080bb072c23d845f08ba014c30a830d002a21ec01d863d0352017443c408b83960c340c180151476284c01d863d03520812042c1cb0cde0cac0cb405d821e05f402e40538306014c00a821080bb15ac23d808500a1014e029805d08f636240c1801504f101760e5803a80a70f1c23d8d89103e0c3405a845d122a13a4029812111221e02029c56b103e1ee423d8377122a18bc206830d016a12dc6c484e90f01011e00a85d508b9010e5a8809d00163cec181897f015a0f7c5ae836300822dbc14d8703053e1c045b84041844608bc11f858916e100fe53c80f3105a2b6a01ec2af052e042a006ceb9017d002e0a6800b013a0034279805d08bd00360ba800d060608e411d88d30a5a08c42a680b70d690036005814d013a01640068175002e161c6f483f90a9a023c19980b1088a0c44167400d801a208401e400d8016053404e8089008e05340ca817500b20034469887302ba0bac17f84ed007e0124021833b04de0a7c15280fd05120f6402082bd044e2d0c5a58b3d0c2e1bd46d740438a9a05d402c801705661b3c0468483038e023a01fc05902ea05742728089002e1bbc02187bd0a7a00fc16d83188087234c17f805902ea05744398017054a03f4144878901aa1fd444580c2807f1b3c7a587bc801b15340ba8059002e003436787bd098e00fc19d8489015e0fdc047403f8a9a05d400b877b011a055c01f86cc801b153415282ab0566003407080430e4610cc05783f70912150c695805303be03f2029c54d00861c8c057800d01c20acc21983f700a61222021c00d01c2118c0a682b305560a7c0ca822304a600fc14482870516139429683d90912174c262858301162c52006c2b3032a0aac152854d06ca05d402c801700860034129803f069e0a24143828b1cba0f2c08b86ef0c42160c2b8855a801b05d402c80170e460034057873f0de6014e1a7883a808f05d402c84d10df6057417b82ff007a011c391843300a615341fb80af011a0a9415980fd01be025407081dd0de5025626886fb00b205d40ae84890a8639ea046c6cf0f7a0a6426388dc80a7011c39184330896134437d82f7007a0bfc02c817502ba10242a085490a260cf2023c00b029a0274268803f8a9a1bec17b819504a60a2c143835905fe01640ba815d1ace053400b803f12461bbc05c81a10a7a0f5c32282b30526155c3b981ed16bd00fe37d82f7032a094c14483d906b2088c01e82ff05d601640ba815d029a012401f829f056609bc020ce3b16862d1c18f8b3c807f053402c87bd06760a6466f82f1014a0b344ef8b5e807b002c0a6819502ea016404e83f30129002e005803d0f7a05d402c82991042202416d80fc801700f436787bd098e0eec0a6817500b2005c0058c85031211f414d829905060bac46e815d09a20234197400b877608ec01e86cf0512144c1ec8359069e118c635814d02ea016400b803f113a325c141800b09a213e42a2840903861e246058260807f00f414d82eb05320eec11d828906b21b3c3de84c7029a05d402c801711ba1b34020804305160b8c04684d102ba05341dd823b007a0a6405286cf05060dd42bf8b5e807b05d402c82a50556202407e8289069e014c01f83bb02ea016400b803d0a86132c26680e3034e248c3c482870516160c02340e38a861524643813e808f05345af403d807e040c0ba80170626053415282b3007e040c02983bb007a1bec14980e300b205d40ae86fb002e390438b821302aa011c43740e382ea016400b8d13008639046338bd305a22df201ec3bb00a608ec01f814d02ea016400b84d101c614b446982eb028a344c1158bd3007a023459f422b807e040c0ba80171c8105161dd803f00a6038c2a2850d020605d402c80170812011c72040e38a1a042427c825707fa0ce46454053807e040c15582a5053e06540ba8059002e117c40484d101fa167c144800f045500fe15582a502ea0164070803f08e6202407e828900a6095c27d84eb02b9014e15582a500b205d401f880901fa0a241ec801701c211e423e801508c60534159826f053e0eec0ca840901c6111c3668223050e014c0458b0d04e62c5a045c67d0e022d5201fc0e105560a941dd819502ea016400b823b028a00fc109800f19f6022c12182ff04ce011c07e82b701be0dc4366828700a5051611d82ab054a06540ba80590a2610cc14488090386094a01fc0e105560a941dd817500b2005c01f814512aa0ada0a2c2ab054a05d402c80171a2612040a28109125a0684121815d05fe14a407e80d50f1209fc06142b785660aac152817500b21224404854f01fa1024144403f81c20acc00b83410912) (ReplayFast.packedGroup 6 0x5422a8b3f00b201f40288a130b9e015453a802512f6223404e85870a56060202cc0150ad21ebc6c040378a8a1b8a001c94b0b0a0d9c6f28003002a0162001c03b03de31946bd807b00761f6400182630c19000e1b3858500f61f64160855b0b8a3824632800300761ee4026809908d200540ed82f50c1a0ecc13b835507720a1c147828d00ae01e41cf81a5022201a406184e11ea210a420584350a9e009c48686f301f21b1c037873100e61f4401b807102761d0201bc7db0f7e1f7c3c38729023a00dc067407380ea01cc39e85b90e5501be403806f0ff216e43f1406f82de01bc38e87790e8e03a43b7407989f63a6c06140698f72069408880c309c23d44205876310a21fec037877c80cb1f3c0a4406183ea031a02ec26304d203f202dc02b17f9015600a8b4c80a722342fe8982808b030c021c4fb0349010613e819a807f0b1c3ec40278a8a153c0f54001804e000408682c705fa0a72019c1c50a9e005408a4031813e1e52013c2d90001005e00b856303d207b45f280271b51005e2b180531d562f94198401193da002c4ab4001800203d401f801100aa006c53d4011800203dc0088017009a000407a80310c3a29f2018c03f002200c40578017013a00b418a802900020f7407880f700ba0134005803307861acc32c80f512ae202c4984031802e0044018804d01ee0002019c0650002004400b809d09a2135406482330612011405a4031807e00c400b809d0d560c0c064804100aa010c1ef803302ce04ba019c017013a00fc020805506061aac064804307ba0004019800b0101010e00b809d0002135401f80f1019a09bc3bd805c8083094416180018062005c04e8043008200040fe897f07c6254c5b8400180820f64021803f006200046c58b6e8083005c04e8011007e00c4056805b0052034c53c893901e62b6c05080310d66196403480df0082349a02dc031008601ac56d82510209010e018804300d2285a021c031002e010c06e4011807e00c40dd8079014a285c0d9801d00c20d8c67b802900b6019415780110532054414d88a50cb501e60788069806201e201fc24b00630054018808912f500c60368031002a00fc2b780210c361eb450982a90346097a01fc017013a01b4018801508aa01f40348b61025a0f8c01f8a130a0a3104460874f09a23d441e1822d183900fe00b809d002a01a45b083e308aa01f4018804704de0a8401f406992a600c201fc22f0e0100c600a8d81002e027400a8b4d08aa00944bd8a7501e62b5c79d8215092201f42c4829f01a22d82012c0150111005e00b8305007e163c1384017807e01a400b80b901da163c01884f31c3e041c7a1840f0a920092018c305007e00540e94025802a04640938108802f005c182803f002a2d9200bc03f060a01a40e4808d006200942c786cb0592046400b84e703e21d447538441046e0244034858f0d9605c407181fb05be04d417384590bf5038e33d8100806300fc1a98015060a00c401f80e3060a00542c787a502322d92071c305007e00541648b64802f005c16481191d4e1114713403f81c60c1401f41078a8215142768e1681db038c18280ed007d040e23885ed097e1172076c305002a06bc2ae8b5e81c7115407183010069014e0f2805281c71cb41818d0c81c325ec1f28b6081bf25fc0058a1681930ba400a8b668183064c0bf40b9803e241c620837308fa1f5427381851cc20fbc19283d2813f027c37940b787c205aa041c561010502d60018254800f0d3400340af815e26fa007c00f066902c63bd8319036200d41b3807b02261a4401d40af81320122048c09106a502960528d4300c20074078805c814b012407b80f501e227b479d8a54813f31242608e12812f14dc2998ea8812b00d4531408f969a015600a8054811b00740ce405986ce0162045ccdd0282117a044cd810016074a042c5051b0101f60568015161d01ee015803a80b338fc5af400786960cfc13540039296000c28183071b8a00d40038b4d0a622d4a003c0070006140c1838dc5006a34941378089013a022c3e0800b18d6322c16b829f0d5616141ef815312ee25fc4b684651b5e1bac02c8685020e0704111855b0b621c3c1a882070e1901660018503060e371401a8d2504de002c044809d000e0f7c4bf896d02a6022c635829f0b0a1ba437586af0d0a33e40df81c107260784111855b130216c430f82170c62172431f8984800f000c28183071b8a00d40058d2504de1aac044809d18d60a7c2c28085006a2c3459e897909fe089402c86830d02134432e86b917f201f403d83c11c0205940648411013e09740b089c5000e0b52045c0030a060c1c6e280351a4a002c635829f0d5602242c283d9013a09bc0428b0d167a25e427f822500b21a0c268865d0c5a01f40b2808a810b00d43558089013a31ac14f830700b21344316808b02ca0214056897f010a2d0c1128d6911a102162328e391b5d016601a83c30d66307c02c808509fe25fc0668978810b00d405680cd161901665a180cd1679000e04280030ad2157401a815a800731ac64582d7052a02346d58ce70b0a02146358c8b05ae0a7c0448307011e080c3ad809701fa06d404e805904de0b9426884ef1df6000c0c783d90129000e1478285052217340e78429000600040608116812b0f0c605809516a1023e2c28dab18d6))) (q (q (ReplayFast.packedGroup 6 0x8d45bc82eb02fd001600e82af000a15a43d640058006006c00e82af000a31ac6e282eb02fe01da002c003003a001413782af0036032412080c116e1006e004808e802303e4008401581be0372008c0f500223432006c00304950026001800d003600243af824a8013007c006801b00122df45af8981073609ec0148b79071a1044013809d048a0052013c0290f560b4a00fc00d0036186c587875f1629006e001874300690036001800d006a031400d8bd5000600343c680348037000c006801f0002002401a856f005e051c0018035007e0abc013803c802b00041b48014801b006c006831b1a9e003200dc6e5001b000c5b780030036003430d80ac8037000c5ba400d800600244bf8001001a089400f8b5d0b7e362c041831507b205a404e400b800601aa004c0030016186c004801b15ba01ac30d80090016049400dc61b0012002c00d804d05022b5a00dc0030c36002407b8b5d01e6006a00ac00301f2003c0058015003e009400680350f1a15bc01b40258c36009201bc2af16922e4c3c28769005e14f401f80278572091a012c003004900561da8014804700541da8003002a003c0118a0f006a009c516880f006e28c426a81870156253c5158019049a2c1c51440378eb628ba013c003006a3684158801719ce0b2c7ac80b70295008e0018023004b00d4107402380160abc635801d000a083c3c68ba7131609045d240158006289c5a180230069003e00a800e80471e345cd40158006204400a8508802f09240024015800600d43c682af18ee20ca007c17b15a500365a18003800600dc0298024800700940348055006e00940018001002a0b0400b803b0c7a0034007807f1d2a07cc2e3825d00460ca402c804f041a1a3c5d6816d1786018c09c87c9004e07ac2e885210b05008e01b81f31d2a01fc00782c7058218f407e80030002157c05480b1054e18d4492813301b6040c2c8804b0f920422006c025058e0b0401b8017007618f407e807b0006000400680470abe02a405881a9054e18d44928043020616445dd8063072e008c05f80d7010e21141e8400d806e00941608017007618f403d82c700060054194800d0ac235040d58059116e011407580510086206c02b8063110e03fa028c0030002039c07d8590808b00dc2b080030a8a0e9c08887190af60dec6b2845105aa0642006c02505820ca41638037002e00ec31e80fd00f60d9c02285570c1a017c028854b0a8a009c08886911042010c27e8063083a00343d24051806e000c00a85d100a2160a02fc015006e00941608017007618f4163807b008a155c30680030002096407e8d7b03c222dc03880610a56017c41080bb01122f0a030c01506ce009401d807b0086015c74d80ff08520f3403e806080af030c06380571cb101c62a58545004e044441084fd008610747424045865203f401b800300b222dc03888950af6009c221845110420112038c0150a420ec4220844f0a8a37ca02cc58103d9005e01b8003002a158c17681e9016e07b419480170662046c226805080ab0094034807080a70a7414c831d05460762028c521076100960008015167e005453a8037004a0144587864f1afd0146001801516c225ec114805100aa014c070809d06de118c22f8e4f09a213cc5b382ef10c1014600a8561010900de00a803700d22f5201bc01516bd00266f7803a800700540048003006e002c1be8646806f000c02c80508007014400480690776000c2b487af023e18142bb807300e9000e1dd8051001201a401d807b00060204039803705ee01e40458263014e0172045c057002a02f406380d703fe03fa01bc07300d2005414d82e10f62035413180371835020602880090076005403d836700fb1a44102400380a2002401d8def00f60d9c34883bb00d201d4028807b0102000c028806900f600241b3803b0d2237bc01381f709c613ac08485210652085c03e400380a201ec01d8073002a01a4001800906ce1a4405d8def00ae17dc0f088db0386022402e81d50cd1022601381f709c613ac08484b10776005421484d1026e031c72e814f05360a7c0df86830d720f141e184370b7616f420989290fd206b44244071800200545c9400980a201a400483bb00e20224045804d011a173c0008015172600544ca8015165200544468bac811b005403480ef1479022e14d800300020a64163830b062e01a42b487af023e316403a408980a201c400483bb00d20d9c03e855d0ab602243c287af023e07a403a81ed0b36046a044c07d00a201c400a803b00f618f478187d9058e03f4155820480fb0144034807c80eb000c100407180e201ec03a808185821f6203ac009077601d41908f5880fb00545ea407580e200ec03d805f00e601a407e805d00ea0a6c03c80bd01b2018403d81da80f313ec72e811080eb01c403d81db00e200ec03d807500d20a4c1708015051a0b5401bc4290006005401b8cdd08b901d602f8069053a209c0eb828d00c20b5472e80fe80e301c4039c2ff18c501c600182bb041215a43c281b50f9e022c0e6406f836a1f3c0e7406990f60b2c33881e700f5002600a805906fa002459085690f5e191a004c01500d2002202cc01500b2246c11a803b03de2bd2034c1ef1785016602c8069002a01242b487af040901a60f780f30145016600a800903de03cc55340518002) (ReplayFast.packedGroup 5 0x6c007800901fa001c10c8dab004e000c01a802118a615bc01c806702be086c29385291d5100260018001006a0ad415782c7001a006c04d4005802a002c0148025003a00240158013000a006400189268013000c004802b000a024c00180050056004400f8017148d007e0018011000a00ac2eb8199148500460018005002600ac004801102e6032c036802f003e175c236848f0046000c0178069026204542a780e50e42048c557401f800600ac00b82208023000c4a18941005e008a004c0050b2600241c980110059002601580050012000c0178363004e1bc44934009803e002200cc02f0032093c47f8069006500ae07880f5000a01a44fc401d8052002c00e8785002a3114213401d803a1e1401582c7055201743e781da805b000c10f821c803b000c3c28005188a0a6c0db820a801b0ae41a58569056a007400682af05e600ea012c0050a7e000c48f400f8f0a0744154800e8047005c03487850ad207a46d18bb703da0b1c1a881b505520732007c56900dd002e00180ad01ea0252004c001002a002c004802f00623254007400b806e00b4004802506d204a40058022806f00240178363005a1bc40074031806223dc01b4031803a00b60168407006d008e01b802506d203c40114025800600c41da802511ed00ee0bc81d0807316840f281e3005e008436e80410b5609b2003c02f012e001c0d34037800600c60188005117d00c60018a88805b000c0dd80350051008e0118a248053001416180030209009e001820a80371e1412d82a900c9005600180151256000c00a8005147100566a7806906590046001803503d2209475a8d9f064d0026001800105c500160018009000a00d41578c77058900260028009001b000c01a82af0371002600480050017000c0178035003a1e1405882af00610016000800506460032002c011002a0274005801b000a0f7c01384570091009e00d800b002a0274002800d005a09d46a140158036001400680150092248c33a80b312da0e4c58b801f868e0f9411485b50f95005600a80118022002a00ac00d001623443578015003e05dc686401f801a006c49d813d127e24f419b83e5184a09ba00ac01b001a0894468865d0d5e00541f2800b01ea29f409e8a7a802b0dac69383930cea0c52005c0030036001400680f9015a002c56d80df002a02740bb893916de067c4688b710cba1abc1f282fb06d600e40de40158006001405680f900162b6c06f8225003600341ef8015062a09d446880290cba349c49c4015800603e40058adb01be0014056801b001a00b413a4005800603e4002801500220016002809d055e007400d864f1b8a)) (q (ReplayFast.packedGroup 1 0x60018001006a15bc00a803905390006001803506c2000402d8021194215bc0948009004d00060008003006a00842b780150ed216840f181e5058e) (ReplayFast.packedGroup 0 0x148001000600d2000c1bb000a002c30d80010586000c000861b0209))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25244 : (runProg 6 (evenMask 217) (s25244,get4 s25244 0) p25244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h75 h89 h119 h121 h126
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u19 := (R u55 (R u51 (R u49 Z2588 49) 51) 55)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u112 (R u96 Z3306 96) 112) 126)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s25244 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5184,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1040,Z7195,Z1040,Z1040⟩,Z1967,Z3052⟩,⟨⟨Z282,Z5998,Z282,Z282⟩,⟨(R u96 Z1232 96),(R (R (R Z7330 u19 19) u59 59) u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2177,Z3491⟩,⟨⟨Z478,Z6346,Z478,Z478⟩,⟨(R u89 Z1505 89),(R Z7474 u52 52),(R u89 Z1505 89),(R u89 Z1505 89)⟩,Z2347,Z4032⟩,⟨⟨Z715,(R (R Z6965 u19 19) u52 52),Z715,Z715⟩,⟨Z1796,(R (R Z7625 u19 19) u59 59),Z1796,Z1796⟩,(R Z2678 u115 115),Z4878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5253,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1094 u81 81),Z7228,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z2014,(R u126 Z3139 126)⟩,⟨⟨Z320,Z6102,Z320,Z320⟩,⟨Z1327,(R (R (R Z7364 u35 35) u52 52) u75 75),Z1327,Z1327⟩,Z2227,Z3617⟩,⟨⟨(R u9 Z525 9),Z6538,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u126 (R u96 Z1558 96) 126),(R Z7531 u35 35),(R u126 (R u96 Z1558 96) 126),(R u126 (R u96 Z1558 96) 126)⟩,(R u48 Z2407 48),Z4744⟩,⟨⟨Z765,(R Z7024 u52 52),Z765,Z765⟩,⟨Z1852,(R (R Z7676 u52 52) u59 59),Z1852,Z1852⟩,(R u126 Z2771 126),Z4952⟩⟩,⟨⟨⟨Z175,Z5309,Z175,Z175⟩,⟨Z1131,(R Z7270 u59 59),Z1131,Z1131⟩,(R u112 Z2061 112),(R (R Z3258 u119 119) u128 128)⟩,⟨⟨Z349,(R Z6182 u19 19),Z349,Z349⟩,⟨(R u89 Z1388 89),(R Z7391 u75 75),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2275 112),Z3677⟩,⟨⟨(R u9 Z625 9),(R Z6863 u52 52),(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1605 96),(R Z7570 u19 19),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2472 112),Z4769⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7086 u35 35),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7773 u35 35),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2840,Z5062⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5658,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1175,(R (R Z7305 u59 59) u75 75),Z1175,Z1175⟩,(R (R Z2135 u73 73) u121 121),Z3382⟩,⟨⟨Z392,(R Z6266 u75 75),Z392,Z392⟩,⟨(R u96 Z1451 96),(R (R Z7421 u19 19) u59 59),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2327,Z3830⟩,⟨⟨(R Z669 u73 73),(R Z6927 u75 75),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7600 u19 19) u35 35),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2551 113),Z4808⟩,⟨⟨Z989,(R Z7156 u59 59),Z989,Z989⟩,⟨Z1932,(R Z7805 u52 52),Z1932,Z1932⟩,(R u126 Z2985 126),Z5101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5213,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1063 u5 5) u17 17),(R Z7206 u35 35),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,Z1971,Z3092⟩,⟨⟨Z291,(R Z6038 u75 75),Z291,Z291⟩,⟨(R u96 Z1241 96),(R Z7336 u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2183,Z3519⟩,⟨⟨Z505,Z6374,Z505,Z505⟩,⟨Z1512,(R Z7481 u59 59),Z1512,Z1512⟩,(R u48 Z2363 48),Z4240⟩,⟨⟨Z721,Z6975,Z721,Z721⟩,⟨(R Z1812 u115 115),Z7645,(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u113 Z2714 113),Z4912⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5272,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1105,(R Z7232 u52 52),Z1105,Z1105⟩,(R Z2024 u119 119),Z3146⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z6118 u19 19),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1338 89),(R (R Z7369 u35 35) u75 75),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R Z2238 u75 75),Z3632⟩,⟨⟨Z590,(R (R Z6595 u35 35) u59 59),Z590,Z590⟩,⟨(R u32 Z1573 32),(R (R Z7537 u35 35) u59 59),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2429 112),Z4753⟩,⟨⟨Z777,(R Z7051 u59 59),Z777,Z777⟩,⟨Z1857,(R Z7733 u35 35),Z1857,Z1857⟩,(R u126 Z2777 126),Z4969⟩⟩,⟨⟨⟨Z183,Z5430,Z183,Z183⟩,⟨Z1138,(R Z7276 u59 59),Z1138,Z1138⟩,(R u112 Z2070 112),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z353,Z6202,Z353,Z353⟩,⟨(R u89 Z1399 89),Z7399,(R u89 Z1399 89),(R u89 Z1399 89)⟩,(R u112 Z2285 112),Z3758⟩,⟨⟨Z634,(R Z6871 u52 52),Z634,Z634⟩,⟨(R u32 Z1642 32),(R (R Z7576 u19 19) u59 59),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2477 112),Z4776⟩,⟨⟨Z927,(R Z7099 u19 19),Z927,Z927⟩,⟨Z1900,(R Z7777 u35 35),Z1900,Z1900⟩,Z2878,Z5067⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5733,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1191,(R (R Z7311 u35 35) u75 75),Z1191,Z1191⟩,Z2146,Z3394⟩,⟨⟨Z404,(R (R Z6286 u59 59) u75 75),Z404,Z404⟩,⟨(R u96 Z1458 96),(R Z7444 u35 35),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2333,Z3848⟩,⟨⟨Z677,(R Z6940 u52 52),Z677,Z677⟩,⟨Z1712,(R Z7605 u19 19),Z1712,Z1712⟩,(R u113 Z2555 113),Z4821⟩,⟨⟨Z1019,Z7164,Z1019,Z1019⟩,⟨Z1951,(R Z7818 u52 52),Z1951,Z1951⟩,(R u126 Z2990 126),Z5114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5221,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7217 u19 19),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z1977,(R Z3103 u128 128)⟩,⟨⟨Z296,Z6062,Z296,Z296⟩,⟨(R u96 Z1247 96),(R (R Z7353 u35 35) u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2187,Z3525⟩,⟨⟨(R Z509 u73 73),(R Z6422 u19 19),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1531 32),(R Z7493 u19 19),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2378 112),Z4536⟩,⟨⟨Z736,(R Z7002 u35 35),Z736,Z736⟩,⟨(R Z1817 u115 115),(R Z7655 u35 35),(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R Z2731 u119 119),Z4923⟩⟩,⟨⟨⟨(R Z139 u75 75),Z5281,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1115,Z7237,Z1115,Z1115⟩,(R Z2028 u119 119),(R u126 Z3192 126)⟩,⟨⟨Z333,Z6138,Z333,Z333⟩,⟨(R u89 Z1342 89),(R Z7378 u75 75),(R u89 Z1342 89),(R u89 Z1342 89)⟩,Z2242,Z3641⟩,⟨⟨(R Z612 u75 75),(R (R Z6766 u19 19) u75 75),(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1580 32),(R Z7550 u59 59),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2433 112),Z4758⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7062 u52 52) u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1866,Z7749,Z1866,Z1866⟩,Z2783,Z4993⟩⟩,⟨⟨⟨Z191,Z5480,Z191,Z191⟩,⟨Z1142,Z7284,Z1142,Z1142⟩,(R u112 Z2076 112),Z3328⟩,⟨⟨Z379,(R Z6226 u59 59),Z379,Z379⟩,⟨(R u32 Z1425 32),(R Z7409 u59 59),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2295,Z3764⟩,⟨⟨Z652,Z6910,Z652,Z652⟩,⟨(R u96 Z1646 96),(R Z7590 u19 19),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2483 112),Z4785⟩,⟨⟨(R Z933 u81 81),(R Z7109 u35 35),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1919,(R (R Z7782 u35 35) u52 52),Z1919,Z1919⟩,(R (R Z2890 u119 119) u128 128),Z5091⟩⟩,⟨⟨⟨Z262,Z5879,Z262,Z262⟩,⟨(R Z1198 u119 119),(R (R Z7320 u19 19) u75 75),(R Z1198 u119 119),(R Z1198 u119 119)⟩,Z2165,Z3437⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z6302,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R Z1489 u25 25),(R (R Z7455 u35 35) u52 52),(R Z1489 u25 25),(R Z1489 u25 25)⟩,Z2338,Z3866⟩,⟨⟨Z694,(R Z6950 u35 35),Z694,Z694⟩,⟨Z1749,(R Z7613 u19 19),Z1749,Z1749⟩,Z2574,Z4851⟩,⟨⟨Z1024,(R Z7178 u75 75),Z1024,Z1024⟩,⟨Z1956,(R Z7825 u59 59),Z1956,Z1956⟩,Z3032,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5231,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1089 u81 81),(R (R Z7221 u19 19) u52 52),(R Z1089 u81 81),(R Z1089 u81 81)⟩,(R u55 Z1997 55),(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z300,(R Z6078 u52 52),Z300,Z300⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R Z7360 u59 59) u75 75),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,Z2217,Z3596⟩,⟨⟨(R u9 Z516 9),Z6462,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1548 96),(R (R Z7499 u19 19) u59 59),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u126 (R u112 Z2388 112) 126),Z4737⟩,⟨⟨Z740,(R Z7016 u52 52),Z740,Z740⟩,⟨Z1847,Z7668,Z1847,Z1847⟩,(R (R (R Z2759 u50 50) u53 53) u62 62),Z4932⟩⟩,⟨⟨⟨Z160,Z5298,Z160,Z160⟩,⟨Z1125,(R Z7258 u35 35),Z1125,Z1125⟩,(R u48 Z2045 48),(R (R u126 Z3207 126) u128 128)⟩,⟨⟨Z344,(R Z6162 u59 59),Z344,Z344⟩,⟨Z1350,(R (R Z7385 u52 52) u75 75),Z1350,Z1350⟩,(R u48 Z2261 48),Z3668⟩,⟨⟨(R u9 Z619 9),(R Z6811 u19 19),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1601 96),Z7558,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2437 112),Z4762⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7069 u19 19),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1870,(R (R Z7757 u52 52) u59 59),Z1870,Z1870⟩,(R u55 Z2796 55),Z5023⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5561,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1146,(R (R Z7298 u35 35) u75 75),Z1146,Z1146⟩,Z2110,Z3372⟩,⟨⟨Z385,(R Z6246 u75 75),Z385,Z385⟩,⟨(R u96 Z1444 96),(R Z7415 u19 19),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2314,Z3817⟩,⟨⟨Z664,(R Z6920 u75 75),Z664,Z664⟩,⟨(R u96 Z1652 96),(R (R Z7595 u19 19) u59 59),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2509 113),Z4803⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z7142 u35 35),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1924,(R (R Z7789 u35 35) u59 59),Z1924,Z1924⟩,(R (R (R Z2968 u50 50) u57 57) u62 62),Z5095⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5962,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),(R (R Z7325 u19 19) u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2169,Z3460⟩,⟨⟨Z459,Z6322,Z459,Z459⟩,⟨(R u89 Z1499 89),Z7461,(R u89 Z1499 89),(R u89 Z1499 89)⟩,Z2342,Z3875⟩,⟨⟨Z704,(R Z6961 u19 19),Z704,Z704⟩,⟨Z1760,(R (R Z7618 u19 19) u52 52),Z1760,Z1760⟩,Z2674,Z4870⟩,⟨⟨Z1036,(R (R Z7186 u59 59) u75 75),Z1036,Z1036⟩,Z1960,(R (R Z3047 u115 115) u121 121),Z5161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5186,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1041,(R Z7200 u59 59),Z1041,Z1041⟩,Z1968,Z3080⟩,⟨⟨Z283,Z6002,Z283,Z283⟩,⟨(R u96 Z1235 96),(R (R Z7331 u19 19) u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2178,Z3495⟩,⟨⟨Z501,Z6354,Z501,Z501⟩,⟨(R u89 Z1509 89),(R Z7476 u52 52),(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u48 Z2349 48),Z4124⟩,⟨⟨Z716,(R Z6966 u19 19),Z716,Z716⟩,⟨Z1798,(R (R Z7630 u19 19) u59 59),Z1798,Z1798⟩,(R Z2679 u115 115),Z4889⟩⟩,⟨⟨⟨Z87,Z5263,Z87,Z87⟩,⟨Z1095,(R Z7229 u35 35),Z1095,Z1095⟩,Z2016,(R u126 Z3140 126)⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R Z6106 u75 75),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1335 89),(R (R Z7365 u35 35) u75 75),(R u89 Z1335 89),(R u89 Z1335 89)⟩,Z2229,Z3618⟩,⟨⟨Z567,Z6542,Z567,Z567⟩,⟨(R u96 Z1559 96),(R Z7532 u35 35),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2408 48),Z4745⟩,⟨⟨(R Z772 u75 75),(R (R Z7025 u52 52) u59 59),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1853,Z7679,Z1853,Z1853⟩,Z2773,Z4954⟩⟩,⟨⟨⟨Z176,Z5330,Z176,Z176⟩,⟨Z1133,(R Z7272 u52 52),Z1133,Z1133⟩,(R u112 Z2064 112),(R (R Z3259 u119 119) u128 128)⟩,⟨⟨Z350,Z6186,Z350,Z350⟩,⟨(R u89 Z1390 89),(R (R Z7395 u59 59) u75 75),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u112 Z2279 112),Z3733⟩,⟨⟨Z628,Z6864,Z628,Z628⟩,⟨(R u96 Z1606 96),(R Z7571 u19 19),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2473 112),Z4770⟩,⟨⟨Z920,Z7088,Z920,Z920⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7774 u35 35) u59 59),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u55 Z2843 55),Z5064⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5693,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1180,(R (R Z7307 u19 19) u75 75),Z1180,Z1180⟩,Z2136,Z3384⟩,⟨⟨Z395,(R (R Z6270 u52 52) u75 75),Z395,Z395⟩,⟨(R u96 Z1452 96),(R Z7425 u35 35),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2328,Z3831⟩,⟨⟨(R Z670 u73 73),(R (R Z6930 u59 59) u75 75),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7602 u19 19) u35 35),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2552 113),Z4812⟩,⟨⟨Z1016,(R Z7158 u52 52),Z1016,Z1016⟩,⟨Z1934,(R (R Z7806 u52 52) u59 59),Z1934,Z1934⟩,Z2987,Z5106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5214,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z7208,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,Z1972,Z3093⟩,⟨⟨Z292,Z6042,Z292,Z292⟩,⟨(R u96 Z1242 96),(R (R Z7337 u52 52) u75 75),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2184,Z3521⟩,⟨⟨(R Z506 u73 73),(R Z6402 u19 19),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1516,(R Z7486 u59 59),Z1516,Z1516⟩,(R u112 Z2375 112),Z4392⟩,⟨⟨Z723,(R Z6980 u59 59),Z723,Z723⟩,⟨Z1813,(R Z7652 u35 35),Z1813,Z1813⟩,(R u113 Z2724 113),Z4915⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5277,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1107,Z7233,Z1107,Z1107⟩,Z2025,Z3147⟩,⟨⟨Z329,Z6122,Z329,Z329⟩,⟨(R u89 Z1339 89),(R (R Z7371 u52 52) u75 75),(R u89 Z1339 89),(R u89 Z1339 89)⟩,(R Z2239 u75 75),Z3633⟩,⟨⟨Z591,Z6610,Z591,Z591⟩,⟨(R u32 Z1575 32),(R Z7544 u59 59),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2430 112),Z4754⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7055 u19 19) u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1858,(R Z7734 u35 35),Z1858,Z1858⟩,(R u126 Z2778 126),Z4971⟩⟩,⟨⟨⟨Z188,Z5455,Z188,Z188⟩,⟨Z1139,(R Z7278 u52 52),Z1139,Z1139⟩,(R u112 Z2071 112),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z354,Z6206,Z354,Z354⟩,⟨(R u89 Z1401 89),(R Z7402 u35 35),(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u112 Z2286 112),Z3759⟩,⟨⟨(R u9 Z637 9),Z6875,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1643 96),(R Z7577 u19 19),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2478 112),Z4778⟩,⟨⟨(R Z930 u81 81),(R Z7100 u19 19),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1905,(R Z7779 u35 35),Z1905,Z1905⟩,Z2879,Z5068⟩⟩,⟨⟨⟨Z244,Z5743,Z244,Z244⟩,⟨Z1195,(R Z7313 u75 75),Z1195,Z1195⟩,Z2150,Z3395⟩,⟨⟨Z405,(R Z6290 u75 75),Z405,Z405⟩,⟨Z1466,(R Z7451 u59 59),Z1466,Z1466⟩,Z2334,Z3849⟩,⟨⟨Z678,(R Z6944 u59 59),Z678,Z678⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7606 u19 19) u52 52),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u113 Z2556 113),Z4831⟩,⟨⟨Z1021,(R Z7173 u75 75),Z1021,Z1021⟩,⟨Z1953,(R Z7820 u52 52),Z1953,Z1953⟩,(R u126 Z2991 126),Z5120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5224,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,(R (R Z7218 u19 19) u35 35),Z1070,Z1070⟩,(R u55 Z1991 55),(R Z3104 u128 128)⟩,⟨⟨Z297,(R Z6066 u35 35),Z297,Z297⟩,⟨(R u89 Z1281 89),(R Z7355 u75 75),(R u89 Z1281 89),(R u89 Z1281 89)⟩,Z2188,Z3528⟩,⟨⟨(R Z510 u73 73),(R (R Z6426 u19 19) u52 52),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1533 32),(R Z7494 u19 19),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2385 112),Z4733⟩,⟨⟨Z737,(R Z7004 u35 35),Z737,Z737⟩,⟨Z1818,(R (R Z7658 u35 35) u59 59),Z1818,Z1818⟩,Z2734,Z4926⟩⟩,⟨⟨⟨Z141,Z5287,Z141,Z141⟩,⟨Z1119,Z7250,Z1119,Z1119⟩,(R Z2029 u119 119),(R u126 Z3193 126)⟩,⟨⟨Z336,Z6142,Z336,Z336⟩,⟨(R u89 Z1343 89),(R Z7380 u75 75),(R u89 Z1343 89),(R u89 Z1343 89)⟩,(R u48 Z2249 48),Z3661⟩,⟨⟨(R Z614 u75 75),(R (R Z6777 u59 59) u75 75),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1582 32),(R Z7552 u52 52),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2434 112),Z4759⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7065 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1867,(R Z7752 u59 59),Z1867,Z1867⟩,(R u55 (R u51 Z2792 51) 55),Z4994⟩⟩,⟨⟨⟨Z192,Z5494,Z192,Z192⟩,⟨Z1143,(R Z7285 u59 59),Z1143,Z1143⟩,Z2079,Z3335⟩,⟨⟨Z380,(R Z6234 u75 75),Z380,Z380⟩,⟨(R u32 Z1430 32),(R Z7411 u19 19),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2300,Z3810⟩,⟨⟨Z654,(R Z6915 u59 59),Z654,Z654⟩,⟨(R u96 Z1648 96),(R (R Z7591 u19 19) u52 52),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2485 112),Z4799⟩,⟨⟨(R Z934 u81 81),Z7130,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1920,(R (R Z7784 u35 35) u52 52),Z1920,Z1920⟩,(R (R Z2891 u119 119) u128 128),Z5092⟩⟩,⟨⟨⟨Z263,(R Z5891 u75 75),Z263,Z263⟩,⟨(R Z1199 u119 119),(R (R Z7322 u19 19) u75 75),(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2166,Z3451⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z6310,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1490,(R Z7456 u35 35),Z1490,Z1490⟩,Z2339,Z3868⟩,⟨⟨Z695,Z6951,Z695,Z695⟩,⟨Z1752,(R Z7615 u19 19),Z1752,Z1752⟩,Z2669,Z4854⟩,⟨⟨Z1025,(R (R Z7179 u35 35) u75 75),Z1025,Z1025⟩,⟨Z1957,(R Z7832 u59 59),Z1957,Z1957⟩,Z3035,Z5157⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5234,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1090 u81 81),(R Z7222 u19 19),(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z2004,(R u126 Z3133 126)⟩,⟨⟨Z308,Z6082,Z308,Z308⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z7361 u75 75),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,Z2218,Z3613⟩,⟨⟨Z518,Z6466,Z518,Z518⟩,⟨(R u126 (R u96 Z1549 96) 126),(R Z7503 u35 35),(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,(R u112 Z2389 112),Z4740⟩,⟨⟨Z747,Z7017,Z747,Z747⟩,⟨Z1848,(R Z7671 u59 59),Z1848,Z1848⟩,Z2764,Z4933⟩⟩,⟨⟨⟨Z161,Z5303,Z161,Z161⟩,⟨Z1127,(R (R Z7259 u35 35) u52 52),Z1127,Z1127⟩,(R u48 Z2048 48),(R (R u126 Z3208 126) u128 128)⟩,⟨⟨Z346,(R Z6170 u75 75),Z346,Z346⟩,⟨Z1351,(R (R (R Z7386 u52 52) u59 59) u75 75),Z1351,Z1351⟩,(R u112 Z2269 112),Z3670⟩,⟨⟨Z621,(R (R Z6812 u19 19) u52 52),Z621,Z621⟩,⟨(R u96 Z1602 96),(R Z7559 u59 59),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2456 48),Z4763⟩,⟨⟨Z883,(R Z7073 u35 35),Z883,Z883⟩,⟨Z1871,Z7760,Z1871,Z1871⟩,(R u55 (R u51 Z2804 51) 55),Z5024⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5603,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1147,(R Z7299 u75 75),Z1147,Z1147⟩,(R Z2130 u121 121),Z3375⟩,⟨⟨Z386,(R Z6254 u75 75),Z386,Z386⟩,⟨(R u96 Z1445 96),(R Z7416 u19 19),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2315,Z3823⟩,⟨⟨(R Z665 u73 73),(R (R Z6923 u35 35) u75 75),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1653 96),(R (R Z7597 u19 19) u35 35),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z4804⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R (R Z7143 u35 35) u59 59),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1927,Z7798,Z1927,Z1927⟩,(R (R Z2970 u50 50) u57 57),Z5096⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z5966 u75 75),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),(R (R (R Z7326 u19 19) u52 52) u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2170,Z3465⟩,⟨⟨(R u9 Z460 9),(R Z6326 u52 52),(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1500,(R Z7466 u59 59),Z1500,Z1500⟩,Z2344,Z3881⟩,⟨⟨Z706,(R (R Z6962 u19 19) u35 35),Z706,Z706⟩,⟨Z1761,(R (R Z7620 u19 19) u52 52),Z1761,Z1761⟩,(R Z2675 u115 115),Z4871⟩,⟨⟨Z1037,(R Z7189 u19 19),Z1037,Z1037⟩,Z1962,(R Z3048 u121 121),Z5164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5203,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,(R Z7202 u19 19),Z1042,Z1042⟩,Z1969,Z3086⟩,⟨⟨Z284,Z6030,Z284,Z284⟩,⟨(R u96 Z1236 96),(R Z7333 u75 75),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2180,Z3496⟩,⟨⟨Z502,Z6362,Z502,Z502⟩,⟨(R u89 Z1510 89),(R (R Z7477 u52 52) u59 59),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u48 Z2352 48),Z4220⟩,⟨⟨Z719,(R (R Z6969 u19 19) u59 59),Z719,Z719⟩,⟨Z1800,(R (R Z7632 u19 19) u59 59),Z1800,Z1800⟩,(R u113 Z2712 113),Z4904⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5264,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,Z7230,Z1101,Z1101⟩,Z2018,(R u126 Z3141 126)⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z6110,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 Z1336 89),(R (R Z7367 u35 35) u75 75),(R u89 Z1336 89),(R u89 Z1336 89)⟩,Z2232,Z3619⟩,⟨⟨Z574,(R Z6570 u35 35),Z574,Z574⟩,⟨(R u126 (R u96 Z1560 96) 126),(R (R Z7533 u35 35) u52 52),(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,(R u48 Z2410 48),Z4746⟩,⟨⟨(R Z773 u75 75),Z7028,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1854,(R Z7685 u59 59),Z1854,Z1854⟩,(R u126 Z2774 126),Z4957⟩⟩,⟨⟨⟨Z179,Z5368,Z179,Z179⟩,⟨Z1134,Z7273,Z1134,Z1134⟩,(R u112 Z2065 112),(R (R Z3261 u119 119) u128 128)⟩,⟨⟨Z351,Z6194,Z351,Z351⟩,⟨Z1395,(R (R Z7397 u59 59) u75 75),Z1395,Z1395⟩,(R u112 Z2280 112),Z3741⟩,⟨⟨(R u9 Z630 9),(R Z6867 u59 59),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1607 96),(R (R Z7572 u19 19) u52 52),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2474 112),Z4773⟩,⟨⟨Z923,(R Z7097 u19 19),Z923,Z923⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7775 u35 35),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u55 Z2844 55),Z5065⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5712,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1185,(R Z7308 u75 75),Z1185,Z1185⟩,Z2144,Z3385⟩,⟨⟨Z401,(R Z6274 u75 75),Z401,Z401⟩,⟨(R u96 Z1456 96),Z7427,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2330,Z3842⟩,⟨⟨Z671,Z6932,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7603 u19 19) u35 35) u59 59),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2553 113),Z4816⟩,⟨⟨Z1017,(R Z7160 u52 52),Z1017,Z1017⟩,⟨Z1943,Z7809,Z1943,Z1943⟩,Z2988,Z5107⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z5217,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7213 u59 59),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z1974,(R Z3099 u128 128)⟩,⟨⟨Z294,Z6046,Z294,Z294⟩,⟨(R u96 Z1244 96),(R (R Z7341 u59 59) u75 75),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2185,Z3522⟩,⟨⟨(R Z507 u73 73),(R (R Z6414 u19 19) u35 35),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1520 32),(R Z7491 u19 19),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2376 112),Z4396⟩,⟨⟨Z724,Z6994,Z724,Z724⟩,⟨(R Z1814 u115 115),(R Z7653 u35 35),(R Z1814 u115 115),(R Z1814 u115 115)⟩,(R u113 Z2725 113),Z4916⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5279,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1112,Z7235,Z1112,Z1112⟩,(R Z2026 u119 119),(R Z3157 u121 121)⟩,⟨⟨Z330,Z6130,Z330,Z330⟩,⟨(R u89 Z1340 89),(R (R Z7375 u59 59) u75 75),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R Z2240 u75 75),Z3635⟩,⟨⟨Z605,(R Z6622 u59 59),Z605,Z605⟩,⟨(R u32 Z1576 32),(R Z7546 u52 52),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2431 112),Z4755⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7058 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1860,(R (R Z7739 u35 35) u59 59),Z1860,Z1860⟩,Z2779,Z4974⟩⟩,⟨⟨⟨Z189,Z5459,Z189,Z189⟩,⟨Z1140,(R Z7280 u52 52),Z1140,Z1140⟩,(R u112 Z2073 112),Z3318⟩,⟨⟨Z377,(R Z6210 u52 52),Z377,Z377⟩,⟨(R Z1411 u75 75),(R Z7405 u52 52),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u112 Z2287 112),Z3762⟩,⟨⟨Z647,(R Z6904 u19 19),Z647,Z647⟩,⟨(R u96 Z1644 96),(R (R Z7588 u19 19) u35 35),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2480 112),Z4779⟩,⟨⟨(R Z931 u81 81),(R (R Z7101 u19 19) u52 52),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1912,(R (R Z7780 u35 35) u59 59),Z1912,Z1912⟩,Z2882,Z5069⟩⟩,⟨⟨⟨Z247,Z5744,Z247,Z247⟩,⟨(R Z1196 u119 119),(R (R Z7314 u52 52) u75 75),(R Z1196 u119 119),(R Z1196 u119 119)⟩,Z2156,Z3397⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z6294,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1480,(R Z7453 u35 35),Z1480,Z1480⟩,Z2336,Z3854⟩,⟨⟨Z679,(R Z6946 u19 19),Z679,Z679⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7610 u19 19) u59 59),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u113 Z2557 113),Z4844⟩,⟨⟨Z1022,(R (R Z7175 u19 19) u75 75),Z1022,Z1022⟩,⟨Z1954,(R (R Z7821 u52 52) u59 59),Z1954,Z1954⟩,(R Z2996 u121 121),Z5139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5227,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,(R Z7219 u19 19),Z1072,Z1072⟩,Z1992,Z3105⟩,⟨⟨Z298,Z6070,Z298,Z298⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R (R Z7356 u52 52) u75 75),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,Z2189,Z3589⟩,⟨⟨(R u9 Z513 9),Z6454,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1546 96),(R (R Z7495 u19 19) u52 52),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u126 (R u112 Z2386 112) 126),Z4734⟩,⟨⟨Z738,(R (R Z7007 u35 35) u59 59),Z738,Z738⟩,⟨Z1845,Z7660,Z1845,Z1845⟩,(R (R (R Z2755 u50 50) u53 53) u62 62),Z4928⟩⟩,⟨⟨⟨Z158,Z5288,Z158,Z158⟩,⟨Z1122,(R Z7255 u59 59),Z1122,Z1122⟩,Z2030,(R u126 Z3203 126)⟩,⟨⟨Z342,Z6150,Z342,Z342⟩,⟨Z1347,(R (R Z7381 u59 59) u75 75),Z1347,Z1347⟩,(R u48 Z2255 48),Z3663⟩,⟨⟨(R Z616 u75 75),(R Z6808 u19 19),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1599 96),(R Z7554 u52 52),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2435 112),Z4760⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7066 u59 59) u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1868,(R Z7754 u52 52),Z1868,Z1868⟩,(R u55 (R u51 Z2794 51) 55),Z5007⟩⟩,⟨⟨⟨Z193,Z5524,Z193,Z193⟩,⟨Z1144,(R (R Z7294 u19 19) u75 75),Z1144,Z1144⟩,Z2083,Z3337⟩,⟨⟨Z382,(R Z6238 u75 75),Z382,Z382⟩,⟨(R u32 Z1432 32),(R Z7413 u19 19),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2312,Z3813⟩,⟨⟨Z658,(R Z6918 u75 75),Z658,Z658⟩,⟨(R u96 Z1649 96),(R Z7592 u19 19),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R u112 Z2487 112) u128 128),Z4801⟩,⟨⟨Z967,(R Z7138 u35 35),Z967,Z967⟩,⟨Z1922,(R (R (R Z7785 u35 35) u52 52) u59 59),Z1922,Z1922⟩,(R Z2892 u128 128),Z5093⟩⟩,⟨⟨⟨Z267,Z5895,Z267,Z267⟩,⟨(R Z1200 u119 119),(R (R (R Z7323 u19 19) u35 35) u75 75),(R Z1200 u119 119),(R Z1200 u119 119)⟩,Z2167,Z3452⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R Z6314 u35 35),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u89 Z1497 89),(R (R Z7459 u35 35) u59 59),(R u89 Z1497 89),(R u89 Z1497 89)⟩,Z2340,Z3869⟩,⟨⟨Z702,Z6952,Z702,Z702⟩,⟨Z1755,(R (R Z7616 u19 19) u59 59),Z1755,Z1755⟩,Z2672,Z4868⟩,⟨⟨Z1027,(R Z7181 u75 75),Z1027,Z1027⟩,⟨Z1958,(R Z7834 u52 52),Z1958,Z1958⟩,Z3044,Z5158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5242,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1091 u81 81),(R Z7224 u19 19),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2007,(R u126 Z3134 126)⟩,⟨⟨Z309,Z6090,Z309,Z309⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R Z7362 u35 35) u75 75),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,Z2223,Z3614⟩,⟨⟨Z519,(R Z6486 u59 59),Z519,Z519⟩,⟨(R u96 Z1556 96),(R Z7510 u59 59),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u126 (R u112 Z2390 112) 126),Z4742⟩,⟨⟨Z748,(R Z7020 u59 59),Z748,Z748⟩,⟨Z1850,(R Z7673 u52 52),Z1850,Z1850⟩,(R u126 Z2768 126),Z4936⟩⟩,⟨⟨⟨Z172,Z5304,Z172,Z172⟩,⟨Z1128,(R (R Z7263 u35 35) u59 59),Z1128,Z1128⟩,(R u48 Z2050 48),(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z347,Z6174,Z347,Z347⟩,⟨Z1353,(R Z7389 u75 75),Z1353,Z1353⟩,(R u112 Z2273 112),Z3672⟩,⟨⟨Z622,(R Z6813 u19 19),Z622,Z622⟩,⟨(R u96 Z1603 96),(R Z7568 u19 19),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2457 48),Z4764⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7077,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1873,(R Z7769 u35 35),Z1873,Z1873⟩,(R u55 (R u51 Z2806 51) 55),Z5042⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5618,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,(R Z7300 u75 75),Z1148,Z1148⟩,(R (R Z2133 u73 73) u121 121),Z3378⟩,⟨⟨Z389,(R (R Z6258 u35 35) u75 75),Z389,Z389⟩,⟨(R u96 Z1446 96),(R (R Z7417 u19 19) u52 52),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2319,Z3827⟩,⟨⟨(R Z666 u73 73),(R Z6925 u75 75),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1655 96),(R (R Z7598 u19 19) u35 35),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2549 113),Z4805⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R Z7152 u52 52),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1930,(R Z7801 u59 59),Z1930,Z1930⟩,(R (R (R Z2971 u50 50) u57 57) u62 62),Z5097⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5970,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1221 32),(R (R Z7327 u19 19) u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2171,Z3488⟩,⟨⟨Z471,Z6330,Z471,Z471⟩,⟨(R u89 Z1503 89),(R Z7468 u52 52),(R u89 Z1503 89),(R u89 Z1503 89)⟩,Z2345,Z3886⟩,⟨⟨Z707,(R Z6963 u19 19),Z707,Z707⟩,⟨Z1762,(R (R (R Z7621 u19 19) u52 52) u59 59),Z1762,Z1762⟩,(R Z2676 u115 115),Z4875⟩,⟨⟨Z1038,Z7190,Z1038,Z1038⟩,Z1963,(R (R Z3049 u115 115) u121 121),Z5178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5211,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1044,Z7205,Z1044,Z1044⟩,Z1970,Z3087⟩,⟨⟨Z286,Z6034,Z286,Z286⟩,⟨(R u96 Z1238 96),(R (R Z7334 u35 35) u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2182,Z3517⟩,⟨⟨Z504,Z6370,Z504,Z504⟩,⟨(R u89 Z1511 89),Z7480,(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u48 Z2361 48),Z4236⟩,⟨⟨Z720,(R Z6973 u35 35),Z720,Z720⟩,⟨Z1809,(R Z7643 u35 35),Z1809,Z1809⟩,(R u113 Z2713 113),Z4906⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5267,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,Z7231,Z1102,Z1102⟩,Z2021,Z3145⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z6114,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1337 89),(R (R (R Z7368 u35 35) u59 59) u75 75),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R Z2237 u75 75),Z3620⟩,⟨⟨Z588,(R Z6574 u35 35),Z588,Z588⟩,⟨(R u126 (R u96 Z1561 96) 126),(R Z7534 u35 35),(R u126 (R u96 Z1561 96) 126),(R u126 (R u96 Z1561 96) 126)⟩,(R u112 Z2428 112),Z4751⟩,⟨⟨(R Z775 u75 75),(R Z7029 u59 59),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1856,(R Z7687 u59 59),Z1856,Z1856⟩,(R u126 Z2775 126),Z4961⟩⟩,⟨⟨⟨Z180,Z5422,Z180,Z180⟩,⟨Z1137,Z7275,Z1137,Z1137⟩,(R u112 Z2067 112),(R (R Z3262 u119 119) u128 128)⟩,⟨⟨Z352,(R Z6198 u35 35),Z352,Z352⟩,⟨(R u89 Z1397 89),(R Z7398 u19 19),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2281 112),Z3756⟩,⟨⟨(R u9 Z631 9),(R Z6869 u52 52),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1608 96),(R Z7573 u19 19),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2476 112),Z4775⟩,⟨⟨Z926,(R (R Z7098 u19 19) u35 35),Z926,Z926⟩,⟨Z1899,(R (R Z7776 u35 35) u52 52),Z1899,Z1899⟩,(R Z2866 u52 52),Z5066⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5720,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1186,(R Z7310 u75 75),Z1186,Z1186⟩,Z2145,Z3388⟩,⟨⟨Z403,(R Z6282 u75 75),Z403,Z403⟩,⟨(R u96 Z1457 96),(R Z7432 u59 59),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2332,Z3845⟩,⟨⟨Z676,Z6934,Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7604 u19 19) u35 35),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2554 113),Z4817⟩,⟨⟨Z1018,(R (R Z7161 u52 52) u59 59),Z1018,Z1018⟩,⟨Z1948,(R Z7815 u59 59),Z1948,Z1948⟩,(R u126 Z2989 126),Z5108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5218,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7215 u19 19),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z1976,(R Z3101 u128 128)⟩,⟨⟨Z295,Z6054,Z295,Z295⟩,⟨(R u96 Z1245 96),(R Z7342 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2186,Z3524⟩,⟨⟨(R Z508 u73 73),(R Z6418 u19 19),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1522 32),(R (R Z7492 u19 19) u35 35),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u126 (R u112 Z2377 112) 126),Z4528⟩,⟨⟨Z735,(R Z6999 u59 59),Z735,Z735⟩,⟨(R Z1815 u115 115),(R (R Z7654 u35 35) u52 52),(R Z1815 u115 115),(R Z1815 u115 115)⟩,(R u113 Z2726 113),Z4922⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5280,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,(R Z7236 u59 59),Z1114,Z1114⟩,(R Z2027 u119 119),(R u126 Z3189 126)⟩,⟨⟨Z331,(R Z6134 u35 35),Z331,Z331⟩,⟨(R u89 Z1341 89),(R (R Z7377 u52 52) u75 75),(R u89 Z1341 89),(R u89 Z1341 89)⟩,(R Z2241 u75 75),Z3639⟩,⟨⟨Z606,Z6634,Z606,Z606⟩,⟨(R u32 Z1578 32),Z7547,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2432 112),Z4756⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7059 u35 35) u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1863,(R Z7748 u52 52),Z1863,Z1863⟩,(R u126 Z2780 126),Z4984⟩⟩,⟨⟨⟨Z190,Z5473,Z190,Z190⟩,⟨Z1141,(R (R Z7281 u52 52) u59 59),Z1141,Z1141⟩,(R u112 Z2074 112),Z3322⟩,⟨⟨Z378,Z6214,Z378,Z378⟩,⟨(R u32 Z1419 32),Z7406,(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2292,Z3763⟩,⟨⟨Z648,Z6905,Z648,Z648⟩,⟨(R u96 Z1645 96),(R Z7589 u19 19),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2481 112),Z4783⟩,⟨⟨(R Z932 u81 81),(R Z7102 u19 19),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1918,(R Z7781 u35 35),Z1918,Z1918⟩,Z2885,Z5072⟩⟩,⟨⟨⟨Z261,Z5746,Z261,Z261⟩,⟨(R Z1197 u119 119),(R (R Z7318 u59 59) u75 75),(R Z1197 u119 119),(R Z1197 u119 119)⟩,Z2164,Z3434⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z6298 u19 19),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1486,(R Z7454 u35 35),Z1486,Z1486⟩,Z2337,Z3861⟩,⟨⟨Z680,Z6949,Z680,Z680⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7612 u19 19) u52 52),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u113 Z2558 113),Z4850⟩,⟨⟨Z1023,(R Z7176 u75 75),Z1023,Z1023⟩,⟨Z1955,Z7824,Z1955,Z1955⟩,Z3031,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5230,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1083,(R Z7220 u19 19),Z1083,Z1083⟩,(R u55 Z1993 55),(R (R (R Z3130 u53 53) u57 57) u62 62)⟩,⟨⟨Z299,Z6074,Z299,Z299⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z7357 u75 75),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,Z2193,Z3595⟩,⟨⟨(R u9 Z515 9),(R Z6458 u35 35),(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1547 96),(R Z7496 u19 19),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2387 112),Z4736⟩,⟨⟨Z739,(R Z7014 u59 59),Z739,Z739⟩,⟨Z1846,(R Z7667 u52 52),Z1846,Z1846⟩,(R (R Z2757 u50 50) u53 53),Z4930⟩⟩,⟨⟨⟨Z159,Z5293,Z159,Z159⟩,⟨Z1124,(R Z7257 u35 35),Z1124,Z1124⟩,(R u48 Z2032 48),(R (R u126 Z3206 126) u128 128)⟩,⟨⟨Z343,Z6158,Z343,Z343⟩,⟨Z1349,(R (R Z7383 u52 52) u75 75),Z1349,Z1349⟩,(R u48 Z2260 48),Z3665⟩,⟨⟨Z618,(R Z6810 u19 19),Z618,Z618⟩,⟨(R u96 Z1600 96),(R (R Z7555 u52 52) u59 59),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2436 112),Z4761⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7068,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1869,(R Z7756 u52 52),Z1869,Z1869⟩,(R u55 Z2795 55),Z5022⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5537,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1145,(R Z7297 u75 75),Z1145,Z1145⟩,(R u9 Z2090 9),Z3339⟩,⟨⟨Z383,(R (R Z6242 u19 19) u75 75),Z383,Z383⟩,⟨(R u96 Z1440 96),(R (R Z7414 u19 19) u35 35),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2313,Z3816⟩,⟨⟨Z660,(R (R Z6919 u19 19) u75 75),Z660,Z660⟩,⟨(R u96 Z1650 96),(R Z7594 u19 19),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2507 113),Z4802⟩,⟨⟨(R Z983 u81 81),(R (R Z7139 u35 35) u52 52),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1923,(R Z7788 u35 35),Z1923,Z1923⟩,Z2946,Z5094⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5958,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1201,(R (R Z7324 u19 19) u75 75),Z1201,Z1201⟩,Z2168,Z3455⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z6318,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u89 Z1498 89),(R Z7460 u35 35),(R u89 Z1498 89),(R u89 Z1498 89)⟩,Z2341,Z3870⟩,⟨⟨Z703,(R Z6959 u19 19),Z703,Z703⟩,⟨Z1759,(R Z7617 u19 19),Z1759,Z1759⟩,Z2673,Z4869⟩,⟨⟨Z1028,(R (R Z7182 u52 52) u75 75),Z1028,Z1028⟩,⟨Z1959,(R (R Z7835 u52 52) u59 59),Z1959,Z1959⟩,(R (R Z3046 u115 115) u121 121),Z5160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5249,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1093 u81 81),(R (R Z7225 u19 19) u59 59),(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2010,(R u126 Z3135 126)⟩,⟨⟨Z310,Z6098,Z310,Z310⟩,⟨Z1307,(R (R Z7363 u35 35) u75 75),Z1307,Z1307⟩,Z2226,Z3616⟩,⟨⟨(R u9 Z524 9),(R Z6534 u35 35),(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1557 96),(R Z7529 u59 59),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2405 48),Z4743⟩,⟨⟨Z749,(R Z7022 u52 52),Z749,Z749⟩,⟨Z1851,(R Z7675 u52 52),Z1851,Z1851⟩,Z2770,Z4938⟩⟩,⟨⟨⟨Z174,Z5306,Z174,Z174⟩,⟨Z1130,(R Z7264 u35 35),Z1130,Z1130⟩,(R u112 Z2058 112),(R Z3234 u59 59)⟩,⟨⟨Z348,Z6178,Z348,Z348⟩,⟨Z1359,(R (R Z7390 u59 59) u75 75),Z1359,Z1359⟩,(R u112 Z2274 112),Z3675⟩,⟨⟨(R u9 Z624 9),(R (R Z6816 u19 19) u59 59),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1604 96),(R (R Z7569 u19 19) u35 35),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2471 48),Z4767⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7082 u19 19),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z7770 u35 35) u52 52),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u55 Z2807 55),Z5058⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5638,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u55 Z1164 55),(R (R Z7301 u52 52) u75 75),(R u55 Z1164 55),(R u55 Z1164 55)⟩,(R (R Z2134 u73 73) u121 121),Z3380⟩,⟨⟨Z391,(R Z6262 u75 75),Z391,Z391⟩,⟨(R u96 Z1450 96),(R Z7418 u19 19),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2326,Z3829⟩,⟨⟨(R Z667 u73 73),(R (R Z6926 u52 52) u75 75),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z7599 u19 19) u35 35) u52 52),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u113 Z2550 113),Z4806⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z7155,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1931,(R Z7803 u52 52),Z1931,Z1931⟩,(R u126 Z2984 126),Z5099⟩⟩,⟨⟨⟨Z277,Z5982,Z277,Z277⟩,⟨(R u96 Z1229 96),(R (R Z7329 u19 19) u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2172,Z3489⟩,⟨⟨Z472,(R Z6342 u59 59),Z472,Z472⟩,⟨(R u89 Z1504 89),(R Z7472 u59 59),(R u89 Z1504 89),(R u89 Z1504 89)⟩,Z2346,Z4016⟩,⟨⟨Z714,(R Z6964 u19 19),Z714,Z714⟩,⟨Z1763,(R Z7624 u19 19),Z1763,Z1763⟩,(R Z2677 u115 115),Z4876⟩,⟨⟨Z1039,(R Z7193 u35 35),Z1039,Z1039⟩,Z1966,(R (R Z3051 u115 115) u121 121),Z5183⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25244 ok25244)
