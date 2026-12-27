import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s26671 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3441023) (lf 1171593) (lf 1171593)) (node (lf 131403384971431) (lf 9298122870339612098590) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125297862) (lf 2105377) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 97866064740366) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 7822257235954015617040) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633159703) (lf 9150395803058917769260) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 765700457271476244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204713140467) (lf 8781451902290172985366) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 48932092846101) (lf 8043564126041450856472) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107757) (lf 9150548926545760272430) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 1157560355305472038) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 7748434245155675324458) (lf 3375377) (lf 3375377))) (node (node (lf 100617059377319) (lf 7527082315773431414812) (lf 100617059377319) (lf 100617059377319)) (node (lf 178126521466952) (lf 9371909859828724056118) (lf 178126521466952) (lf 178126521466952)) (node (lf 9445732885817342951584) (lf 141303754948726) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342663))) (node (node (node (lf 1188989885655154697) (lf 8043465042451602014224) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 3288702993) (lf 7379508369780556333096) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 141303619846152) (lf 7583965201) (lf 7583965201)) (node (lf 139104664330421) (lf 8781325800401094754324) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 97316510998665) (lf 9372080975723843518480) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515577) (lf 8043681230626878980140) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 891801246972297238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727731888189) (lf 1126034057328541718) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 12483543196) (lf 7600896311467144855576) (lf 12483543196) (lf 12483543196)) (node (lf 4228309039) (lf 7896044232040197341236) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1157533967831318578) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 1099009162908385330) (lf 3490077) (lf 3490077))) (node (node (lf 828759099802173604) (lf 7896107269240841109532) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12101460473106039095304) (lf 9371900854828492554298) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16846282987) (lf 945846090828759048) (lf 16846282987) (lf 16846282987)) (lf 3391829))) (node (node (node (lf 42334217707533) (lf 7895918111459421437968) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439284441139) (lf 7896107275837910876200) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970954121427) (lf 1071945231396356108) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204444672215) (lf 9076545763175022510100) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99516339658901) (lf 6641539518842936737816) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622745) (lf 7379508373079091216430) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 91270472015910) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186097745982) (lf 1071954578855804978) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1302559) (lf 7896161310237346398232) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 8043744285419708792884) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 13288128545) (lf 17114587351) (lf 17114587351)) (node (lf 3244331) (lf 16510779510) (lf 3244331) (lf 3244331))) (node (node (lf 128655344124075) (lf 7527028273677414498334) (lf 128655344124075) (lf 128655344124075)) (node (lf 119860593524939) (lf 9372081006510169096264) (lf 119860593524939) (lf 119860593524939)) (node (lf 138554572898476) (lf 8781316788803793485836) (lf 138554572898476) (lf 138554572898476)) (lf 3244399))) (node (node (node (lf 43433863667727) (lf 6715398548333900709904) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573477) (lf 6641611587432091074604) (lf 134702322573477) (lf 134702322573477)) (node (lf 990910679573217428) (lf 909815644944941070) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13872528070710259286072) (lf 1126034057194323988) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 3691241495) (lf 6420241640352802766872) (lf 3691241495) (lf 3691241495)) (node (lf 12819325099) (lf 7527172397661583638574) (lf 12819325099) (lf 12819325099)) (node (lf 14832853195) (lf 765703206922960934) (lf 14832853195) (lf 14832853195)) (node (lf 2105597) (lf 1999012) (lf 2105597) (lf 2105597))) (node (node (lf 270361) (lf 7527028272577902870556) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 9371846809433940754486) (lf 1564833) (lf 1564833)) (node (lf 663585) (lf 1157555960211685458) (lf 663585) (lf 663585)) (lf 3506491)) (node (node (lf 11879686309) (lf 7379517371482252951582) (lf 11879686309) (lf 11879686309)) (node (lf 990906280989769868) (lf 9372062995410194464846) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773485231) (lf 738671712278839310) (lf 140203773485231) (lf 140203773485231)) (lf 3408249)))) (node (node (node (node (lf 1237135) (lf 5756068777307456864272) (lf 1237135) (lf 1237135)) (node (lf 7010555477762724118670) (lf 9372080983420424912926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125265038) (lf 725157614459142152) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846348531) (lf 115458251046926) (lf 16846348531) (lf 16846348531))) (node (node (lf 26939175837705) (lf 7822320286348798918672) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015642841255) (lf 7822239236948668891180) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748119) (lf 10805739540) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067229371) (lf 111060741341206) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 84122774184073) (lf 7379508360984463310872) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107357) (lf 9371927869829187059758) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 909820594022334506) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 111062083518506) (lf 3490065) (lf 3490065))) (node (node (lf 127005875364007) (lf 9371756723147742019612) (lf 127005875364007) (lf 127005875364007)) (node (lf 179226167279687) (lf 9372062982216054931510) (lf 179226167279687) (lf 179226167279687)) (node (lf 16242262246) (lf 5460875831733246869512) (lf 16242262246) (lf 16242262246)) (lf 3195211))) (node (node (node (lf 13490069641) (lf 7379400270195359711248) (lf 13490069641) (lf 13490069641)) (node (lf 7583703057) (lf 8043591156435308150824) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 666609719321985036) (lf 14027448465) (lf 14027448465)) (node (lf 1135041812513849524) (lf 801730903557947412) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 188437) (lf 6420169582758764707864) (lf 188437) (lf 188437)) (node (lf 8120639543) (lf 7822338316140471222316) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 1157540563022135318) (lf 8120901719) (lf 8120901719)) (node (lf 16980599029) (lf 134151560003622) (lf 16980599029) (lf 16980599029))) (node (node (lf 14631256222) (lf 9371783742546483036184) (lf 14631256222) (lf 14631256222)) (node (lf 8523341871) (lf 7896107282434980642868) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 11946696754) (lf 6376087583) (lf 6376087583)) (node (lf 3440927) (lf 1098989373040967750) (lf 3440927) (lf 3440927))) (node (node (lf 828759099802157192) (lf 7896134290838605381660) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 118760746303624) (lf 9372026955618059157562) (lf 118760746303624) (lf 118760746303624)) (node (lf 16846250155) (lf 1125990075923906568) (lf 16846250155) (lf 16846250155)) (lf 3391835))) (node (node (node (lf 112710479126669) (lf 9297870661063897497616) (lf 112710479126669) (lf 112710479126669)) (node (lf 102266796671155) (lf 7822338313941447966760) (lf 102266796671155) (lf 102266796671155)) (node (lf 133055538446547) (lf 1157507577135939598) (lf 133055538446547) (lf 133055538446547)) (node (lf 140204310421687) (lf 8781451901190661357588) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 98966516727957) (lf 7600770210677578252312) (lf 98966516727957) (lf 98966516727957)) (node (lf 16711622809) (lf 7527091332868290822190) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 97867541782578) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889919) (lf 13288898630) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10551960982613844549654) (lf 9372080980121890029592) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 499761) (lf 7379535399074901999670) (lf 499761) (lf 499761)) (node (lf 17114587295) (lf 1157555959406379078) (lf 17114587295) (lf 17114587295)) (lf 3440941)) (node (node (lf 11068316686594672508940) (lf 7527046288075924013086) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1679437) (lf 9371909871923351961676) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 738672811656265740) (lf 62129856700463) (lf 62129856700463)) (lf 3342703))) (node (node (node (lf 10671497359) (lf 7822203192758487072784) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025301) (lf 7822203208151649861676) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269854716052) (lf 10805690382) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 136905775554745) (lf 891802896239738902) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10671562903) (lf 7379472332187444281368) (lf 10671562903) (lf 10671562903)) (node (lf 16845856947) (lf 9371846805035894243374) (lf 16845856947) (lf 16845856947)) (node (lf 138003676356811) (lf 891803990382395425) (lf 138003676356811) (lf 138003676356811)) (node (lf 3350935) (lf 135256306122870) (lf 3350935) (lf 3350935))) (node (node (lf 1319065) (lf 6641602571436743295004) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 8043699250522946633782) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 1157562557281550418) (lf 1827025) (lf 1827025)) (lf 3408193)) (node (node (lf 11611185293) (lf 9297978755151535980574) (lf 11611185293) (lf 11611185293)) (node (lf 61028197556239) (lf 9372026969911710318676) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372026984762366017710) (lf 738672811790483470) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3506553)))) (node (node (node (node (lf 1630359) (lf 6420151563962208682000) (lf 1630359) (lf 1630359)) (node (lf 8781505959783715618958) (lf 7822194198753371848744) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465225) (lf 765700456466169864) (lf 5436465225) (lf 5436465225)) (node (lf 16846315699) (lf 16375726094) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907356971112272592904) (lf 7896125277042280857616) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135801968418967) (lf 7379535393577343860780) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 141303619944468) (lf 118211661586583) (lf 118211661586583)) (node (lf 138004481663163) (lf 1098993767866318870) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 6789122479188201341064) (lf 9371756720948718764056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980091061) (lf 6863008549512073887796) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 11409825834) (lf 16980353243) (lf 16980353243)) (node (lf 3424537) (lf 108863597101106) (lf 3424537) (lf 3424537))) (node (node (lf 10920724719606218145800) (lf 7896026204447548293148) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14430052551) (lf 7896125300132025040954) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 7453151213295266594824) (lf 16577781959) (lf 16577781959)) (lf 3391821))) (node (node (node (lf 92919001391241) (lf 6198817656675055681552) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686383) (lf 7527091329569755938856) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 141298251169804) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511223) (lf 134151425654804) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 679959) (lf 7600761203478323494936) (lf 679959) (lf 679959)) (node (lf 3825541145) (lf 7822347323339725979692) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 1071945232067444758) (lf 5973385241) (lf 5973385241)) (node (lf 139105067049149) (lf 11409850410) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10478164998020239958028) (lf 7896107267041817853976) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325087) (lf 7822338320538517733428) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 141303620190258) (lf 8523604047) (lf 8523604047)) (node (lf 3211559) (lf 115462277578826) (lf 3211559) (lf 3211559))) (node (node (lf 163830319906859) (lf 8855401011470265925660) (lf 163830319906859) (lf 163830319906859)) (node (lf 50033081294923) (lf 8855365006862502707272) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980517069) (lf 9224317867551502254088) (lf 16980517069) (lf 16980517069)) (lf 3375457))) (node (node (node (lf 112160656195725) (lf 7822176171160722800656) (lf 112160656195725) (lf 112160656195725)) (node (lf 11363464596172608782356) (lf 7822347321140702724136) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12544200349672429731860) (lf 1157516373229092878) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 135805189939383) (lf 108861583835156) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 954862087519273109) (lf 9371657641756916432920) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11585104751533025091634) (lf 9150404811357684154414) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 67626341195859) (lf 115459727441953) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445881521099197104318) (lf 1126008769500627014) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14966579351) (lf 7526983236581629083676) (lf 14966579351) (lf 14966579351)) (node (lf 466977) (lf 8043618185729653817398) (lf 466977) (lf 466977)) (node (lf 778273) (lf 17248632906) (lf 778273) (lf 778273)) (lf 3391797)) (node (node (lf 11879686315) (lf 7527055295275178770462) (lf 11879686315) (lf 11879686315)) (node (lf 12249052440094493458444) (lf 9372081008709192351820) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140203907735787) (lf 945846091097194508) (lf 140203907735787) (lf 140203907735787)) (lf 3457393))) (node (node (node (lf 113810124972175) (lf 7379508356586416799760) (lf 113810124972175) (lf 113810124972175)) (node (lf 6936804533563976614036) (lf 6862999537914772619308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 141303619895310) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153058410315055288) (lf 1107975678353915926) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14429659287) (lf 7895981166252251250712) (lf 14429659287) (lf 14429659287)) (node (lf 4094124085) (lf 7896134300734210031662) (lf 4094124085) (lf 4094124085)) (node (lf 14698569931) (lf 1157536166049300518) (lf 14698569931) (lf 14698569931)) (node (lf 3514795) (lf 97867675353126) (lf 3514795) (lf 3514795))) (node (node (lf 11544101029) (lf 7895981168451274506268) (lf 11544101029) (lf 11544101029)) (node (lf 2105529) (lf 9298086854736732602422) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 2105588) (lf 1810641) (lf 1810641)) (lf 3522881)) (node (node (lf 25841409253391) (lf 7600977379558972555294) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300615) (lf 9372026971011221946454) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372022478413690945710) (lf 945846091231412238) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3391869)))) (node (node (node (node (lf 22541666230281) (lf 7526956208386795044880) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719401) (lf 7527055300772736909352) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 1157540562082611208) (lf 7583965261) (lf 7583965261)) (node (lf 134706483601589) (lf 6124994653782087483412) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724190736521) (lf 7896161305839299887120) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 7527172396562072010796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 1157516373765963798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372081034554964132026) (lf 135249997512726) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12550660253) (lf 7896026202248525037592) (lf 12550660253) (lf 12550660253)) (node (lf 4228341815) (lf 9371765743541136310324) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 141303620124714) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 9076743938051301589042) (lf 3375389) (lf 3375389))) (node (node (lf 92919941079177) (lf 7822257242551085383708) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575865450695) (lf 8855364999165921312826) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1958123) (lf 738672811387830280) (lf 1958123) (lf 1958123)) (lf 3490127))) (node (node (node (lf 900812294652559497) (lf 6862900443329807499280) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879653521) (lf 7379535391378320605224) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 891801246301208588) (lf 1728595) (lf 1728595)) (node (lf 140204444672243) (lf 6567788569145960087572) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 29139004497941) (lf 9371648634557661675544) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639145) (lf 9371900847131911159852) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 1157560354231730198) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513900345000124) (lf 1125993376337838122) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832345237) (lf 7822338305145354944536) (lf 14832345237) (lf 14832345237)) (node (lf 17114325175) (lf 7822347327737772490804) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 909835987185123398) (lf 14967070927) (lf 14967070927)) (node (lf 3424553) (lf 130855977467986) (lf 3424553) (lf 3424553))) (node (node (lf 102266259734699) (lf 9372026939125384740892) (lf 102266259734699) (lf 102266259734699)) (node (lf 181425459003467) (lf 9298122893429356281928) (lf 181425459003467) (lf 181425459003467)) (node (lf 138554573144268) (lf 738671712144621580) (lf 138554573144268) (lf 138554573144268)) (lf 3490145))) (node (node (node (lf 1171471) (lf 7527046280379342618640) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 8043744278822639026216) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470319253) (lf 1157522970298957838) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150697582724241866934) (lf 16375775252) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838675991) (lf 7527028270378879615000) (lf 5838675991) (lf 5838675991)) (node (lf 12685107371) (lf 7822257252446690033710) (lf 12685107371) (lf 12685107371)) (node (lf 12765696389844770185298) (lf 2105508) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1056893) (lf 1071972171041849426) (lf 1056893) (lf 1056893))) (node (node (lf 8191210140627843072142) (lf 8855148809891132719132) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788214909369626001440) (lf 7822320307239519846454) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761889) (lf 1107996569813041226) (lf 761889) (lf 761889)) (lf 3506487)) (node (node (lf 103915460059277) (lf 9297942726354516951070) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 9298122896727891165262) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735759) (lf 93467883945996) (lf 140203907735759) (lf 140203907735759)) (lf 3252619))) (node (node (node (lf 113811198828687) (lf 7527091316375616405520) (lf 113811198828687) (lf 113811198828687)) (node (lf 1499191) (lf 7822230229749414133804) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 725162013311025172) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979451) (lf 91269531746326) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118209782210711) (lf 7527055291976643887128) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 9371873826633658515502) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 1071947981584711718) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 115459861659686) (lf 3326221) (lf 3326221))) (node (node (lf 30239724216359) (lf 7895990175650529263644) (lf 30239724216359) (lf 30239724216359)) (node (lf 9445588753034933305504) (lf 9371900852629469298742) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 141303620681838) (lf 2105561) (lf 2105561)) (lf 3211591)) (node (node (lf 91277957943850287122137102) (lf 9371873817837565493278) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 9372063002007264231514) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323012656) (lf 1107975677817045006) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3506557))))) (node (node (node (node (node (lf 1237129) (lf 3473791) (lf 1237129) (lf 1237129)) (node (lf 131404458746027) (lf 9371909846634584522782) (lf 131404458746027) (lf 131404458746027)) (node (lf 8191291231262545068174) (lf 17248976929) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 1098976175143141390) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361898509) (lf 7896044212248988041232) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855638) (lf 9371756731943835041836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 909815645347594260) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204713140443) (lf 1098976175680012310) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 84628054252200188107210772) (lf 8855220865286147522584) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 9298122879135705120814) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1157562554328760358) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 97867943788586) (lf 3408145) (lf 3408145))) (node (node (lf 12282306727) (lf 7822230220953321111580) (lf 12282306727) (lf 12282306727)) (node (lf 1630279) (lf 9298140897932261146678) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 141304023384186) (lf 1925351) (lf 1925351)) (lf 3408201))) (node (node (node (lf 1188989886728896521) (lf 9371630615761105649680) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7583703085) (lf 7527082322370501181480) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 1157560353292206088) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863572) (lf 1098960782382776340) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7674638256168252850316) (lf 5829873772398985314328) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655861) (lf 9150485875051465343020) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 1157533965952270358) (lf 1777753) (lf 1777753)) (node (lf 1711438235534573660) (lf 891803996690890790) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 14631026844) (lf 7822257240352062128152) (lf 14631026844) (lf 14631026844)) (node (lf 4228309023) (lf 7527172400960118521908) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 909824992068845618) (lf 6376087639) (lf 6376087639)) (node (lf 3522845) (lf 9076870038840868192306) (lf 3522845) (lf 3522845))) (node (node (lf 792726454291169416) (lf 9371846795140289593372) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 118761216090310) (lf 8043744288718243676218) (lf 118761216090310) (lf 118761216090310)) (node (lf 16040943819) (lf 11006967816) (lf 16040943819) (lf 16040943819)) (lf 3359063))) (node (node (node (lf 42334217805837) (lf 8043492064049366286352) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816619602099) (lf 8043681228427855724584) (lf 102816619602099) (lf 102816619602099)) (node (lf 119861130461395) (lf 141303619878924) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204444672183) (lf 93468420816916) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117108525703317) (lf 6862900447727854010392) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622837) (lf 7527082325669036064814) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 93469495533610) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711701987074490430) (lf 134152365310002) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 34636696838159) (lf 9371900836136794882072) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 9371909858729212428340) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 13288874054) (lf 14967038111) (lf 14967038111)) (node (lf 3309867) (lf 16779214970) (lf 3309867) (lf 3309867))) (node (node (lf 1417261) (lf 7895963155152276619294) (lf 1417261) (lf 1417261)) (node (lf 128656686547147) (lf 9371873843126332932172) (lf 128656686547147) (lf 128656686547147)) (node (lf 1957999) (lf 1098959682334261260) (lf 1957999) (lf 1957999)) (lf 3260783))) (node (node (node (lf 1215997190170869775) (lf 7379481334988652527632) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 134702322573461) (lf 7379481350381815316524) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 1157536164438687758) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872528070710259286072) (lf 747687708163620886) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5838725143) (lf 6641602569237720039448) (lf 5838725143) (lf 5838725143)) (node (lf 16845889723) (lf 7600959373956556062766) (lf 16845889723) (lf 16845889723)) (node (lf 16846135515) (lf 1157518573862993958) (lf 16846135515) (lf 16846135515)) (node (lf 2105593) (lf 16510124150) (lf 2105593) (lf 2105593))) (node (node (lf 270353) (lf 7822176177757792567324) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 7600977392753112088630) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 134154512121889) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522875)) (node (node (lf 11879686285) (lf 7527091324072197799966) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 9372081009808703979598) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 81373390077966) (lf 140203773452495) (lf 140203773452495)) (lf 3424633)))) (node (node (node (node (lf 1368207) (lf 5829855753602429288464) (lf 1368207) (lf 1368207)) (node (lf 8781505959783715651750) (lf 6641602578033813061672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092016033906830) (lf 1157503178686709768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 8781596013080202592270) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 7896107262643771342864) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802505322675) (lf 7896026213243641315372) (lf 135802505322675) (lf 135802505322675)) (node (lf 122609976631495) (lf 17248190484) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067032763) (lf 1098989369819742230) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 119307280507029) (lf 7527082313574408159256) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980091067) (lf 9298239972726016966702) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 945849391041364010) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 115460130095146) (lf 3522833) (lf 3522833))) (node (node (lf 15503581351) (lf 7379517370382741323804) (lf 15503581351) (lf 15503581351)) (node (lf 179226167328839) (lf 9372080996614564446262) (lf 179226167328839) (lf 179226167328839)) (node (lf 16577847527) (lf 738668413341253640) (lf 16577847527) (lf 16577847527)) (lf 3244363))) (node (node (node (lf 11342651529) (lf 7600761199080276983824) (lf 11342651529) (lf 11342651529)) (node (lf 11879702701) (lf 9371756729744811786280) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 1157506477490077708) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982617780) (lf 945846091634065428) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 417813) (lf 6641530511643681980440) (lf 417813) (lf 417813)) (node (lf 3825639465) (lf 7896125292435443646508) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 10066599958) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245757) (lf 1107976778805067814) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1286173) (lf 7527172385566955733016) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 8043681235024925491252) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 17248436274) (lf 6376054863) (lf 6376054863)) (node (lf 3473695) (lf 115462009143366) (lf 3473695) (lf 3473695))) (node (node (lf 1400875) (lf 9298086840443081441308) (lf 1400875) (lf 1400875)) (node (lf 972891882211819656) (lf 9372062984415078187066) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15772246187) (lf 6567788562548890320904) (lf 15772246187) (lf 15772246187)) (lf 3490139))) (node (node (node (lf 112711552868493) (lf 6420223621556246741008) (lf 112711552868493) (lf 112711552868493)) (node (lf 133053122248883) (lf 7896125290236420390952) (lf 133053122248883) (lf 133053122248883)) (node (lf 1744981) (lf 90169483206670) (lf 1744981) (lf 1744981)) (node (lf 140204310323415) (lf 1098976175545794580) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 116558702772373) (lf 8855148807692109463576) (lf 116558702772373) (lf 116558702772373)) (node (lf 1531963) (lf 7600878309163263246382) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 108862657576993) (lf 16711884953) (lf 16711884953)) (node (lf 140204578824383) (lf 1071965573972082758) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10551960982613844549646) (lf 6198817663272125448220) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 499745) (lf 7527109351664846848054) (lf 499745) (lf 499745)) (node (lf 778333) (lf 141303620354118) (lf 778333) (lf 778333)) (lf 3457325)) (node (node (lf 1351112876781576204) (lf 7822194193255813709854) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 6241755211) (lf 9371927886321861476428) (lf 6241755211) (lf 6241755211)) (node (lf 69826438094895) (lf 6567716507153875517452) (lf 69826438094895) (lf 69826438094895)) (lf 3375473))) (node (node (node (lf 11745239183) (lf 7895990169053459496976) (lf 11745239183) (lf 11745239183)) (node (lf 103915996881045) (lf 7895990184446622285868) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 17248141326) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284696) (lf 945846091768283158) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 100615985504407) (lf 7527046284777389129752) (lf 100615985504407) (lf 100615985504407)) (node (lf 16845856939) (lf 7822338317239982850094) (lf 16845856939) (lf 16845856939)) (node (lf 14967070923) (lf 891803996489564198) (lf 14967070923) (lf 14967070923)) (node (lf 3416479) (lf 137455329378426) (lf 3416479) (lf 3416479))) (node (node (lf 1319057) (lf 7379472334386467536924) (lf 1319057) (lf 1319057)) (node (lf 2105533) (lf 9371864823832450269238) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 15973228654) (lf 2105567) (lf 2105567)) (lf 3440961)) (node (node (lf 12684992653) (lf 7600959365160463040542) (lf 12684992653) (lf 12684992653)) (node (lf 61028197523471) (lf 9372081013107238862932) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855513644349823500462) (lf 82472901722126) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3187075)))) (node (node (node (node (lf 1630375) (lf 6641512492847125954576) (lf 1630375) (lf 1630375)) (node (lf 8781505959233624260750) (lf 7895981175048344272936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965263) (lf 891801246032773128) (lf 7583965263) (lf 7583965263)) (node (lf 16309182643) (lf 137448483930126) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072140) (lf 9371864802941729341456) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135801968320663) (lf 7527109346167288709164) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 1107974028952256532) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372081034555501134042) (lf 9076743922658138800150) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 7969822190145161576596) (lf 7379517368183718068248) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12684992669) (lf 7379517383576880857140) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 17248370730) (lf 14832853149) (lf 14832853149)) (node (lf 3473689) (lf 111062620389426) (lf 3473689) (lf 3473689))) (node (node (lf 1333096279248805896) (lf 9297978754052024352796) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 127008023109831) (lf 9371864826031473524794) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 81372987424776) (lf 16577781927) (lf 16577781927)) (lf 3457357))) (node (node (node (lf 110511187435657) (lf 6346391609265000529936) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686313) (lf 7822239234749645635624) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 747686058225090572) (lf 14027399313) (lf 14027399313)) (node (lf 66528440148023) (lf 1107975678219698196) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 679987) (lf 7822122132363240767512) (lf 679987) (lf 679987)) (node (lf 8120639529) (lf 8043708252224643252268) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 1157555956185153558) (lf 8120901705) (lf 8120901705)) (node (lf 16980549853) (lf 1071950180809293866) (lf 16980549853) (lf 16980549853))) (node (node (lf 85837127663781805736230924) (lf 8043681219631762702360) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325179) (lf 7896125296833490157620) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 1157560356110778418) (lf 6375989279) (lf 6375989279)) (node (lf 3227943) (lf 16376217674) (lf 3227943) (lf 3227943))) (node (node (lf 163831125213227) (lf 9298122869240100470812) (lf 163831125213227) (lf 163831125213227)) (node (lf 1486237360290627659) (lf 9371873840927309676616) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16980517037) (lf 5460875833932270125068) (lf 16980517037) (lf 16980517037)) (lf 3408225))) (node (node (node (lf 112161729937549) (lf 6420241635954756255760) (lf 112161729937549) (lf 112161729937549)) (node (lf 1387141674337476628) (lf 7896161319033439420456) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 134704738771155) (lf 765700456868823054) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372063017957968363734) (lf 111060607123476) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1237015) (lf 6641584554839210524696) (lf 1237015) (lf 1237015)) (node (lf 11585104751533025091626) (lf 9297978763947629002798) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 67626341195851) (lf 115459728089170) (lf 67626341195851) (lf 67626341195851)) (node (lf 9445881518900173848766) (lf 13557334090) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12819095695) (lf 7600770212876601507868) (lf 12819095695) (lf 12819095695)) (node (lf 1056825) (lf 9297996782744185028662) (lf 1056825) (lf 1056825)) (node (lf 761945) (lf 1071967772794011722) (lf 761945) (lf 761945)) (lf 3424565)) (node (node (lf 103915460059301) (lf 7600842271570151194654) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432139) (lf 9371900865823608832078) (lf 14027432139) (lf 14027432139)) (node (lf 140203907735783) (lf 11007000588) (lf 140203907735783) (lf 140203907735783)) (lf 3482023))) (node (node (node (lf 113811198713999) (lf 7527082309176361648144) (lf 113811198713999) (lf 113811198713999)) (node (lf 9002857885867424759972) (lf 7379508371979579588652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641470487) (lf 1107974028549603342) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058410180837560) (lf 1125990076863430678) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 118209782161559) (lf 8043555118842196099096) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124077) (lf 8043708253324154880046) (lf 4094124077) (lf 4094124077)) (node (lf 16846119123) (lf 945847192018108454) (lf 16846119123) (lf 16846119123)) (node (lf 3547567) (lf 8781451911086266007590) (lf 3547567) (lf 3547567))) (node (node (lf 12080971941) (lf 8043555121041219354652) (lf 12080971941) (lf 12080971941)) (node (lf 1450145) (lf 9371873831031705026614) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 16510099574) (lf 2105565) (lf 2105565)) (lf 3547567)) (node (node (lf 61026049810471) (lf 7896125284738862252062) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300559) (lf 9372062999808240975958) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 11007016974) (lf 1974385) (lf 1974385)) (lf 3416479)))) (node (node (node (node (lf 40133852274697) (lf 7600743184681767469072) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719377) (lf 7822203205952626606120) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 10805641224) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028053) (lf 6567716511551922028564) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 97316511015053) (lf 9371900831738748370960) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076626847213796245654) (lf 7600959372857044434988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 765700457405693974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298289549712696230074) (lf 137449020801046) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698143901) (lf 8043600154838469885976) (lf 14698143901) (lf 14698143901)) (node (lf 4228341807) (lf 7379535397975390371892) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 1107978977626996778) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 130853829984306) (lf 3391773) (lf 3391773))) (node (node (lf 97318121808009) (lf 7896044218846057807900) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 9298086856935755857978) (lf 1646665) (lf 1646665)) (node (lf 2056427) (lf 747687707224096776) (lf 2056427) (lf 2056427)) (lf 3539279))) (node (node (node (lf 1155085) (lf 7379409277394614468624) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 7527172394363048755240) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 909815644810723340) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775538391) (lf 7748380189865518874644) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 46731190542357) (lf 6198817661073102192664) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 8043744281021662281772) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 1125988427595989014) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 891810593760657458) (lf 2089087) (lf 2089087))) (node (node (lf 12684861581) (lf 7896125281440327368728) (lf 12684861581) (lf 12684861581)) (node (lf 12819226783) (lf 7896161325630509187124) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 1157536168196784198) (lf 17114587355) (lf 17114587355)) (node (lf 3457321) (lf 16376283218) (lf 3457321) (lf 3457321))) (node (node (lf 1053944579064430763) (lf 9372062967922403770396) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 181425459019851) (lf 9371909869724328706120) (lf 181425459019851) (lf 181425459019851)) (node (lf 138554573144236) (lf 7453151215494289850380) (lf 138554573144236) (lf 138554573144236)) (lf 3514795))) (node (node (node (lf 25840603766799) (lf 7600833256674315042832) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915996995749) (lf 9372026945722454507560) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771093) (lf 891790796242821134) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372063017957162926262) (lf 135249863294996) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 30238650343447) (lf 7822176175558769311768) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845873339) (lf 8043618181331607306286) (lf 16845873339) (lf 16845873339)) (node (lf 12765696389844770185290) (lf 130852890460193) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1056889) (lf 134154512793682) (lf 1056889) (lf 1056889))) (node (node (lf 1318945) (lf 9297870667660967264284) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 7896107283534492270646) (lf 1564861) (lf 1564861)) (node (lf 729169) (lf 1157560357721391178) (lf 729169) (lf 729169)) (lf 3359035)) (node (node (lf 12684992683) (lf 9371729702649489375262) (lf 12684992683) (lf 12684992683)) (node (lf 13758980237) (lf 9371909873022863589454) (lf 13758980237) (lf 13758980237)) (node (lf 140203907735727) (lf 97865930522636) (lf 140203907735727) (lf 140203907735727)) (lf 3277175))) (node (node (node (lf 927837191354318991) (lf 7822239221555506102288) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 30239992635415) (lf 7896017206044386557996) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 90170759217172) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727731871803) (lf 93468555034646) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14429905047) (lf 7600842268271616311320) (lf 14429905047) (lf 14429905047)) (node (lf 4094074909) (lf 8043735274921919152174) (lf 4094074909) (lf 4094074909)) (node (lf 6241869909) (lf 1157555957258895398) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 9076743931454231822374) (lf 3211535) (lf 3211535))) (node (node (lf 161631296618535) (lf 9297942725255005323292) (lf 161631296618535) (lf 161631296618535)) (node (lf 5704884297) (lf 8043744286519220420662) (lf 5704884297) (lf 5704884297)) (node (lf 1777825) (lf 1157560360137310318) (lf 1777825) (lf 1777825)) (lf 3227975)) (node (node (lf 97318524510375) (lf 7896161313535881281566) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439694991) (lf 9372063014101892137072) (lf 122609439694991) (lf 122609439694991)) (node (lf 1657395039200477232) (lf 1125990076326559758) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3359103))))) (node (node (node (node (node (lf 1368201) (lf 3506559) (lf 1368201) (lf 1368201)) (node (lf 131403384971407) (lf 9372026940224896368670) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781587041621250719886) (lf 725156514947497992) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16443662547) (lf 111060204470286) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854089) (lf 7527172381168909221904) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 7379517379178834346028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 945844442366623764) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140411) (lf 9076599807470062682134) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 84628054252200188107210760) (lf 9371729699350954491928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107381) (lf 9371909855430677545006) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 891806195512819754) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 8781451913285289263146) (lf 3440913) (lf 3440913))) (node (node (lf 15503532199) (lf 7896017197248293535772) (lf 15503532199) (lf 15503532199)) (node (lf 47834058006599) (lf 9298239977124063477814) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 1157562559697469558) (lf 1990887) (lf 1990887)) (lf 3424585))) (node (node (node (lf 10268844169) (lf 5829873768000938803216) (lf 10268844169) (lf 10268844169)) (node (lf 3288670225) (lf 7822230227550390878248) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 725157614727577612) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982863540) (lf 9076473705580984451092) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7674638256168252850312) (lf 6198808653873847435288) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655849) (lf 9371846803936382615596) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 909815645481811990) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025499227422780) (lf 11141414950) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 119859250970780) (lf 7896044216647034552344) (lf 119859250970780) (lf 119859250970780)) (node (lf 8523341879) (lf 7600959377255090946100) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 945853789087875122) (lf 6376087631) (lf 6376087631)) (node (lf 3359007) (lf 1108019660698075186) (lf 3359007) (lf 3359007))) (node (node (lf 828755251310133384) (lf 7896125283639350624284) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 972891882211819656) (lf 9298122885732774887482) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040943787) (lf 134151425556488) (lf 16040943787) (lf 16040943787)) (lf 3424599))) (node (node (node (lf 1207006484530167821) (lf 8855148803294062952464) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 133602945179827) (lf 9371846801737359360040) (lf 133602945179827) (lf 133602945179827)) (node (lf 133055269994707) (lf 725160913396727822) (lf 133055269994707) (lf 133055269994707)) (node (lf 136905775440087) (lf 7748434233061047418900) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 117110136316053) (lf 7379409281792660979736) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416524441) (lf 7822230230848925761582) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 141298654019626) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889967) (lf 1107983375874834482) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 52228882882575) (lf 9372026936926361485336) (lf 52228882882575) (lf 52228882882575)) (node (lf 516145) (lf 9371927873127721943092) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 17248600134) (lf 17114587343) (lf 17114587343)) (lf 3326251)) (node (node (lf 11068316686594672508940) (lf 6641602572536254922782) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 128657491853515) (lf 7896161338824648720460) (lf 128657491853515) (lf 128657491853515)) (node (lf 69826572574799) (lf 9076464693983683182604) (lf 69826572574799) (lf 69826572574799)) (lf 3285391))) (node (node (node (lf 1216014783430656015) (lf 7527055287578597376016) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 101716973625493) (lf 7527055302971760164908) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098997070630109332) (lf 945844441963970574) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1693423836756377656) (lf 765702106673135638) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 5838921751) (lf 6715389545532692463640) (lf 5838921751) (lf 5838921751)) (node (lf 12550824107) (lf 7822320302841473335342) (lf 12550824107) (lf 12550824107)) (node (lf 122610245066955) (lf 801732003941990438) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105585) (lf 16778559610) (lf 2105585) (lf 2105585))) (node (node (lf 1319071) (lf 7895963154052764991516) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 7822338321638029361206) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 141303620452434) (lf 1827037) (lf 1827037)) (lf 3350935)) (node (node (lf 103915460010125) (lf 7600878300367170224158) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197556295) (lf 9298122900026426048596) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773255855) (lf 8781316789903305113614) (lf 140203773255855) (lf 140203773255855)) (lf 3449251)))) (node (node (node (node (lf 1630351) (lf 6198790635077291409424) (lf 1630351) (lf 1630351)) (node (lf 8781442908838841073806) (lf 7379472340983537303592) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 90170759118856) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 9076743918260092289038) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398537) (lf 9371846788543219826704) (lf 44533509398537) (lf 44533509398537)) (node (lf 100617327796375) (lf 8043600165833586163756) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 1071945231933227028) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578660539) (lf 115458787917846) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 101715094446217) (lf 7822230218754297856024) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 9372026949020989390894) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 1157540564364312618) (lf 14832853205) (lf 14832853205)) (node (lf 3375385) (lf 16375955498) (lf 3375385) (lf 3375385))) (node (node (lf 1035927981531660455) (lf 7527091322972686172188) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 13893181639) (lf 7896107285733515526202) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 5534689829625983565832) (lf 16040911047) (lf 16040911047)) (lf 3293515))) (node (node (node (lf 13490135177) (lf 7822122127965194256400) (lf 13490135177) (lf 13490135177)) (node (lf 11879702697) (lf 6863008542915004121128) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 1157507577001721868) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 11007066132) (lf 2023543) (lf 2023543))) (node (node (lf 679957) (lf 7379400274593406222360) (lf 679957) (lf 679957)) (node (lf 3825639449) (lf 8043699245025388494892) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 10805755926) (lf 5973385289) (lf 5973385289)) (node (lf 16980599005) (lf 1125991177314582566) (lf 16980599005) (lf 16980599005))) (node (node (lf 10478020867438799912972) (lf 7600959361861928157208) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12819325111) (lf 9371846808334429126708) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 1071954578654478386) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 9224317901636362715206) (lf 3490079) (lf 3490079))) (node (node (lf 32438747504683) (lf 7896161312436369653788) (lf 32438747504683) (lf 32438747504683)) (node (lf 118761216090248) (lf 7822338331533634011208) (lf 118761216090248) (lf 118761216090248)) (node (lf 16980517099) (lf 7748434226463977652232) (lf 16980517099) (lf 16980517099)) (lf 3539291))) (node (node (node (lf 112711552966797) (lf 7379454313390888255504) (lf 112711552966797) (lf 112711552966797)) (node (lf 133053390684339) (lf 8043699242826365239336) (lf 133053390684339) (lf 133053390684339)) (node (lf 5704933397) (lf 90170759168014) (lf 5704933397) (lf 5704933397)) (node (lf 140204310323383) (lf 9076599806370551054356) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 116560313385109) (lf 9150296712871999160344) (lf 116560313385109) (lf 116560313385109)) (node (lf 67623924949035) (lf 7822239238048180518958) (lf 67623924949035) (lf 67623924949035)) (node (lf 9150562459341049888920) (lf 108862658322502) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445881521099734106334) (lf 134153707487302) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 86441664369572614550765582) (lf 6346391615862070296604) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1056829) (lf 7822257256844736544822) (lf 1056829) (lf 1056829)) (node (lf 778329) (lf 1157560357452955718) (lf 778329) (lf 778329)) (lf 3506477)) (node (node (lf 97318390292645) (lf 6715398556030482104350) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996941) (lf 9372026965513663807564) (lf 5167996941) (lf 5167996941)) (node (lf 1648379043718479918) (lf 1098960781845905420) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3408241))) (node (node (node (lf 13892722831) (lf 8855220860888101011472) (lf 13892722831) (lf 13892722831)) (node (lf 134702859460773) (lf 9371729710346070769708) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254355) (lf 1071945231530573838) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153058410315284664) (lf 11007082518) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 118208171548823) (lf 7600833261072361553944) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227824150620029098) (lf 9371864819434403758126) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16846151899) (lf 1157533967026012198) (lf 16846151899) (lf 16846151899)) (node (lf 3449251) (lf 1126035157779693686) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 7527046286976412385308) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515697) (lf 7896134305132256542774) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 17248927854) (lf 1826977) (lf 1826977)) (lf 3473729)) (node (node (lf 6936768500368374268044) (lf 7896107270340352737310) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465414) (lf 9298140915524447191126) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9372026984762365821102) (lf 747687707626749966) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3219847)))) (node (node (node (node (lf 891803995751956616) (lf 6862873421732043227152) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 1450033) (lf 6715398561528040243240) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 1157533965012746248) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028083) (lf 1126034056791670798) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849072136) (lf 7896134284241535614992) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7010591510958326464662) (lf 7600896322462261133356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 90170759233558) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372081034555501134010) (lf 9224317875248083648534) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 7969822190145161576584) (lf 7527091320773662916632) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091053) (lf 7527091336166825705524) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 1071950180607967274) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 115460666966066) (lf 3490073) (lf 3490073))) (node (node (lf 97318121824421) (lf 9371765730346996776988) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503843527) (lf 7896134307331279798330) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 9076464691784659927048) (lf 15503777959) (lf 15503777959)) (lf 3359055))) (node (node (node (lf 110512261177481) (lf 6420178585559972954128) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686289) (lf 7896026211044618059816) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 765700456734605324) (lf 16174948497) (lf 16174948497)) (node (lf 69826975031351) (lf 1125990076729212948) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1220629) (lf 7895909108658213191704) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 7896161321232462676012) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 141303619960854) (lf 5973286937) (lf 5973286937)) (node (lf 16980549821) (lf 134151828439082) (lf 16980549821) (lf 16980549821))) (node (node (lf 10537312397) (lf 9371846792941266337816) (lf 10537312397) (lf 10537312397)) (node (lf 12819292335) (lf 8043699249423435006004) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 1157562555134066738) (lf 8523603999) (lf 8523603999)) (node (lf 3309863) (lf 135253487173706) (lf 3309863) (lf 3309863))) (node (node (lf 163831125229611) (lf 9371909845535072895004) (lf 163831125229611) (lf 163831125229611)) (node (lf 1486237360290627659) (lf 7896161336625625464904) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16174915757) (lf 1098956383799328780) (lf 16174915757) (lf 16174915757)) (lf 3440993))) (node (node (node (lf 112161730035853) (lf 6641602564839673528336) (lf 112161730035853) (lf 112161730035853)) (node (lf 101716973740197) (lf 8043735271623384268840) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 1157518572252381198) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372063017957968363702) (lf 115458653700116) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 2080579607) (lf 6715371531134182948888) (lf 2080579607) (lf 2080579607)) (node (lf 12685107379) (lf 9371765740242601426990) (lf 12685107379) (lf 12685107379)) (node (lf 67626072694859) (lf 1343521) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105473) (lf 134153975922762) (lf 2105473) (lf 2105473))) (node (node (lf 14966579343) (lf 7822131141761518780444) (lf 14966579343) (lf 14966579343)) (node (lf 401441) (lf 9371783759039157452854) (lf 401441) (lf 401441)) (node (lf 761937) (lf 1157555959674814538) (lf 761937) (lf 761937)) (lf 3359031)) (node (node (lf 95119232770189) (lf 7895990176750040891422) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 8855401038958056620110) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192058063) (lf 134151425589260) (lf 132507192058063) (lf 132507192058063)) (lf 3506545))) (node (node (node (lf 11745353871) (lf 7822230214356251344912) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759956) (lf 7527082324569524437036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003847) (lf 1157560353694859278) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 6567788570245471715350) (lf 2056315) (lf 2056315))) (node (node (lf 12282224791) (lf 9371720692151699734552) (lf 12282224791) (lf 12282224791)) (node (lf 4094124061) (lf 9150512897748741242926) (lf 4094124061) (lf 4094124061)) (node (lf 16846119115) (lf 1157540564095877158) (lf 16846119115) (lf 16846119115)) (node (lf 3383707) (lf 108862791794726) (lf 3383707) (lf 3383707))) (node (node (lf 12081004709) (lf 7600842270470639566876) (lf 12081004709) (lf 12081004709)) (node (lf 2105521) (lf 7896161326730020814902) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 17248993398) (lf 1810593) (lf 1810593)) (lf 3178821)) (node (node (lf 61026049810447) (lf 7896134291938117009438) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609439695047) (lf 9372081014206750490710) (lf 122609439695047) (lf 122609439695047)) (node (lf 1657395039200723024) (lf 1071946880798015502) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3441021)))) (node (node (node (node (lf 40134926016521) (lf 7822104113566684741648) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703087) (lf 9371729708147047514152) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 17248092168) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028021) (lf 7453160227091591118868) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114908697059469) (lf 9372026932528314974224) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651826838) (lf 7822320301741961707564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 801729254424723478) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372076526007534436538) (lf 1099009161029337110) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 14698373277) (lf 9371765728147973521432) (lf 14698373277) (lf 14698373277)) (node (lf 4228341791) (lf 7527109350565335220276) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 1157560355573907498) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 16376021042) (lf 3440925) (lf 3440925))) (node (node (lf 101716168319113) (lf 7527172387765978988572) (lf 101716168319113) (lf 101716168319113)) (node (lf 5973286983) (lf 9371873833230728282170) (lf 5973286983) (lf 5973286983)) (node (lf 1925323) (lf 765702105733611528) (lf 1925323) (lf 1925323)) (lf 3277139))) (node (node (node (lf 24740957921293) (lf 7526983229984559317008) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686353) (lf 7600959370658021179432) (lf 16174686353) (lf 16174686353)) (node (lf 1522266157846528083) (lf 945844441829752844) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775538359) (lf 91269397528596) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 46732801155093) (lf 6346391613663047041048) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622839) (lf 9371909854331165917228) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 91270471270433) (lf 16711885015) (lf 16711885015)) (node (lf 69827243729007) (lf 945853789289201714) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 14832345229) (lf 9371864807339775852568) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 8043735278220454035508) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 945864784204152902) (lf 14967070879) (lf 14967070879)) (node (lf 3522857) (lf 9224480037820018114642) (lf 3522857) (lf 3522857))) (node (node (lf 128654538801323) (lf 9372080982320913285148) (lf 128654538801323) (lf 128654538801323)) (node (lf 120410416455883) (lf 9372026963314640552008) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957100478636) (lf 7748299120674179547148) (lf 131957100478636) (lf 131957100478636)) (lf 3539297))) (node (node (node (lf 43432789811215) (lf 7822194185559232315408) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859460787) (lf 9372062974519473537064) (lf 134702859460787) (lf 134702859460787)) (node (lf 134705007206549) (lf 891801246435426318) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372058511608756486326) (lf 137448886583316) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47830836387863) (lf 7895963151853741735960) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325107) (lf 9297996778346138517550) (lf 12819325107) (lf 12819325107)) (node (lf 121510733439179) (lf 130852890878062) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 1108000968060878930) (lf 1056881) (lf 1056881))) (node (node (lf 270367) (lf 9371657643955939688476) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 8043681236124437119030) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 14093533217) (lf 1056857) (lf 1056857)) (lf 3391803)) (node (node (lf 11611234445) (lf 7527082316872943042590) (lf 11611234445) (lf 11611234445)) (node (lf 14027432077) (lf 9298140911126400680014) (lf 14027432077) (lf 14027432077)) (node (lf 132507191861423) (lf 9076599801972504543244) (lf 132507191861423) (lf 132507191861423)) (lf 3309943))) (node (node (node (lf 1187857) (lf 9297978747454954586128) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 8043591158634331406380) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 747686058761961492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827243499579) (lf 7748434234160559046678) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 963870386419859607) (lf 7822203197156533583896) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107765) (lf 9371900848231422787630) (lf 8389107765) (lf 8389107765)) (node (lf 6241869901) (lf 141303620091942) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 16375922726) (lf 3244303) (lf 3244303))) (node (node (lf 161631833489447) (lf 6715425576528734748700) (lf 161631833489447) (lf 161631833489447)) (node (lf 630857) (lf 8855401025763917086774) (lf 630857) (lf 630857)) (node (lf 2105553) (lf 1157562559160598638) (lf 2105553) (lf 2105553)) (lf 3260743)) (node (node (lf 131403519221931) (lf 9298113863140357341214) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405532717199) (lf 9372081028500401651824) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194289) (lf 91268994875406) (lf 16175194289) (lf 16175194289)) (lf 3383707))))) (node (node (node (node (node (lf 1630345) (lf 3539327) (lf 1630345) (lf 1630345)) (node (lf 131403384938639) (lf 9372062969021915398174) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 1157502079175065608) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662515) (lf 1098989369282871310) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898505) (lf 7600959357463881646096) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802102669491) (lf 7527091331768779194412) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 945837294265974804) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067229403) (lf 9224173760060007530518) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 84628054252200188107194376) (lf 6862999526919656341528) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107373) (lf 8855419035764380090414) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 1157533967294447658) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 1098976177022189610) (lf 3457297) (lf 3457297))) (node (node (lf 12282355879) (lf 8043591149838238384156) (lf 12282355879) (lf 12282355879)) (node (lf 179225630408775) (lf 9372026953419035902006) (lf 179225630408775) (lf 179225630408775)) (node (lf 1990891) (lf 76974940848136) (lf 1990891) (lf 1990891)) (lf 3457353))) (node (node (node (lf 11342585993) (lf 6420169578360718196752) (lf 11342585993) (lf 11342585993)) (node (lf 7583703081) (lf 7896017203845363302440) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 725160913262510092) (lf 16174948559) (lf 16174948559)) (node (lf 1117027414004367540) (lf 747687708029403156) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7674638256168252833928) (lf 6346382606463792283672) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655833) (lf 7600977387255553949740) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 945844442500841494) (lf 5973401673) (lf 5973401673)) (node (lf 1711438235534327868) (lf 1071947981786038310) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 14631256220) (lf 8855274908481676066840) (lf 14631256220) (lf 14631256220)) (node (lf 4228243487) (lf 7822320306140008218676) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 1157540564901183538) (lf 8523604059) (lf 8523604059)) (node (lf 3408159) (lf 1126034059207589938) (lf 3408159) (lf 3408159))) (node (node (lf 828759099802173576) (lf 9371864809538799108124) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114362699792520) (lf 9371909862027747311674) (lf 114362699792520) (lf 114362699792520)) (node (lf 16846250187) (lf 1107975677414391816) (lf 16846250187) (lf 16846250187)) (lf 3359067))) (node (node (node (lf 95118293082253) (lf 9150296708473952649232) (lf 95118293082253) (lf 95118293082253)) (node (lf 133603213615283) (lf 7600977385056530694184) (lf 133603213615283) (lf 133603213615283)) (node (lf 133055538430163) (lf 725162012908371982) (lf 133055538430163) (lf 133055538430163)) (node (lf 136905775440055) (lf 97866467393556) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 117110136348821) (lf 7526983234382605828120) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622825) (lf 7379517380278345973806) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 97867541135393) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889951) (lf 1125997774384349234) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10551960966121102950414) (lf 9372062965723380514840) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 516129) (lf 9372026952319524274228) (lf 516129) (lf 516129)) (node (lf 14966972575) (lf 1071965573770756166) (lf 14966972575) (lf 14966972575)) (lf 3391789)) (node (node (lf 1351112876781576234) (lf 7379472335485979164702) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 128657491869899) (lf 9371900864724097204300) (lf 128657491869899) (lf 128657491869899)) (node (lf 69826572574767) (lf 9224038646573628030988) (lf 69826572574767) (lf 69826572574767)) (lf 3309935))) (node (node (node (lf 1216014783430770703) (lf 7600842263873569800208) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 134702591025317) (lf 7600842279266732589100) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364884) (lf 1157540562485264398) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775554777) (lf 801730903692165142) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 47832447049751) (lf 6862963498122637312024) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001260109995) (lf 8855337970971087274030) (lf 138001260109995) (lf 138001260109995)) (node (lf 14967070931) (lf 1157522971909570598) (lf 14967070931) (lf 14967070931)) (node (lf 3219847) (lf 134156391841902) (lf 3219847) (lf 3219847))) (node (node (lf 1319069) (lf 8043537106642709839900) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 7896125297933001785398) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 1157560358258262098) (lf 1827033) (lf 1827033)) (lf 3375425)) (node (node (lf 12684992677) (lf 7822239229252087496734) (lf 12684992677) (lf 12684992677)) (node (lf 43435743043599) (lf 9371909876321398472788) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372026984762366017742) (lf 1098959682468478990) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3473785)))) (node (node (node (node (lf 1368215) (lf 6346364587667236257808) (lf 1368215) (lf 1368215)) (node (lf 8781505959783715651726) (lf 7527046293573482151976) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465229) (lf 747686057956655112) (lf 5436465229) (lf 5436465229)) (node (lf 16846315731) (lf 9224317870850037137422) (lf 16846315731) (lf 16846315731))) (node (node (lf 82208726765350394861289480) (lf 7600977371862391160848) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135801968418983) (lf 9371765739143089799212) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 134150350970900) (lf 135804116164807) (lf 135804116164807)) (node (lf 138005018534075) (lf 8781596017478249103382) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 119307280490633) (lf 7896017195049270280216) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 9372062977818008420398) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 11408850977) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 7748524321546269409330) (lf 3408153) (lf 3408153))) (node (node (lf 1384489) (lf 7822239228152575868956) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 9371846811632964010042) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 738671711876186120) (lf 16040911015) (lf 16040911015)) (lf 3342667))) (node (node (node (lf 13490266249) (lf 7895909104260166680592) (lf 13490266249) (lf 13490266249)) (node (lf 11879702673) (lf 7379517376979811090472) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 90170759151628) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 1071946881200668692) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 417815) (lf 7526974227183351070744) (lf 417815) (lf 417815)) (node (lf 8120639541) (lf 9371864818334892130348) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 17248206870) (lf 8120901717) (lf 8120901717)) (node (lf 16980598973) (lf 891806195714146346) (lf 16980598973) (lf 16980598973))) (node (node (lf 10478164998020239958036) (lf 7822320290746845429784) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12819325103) (lf 7600977391653600460852) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 1157555958064201778) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 16376184902) (lf 3522847) (lf 3522847))) (node (node (lf 1342104577880981547) (lf 9371900838335818137628) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1663051) (lf 9371864833728054919240) (lf 1663051) (lf 1663051)) (node (lf 15772262573) (lf 97865662087176) (lf 15772262573) (lf 15772262573)) (lf 3318163))) (node (node (node (lf 94568470151309) (lf 7527028265980833103888) (lf 94568470151309) (lf 94568470151309)) (node (lf 133053390700723) (lf 9371864816135868874792) (lf 133053390700723) (lf 133053390700723)) (node (lf 6241820693) (lf 747686058359308302) (lf 6241820693) (lf 6241820693)) (node (lf 140204310192311) (lf 9224173758960495902740) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 116560313417877) (lf 9297870665461944008728) (lf 116560313417877) (lf 116560313417877)) (node (lf 11584834534455804051498) (lf 7896026214343152943150) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1794139) (lf 111061681578058) (lf 1794139) (lf 1794139)) (node (lf 9445881521099733975230) (lf 1107994370991112262) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10671546511) (lf 6715326497336932417564) (lf 10671546511) (lf 10671546511)) (node (lf 466993) (lf 7896044233139708969014) (lf 466993) (lf 466993)) (node (lf 1056863) (lf 13557309514) (lf 1056863) (lf 1056863)) (lf 3359023)) (node (node (lf 97318390292621) (lf 7379481342685233922078) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448781) (lf 9372062994310682837068) (lf 5436448781) (lf 5436448781)) (node (lf 1648386740299874350) (lf 801730903021076492) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3441009))) (node (node (node (lf 96217938927759) (lf 9371729694952907980816) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322458773) (lf 6715425585324827770924) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587159) (lf 1157555955648282638) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812229816) (lf 1071946881334886422) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12282175639) (lf 7822194189957278826520) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 7822347324439237607470) (lf 1548349) (lf 1548349)) (node (lf 138003407855819) (lf 909818394999078950) (lf 138003407855819) (lf 138003407855819)) (node (lf 3482023) (lf 7305712385186817523750) (lf 3482023) (lf 3482023))) (node (node (lf 98967590600869) (lf 7822194192156302082076) (lf 98967590600869) (lf 98967590600869)) (node (lf 1515681) (lf 9150512902146787754038) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 1999009) (lf 1810649) (lf 1810649)) (lf 3506497)) (node (node (lf 1433647) (lf 9298059819944828796958) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 9371927891819419615318) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762097385646) (lf 801730903155294222) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3244411)))) (node (node (node (node (lf 1122313) (lf 7379382255796850196496) (lf 1122313) (lf 1122313)) (node (lf 3288719405) (lf 7379481348182792060968) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 909815644542287880) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 738672812193136660) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849055752) (lf 9371873810140984098832) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651925158) (lf 7822257251347178405932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 747686058896179222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372081034555501002938) (lf 16375791638) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 7969822190145161560200) (lf 7822239225953552613400) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16980091037) (lf 7822239241346715402292) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 1157555957527330858) (lf 16980353237) (lf 16980353237)) (node (lf 3522841) (lf 1098993769745367090) (lf 3522841) (lf 3522841))) (node (node (lf 101716168335525) (lf 7379535384781250838556) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503909063) (lf 8043708259921224646714) (lf 15503909063) (lf 15503909063)) (node (lf 1108016365720617126) (lf 9224038644374604775432) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457359))) (node (node (node (lf 110512261243017) (lf 6641539514444890226704) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686381) (lf 9371765736944066543656) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 801729253753634828) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1684415537855774774) (lf 6272640663966070390804) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1946361877) (lf 8855139800492854706200) (lf 1946361877) (lf 1946361877)) (node (lf 12416639157) (lf 8043735273822407524396) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 1107974029086474262) (lf 8120901657) (lf 8120901657)) (node (lf 16980353213) (lf 1107978977828323370) (lf 16980353213) (lf 16980353213))) (node (node (lf 12684861589) (lf 7600977376260437671960) (lf 12684861589) (lf 12684861589)) (node (lf 12819292319) (lf 9371864822732938641460) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 909835981346619425) (lf 14967070935) (lf 14967070935)) (node (lf 3326247) (lf 137452510462026) (lf 3326247) (lf 3326247))) (node (node (lf 102816082665643) (lf 9371927859933582409756) (lf 102816082665643) (lf 102816082665643)) (node (lf 181424653697099) (lf 9371900862525073948744) (lf 181424653697099) (lf 181424653697099)) (node (lf 16980222125) (lf 5534689831825006821388) (lf 16980222125) (lf 16980222125)) (lf 3473761))) (node (node (node (lf 918828892453732493) (lf 7379472327789397770256) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101716973740181) (lf 9371900844932887904296) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330785941) (lf 801729253887852558) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372063017957968232630) (lf 130851816718356) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 3691192343) (lf 7379454317788934766616) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393267) (lf 7600896323561772761134) (lf 138001394393267) (lf 138001394393267)) (node (lf 12765570287955625001034) (lf 1343649) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1056895) (lf 14094205010) (lf 1056895) (lf 1056895))) (node (node (lf 14966841503) (lf 7895918118056491204636) (lf 14966841503) (lf 14966841503)) (node (lf 1056817) (lf 7527172402059630149686) (lf 1056817) (lf 1056817)) (node (lf 1056861) (lf 141303620386890) (lf 1056861) (lf 1056861)) (lf 3424567)) (node (node (lf 11611234469) (lf 8855220868584682405918) (lf 11611234469) (lf 11611234469)) (node (lf 14832738507) (lf 9150548944137946316878) (lf 14832738507) (lf 14832738507)) (node (lf 132507192058031) (lf 91268860657676) (lf 132507192058031) (lf 132507192058031)) (lf 3539313))) (node (node (node (lf 13892837519) (lf 7379517363785671557136) (lf 13892837519) (lf 13892837519)) (node (lf 9002857885867424645268) (lf 7600869300864496861228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 1157562552718147598) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979483) (lf 7748380190965030502422) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14429708439) (lf 7379481339386699038744) (lf 14429708439) (lf 14429708439)) (node (lf 8389107771) (lf 9298086850338686091310) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675210) (lf 17248337958) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 111061815083046) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 7822203199355556839452) (lf 1368103) (lf 1368103)) (node (lf 2105505) (lf 9298113876334496874550) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 17249026170) (lf 1777873) (lf 1777873)) (lf 3162439)) (node (node (lf 61026049777679) (lf 9298086841542593069086) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717255) (lf 9372026973210245202010) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323012656) (lf 134151425605646) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3473789)))) (node (node (node (node (lf 40134926082057) (lf 7895891089861657165840) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703017) (lf 6715425583125804515368) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 1071945231127920648) (lf 5436416017) (lf 5436416017)) (node (lf 136905641074869) (lf 82473304375316) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 97316511015049) (lf 9372062961325334003728) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653868811560468630) (lf 7896107278036934131756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 1157522970835828758) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 1108019658819026966) (lf 2072701) (lf 2072701))) (node (node (lf 14698373279) (lf 7379535382582227583000) (lf 14698373279) (lf 14698373279)) (node (lf 8523341883) (lf 7822257255745224917044) (lf 8523341883) (lf 8523341883)) (node (lf 16980353181) (lf 891810593559330866) (lf 16980353181) (lf 16980353181)) (node (lf 3473693) (lf 137450899849266) (lf 3473693) (lf 3473693))) (node (node (lf 6789194545579406164104) (lf 7822320292945868685340) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4899528713) (lf 7896161328929044070458) (lf 4899528713) (lf 4899528713)) (node (lf 1925291) (lf 801730902752641032) (lf 1925291) (lf 1925291)) (lf 3293523))) (node (node (node (lf 42333143965709) (lf 7822131135164449013776) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 7822320299542938452008) (lf 1466419) (lf 1466419)) (node (lf 120410953392339) (lf 17248124940) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672231) (lf 8781397857995132813332) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 46732801187861) (lf 6420178589958019465240) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622761) (lf 9372026947921477763116) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 91270472278054) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634616894) (lf 11946721330) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8117414157133615890572) (lf 7822347312344609701912) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325151) (lf 9371900851529957670964) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 1157540566243360838) (lf 14967038159) (lf 14967038159)) (node (lf 3195179) (lf 16376512622) (lf 3195179) (lf 3195179))) (node (node (lf 128655344107691) (lf 6715371534432717832222) (lf 128655344107691) (lf 128655344107691)) (node (lf 129207314800843) (lf 9372062992111659581512) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554170245292) (lf 81373255860236) (lf 138554170245292) (lf 138554170245292)) (lf 3211631))) (node (node (node (lf 43433863553039) (lf 7895981161854204739600) (lf 43433863553039) (lf 43433863553039)) (node (lf 99517816152213) (lf 9372080988917983051816) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269854716114) (lf 1157533965415399438) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1693423836756623448) (lf 1108019658684809236) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 47832447000599) (lf 9371702677753190219800) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001528610995) (lf 9371783754641110941742) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853203) (lf 17248977060) (lf 14832853203) (lf 14832853203)) (node (lf 2105599) (lf 15973253230) (lf 2105599) (lf 2105599))) (node (node (lf 270365) (lf 6641584557038233780252) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 9298059833138968330294) (lf 1564849) (lf 1564849)) (node (lf 729121) (lf 17248698450) (lf 729121) (lf 729121)) (lf 3473723)) (node (node (lf 97318390243469) (lf 7822230222052832739358) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738445) (lf 9372026966613175435342) (lf 14832738445) (lf 14832738445)) (node (lf 140203773485263) (lf 108861046964236) (lf 140203773485263) (lf 140203773485263)) (lf 3375481))) (node (node (node (lf 9346855575561) (lf 9371765723749927010320) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258007) (lf 8855247897879028072492) (lf 65424633258007) (lf 65424633258007)) (node (lf 103366625961301253300994070) (lf 1157516373631746068) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1702428837122097210) (lf 97866601611286) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 13745439023113) (lf 7895990173451506008088) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 8855401021365870575662) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 1107976778603741222) (lf 6241869853) (lf 6241869853)) (node (lf 3293455) (lf 137450094542886) (lf 3293455) (lf 3293455))) (node (node (lf 161631833538599) (lf 7379508363183486566428) (lf 161631833538599) (lf 161631833538599)) (node (lf 696397) (lf 9298122883533751631926) (lf 696397) (lf 696397)) (node (lf 1712289) (lf 135256305745953) (lf 1712289) (lf 1712289)) (lf 3293511)) (node (node (lf 96218744414351) (lf 8855401012569777553438) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532684431) (lf 9372081032898448162936) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731607728) (lf 7748434229762512535566) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p26671 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xddc1b8850b06061a9c2f787f1069e0acc15a86eb146e24743e681170bf600dc20e8b608bdf0c0c28586650d4e1f84283c7f30fe1088e37286e1016e16e42dd86df0dc62e245c38b8b0daa15cc1bb836b0a0e28dc15982270bde02d45aa86650fc21f8c37586ed0fe21f3c2fd855508421a9c43f83030096088a5aac5ef016a1b7c3718b890afa15e41bb8371095212cc25b8b8116c22474089849107451c5e2be837706ea2d522f7c6d50dc21b7c5c586e3171210e42838a3705661c5c2f74b558096029a38bc4af0a0619942288fe50fc117be36f8b79191611646b845078dca1b8405b85bb0dc635c4302862502da336220cc6f30e2d088e09f8994816f02dc283859f0b3a16641b886df0afa15e41bb83751ada2dcc000811703520eb460e8c91123902de05b85070b36167c1118f7316a902de2f785070b3a161c36f86e30dca2e1c3708b8b0daa15f42b9837706d604fc4ca850b06061a9c3f886eb0f9a02dc3118fff0b822dac0b68419146e2a3e11385fa8bdf141c2c386e30dc2189454780b68a0f1b7c3718b890dc22e2c36a80b519be17bc58c817505fa0abc2d7825316d61d4c28386ed0fea1a9a2f7ccdf1b06166c2cf86df06d60d8c2f74b558dbe0d8c1b582ed16aa40ae6958d13059a35da6c1c5870dc61b84137862499bf1b8c370902b1b06161c3128cdea05716742cf86e50dc215f42b9837506d607b41f085c09b0716742cc859f0b0e1b8c370857906e2360c3118d7916e6000409a80cb205300247db4d838dbe0314063891d0dbe1b8c5c484b7056a02d40b086e1171626542858303025e1c6c375870f020e005c36f857d0af20dd41b883ad035232465b0801f146d2a3e111859b0b3e1b7c1b5836303d205d42f7c25f05da2d546c18d19059a34c2111c03b0dbe1b945c386e117161b542bc857319be07a454782230602072c3a584690dde2de43fb85030d4d17b62f785830bd92dce36f86e5170e15f42b5837506c6170c107840715aa17245b940b799221b7c1b5857306ee04fc4ca9025016e2472813c613049d40962bc837706e2044c0018116a03b183c80e50238c220ba41274f738c0e3dca810c6e50dc216642dc501f8b16179a3f5c2e902411bde3f586f6a03b1b8436f84f30d253e2639b8f890711406e1ba8363001e002410450198dca1b842cf85b8a02f1b7c2a28580833f08cc0b6819ea02b12a436d82a9064218cc809c3590cc63fac3b5501188560e927f4cfe902653fe62b586df1ff1403e306824ea013158c80486bea01b1714805c5631f4640263fd87b0830308b40c081a6a00f059c184832d06f13fb619a8feca00b017c02e88bea007180c2c450018ad615b41bc4fff8a2a0f827fec3bd08052326464805b11f53fee3b4835893d727ac02f805d139d27ae4f5805b15c53f6e7ed83589ff3100c20485a30bd1195e32b85850cb53fde14a829d1feb18341264fed9fda0934306818305393fce3fd87189fe312a47f44fef8de61ef27f6c18105293fae37687e29fd3158c38d87f30f65285651b832914293f167e2812c9fcf1da4551c7f30e8d11be54f8aa30db611ba128c31904a13f963f987a08f731bc43dc85629fc70a8c31a8fe186b23e8c7edc7670ff71ff43fd425185e20a8c12083591fb609423a8c7f30ea13f7e0d3801307553f7612983591fb71d443f987689fb3131c3384fd78b3616fa618c2df051218441274c2f986230bc1bc4fd582d23edc2bc83789fa705b40d44fd18266094c38e8fcf8fca1d4a7e6c6090b113f2e1868272822305a40884fc988560eb27e3c59b0b113f1639083590de21dba63fcc7d18fe0de2670cce119c60de27e1c2651f83065c0b94fbd81923ef40674fbf858a3ef62628fb69f77097c0644f71876e3dc40d94fb982d2132408a4fb782d2045237dc6fb0fda1e227dac6fd0ef53ece7a887889f6316342c44fa186063e827d7c0670e661bf63ec86fc8d8716ac1e344738dae14b4361446f88e611bc2b14fad8b161622373c7790dce1e241db4fab8d8a162c32e4fa78b523e9a7d4c7fd0eb53e9e17381c09f4b1b5c29886c29f471b5c3614fa18db2142c1ac81330ed23e7e3f9871a9b871b742fc83590fa21f4c3b647ef8fb21fba6dccdc31b72098c6ea4dc384c2097c6e14f9d8c1a16223d1c7fd0f451e563e587fd0f293e6e7b883b89f3306c47bbcf770e7d3e5e13781749f2b162c32c4c5583e607dc62a4f938afa0ddc1ba804b01453df63058f7c9f0b3e141c3477f8f5e1dfa7c8c3bb1ee206d23a2c1f103691ba637487449f1f3d9c1c34f8d8dd21cda7c5c73707163e2637487809f0f1fb437d4f858efe1ebc39a478b8fb21e2a7c0c6e50dc23e027c1c6251ae11e763e2879c9f03075c2dd4f7f83ee05fa7bec6e30dbe0dc41b186530caa124c14a4f7b84f632e27bcc6e30dc211643114f779ea205ea587c635161d3dd63198be09ee71b8c37082610c493dc63a18f6f8f5e1e327b6c3e51ed70eec7b4c38b1ecf3d743c447758fd61dd27b2c6e30dbe123c3294f63838606c27b0c17f1ebf3d4c0da4f5d8fda1de23a0c7d90e813d6e329829109313d662c38f57892211227aac17f1ea71cfc7a8c7ed0e613d3e1f2838a84031b9436f82010bd13d360f9817e9e97344c0f98d6c9e931b8c37086df0cae090c3124f479ac207cc67a4f45816602bc67a82931951) (q (ReplayFast.packedGroup 6 0x4d44dc4a079a9632d437286df0af215ac6b28499137711dc5f84947856a198408387e90e2b1eec38a489f9e9633da3e8cced1a0e07cc6a44091812235c2103c6e50dbe163c10385e88f4335146a883e51ad9024664880910dbe15e42be83a5176e116481a86ef9a5617be0598d5e88df34c467e837106c611bc65a409181220014001837106c635c46578cf7206a34ac237c2951711024622580911ae21b9437186e10c46161c2dd40918afa0dd41bb8091014a15e41d287d1095e112c36f86d506e211bc7db80ef016e0aa437780c11a8a30742f7839f13451bbe37186e10c5635c2237c0cd033f15e42be83a50dbe40bc0cf8c91111a2e04522419f86ea0dc47e940918fa2355c22580b50dbe15f42bc857306ee0dd41b8836b06c60164004800100160e947ea80cb019a02441f080a70b3a11440cf8c91111a291460e8019205d114637286e10b7502461ba836306d60dc47ea85790afa0e9436f803b009a012481781a719be3244446842102c612bc37286df056a11440488093003608a45de445182c6140c37186d50af215ac38187050e0e1bac37686ef0f421fc438887b708a21a9c083810308720c0400d849908dd1f466ab850308961b8c36f8c031376251c25880cb019a04d482086e30dbe1b542be857306ee0dd41f0859d14ba1f4405183c717c2227c08d811d140e2eac299805d063a158c0a58bf3a08a1ec23e8c6df0dc61b945fd86d50afa15ac1bb8363077a2fe4825889f045210242e185f70fa21bbc3db85630a4614a45f98a0701ee056252ec6e50dc20dc4000800b14ba067c2dd504b8afa0ddc1ba904aa0831b7c37186e517f615f41bb8375082610848208be1113e0f6c825c06d0145411e2b18bbf8e221f943da49bb98061b8c36f8d570a0602d482389bb06062efa824c6ef0e0d2efe37186df13761b945fd86d50afa15e41ba837106d60d8c8288a0720920e947ea8bbf01e212b420e8bf30a5e3fa401d904aa0931b7c3719051140e15f42b5800120922f8420183bd024541462bc856b06ee0dc41b180e91f6e413e0008158a09715f42b983e10dc61b7c0a0904b02460ef45f0504d8de61eb2825c6e30dbe15f42bc837706ea0dc41b5836320920e940538fd5177e227c078800900ba2fcc1c28c5ea0931b7c37180250002227c3fcc05d18d51bc635387f90de21c840975047a06235c2601c6e30dbe057c0b089bb128e40c460150458ffa1c92821c02d01d23eda820c6df0dc61b945fd857d0ad6104c2108be1113e01b42014d578f9a1b8437282270b7240842ce857d0ad6100436f85791a9635e46ab837b07ca0e8c5d9503f820e1fdc09950378dc61b7c81b503d84fe02da81dc6e30dbe164432a50398dc61b7c1b88363052a0a5c3008591206f125432950358dc61b8430382630c4940ce053889ca0631b8c37080c3018218aa817c57d0af20eb436f8c91126940b637086df0afa15e41d68bc100363072815c6e10dbe15f42bc8fe5874a32445e04fd18c662fc21cec6e30dc21b7c5ff863317e9051637086df0ad60d8c1bb815914121b8c5ff86d50afa15e41d18c6b1a8a32bc5e08145073a158c3328feb0f69360e13780c9005605ca3e6cd830f993dee00e8c1c9b0709bc66c4c91983a0e7c6a24a5d8dc615e42be83a50dbe2efc4a38c9114b9337e37286df128a296c5de8c91803e30725e8c2ed02412f3e6998f7b1a012f360038bc38afa15e41d14b8984f602da385c6f30e152e1e00182949703006460e4b738dc61b842bc85730c4a18ac302846096ab057c7e8475184a61d4438742018b4a080251bc57d0af20dd41b8802f1fbd265600981a691270bac34a487f84fa02da113c6df0dca1b841ba836b06c617041138d710b7240642cd81ed1ee60bb48158b928f9b1b9437186e10c4a161c2dc422780761b8437285c1044e005c0ee86df179a1b542be856b06ea0d8c2dc90210b3a1f344d380471126058c1148421012e0004384820f080e1bc45768bc30faa17242fb47f78e361fcc38742278dc21b942e081e90dc61b7c1ba83710352293c6b885b90b0e089c31247cd8dbe1b845e886d502be142c18186a70ff21bc43908130844f1b8437285c10dc61b7c5e78bd1179a1b5415982270f9a011c4d3850b060617bc353855b0fee17ec3f1c6ef0fa11f3637186df179e1b945e6822705661b542bc837706e2224c02884210bf61f3c37687e30cca12bc25b8bc7127a031c08b47878fa61e1a39ec00d093d1c5e3c287e50f9d088e379873c816f02dc36f86e317121b945c386e117161b542bc85730ad616ec2dc8223146e154c2ad84a9095e12dc5c08b79123a117c23080c3018a265431283030c021a9c24d87f102121bac38b87cd10fe08a42fd4a3796aa02d436f86e317121b945c386e117161b542be837706ea2dcc4ca815f0a160c0c2f786a7069e0acc15a87f10ff228dc48e86eb0de21f3439085fb02661074210803b16c221fc01b80a696e72d5405a86e50dc202dc2dc85bb0dbe1b8c5c48b870daa2dcc33287e10fc61fa437586ed0de21fc43e78715192224740b08107002e1c5c43f8229084217ea648c6e10dbe2e2c36a80c301822de458c850305fb0bf43534b73856a0abc48e80c116312d5637286e1016e16e42dd86df0ae60ddc1b58b55132a013409f4b558dbe1b8c5c486e5170e1b845c586d50af2) (ReplayFast.packedGroup 6 0x251433081128e0b12bc0af82b501761bd608387f7025d198636f86e30dca2fec1238be9095e1b845fe82f70606142c0af812b0daa02d409780cb0e3600ac3758a5b0fc20acc33242478dca1b7c1238bf709e21b845fe83030a16057c36a85790ae611841a1c0b50de10bde37286df010a091c5fb84f105ee0d0c37286df06ea0d8c1b58371010a034c7ea89450afa0ddc01780a7113a006451b8a5a86871b7c372857d06ea0ddc01780a7113a02140698579180e308c01f9011044d0bde36f86e506ea0d8c1b5837101a63f544a2857d06ee00bc053889d0af215ac5de8cdf003603bc60c849913763052123c08501a61b7c372856b06ee0d8c12385250a522f7c3308a04848f133c0958127099e0214069812b0dca1b7c2bc856b06ee0dc41b183430e0a048c0ac86f502260bdc4a280b9168e090c12380b701be2fc439d86e30dbe15e42b585830caa1cf237ac4cf0256048c1d780850dc21b7c3728bfd0606142c0af80b5025e1c6437a87a709ae10e439d85830b0e15ac069836306ee056437286e30dbe15e4828800d0016251424c865317c11cee2b5808501a60d8c1bb812b0246056403b83c68e0b0214069812b0ad60ddc1b5836305da1b0c091866180ee056217bc08501a600bc37286df0af20ddc1b8811318560bdc4a2434586e20d8c14a859305310d0e26783af010a034c37086df0dca2ff4181850b02be15e42b5837706e20d8c33a82e90b4e136c34987a70c12183c37a829909361c6405b8bf1025e037c05a811312890bde36f86e30dca2fec15a84b70dc22ff4181850b02be00bc36a857d06ee0dd4097871b0dd61c3c3d981070ac6005c0459032810b1b8436f86e517fa0c0c28586d5010a1bac3f886a6855f057c05a812e828f0abc129408782be04ba042c6df0dca057c01786e317f615f42bc837706ea1c3c0428945096e0ad40828017014e227400d83ad1779021636f86e5010a2d1c3f086e317f61b842bc837706e20d8c0438113018a32d45f48263095e051c15480b705321804311414786ee0dc42bc8113196a0d8c36f86e30dca2fec36a86610c5a0a6405b82f70c0a3de2043c7e1005e1b7c37186e517f61b542be837706ea03c45f884a9010e2274053803114b60acc61f87470cc5021e36f86e30dca2fec0788bf109521ecc39386e117fa142c0af802f0daa051c1a182a9016e40940758109140a14bc2b1814d010e020c60341478fc21b7c37286e317f603c45f884a90f661c9c3708bfd0a16057c01786d5204a04243308633016e03ac502852f0ac61d1c0a38087180d02163b487270e1e1b8436f86e517fa0c0c0af802f0dc62fec36a857d06ee0dd41578705128a1cec2a684a909662fc45de875b01da03cc50280b706460d640a68059014622741a280848eb70dd41b8836b06c600b47ea43458dca1b7c2bc8371068a08940408a5b029a00dc50280ed1f6d021636f86e50dc62fec39d84b3177a12a45f8854d0e1e1c144a282af0ed21c9c3708bfd0606057c01786d5185a03b40798a05016e0c8c1ac814d044a021452d8037180d1d1e3d987270dc21b7c3728bfd0a16057c01786e317f61b542be837706ea18cc05b80eb140a14bc2b1814700b2020c051889c8e771b7c37186e517f60abc36a87e10cc91c465f88633016d1c16157815f096e02e4081438d8fa61cea180c161207d0bde36f86e30dca2fec2bc856b1972126c7e842cf86b204143b581c58fca1c420a1c4610c55023e3b58358811b3f9c1ac402f8dbe1b94017808d128a2fe436f86e30dca2fec15a84b70daa15f42b5837706ea0dc41b180a50006001c0028159140a32bc6358cf717c2036c0a1862d016e198c14a87df0dea1d6c04782091a2607c4586408f847e1b8436f86e517fa06ac1728ba905ee0b3a017c6df0dca2274047838d005e2ef420f856b00020d8c1bb800302b228140028007002e02344a2837506e206840e28209161a016c1808c51189231545f0858b18dd0c0637286df071a00141ba83630002227400b808f005e2ef420f8371034207141048b0d000e1c1444f41c58dbe1b94046894502c200ec3708bfd0356075455f83010442071404b87470fe61c0a382c6e50dbe15f47fc85ec871b023c36f86e501de0e346488bbc871b28dc04740ef86ea0dc44ca408f8dbe1b9444e808d128a058401d8a5b003208945e18cdf19fa1bb43828097011e105402c8bdf071a03ba67ec0190dbe1b8c3728bfb056a12dc0b0857d0af21c4408280d30756308e37286df0ad60ddc1b1838d001a2f7c605815900ba28125e1c08d000e2f0c01c4c1d887e090c0944c0382c2041c04b8c018e221f943824bf9801a0004005857d0af20dd41b881a70756337a5f0c6e50dbe15e42b5837106c6127c14e8bf101be02da52ec135019503be36f86e50afa0dd41bb80a5113a15e420f83a51779023601d86e10dbe1b945fe86e317f61b542be837706ea29748129051000603bc0788009171202d450280b70cae2fc405289b902ba0aa419184a90a5e18cc44e850b06063e847f4808d18452eae0fa8cfa8eab1ff43aa4b89a04a40c45c44a5d86ea0dc41b5836314ba3f525c4c6df0dc61b945fd80ef01e202dc32b8bf10c66360252ec03b0dca1b7c3708bfd0dc62fec2bc837706e2044c05a802b20a200940008a5b140a22741598c01195e31ac11281431f42))) (q (q (ReplayFast.packedGroup 6 0x2f6c2e38bd48e8f2afc63546338e8e18cc318862f159d18ce36f86e30e8e02dc3198b04957f19ec00685968f7f1fb43df4a8f86e20d8c14b8085016d297e6bd81f31a01275e7c5817e8cf719ec0f788a10b16163c6bb89d7036a1cfc3f6873103de35d467b8a5b82fe0a040048cae946f2fb433c8bee93af0b2c4eb49958b0a0dc41b189948cf7354437286df0bda0f8c4508d770cf6160c37286e10b7216ec1e481c31ee1281637080b716a219dc5a9467b85962812077c67d0cf603ba503c1c30b7528162c7858b0b061b9437085b90b760f240e18f7113af0b342c2837106c6265469549bb8cf22f724dcc6e10dbe2e5c5ce86771735265612780090539252636f80ef161219ec56f486d8b8a21b402e89d6928f3e6c0d949458b961724017488f90ca223c030883c9143160c2be856b0ff21634201489d95c62ecc2e38bb0910f27ac44347f98dca1b7c1ba83630bda179c2c782088fe3057c05d82b1020d088600d8221007a300a3e6c6170b111dae36e8a8e8ed315ec2b7830f027d1d6e11a80a28ea714ec369474795a22c3c580473d9ea606ba39dc10d019904560158114875310d411e80a4874f0e9c2bb83a88e5f108c7fe47258856143c2c045f98dba17e2390c16901da056238dc433014517de10e85f68e23188428b86b88e13059c09f470786f209540f647018c1a1122181c3030d491bd607982bb089d1bce25d853f084a1602378c5990be11bb62b18bf3029904be0af82f5025d1bae0a484d9209a1cba36ac4ab01ba040a330c163007e1424099462b8c0a1164223446f8ac62efc081444f897e044a1cecd6d03e633da1a2cf8902f90d062c8860b1ec90bde05d85050601067e278849681df03bc6b841458f761c2207fc2290842024a077c0ef06ee1b8436f86e317fe00bc2b5837106c640944a48161056a067c0038005000600040ac8a0905ee2f0420e8c8b195e037406d8b73028a03fc5fa8b8b089e0a5460e8bea85ef2f340cf41a9995e11dc6af419f8dbe1b84077902512921b8436f83770afa15e41ba83ad205a2f044508c91001a029207fc6e10dbe15e42b9846117d6322c2268d5e81df03bc37086df06ee15f41ba8f9701fe003400380a5073a228207fc19f01de1b7c7cb81a90dc615e42b590351ef203fc24c8657068a194a0cfc0ef0dc21b7c7cb83770afa0dd400480030022067a0d4c6e10dbe0ddc2be83750c0a181c30081a901fe0024001819f814a067a07fc56b0af206a424b86e10dbe0dc41b180fe83531b8436f83770ad60d8c33040ef8dc61b8436f83770ad60d8c1a0903501de18ac311826f0c0a180433086e10dbe15e42b5837106c6125c0d480ff85ee0a645048b8b20a203fa0d4c6e10dbe0ddc2be83750012000c051819f83522282077c341206a1f3437086df0dc60ddc2be837508b216bc23786250b1203144a486d501de002400180a3033d03be37186e10dbe15e42b58499068a2e2c32b80ee8dab1b8436f80130022164481c839701de2e2a237c459206a1b8436f83770ad60d8c300846f0cc3004400682f702b22822237c60108b240d437086df0afa15e42378a0905ee000c7f2446f86ee15ac1b1902b0006413a1a0c46f005e1b7c37087cd009622842108229009a26f401d80b50cc24144504812306820ef45f146618f9a00bc36f86e1009622842108229007602d43718bff12920ad425b8c03002e40b2237c6df0dc21f3402588a103d211ba1a0c16300ba14cc04987010e0e1ff43e987250e3e052c1a0812c88df1b8436f83770afa15ac1b1839d0352000c000840302b22f8c3fc8a0883531b8436f857d0af20dd41b881a90756297c7bd8bc0873b1b8436f83770af20dd41b880130022001c0d0811514be2e044a442f78dc21b7c3718bff0af215ac1b8836309360a645fa80b70c66039c65c40ef8dc21b7c1ce80ef17e9091e28583030de1089e3dd8720828f18042c440ff873a2fd44a480ef81be32e2048c6f30e5d021667b8d7504fa34aa017c091000e1b7c37186e517f60dac017857306ee02144dc813f016a03bc818894502c2024400b86d5096e251c31685790ad60dc41b1800500060a7424f871081df024401783770dbe1b942be856b06ea0d8c0008005000e000c0518c7108de281c0ac889d140a017402d8bdf161a082420182e509e204a2048c02f012203fc6214091805e1b7c372808513720dac2b98377027e1b845fe903101221b7c37289450afa0dd41bb802f014e2274077801114b6337c00c8c2281ff1b7c372857d06ea0ddc01780a7113a308403f8c7117f21b7c3728085137215e41b88b891f6d021601786df0dca15f41bb837506e20dac1b1808501a6051c0538fd5113a25141238227007e301c07f8c2b0f9a310a123c57d005e091c2b983e0828f091c017857d0ae6051c1f08226828f057c37086df0dca2ff42858303028e04c4017857d06ee0dd401f889d0002028a0a3c71b0dd61f8436f86e5002e0bdc5f48147128a1b8c5fd84b7056a1b54332434382be1bd20a3c08501a61b8436f86e517fa0c0c285815f0dc62fec2bc837706e2044c06280b5168e04bc38e86ed0ea6051a17bc6df0dc61b945fd86e117fa021406983030a16057c36a857906ee0dc438289450686044a123c08501a61b8436f86e517fa0c0c28586e317f615e41bb837105ee005c1238be90e0a) (ReplayFast.packedGroup 6 0x3d42c5878d0e8e01641b18375042215ac2be84090b0a160c37186e10dbe195c13c8291140e2b6c0bf87310fda1cfc578869515ae2e6c6a24ad78dc21b7c57c8af717022b5a578c02f0b0a0b2c7a48af097370fac5ce4af18e8a346256dcadb19d9281e37286df15e22bfc58287a18b8a35b23c6c02f00b20d8c1ba80f50b1608445cd413f827e1e346a4479f85d21a5207ac0f51ae90dde37086df17b62f6433c82e5172903d62bc856b092e00bc02c85830dca1b841ba836301ea08241bb87470c6609e43cf87a117aa2f5c7bf87f98e621fb439f8a0703611e7e31982790ad615f40178059081216142c186e50dc61b8436f8af115fe2c142e28cfb1a9235840bf83e70e6a35543d783c70f3e133c21e844b0c4635e23a3c74703e207dc68b47479756338a1bbc0f5005e01642bc856b092e160c45087f907c62f345e182790e8e2f3c5ea8bd703e205fc39887ed0e7e0ddc0b8802f03e23d8a1bbc5830dca1b841bb85ba97af33b423a8cf497ab343423a8d06979f00bc6a28cf71782275a5e6c0f50af215ac24b837106c60a745e1c37506c600bc02c82090c662f0667b81f11a252ea61c58adf9eba1cfa1bbc5830dca1b841ba836b03da0f6c2dc413f87d20fac69d40f599b2160c2c283770ae60dac5cd8ba915be2f040df824d03aa097c09f80f502412f060db8bbf848605d25dec2e5049d2ea61b88363053a2b7a5ccc5850b061b8436f8b8385ce1a5256fc2e5171128161f389d6937311d46af47d181ea04a23d0cd4908ea35823c6c3e71aa900be017800b18d506262c2858305ca07040c4824e8e6f16441b18371052e16342488acf1aed00be3e8802e87671af405b8cf7050232ba077ca0501de1b8405b8a050cf22e0a017c02f0b0a160c37086df112635dc0178adf18d62e641728b890ca20a4413c8583038207bc2c58ba919ee32bc0bf87350e6e1ebc3b2878d0f920ecc52f80b11abd0ece2c181c103de15f42b584010f4235444dc84cf07660f2480c4bb1871617343e0877a975331ac0178adf1732162c6b64ba78b062e967c08cd8913b1b9436f889c946f3e140bf49bb8dc21b7c51b80ef174e19dc5d249b98dc2173c4dc80ef13752e766b0847719652c0e5b6838a8fb32c0c3bd47c18fb21f025cdc583172d2e662cb8583040a2e5a51bc6e10dbe28dc5d14b9785ca07025c0c6791aed2dfe0598d6096db1dec5a3c6bd16071f643e085ce95bf2d1c63547dd8fba2c0c6a647dd95be1f725a3c0091a5602bc6574abf8dca1b7c55f8af0961f2db43188bd6960734fc23c8ca295bf11d423d8ca895bb31640598c66805f17bc01749958c6635d233dcd61016634ba2f7c6df0b0a160c370869505d21b7c2c285830dc21a4c27986ee833f2d1c64c8bcf04fe339a017cd13132a17bc0cf85950b2619ec13c8189051a35dc0178d6c8fbb359c23b8cb8805f15ac2bc849f0dbe35146ba8caf0d7a11ec0178b050c6e17243ee887f8efe0e2a33dc19f0016067c2c98595132a19ec2c186df0afa15e42b5837506c631dc637820f18ea102462f86bd078e13c4633849708ea18cc4a28bda833f067c3e8c00d18d5067e1ba8363132a082c2f7867b033e31ac3e882910ca2297c1ce8d7710fe35b256dcc9908ee33d243fc6e50dc21b7c6a28caf1abe11dc5828aff1606171433c81ae8fa316142c186e30dbe15e42b58657049e002423582cb093213c41e383e3073a06be2c186e50dc235141c587790fda1cfc50381ae833f0dd41b18995041619ec1b8819f053a00242c186df0afa15e42b58c7718de314463a840918be07cc35e83c709e2319c24b84751609067e1ba8363132a082c33d85790ad621fc0cf8009093e2b6c3e886331972297c0588d6694bf161427884488fa315ac2bc849f0b0a1b7c52f87d1128a07cc35e8c99170211ec5ed83bd089202c47a34adb8ad615e424f86e11a9233ec6bd8cb308f60a0405b8b7f0cee2dec27880b11ac1067e2c1857d0af215ac6378c5118ea10240f98633033e0f1a43fc5790ad631dc5878d850c66002424f45ef932a19ec1ba837106c617bc2ca859104160a5c56d800d06c60dc414b8c6f18a231d462c86bd10fd2b6e2c885950b0615e42b58c77161e36141fc8633078e0024278849a8bdf0dac1b182ed132a1b7c1b885ef0b2635dc56d8189053200246378c7518b22b7435e82cd15bd2b6e33d899506d60d8c17685ef1aee164c56d8b9700160dd41b1820f173231d25cbc99506d60d8c17685ef1aee2b6c0058adc959f2b3c6ba4add8afa15ac2048c59059a2e5a56dc00b18dd17be33d899506d60d8c1768375041635dc37086df1a560e741668adf15ba19dc56d84f10bdd2e662bc856b0d7a18cc0cf8948972f251437286df1732171c5ce4b898b0a093a5c0c5830dca1b842dc4a5b8b061b9437086df15be2b7433b8adb077a16e24cacd130b1e162c33d86e50dbe31ac1fe85ed03de2e044ca82cb19ee35d47af8a5a9703160c1fe83c709e21bba5a3cbcf04fa0a0464f474786ea0dc400181a68cf7344c6a8867b0afa15ac1ba83630e8e164c2c8820b08022d1c6bb87a116e71b8436f8af915ee2d4e33c86771f212d4669582cd15ad2d1e2c9839c961f35f40f98d028e8f31ac0058746961b1af42e74b0188f609fc5b646338dc61b7c3194ad188f632ba567cd6d195e34ac35e903c957f)) (q (ReplayFast.packedGroup 6 0x125c005813f1aee16a417581c1030e03d46ba467b8dca1b8455f81b70b7516560c580ef005e35f42d481ff01de16a42ca867a8e5f15f4077856b080200bc2bc837106c633ec6808cf11a060f942d48595052e03d424b81ff8c1e162207ac0f50dc61b7c503418b83161cbc0ff84508e5f03bc1008cf70e5e003c1b8836305322b3a397c20103160ecc2be80ef0ad6100467b85790c260b94127828d093e002c09f837715a235d232dc59f03ba06fa09fc13f07ca318a1bbc6e10dbe2f645ca867917b507fe2d580ef0afa15ac3ed800b0811062e228818b03fe0ecc22885790ad6125c077857d001610241bb86bd1a6602cc6b343778dbe2f6c1f58adc83ff07fc2d5865b08a107fe0178589076611442bc856b092e03bc2be860705ca07040ff8409031631c41f583768cb715e42b58497031615cc2b5867509ee0b944dd445199ee080610084510b56196a228cd4501de05dc100802f0e5e3df422883b30f42161c0048add027e07dc3cf47a18402196e017865b0b111e360ee83e08e5f0804017860d0ddf167c2c442018b3e080480e8d77040200bc2c48613076635d40bb86bd151d0ece0778d6c8403167c077817706ea0d8c10083b3038207bc10880090dde34fc0598d208ddf05dc0cf836306e20a5c2bc856b092e1f743728b7d016e1e843d743b38b2a08040bb80ef06ea0dc41b181c10422002414e8d7702ee08040e080ef06c60dd410880091ada0ecc6ba420185ca1bba077c02f040233dc6a286df005e1b942d285e707c617a40f780ef0f3e196e3008d7088a300bc37186df0af215ac1b88363052a126432d40ef805e080467b8d450b4a15f436f802f0dca179c2b585e9040a100c3e2872f03de0f8c3c684f108a206dc094814101de31dc69a8d8504fa1cda077c4510afa1b7c01786e50b4a179c2b585e9040a100c3c684f1036e0d8c10083710e5e0a5c04280ee88a3169422847c58dc21b7c17584f50d311e36397878d005e1b7c37285a50bd207bc2f383e304021f123d7c19f0fba275a397c5a50b2a35dc2d287470c261e342bc856b0b4a1d1c30984970dbe00bc37285a50bce15ac2f4820505ca26ec39790188f3f00bc37186df0caa194c13c846b13ad1d1e01785888e6f3ebc0bf46ff8f5e1bfa398c47b071517be3068f5b0ca9165637086df0c222e0a1cbc49f14bd06be4fc805b112d03d637186df01ea3dd405b40f58c5e18d45b7402f805e01642be856b06ea0dac1b18ba701ea163c2ca8409041e0e5c2f782ed035e344c5878b511aed0e5e2c285830dc21b7c3cf80f506ea2e9c1b1802f00b2163c10785950ad615f420485930dbe06bc6b68b0f1aea35dc35e8af8835f03d42c78ba7005e344c0fa8d6c81eb2e9c07a802f00b20dd41b88363041206bc2f783970b1a164439b8747052e26521cbc02f072e1d1c2b5857d00b210241ba8363041203d42c186e10dbe1f6c09f873115f10e5e1ba8363005e016410486e50dbe0dc42c585ed072e33dc5e08d45010a0a5c1f189d708d618ca0d7cba706ea0d8c0178059041203d42c186e50dc206bc2c685910e8e33dc6898d75203a224c13c87f902fd06be5d380f5005e01642c1857d0ad606bc20487db0ad615f4017805908121b7c1ba836304121d1c09f8af90dc21cc657b873119ed22866ad8d8516e634720d7c0f5174e0dd41b1802f00b208242c286e50dbe17b44508d1317820f8c52f846b179e06bc3f6c2790596093a1cbc37506c600bc02c82090dca1b7c2c585ed114234746808d3315ae0e5c0f88d85059a296a3bcc0f702511cc6017813f01ea160c80e86e30dbe165c6a28d6d1aee354433b83bb0f121fb43bc873107163dfc23582790cad224e2c680f50c6612446b683b31aed1f6e27883c68f8b02144eb439781ea16142c186e10dbe13bc34941898f8a1f6a07ac0f50b2235d401780f50b2a16341cb8747031211ac02c836306ea08442c883710c66004414e43978b0600bc02c80f50b2a0d8c1ba858d042207040c4846b0b22161437186e106e2224c67b81f71aea18cc14b82431f05062601780f50b2a16340c48747072e00bc02c859506c60dd42c682110b2216142c186e10dbe0dc45828d6d1aea1af43198d770f3e0a5a0c4c189072e03d20c4c189005e016407a859506c60dd42c682110dca1b7c449894515fe17145824893912603d20c4c583005e016407a859506c60dd42c682110382164436f8189112633dc6ba81f715f21af41758d76912716346b64189805e01642ca836306ea163410885910dbe0dc41c98cf71ada35d40fb8633160a0a5c35e8b991aed03d607a85930f1a00bc07a858f0ad601642bc8593092e0dd41b18189041e15ac2be802f00b2163c2048b0f0b1e2afc6b641898b0a160c37086df1126062256dc86f00ba276a0c4c0f50b261e3407a81890af215ac2c984970afa00bc02c858f08122b6c587cd6d07d6351256dc6e10dbe2e545ed8b8117b1281e5878bda831303d42c981890317003c3ee418981ea062c0c485790ad603d42c984970afa00bc02c858f0812160c0de8adb027e0f0c1e38f93023e281c578c05f00c2210256dcabf0cf506260c480f495af16142c186e10dbe0dac1b182ed137313d4349478d9a8a26e46ba40f58dde03d42c5878d15ae11ac3288b8905962b6c6a2802f07d635b256dc02f0e8e06bc6894ad7805e) (ReplayFast.packedGroup 6 0x101c008815906e2090c00980b7072206bc6288c75050231221c8c57d06ea001c052437186c60dc41258013053906be36f81af15b62be20d7c6df128a06ba07ac3630d4202145e7802f0dc61b7c2be85790ad60dd41b880f5001a00440038013080e05647db80a5053a2dcc3298af913b62414437839100ba227400d8c0a8937141c39c40f58ad61a84042802f0dc61b7c2bc865501ea004424d40f58d421b8c01786df0caa02140098bcf001a15cc33a856b09ee1b7c2be840716e603d45848d5b09aa359a33dc19f0d42093c04280130cf60dc41b1829d0022021233dcbd5033e2f3c33a86a1010a15cc2b583410cf60a3c27b894903e63d1c0588c9897ab067c68c8f731989067e0cf8bd71ae9067e31686bd1ae202145ea9039016e00440cf4bd786e21a84042903b06c619ec14a817706822f5c7a28d2697af02cc0588c9e97ab004c0424b7f85d60702350c6a11ae12dce1ba837106d60d8c62a8b7319c11a8630086050c0e180c350808506e20d8c5bf8d671ad21af40088013053a067c05b4b7f8c0e02cc69546a1979e1a846978d790c0a2dfa350cbcf0c0e35e22fbc21d0bee1f2c3ea87d70ff6084c3dc86a10d812dce0fa81f318a10e763f18802810b35140428d51005e0e746bb8d7115cf166c801439d8af215f41d18bcf0ad6021420089cf113a1e4c1f2839d16e5273e5e78d6c8f4316741ed83c2873b324400287a0810b0e742bc857d074616740778bcf005e1b94370837506d616ec2dc81c307b607b42c48d6d113a32443c980050f4233dc0d8873f1ae23d447b98601010a05fa44ec6e50dbe22744a28ae70b8a2ba21cec5790afa0e8c2b58bcf08120f8c0058077001200046488cf70af20dc47db80ef06ea0dac1b18d131a8a1be41ce89cf146e036c47b4bcf805e1b9436f85990bd1179e2cc85e6979b17943374bc3857a19b25e0c1630ea61d3c82481c5012a0d3c0834b998c222e625d5c037058a045a5d3c60f09e6111a5cec3e5076d1be66578cad06f1011602286f90f1d2e6e3018b0e9733097c126476185a213643c88760972b13cc56b486d838621b25c4c30d04560de23cac3ef0f2a17e25c1c6030c421a6a16bc61104b60b5a5c0c4c502252df6130817296df3fac3324b559fb61b023dec1c30f792d4615f81a6961f09841254b05816602b471c4a8f951e1e3a14fc69b0d2a0ce4369429b853e0d7414d46eb8a521baa57fc0a91c4d2b76267846b15af183c2244ad18136013a373c3e50dce3d3a567c2e90f611aee35d8636957f1bfc3a14a8f8dd206c234cc2b506ed1a5e34c85870d2d297e0fa81b094b707c40bf4a079eaa06c24fcc7850ea52656165812091930b2c3a2489f83e206c244bc7b70d81224e225843c90db063c0b847fd87ce3da41db42d785ae09323f8c2db0fe11fe61338fc08fe710bc05247f185c60de23f2c4cb01991f4e13581748f8b147c18b87088f7b0b2c0d946a58fc2141c35247bb866e05623dbc7b910091ed613087b38c220ba412647b1826a049a3d7c3e707151eae1928fe28dd705743754707861a1c1a3d4c15f1fd11e9e0af8fc48443107c11047a58b9621b23d0c0ef113d1e7e17d8b548f330ae47f642f789620bda382c5050e09091e0af82468f2f4014464479381de344a3b9c4b10fe117de36e85f6822b0b1408a46d582c21b52181c6d906050bf636d82fc8ccb1b6c33246638db6198a32fc6db0cbd04c60af8130825b057c096413382be04ca35fc6d70d7d1b0636b86c0812f058c04b409382c6024a2fac6dd0be917ee36e85fa820f0584083410382c2040a082c16102091a9e36c86a68d471b6435146a58db21a923b1c7730ec51c8e3b987228f231eec3d547658f761e62396c7bb0e591be63b286f88f0b1f4c3cb47718fa61e4a3a5c7d30e951dbe3f287a48edb1f943c247578fca1d5a3b5c7f30f511d9e3f987908ebb1fcc3ae475b8ffa1e9a2b1c7bd0ac51d4e3db85628e9f1ed42b147398f66158a397c7b10ac50d663b783588e431db41ac471b8dca00bc36f85e6829305740a4414b82ba052a04ac163012905360ae814c8e2310743b546f58a861c82369c6df0ea51b4637087108d9f1b8c7ec46cd82d61d6a35cc16b0e35113e0b4844e81ff058c07f412f89fe04ba33dc02f206d19ce2158ffe814f05ac05340a582d60292051c16b014505660b281588bff1b942ff411782d2045a089c169022519c637186728cdf1b7c369466d8dc619c2335c6e30cdd195e371866c8c671b8c33545ef8dbe1b422cac6df0d9d114636f86cc88171b8435c43a982d60ea2202c1690de90ece3f2873886ef0d642b18fef0ee10a4e3b3835884270d643b98770841b11d426a8f6a8403102c2b48404835308341af821281eb03d44a28632831718142c4413f8ffa1d3a077cd450b3e00bc09f80ef030f182c2c440ef827e080401786e30dbe15e42b5818b01de182432a865309320a4c67380b319e903be09f802f0dc61b7c2bc856b01de161c32a865309320a4c22840ef8af215ac22880ef001e1262077c3b308a215ac2be80ef030e102409f86e30dbe195c1498d77035231ac1f5867b06ed062e01786e30dbe15e42b585ee827f04fc2d5818b0b2a0f1c27a8d768b2b15ac077857d0812061e0058450827f062c017813f1aee16a40ff413f8b2a08040c5872f0afa03bc2b584010af2)))) (q (q (ReplayFast.packedGroup 6 0x452181c50b060534061898d0099fb130c67e4ce3867e338a633c33f18cd276e16489da95b710d456d4abf85922afa346c3330d1936062d581c0975713245d54d7d8c2609326bdc4cf08d611226bcc35f06da0a526bbc60d0522092a6bac4b30cc535c618882c31adb102c2b786709ad314442054d67845608226b2c4c30ce11a261858689081535860b082ad1ff5357e0f481709ab717242fc4755865212ac06f863502f2041414287550e19355e2bd836f0afe0dcc7ef4d55856a198a6a5c67d1a9535463008d3a9a9b18b43364d4b863e1afa6a4c5930b1135160b28167024934fe2c581469a77162c1b84d358c16123c2244cb987fa32e2699c37306c208242c7820e9a6316b42c44699896e1a6231bc6bd0c6d34be2ce83db0789327e1588c9e9a570f9c693c1f1068134861f481f50681347615a84b720251a963528664993f00641128c9f020d3466069817705391c06306824f0c9e1c0268bc7550505179e36d82b5096e179c3314d13889a38c216ac2d50499126629b84989a1b0b0406284c5022d341e253852b0ac5340e2d583c29a0301346154cfd8586187c3384cfb846a029a67bc4c508bd33d62d2820503811bee1f481f70df50dd61ba81b499e30f1421183c699db166c30186a90d35339e37a84bf01da0d7408945d58baa109c2ff4bf385ca097c124824d0b0e2e5c0df817304560cd40e98bf299c715242ca4cdf8fb613c466cc587089130fe12682b7049d2f7e2cf8c3e860f0cb40ba830702e52516211860f128a183c56b8bdf088d331622a8489088532e62d183c6872305ac0b2837306c20e4403d4cb581fa004424b4cb388ea11dc65b4caf82d6059c0274ca982d6059c02841878b16061a651c0870292411438c4c9f838a023a64cca8f0265324629a832b0295322e303824a98ef0c6c1ac4c0582d605a40c7801900723012039c42900e531d60f4817498e30e7c33d45138242144c3844c6f99de0a046524c01845210842fc44a19802025224ec4a10ace1272635c41b0a021d3a0c0c2b90301319e2a4815898c7079c0f0837883bf077c0f2837898bf0ce42a0864f0cdd1b4618886d098b31aa434a4c558b263f32628c4290a721022624c3db03d2014a616c0650dfa1dec1c34c1d867217ba039c22f00e6028a346c53b0d1a16525e6c5ab066a0cb40e0433d867a2f325ffc53717fd03be0ea80ef183a30b40ba4c3f837e06f40b88175057e0c1461f4c2d860a30b2621c5a5037930fe1978c2d845a0de2615c51d0e11308e28c8708857f05d415f8170984306740b94c1d83aa03bc15f81749833002456b84470972127a60ac4310bfd302e25e8670979b15145e64c0797ee06fc2d2820097ff12ec3924bfd87d20eea3e1c1890f852fee28783e0860f0ae418340f9866e03e45fcc54302b11bee1dd86fb00cd2fde2d581be860f08cc183837897e70ae41bc4bf182ca059c172812097df059c0b48fba97db05940b3812097d7184c2224be98b7616f4188851b0815177621385dd046217fa5f1c5830b7e16ec5f0c42d0bfd2f7e25c8bdd8a7e16025ecc58b0d8a194a5ebc4ef07892f5611781bc979f12f43364ba58926182c2224b89858e19c25bfc0b90956040a5b9c31905463fea585c0eb02252c262a083390c9e1652583c4cb0592045a579caf3007e010c42b4af392d601044144adb847a029a55fc4cb02252a3e3fb810293b7132c33849cf91a6289405d895e937718247d64949837a0cbc0df49458a1e145422348a180aa014411a80a4913b033c06582c11f6d00be0178b888fe300bc3f84725805e1c92379c02f0de51c1e017870690df00bc8034581805e16021bcc02f06f107460e881bc8fbb1cb43ac47938a6a0cac80447478ff61b0238dc4f302451b9602e805b06811b8e09886e181fe412438f46df856a12dc33185f90d431f8c3f3467b88f60a041a246778b522dfa2f3cfeb0e9d15f609a80548af304d4067456b89e20f121bacabf00cd0dae1f382079f1e0eda077c1d502e102de7cf8130810b05240488562805f00bc05b8d50805f00bc2bc8d12805f0dac2cc80ef005e0f8c04281ef0dca1b8481082070b750dae042836b01dd00be042802f06d50d8e0cc8170840f070c1e4834081df179c042837506c603bc103802f0016083a103c0b70afa15ac20084030b32081a2f3c0ef010a07bc37286e106ea0d8c1058599005e40842dd83e30792070c1a087928af3167c5d245739f3a0bb2017c02f0dca1b7c2f343f785d6196a1b8c5990b110d0654783b6816f02dc6b8859d010a0dd41b183410e360dc4077820f0723002c10543718b3a0d0438d808506d70dd41b1800d06d50d06042837506c60d0407783f707f20dae0098210868302141ba836306820fdc1fc820e8683167437086e50b720ef433a836b06c60d0430382ed0c02181404285790ad6125c4dd901b0fb902de2ce8d71016e35da1a0c59d0e8d02de0179002810b02142ce80b6835f10fc22f419f83ee05ea042c6a1005e1bbc04240f58b3e07740de40b78d421d1a042c0850d4200bc2c4859b1aed02164e78675010a2f3c37286e10afa15cc2b58363016e1af400680110026101c1c8815916e603d42e287a5161631d433b834109ee2c1a07ac6750dc215cc2b588a115ee0d0433b84f715e502de0cf86a1010a2f3c33d80f5001a0d041b1857d0ad6) (q (ReplayFast.packedGroup 6 0x167c0ed865b038206fc115875f0236199440a882100060014000821118ce170c411867d05a61b04437c763100d1d7e19b816102be058c404866580de199233cc00302b1076e17e838d02c2057c0b1811910120bf419b8d0f03b60774000866580061b342b4815883b7343c2cf82fd066e0e341aa8351069605840af815b002e06f43328119114e076c1bc82b90ebe2292332c16102be058c117811910110bf61c68d0f02c2058c0ae880b0cf2167c5ea8161071a057c0ae88a30612056c4378f73057a0ae445d88cf117a05840ae88cd1182157c2ac835105fa05840ae85610abe0d541a88664919f0d541a8834b002e1d7e0e387490d4b0ecc0c946798cf2058c1c6815d02c2202c0ad8d0f02be228c6b190691186157c2ac83510696167c32d81bf1aba0af415b88cd11a219d43af86a5119d231601488c491a305740b088c1119a058c405807302be228c2af855906a2234417ec8cf05fa2dbc3fa48d18626147c2db840b0e1204a468180cd0a76413a33cc163071a05740b0880b02b6343c0af88a31ac6230c2b0855f06aa0d44468859f037e357415e88cd0cf219962d988cb0bf61a84332467982ba058415e88cd0abe15641a8834b119e19e4352475f82c205742b0835506960d1c2d988cb0bf61d7c1694ff5856e30821c6cd0f071a358e19a832d20d12f5611a8bd49abb07040df822f06260de21c6cd0f071a357408482bb02be058c0ae8005004a0a5414e882505ca03047fa4d5d82120cdc00081590a7a001415d8295053a0b947fa80c1024d0e361c68337161603ac2b3800102b1350621a906499570e146a0429b97d6111400280030c160a6a647cd63089a323a23bcd41195611dc6ae4847804a20923f3c19b02e10e362af835506a2058c0ae8017000600ac0128abf1062211c33287e7071a064a83cc24320a6031c0934fa7861e1c227b9c2b71ee53e4e0f9817a97d316642fe8be89ef70adc7c98f7b1f4d0a1e1438257049541de303824c8407143429d858083fb080c0fe50759efa414a839c23b02e1414e309844697af2f5c8294d7784c205ba686cba509260a446bb80031a1a03f2838c78920df1efc586475f8fc61d7a836c337049d074e0e9825b02e9418e0ca9062a0cf0bc4833506b8c26092a834c59f0381419e1558292a0cb08f40515063839a05c2830c60704c2092c183824ca0bf1814223505d866a08c41bc505b898e18ca82cc051085201b445050578b7a16e418a8517081541562c28583078a111c224851520a712e45ee4f5b8b423d6a828c50d097214dc2c047e58fca189a827c45909ed41361e683b8a09710c42dc504189960b24336503f85da0cc4091503d83e207dc782503b84de05ca81cc077025140de09a87f28f5714b43d54c198c1e30623c9c6d70f253e160068f8489df169c27750358c163d127c9c5a91f25356e2098d5a8bef1b642fb4c7d82d2059c0658c7c828b05140495033826a0482818c2c104e5050603384cf0596050409441fd83fa0de2817c6a90d2540b60eb8f96a057105c3d44fd78d523f5a812c5b90ba61a4a810c6a90b753ff63018ffc9f8b169c7e24fab8b4e3eaa80ec751020d1cf60b98175031e070c39e817aa03705cc0ba819703bd1c5e20e83a10e2e17d27f9c5a31a7d35267f98fa28fdf18046a4467f8fde19fa80cc6a90b71076e2cf81db05b206fa809c26102e9404611c80a4a01315042284fe98b3a3fa25f1c5850d5233b434a8be3200f0d7c3694fef8c4a30847f75005867e19ba7ecc6a91fb233b27ffcf511efd3ff635486289ff309f47bf4fef898619b27f6c1f503693fa61f883f50b020f5c27083c49fcf0f242de4fe59786189a77dc5410bdd1a7e2d081fe84ff09ec13f8efa8cff1a7c33f4fe38832201a1e3c5a7078d3f7e3248588829b3e8c0a68091100d3e661378f9702e6070c0c78f989fb707cc0d8886d02f53f663498fd5866619ba7e9c1f700cd3f461408e4c9f170f747c54fcd89ea34ba7e2c4f507893f0619a820893f327e41f64fbb857a19c27d7c0970e16158a7b5c3e71ed53eb62b381588faf0b340da422384461f5a7d5c4f5078d2ec60fa83eb17613e8637e80669f370e7c1c34f9385ce06fa7c7c22f06f13e2e1ef85809f1315c428a88a09f0b001c7ba47f3809e1fcc02a4f8384e60c3c0654f81858212fc7db4f75861e0c347ba8367061e0c34052804e9efb12e42344f7b866a00ba7bcc01910e13dd602a842f009d3dce196837887b30f541ec4f69873e0e227b2c68b0616102a5eec3c719e22f727b1c5650ace11a27afc5710aee11a27adc6c50d253d5615d811293bf243406e89de9e9705a40b380c89e9308bc0524f47880614e429f81a483d707ac0f183789e8b0a3c1254c1d983a1962046c08d03912f5e286851507892516261863289df13bc5eb8945078d38c626781a488cf0b94126446588ce15bc23243d987b2160234cc1610d311eae36b87aa9a3b058468e4c9f82c6327a60cc00d18311e4e0ae87928eab0a943aa45e782c2179a683c4111a0d31ae0b18c6a96e70bc45b940ef865e03ba110c4b50441356e10e8d5a937716844dd4b7f855a2dfa123c6d9048d35c630e8d709acb0b1c6b24d55896e35520d2c6130891068e0d2836d03452f7e0eb8bde96170aec5854bd78b4e2f5a713c6091f552f663048bd89b0b0b94094411582d2) (ReplayFast.packedGroup 6 0x15862bf85750f1910163048f5a872b15b42bf83950b1610221cbc01f1039050e07285750afe0f842d785b7072e050c6b743ef82d605941f7414386e60da40f6857b02ca059c2ba814302e62df4137840508c2157e38d8184880b06142bd836f15ce180c311866d0c7e26e20c2c16502ce0da41b08bd0828715ec1b7857506e6069c0b681850fde3d2c0c5866d02850e5e2ba857f01ca0f842028d6f000216bc2b6857f0006001c1ff818b072e061c20487da872f0ffc2bd856d072d15660f8817a880b0dcc1b481ed1ade059c6c143ff880a0ffc63c455198360e7c6a1440587fe02b465343ff816202a464240e583d203921f7c9eb07de218c030883a87df05ac0b2888681cb03941ed8cce81cb070c1e4856d0afe15d41d783e103d207742d785b501ca004c6618ccd00160fbc626840307ce0d040f7858f0bd50e262b6816502ce15d427b868f024103962ba857f075e0f842da85af03ba07a40e183c906c210140728d6707120f8c65f8cc31a4e31321c4c5eb0b1a32fc6618c4d1a563332072c5750afe0ebc1f081dd03d2070c0b5816507fe000403d81ef0012003465f8cc3181a333464a81b1073e1cfc7ae8f51071203940bf43ff879215fc2ba83af07c207a40ee840507fe0f8c1e48001181a333423bc39f040d10161d7856d02d605942bf837306c2082c202807b001a1002202c1c307df330c66e8d2118990e761ce8d4718ba3484682439d86de05941b4837306c205a41aa8d1519c2314c64d83e903ee1ff447d80dd13a50d561aa8c6d189e07cc1f2834086ab0f9c690834103e233e21a8c51f0e110d2e16383478466069a189c607161d0bf60cb825502e50b4e309833120d904ee09d8112853714ec0d24223801e06341478013093d076e30981c1206a33f41308c0b17d507063368bcf098611120c9c66f0da615040d2415b858241aa09dc4bf098a111209cc4b90a2e160209bc5310dae08a42e28fe0813317bc7ca859480931a142ca4047876213f439c876b09b500ae000802a805b0e141f7402b808e00ac2b0835502be058c0ae8017009200b441280311a82252c4ac809907661f3c2fd409986aa0d440c9402d808e00ac0af8163013200940168828813f17142fc839d0d8102660238025008e03ac19b815901f2151c003802b02be058c4178cab10550126023804901320cdc075854702b102660af802b02ba011c0b18846809301240af815d0056011c0b18025104a03e44174049808e00ac0e081ab02be058c0ae8007000a00b40128825105220ac0278337070a359c62d882703e20014674404782c200ac0af815d1146000419b8003038203e445a8c6702b215a42a3804702c6202405088b1035601244548005041101260b0815f02c620240028007005222b41c28c5b03e233a2023c15f02c222c445c81631012350405186cd116e08e411785c50bda05c466d402b8092011c01583370382157c0b0815b002e026415b830f06f2046c08c8137046a101404f823d01f204e411f80030052056463385650a8e3e9c063813b03b606b448f8921124a249c2e483850e2d076e2af816111ee23ec47f8903120a0e142e28716827715641a583470aa2058447988e711e223bc47a843b0cfa1d8209cc02b066e026415b8138826f00ac19b82b7026e04e60028b86826f0124015830f023605840b18821038206ac08c833702b60adc1a583470aa208fc09b905d000a000c00081a902b2319c14e85470b32407a09bc8151022000c000815918ce151c411881b0cfa172c360886f05a1026604c8049008e00ac19b81c1035605840b18005000600040ac856902323fdc1b68fc10146204440781ad10290266023802b066e07040d583130132001400181191fed02661b68ff503d90126023802b066e0aec0758119009200147fb404981821da4585404780560cdc1a583470aa205840b18005000600040ac8c670ace14f408c81351eaa011c1b680a11af20a744108815104608fc316867d03b60b42023c02b00060cdc000813502b2159c7aa813b0232151c29e80f918ce00140e081ab0ab20d1c2a8816102c63f0480082b70572011c410881b102a208c408867d0b9606b4360880f0ffe01343b588190762136a023c00702c2011c024802902de0f0409c809911f223ec47f8901026e23da09cc16111e623b447888eb11d204de1d883851a6d02660b081ad123e249409b8920805707040d5816102b6058c0ae802b101604e409d80470132028445e80051f8222fc0d688c31ee6009c0b782d28273058c0ae81610056202c01388c502ba058445d81631016005c11188cb0002350209bc385199500ae012829b018205740b188370056212405a855906a20d2c17e86a6805700b40b1815d004a00ac419829b018620fc41d85b706f620f2015c1630536030c0ae8025107e0304084813702720aec0e08017038611dc196811d1086001c0028001005a00ac14a829d107620c40b787b320a6102c6688ccb1896088c6a8843b1762336a23bc163053605740608109026e0aec0e0815b002e20e40d6883520ba1e644228831044600b441d422386aa0d4438882230325101619a8f8e871b10ec26c429b880a0aec0b1815d000e000c01281131082131414d847685fb1fd47e7825285a7312c0f88cbc83b721bc35f41c185fa0cdc1c68d0f06960d1c2a8816102c6))) (q (q (ReplayFast.packedGroup 6 0x76c3f584f683b7353c00881830aa2003c267836f02d605941b4857f06e60d840b482231a0a33840048f470412314c1f381db076a0ffc3c4846b1eba3d4407e838704f2000c0be8c11003a007c40d41db82d6059c1e481db00ae30d2111c00904451be613c868b8596409a111c55103060dcc1b0800f041231a40b2857f00223d1c00784cf02d6059c2ba816902420b2c34580fd009e000c13c86d307ce3e440f88c0f18660f8411146d399d60e261c487448d9b30e460981f100fe21aa345c01102ce15fc2358f6b19d61d143a18f6f0772000c1e481db114230e22a8c39d09ea06121cec5750afe03941f0818302ca059c090839d0d1615442df40e582d6059c65780e500a11a464b488a7017a25ba1aac35502ca059c0b4839b0156322434880cb087e03f2348c355001e02ac644836f047e0d8414b8ba508b235ba347c4f1073519960b5816715e62674442803d1531157e2e885ee8aa30da41b0869105d90ffe1f387af1ece0ed21aac3551add0fbe1f2820686ab08fc2bd856d02ca05a41ff8355070615ec2b6816502ce15fc00780090006048c2a884f508060eac4dd83ee8aa305940b38123000600240078355047e15b42ba818509ee16ac2bd83830afe0eac30085891a7e0e541f7c55107dd101e2038c0887df0dcc1b0821107de31a2203c3eb183d0ffe65a836f06c2003c14b43558166004469e422382d605940ed807f111d076e0b5816503b6088c1aa804310660184429435582d605940b3882700c22092111c16502ce010402e803f1299076e0ed803f080d076e0b5816710b6010c415418387fe0d540c185930cca15ec2b6836f13760e743af860d051e076c7ce8f450cb219540b685e104450ffe1b983610ada15fc1ff84010abe083c1aa80050af60eac1c88c690abf002c1aa43ff80260d520c1c35500160d54009818283ff0fa40fa8b0c83070d540ff800f0cca2fbc1ff866503fe2fbc2bd857506aa003c2b6849f17d611a41aa866516fa09840c1906a83ff07fc007835483ff0d540098361073a070c1b9855f03de083c69985a103fe1a3c3538c47194a326c65383e7036232cc5d446a7815e02c4692468f9a3e02bc650455f8ada15fc2018355000a157c634868f07ce353a347c56d0afe100c2bd849f06c20dbc14c8d29195a2c046b9455f8af615fc1d58c5d072315441f743899ea6296a1aac39100120d541c48c97015e33921cec55f0da50e261aa8c970cca0dbc1b4837306c22fbc0548c7e86ab0e441ce8355073634440b2816702420b2c2678665038605ac4a381b307921cfc3a18f511ede0eec2cc83e300f607bc0bd818f0d1e16e42eb85890712184c2af468f86d215d41b0868b08162df4176439d872219940048ca50152320c5f78399815e348a1c8cd4f1a220e642b6857f08060d846b38391073a0f2465483cd18490e7668881c30736133c4a382cb17d90e460e1816502ce0e441f38ceb113e1d0c7b7839d0772133c091439d879232a41e68c38873705940b381228723070c0b28167073a0e44203816902ca1e5c0e183c9195200fc6198c39113e07c439f8f5d1ea20e6a203c16502ce25d402d8952873b070c0b5886703e20e741e48ca9079a30ca1cec16502ce0e464ca8f7086ab0e6433281c30ada0dbc0b5816706d215fc1b983610802082c1c881e906aa342468a8ce118a630d434781f712ea219c01f839c86ab19940f4856d0afe0e64200839106e60d8410581c302d6059c20383550d4e351c67c8c6d18820f9c0f886cc8d4f0d541b98361041605ac0b3868f0d4e313c61281f30d9b25d401f88668d4f0dcc1b0820b02d6059c0b486a7036225d447d88670e7e00fc7ae8f51186630e41cdc17b180a0e6c1c344078ada15fc200816b02ca05a461d8d3919de354c63083eb03ee23ec43389d300fe0354203435586aa31746908d46873b0dcc1b0820b0ada15fc200836f02d60da40b48d091a2a33846828c530d1e0e740fb836b000623ec433801b1821101e60b800319490e660088399075b0dbc1b4837306c21be21ccc3ad0cca2fbc1cc84070b1a0dc43038d6e880f02a464643ad873215b41b7816b02ca15fc1b083ad00b2359c3668d1519f234b420381f100220a54658827b1596218402e89cc8d9b157c36643ad8abe0eb2369c56d06d215d41b082ed09ee35121d6c399075a1b362c68388875b0034636439987320eb4008800d18ae02bc62343898ada05940b38575024613dc1c48fc68abf05940b3855e875b0e643328bef0022003462380a918890e662e1856d0afe016420386cd0e2e1d841cc83ad05d235121d6c16502ce1b4c09043998b2215ec2bf848f0732001c1d647618d9a1c5c30685910ada15fc2e18059080e19940b2816706c217bc3af848f0732197400381210486355c0b9475f8ada05940b3857509ee048a38bc1850d9a1c462c886091f8d1b362bf85c306e600442ff86cc8da715b42ba82e909ed1b361b0856d0b8619bc353857f00b2101c1b9820b0cca15ec1b7816502d20a7436688fb13a62be456580db196e325c31886bd04fa2bd465d8c9d173619aa353c36f06d20dcc1b086a68d9b0dbc1b0829d02d605941f487a51ab231bc56a46a783ea07dc670468f87ca0fa462e466582860dcc1b48ca903d916d62b6816502ce15d4091812105d613da2d7c3eb0715050e0a181d719ad) (ReplayFast.packedGroup 6 0x105402e85330dd91d8616484cb1f6d1d7e198815882d710bc0b5472589960b2433547178c6a1afa06dc71701b6237407388d481b7036c06e8a348e2f270c45d80df137d00b6295802c8e0f058425b87b88def0eac286843f085a0f0c27b46f3870a037c24146418a5e039c65145758c822f3a024c3330091108621085748b530ab42d446e58eda0e82369c0dd02091b367fd86bb9546072a0d1c6710346069c1198f968d4f0c1419781da8d1f0f940f98f908ccb0d9c1ad81bf0372169410842cf8dae12ac0b0832b01ba0b3a13dc27b04fa38922daca530a02292a2d7cd131db516a605e81068b030d6411380868aff149420780468af7087463b4575845202522b6c36706da09d22b0c2c102211546279902320f21eca277cd0d0926061408f81a4892b048c18482ec888316a42d285ee880f0fa483883ba8043008483041fd804207f209cc02102710ffe0108bd687b300845ee43b5804241521d6c0211ef5080e01082028757008482843a580423dca1cec02120350e6e0108f8a873300847f44395804213ba1c8c02107b107ae01081ea871700845f941df8042077a1bcc02118c50dce0108bde86df00845ff430780420c1a077c02101dd00be010802e86d300843f8436180421c921a2c0210de50a5601087068523008480b41ed804216020edc02106f1075e811861105d209e435d869c830b0a4480741838dae0c94047416b809633ea0b4c5931f39059e2cd8c5482cb0be410940e58b22194a06cc48f1729018e307844080430084031818500421a3c06c4021804205ac0b3857f0aea0f840278561030500860108fc5004203940b281670fd60e7409140d783ae404a010c0d700422fc468840d7835600840ed8295030605a406b8c610af615fc00680011a720e941a28c1681af0f340d5818303da2fb405480d704863d2c0ba8c7a82d30a5401081db03da06ac0c180a902d2320c5f78cce82d305940b383cd02d10d562ce8588868b0e7c33242958042018e0f680b101521a3c03141db83b632a40f680b10d1e30f20edc1ab00420dbc0b5816706d20dcc1b0818300ae30bc0f68bef0152309a0b4c29503b60a540f6816702d20354372803d115d0a560f6816b02ca05a441e80d5103108262cc8fb0804307b401082090d1e0e62104c6a703d9061605881ec81b307b40578d24804300840f6816b02ce02bc1044021830a2fb4010836f02d605940b3836102d20f3414a83550532036445788c7103200f447581b70716016c47c40d983da03540b58165079a0a5400583af17da07b42b681670afe20f44a8803d139206dc4e8838b068a100c06c85b5091e27ca1c5c00b03da02bc62b4355879a035a14ac02106de0d8414a80d783da05940b480d713c6035448a40d783da05940b480e101ae231a104c051186d07b601083ac83b7254401e89c8828702e449740e582ca059c38d80e505d63512072c4f50b69018e6698bef190900860318bf10041018e1aa8d2880471aa43124021873600240ed84f10aa2003c0b28169004211ac07e82910022008c6798cff08ea33aa011c16902ca1544010846b002203f41488279004603940318d1b08ea3412072cc7308ea3172031c16902ca11ac00880fd052209e4007816702420b2c1218f4b0da611d40568c928047342c6328a5b0e661d040b2816711920482010c551001e076c267857b0ada05940b4814304f203f465a8495004233cc011877d0f3a02b44498c7c804733ac63482230b5e33e2010c55103b605a42bd856d02ca050c13c8cb5000603f424a8c690c1a093c16580211822304c011838b0446101a011c77b0e821d12010c00f02d215ec2b68165028609e465a800301fa12541b9836104120394634816b0afe00846828c3903e201fc01183ab10c5008e0b5837306c208240b4881106de007c0d3884a804315440ed81690af615b40b2814304f232d4634802107160fac1118d6a8043154413c81690af615b40b28cb50c1a093c165837306c2003c10480e50c5a05ac3c08f8d004601fc0108d1103e205ec00f881080471dec3a08745186900863bd86fd0eee1bdc1aa80d300fe008401182b102f2018c0328533064605243ee82828287154400781db02860a4430680110006093c16581ed189e314c1118c6d03e63d82111c5a30b163e720f6c57b0afe0eac1b98361041218341c88395077e16220a1c0e506e60d842a8800f04120da411181ed17de050c63280ad1889050e0ed836906e607b42a88bef076a16740a183c2876b05a42bd856d02ca32d400783e30006004407d83b50d9a275c0f883ff1a151b360b586cd1a090ffe4eb81f1015a32021dac36f06d20dcc1b08cf3015a31fa111c1690af615b40b28cb506e60d84007820903b605ac0b38223189e30cc1da83bd000603ec607807f105e217c0218890876b003c0b58165000603ec60783b500fe2bc444a422382d215ec2b68165044632d21a2c05b00be27c2111c37306c21544007820903b605ac0b281670022000c07d822318a630d460883b500fe2bc4417885f112a010c1de8890844705ac1118c5d184a30241da834510be06b44418bbf18990d160b483ff11e2006c00c834487ff059c0d6803d189a2efc4cd43b582d6059c4bc886b007a29aa111c16b02ca059c0f8897913aa21ac535805d007a275c61c41db8aa215b40b281670aea)) (q (ReplayFast.packedGroup 6 0x1b5c33e813f0f5a1d6c3c880910e5e20140a484710d7d04fe26c84db08760ebc3398a7881ff29c40f685210e321fec822875b006a022c4e2831d00ba052453b8345052214e453d8a8314fa19f435f847909b1022e290853d0a92151c53e8a8314ee0c7c33540358e321d6c82287fb0e4629c44b4852102be089453d8057138a14f42a4854714fa2a0c53b86d7063e19f435f841509b211b42b1403386220c540148855062e25a4177835b0ace128c26384bb09920acc5408a7b11c60ad401a805900660c04083803f0e2629d4044d04900ab10840394035810e1c740e281030daa034c0ac89c480670c4418a84c911c6131c54082b50db612ec53d831712d20acc251815f061629c41b282ef06ce016401980890116021c38e82271f3e07141ac87390daa0c6c29589c514c201e453b40338992238c00c8a0b002e131c54082b5097629ec15984a302661c6438e871f027e0714824810301fe037c53f8a6f0302069c60a8a6102ee170c18d821b03f100a618b8315062225a40af830b14e20bbc1b3803311c600a425184c709760acc5408a7b0db60ad401a8017014e029401d81330e3a089c39181c50daa2714037807114c229dc2bd852b14fe158c2078786806b0ad41a1402986220c5401988e3006e0c5c4b4830b05de0d9c0f680290d72029c02c8017006a282c1588469016a01543c6446992d20d0c04384ab0e3229ec822822480ab00dc35a8468805300a402a42258a4229c42a189c500af0c740a54055862a0c5c7e4805480670d941b380331f7200240524037862e0c54188896906160d94177836706b615942b7851b0d62145c2888a750aa61c7438f8f9f038a412401b80570066089202bc96914f2238c02b8055014d015e00b80350ee6282a01bc96914ea1bb45388a7d14f2057c02b8855007e106c01b80d111c6371c61484b10cfa1ce454184d109a617bc6de8dbb0b4615aa01bc037044b033c08b4037802e00dc04b822514151bb605a878d022e2eac00b80331416215401f841b044a025a2a9c131010e00fc05a878d10aa00cc08b42b3898213243c6412d862a0c44088803114ee0c2c538831d062e25a41b384f90aa6141427f8a7914fa14e41d581ed14f6131426088e314e6037415a81490e52071436980170036215403680a482230c54185831114e20c7418b896906b615a4088850909fe29d453e842f085a108c42a8a7f14ee01740a5872b0fc630042e185c515061a0c2f74111881a0c541858311062e25a436d815f06ca0bbc088812d0e4e41147cf872f010e12cc25484b7016a29cc53d88e30856113c1598a74825b10342b88a71063a1b6c0af814b025a3e7c39c84b3095229cc53d8345086629dc02e8854825b29c418e814905de02a404341118db6057c1778a79095e1ce42b18f9f0122021c05a80810f1900c618a830b062229c418e831712d21b6c0af82ef06ce044453d812d00621c647cf87fb208a1d6c0a5805900ba215405280170dda29e425787050e72238c208803314e51bb618a830b062229c418e83ab027229f42a08a830cd719f436083e909b504b61888315022229ec18b89690a0a1c9425c8a7880630c4418a811114f60c2c538831d062e25a436d815f06ca0bbc04380b5025a29e43c684af089e020406980310dda2152096c311062a044453d830b14e20c7418b89690db60d941778517075612e409c8a7d0a822a0c09684b711c6113c069848d0cd504b618a830b062229c433e831d062e25a40af82ef06ce1e5c2bf86c114ea17140394111862a0c2c1888a71063a0c5c4b486db02be0d941778367095204b482287830e5e104c20781108f0f16c453a478386ce0bbc1b28311062a0c5c4b4830b14e20c7409687290ede12a41ad850509fe29e453e87250ace131426088e314e603741c284830c5a18bc54186830b291c9618a8311062e25a427f8a7d09f21c940f6412d89521b6c0af814b0292016402e80d301ba215447180a3014a00ec00b803314e610441c283a10f061e1c7cf8753025a141405a8b8114f11e5e0af87ff100a3e7c39687b90262052c20a803b00b21e5a392c31506160c44538831d062e25a417783670a6e14ec53d8a830c5e1c947d287ff100a3e7c396814b0292016402e80d301ce037442a8a6f11c6028c7aa803b016a04b2392c31506220d9c2e185c50bfe29fa335cca3016a118219ec61b0cd50ace069831506160c44538831d02921c9c7cf8091208a15dc2068571062e25a40af82ef0a12328c09880b5007e215421a8433085229fc5398a770dba341c3978a7b096612d454088e30c361c94249846280630bbc3938f9f026200ec0489045062a0c4405f844b0f1a02d41b283670062044c08b803314e612b415985630dba29fc0048d4085670c541888417083a044653a80738b6229fa018c5770996132425f80a7150229cc53d80310db6282c68382b314ee0a4c039821914c10206538831d02ba0d9417783670292052c06980590226044455f844f0aee128c2648a8114f629cc36d80e714de020442a80310146282c01d82b302621c7411387231fd60d646838663043229dc316862f14c20cf454140818db629c418e815d05de016c20f8a610e723e7c098808106ee0acc3cc8a0a8f4b105c39c8f9f026200ec01f8797814621523c6c76911c602ec53c4769817e02e447746ed82ba) (ReplayFast.packedGroup 6 0x21545308fa300de170c2e28211041e29dc0098c0680630c54188831712d200a427f8a7d0a1229d42828a790406130426184c514e62a044718073056a0d6c18a8311062e25a427f8a7d0a761a0c2f785950c5a170c2aa81f91ae900a60458315062201545418031062e0c2c1ad8029024e1a0c2f785950c7e18e41b84029862a0c4402e8a7909460154541802914e600cc53f841d006200dc18b896902be0d6c54080850f72158c39787e90faa1c8c3ad809114f6052c2f785950b8618b42fc834f0cc5052e18a83110cea1a0c1c68a7c81230c5c18a831112d20c2c53882ef06b612fc471878d025e02443418a7c810b0c54188803314fe2a0402e8055150600c418b896906160bbc1ad808514f612fc471878d01221a0c09340918b2a18b40a54085862a0c44540831712d2057c177835b0a4614ac2978a7d14ee27143418ce30bde162c2ef85e514c2087480a8fdf14dd017618a831100aa2a0c0148a73006629fc20e803106b604e42618085098a29ec540868311c617bc2ca85c30c5a1b7c2f3821d0a5629842f28a7680ab0c54188803100aa07b402e84c301222a0202ec03100aa07b418a8311005229cc0198a7f083a00dc18b896905de060402e8a8083f31a842fa41818946057c25e84cb14f61e3429680a78ac61c8c0434055806e0c54188802914e60c5c4b4830b14e20bbc1b3851b0a2e144453a8a7914fa12b402a405d862a0c440148a73096600c401b831712d20c2c53882ef06ce01740f6851b0a2229d402a8a7c80bb0c54188809114f20c2c538831f005229cc259803314fe107401b831712d2057c1778367012a29ec25f88e30f1a029c298853514ee271402e8a6f0c62052e6aa87e101ff3e7c04340a7856a057c3a786990f520714114803b020e215400b80a6812b14b431787b90fd2197a048c315062200a4539803314fe10740188517027207b453d84c50a5a18bc2f388e281170c54188802914e600c40f6851b0a2e020e0418a74810b0c5c1858126806700a40198084811303b42274085862a0c4453c8a730b62015e1bd8a7480670c54188802914e6015c5418031010a176453b84110ba617440198a81096600dc18b896902be0d6c28b813903da29ec26288e30a561abc3a785950b121dbc31686490de629ba042c35b0d5e17ba02bc31506221e1c0188315062200a453980570a5a29ec09c808386f629e202ec0f900e2215400d870480af0c54188802914e6105c01886b703da0c2c538831f00662a042598037062e25a40af82ef0ac61cbc39187fb00ae170c7d1862f14f604e425f878d010d015e1b385fe80ab105c0af867d0afe149c3d28a770ac60164391809100ae04c44e2803f00e22152023c527112d00ce01b8315062200a4539831712d2057c1b283670bfe00cc35a85b1150619c44ed865714ea128c26184bd11c61e3469d863d082e29ec537852d054e037c237403786220c5436e86d70db629fc5418a8100670d9c1b285ff0b32174c35a85890c72195a018c315062200a4539831712d20c2c53882ef06ce00c453a803700661b5c54185490a76049201bc567062a0c441b284ad096629e454080358c3619c2019c4170a42057c3d2856300b2024402b89c50a7a15242a38a7d150629dc33e804680630c4418a830b14e20c5c4b48521005229cc0af82ef0062215401989c5063a00d4403803700aa158c20e807280ab0c4418a86dd00e500de2b38521062a0c2c1888a7106ca12b425984a714f22a0453d833d0a6e15043168a7d150619f435f403585de0d9c39180910262015c01d8059014500ce0af853d0a92151c2a18a7d150629dc53d867d0dae0c7c68387630e460b44055808680630c4418a830b14e20c5c4b48521005229cc0af836505de107c018803311c612d401a89c50a92151c2a18a8314ee29ec36b83850dca1d3a01ac5670a42159418e803500ba29dc148853f150629ec36b80dd010900d60a5872b208a41243978357012900ce1778317062a0c444b4830b14e200a45398033010e02d41b28031083e14840af8037138a020401a8054806f159c290853d0a92150c5858a7d150629ec537867d0dae0c7c25387b70e2d00d620f85670a4215940af805d010229dc82282910a7e2a0c53d86d7094e1cba019c41f14e225a42b385210aca057c38c8723006a1fec3ad808b138a017453b82910a7e2a0c53d86d7094e158a018ca7112d2159c29080170036238c7db811701a602d40438719006a1fec822875b0116271418e814880530c5c18a831112d20c2c1b282ef006e00a442a803303da03fc04380b50062005c08b878d0d6a3d8a018c2ef06220c541858a71062e25a40af80370052215401981ed01fe021c098803f14ea020c2908031150615244e2831d02960156044872a80630bbc1888315061629c418b896902be00dc0148855006607b407f8087026200fc53a80830a421b5c02a853d0a720dbc4e28a7714f632440188415208a2a0439784a5095629e409fc8e30c36276a02ac2ef06220c541858a71062e25a40af80370052215401981ed01fe021c098803f14ea020c01d852114fa19f402a813f14f6150c0924055862a0c443d6870b00a9020e01d81ed0a42020c0c089c50a7a15242a18a7d150629ec18f867d027e1eb43b180ab05a106060f68521063a017453b8345052214e453d8a8314fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2714341857501f216545408a6f0c5a0aa46ba405586b60bbc1b2831706220c541858a71005200c401a80330a9e15a4206896902be016402a8a770a6214ac2928a8314f629f43418575161217bc5408a6f0b860aa418c805d14fe10b42ed8a7514c200fc10d87a680bb08a46e140558846109c53a8a7f007e1b84330403392d200cc53c8505081a057c02e805514f1017653f86dd014d00d64b48a79006a29fc02ac431085a00de02b8a72806b1e341b28577016a045c00b811301a60bbc538803314f21414206815f0dba00d401f8a750856108c5398a77006e1cbc82287a3010227140768a7b070a113423f40378a5614cc53d80ed138900d61148a790a0a103404b80b70e0500ce53c85050aee153425684af094a29cc5408a7b08561094218857514ea29dc53f8a83063e17142a987190ff635347d1403180520c54188803114fe10c45398033096612d409f8a8080670c5c18a831112d200a40188a7f085a29d4284842714ee10d442a843114e615a4206815f05de0d6c01980b50cc21c7c3919049006a158c68385310a4a29ec5418a7d0d06157c37b4035862e0c541888969005200c453f842d14ea10d442a803f086229cc20686db06ae2a0404b861b1aca0074505403385de0c4418a831712d200a4206803114fe10d442a842d14ea00fc2848577086229cc019842714ee15c40af8f5f08c2186c54086db0ac6341c2928a7b087e29f2019c723026100c60148577081a0c5c18a831112d2057c1858a7106ca1b740198a7d09fe00c4217842b084621545398a770a4a00d453d8d07094e0e14391874f025e1db405a83a1002e006c08b88e2806b0c54188803314fa00a4018842314ee14942158a73085e21541858a71062e25a427f86dd0aee15a4206857102be0d6c01a812f016a015454084b30f721cbc3ea875b1802170c2e28a830bde19d4355803709b1015618a830b062229c418b8969006629f401a812f016a00a4018842314ee1494217885509fe1b742bb840d0ae2057c1b282ef0c360cf42ba84630c5a18ec5418493063e171409d8137201604044714035862a0c440198a7d005200c42118a770a4a10ac539831712d213fc36e8577081a057c1858a7106ca1c647cf87fb0e7212cc540833d0aea18b46a58a8280630c54188831712d200cc53e84ff00521034177835b14ea00c429185250a5229ec53b89c50852109442a8a73007e08a409886e30e3e016482486f5012e006c4714031862a0c4453a830b14e20c5c4b4803314fa13fc36e80290aee10340af836505de00c45408111138a015401a8855007e01740988ff114f500d61ad836506220c541858a71062e25a4014840d0ad215dc36e803314fa04444e28055006a2a0c27f857102be10cc2148a7314ee12cc1d887b90e5e15fc3ea875b0cea356c26b85ef0b2a298421c858b0bc21f34231405d8dba057c01f81310dc63e7c02c873919ce12dc471405589fe057c05a812f1f3e1ce425984b714e6410c4714035862a0c2c1888a71062e25a40198a7d09fe00a42bb857106ca0c7c33e8527006a2a0430d833d0c5a1afc3ff8f9f0ed604bc26c80b5006f10e423140358a4e0c54185831114e219f418f831712d213fc36e8029081a057c1b282ef06b604444e28035016a00dc40287b90e0e12a4471808914f500de35f86c10c5e18c42e285c714f629bc53b8a6100f203e201ac5270cfa0c7c27f840d02be04bc02a87191f3e1afc7d487390c5a18c416884b714de08fc47180eb053100ce01485770ae20c5c18a831112d20c2c5388031150200cc33a86ab0d062a0c18f803714ea142401a81af14f50156284840d02be1ffc4028f9f0f7219842598855086629ca01bc40d085e108c42a8a77045214c404f4033862a0c440188a81005215a4206857106b600cc217842b084621545398a77045212cc1e985fb09ee1f2c21c843f0f4629ec1c2852b08fa18b43178595150500ce18a831100622a0401485770ad215c418b896906ca0d6c53a85090066185c01b843f09ee0154541805d0a9a12cc25b811114e6238c82189c480bb0ebc21f8317062a0c444b48a750a121b7401485770ad210340af805d092e0e0c1f88a770a6217144fc405d862a0c2c1888a71063e0c5c4b48a750a121b74014840d02be18b402e83bf14ee14c4806405d862a0c447f9830b14e20c7c5fb8031150200a4206831712d2057c177836706b61f343f78651041629bc53082a90b8e08746e140558bde3fcc2ca4037862a0c4454086dd005215dc2b4840d062e25a40af830b14e20bbc1ad8a7b095200d454185ef0132165469f85df0bc229dc530852b0636087408885630d32271439188e3055e2c2a01ac4a90dba00a42068317062a0c444b4815f012900ce18b8315062225a453a850900622a0436e85f3005215a4206857102be0c2c538836706b600cc2ca8a83063e16f42cf85990b3a13dc21f8a7b095218bc2968111201627142e285c714ee298403c820e806717cc82b85690ae2160c2c385990b3a17bc27b843f0ca500c6014857706ca00d2014c311062a0c5c4b483650052141453c80311502130c01a4031862a0c2c188803115060c5c4b4802909fe29f42828a790756142453a85570a9613e4177836706b604b44e2853d03da130426288e300e60ad45398a7b0c5e29c418f8d751a3a1f7c114821d0ff6) (q (ReplayFast.packedGroup 6 0x2662d885b31ad2102c27c856f0a2e147c12882a106ba05bc06885650c5a026405b8a2b12be289c50f8a25139e234c36b82ff008614b425280df074102de05b896712ca258c1a788a4816f0be42e18043016e02fc09987190e3a1fec0e2837b01b6235446e88df02070c9423940db8962040c06980db02b200341d18a41041e28ba05bc15f14aa28cc5298a5711b6149c19280df09561b5c05c80b7201502662d885b31ad2102c27c85170a3e0944150816f01a2170c10f83490dae026417c813102be010c0e5874d1546089c7fd8133064a02fc05c891682630be410f85c30b5e263c459838d135902663168099130e26144c188ab12fa149c252843b064a037c7d18137090102660af82ff008604c436b82a106ba1c7c113874b06b207241a981ab01310d260688349168a2cfc5a1898912222c64252843b0a460bfc02180bb01be321c1d0c0b70f510d2610f8349136e26bc4da88b9069f10ec05e8e2a86930be402181cb0e9a089c09980bf0172250a128c16f01a209445e489a7166e2f2c1a48bc684a30a840b785c304a2034453a896d15522ab43b482c9155509460688251069e26044d288af131a0be41c6434f82be0bfc1a78b33162a2cc44858183094a02ec0e2820e869f0bfc0af86d7069e2d9c5e28325017e16021a7c15f0f562da45b28349817e0b2621d8e2a84a30d2410f8a4b146229244b088d9010f037c252808684530d9c1b68d6c810b00f43cf4047808e195c30a8d30808f0db41b282a105920b0c16382bd0bfe16b42d885b30b8616240b7861520b618cc2b784a3097a130c20586890cea1a0430786110d0e0d3c023808504522cb459b837b167d08a6128822916c22dac1bd8b7884a3293c52b837b148908a610f822917422e3c1bd8b928453090418c8cc9045102160b0891d122224a41208cc6808f0944023808507420e9431a8d7e874b058448b891b087633421d0c2f90a5a0e8410f87ab074a2d2c1bd8b4c874b1b5c18f874720cd0e8636b83a10d8220144038213042e0e941d4c3a909fa140452a43a9949a13ec52443a58dae1ee40198417148e177450c43a1863e0c9451640858a5a1b5c1a986c1100a0e840428a29144613f420b87b8874305841b7c90b06f62432042c21f0a5a0d4c36088070dae084c1798907003e02121a9c31f064a2c42042c52d0dae1b044008807038a084c08282f301be2c42023c6d7008e087c0428b411666243c590852709fa105c0b0831f05e60dda023c6d7146a292c2da88dd14b20c9420b8161008d021617c821f06a62d3c5bd8919063e149c0b0808486a71b5c192835317462e44492852709fa105c0b0837686a7090475f42518dae0d4c5ad8b29176a24c45c68a4102c202f410f825086a71b5c296835316262c6c5108909064a0bcc10f816116a90d4e1b78a39145e28fc1a98a4286df0be410f83a106de2d641c6892e87432d74499838d82c21eaa1b7c52d08763b74668863516920c7c042434f869e2abc552835786f62ae21a7c34f150a2a745398a9f15220d4c550434f8dae0d3c4788ab514262aac55d8a7b02c2007c28084170a4e411c2d4434f869e2aa45568a87152629d41a9c43b0c6a090478c434f8a5a1b5c20b837b151223bc55b83250c6a058427e900a862b1e3418a434b8c06166c81743458b3a1f6a1a1c59d01d90cf61378f9720760d2c313432b8cb219541998efa863707a41ee8fd6862b189c583869084af0d741b2825705d90c262a1875e860714540f642df84c6322a125c24b05be093217ac26320ee092c16fc2cb04f20e22168c25f056b0934183824a8567133c7b542af865a0cdc09042a98d4e0cec09042a7826a032214cc42f0b790a162cc87a107b607a462483fd075216f2122c29d032a076a121c35f0512069a0a5c611029508a6178824116e608963ae82d0843b087c17c8358843715dc2b783e0841f0a9c06f810283a3167c0e8420b860a0e920adc539084607b209dc13b098a3d540ad40918b1602420a5c2e7049a052c12742038c16111c22284dd090e07b20fcc5430a8e337a0d8c12902460c2461541af94be0fac56f8386830307cc0d8414d87d20f341db414b856e36045fb8bcd005d04fe1218245053d04de3b78800825f0cac375412d9f06033208bc1230ebe049a089c09d00a1044622c8ba682033e0406540f9826a4162076c1a507fe414a075c24d187e00ba06ec61120460eb423340b78ab6155464c40a78fee04ca04fc52d0e2d02661858572812f08ec15c81da812b0bd406e8ca2810f02ec2828a8f010d024636285a10bd1022e152817905090226208802c810b1b5c178867d16a9020629a80610b96053203cc4130f2901ce16f869d0672093a02ec01b054e12d40824057865a076a02ac41f096a006c15680b9180500fe5e0835306ae12840834037858e076a01ac60508b21112019c53108221ee2018c15f0a16126c1814029862a0c44014803114f200cc42a8433085e00da019c03100520c4418a831712d20c2c538836505de00d4019854f00aa29cc2158425086229d453b8a7f007e14c4295852504522a0c53d8a7d0d0615d45848a8114de0aa418c87a680ab0bbc1b2831706220c541858a71005200c401a803312d229e42828055010e1c747f5805d14ee108c02b405d805215a4188831506ca0d6c298852b0a4a14cc5418a7b14fa) (ReplayFast.packedGroup 6 0x36c1bd85210126295c50d8a2514220be410b80bb06ed036e25684b511b502ee28083a9146614dc3d585b4816f14840498a491446286446c8a47141e28c452784ad02c2104410b82f90f561b5c1bb8a4b0a6e0ea204ac01d098e1b3c1b685ff0b1a0e8a043c01d013208ec2ff85b30b1e025202ec05d0b6228ea02ec01d2082235c0538a3f0962058404c8501010e17fc2ea85b30ba6175c02e40a78c36251204cc2c30c3a195a04ac2c702ea068202eca0d147a291450b8a2111ae14c420786d70652085c156805c810f0d7c10a836d046e08c411e823b179e19b43678a17141a29042b384a30996288442688d7055a0be40b1841b0086291402cc5d30cdd010e36b83290a5a0dda00ec62d0c7e19142c585930b22191c2ff8215046e08c411e823b0b62010c6b882290cce186c35983a303da148400e8059012602545068a21147e29145178a41109a0a8c17c85010dae12940b18086812b024c02c8521082e0dec5088a531466295c50d8851144a129c36b816305460be41bb87ab0752172c29c8a50812728541928321143901662908a3b1492213c5118a19149e28c45258a0f095a058c20f82a305f20c8436b83770f560ea42e58539148d0076290816f042a025404c801d00b2024c0538a6481270c9436b85210a020dec42b8a9f14c6058c20d84a520161ee42e587591536022c2a380e7138d0166552837b155d0076290801d00b2029c576405986f61404152888d165a2eec574816308360be4252832102f233041bb401d854a148436b8325003a0164280837b10c621c4445817905f2129465e83771ff60f3c35d4059814e219200ec3250dae0a942908059012600740538ac2803b00740b182a505f21a940c14093814e2b8202cc1630a0201041bd8059094a2ca417c86cc80b3010420d81630ea61ee48248771043a024c1e88ac100b2017c1d782011649026604c8b1506f62c4a04cc099150e0dec542409985560be405b809915920dec56340b796c20dec5b54099813221dc1bd887881330ca436b816305263fec3fd8aa31f46071c0f98ea4812b02545bc8a8916ca2b3443d8b170dae0be4020832902c60aac366409582de02540538ac4812b025404c8a69014f05e4752409985f23a940bc8afd10d20c9436b82a502c600740c18ffb07662a8c0c881cb02f201045754095854a2a745db8bad11122c9c17c86d7064a01040b186cc810f106c1bb4071803a368a02ec2f906ed010e2c585ff047608f4118823706da191c322863f0c5a19d435489db0ce2130c263804300e2294c5198a5711b628fc50d88510a5a037c190805d1fc61afa038c4c3098e018c01c81711b49018e03183971111018e00e8019125d011e52b817916f1010e2c585ff047608dc322804305d20db4354867109861ab47b289db02e2018c09685ae8087162c2ff836d0d5219c4261823b046e191c2c28043049e05c435489db0bfe0db433884c30259010e3548171174e16ba014c047005218246984029808e18b46b88d310b0e1804306860b0c7618e431e89db0b6216cc11485ff0b86021c1ad82ef06ca0c2c18b86710ace128c26184c701a204dc04c8029008601c405f80bd116901c6725807104822e341bd8b9080e32d9c1bd8b5a8087323c05d80bf00e20dec2828095154a24d45b08043014e083a04ac5050a5a02545428b4900860c7c6a48132812b141408187ff10023e7c0e281330392010c4744071817e0254038892b01b62d5a04ac93d16d62e4c156820f01be0c641208d170e1901c628280bf0dae14b405b8a87122a2d2c156831f04423e8c805809510f21ffc20889e31f3e2d8c03881330076350205bc505017e02dc08140bb81760dec4d388af131a02f406d40bb9346262c4cb815f115900a6647831706160bbc014813101fe02ec59b837b165904c6599837b1651026606885c30262026459d41318b8604c44c789ad135e22cc4cc815f8546040c19280df048220043ab82828263170c0d5815f0172089c098415f82be24bc4a189391246105c36b852d0a120c7c80542278b8602e41138bc701b62d92113c0b9055a1424021813306021c7400b81c5034e2dfc10786d50016034c0ac89e6835725045ba8b9f017209047234137862e03440b781370b5e2cec4d681ab128104de18b80d106160bbc09b80290132323c11380ff931226044bf86d70a5a0d4c07f422781762cdc515891116322cb402182a5003e0bda05dc5050a5a0d4c7d187ff10023e7c0e282270176072409980431629089e485837b1211072605d820e813324345988983162e2cfc59381610a120c9436b852d013104de06881370b5e263c4d789631166266408183250dae05843fd896f043e419a09bc0d1026e16bc0e48a4914ae236c51f850900861b5c29680b9205507260af821f0356250c3d58916835702e4716413782be03443c681370b5e04c209bc8e511ea23ac47788e90dae14b419280ff8a02026620b900a810f08a42ff85c30b66276c6b8862d081635a427c856f0a2e147c5c4867101a205bc1508099010e229c47888ef11e61e341644087810e2af44b88a7b15762a2c19282fb0f1a149c7d180b781fe1ffa043c4ab010e2a0c4b48a6f02061e3405b408781a2021c4b789730d220b22043c4ab05f61e34715808702632a2406d8ab8810f021c21d8a8c81b7040c05bcfe3041d))) (q (q (ReplayFast.packedGroup 6 0x2a8c08381cb038e02e401d81ad0f8a26644c7830b057a015a019c01f096a0ac40b080a7013241040198b31167e2ce420b86d7065214c40248055010a0ddc20c82ff05e604144c18b1f01a6010c08c89df1675015627e8509167a260c08e87c5163e00ec17981ad0119012636b8161016a03440838715038a0d643a782f309fa2c7c08e8b3c806712d41588161013200cc0e284190092017417f82f306f62cbc4c08b1d0822021408e84fb166900ce00f82b10ee612d408280d3014e0264019831700860dec59980df0da62c544ee82bd017501261bd8b36808712f424f849d0c6614dc82f403386f62602015c099014e010400f802b00662b141bd8ac28067007c25a82b102c2029c17c8da300722bac57e8aef082e1b5c2988043020e02d405c8977062e147c384803b03961d3455180331ff613f418f8afb023a2b62021c6d70e2a071410e874f063e13f42848ad915f604744bb4039a08200e417c80590e1e2a8c03181ca805712d40b0802a8083007c25a8161043e0864015ca6914ca299c5308a6d00b2105c2808419010900668208019043e08644704019814e410400c88fd06f623e200cc0191b460e7c7644019814e410400c808f11d50066053809920820dbc82082ab05f23a940bc804106f6250c48b893f0dae0ca415e802b04263fec5e7879b154600644a0404182f20be41559041127a24dc48a86d706520af401580711ff62f3c3b28aa31276006604481f1038d005e043801d013200f42d9816f012a029c2d885ff0b1e175c2e985d50036410400c801700820aac024804311ee23a44978935125a24ac17c85010a62103c0498cbd00560152049c3290dae410402e83770766128c0c88bc300ab05e44894049843e0864531404382c2410404c80a7002e01041558043175a2a645d78ae100b20be40e2805c808705848208099014e005c02082ab008601640e2804915c62ecc54d82f900b9012602c84190a0212c40b0840f009202145744049896205841558049010a015455240858dae14c42b1404380722a74021806380760004051404982c210640248059176e2a74194816480b312c42d440498dae15742d48bb680832c9c4848ac1165a29cc5928b2309620584158821906521b5c20785310a021ce42b183770ece106417782ff05e6041c4bf8b1b016a0d4408e803b165600fe1d883d080330064593837f1645006602080590032087c0244019953a215c5528a6315362a6425880bd0032017c20785310a0200fa024cda302c2012202ccadb0076016410f804280b32a741bf8a9880870aac17c81cb0e9a1d243a58fcf00862edc05e82528087058436b872106522b945708ae30962140420785310f71010615588f711d224d4496892b04320ca417c86d70082205c56d803b03962a8c66a8ffa8083103c10c82ab02c6017c0208145043900f600d8095010e00740538099208216142c1835f042a0d9c1b68237046208f45e7866d0cae05bc01c85670946335402c8043007a0214155806311ee23a44978931102e24d419482f90a5a1b5c10985b11256106c280856280c7024c024c04900c5024e05b80550126215a05bc2ab176e2b9454e8bb50dae0ca43aa82f9043a2d6402e87150766041468c8190812716a40e28055153e2a9429686d718d616c454c405585560be402a408580b233545938909165221c4596852d00321b5c04280b506a200ec2d88b23083614047d7408580320ac408381c518d616c4591403d807a018c0428f7912110216155804911d2205c45680bf0a0a0212024c2ab003202f4446886310ae1b5c19482f91fb900f601e881710e2012442b403d81a2024c05b8b27121225fc15882ff007a0bda05bcd8f016e267c05e88ac816f02fc0a1409381a223a45398aa514c60c544b586d706520bec64f408f86f623ba038c2ab127a23ac47c83290439010e00d801d20820264053809506da2f3c043823702de08f401c866d0ace128c0388237047a335411882150b06010c00f808f009221d42d8837b10e5023e42e837b0b62216202ec6d70652023a024c2b105f20154434901d017220b40de8d9d035a22040248119113620fc167889880ab02f43a885a8808708f41188237042a0d7c40f8813103a203c40882ab05f217f433785b11046206436b852d0652105c280837680370254043801d014e0264820805d01260db411e8bcf0cda159c00d816302c2203200dc23d046e0d9c10a805506f608541b38237047a015400d85b11495006e11e8231046e08541af80db0b6217f45118a1911b2283c427866f055a02f417c841f0036293c1108043059e25841d4811b1381015606d88db00aa16c4524405590a2006c20f8a25055a28441e480411806015405a896300a60d42049c01d2082029c043809500ba036c04c85850bfe17542d885b30b86174c2eb80930ade159c25e80b701fe292452b88db143628945288a1114a6105c36b83290a5a085c156838505f2084c3d58043100e1e6c51983a90d820fb415e8675075e070427b40ffa082029c05b80db01320dec5118a1911b2291c5078a4f14960ab405e821708220be436b832900861eac0478505146207144b082bd0daa0c5c4e080bb866e076a05bc16111b60dec46c4093a082029c04c866d0c662f0c15086b303da02dc05d809302c20dec46d40bb8dae0dec52b4093882e) (ReplayFast.packedGroup 6 0x13f40a486eb0e4e02cc112415b9f1a1ba408c414589e20ed20a1c3d707a607b209fc195032e076a09dc195032e0e7413681da826f098c83b4037846600da099c4750f5d04c60638c22825b1844127869b0d2e168462f41198e8a1fb452d410787d62ea47f6410587ce0832081c27d059a0e22080c46b056503fe27a812881df12fc04a40eb885e0252073c1d90cc9037e1f481f51f21036e1f5873081a31844127869b049a0c4415b81da819f33c41e283d703d9032e1fd81ec80c7018c06740bf8c4a18a42618bc2817b0d7c15440bb88b61f92015c4f30055007631c801c81730ae412240b58c2604ea053c2c70345023e2cd808e81470d7412140738c2201ca04fc50f02b502662a49004811f180c7ec408d83f60742045c1f107ce05ec7d983b6811306a41178949042102161ee8052810310d414c407988b6006a02fce9304fa39f202dc4cf1ed9006e7fe80850036180c354862305860c34053404d8a823f52018c42302b60a441a5402d827e0a7c196829680371aa42cd85b91ffa180c31182c3003619b48208031005a3eac026402d85d21aa42cd85b9010a3ff4301862300360b0c016866d0aee15bc34d84f520460ce405c4031805a1aa400d8ffd0c06188c82082c30cda166c2dc80310d360ef402685890bc60a7c811404d9ffa021418686030d52188c161821b03d201340658270806300b430186a90c463ff4161801b0cda159c199866f0bc60dc2016c6030d52188c7fe82c3003619b42cd85b906961aa42cd86030d2a3ff40428623058613d41b481e30435006e354859b0b723ff4042830d0c06188c1618667005a006c0ed86c905c61a52016c3d307ae07b427486c70695006e30186a90c46166c00d808f0d29006e301859b0b1200b400d8085046608ac0f081e30c061aa431186670c5a166c2dc8ffd061a0b0c33a863f0b22191c322834b011a138c08e815b05d20f84138840d016a00c45f28bb917ea02242568792806305741238965134226a44c889ad136225e44da82a5095a14cc19185c90bed00b600d808503c6180c35486230cce166c2dc867515ce18fc2c8864506960234271811f023a056c1f089ff13ea255c50189ed140227ec20686dd0a6212b4018401b8c061aa4311859b011e3ff4042830d0c061aa431182c303c20ba413880b5046a08cc11582150cce166c31685b90cea0d2c05184e309da04740f6815b06c2103400d86470b11006e04584a50036016c05e8099064a027c3ff88030a0e1e1405f89ef13b227dc424805f0b9600b202dc4a502ba14bc07380bb16be2dc45698b8510fa2e2c1c285cb00b601e200dc4a5010202640ae852f01762dc4569801b1715026604c894e8103020405e8325013e14b425287ff1002141c3b78483017e27bc1c289f6817f140c35140bd9412091c4ae4081894a057429783230176052404090450a0a19041a6872e811702f429780bf01ce0c8c0a487290e5a1d5c402809f14ae022c57e40bf931e091c5bb40bd92aa091c4fe40bb8db2140c05d408d811a10ac82540bb8e72141c35140b983d60f8205bc6c90cd9029e2cd86a90c0608dc1b481db0d2a1b2c36485ff0aee19b2051c59b0d52180c34a811f06950256287853703d9024e36583690d29023626383a2810326ac4de895b12f6264c1928080810b166c30180850b11021e80385fe810b166c35486030c46021c34d86950c7e0212043c6030d52188c2cd85bb1fae10b404384cb208218fc046834a810f02541718ffd060a180c35486230b3616ec16181db0bfa021c049834a812b0ba47eb8ffd0c061aa4311859b0b760c141618271012a17f41b4409993ca27844f4852b08221b640184095885a41cc2ff40938c7e19b42b38fd8811f18fc2c4408d8a1e13b40f640898a0a140c4d94087823a032a042c59b0d5216ec34685d317c5020e27381ec80eb0b945cb80eb037d01c626f84570885018e080844480c3096412e81da80bb13cc5d387b305d2408c3108b830d2e0ce42d087010325016613184590199015e7f681f520de1cfa02ac60b089101266af80271891011e32d80ef01e9010e0f88f77113d010609a804e807f13c42b583c10b0e0fd41f884470892045c25c851903d900f67c98f53030100e613e817c8067182c69d402b85d619dc094807506762fe2014c2db0d29007e1e68e52803b190c342824e80370c9c040401984f6386a00bc0290b06007404c80a7010e025400d803d0bfe17542d885b30b86174c2eb858d0b1e05bc00b8019005600cc0418099014e010400f84b50562058401c80470dae0ca40218aa91562105c298804906ee1d4c17d82f10ee225bc54b87c5023a00ec01f8ab680930ca436b84fd0a122adc4b7811d152e046c83389cb208a018464840438dae12d40b080590e2a10641ac82fb05e20dec553896d152610440218084807312d40b080a70132410405a80d1020e071420c8039008f0d5c557403980ba0bc401c804715262a5420b85010109011e36b8047154e105c280874f0a4e0474559404788220214280804389f60474556403995522ac454b8417010a13f408e8ab6806700ac04c80a70082007c25a82b102c200cc17c8ea51b4605e401c804700ba010c0e280b5020d011e053804717a60af45e7865717ce1ad41c281db065a06ec5d081ad1d5d010e17c81610dae0ca402e8d61038a)) (q (ReplayFast.packedGroup 6 0x6408c8f33205a02ac729419f803205ec0cf8f131e12040c79b419f823200640cf80211e65067e0bf8019172a1244744417f803202bc789417b8032004c77b411982320a8c27881a5012b121404a4165852e3992097d00905361142076c4f101d9046600c8ed281c30064702407d84721fca033c60508b20cf200cc011003237ac00c807d00ce068c0548de281b315b45a840d58e6a1d0c7ed407d803202bc70040198032036403e80d5050e006203ec12f0516035400c859b0c1e3f1c0b28f230232034c03e825d01c208f47c38ddd0f1205320b2c12f003202bc0b28111046a02ac712416580223a7a097c165025e004473f412f82ca0a2c06a80190cea10e4055812f02f6044411a8e20825f09f41f481f71ff21cdc39a87331ede1f041068bfd0b9e13f4097417b846a3a720b2c28b01aa00642cd80670c1e3f1c1408165015e02a403e817e82cb0a2c14080d50032166c3078fc7015e3c8403ec60f07d207dc14f8f7f099e1cd43998ad7088e090437f8f6f0f82122c1c9838f0272019410685cd00fa0f242f984368233004474240e582e60d1c0ba40d58232006600c80670042019c00c80111d2e068c0548e588033006406a848f0022039401a8e7f02bb004412340e58032004474b40d58022035400c828b00ce03947428e871d020fa40fb8b0d0f8e1f247b78f8d033e063c6af814d1b95039606a801900ce0a2c07280ab1d363a6470f8103205a39ea072ce9d1d42071c74f40d581aa16340b240d58b1a057478e858d02ba019c1458f431e82040c1b98f0c80330a2c06a8019091e02bc0728035015234d472484cf053d039669a84cf053e3c8200cc0d501a6019c14580af01ca02a40bf81f7041e05ec7bf818f20760062107c3e90e6a1ccc7b787c117fa173c267862b04ba1af412c417f9c9240b481e8f991e09039606a80af00ce0a2c07282811e4903961b9903d02fe1ccc3e08f271e4a3c840ff8f0681c30a0407080e51e450596305837081ab1634057815d1e39019e033812d01a903961f48fd281ab019c06a82351cd903560578ebe816b02a471440679be60a8c1078d35099e123c5f584ef0b22184c145817709ce039406a8165035202d403340d58c260822033c2b107d207dc03380911cc9019e1dd87891f0e019c07180d511fd083e6f982a30c260a2c154829103a23b8c10784cf1eae0aca107cedf041e3b92159ce2d015239b20e8c58d03a10ac671780a91cdd0ab609b82df00b20b7415d829c85533ba4151861304120aa4155c59f00e90aa67738eeb05063ad2151c2a31d7d0a960558e1685470044150c0af1cd9071e1f481f7038e3fe214fcbfd0df61e240708ffe8517004c14541d385ca0e2c6c281d30a250a1e2cd861309e62e54174902318be1a720b2cbeb0c260a1c01a84550ce230740b2428b80220a2a148c459006a121414842938b4a01d2148c61305be098c7f2428b85260a4473c80a9034638f2072c07508ce2ef467e828b0882039212cc2591d0d097612e8e848527004c77880ab052638f424880351df90a0e14181f508d638c42034299859a037a14bc60705e909c62b2827081a301cc06840bd86ba02f2067c59d019d05862788160850b166c810421980920a1210ac219042904c61878130850f1834143402d856e00b2149cef104f702bc73c425384f6094a03acbbd00ea0cd45cb429180263a92141c3e905061be402b427189be09c482942838c6e1f0c0ff427b815e02ac70c42718a32045a12ec0a91c9909660548e4e84a739d40548e3884a3159409e84df022d09360048e8c848f02bc0558e1e848b13b40aa81228487145423042418d26013434d42298c1208a211ec13509e62e5438d87b101ee0c22015c2eb09e600ac5ca423589222e52119c2eb0cee1ec481984ed067619e2117c0ad1c8d08ae2bc8cf7054d08a62c88588844f33b4026834a80571de4015412d972a13cc02e87b320460ba42a8812d056e1abc13b420d87d20eda080c62b020200d208cc58d0d3d02461068118802f389c5ec827902fe07bc04885f1084e005c2018539080901862cd806084430e541108ed6844b02cc0588e668443088410c821e8443085410fc0b31d7d087605980ad0162386a10cc4f51f560ba481c421787d621fc08c421589ea3eac2d382150c220ba410b85450d39085e81182e90f7604a210ac4f520460ba43e8406180c217f481041198e6a1d0c08c41bd80fa0192044c0890379084e3548276841f07dc203420d9ede0eea02dc62b00b600d20a4c27d0291080e5f5905300b711ac02d41fb87ca3d3c56e83ba83c707143d741d98c1a0cac12741d18c0e0dc20e5c3e71f35072630286ee838f2d1c39941c5899e11ac0d241c19ea200e20ddc2fd06f235da0d6c4751ed106ae1b28fbc8347097c05cd06b060e35f2051c2610c0e0c4c05f80a3051a02e4185824c8343099461041979e9e0f943ec416388a6058a0c9c4230605064624a812883070d7c1b382ec83030c14176401984f63f4400c41798c16111c1ff805482df163c0ae408f8696151404741658ca63eec32e41638c16080c272844682c333642b540cb87e6032a01fc4f10ad60f047ac803e82bf10bc7a4403f87f200fa04ac0950b3a0e641e140958b3a0f5c1e9809507b105763028370829307c45038a5b07121cdc1798735063a3dbc1dd83b70a52) (ReplayFast.packedGroup 6 0x39fa0dac1110355035e0b380d68053166c01441b18af2131415341af81c638ba0d5c0e31d9506a62c7869e804709a401140298d5e00a209bc01b08b611740a184e9026d065e0aa84f683270bb418281aa82f302bc0548e4482d30de42de41639caa02cc72340e382c600642e180e282c7083476b415b8622084a0a6c167007d052e00c8ec88293004c76440e39d920236046805b01c604b630982aa811b023476f40b586fa2e72046cebf025a02d4071805b0292167c07a81dd1292023410882311be605340a58da2829b0e7c7f3836a811b0524002808d03ba02ac81b8e2c829305340a4814b815e07da0a4cdd31b460f341cf836a825b3b4c071805b028a072477040b5825a038c00480b4825f0f341f7412d80163b4c02d80e307063b840e481630769041e273840081e713c40bc40e39dbe3b5c12e805b01ba038c12e805b01e61834155805a81e7041c1f2859f01e5041e76a86070555038e12e80e3020e016c2d583af047e0e0c0b480be820f016c0a583eb0b5603ce03a8b970c0e07bc774847516063baa071cdf304ba0ebc14840db838e3b5a069c0091cd902562b7856709ed00fe06b803e80cb056c048878103c5016616f803501e6016202dcedf1d62019402d812d0291016e04a80d304b201940a4820300b6036c0718ea908b208f2071c6130482071410b40db840637a46fb84590325016e1f2812f03ea016c14790270596041c1ba80e31cd9016e06d82831ce202a4719805b1dd1036e7398eed01b605063bd86fd044d04be1018de9025e40d4147859303b2187c6fb412f84060e0c1d7820107ca04bc0a08df908f62f6c21f8df70c56064e0548de08293034c12c80b500c9034e0328259012a034c0a48df303ea19d41f28439172a11ac0838f6d0dce3d3c0cb831f07961dec3758fa082930e0c12c83af012a08041f28065001e06a40a4861309de080c09781af032607d41418af9046a3aaa0d7c6131d5a06c40e28240832737e413f8dec829b088c02d8df68293000c06983e50292015426783bb0f123d747cd8d8b1b520a646cf414987ca05240da805b029a37dc0d781931b36040c6cf41b5844606d40fa81fe829337ec7638eed02923ab20ffcd9f1d8a2db47cd41b581560b34107414d9baa37dc1e6814d06d61e241cf87bf1b5207fc6d3409584b201940048001016a002c04a805b1dc102561f2824b047a025426781f3073e069451b846b04f21a2c0da40b5816a016c1508ec2816b02d405782a4816b02d4733427f87ca07cc12081c5160509862788447089212e424f853f0689096676981bd00c9088e6f780ab1bc106f60a281bd1dc108861ff844882c313c409a8cc5024607e407b839102c1083e7198de100af0fac02b41bd8c0a0d52032c0651dad06c61078eac80cb01940cf41198b3a051a032c00300c903b67e284f5036101960328eb31db203b40598ec1001e3a9c0568e2f1dce0a5c12c40ed816239ba032ceb100ca03b414581190446368208cc3e5073e3e6c1f7877b07920f343a0878b0776133c0de8e6b1ba202a408c8e2a837b133c11080b1015a13541308e72823315f43de87b081db0194004800f01da04646d08d8b1b3602b40de8e2c8233002400783e51f361dec37e87410f1609fc08c8df084ff0f947cd877b0f160eec267839f07de0f3405684d51c5a09847568eeb052e37ea130c7b3159e36e2076c0650012368c1f280ed04c206bc6f880b31bdd0196140829b00ca36846f88e6b07d609fc05481af1c55019611080b11b3237a41cf83eb03ea0e1c0d7877b1b921bf4032429b85160a4611f8383001602fa145c2251d7a02bc7354281850209720d7c1f5073e06bc7cd4281847e0e0c00780be837b0a5c6d241af835e1dec0e186fd037a0102130c27f0166367c6e782611bdd09fe6d08dd11be209861cf807f07d607d461640ed81da3af40568e2884bb3afc0598ed684b300246fa405589260152125c23d04830f941dd87891ea21a3c37c8f4c836b3d3c3bd8741036a07cc11ecaff1cc508d61258b530da22bda113c7410f160462111c0b11b31088605680b11c2d083e10b8dfa80cb01fc03241ad808201a4819417f9f6a019209bc0cb078d03b605580b31c5502fe764817f1da63afc75280ed0442088c771820d041e3b946f98cb900023b842678da30c0e04dc16f8263035a0b2c05f867f0ef5083e7708297026e0b94758420d815a38b20c9c1931b4d03b60768ebe8327000c73840ed8b4603b476b417f9da63a940bf8ebf03263ac42d5820f00e9064e1068192841f181c770420d816207de0018e6c83273b7c7648da3032637cc0e3c009033f02c4736419387d63e6c3c08ee10c0e056a0bfced31dae3afc0bdc4f10685058e26e84e50b2e050c2bb8162828716740658143078505066fd86bd1bf104665fe83e903ea05047f640e1815e3a3202fc27f00be39da04acd8f0152366201fc60f172a13cc5d3859b1efa1ab41204019801a00fc00c84f1012a069201fc01100320464278803f012a337c224844307ea18140c9811708aa340415f8175061e09d204ac0950033006407040d7972a13cc11340198032035c0088e8881af035c00c8f3502f6182c2c886ee82f700640bd811902fe184c0e340d7803204640cf81f701ae3cca0fbc01902f6067c3098119038f3ccc130824b1e11067e00c8f13033e)))) (q (q (ReplayFast.packedGroup 6 0x3ca015c00302ee00f40338f1d02ee00f4033822300120dcc015405f891a054407e402b82ee00f40338f1d02ee00ac01e805f00323c34797803d005638440fd8f430066040c7a0407f83e201fa053c45904de00d407880cc80bf00642788015198a017c067407180e2147407b812280bf13c424681f9088606440948123065a06aa021c1cd02e208b40dc403d86e6010c01e80a70002017c010825f02ee05cc07282c50572032412482cb0e7a04740f98cb91e7d029e01e805f04be03840108e1080bf00f4022c0211e1900f6053803d001a0114065403d807a000406580a7008b046413780e11c1100f6053804302ee00f47808f0f1b5a017c6ff80091cfa3c5c81d818f18e2011478c405f83e2062201ec0a7019604ac7958043001200ac79d8f972076070c0c78177007a04cc7f9805f02fa1ccc3a081a11b620e7c08241a1859a06ca099c0af1d1d04ae05380cb008600ac08c8f97207609bc0e1818f01c2383c01e82cd1c1606cc7f9873f0382383208cc0a71e75032e78580a7843202cc0bf8009041d01167cb903b04de180408c80bb0b3a164419e80a708ba189400a80cb0b6e0f0a021c133004204cc7cb81e9008a3c54099903b031e01147cb81c30256010c70480af049904ae7858045838a08640998177043e135405982210342376c7cb81c3079a01144a3820f02560b2c1bc81530241088681d8f97038609bc07282c5019204ac6ed8045879a0114826421f80563c7c09982192076063c7cb81c3008600ac0578e1300123a6a10cc0b31e05071679880b31e2504ce09981c5042f097c63a41ff826a40fc3d841d184d607940ba41339e7604cc0e880b11b9907460998f0d038a097c07080091b6904ce78681d1038a097c0ba81c302e6063c1e681ff026600ac0588ea083ff07441e68f0d038a097c0ba81c302e6063c0ff813389aa04cc4a3878905963d44124827902f907fe12f802b01c2002470a41d183a202c474541d19e1a071412f80e10012381a0e2c1d11e3904de0ff87a100da3122015c137072a04dc0d18137005608640bb81370c1e07144dd8217042508660e28219043e04dc0bb860f1376085c78e421f82ee04dc30789bb042e2e54235821f044209f410e8e110012088e0578e96844305dc10b8f40843f04dc4dd81770c1e085c799421d83e2281210cc137038a05dc30789bb1e1a085e22c803504de189c19e873b179d071609b81c5022204dc109c0191e5d07160e28137022207ee79980b51e7d035606a877f1ede07ea0e2c13702223c320c4cf991e2d04de09b818905ce2e620c4c137038a40b478e4137831204dc0e2871102ee075c78e4137831204da108c1db06d208360a99032826f07147888137038a05dc78180b51e36083478e4137838a04dc108420d841a075a09bcf1d026e3c4a108c1c51e06083e78e8e0104de0382106c6c50c12166c7cb826f0d52078431286950cd20da20e2c177038a08340eb80b3015e0044748420d8e220712101c1df02e107161b981c483ff08643d08c4918a234ba0e2c177038a07440ebc603207609bc354801b0c4a116c7f780a6838b07140eb826f03a1075e304859b02ee05cc0ba81e703a21aa400d862508b6029c01b86c906961a5416583070e7a000c0f984991c4e02cc79c41d181663cea0e2c0b31e1502d61f280d50efe3dbc05a8386835f004404841ab818603f20ccc23b034d062630882d082ff02cc0e241659f1a1562099c4d5077104167968e950cf63cf2080c2e103b503860ba81730386063c02140238c06008a02cc0590559017e11f805e8147066405140bf8b364062048c0b301c1005e6f981011dae06d400b8ec91dc202fc048821f03fe038c0568e2e812302fc7708091015a02c40d7801102c902fe77081d10123004411240178202005c76b407583e21f5a00bc1b51dc202fc03a801701660244056810502661df40c48475011a16847b584cf03ae3afa082cec51d6e0a5c719409181ba0bac762847502661df400d8ced0f3a112c267843c802f3b8405f8075011a3b843628017099e0d2a00bc6c50b1616841f383af07060eec7b5878908d63d4400b4075816601d40d5860702fe02b404882031d7102461f3810509aa024475b417f8356181c149808c80eb02cc03a80ad02fe3ae47638203852e38d20bfc60107ce135475f80911d6101d6059808d0b4a01d475f40bf8706052405980be81cf0b6407340758c1a01d203fcf9b00fe05fa0d5cec7020a3b12080c0191d9204043028ee0820302340d582031d6216940808589028a3b4a080cebf015638b40808ee0840706ac309808d05263ac20dac1491d4906ae00c8149041a0234751808d003206ac1018ed1036a3b32101c0190872083c7678ecd052e00d475d8493015e080a107c01902063aec14b8ecc841b052401980191d9208341078ebf1dc23b8c752827d07120b2c2798cec841f083475f8ee51dc6040c752420d847e006405f8ea500cb0f9c3098064840739ac00c8e68840309c40d29053022e031c7be40a1814201020ffc60704c6119a0cfc53d02b105260cf8149011a05bc770419f801e067c76b41f795ce3b820bcc21d02f239f206bc16f01ad07d630184f51f5607d40b3808e83eb163c2d1858883df13c40e441e394ba40c42bc41d98c0a116403141c98c0a088482f41c7824607e408b41c58162) (q (ReplayFast.packedGroup 6 0x3a60748135008203ec03487f31f6e0d7c7d6410380ce040c10b8ea4822b15bc2b384f7022d04260ac80011139041e09a87b1206614f427b856f0a1a143c52e805101d2009444e4103842e0522015c57914ba0b0401581e31f960c140d640fb804a010207bc5a5188606fc16c81fc81c7078c09a857914ba0d6c1828f750212038a072c0091bf9038e093819f0241036e2b2850d022d03660558e3a81ab035470880d9029101d67e1837900ea05c206ace09029238440588deb01aa02cc70040a38146052206cc0bb01b202ac6f140d9800e37f470080a386260a3c14480a3037503561468312819707440ff40b5800e005a049c17302ea079c09f408b85820b140b940898ff204ec101408381c63a9a040c60f01023d7c22340818c1e111c56b8f63027101d609f83790fa5019e11f804280b316142c1902480230164003858d1d923b5c059801080cb0dcc752405980ca02cc2c78ef100ca02b42c78e3d00b23a92032c58f1df1016612f85850569014e0038efc80930f9423b40458b3e07740448040808700fc003800d002d00fe008803d800e3b2201cc13502c213c40e340118022001c75f402b826a000400481d8803f01a404e8083024500460088177000e023400f802b01b6005a015c03300b1007e00380171c5a02a406940119dc2001e008804506e6001c021803f003d009e1a5833319d9007e021801f0056032c01e8043003e00440138605007100f601e804301a900f603380108073000c1304011802200e40158e52807300e400c81af00a500e6015801100a600f4029802b002205dc013804900ca357c0c780470102024c019808b00721ccc3a08e5d1c8601d46f140938056004402480471ca200ac72180b51cad022e01580111cb502060048053005600440578e1e80930dcc0248053805600440218e46800f010c003401180a602ac00c804300560042029c0ab00a50196032807e80a7010c0298f1280cb168430186a918ea357c032826d04ce066c04980e480ff166c3548c751abe07a403f85bb04ce066203fc59b0d52357c0f4831b0b76066c2ff40658b421aa463a8d5f03d216ec13385fd034d014e055806500a6011c0298081008601fa040c0431e06009c30280430152357c0c7808b1c020594040408b8086002473f408187ce1e043c787af1af60eea029c0ab00a601960218f1080a701940218f1300a601960218373007d014e1b980431bb60f3400f80431e06000470083e703e2022c43683408093010c01f402786e6014c0248043005631d46af81e9033a09d41878027009d014e0248043005605dc63a80d91abd0126021803f1e39011602481371892357c0f4859d001a020480840438042010c01580ad1cb1010e79d861300a603cc02282e503a630fc169804303b501160228021042501160bd8045004200ac72c8f3300ca384405480091d2d03ce12d82d48173076c1bc87e680a7014c00c813680a7008401580b90002000c1288115099e357c63a81e9031e066c0ce802704b6076c02982dd079203ca05cc021005602e481187b3050e2e9c2798b95137603ec7b18c19040102e607b8021003200ac05c825b04aa040c0ef81db02e2026c568822d027a2fa404281150236041c03d4115a0ea0692081c0b904aa05dc1af81a71abd03de00c8021005605dc05c825b1abe07a40c78b51047608e407b905317d635a429b85c10736122400a40f78da2170402783c907be3df40d284cf023a03ce813827902fa1cd47b783b91e6503960ed81df0fcd035601f801f0056032e0018178807f00fc0654007800e007a01fc01f000e039401580b3015602bc0798e55020603dc01580d5072a00fa081c5a1030e02ac1ca8e530156091c72d8b95001209f4235821d1bc503de055802b01ed00fe70e84f300aa00fa06ac02b079a03547108b95001211ac3fe8de481ef37041ca80b51b75039607b802b0156039472e80ab0056040c72c80c91ca5040e057802b016a395c70f80090066378c0818e5a81ef00ac05980f6802300440bc41058d3a026409240e18436090a00fc01f00560384015815d01e503de0558e5481e700ac072c0ab1ca103867888019019b391c03fc0ad1e2900f60598e54803f007c6c3801f00fe00f41ca8daf005602ac0578d911b1a0f345ca800908d61ff46c4401f80fe00f4015801f1bb20e546ed80ab015e36ec6db8b9509e60154004846b1b8a36cc13e821c803f01fc01e801f072a0e7c5ca8ba708d6112c7b487770eea0e041e68f12803f00ac1ca80ab073e2e545d3846b08963da43bb8775003e0e0203fc02b00fe36bc0558d9280ff00ac03f8ddb015636fa03fc39f00fe00ac0668e4701523c4c1e6836b1cfe002470040cd873e00ac05580af1ca60f341b58de30012387a065c02b0156390a03fc0cb00fe00f46d7802b09e202ac0578d971b1a002402a8d890206365203fc0cb007a01fc0668dda80ff032c01e802b019a13c407280a901c23a0c2ce80090fb6380c1f1807e81cb392c070c59d0391033605580af00560514066859d0316398471181030012379a066c1450b3a062c0798e5e819700f478680c98b3a07ba01ec0c91e2a0324055803c819302cc015822e807b3954015c03d034600aa05dc0a7017500ae01e80c9005602ec78e40c9807a00ac11180bb88b209bc81d86050176045406640678b3a) (ReplayFast.packedGroup 6 0x3f0c1b4402982fe3c52001c00305d22e64012c149003b08fc0218ea48007166c01587b320460adc06e82150c220ba40178149003a056c34a8339000600941868295046e09dc05f80e1003500962df85bb085a2fea001d0230b360ba430887b3056e00bc0ad869506720524012829d005a000c3d99023056e07ac00480611eea09da012c7b320460adc0f5802f0c2200943628061005209da012c2e90f66408c15b859b005e0524308803903b60c440128f9c80730adc2cd836704ee1aa40128146805f0b5c3d99023056e00bc618803586f204fc0b8402f8f6a014a00ec59b00561ecc81182b70c220ba4676869d0d3601cc06884650d5a1abc13b80b906f200bc3848d5f0252025c11682390a9205a4042839b006a061400e864f0e2215841d384cc806b15243d99023056e08543088099053a08240228009080500be174812680571844174805d09e6020434d4025805a193434a40238ae2007e2bb8460802b040c00f8023008200ac0128047002a0a9c01780fb2066060c052803506ba01aa01ac01500460a9c07d8041026a00bc0158103003e00948198183014a00240c94015808e0094011802b0afa010400f81030092143c0f6853d2066095c0c0835f002a03ec03580a4802b04d40128103003e0124011802b008e15f428781ed0a7a40cc0c082af006a095c1828273008203ac00a8a5d01fa186401c800d00960dc4027404b81fa004402740478362011c024c025003e040c3d8830503fd011e00a8023004a15f41ed8094804b00d4011802b0afa009428784ed008d00be011802b0afa01042bc82a70362145407d81ed02aa0544052836d1f6d009601a8017026a048c01180690081008e00f810300460d6c01287b105c607fa012c035004600bc29e853920660cbc012804b00f6005a012c023005e14f429b85670ad200d409a82af06ba005408180510092018c153806b004a2282035c0012051018e06280fd0515012609a8048805f04d4017856f0ae21434287804994ba01440128135113a0024450402f8092008c1ad802f05c6166c819833f00c6180c62c406386ba0d6c01a8015020609cc1154049806a008c1ae8103026a34bc1ed87a109c213ac02880f9085200940f68a5d054e116c7e54039806a005a017c01f002a040c27b81fe804700d400b8009026a00e4091801f0002040c819819309c600540118049000215dc04e889d00a2117c2118269005e01ea024c1350072048c00f8001020640cc0c984e3048a00d4023c04703d900e601a813502aa00e42b7810908ba3b8201cc155002a00d4011800d020604d401c8049021207b404e845f00a209a4211842d005e0114027c08d1cd202bc75d40458b420112024c039006a011e03c8ee0808b00442f5403982aa00540818023061a007c0ff84f700ee1e82011c001003e040c09a8579054e06c401c845d00123ef43b0836500460bb4819806b02aa050a01ccee1006b04d401a80390246054c02281df04ca022c153404580721ec409a80350246054c00f80010206053c0c982db002a15f45688f970092076c132822a807300d400380391f2e002c77e4039807214f481984ed006a0004003801f020604d40f282ed06ba002c00480471f7900e601a8001026a00e42b7850d0012227201cc0630afa00d401c809b008a013c00a84f703da06c41328369041a077a031c0350072026c0278001002a143c0b584f703a20afc1084039826a00e2022c0350002005409a85710aee0274028800908462274022845f054e3efc81d404f806a04d403184eb009e0f54089404f809e018e01a801f020604d409180cb00ee3eaa027c0350016001c27081ed0362011e1378efc808b04d4027803504ca077c0a980bd00f500e60f4804e806b00d400281351b06014a01ac13503d2357c03e8040803f0fdc01c8a5d003e14540ee857c803f007c01c8a5d006a01ac17082d9054e005409a81dd00822b440ed80f504d201bc22f8095024500d60ee801500720a9c09a804714ba3e2400f8035022a117c137814904d203dc022404780720a9c52e8035003e005409a8001000a039c08382e101b6045422f826903b6073c0504039803e005401c8063000203ec086823301ce011c083406b802a1ec4819850d032d018e0ee80410afa03d4035815e809315bc28a889c807304d40a4800b20c6075407d87f2806b077400180410afa03d4004815e803f34bc00f811f0cb5007e07a9033036e0f6c2be4015820604d400a839509e200e40b087b102460004198819300ee1b0a00ac135002a115c22a8035003e014402481550735012609a801508ae115401a801f00a2013c0048001020640cc38d8123013e01ec0db832f032500d600b8035000e005422c8efc808f073c08040358292001403a81e906be40da015c041085e15f200ac103008e00ac071813514ba00d407881d9002a077407d4047808e00562bc8a5d05822e9c00c8103026a0054020857d01f603a41e4842f2066048c0778181060a0ccc27384df088a00d41af80bd03da16140f187f30216001c005806d1dee1bc413d8eef1b5601247794015820600540f4802a802b043c2bc8a5d058204d400a8149001e05b40ef8063055e02f42c2818c802b043c0818579061a297400c801501e200d402981e2821f2e9c0818579061a07fc2738a5d026a0094087839b00a1))) (q (q (ReplayFast.packedGroup 5 0x60c00f80c300bd005627880708027005c05780d28013001c0b7800901763bc40558e3c8013008401240018036001c0968ebf0036001c00080ab1c59000600a801b000e005c000802d011a33d410280091dc200cc6e98da30c560f341cf868d040e0f8c009400980560022016c01b000e052a004c009003500ae00d80070379009e05580cc80470a24127401f84160c1a00dc37302920192009c5ed15b6047c03d4011800e3bda006c0191e2100260038ed2800700240068002801302d400183830025000e00f800300220e5400480231de100260088ba7016a00240038ee11cda11640548e2c8023007c008803d1de90046008801f004e008c7d58fc507a60f5c7e684f50b3600b400d834b200600c477c845b0bc6151405880ed0812053c73c4027803e000c7784011800e023400881f6803f007c0fa802c803f0524013802d01ae011c00f81e100560122016cee1000e3bf4007800304463c72013c003002a07a46af8c7506c600e415f819506d2009c13a800b1ee9009e6af819503d2166c022402380463bf40178027002a000c016402f802a13cc05980d8804f006c5ca8453005d008e01d8dd700463a9477b801300823bf430186a9008e009c0f3837904ce189401b817280830f340018b9508d61ff46fe800904a500ee27980b31df1008e0598ef902223bf2009c59b007608a401d8013009600ec00980231dfa075c75240238076004c752803b0b1a010400c804d0036013c02380e103c202fc01185fe809f3eac27a808e809b00ec0098efc808300ec0098003002a01342c6808300fe0102026c03b0026012e5738efc808300540f48c75057e3e1413a403b9dea010401d8f2f03ea007a01dc03b03ea3cba020c149002a01042cd807505c60124025817502ce0134027860f174e06a40988104809f01d417180491f86059c32b817506c60e9c79480ff001e049c0ab849d0182031c26680ce80970104025404d89ea3ca2025c07505c60124025804d09ea3cca026c2e30d2e0cfc094404b8b6e3f1479940499f8601d42cd860300361aa4137845b009101062cd83af00820524797860300361aa400f80751f8609bc22d82e30093189405b8694803f05242cd86030d52006c06b81e103d2038405f87f906f20da4013869509c61b24365801f010d01061d7803b808200ec02481491f2e3cba024c0490292011c797404983520532023c01b1fae3e5c07040418082377c2cd81491abe0afc0ca83691e5e011630186a901120a1434a86cb17c101066ef8039800600540a48fd70b3631d42df82bf0d5e09d2017c59b0d52062c676834b0a82192c026839b00b100b658280d88057) (ReplayFast.packedGroup 3 0x600c803f1de200042ce81ef1e39000678980090002170c02d800503d2002c1b180d51b5e05040e540059bb604bc1cf80051b5d00260008f028007000c12380af0026000c05d8e968007004c00180a7000e003c77e4003815600647288015002602ac00184cf09e6002400b800f000e004477f8e3f059a037c0724017800e00040078e36801302ac00980091cb1000e00980070156000402a800f1c8238dc0018eff059a001c0018eff000238dc00b8e3f00123bf200bc05701c9005600a80ab0192396200ac0af047e004c00a84f10c563a5a00ac39509e20004662859d0ad633c400a83d903da110c0fc81290246)) (q (ReplayFast.packedGroup 2 0x4014400980020242001c25f0005001e0028001000e3bf477c802101663bc2002c1b500023b5c05980428007024c14482dd0491000600180050002008400e40058002019c77e800382920004309800305ba008a001c0010c2603cc17e80348003000c00680031e3a0004002816f1e35001600c803f1de1) (ReplayFast.packedGroup 1 0x1400380030002028c00440018002009c0b140098006000472c80ad1e75000e00780030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26671 : (runProg 6 (evenMask 217) (s26671,get4 s26671 0) p26671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h9 h34 h50 h66 h67 h77 h98 h116 h118
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have good : Claims4 f s26671 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3883,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1187,Z5301,Z1187,Z1187⟩,⟨Z2024,(R (R Z5930 u52 52) u116 116),Z2024,Z2024⟩,⟨(R u113 Z2921 113),(R (R Z7122 u52 52) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z356,Z4852,Z356,Z356⟩,⟨Z1380,Z5440,Z1380,Z1380⟩,⟨Z2212,Z6186,Z2212,Z2212⟩,⟨Z3132,Z7349,Z3132,Z3132⟩⟩,⟨⟨Z581,Z4974,Z581,Z581⟩,⟨(R u32 Z1534 32),Z5574,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),Z6444,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3392,Z7636,Z3392,Z3392⟩⟩,⟨⟨Z967,Z5118,Z967,Z967⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5697,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2487 112),(R Z6704 u58 58),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4746,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1215 32),Z5342,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),(R Z6020 u58 58),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2991,Z7184,Z2991,Z2991⟩⟩,⟨⟨Z391,Z4903,Z391,Z391⟩,⟨Z1413,Z5468,Z1413,Z1413⟩,⟨Z2241,Z6258,Z2241,Z2241⟩,⟨Z3168,(R Z7396 u58 58),Z3168,Z3168⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z5004,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u32 Z1577 32),Z5602,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2401,Z6500,Z2401,Z2401⟩,⟨Z3456,(R Z7727 u58 58),Z3456,Z3456⟩⟩,⟨⟨(R Z1037 u116 116),Z5151,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1843 u52 52),Z5737,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2718 113),(R Z6799 u18 18),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3708⟩⟩,⟨⟨⟨Z263,Z4778,Z263,Z263⟩,⟨Z1255,Z5376,Z1255,Z1255⟩,⟨(R Z2130 u97 97),Z6086,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3031,Z7225,Z3031,Z3031⟩⟩,⟨⟨Z497,Z4924,Z497,Z497⟩,⟨(R u96 Z1451 96),Z5511,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),(R Z6351 u18 18),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3235,(R Z7518 u18 18),Z3235,Z3235⟩⟩,⟨⟨Z724,Z5036,Z724,Z724⟩,⟨(R u32 Z1627 32),Z5638,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2433 112),(R (R Z6577 u52 52) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3521,(R (R (R Z7840 u52 52) u58 58) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5199,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5788,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6913,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3821⟩⟩,⟨⟨⟨Z320,Z4814,Z320,Z320⟩,⟨Z1342,Z5418,Z1342,Z1342⟩,⟨(R Z2184 u98 98),Z6138,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z3075 u58 58),(R Z7291 u58 58),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R u9 Z524 9),Z4952,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u77 Z1506 77),Z5542,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u77 Z2330 77),Z6402,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R (R Z7554 u18 18) u52 52) u58 58) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5079,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5671,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2469 48),Z6640,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3595⟩,⟨⟨(R u118 Z1134 118),Z5248,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1972 u98 98),Z5836,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2828,(R Z7039 u18 18),Z2828,Z2828⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4733,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1195,Z5312,Z1195,Z1195⟩,⟨Z2028,Z5958,Z2028,Z2028⟩,⟨(R u113 Z2930 113),(R (R Z7152 u52 52) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z365,Z4861,Z365,Z365⟩,⟨Z1397,Z5447,Z1397,Z1397⟩,⟨Z2219,(R (R Z6210 u52 52) u116 116),Z2219,Z2219⟩,⟨Z3138,(R (R Z7371 u52 52) u116 116),Z3138,Z3138⟩⟩,⟨⟨Z593,Z4981,Z593,Z593⟩,⟨(R u96 Z1548 96),Z5580,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),Z6462,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3397,(R (R Z7661 u52 52) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z980,Z5126,Z980,Z980⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5706,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6731,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3663⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4758,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u32 Z1221 32),Z5347,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z6035,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2997 u114 114),(R Z7204 u18 18),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4907,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1420 32),Z5474,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),Z6268,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u118 Z3189 118),(R (R Z7498 u18 18) u58 58),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z5011,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u32 Z1581 32),Z5611,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),(R (R Z6510 u52 52) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3463,(R Z7773 u58 58),Z3463,Z3463⟩⟩,⟨⟨(R Z1041 u116 116),Z5166,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5749,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u113 Z2725 113),(R Z6805 u18 18),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3735⟩⟩,⟨⟨⟨Z288,Z4782,Z288,Z288⟩,⟨(R (R Z1301 u73 73) u81 81),Z5383,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6108,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3038,Z7244,Z3038,Z3038⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4929,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1458 96),Z5523,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),(R Z6359 u18 18),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3250,(R (R (R Z7533 u18 18) u52 52) u116 116),Z3250,Z3250⟩⟩,⟨⟨(R Z747 u13 13),Z5056,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u32 Z1633 32),Z5653,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2437 112),Z6588,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3530⟩,⟨⟨(R Z1119 u54 54),Z5213,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1924,Z5806,Z1924,Z1924⟩,⟨Z2797,(R Z6918 u18 18),Z2797,Z2797⟩,Z3825⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4819,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1349,Z5424,Z1349,Z1349⟩,⟨(R Z2188 u98 98),(R (R Z6146 u52 52) u116 116),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3082,(R Z7311 u18 18),Z3082,Z3082⟩⟩,⟨⟨(R u67 Z543 67),Z4956,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u77 Z1511 77),Z5550,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2335,Z6413,Z2335,Z2335⟩,⟨Z3328,(R (R Z7564 u18 18) u58 58),Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5089,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5675,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),Z6652,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3615⟩,⟨⟨(R u118 Z1140 118),Z5256,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1993,Z5849,Z1993,Z1993⟩,⟨Z2835,(R Z7054 u18 18),Z2835,Z2835⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4737,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1199,Z5320,Z1199,Z1199⟩,⟨(R u48 Z2035 48),Z5982,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2937 113),(R (R (R Z7160 u52 52) u58 58) u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z375,Z4870,Z375,Z375⟩,⟨Z1402,Z5454,Z1402,Z1402⟩,⟨Z2230,(R Z6224 u58 58),Z2230,Z2230⟩,⟨Z3151,(R Z7380 u58 58),Z3151,Z3151⟩⟩,⟨⟨Z612,Z4990,Z612,Z612⟩,⟨(R u96 Z1558 96),Z5587,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),(R (R Z6470 u52 52) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3434,(R (R Z7699 u52 52) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R Z1010 u18 18),Z5132,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u67 Z1800 67),Z5719,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2615 113),Z6756,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3672⟩⟩,⟨⟨⟨Z184,Z4768,Z184,Z184⟩,⟨(R u96 Z1236 96),Z5354,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),(R Z6048 u18 18),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3006,(R (R Z7212 u18 18) u58 58),Z3006,Z3006⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4913,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1430 32),Z5481,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),Z6278,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3194,(R (R (R Z7506 u18 18) u52 52) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R Z695 u13 13),Z5015,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1601 96),Z5618,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),(R Z6524 u58 58),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3500,(R (R Z7797 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5179,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1873,Z5764,Z1873,Z1873⟩,⟨(R u118 Z2774 118),Z6868,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4792,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1328 u18 18),Z5390,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R Z2159 u58 58),Z6120,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3045,(R (R Z7259 u52 52) u116 116),Z3045,Z3045⟩⟩,⟨⟨(R Z511 u66 66),Z4936,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R Z1489 u13 13),Z5529,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2307,(R Z6373 u18 18),Z2307,Z2307⟩,⟨Z3261,(R Z7538 u18 18),Z3261,Z3261⟩⟩,⟨⟨(R u77 Z763 77),Z5064,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u32 Z1637 32),Z5658,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2460 48),(R (R Z6608 u52 52) u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3564⟩,⟨⟨(R u118 Z1125 118),Z5226,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1948 u54 54),Z5816,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2815,(R Z6952 u18 18),Z2815,Z2815⟩,Z3829⟩⟩,⟨⟨⟨Z335,Z4828,Z335,Z335⟩,⟨Z1354,Z5432,Z1354,Z1354⟩,⟨Z2199,(R Z6160 u58 58),Z2199,Z2199⟩,⟨(R Z3103 u116 116),(R Z7318 u18 18),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u67 Z547 67),Z4960,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1520 32),Z5560,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u77 Z2339 77),Z6420,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3337,(R (R Z7582 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5096,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z5685,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z6664 u52 52) u58 58) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3619⟩,⟨⟨Z1160,Z5277,Z1160,Z1160⟩,⟨Z2004,Z5859,Z2004,Z2004⟩,⟨Z2839,(R Z7088 u18 18),Z2839,Z2839⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨Z158,Z4742,Z158,Z158⟩,⟨(R u32 Z1206 32),Z5331,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),Z6004,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2982,Z7175,Z2982,Z2982⟩⟩,⟨⟨Z380,Z4883,Z380,Z380⟩,⟨Z1409,Z5464,Z1409,Z1409⟩,⟨Z2237,Z6244,Z2237,Z2237⟩,⟨Z3155,(R (R Z7386 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u77 Z647 77),Z4996,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1573 32),Z5597,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),(R Z6484 u58 58),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3451,Z7716,Z3451,Z3451⟩⟩,⟨⟨Z1018,Z5141,Z1018,Z1018⟩,⟨(R Z1812 u97 97),Z5728,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6765 u18 18),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3686⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4773,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1244 96),Z5363,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z6066,Z2083,Z2083⟩,⟨Z3026,Z7216,Z3026,Z3026⟩⟩,⟨⟨Z471,Z4920,Z471,Z471⟩,⟨(R u96 Z1444 96),Z5493,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),Z6288,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3207,(R Z7511 u18 18),Z3207,Z3207⟩⟩,⟨⟨(R u77 Z704 77),Z5022,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1605 96),Z5625,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),Z6570,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3510,(R (R Z7819 u52 52) u116 116),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5189,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5777,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6903 u18 18),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3762⟩⟩,⟨⟨⟨Z300,Z4804,Z300,Z300⟩,⟨Z1337,Z5403,Z1337,Z1337⟩,⟨Z2172,Z6128,Z2172,Z2172⟩,⟨Z3049,(R (R (R Z7280 u52 52) u58 58) u116 116),Z3049,Z3049⟩⟩,⟨⟨(R u9 Z516 9),Z4943,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u77 Z1500 77),Z5535,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R Z2318 u13 13),(R (R (R Z6380 u18 18) u52 52) u116 116),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7548 u18 18),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z775,Z5069,Z775,Z775⟩,⟨(R u32 Z1642 32),Z5665,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2464 48),Z6622,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3578⟩,⟨⟨Z1129,Z5233,Z1129,Z1129⟩,⟨Z1959,Z5826,Z1959,Z1959⟩,⟨Z2821,(R (R Z6976 u52 52) u116 116),Z2821,Z2821⟩,Z3854⟩⟩,⟨⟨⟨Z346,Z4840,Z346,Z346⟩,⟨Z1360,Z5436,Z1360,Z1360⟩,⟨Z2205,Z6170,Z2205,Z2205⟩,⟨Z3109,(R (R Z7326 u52 52) u116 116),Z3109,Z3109⟩⟩,⟨⟨Z557,Z4970,Z557,Z557⟩,⟨(R u32 Z1530 32),Z5565,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2348,Z6434,Z2348,Z2348⟩,⟨Z3380,(R (R Z7612 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z941,Z5109,Z941,Z941⟩,⟨(R u96 Z1658 96),Z5692,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R Z6692 u58 58),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3644⟩,⟨⟨Z1173,Z5291,Z1173,Z1173⟩,⟨Z2016,Z5867,Z2016,Z2016⟩,⟨(R Z2865 u52 52),(R Z7093 u18 18),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3884,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1189,Z5302,Z1189,Z1189⟩,⟨Z2025,(R Z5942 u58 58),Z2025,Z2025⟩,⟨(R u113 Z2924 113),(R Z7125 u58 58),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z357,Z4853,Z357,Z357⟩,⟨Z1383,Z5442,Z1383,Z1383⟩,⟨Z2214,Z6202,Z2214,Z2214⟩,⟨Z3134,(R Z7350 u58 58),Z3134,Z3134⟩⟩,⟨⟨Z588,Z4975,Z588,Z588⟩,⟨(R u32 Z1535 32),Z5575,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),Z6448,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3393,(R (R Z7637 u52 52) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u67 Z970 67),Z5120,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1765,Z5700,Z1765,Z1765⟩,⟨(R u113 Z2511 113),(R Z6708 u58 58),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3653⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4750,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1216 32),Z5343,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z6024,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2993 u114 114),(R Z7185 u58 58),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z403,Z4904,Z403,Z403⟩,⟨(R u32 Z1414 32),Z5470,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2242,Z6260,Z2242,Z2242⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z7492 u18 18),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z5005,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u32 Z1578 32),Z5608,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),Z6502,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3458,Z7728,Z3458,Z3458⟩⟩,⟨⟨(R Z1038 u116 116),Z5156,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5738,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u113 Z2719 113),(R (R (R Z6800 u18 18) u52 52) u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3716⟩⟩,⟨⟨⟨Z267,Z4779,Z267,Z267⟩,⟨Z1281,Z5377,Z1281,Z1281⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6092 u58 58),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3032,(R (R Z7232 u52 52) u116 116),Z3032,Z3032⟩⟩,⟨⟨Z498,Z4926,Z498,Z498⟩,⟨(R u96 Z1452 96),Z5512,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),(R Z6354 u18 18),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3236,(R (R Z7519 u18 18) u58 58),Z3236,Z3236⟩⟩,⟨⟨Z741,Z5041,Z741,Z741⟩,⟨(R u32 Z1628 32),Z5642,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),(R (R Z6578 u52 52) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3524,(R (R (R Z7841 u52 52) u58 58) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z1095,Z5202,Z1095,Z1095⟩,⟨(R (R Z1920 u69 69) u97 97),Z5795,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2787,(R Z6914 u58 58),Z2787,Z2787⟩,Z3822⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4816,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1343,Z5421,Z1343,Z1343⟩,⟨Z2185,Z6140,Z2185,Z2185⟩,⟨(R Z3077 u52 52),(R Z7307 u18 18),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u9 Z525 9),Z4953,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u77 Z1508 77),Z5543,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u77 Z2331 77),Z6404,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7555 u18 18) u52 52) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5081,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5672,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),(R Z6641 u58 58),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3596⟩,⟨⟨(R u118 Z1137 118),Z5249,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1977,Z5837,Z1977,Z1977⟩,⟨Z2830,(R (R Z7047 u52 52) u116 116),Z2830,Z2830⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4734,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1196,Z5314,Z1196,Z1196⟩,⟨Z2029,Z5960,Z2029,Z2029⟩,⟨(R u113 Z2933 113),Z7154,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z366,Z4862,Z366,Z366⟩,⟨Z1399,Z5448,Z1399,Z1399⟩,⟨Z2226,(R (R Z6212 u52 52) u116 116),Z2226,Z2226⟩,⟨Z3141,(R Z7374 u58 58),Z3141,Z3141⟩⟩,⟨⟨Z595,Z4982,Z595,Z595⟩,⟨(R u96 Z1549 96),Z5582,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),Z6466,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3399,(R (R Z7667 u52 52) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u67 Z981 67),Z5128,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5707,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2612 113),(R Z6734 u18 18),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4760,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u96 Z1229 96),Z5351,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z6036,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2998 u114 114),(R Z7208 u18 18),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4908,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1424 32),Z5475,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2249 48),(R (R Z6269 u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3191,(R Z7499 u18 18),Z3191,Z3191⟩⟩,⟨⟨Z671,Z5012,Z671,Z671⟩,⟨(R u32 Z1582 32),Z5612,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),(R (R Z6512 u52 52) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3464,(R (R Z7776 u52 52) u116 116),Z3464,Z3464⟩⟩,⟨⟨Z1042,Z5170,Z1042,Z1042⟩,⟨(R Z1869 u116 116),Z5751,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2726 113),Z6807,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3739⟩⟩,⟨⟨⟨Z289,Z4785,Z289,Z289⟩,⟨(R (R Z1304 u73 73) u81 81),Z5384,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2136,(R Z6113 u18 18),Z2136,Z2136⟩,⟨Z3042,(R Z7245 u58 58),Z3042,Z3042⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4933,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1466,Z5524,Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R Z6365 u18 18),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3252,(R Z7535 u18 18),Z3252,Z3252⟩⟩,⟨⟨(R Z748 u13 13),Z5057,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u32 Z1634 32),Z5654,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2456 48),(R Z6592 u58 58),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3531⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5215,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u34 Z1929 34),Z5810,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2807,Z6921,Z2807,Z2807⟩,Z3826⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4820,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1350,Z5425,Z1350,Z1350⟩,⟨Z2189,(R (R Z6148 u52 52) u116 116),Z2189,Z2189⟩,⟨(R Z3099 u116 116),(R Z7313 u18 18),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z544,Z4957,Z544,Z544⟩,⟨(R u77 Z1512 77),Z5552,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u77 Z2336 77),Z6414,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3331,(R (R Z7565 u18 18) u58 58),Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5092,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5679,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),(R (R Z6658 u52 52) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3616⟩,⟨⟨(R u118 Z1141 118),Z5269,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1996,Z5852,Z1996,Z1996⟩,⟨Z2836,(R (R Z7062 u52 52) u116 116),Z2836,Z2836⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4738,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1200,Z5321,Z1200,Z1200⟩,⟨(R u48 Z2038 48),Z5994,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2939 113),(R (R Z7162 u52 52) u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z377,Z4875,Z377,Z377⟩,⟨Z1406,Z5455,Z1406,Z1406⟩,⟨Z2231,Z6226,Z2231,Z2231⟩,⟨Z3152,Z7381,Z3152,Z3152⟩⟩,⟨⟨Z614,Z4992,Z614,Z614⟩,⟨(R u96 Z1559 96),Z5588,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2378 112),(R (R Z6472 u52 52) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3436,(R (R Z7706 u52 52) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5136,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1808,Z5724,Z1808,Z1808⟩,⟨(R u113 Z2616 113),(R (R Z6758 u52 52) u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3675⟩⟩,⟨⟨⟨Z185,Z4769,Z185,Z185⟩,⟨(R u96 Z1238 96),Z5356,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z6050,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3009,(R Z7213 u18 18),Z3009,Z3009⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4914,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1431 32),Z5483,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),Z6280,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u118 Z3201 118),(R Z7508 u18 18),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z697,Z5016,Z697,Z697⟩,⟨(R u96 Z1602 96),Z5619,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),Z6528,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3501,(R (R (R Z7805 u52 52) u58 58) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5181,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5767,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u118 Z2775 118),Z6884,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4799,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1333 u18 18) u58 58),Z5397,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2165,Z6122,Z2165,Z2165⟩,⟨Z3046,(R (R Z7266 u52 52) u116 116),Z3046,Z3046⟩⟩,⟨⟨Z512,Z4939,Z512,Z512⟩,⟨(R Z1490 u13 13),Z5530,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2309,(R Z6374 u18 18),Z2309,Z2309⟩,⟨Z3262,(R (R (R Z7540 u18 18) u52 52) u116 116),Z3262,Z3262⟩⟩,⟨⟨(R u77 Z764 77),Z5065,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u32 Z1638 32),Z5661,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2461 48),Z6614,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3566⟩,⟨⟨Z1126,Z5227,Z1126,Z1126⟩,⟨(R u118 Z1953 118),Z5822,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2818,(R (R (R Z6953 u18 18) u52 52) u116 116),Z2818,Z2818⟩,Z3830⟩⟩,⟨⟨⟨Z336,Z4829,Z336,Z336⟩,⟨Z1355,Z5433,Z1355,Z1355⟩,⟨Z2202,Z6162,Z2202,Z2202⟩,⟨(R Z3104 u116 116),(R Z7319 u18 18),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z548,Z4961,Z548,Z548⟩,⟨(R u32 Z1521 32),Z5561,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u77 Z2340 77),Z6422,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3339,Z7584,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5097,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z5686,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),(R (R Z6666 u52 52) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3620⟩,⟨⟨Z1161,Z5279,Z1161,Z1161⟩,⟨Z2007,Z5861,Z2007,Z2007⟩,⟨Z2840,(R (R (R Z7089 u18 18) u52 52) u116 116),Z2840,Z2840⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨Z159,Z4743,Z159,Z159⟩,⟨(R u32 Z1209 32),Z5333,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),(R (R Z6006 u52 52) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2984,Z7177,Z2984,Z2984⟩⟩,⟨⟨Z382,Z4888,Z382,Z382⟩,⟨Z1410,Z5465,Z1410,Z1410⟩,⟨Z2238,Z6246,Z2238,Z2238⟩,⟨Z3156,(R (R Z7387 u52 52) u116 116),Z3156,Z3156⟩⟩,⟨⟨(R u77 Z648 77),Z4997,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1574 32),Z5598,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2388 112),Z6486,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3452,(R (R Z7719 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z1027,Z5142,Z1027,Z1027⟩,⟨Z1818,Z5730,Z1818,Z1818⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6793 u18 18),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3688⟩⟩,⟨⟨⟨Z247,Z4774,Z247,Z247⟩,⟨(R u96 Z1245 96),Z5373,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,Z6070,Z2084,Z2084⟩,⟨Z3028,Z7220,Z3028,Z3028⟩⟩,⟨⟨Z472,Z4921,Z472,Z472⟩,⟨(R u96 Z1445 96),Z5494,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),Z6290,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,(R Z7513 u18 18),Z3211,Z3211⟩⟩,⟨⟨(R u77 Z705 77),Z5023,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1606 96),Z5632,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),Z6572,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3512,(R (R (R Z7820 u52 52) u58 58) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z1090 u81 81),Z5191,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5778,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6909,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3763⟩⟩,⟨⟨⟨Z308,Z4805,Z308,Z308⟩,⟨Z1338,Z5414,Z1338,Z1338⟩,⟨Z2178,Z6133,Z2178,Z2178⟩,⟨Z3050,(R (R Z7281 u52 52) u116 116),Z3050,Z3050⟩⟩,⟨⟨Z518,Z4945,Z518,Z518⟩,⟨(R u77 Z1502 77),Z5537,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R Z2319 u13 13),(R Z6385 u18 18),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7549 u18 18) u58 58),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z777,Z5071,Z777,Z777⟩,⟨(R u96 Z1643 96),Z5666,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2465 48),Z6624,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3589⟩,⟨⟨(R u118 Z1130 118),Z5234,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u118 Z1960 118),Z5827,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2822,(R (R Z6986 u52 52) u116 116),Z2822,Z2822⟩,Z3855⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4842,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1374,Z5437,Z1374,Z1374⟩,⟨Z2209,(R Z6178 u18 18),Z2209,Z2209⟩,⟨Z3115,(R (R Z7337 u52 52) u116 116),Z3115,Z3115⟩⟩,⟨⟨(R u67 Z558 67),Z4971,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1531 32),Z5567,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2349 48),Z6436,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3384,Z7616,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5113,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u34 Z1723 34),Z5693,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2483 112),Z6696,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3645⟩,⟨⟨Z1175,Z5292,Z1175,Z1175⟩,⟨Z2018,Z5870,Z2018,Z2018⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7094 u18 18),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3885,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1190,Z5309,Z1190,Z1190⟩,⟨Z2026,Z5954,Z2026,Z2026⟩,⟨(R u113 Z2927 113),(R (R Z7146 u52 52) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z359,Z4859,Z359,Z359⟩,⟨Z1385,Z5444,Z1385,Z1385⟩,⟨Z2217,Z6206,Z2217,Z2217⟩,⟨Z3135,Z7351,Z3135,Z3135⟩⟩,⟨⟨Z590,Z4978,Z590,Z590⟩,⟨(R u96 Z1546 96),Z5576,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),Z6458,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3394,Z7639,Z3394,Z3394⟩⟩,⟨⟨(R u67 Z972 67),Z5121,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1770,Z5703,Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z6712,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u67 Z172 67),Z4751,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u32 Z1218 32),Z5345,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),Z6030,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2994 u114 114),Z7186,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z404,Z4905,Z404,Z404⟩,⟨(R u32 Z1418 32),Z5472,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2243 48),Z6262,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3182 u54 54),(R (R (R Z7495 u18 18) u52 52) u116 116),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5006,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u32 Z1579 32),Z5609,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),Z6506,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3460,(R Z7730 u58 58),Z3460,Z3460⟩⟩,⟨⟨(R Z1039 u116 116),Z5159,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1866 u98 98),Z5741,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2720 113),(R (R Z6803 u18 18) u58 58),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4780,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1284,Z5381,Z1284,Z1284⟩,⟨(R (R Z2133 u73 73) u97 97),Z6102,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3033,Z7241,Z3033,Z3033⟩⟩,⟨⟨Z501,Z4927,Z501,Z501⟩,⟨(R u96 Z1456 96),Z5514,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),(R Z6356 u18 18),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3248,(R Z7520 u18 18),Z3248,Z3248⟩⟩,⟨⟨Z742,Z5053,Z742,Z742⟩,⟨(R u32 Z1629 32),Z5646,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),(R (R Z6580 u52 52) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3525⟩,⟨⟨(R Z1116 u18 18),Z5209,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5796,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2795,Z6915,Z2795,Z2795⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4817,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1347,Z5422,Z1347,Z1347⟩,⟨(R Z2186 u98 98),Z6142,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R (R Z3078 u52 52) u58 58),(R Z7308 u18 18),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨(R u9 Z528 9),Z4954,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u77 Z1509 77),Z5544,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨Z2332,Z6406,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7556 u18 18) u52 52) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5082,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5673,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),(R Z6644 u58 58),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3613⟩,⟨⟨Z1138,Z5250,Z1138,Z1138⟩,⟨Z1989,Z5841,Z1989,Z1989⟩,⟨Z2833,Z7049,Z2833,Z2833⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4735,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1197,Z5317,Z1197,Z1197⟩,⟨Z2030,(R Z5974 u18 18),Z2030,Z2030⟩,⟨(R u113 Z2934 113),Z7156,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z372,Z4867,Z372,Z372⟩,⟨Z1400,Z5449,Z1400,Z1400⟩,⟨Z2228,Z6218,Z2228,Z2228⟩,⟨Z3147,(R (R Z7377 u52 52) u116 116),Z3147,Z3147⟩⟩,⟨⟨Z605,Z4984,Z605,Z605⟩,⟨(R u96 Z1556 96),Z5583,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),Z6468,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3432,(R (R (R Z7675 u52 52) u58 58) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R Z984 u81 81),Z5129,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u67 Z1798 67),Z5711,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u113 Z2613 113),Z6748,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4761,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u96 Z1232 96),Z5352,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z6040,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2999,(R (R (R Z7209 u18 18) u52 52) u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4911,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1425 32),Z5476,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),(R (R Z6270 u52 52) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u118 Z3192 118),(R Z7500 u18 18),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z692 u13 13),Z5013,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1599 96),Z5616,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),Z6518,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3465,Z7781,Z3465,Z3465⟩⟩,⟨⟨Z1044,Z5172,Z1044,Z1044⟩,⟨(R (R Z1870 u98 98) u116 116),Z5754,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u118 Z2762 118),Z6832,(R u118 Z2762 118),(R u118 Z2762 118)⟩,Z3741⟩⟩,⟨⟨⟨Z293,Z4789,Z293,Z293⟩,⟨(R (R Z1305 u73 73) u81 81),Z5385,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u34 Z2145 34),(R Z6114 u18 18),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3043,Z7246,Z3043,Z3043⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4934,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1484,Z5525,Z1484,Z1484⟩,⟨Z2292,(R Z6366 u18 18),Z2292,Z2292⟩,⟨Z3258,(R (R Z7536 u18 18) u58 58),Z3258,Z3258⟩⟩,⟨⟨Z749,Z5058,Z749,Z749⟩,⟨(R u32 Z1635 32),Z5656,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2457 48),Z6596,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3533⟩,⟨⟨Z1122,Z5223,Z1122,Z1122⟩,⟨(R u34 Z1931 34),Z5813,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6929 u58 58),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4822,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1351,Z5430,Z1351,Z1351⟩,⟨Z2192,Z6154,Z2192,Z2192⟩,⟨(R Z3100 u116 116),(R (R (R Z7314 u18 18) u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z545,Z4958,Z545,Z545⟩,⟨Z1514,Z5558,Z1514,Z1514⟩,⟨(R u77 Z2337 77),Z6416,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3333,(R Z7566 u18 18),Z3333,Z3333⟩⟩,⟨⟨Z920,Z5093,Z920,Z920⟩,⟨(R u96 Z1652 96),Z5681,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),(R (R Z6660 u52 52) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3617⟩,⟨⟨Z1142,Z5271,Z1142,Z1142⟩,⟨Z1998,Z5855,Z1998,Z1998⟩,⟨Z2837,(R Z7082 u18 18),Z2837,Z2837⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4740,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1201,Z5328,Z1201,Z1201⟩,⟨(R u48 Z2039 48),Z5996,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2973,(R Z7171 u58 58),Z2973,Z2973⟩⟩,⟨⟨Z378,Z4877,Z378,Z378⟩,⟨Z1407,Z5456,Z1407,Z1407⟩,⟨Z2235,(R Z6238 u18 18),Z2235,Z2235⟩,⟨Z3153,Z7382,Z3153,Z3153⟩⟩,⟨⟨Z616,Z4993,Z616,Z616⟩,⟨(R u96 Z1560 96),Z5589,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2385 112),Z6478,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3437,(R (R Z7712 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z1016,Z5137,Z1016,Z1016⟩,⟨(R u67 Z1810 67),Z5726,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u113 Z2617 113),Z6762,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3680⟩⟩,⟨⟨⟨Z186,Z4770,Z186,Z186⟩,⟨(R u96 Z1241 96),Z5357,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z6054,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3018,(R Z7214 u18 18),Z3018,Z3018⟩⟩,⟨⟨Z459,Z4915,Z459,Z459⟩,⟨(R u32 Z1432 32),Z5488,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),(R Z6284 u58 58),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u118 Z3202 118),(R (R Z7509 u18 18) u58 58),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u77 Z702 77),Z5020,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1603 96),Z5620,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),Z6532,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3505,(R (R Z7806 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5182,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5768,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 Z2776 118),(R Z6898 u58 58),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4800,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1335,Z5398,Z1335,Z1335⟩,⟨Z2166,Z6124,Z2166,Z2166⟩,⟨Z3047,(R (R Z7272 u52 52) u116 116),Z3047,Z3047⟩⟩,⟨⟨(R u9 Z513 9),Z4940,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u77 Z1498 77),Z5531,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2312,(R (R (R Z6377 u18 18) u52 52) u116 116),Z2312,Z2312⟩,⟨Z3264,(R (R Z7543 u18 18) u58 58),Z3264,Z3264⟩⟩,⟨⟨(R u77 Z765 77),Z5066,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1639 32),Z5662,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2462 48),Z6616,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3572⟩,⟨⟨Z1127,Z5229,Z1127,Z1127⟩,⟨Z1954,Z5824,Z1954,Z1954⟩,⟨Z2819,(R (R Z6956 u18 18) u58 58),Z2819,Z2819⟩,Z3831⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4831,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1356,Z5434,Z1356,Z1356⟩,⟨Z2203,Z6164,Z2203,Z2203⟩,⟨Z3105,Z7321,Z3105,Z3105⟩⟩,⟨⟨(R u67 Z555 67),Z4965,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1522 32),Z5563,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u77 Z2341 77),Z6424,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3341,(R (R Z7599 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5107,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1656 96),Z5687,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),(R (R Z6668 u52 52) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3632⟩,⟨⟨Z1164,Z5286,Z1164,Z1164⟩,⟨Z2014,Z5862,Z2014,Z2014⟩,⟨(R (R Z2861 u52 52) u54 54),(R Z7091 u18 18),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨Z160,Z4744,Z160,Z160⟩,⟨(R u32 Z1210 32),Z5339,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),(R (R Z6008 u52 52) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2985,Z7180,Z2985,Z2985⟩⟩,⟨⟨Z383,Z4900,Z383,Z383⟩,⟨Z1411,Z5466,Z1411,Z1411⟩,⟨Z2239,Z6250,Z2239,Z2239⟩,⟨Z3157,(R Z7392 u58 58),Z3157,Z3157⟩⟩,⟨⟨(R u77 Z654 77),Z5001,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1575 32),Z5599,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2389 112),Z6488,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3454,(R (R (R Z7720 u52 52) u58 58) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z1029,Z5148,Z1029,Z1029⟩,⟨(R u34 Z1820 34),Z5731,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6794 u18 18),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3703⟩⟩,⟨⟨⟨Z261,Z4775,Z261,Z261⟩,⟨(R u96 Z1247 96),Z5374,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6074,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3029,(R (R Z7221 u52 52) u116 116),Z3029,Z3029⟩⟩,⟨⟨Z475,Z4922,Z475,Z475⟩,⟨(R u96 Z1446 96),Z5498,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),(R Z6349 u18 18),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3222,(R Z7515 u18 18),Z3222,Z3222⟩⟩,⟨⟨(R u77 Z706 77),Z5028,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1607 96),Z5633,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),Z6574,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3515,Z7832,Z3515,Z3515⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5192,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1899,Z5785,Z1899,Z1899⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6910,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3764⟩⟩,⟨⟨⟨Z309,Z4806,Z309,Z309⟩,⟨Z1340,Z5416,Z1340,Z1340⟩,⟨Z2181,Z6134,Z2181,Z2181⟩,⟨Z3051,(R (R Z7282 u52 52) u116 116),Z3051,Z3051⟩⟩,⟨⟨Z519,Z4946,Z519,Z519⟩,⟨(R u77 Z1504 77),Z5540,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2326,(R Z6386 u18 18),Z2326,Z2326⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7550 u18 18),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5072,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5667,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),(R (R Z6629 u52 52) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3591⟩,⟨⟨(R u118 Z1131 118),Z5238,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1966 118),Z5830,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2823,Z6990,Z2823,Z2823⟩,Z3856⟩⟩,⟨⟨⟨Z353,Z4847,Z353,Z353⟩,⟨Z1375,Z5438,Z1375,Z1375⟩,⟨Z2210,Z6182,Z2210,Z2210⟩,⟨Z3121,Z7346,Z3121,Z3121⟩⟩,⟨⟨(R Z561 u73 73),Z4972,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1532 32),Z5571,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2350 48),(R Z6440 u58 58),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3385,(R (R (R Z7620 u52 52) u58 58) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5115,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u50 (R u34 Z1724 34) 50),Z5694,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u112 Z2484 112),Z6700,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3647⟩,⟨⟨Z1178,Z5296,Z1178,Z1178⟩,⟨Z2019,Z5871,Z2019,Z2019⟩,⟨(R u118 Z2870 118),(R (R Z7101 u52 52) u116 116),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3886,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1193,Z5311,Z1193,Z1193⟩,⟨Z2027,Z5956,Z2027,Z2027⟩,⟨(R u113 Z2928 113),(R Z7149 u58 58),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z360,Z4860,Z360,Z360⟩,⟨Z1390,Z5445,Z1390,Z1390⟩,⟨Z2218,Z6207,Z2218,Z2218⟩,⟨Z3137,Z7352,Z3137,Z3137⟩⟩,⟨⟨Z591,Z4980,Z591,Z591⟩,⟨(R u96 Z1547 96),Z5577,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),Z6460,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3395,(R Z7640 u58 58),Z3395,Z3395⟩⟩,⟨⟨(R u67 Z979 67),Z5122,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5704,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2515 113),(R (R Z6725 u52 52) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4754,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u32 Z1219 32),Z5346,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z6034,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2996 u114 114),(R Z7202 u18 18),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z405,Z4906,Z405,Z405⟩,⟨(R u32 Z1419 32),Z5473,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),Z6266,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z7497 u18 18),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z5008,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u32 Z1580 32),Z5610,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),Z6508,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3462,(R Z7731 u58 58),Z3462,Z3462⟩⟩,⟨⟨(R Z1040 u116 116),Z5164,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5742,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u113 Z2724 113),(R Z6804 u18 18),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3733⟩⟩,⟨⟨⟨Z287,Z4781,Z287,Z287⟩,⟨Z1287,Z5382,Z1287,Z1287⟩,⟨(R (R Z2134 u73 73) u97 97),Z6106,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3034,(R (R Z7242 u52 52) u116 116),Z3034,Z3034⟩⟩,⟨⟨Z504,Z4928,Z504,Z504⟩,⟨(R u96 Z1457 96),Z5522,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),(R Z6357 u18 18),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3249,(R Z7521 u18 18),Z3249,Z3249⟩⟩,⟨⟨(R Z746 u13 13),Z5055,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u32 Z1630 32),Z5649,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2436 112),Z6586,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3528⟩,⟨⟨(R (R Z1117 u18 18) u54 54),Z5212,(R (R Z1117 u18 18) u54 54),(R (R Z1117 u18 18) u54 54)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5801,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2796,Z6916,Z2796,Z2796⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4818,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1348,Z5423,Z1348,Z1348⟩,⟨(R Z2187 u98 98),Z6144,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3081,(R Z7309 u18 18),Z3081,Z3081⟩⟩,⟨⟨Z531,Z4955,Z531,Z531⟩,⟨Z1510,Z5547,Z1510,Z1510⟩,⟨(R u77 Z2334 77),Z6408,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3320,(R (R Z7561 u18 18) u58 58),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5083,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5674,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),Z6648,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3614⟩,⟨⟨(R u118 Z1139 118),Z5251,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1990,Z5842,Z1990,Z1990⟩,⟨Z2834,(R Z7050 u58 58),Z2834,Z2834⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4736,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1198,Z5318,Z1198,Z1198⟩,⟨(R u48 Z2032 48),Z5978,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2936 113),Z7157,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z374,Z4868,Z374,Z374⟩,⟨Z1401,Z5453,Z1401,Z1401⟩,⟨Z2229,(R Z6221 u58 58),Z2229,Z2229⟩,⟨Z3150,Z7379,Z3150,Z3150⟩⟩,⟨⟨Z606,Z4985,Z606,Z606⟩,⟨(R u96 Z1557 96),Z5585,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),(R (R Z6469 u52 52) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3433,Z7698,Z3433,Z3433⟩⟩,⟨⟨Z989,Z5131,Z989,Z989⟩,⟨Z1799,Z5716,Z1799,Z1799⟩,⟨(R u113 Z2614 113),(R Z6750 u18 18),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4762,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u96 Z1235 96),Z5353,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),(R Z6046 u18 18),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,(R Z7211 u18 18),Z3005,Z3005⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4912,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u32 Z1426 32),Z5480,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),(R (R Z6272 u52 52) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u118 Z3193 118),(R Z7503 u18 18),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z694 u13 13),Z5014,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1600 96),Z5617,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),Z6520,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3467,(R (R (R Z7784 u52 52) u58 58) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5177,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1871,Z5760,Z1871,Z1871⟩,⟨(R u118 Z2770 118),(R (R Z6833 u52 52) u116 116),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4790,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5389,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u34 Z2154 34),Z6118,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3044,Z7247,Z3044,Z3044⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4935,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R Z1487 u13 13),Z5526,(R Z1487 u13 13),(R Z1487 u13 13)⟩,⟨Z2295,(R Z6370 u18 18),Z2295,Z2295⟩,⟨Z3260,(R Z7537 u18 18),Z3260,Z3260⟩⟩,⟨⟨(R u77 Z761 77),Z5061,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u32 Z1636 32),Z5657,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2459 48),(R (R Z6606 u52 52) u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3536⟩,⟨⟨Z1124,Z5225,Z1124,Z1124⟩,⟨(R u34 Z1937 34),Z5815,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6948 u18 18),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3828⟩⟩,⟨⟨⟨Z334,Z4825,Z334,Z334⟩,⟨Z1353,Z5431,Z1353,Z1353⟩,⟨Z2193,Z6156,Z2193,Z2193⟩,⟨Z3101,(R Z7316 u18 18),Z3101,Z3101⟩⟩,⟨⟨(R u67 Z546 67),Z4959,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1519,Z5559,Z1519,Z1519⟩,⟨Z2338,Z6418,Z2338,Z2338⟩,⟨Z3335,Z7579,Z3335,Z3335⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5095,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),Z5684,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z6662 u52 52) u58 58) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3618⟩,⟨⟨Z1148,Z5275,Z1148,Z1148⟩,⟨Z2002,Z5856,Z2002,Z2002⟩,⟨Z2838,(R Z7084 u18 18),Z2838,Z2838⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨Z141,Z4741,Z141,Z141⟩,⟨(R u32 Z1203 32),Z5330,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2041 48),Z5998,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2978,(R Z7174 u18 18),Z2978,Z2978⟩⟩,⟨⟨Z379,Z4882,Z379,Z379⟩,⟨Z1408,Z5457,Z1408,Z1408⟩,⟨Z2236,Z6242,Z2236,Z2236⟩,⟨Z3154,(R (R (R Z7385 u52 52) u58 58) u116 116),Z3154,Z3154⟩⟩,⟨⟨Z617,Z4995,Z617,Z617⟩,⟨(R u96 Z1561 96),Z5591,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2386 112),Z6480,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3439,(R Z7715 u58 58),Z3439,Z3439⟩⟩,⟨⟨Z1017,Z5138,Z1017,Z1017⟩,⟨(R u67 Z1811 67),Z5727,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R Z2626 u116 116),Z6763,(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3684⟩⟩,⟨⟨⟨Z187,Z4771,Z187,Z187⟩,⟨(R u96 Z1242 96),Z5362,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2079,Z6058,Z2079,Z2079⟩,⟨(R (R Z3025 u51 51) u57 57),Z7215,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u9 Z460 9),Z4917,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1440 96),Z5489,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),Z6286,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u118 Z3204 118),(R Z7510 u18 18),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R u77 Z703 77),Z5021,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1604 96),Z5624,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),Z6569,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3506,(R (R Z7807 u52 52) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z1070,Z5186,Z1070,Z1070⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5773,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2780 118),Z6901,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3761⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4803,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1336,Z5402,Z1336,Z1336⟩,⟨Z2169,Z6126,Z2169,Z2169⟩,⟨Z3048,(R (R Z7279 u52 52) u116 116),Z3048,Z3048⟩⟩,⟨⟨(R u9 Z515 9),Z4942,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1499,Z5534,Z1499,Z1499⟩,⟨(R Z2317 u13 13),(R (R (R Z6378 u18 18) u52 52) u116 116),(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7546 u18 18) u52 52) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u77 Z766 77),Z5067,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u32 Z1640 32),Z5663,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2463 48),(R Z6620 u58 58),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3575⟩,⟨⟨(R u118 Z1128 118),Z5231,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1958 118),Z5825,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2820,(R (R Z6965 u52 52) u116 116),Z2820,Z2820⟩,Z3832⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4839,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1359,Z5435,Z1359,Z1359⟩,⟨Z2204,Z6168,Z2204,Z2204⟩,⟨Z3108,Z7325,Z3108,Z3108⟩⟩,⟨⟨(R u67 Z556 67),Z4969,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1523 32),Z5564,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2342,(R (R Z6428 u52 52) u116 116),Z2342,Z2342⟩,⟨Z3351,(R (R Z7606 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z936,Z5108,Z936,Z936⟩,⟨(R u96 Z1657 96),Z5691,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),(R (R Z6672 u52 52) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3642⟩,⟨⟨Z1167,Z5290,Z1167,Z1167⟩,⟨Z2015,Z5865,Z2015,Z2015⟩,⟨(R Z2864 u54 54),(R (R Z7092 u18 18) u58 58),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨Z161,Z4745,Z161,Z161⟩,⟨(R u32 Z1212 32),Z5340,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),Z6014,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2988,(R (R Z7182 u52 52) u116 116),Z2988,Z2988⟩⟩,⟨⟨Z385,Z4902,Z385,Z385⟩,⟨Z1412,Z5467,Z1412,Z1412⟩,⟨Z2240,Z6252,Z2240,Z2240⟩,⟨Z3158,(R Z7395 u58 58),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z660 77),Z5002,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1576 32),Z5601,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2390 112),Z6498,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3455,(R (R Z7722 u52 52) u116 116),Z3455,Z3455⟩⟩,⟨⟨Z1036,Z5150,Z1036,Z1036⟩,⟨(R u34 Z1822 34),Z5732,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6795 u18 18),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3704⟩⟩,⟨⟨⟨Z262,Z4777,Z262,Z262⟩,⟨Z1254,Z5375,Z1254,Z1254⟩,⟨Z2110,(R (R Z6080 u52 52) u116 116),Z2110,Z2110⟩,⟨Z3030,Z7223,Z3030,Z3030⟩⟩,⟨⟨Z478,Z4923,Z478,Z478⟩,⟨(R u96 Z1450 96),Z5505,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),(R Z6350 u18 18),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3234,(R (R (R Z7516 u18 18) u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨Z723,Z5029,Z723,Z723⟩,⟨(R u96 Z1608 96),Z5637,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2432 112),Z6576,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3519,(R (R (R Z7837 u52 52) u58 58) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5196,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1911,Z5787,Z1911,Z1911⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z6911 u52 52) u116 116),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3820⟩⟩,⟨⟨⟨Z310,Z4807,Z310,Z310⟩,⟨Z1341,Z5417,Z1341,Z1341⟩,⟨(R Z2183 u98 98),Z6136,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3073 u52 52) u58 58),(R Z7290 u58 58),(R (R Z3073 u52 52) u58 58),(R (R Z3073 u52 52) u58 58)⟩⟩,⟨⟨Z522,Z4951,Z522,Z522⟩,⟨Z1505,Z5541,Z1505,Z1505⟩,⟨(R u77 Z2328 77),(R (R Z6392 u18 18) u58 58),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7553 u18 18) u52 52) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5075,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5670,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2467 48),(R (R Z6632 u52 52) u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3594⟩,⟨⟨Z1133,Z5240,Z1133,Z1133⟩,⟨(R u118 Z1970 118),Z5834,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2827,(R (R Z7003 u52 52) u116 116),Z2827,Z2827⟩,Z3858⟩⟩,⟨⟨⟨Z354,Z4848,Z354,Z354⟩,⟨Z1376,Z5439,Z1376,Z1376⟩,⟨Z2211,Z6184,Z2211,Z2211⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7347 u52 52) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z567,Z4973,Z567,Z567⟩,⟨(R u32 Z1533 32),Z5573,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),Z6442,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3388,(R (R Z7622 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5117,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u50 (R u34 Z1729 34) 50),Z5696,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u112 Z2485 112),(R Z6701 u58 58),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3649⟩,⟨⟨Z1186,Z5299,Z1186,Z1186⟩,⟨Z2022,Z5872,Z2022,Z2022⟩,⟨(R Z2891 u116 116),Z7121,(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26671 ok26671)
