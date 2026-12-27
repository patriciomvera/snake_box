import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s14445 : Store4 := (node (node (node (node (node (lf 1122313) (lf 59928551710733) (lf 1144050661371723958) (lf 15838576654)) (node (lf 270353) (lf 65426781003847) (lf 3490077) (lf 16375513114)) (node (lf 16174686383) (lf 1810641) (lf 3252619) (lf 137454792163436)) (node (lf 17114325151) (lf 1007723) (lf 9372081014206750490710) (lf 17114325151))) (node (node (lf 43433863553039) (lf 14899863750) (lf 140204578660539) (lf 91269397528596)) (node (lf 1324114369164197927) (lf 14564384969) (lf 3408193) (lf 1126029657402867738)) (node (lf 1098979476296204436) (lf 15906676933) (lf 7822122127965194256400) (lf 9224480056511715786868)) (node (lf 117111747322053) (lf 8855504637150434525356) (lf 108860778528776) (lf 117111747322053))) (node (node (lf 679963) (lf 6107619411) (lf 9445872510601273245884) (lf 11006148630)) (node (lf 128104447402121) (lf 137453853442267) (lf 3293515) (lf 137450094542886)) (node (lf 12416622761) (lf 6912794663) (lf 7600770212876601507868) (lf 12416622761)) (node (lf 126458200129735) (lf 8255348851) (lf 129749620047884) (lf 126458200129735))) (node (node (lf 828750302635262088) (lf 119311307530389) (lf 3318163) (lf 1044925280483049498)) (node (lf 1417261) (lf 14967070927) (lf 3178857) (lf 14093533258)) (node (lf 12685058221) (lf 128108608430249) (lf 7895990184446622285868) (lf 12685058221)) (node (lf 114912455598217) (lf 1135043461982748884) (lf 81365605449742) (lf 114912455598217)))) (node (node (node (lf 1188989886728962057) (lf 120960239378628) (lf 66528440393833) (lf 945864778902454286)) (node (lf 1319057) (lf 122609976631495) (lf 3227941) (lf 945864778902454298)) (node (lf 16174686377) (lf 942183) (lf 3219847) (lf 8707755023276515573828)) (node (lf 1564857) (lf 1941739) (lf 1318938) (lf 1564857))) (node (node (lf 1216014783430770703) (lf 16174948559) (lf 1144052309766652090) (lf 127553281785876)) (node (lf 126456052433063) (lf 16711885013) (lf 3195205) (lf 108862657576996)) (node (lf 65425170161703) (lf 15369543845) (lf 7822347307946563190800) (lf 65425170161703)) (node (lf 125358554284229) (lf 7584178223) (lf 8707745983091911983112) (lf 125358554284229))) (node (node (lf 46731190542357) (lf 119861130461395) (lf 140204578889951) (lf 606230)) (node (lf 128105521160357) (lf 8389369885) (lf 3424597) (lf 127556503011396)) (node (lf 16711622825) (lf 16577781959) (lf 9297942725255005323292) (lf 16711622825)) (node (lf 40136939708425) (lf 8255332435) (lf 13288128524) (lf 40136939708425))) (node (node (lf 6107144219) (lf 134704470319301) (lf 3293449) (lf 11140382746)) (node (lf 15906250925) (lf 17114587351) (lf 3178861) (lf 16509747274)) (node (lf 16980091053) (lf 132506789159081) (lf 9298086849239174463532) (lf 16980091053)) (node (lf 128107132035209) (lf 1135041811574325428) (lf 213006) (lf 128107132035209)))) (node (node (node (lf 109961364504713) (lf 1695823) (lf 9445854497302812229816) (lf 1126015363751493646)) (node (lf 160532187676709) (lf 999917878962176198) (lf 3211559) (lf 1126008766681628698)) (node (lf 11363464596172608667668) (lf 1925349) (lf 3416479) (lf 9076843028238220197958)) (node (lf 1515697) (lf 13429788193594314408012) (lf 13288611910) (lf 1515697))) (node (node (lf 82209907429036952849055752) (lf 14027432081) (lf 114852675792889672658288700) (lf 137448886583316)) (node (lf 57727112241161) (lf 16711884953) (lf 3211591) (lf 129753378816036)) (node (lf 104465954168998) (lf 7986815079) (lf 7895909108658213191704) (lf 104465954168998)) (node (lf 1468229558850879559) (lf 13503584173789402480686) (lf 1098953083654324232) (lf 1468229558850879559))) (node (node (lf 116558702772373) (lf 1744981) (lf 1153061709118423230) (lf 16375513110)) (node (lf 8560118005452542083208) (lf 14832853149) (lf 3408225) (lf 137452107808836)) (node (lf 4094124085) (lf 1908841) (lf 7896161312436369653788) (lf 4094124085)) (node (lf 119310502125765) (lf 64329148440629) (lf 15838576652) (lf 119310502125765))) (node (node (lf 85837127663781805736230924) (lf 119311307415701) (lf 3211535) (lf 1107976775717404698)) (node (lf 3154436111) (lf 761937) (lf 3211631) (lf 134154512400466)) (node (lf 8523341871) (lf 8855486620552901755048) (lf 7896161322331974303790) (lf 8523341871)) (node (lf 8560262142083443769480) (lf 113039213253971786519593014) (lf 134148203429902) (lf 8560262142083443769480)))) (node (node (node (lf 24740957921293) (lf 5302181903) (lf 69827243696219) (lf 9932324884)) (node (lf 125356406571173) (lf 5973385289) (lf 3326247) (lf 1126015363751493658)) (node (lf 103915996881045) (lf 16443580645) (lf 3539325) (lf 9224416987425234813010)) (node (lf 1459212463857270853) (lf 132507057627309) (lf 9127018504) (lf 1459212463857270853))) (node (node (lf 221205) (lf 8855378520966094717072) (lf 139105067245757) (lf 115454224056342)) (node (lf 92919941079177) (lf 67626072629275) (lf 3342663) (lf 107763280150566)) (node (lf 12416639157) (lf 843847) (lf 7896161310237346398232) (lf 12416639157)) (node (lf 127008023060679) (lf 1153054011597586608) (lf 91262015455244) (lf 127008023060679))) (node (node (lf 5838725143) (lf 102762974726246480931749908) (lf 2105599) (lf 115454224449558)) (node (lf 1532077) (lf 16980353229) (lf 3228003) (lf 129755660517446)) (node (lf 8389107741) (lf 13282160193960348811304) (lf 7896161313535881281566) (lf 8389107741)) (node (lf 128107668906183) (lf 13724918087124272185396) (lf 1044943972181000204) (lf 128107668906183))) (node (node (lf 12751995039) (lf 134704470204565) (lf 3457297) (lf 606234)) (node (lf 1450033) (lf 1827037) (lf 3342703) (lf 134155988795496)) (node (lf 12819292335) (lf 1925227) (lf 9298086866831360507980) (lf 12819292335)) (node (lf 1486246157188972619) (lf 136905775440087) (lf 13288128526) (lf 1486246157188972619))))) (node (node (node (node (lf 40134926016521) (lf 59928551661581) (lf 1117028512710705334) (lf 16375513102)) (node (lf 1319071) (lf 65426780905495) (lf 3522845) (lf 16509747226)) (node (lf 11879686313) (lf 1777873) (lf 3277175) (lf 135256305746036)) (node (lf 9371806279240076607646) (lf 876619) (lf 1318934) (lf 9371806279240076607646))) (node (node (lf 43433863667727) (lf 5436416017) (lf 1144052860663447770) (lf 107762072190996)) (node (lf 100067236446375) (lf 16711885015) (lf 3522881) (lf 1108019656671526938)) (node (lf 1098981675319459988) (lf 15906676901) (lf 7895918111459421437968) (lf 1098981675319459988)) (node (lf 1026937276964864197) (lf 9298240007368015970476) (lf 9127411720) (lf 1026937276964864197))) (node (node (lf 1220629) (lf 7718232147) (lf 2089087) (lf 11140382742)) (node (lf 97318121808009) (lf 6241820749) (lf 3342667) (lf 108864805060676)) (node (lf 12416622745) (lf 16577798375) (lf 7895963154052764991516) (lf 12416622745)) (node (lf 126458200178887) (lf 7852679251) (lf 11006148620) (lf 126458200178887))) (node (node (lf 972878685320454292) (lf 121510330785989) (lf 3350935) (lf 1062939679260966938)) (node (lf 59926672416781) (lf 17114587355) (lf 3211625) (lf 15570108490)) (node (lf 12685058205) (lf 128108474212521) (lf 9297942734051098345516) (lf 12685058205)) (node (lf 128107668906181) (lf 1135043461982748852) (lf 9932275726) (lf 128107668906181)))) (node (node (node (lf 110511187435657) (lf 129756332400836) (lf 136905775554793) (lf 1062958370958917646)) (node (lf 1351717) (lf 135804653068499) (lf 3309861) (lf 1044943972181000218)) (node (lf 16174686353) (lf 942187) (lf 3244411) (lf 945864778902487110)) (node (lf 1564849) (lf 2056427) (lf 1056794) (lf 1564849))) (node (node (lf 1187857) (lf 14027448465) (lf 2072701) (lf 129752305074196)) (node (lf 1384489) (lf 14564368537) (lf 3293509) (lf 11006459940)) (node (lf 65424633159703) (lf 9003074085041038983332) (lf 9298122862643030704144) (lf 65424633159703)) (node (lf 125358554316997) (lf 8523472943) (lf 8560181037701221892104) (lf 125358554316997))) (node (node (lf 99516339658901) (lf 14363033811) (lf 140204578889919) (lf 14093533206)) (node (lf 128104447385737) (lf 14832853205) (lf 3490133) (lf 129755526299716)) (node (lf 16711622809) (lf 16577781927) (lf 7896026204447548293148) (lf 16711622809)) (node (lf 57729259986953) (lf 2007157) (lf 606220) (lf 57729259986953))) (node (node (lf 6107160603) (lf 117112149942421) (lf 3326217) (lf 945847186716147738)) (node (lf 12684992677) (lf 17114587295) (lf 3195245) (lf 16778215498)) (node (lf 16980091037) (lf 136904835670185) (lf 7896161321232462676012) (lf 16980091037)) (node (lf 7969930299079227113608) (lf 2023543) (lf 108856348983310) (lf 7969930299079227113608)))) (node (node (node (lf 109962438246537) (lf 5302214727) (lf 9445854497302006923448) (lf 81365605466132)) (node (lf 98967590600869) (lf 1108007568621101254) (lf 3227943) (lf 115454224449562)) (node (lf 11363716799950966136852) (lf 1925351) (lf 3441021) (lf 1126015363751493706)) (node (lf 9445588753034933305504) (lf 13429734148749316948012) (lf 1062924286097981448) (lf 9445588753034933305504))) (node (node (lf 96767761850504) (lf 16174948553) (lf 114852675792889672121417788) (lf 90162369609750)) (node (lf 57727112224777) (lf 1794139) (lf 3227975) (lf 134151425392676)) (node (lf 3825655861) (lf 7047274567) (lf 7895963151853741735960) (lf 3825655861)) (node (lf 1468229559387750471) (lf 1974385) (lf 114700) (lf 1468229559387750471))) (node (node (lf 116560313385109) (lf 64327135158341) (lf 1153061708849987774) (lf 16509747222)) (node (lf 8560118009301034123400) (lf 14832804045) (lf 3514795) (lf 13288161350)) (node (lf 4094074925) (lf 66528037642313) (lf 9298122869240100470812) (lf 4094074925)) (node (lf 128106595147973) (lf 66528305913909) (lf 16375513100) (lf 128106595147973))) (node (node (lf 120957017759892) (lf 134704738771093) (lf 3244303) (lf 1125991174495322138)) (node (lf 11879702695) (lf 1056861) (lf 3244399) (lf 135254024044626)) (node (lf 8523341855) (lf 9150634525732254580904) (lf 8855364995867386429492) (lf 8523341855)) (node (lf 1486237360290627659) (lf 113038991888536552793096246) (lf 11006148622) (lf 1486237360290627659)))) (node (node (node (lf 1207006483456327693) (lf 122059751022790) (lf 114248065300118170422165562) (lf 891794094777647124)) (node (lf 1368103) (lf 8120901717) (lf 3391797) (lf 1099005860212703258)) (node (lf 134702859460757) (lf 15638241477) (lf 3359103) (lf 9076897078030818508882)) (node (lf 178125984563269) (lf 139104127393965) (lf 945830694041632776) (lf 178125984563269))) (node (node (lf 679957) (lf 1728595) (lf 9445872513900345131196) (lf 127550328356886)) (node (lf 128104447402149) (lf 138003542139091) (lf 3162443) (lf 127554489745446)) (node (lf 12416639145) (lf 843815) (lf 9298122867041077215256) (lf 12416639145)) (node (lf 127008023109831) (lf 1153054011597390000) (lf 213004) (lf 127008023109831))) (node (node (lf 1253401) (lf 102762974726248130400518164) (lf 2105597) (lf 11006148634)) (node (lf 1532079) (lf 16980353181) (lf 3260771) (lf 134153707094086)) (node (lf 12685107381) (lf 13282196222757367775272) (lf 9298122870339612098590) (lf 12685107381)) (node (lf 119310502125705) (lf 13724936101522781667380) (lf 1062958370958917644) (lf 119310502125705))) (node (node (lf 122058542678175) (lf 8117540287063797563540) (lf 3408153) (lf 14093533210)) (node (lf 3288719405) (lf 1827033) (lf 3178869) (lf 135255500439656)) (node (lf 17114325175) (lf 893035) (lf 7896161339924160348238) (lf 17114325175)) (node (lf 1679437) (lf 136905775440055) (lf 606222) (lf 1679437))))) (node (node (node (node (lf 40134926082057) (lf 130306155323589) (lf 1144050110474928310) (lf 16509747214)) (node (lf 1319069) (lf 119311441748167) (lf 3178789) (lf 16778215450)) (node (lf 11879686289) (lf 9445732885817342951584) (lf 3449251) (lf 137455329034356)) (node (lf 96718788214909369626001440) (lf 8255266891) (lf 2105366) (lf 96718788214909369626001440))) (node (node (lf 1216014782356914191) (lf 14027448525) (lf 1144052860663447738) (lf 9932718100)) (node (lf 126455515512999) (lf 14564384921) (lf 3547567) (lf 1126034055449444378)) (node (lf 1499191) (lf 16443547845) (lf 9297978747454954586128) (lf 1499191)) (node (lf 116561924391109) (lf 9298226494919463764140) (lf 115457848393736) (lf 116561924391109))) (node (node (lf 3557007381) (lf 7718264915) (lf 8523833463) (lf 13153894422)) (node (lf 128104984289445) (lf 8389369941) (lf 3277139) (lf 13153943620)) (node (lf 16711622837) (lf 15638257863) (lf 7895981168451274506268) (lf 16711622837)) (node (lf 1646665) (lf 8255365235) (lf 11140382732) (lf 1646665))) (node (node (lf 972878685320454280) (lf 134705007206611) (lf 3482023) (lf 1098968476816801818)) (node (lf 59926403915789) (lf 14967070879) (lf 3228009) (lf 15838576714)) (node (lf 16980091061) (lf 136905372803273) (lf 7822347323339725979692) (lf 16980091061)) (node (lf 119310502109321) (lf 1135043461982617780) (lf 180238) (lf 119310502109321)))) (node (node (node (lf 110512261243017) (lf 129757137731789) (lf 136905775554777) (lf 1126008766681628686)) (node (lf 160531650773029) (lf 135804116164807) (lf 3326245) (lf 1062958370958917658)) (node (lf 1482805) (lf 194621209395302) (lf 3375485) (lf 1044943972181033030)) (node (lf 1548473) (lf 1941613) (lf 2105370) (lf 1548473))) (node (node (lf 9346855575561) (lf 14027432137) (lf 68727732084845) (lf 134150351650836)) (node (lf 22542605918217) (lf 16711885001) (lf 3342661) (lf 115459727441956)) (node (lf 135802102669479) (lf 1892455) (lf 9371909838938003128336) (lf 135802102669479)) (node (lf 1630279) (lf 13503584177088205996078) (lf 8707754990291166740488) (lf 1630279))) (node (node (lf 117110136316053) (lf 14631469267) (lf 140204578693311) (lf 15570108438)) (node (lf 6789194545579406164104) (lf 14832853197) (lf 3539285) (lf 134153572876356)) (node (lf 16845873339) (lf 15503777959) (lf 7822347314543632957468) (lf 16845873339)) (node (lf 57729259970569) (lf 68727329415253) (lf 14093533196) (lf 57729259970569))) (node (node (lf 6107389979) (lf 134704470319253) (lf 3178765) (lf 1044926379994693658)) (node (lf 15906218149) (lf 778329) (lf 3244397) (lf 127557442535506)) (node (lf 4228341815) (lf 9150666052579048063176) (lf 9298122878036193493036) (lf 4228341815)) (node (lf 8560226109437932765320) (lf 66528440148023) (lf 115454224056334) (lf 8560226109437932765320)))) (node (node (node (lf 109962438312073) (lf 43435743043599) (lf 9445854496202495295672) (lf 9932292116)) (node (lf 125355869667493) (lf 1777753) (lf 3260711) (lf 137447141359642)) (node (lf 101716973625493) (lf 15705358564) (lf 3473789) (lf 1099005860212703306)) (node (lf 1613893) (lf 13429788191944845393964) (lf 9126920200) (lf 1613893))) (node (node (lf 114361021759633) (lf 14027399313) (lf 139105067245805) (lf 91262015455254)) (node (lf 97318121824421) (lf 67626072694859) (lf 3260743) (lf 135250937036836)) (node (lf 8120639543) (lf 7047274535) (lf 7895981166252251250712) (lf 8120639543)) (node (lf 1468229559387799623) (lf 7584194665) (lf 108856348885004) (lf 1468229559387799623))) (node (node (lf 116560313417877) (lf 102762974726248130400632852) (lf 1056895) (lf 16778215446)) (node (lf 8560118009301034107016) (lf 16980353237) (lf 3162467) (lf 115462009143366)) (node (lf 4094009373) (lf 66528037642281) (lf 9371909845535072895004) (lf 4094009373)) (node (lf 110514274869385) (lf 68727329169461) (lf 16778215436) (lf 110514274869385))) (node (node (lf 120958896832669) (lf 134705007206597) (lf 3293455) (lf 13153894426)) (node (lf 12819226791) (lf 729169) (lf 3285391) (lf 137453047332946)) (node (lf 12819325087) (lf 9150666052579047833768) (lf 9298122893429356281928) (lf 12819325087)) (node (lf 1486246156383649867) (lf 113039213249465437307715638) (lf 11140382734) (lf 1486246156383649867)))) (node (node (node (lf 1207006484530069517) (lf 13960339654) (lf 140204713140459) (lf 1098959680723697684)) (node (lf 1324114368627277863) (lf 5973385241) (lf 3506485) (lf 1126027458379579418)) (node (lf 134702322458773) (lf 15638241445) (lf 3383707) (lf 9224471030620763357266)) (node (lf 178126521434181) (lf 9298240007368016167116) (lf 1062924286098096136) (lf 178126521434181))) (node (node (lf 221207) (lf 6107603027) (lf 9445872513900345000124) (lf 134148203429910)) (node (lf 128104984289447) (lf 138003676356819) (lf 3195211) (lf 129753513033766)) (node (lf 12416639129) (lf 7986798663) (lf 6862900449926877265948) (lf 12416639129)) (node (lf 1035945575865450695) (lf 1153054011328954544) (lf 108856348983308) (lf 1035945575865450695))) (node (node (lf 13745439023113) (lf 119311307530437) (lf 2105593) (lf 891802890870751258)) (node (lf 1925295) (lf 1826911) (lf 3309923) (lf 135253218738246)) (node (lf 12685107357) (lf 136905372803303) (lf 7896161319033439420456) (lf 12685107357)) (node (lf 128106595147913) (lf 136905641074869) (lf 1126008766681628684) (lf 128106595147913))) (node (node (lf 270365) (lf 9003002018649834406036) (lf 3391773) (lf 15570108442)) (node (lf 3288702993) (lf 1827025) (lf 3277173) (lf 137454523727976)) (node (lf 12819226783) (lf 8255283307) (lf 9298122900026426048596) (lf 12819226783)) (node (lf 59928551710789) (lf 136905775308983) (lf 14093533198) (lf 59928551710789))))) (node (node (node (node (lf 1188989886728896521) (lf 130306960629957) (lf 2039929) (lf 16778215438)) (node (lf 1319065) (lf 135804250415303) (lf 3195173) (lf 1107993268392067098)) (node (lf 16174686381) (lf 876647) (lf 3187075) (lf 137455463252086)) (node (lf 1564861) (lf 16846266603) (lf 270362) (lf 1564861))) (node (node (lf 1216014783430656015) (lf 14027448521) (lf 1135045110511911098) (lf 115458653700116)) (node (lf 126456052383911) (lf 14564368585) (lf 3178821) (lf 1126035154961088538)) (node (lf 65424767508519) (lf 16443547813) (lf 7600977371862391160848) (lf 65424767508519)) (node (lf 125358017413317) (lf 9298240007367613317292) (lf 134149546344456) (lf 125358017413317))) (node (node (lf 5704687637) (lf 12470512453668972429395) (lf 115457138711704186634616894) (lf 13288128534)) (node (lf 101716168319113) (lf 6241820701) (lf 3375445) (lf 115461874925636)) (node (lf 12416524441) (lf 15638257831) (lf 7895990175650529263644) (lf 12416524441)) (node (lf 57729259987013) (lf 7986896979) (lf 13153894412) (lf 57729259987013))) (node (node (lf 2080612379) (lf 121510330785941) (lf 3514795) (lf 1125990074983677978)) (node (lf 11879686309) (lf 14967038159) (lf 3309929) (lf 16375513162)) (node (lf 12684992669) (lf 136905372803241) (lf 7896134299634698403884) (lf 12684992669)) (node (lf 128106595131529) (lf 1117027413064843444) (lf 115454224023566) (lf 128106595131529)))) (node (node (node (lf 92369178460297) (lf 129757137707204) (lf 136905641238745) (lf 115454224449550)) (node (lf 160532187643941) (lf 135804653068487) (lf 3162407) (lf 1098987168514752538)) (node (lf 64324987297813) (lf 1892581) (lf 3391869) (lf 8560235114981610897478)) (node (lf 1548465) (lf 62129722466349) (lf 13288128545) (lf 1548465))) (node (node (lf 82209907429036952849072136) (lf 16174948557) (lf 114852675792889672658419804) (lf 135249863294996)) (node (lf 57727112241189) (lf 14564270233) (lf 3162439) (lf 127554355527716)) (node (lf 135802505322663) (lf 860263) (lf 9372080975723843518480) (lf 135802505322663)) (node (lf 12027736550504854519879) (lf 13503521123394619293742) (lf 1062924286098489352) (lf 12027736550504854519879))) (node (node (lf 98966516727957) (lf 14631485651) (lf 9445881521099733975230) (lf 15838576662)) (node (lf 8560081976655523119240) (lf 16980353243) (lf 3318163) (lf 135253084520516)) (node (lf 16845889723) (lf 1108013067185733798) (lf 9298086840443081441308) (lf 16845889723)) (node (lf 114912455614661) (lf 68727329415221) (lf 15570108428) (lf 114912455614661))) (node (node (lf 85837127663781805736280084) (lf 134704738771141) (lf 3326221) (lf 1062940778772611098)) (node (lf 1433647) (lf 761945) (lf 3309933) (lf 129756465823826)) (node (lf 8523341879) (lf 9150666052579048063144) (lf 9372080991117006307372) (lf 8523341879)) (node (lf 8560262138234951729288) (lf 113039213253971786519593046) (lf 127550328356878) (lf 8560262138234951729288)))) (node (node (node (lf 900812294652559497) (lf 5302214671) (lf 2056315) (lf 738671705165348884)) (node (lf 125356406538405) (lf 5973401685) (lf 3309863) (lf 1108000964973576218)) (node (lf 134702591025317) (lf 15906709733) (lf 3506557) (lf 1126029657402867786)) (node (lf 46734412161093) (lf 139104127639757) (lf 9126985736) (lf 46734412161093))) (node (node (lf 188437) (lf 16174948497) (lf 139105067245789) (lf 213014)) (node (lf 101716168335525) (lf 50033349713947) (lf 3293511) (lf 137449960325156)) (node (lf 3825541145) (lf 974951) (lf 7896107267041817853976) (lf 3825541145)) (node (lf 118211393167559) (lf 132507057856689) (lf 180236) (lf 118211393167559))) (node (node (lf 3691241495) (lf 102762974708232082422267924) (lf 1056893) (lf 945864778902454294)) (node (lf 1433773) (lf 14832803997) (lf 3195235) (lf 127556637229126)) (node (lf 8389107757) (lf 62129453998121) (lf 9372080982320913285148) (lf 8389107757)) (node (lf 128107132035271) (lf 13724936103172250681396) (lf 891820483057057804) (lf 128107132035271))) (node (node (lf 990895282853224596) (lf 121510330671253) (lf 3326223) (lf 13288128538)) (node (lf 104465417232550) (lf 106390194915959185433296928) (lf 3309935) (lf 129757942218856)) (node (lf 17114325179) (lf 9150666052578913616040) (lf 8855365009061525962828) (lf 17114325179)) (node (lf 1486246157188956235) (lf 140204444672231) (lf 13153894414) (lf 1486246157188956235)))) (node (node (node (lf 1207006484530167821) (lf 14899871951) (lf 139105067163867) (lf 90169885884436)) (node (lf 1324114369164148775) (lf 14564384981) (lf 3350935) (lf 1108015258624950298)) (node (lf 846777897163456660) (lf 16443613413) (lf 7895891089861657165840) (lf 9224480037820018114642)) (node (lf 178126521466949) (lf 9298240007368016167084) (lf 107761266884616) (lf 178126521466949))) (node (node (lf 679959) (lf 7718215763) (lf 9445872513899808129212) (lf 137447140966422)) (node (lf 128105521160359) (lf 122060556427474) (lf 3244363) (lf 135251071254566)) (node (lf 16711622839) (lf 7986798631) (lf 7526983236581629083676) (lf 16711622839)) (node (lf 126457663258823) (lf 7986913395) (lf 115454224056332) (lf 126457663258823))) (node (node (lf 84628054252200188107194376) (lf 134704738771155) (lf 2105585) (lf 945846087204503578)) (node (lf 128655344124076) (lf 14967070935) (lf 3342691) (lf 137452242026566)) (node (lf 16980091067) (lf 136904835915977) (lf 9298122875837170237480) (lf 16980091067)) (node (lf 128107132035269) (lf 139104664330421) (lf 1126015363751493644) (lf 128107132035269))) (node (node (lf 270361) (lf 1761367) (lf 3473693) (lf 15838576666)) (node (lf 11879702701) (lf 1810649) (lf 3211639) (lf 134156257230956)) (node (lf 17114325167) (lf 7315742795) (lf 9371909876321398472788) (lf 17114325167)) (node (lf 42336231399437) (lf 1144050661371723990) (lf 15570108430) (lf 42336231399437))))))
set_option maxRecDepth 524288 in
private def p14445 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd6a405c20103fa171a404c4d9061a12fc25b84ec892b008c24a47ff868e1ffa403c5f703921652402c21503e9200e14081b2900308a40df47ff81760292118c23102091ff618e80cb03ba0dc23fdc1c504fe0702050c12b01411fe6128872a8fef093412582850579057e214842302be11023fac16508811fce09f84108fe307e4159824c8fdf099412644ed842a13b40d847ed83fa1fae26c830d097e12ac3f4c1f7056609343f3c251033d1f9613481a883b3075c0ec82bd049e093414482650609099e133824c89eb071427a47a984fe1ea23f1c14908210af615d82bd06091f8618d81d3034d1f7e2138441030e114a3eec12b08a91f6e131824c8fb309a4125423d89b20c3425f84ab04791f5e01f86328fab084c1d347d384520eea3e8c3b506b11f3e01f86448f9b0c6418a47cb83ce1dba3e4c0410ced1f1e0ea81a88f8b073c0df47c3868a074c0df47c1815a02323dfc47b0f751ef611281a68f730d143dc47bb842606d20d7c213035d028619f80a08f73074c0e047b788f606ca3dac25103551ece0fe83a68f630c6c18a47958e6207d23c5c0ad092108f60cf823d03ed1dc60e581b28ecb02e4049473d88120f6239dc2150e7207d208bc117016e144231dc329013118d608c80988a1300fc31d401d840200b400e44f589ea06fa283c1c5042206fa21bc437084d141639e81f48a0310241f9c4d709fe0fca27ec03f0c6910ae21583b3072113ee19481aa89eb08440fa44ed83ea07140fd81a6899f08040fa44a5842a06d224fc279064a06aa22ac3350e7510ce22b843280df01f4037444788aa111a018c081006110c622b8430885f115c2174483894a120a237c49f08dd11ae24f846a88d3133c23444c98a0a1322271c4f509f9138628084ec89bb142427144d18a0e13ea22dc50709c10c3626e830c85ef134417b4459888a0e0419b83b0805f0204017435588b20d521efc45b07bd117622e8770820b0224082474b81121e5224dc0870f15117e153849a810b116c3b24033811200ca01ac089006901ce042807280eb021403a43bd88be0ef21ddc45f07750ee622f83b880c7021c031444188b6110220ac45d0829114e22c845288271174209441188ba1042041c33b0e9501ee041807a88a31164228444f88b2113a21fc45b087d10f622d843c8877116c21d44a3807e19020c2c185094a128a39dc0af013d13ce279870707921bca392c385067a0a0415a873a89e70f1c1e286f484430c3439284f2843b088417e821c8f5f0e0c0fa47ad8962121a26ac4d50619118623081f905661ca412747ab87061d023d4c2b3049d1ca613f87288e6f1cdc0fc477d8efa06c23d3c77b03351e96129819c8333071c0cc4477893e11da23ac4cf08e91e8e14181b48a0710241f9402389ea140a010c0210046148a3a3c1fd0e8d1e861bd84da8f3f0ed41d7479d8a0213ca3cdc4a7033d1e6615c87408f2f0e1415c81f889b7136c186474f8e9e027a27bc4bd076213c628484f089bf137c18644d789ae0c321f8c1c7033504160828034875b0e0c1d781f5098213da1aac2e308a507be1d6835507e107b60f6830303dd08b611682cd06091e5611a803487bf0f7c16a843c80ef021403b443382b210ca23ec31b08f91e4e19081a68f230be417e820c8f1f0a841738227060901c603e8155003201c23c6c26d04991e2e15280628f1306940d48321041911e60e984788f0f0c643c2c34306291d6619387588eeb07540d344d38a2e120626984808e870c9418a44cb865206a202fc07f00bd11e618d836c88cf119c265446588ca11e2393c77509910e8e19081aa80bf017c1d1807089ff142427f4511864e025a23ec1e7034d11ee393830c874f0c343a181f4874711f4288847a86ef0e9c18883a286eb0ddc18783748f07032c04a478186821dfe0d9877d833a1dee39784ae8a1f14442874779891a0242247c48f013d12ae26784aa86c30d8418a4777869a0c523bac5050a25129e18684a70a0e135239fc1ff0e7d126e116849a8a3b0c6c0d5451b84960afa250c31d012d126e0d081ea82a30b840a8821b85960b340d5416d894206120a8c227060a074410d411182da0442099c51d0a3504460a88133030a126c0884773830a126e24d851109411dc615684128edf0c6c0d4476d870e0e923b5c38b06291da618b831480c3021c0304767870e0c523b2c2d908811d8e08a80b7012d1d860278055055605d2032c087055e01920bac08700c901e6041817500f111c6238850909791246186849101391d7e39184bc88e7124c28084728ebb09ac126450b8a02142a3adc327062913a628384e88eb3047404c44b7899e12da247c485091d126639b81b088c7118c24c4757893206d423184b88eab14242384751842a1d423a9c4b7099e125a3a8c37f0e831d0418644bf8a0212fa246c4630919131627a84c48e9f0c34248c4910a12135a3a6c0af011d1d2e07880a08b1b071c0d845858b1a00f42c2474984021d1a242c507090911b6283846c8e8f0dfc3a2c46103ed1d0e39284be8e83137426081f88e7f07dc39ec7310335130626784c088c31304186846109b91cee0fc8739836a1cde25884bc8e6b07f4399c1f7033e1cc625d872f8a0e129a396c12b013d1cae0fe819e8e530c340da872789ae12c628484b089b3136418647258a021362391c5090921) (q (ReplayFast.packedGroup 6 0x12ac26084f5033523e61c18217065e1d0247bc383065e0c32110c381044123d6197868a91e70f2436f46bb865e0cec33643ad865e0cec35d439b842e0eb2143c39b1195076e14381db0381105609f8414894b085439b84a490df0c3c43783b891d30ccc47448f18cb60c8c33f48ef91de0c7c18b86f891df1bdc18c86fe8ef303943bc45c38b860ca42e346b18d620ca436548ed8d920ca435748e991d21352475c20307e123a639783f091cf101c1ad48e587861be2471c0af10711b3e1e386ce916b07240d8448989120e4a359c3c30d651dc61e18602871f0ccc3b84061916a004a007c061001d0d660428426855f071c242872f08b602341f8838f06b101860308063055e004a411c2e110451f4e0e2821110c50e6e44580c1014a029c1cd87d29173071413f88b891c30e0c26f48df87061efa152c143054a05d220dc42d08351226270848891bb05fc20048db861e236a0aec15d00ed236e14282a704951f561bd81fd0fa91d1615c874491af0dec18647d3836e235c0db87d306e923662f2803d0bd1235e080837485570aac03148d5838a22e2469c40707b1125619f812b013e125428148bd838e22f23c0c1c90f01234616f8292919f0aa412548cd8596064a465c1dd038123261e9835a918f0944125827f0f6d1fa61bf87e8918b0dfc461c1fd0f35230619981c7094d22fe01f85e48bdb17b401e85e680cb05d403282a503791d2e05c874a8f3f0dec3cf43ef87020fba3dbc3330f6d11c61c1847090970dec42547b386fe1eca09ec0b902791cf61df873c8fa30cbc3e84227844a089a41ec3351079140e198850290070cf440141af867206ba3ddc3390f75037e1c480de91570d0c455436f86860dba218c2c90861034619282790351033e0688191019d02fe1a180be8a1f0cec28748bd868206ca3fec3450ff910ce164843291770d340e1488b868a222a45cc34d03810e6e151839a884305dc210416985b205a245bc329034d0fb61f6835a910b07340ce40b7814e02a405b80b5110922d60a38062844f0c041818227034e0694192827c87eb0f141fa48b385c6114206fc0ed01bd22c626a84d107b522be146824e87eb0cdc22283f4915b09a4126447f88fe00c2455c31908160db21b7c31908160dba454c2b50e8922461be8890914f0e2c21348a58682027a21bc2cd086d1ede0e387b684eb0b4403a426f84de09d40c94471842e03c423848a38382089c0e148a1870e10d4213420d859a083244fc1d503810ff6112880f049e0ff4126489d86f6135244dc3430f611e7e19784d90f3a1e7a44cc34503a60c6c1b8489781ca023244ac3810921224e20583e2912310b41e0881f903e0e52218c1590861223e18c840b06e522360a08139014d222e0ee81be846b003c00a82350209163619782190b1920661c18818854f0a9c14f81c091070be4180821e87bf05941ef48778956139a2c2c0a702f204e42c248438652025a09ec74b028604f443b80968e97003c3a5884285d7220c0c0c21704321b4a03dc18105d601ea444c2cf087d221e052830f0129221607a8122910717e410985fa874303b419183a0889f0c741a1876a88430b8c210844e845b0b7c1164881876a0e4a43fc1ff03350e96076832307491e560ff8795033d21f604c81410129031e063809690f707340cd4879805a001a119c2330779061e05c818690bf0b4c0c94187812a058404b40f786460e24075818f030e037c04c809501ee059405d885e90ef0c3c053420f844a087a105c20f0602082a43ac46b095921ce0e4819a90e30d34054405d80ba0022437c0f302120292436c0c1014908b6150822c90d7085c0fc447183f211c40144089896e21aa043c089010e02e4007486b867a06ca434c39f0742059416c843c90cf0ccc0e383590362219625b84e690c70d340df486186260c3c42fc3a5073e1fce11783bc83cb0c8413581ab0352092c12681e505be08b21fec29f05ce064a1f6c723096206cc1f6809e87370ff43f943638546104a0b4c169073610fa1b0c36306c1203e16682d304991fde02a8051028605d23b4c3870ed102fe05f812d014d16162c2880e83b316140ec478f8b0a1fda15ec585057908b62c2822c860b16143c741518b0a05420c9c5850609048e2c281928243048c0c6812084430cdc110484b865e212c26b447f88ca11fa42ec0b10139216e391808290b30d0404e47a3867a1e8a42bc3c50619215619a84d890a70cd4248485189d212ea417c1ff074d088622c83c504410fbe1e2882f07dd213e19981b0909b0cec26c484b89ba1f42424c217074d126610a8498908f07ec24c484584d6092a421c0b900290fbe22283ee9083134426a483f864220ca41ec0af013920ee05c80949073043c0474837863e0c5241ac33109b120ce1c483149063122c0464503877e140a287c0f101390bde28782f6894f129c0ce47fb8ff60d6a417c02309b52036198880c905b135c26e835a9057084c1c18339093312640fa482981720292413c3870eb51e9e0e387a70361058e191831480e701cc03a816300a50aae17f82fb05560a9428d482585ae057403a482385960b02410c1010775207e27084d8903b07141b8481b850206d240cc21303e9205e2f480410bf905b6287816c902b0dac1f3481384fe2046128824a8fd307f43f4480f82c203fc0c9480d8812) (ReplayFast.packedGroup 6 0x249a1f3c33d10ad052608e87590a2205241f3496d863622ea420c24f049a1cf61448263032511fe1df88410e7903f607e847e8eff0c243bf496b86220f9a0f8c785062a0d240f8496982561d3a39bc2130e6e1eea466c19d11790b4e18d81c1037e233418d82d28fcb0c943f2496786fe129249cc3851271069e44f81a7037d2196432884e926b0f0449a496585721d1a4b1c2df0581251e1bf89468e3b031404a471b8e421c741e2871a8e430f241e387208c2700fc01d861289ef0e0c27b886b870621aa4b0c34903870a34127824b0386228c17082cb054e064a3bac2e1044a064a169c2e710010a7e18d88cb0f961dd4445829f05a60b9c466819282a3074c1a2831b051a06f441a8151049d16161a1858492bf08540d8495d8f721f0c0e981a785ce069a439c20310e520b619883bf081220b24adc217070607fc0fa4745870a1d124acc34d014d255e0a380d292ab084c3d3495383fe14120d3c1a703520894138495188f6213a3cdc2030f35123e247808e929f093c12582b304a21cd24a6c1b30619252e10a846090230cd438841b3896e12ac0d9819d84fe20440ce473384960acc3994949842a1e9a474c37f03fa23a24a3c1fd0931251610981fd0f4d234e12888d2926f0ccc10a89368ef712c43dd43998732093a1f8c1c70ef60fc2039c07300a1250e0e388eb0ef71dec495447f80e2006423f436782120d9c1de42a18542064a4a0c3c90d0924fe18583090e7524f61e185a68acf053c091456184da092a17bc07d05920bdc2194233821208ca22ec36508b90da62078192831f063c1de423386d208ca010c567004215820bac14b056205d2208c2b1029610420b7c16f088d24ee145824e91530f24454493987920ad43a044898706039410083b509111396020867887270ed41bd87d107261384272492f80821a02152c2a500a1200e19e83c708f6200a3c7c2690f1d11ce1a0821901e211ca0c8c191077924a62cf81c70b41134e0e581cd0d8501be269806e92171b2c0ff86e48063000c01848bb84d608b23dec34d1176228c170819282a30b84165825d032605443de48d785d20a4a466c22503be069a42cc2e7034e089440048238496208c127401383ba004a31ac6350792242a421c18d0282013a116c22d04951d4619987508eaf0d043ab88588b070ce446b422d8b0608b2400c583100109c62c1827085ab160c16a478f8b0624ba3b1c5830ec502ee2c180ba84df160c13740b78b0602da1fec58307f907962c181e483b3160c0ec43dd8b061e3a15ec58305790c162c1830482a3160c0a841938b06064a091c58302450e662c1830f03860b84451824b11b623321bac2c310860c7445b81a907320dc41ba834305520f740a284108f2b0c2c3ca427b8b060d24165827b051a228c49481c2926f0dfc1d3493586fa0c3220dc3c1083524c626088188edb0c7c3b6473384a21cca48cc3171065233e1a48914875303b41d444cf86fe133a110c0f1044122262428838896b02b40474023896a008c281400788d2001a239c02708e6027241bc387106d20d60e9876e8a030cc42804589877e20d20b1c38702c5160e2c1803d0b1109c613882770325219e18e8918829305243f7c10301a5126e0a3849a8f070c6c1b9436388260d8c467443b887622243f7843e893b0c743c142d5853e0b540c943d382ca10f21d4c32301290b5e117820885870ca404a429b846e24c2061c0e701860252043c34d010d04d60578335038e1e9c43381b10efa12bc25c84b10586121422d8463011e0d6c04f809d02a604d414d83d3008e044c24e846704aa0ea411f84d6809f013c02982d700e9227619b889c92670d1418a4887845220821d2c38907490b6e191839e816b02d4443407785b601d2025c04b00ed24c60858034910f039c0798886925f092c192822c925b0fa41f082ad028a104a116c22d035104fe0ff81f6827304e409f83e292570ccc0d9422d835608b4126492985c2064a42fc2e7043d20060d481a7053e217a0ebc1d710020db2288c11d0a210fbe19b83ee8f4f0ccc3d34287869a0a1a09ec1910279224e18c889292370c6448d41db8692076a465c34511951dde1c3831f0eed249e21a8422924b07340598878924703b43ac4921821a016c02940bb863a02ea48fc17505fe01d248cc0cb012d207648c881c8edb10d43b6481d868212c439181b1103a216248ec34b0ed5101e203837287770dcc08483ba81770d1c05d491b88160f8220dc37d0835218621a88a1084a21841aac18b06a92076055881c81ff0cdc1c080fe92330ecc1d74911886a24444504917886a0fa23b1c0eb0ec6048a48ac389106d239e1c1871787021c5a34ac38307021a52446c10d11ce0f9a353c869013118d635383c712151226244808c87eb0cec19b867081ff136c01183f481d703ac31a4087810e03fa442c40b07cd1ffe2f486830256020a02ec1cd0162221443a805c8b0b102c1ff4179857207da07fc187105202e441d80a7012e03fc0bc888d024502ee3ff80bb012e161404a46038c0e0f04301491387161d6a483c9070ca52446211890f82ee114a486c3e907c205141b1490b8d2e0f1434c49098de60efc3784907878a1952482c6c1078a1afa481c68312030f14342473586fe1cd247fc10f0e7923f61e386e891f704ac31748e1865e238227ac1fd06fe))) (q (q (ReplayFast.packedGroup 6 0x66c12881c5058107c62058585080605ec45941a788121fec281419981e20e6a0cac1cb01620cf426e83ec83230b2c15387bc831f09ac3b7418b844e1f120c2c1c70332204c4954177877e14020bac3830e6d05ce10b84f682e30e14454416f89a624a20acc333055d04ce099863a80930564024416d83aa069a0b0c3c30e41057618d895c82b70c644424157859a1dd20aac34710d903fe1e280fe829702d43b1414588160c641f08165110904de20182e9080104ce16183a3116e0f7c1198376823f0e8445b411b868a0b4a085c33510b9041e01e864e81fb00f432140f987760db2074c03d0bc901fe48585d080e300c40c9406f8676148202fc7ad0119016e2d683b50b55012621882c900dd00be15e824e800b0014017831f122e058421a83e1028a041c0918387062a0d741de83030092104a025c2e9121d00c621382e3084900be18f843507c200bc207891b070e00c449988d711a2215a018c02f063e10d41f0838700620d7c18a4031886a0e1c002803101b21092018c24b122e0c7c21a83e1028a00141c3839d02c200c40918177089a109c21b82be806310d4017891b063e245c1f08145000a0e1c1ce81610316114c17c82fd009500be21a8387063e0e7448b83e1028a00c4209892d122e00140b0831f086a0f840a2807f005d012e03f8208806310d41c3831f122e00140b083e1028a00c409180498896053c212403181d20012017c2ff06060822010c3690779006616682df0325002e1178446800b0e1c18f8435073e0f84002835d0ed100163b6804910ae0b340028775070e0c7c21a839f045e064c172883707c2245c0a28413077a040408580f905ba0fe41fd834907d610940ad838d0796105c018811f0086012c13a820900b605d40ca80d10002071400c800b005e0084163825b098e1334099848300be01c42b785690756158a017c2c504b61c9c21740218a9e155c1d585488017064c16e841705de0bd414b800b085e143428a851702661194240802f004215540b7854a805f148c0b9852c804301c4010802e80330bac040854d0a5200642b2405f8a5e05bc29240058eda012442b805f000901fe06884cb023d017e11d805e80fb18dc01c861480bf0bec16682be80931db41c3831f086a0e7c11783e1122e017c166804880bf1db41c3831f086a0e7c11781451142056c0bb8123076e017c2154005870e0c7c002831480bf0bec0c8404985c6064c207840d06aa0ef2002c387063e10d41cf83e106ba0014213842507ee1082002c31f086a0f841c3839f06ba0cb4002827f0eda08bc0fd80490496017c0a583f70692215c15982cd041203440e2807d0daa01fc415860e80ff08640d884b3097e00f4435869280fb196432b85e70706126202fc0490097245c18f843507c20e1c1cf835d0eda051402580fd10ad012e16680728093245c18f843507c2056c0a2811f00631db418f843507c20e1c1cf822f06ce0252002c76d070e0c7c21a839f045e0f8448b81450096046c166800503260b8c212815b06ce025408f40058eda0e1c18f8435073e08bc1f0840f031e245c18f843507c20e1c1cf804b023605140028827023d001618f843507c2103415182ad0562103c14a876d059a0e1c1cf822f071a0f2c20b8421084a05741de80f902120404085807d10c200c42ba856d0a76157c2958553026e001400c81550092017a018c457085e144c28a85190992119412a80310a6215142a1854700fe055c09b818502e21552018c0490a6e14d428f85330032088c018407d8afa01f42bf856b0aba15c429c855108ae055c09b817102da10ca08dc145070e0c7c42b88a102ee056c09183b7062a03f61fb841305f62442025c387063e10d41cf83e1122e051408d8257052a012c42b88a102ee048c1db83e70825012e12b82ef05da0a5448b811b00861db41c3831f086a0e7c11783e1028a0e341e58417059a064c17182e505be012c2be85590afe10bc18a850d06ba04cc20983eb02e5012e1178295059a064c16f82f505de0f2c20b8299053a002c2178513099209640ca8208801705142ba856d0a7611740f8804b001600042a980fd0a55095e48b811b00861db41c3831f086a0e7c11783e1028a0e341e584170a360b7416b819501a211741b283eb0892215c17282df05c209d41de810105e20bcc12b84c708ce04cc28b842f0ab605cc2c042f38ae215ec1d5857e85e30bcc17888610afa0bdc2a8451b8eda0e1c18f8435073e08bc1f08867059a064c151851a90c30b1c162855288430e1c210886090cf0e1c18f843507c2215c215c8a102ee114c1f3c3f706290b5e17c876d070e0c7c21a82d7073d0b0648d842b1155022604483e685270dec440401783ce1f2c43380cb009a005a097c2df05260bfc160412d825e04b409142a5854a092a20ec41d0f6125de08e80548e5b0cfc3964975838e1f421d0c389075208cc1d04973869a0292154c34503a60c6c1b682a91069148610c850f01e2124c3ce83ae85a7074c169441988320ec2040c5b7007a16ea00ec0e5003901f6040807d0a4106462248191082525c6326803d0cf9111e08483bc82970ac40a58412872f0b641cb843e82e705cc223429185fa0c0c14847398e7207ca4b7c77b0979245e18f8916891f0cd4057848e819b102c188831311560dcc08480cc924f0f2426a4857870e) (ReplayFast.packedGroup 6 0xa2400c8204848f0eac19f8685070a02fa047c68b129617ba004c67b0352008c32d8211000309bc33d8679000200240f3859880131a141c2833f1202136c27182b1091a0c6c0c782470f9609443408619021e20e41ec80ab080d000619f8001015a091c0c7826b038a1a14158846b091a0024490808e84df19ec13487b10f960de42cc8901067e0e8c05f42478d0a166419f80ad0d020ac424688390c31089644c847905521f8a108c2690fb222b4112896283830c6c45d82de835306a434141bf913e075442c81be835306a432d80230cf2070401d81a304dd070601183250ed506a60938022832f09340a9c24b02530acc13f8174824f0c6c3b541138c3a00dc31e410183520f7207dc36d0fb100ee1908766804719d4341828f09fa008c147803b047618d433c80fb0cee0cfc1c284db098a0ad41408803048e065c0b840fb8cf21a4411d86350d2a0a0419f87be80770cfc1db8023051e08ec31a867900760b341c289270e5e03ec08081c5033607f433f40fb870a0cfc158846302020714284833f015e1cb407d831f0381040610881be81f70dbc31e403b867e08ec31a8679059a0e1415a8927090a00ec1ef8919022619fc08080fa82271d1c2ce40fb867e02b405f84b50f821244093812902a6044c07d858b0b0e1dca1efc88b0423084449c43b78fae0a3e34180230cf20a3c339866b076e19b41e2838506620e842dc43b7851e19ac01183b687b71354186872f09821fa433c43b7923219bc33983f50cf20f141c287ec83af075c348412f849a04bc125428f80460a3c1db865a87770e141bf86a0876f1a5448082b787460adc33e428f804619e41db828f0c6a1a641c283bb0d120cfc14bc4d709620a5c31c43bb870a0cfc31c812b017e166c4458211105e16fa147c9010d2a0cfc33c84d5061a1cbc2608919051d0ede32f86790cce24643318385078a0cfc3f643ab877e0f1435243a3825618da15bc33f056d0e860ff87ea873f0a043dd41d783fa206416e84bb04fe1cbc3fc824a802b071400a40238d06075c0118668873713f4335402383a2008a080c253118902360ff85ba804719d433c8101004619dc33d833f0cfa02bc0e381b30916023409a82150bd1008e330865d038e008c33181fd1055008e41b8665004618ca080c6750cf21da4080839b073b0dfc33f439b83460cfc173c4d5061a1cbc260867b051f1fa433f41d783a2075a0f7c48d11c1075e341867503ae07bc32d86690cf219f433d867f0c6e04ac05e845484df0cfc33e867f0c6e02bc1bf896883df19a441b865b0d0219f433d80af0ed618dc24a827f0731075e33c8101025a075c33886870d46094c1e1833b118a1da434f41d7825a040433c86750ed2075c129868083af0e0c1e3833709aa1cbc395867e825b1a0c08086790cea1da433f812d03470efc340412d87060cdc44e830d0e5e13043f4867a82030e2c3e640bf815a1d3a05ec46305390086205831b06961ee401081d7017e0a3c05e812d04de0512010c7c30f720b9c0e9834d064a25cc44c83730202221c114802104de081c0d1412d869604b409188dd10e1070626f84d5094e123422d8251111a023a0c5c337015625cc4ac80ef024a07ba0c4c11d01a200340294141912210b40fd87b507b504ee194811d04f2056c0a44137869207540e0818b051e2002066c34308161e1c0668783031204ec0a081370802224c20e845086ef086407887568537032c3fe829b00250dbe3d2887710190db61468289050a0c9413482250352064a00ac01508220dca1b4c3191265031e08a80c686cf0294410836e86cb0ccc0e3894686bf085c3d9435d81e2225216bc37f03fa0b5a1aac7d70cbd0b7e30b80370c650186030801085430b7c15043158b2616a40ff85ae860b00fc32742ff91f6185217ec683007a194a17dc67905f300f432442d18cf6074601f8636839f0ad415c867a837b1a140dbc03d0ca9042e0e5810b0ea6213a099c0ed026505ae1ff8415080901de0b58076834b0c9413487d9060a068a028c26b108a06940ea81d104d60a240d281cf036e06e4420819305a20142017c73d005e208c0de41d184ba07440d2416982d210fc0b2863a85ef0ed42ec42f584d60bd2112c325121a0b3c45640cf89960bd43b781a5019e203c43182250f110bd60ea82f3034a203c3c4427d86020c0c13e81a88097229c02584228353073c0d442f3839e1f1c0d2830f044a1f120afc15f00961f7a178c1d30fc90bbe1a28768840b1f6c0c941e1840a07843c942ed83f605c2174c0ed0c750b96134800485c3094411642dd92de206214ec4c305390b5e1468733115d06461a6824b0322093a032c34b115e0a340c8824a80ab0754068405180aa019402842d38162214a166c03f0c7d0b2e01e864a8287192c01e867a80cb050c03242c98f9e1b1a163c02d08e505de41688b902ed0b1621c83e285870dec47342c1877e1c6a15bc0af0e9d008e0958283004622f2158c3c5070a137a157c12b01fd0ab6127834303e10a9e10a8724854b09fc15984a485470a341cc429d895a1fa214cc1cd10f1014e13c8052852f084c3d1425b83a20a140e040a7814e02a405580ef04b50a561e183c90e09096e3cf85071095096610b879e84af0adc47c425581e21e7a119c0f5024502de09680b6844f02c42874223854a0152104c1fd0e56)) (q (ReplayFast.packedGroup 6 0x944125827f035d04860598488819f09a43e340a78032033c1a1868306860d1433b867900c20cb41c180a68093084c024411b81e21162067c019019e0d0c34140cf8cf200641a28677019e068c0d980fb8f1a04a42b040cf8cf200641a28677065a0e0c123408f873e1a0a030c12d0cf501263ca8251032d00660448019011e19e4067867d0bd2018434240198412012400c80650cf219dc0a981b2819f250433d408985a2012418d81f08033023c02486790112006434286830cee240c1c2812f09ae136425884bf0bd2257c40281c503f61e4c15040198112023c02482090cf2196c342867d0bd2240c00c8061839e23e200cc67d0cf21a141c289030d060cc426f848d09ae13fc26e80fb04b61a0406781d5113e0064431828904de0182067c67d0662166413180b3038a20e40d38619024a09ac067895881130124047811b0cf21a1434186770bd20e141538088814f135c25882130f761e8c1408638811f029c024838b0e8608240f3891d054619dc2f48679042a0a3c33d889b0cfa1a0441f865b043a023c43781530c32048408785728547079c024883f0716226c0538679054319dc2f4867d0cfe24dc10085ba83cf01241c587430386029c024867905a20a841bf85e90cee1a0c19e894a814f012405381e705a1029e1c580490e86070c10480490cf20e0c05342a1907e19fa053c38b0e860a5c168838b0e861dac1cc883f04fe1a0c340867d0cfe0cc420483f3024a029a14bc2250f721f0c114885e850f0c9413c80d10356071442340898cf61a1433b86370506022401b81c5031e186207dc2f101f5098e2cc867d081202cc1ad41c383461a0a0dfc33706bd04e60608155050e07744458319110e0dc2096c3c70d0501260e8867b0cea098c0248679037e070c096867d02720a5c4a2867e852f2454340412d835a04b4183829682d71df40b581b0852f19f446388c08387070c33b41bf84c606fc024426786721f520dfc919041219e40328267027219fc33b8681037e12c43dd827f056d099e10480650cf224641dd86770b760ce41d04263809219d4104867904c6099c032830b0cee19f40e3821312a60202133c2630cf208240328267025b0e0c18684b70259099e19c88f484c719e4104876900ca098c33f867703fa253c2f4827f127d098e33c820900ca1da41ce82e7067219da024c67b0d06012433a412d8cfa19dc0e3895f0bd1012609680490cfa0cc434a867912020b32024c0490d05075e15d8266809304b433c81d7009219d433f867d0bd20d9433b40498ed60cac32d83cb070619d420b867f03fa0a7427a846f09de04d42dd80e5003e01241ca41d7825a19e433a8383106e068c33e8331059904be19e88f4825b19e40968263025e1a5c31a8699070a1a2419e8296825f19d4131812d0d0619e448c81d7078a0eec097825105420cf446283a10b810a861e2868d066e23120ebc1d70d41098e3418675025a246433c890107760cdc131830c84df08ac10f426389ea19fa124c339048f084c2304209800219a20a9c26b02a61d720e0c84f0efa05ae2598251097e1fc2098c2130361044e2cc82270bd100060e88000811f0ed433f400182261aec33d81c1022604c40008209048e1a54124865b0cee023c33c869502d61a0433f813909aa1214102875d0bd20acc3a842498d2a196c33e86770d02166409c84d709aa12c4242838f040a09fc4224247838204c433c803b0cee0e740d9826b0eba092c159827f094a17a2104c78f026107060e0867a83cf0a3412d88a3057a22ba0e0c1c3000105ae19081e1045a098c12e8193051624ec171816a811f19e434e869b0782023a093c21310ca1f42089c1d1022500263c3800904f205141cb891a82270cec0988001022619ea066c29f03a60332089c1c1024e0c6c45d86950412044c09c84d5090a134430c810f107202ac056859903ce1f2c4698782841309a43f2891b03be1f6412682cf054107060e0865e83e322ec0d9c619026b00dc31b413183a219d433d81310cf204d400081b30cfe070c0f8805f0cf907c6151868b03fa0ed40cc85ea836719e433181fd0cc2070c13741318cf604d410480010cf206cc12386770cfe04c40c6c68102730f04342413188160c640df877b04fe16140f8840302f609240988265031a10fc09c4247836619e41dd867f0cee0d041ed41b3848e19fa09ac919026a19ea02fc0af00bd04d610480010386196c1518833071a19e416b81b302690b5e34a82cd8742020209ac69d078223ba02fc1c70426213c09a805e856f07c412742a9851a07c445742a386820cd4345420983a20822147c3c30d01094e1bf82530786230a104c67b0cea082432d828f0cf21aec33e81b3815e19dc0e38213036604d4418428f80020a8c3b5426f92aa1972104c67b0ed2082433f86750cf219dc1a081fd06fe253c13f873b0bd1082600082090cea091e16b867884131da433f41bf86fe12a4275820883530c643c2826d0f1a107c48d4023868213c440e40018cd20004341400984f21472000c1a90046196c00081bf0d2a002419f83c709ae1c8c28480af0e5a18da004c679067e0b3400485990746091a0dfc679059a184c192833f04f20bb40d5400985da11f2000c65b0352008c0008009037d081633e868111c618620dfc69507560ada00cc05104d606fc44f82f311b6) (ReplayFast.packedGroup 6 0x15c42d418b80a2062c0af805106760e0c11086050c0e17cc09580ff017e09fc4658594844301440fbc33b0323137c23b8463042e03c4034c08300ae00a2000c00100a20b0c0c885e50caa19441e0833b042e01a43a04191800201440c5c5e5022f195432980a9842e0882047c6fd07821be2044c37f070a1c02000c051013600f40004065842e130c27c841910d5014604480fd031600e40e7834d00ca25c40c88289050a075c0c9838300a206dc05481c30eee1e3408b81070566011c0fe803d03ee190425d84e9011e02020e1c2fd077e070c0abc03d0ca10146028875d02ae1f12054c38300ca25c417e833101520202083c1070cfd074e10b85e283a3187c01b8640831703f404481d10072062c0e7c09f0c31062e03282fd039e0d3408b818a836f191401e86748317057c0de83850662135c27f84d508b6062c01e81b701d1062e0c58680839f0194023803d01d219543298385078a06de15c81b6822f1d6c1368117039d07460448970839f04741b1896a815307fc26a872f074e1f4c0cd40a5869a02a40528125015605da07ec0fd0c85062e2c4879d08120f1422283ef031609fc46a880c82bf057c1e083bf0e0d057e38183c50e0904fe38083c10dfd04e6159815e8113022405d8643017603f601e866881130d4409f80fd0112073c09c8640839f00bc32241398112073c1778139053a11bc2f28597003a16da044c3450111073e17783450c9e022601e808881fb0d1407e808880bf0ce402f414786860aa2066c1471085008601080cc837f0d1c3b44199867a206a09dc189027505a616c8168826b0cec0cc4039807204d2089c3410225069602081d0831f0d0c48c4139868e04e20c4c1890a2105e61f582c082a30e140bc40138116004a0a4c327029104fe09f815103a6063c1504151827e0d140a8828d049e092c159825112321ae439a86bc82a317d43608385120a1ae435f8217066e20bc2e2413f827e05440d2413f839e04fc07441b7844a194a09fc3451232019409f81b7007a194c32783c5037d089619b82170e8106961a681a4843f194c01b862e841f195401b8630834b1ee43e182891106083c10f8229034a0892150c643006e188213dc0370c5109a601e8018832b06542d1425d895623320f7c3bf03de20e2120c7c90da907760ee8648836b135c3a084b1048206d2117c22b05960062115c041003107ce21a88928027004c00c41e5807e19320eec0370c4907661a2831906e207640ee85a483b71394370416b86921daa097c2170f5d01ae0e48213070605aa009c0e9007a004c09780ad0c9203c410b850f092e11d4260802900d621aa0afc4c110d504062878377092e09fc260824f056621aa017c345063605440e9810104d20974112802f045e1f8203cc15f051a0d2444f4069856622ba009c2f90252004c04f821507160d0401e80690c8a09ac3ae81e504960acc0ed864e80d300f42db81ff03e60acc035806900da093403c88250a820ff429f41f383fe1ce40f981e784fe12ec125872f0fcd076e13f8966802704a40098061007a027c324864d015e0bd42db81f10c89057e457828d03b609ec125401382520be41c5806105de222c4658369050a0a34144809f03ae064c0af822b0566004c05581e710d50a1e057828181e20e0c248426f884a0b3c2204263878e0f0c381425b87861b6a12ac37f09bd091e1a1888e845b225c2e54023843203c40114211824a020a104c3c30ba505b607883830f1500ee1a4803a826f04dc1a4816c840b0efc0df41f192b6079e3af850e833f256c1c184bf109901ee0cf873112b501de492887510f501b6159806d00d601a4214842700f601dc29e41b3807a19020d7c3350dad069e058829883470f0c36641978432095209fc03d0c8904be01e8596825301041654113867e2042067c3c70db9027e01c803d0c29023e072829280c300f4323405f84261eaa00cc08f008e006433d805f078e027a02fc08f0cf20064053804700c219ec0468213035a0c2c147867d00be19d4309832d050d0186047801900c2069c0964061808e00643448349011e011c030409f8cd20d2c341408f8cf2073c47b84b7013e033c02380190cf619a433b834b011d033e0238019069a0e6c04fc08d0cf2073c4708463015e027a046c355008f0064023834b022619a2023c6830cf20064053808d039e196c02380cf035e1a54196890309ae12c426c84bf09aa1344187867511760844094822d09da09440cb4129861e22ec19682e10251033e0d786951206033a094c61b0d1e043c23f40cf82520cb41d085bc811b006408981b30cf2006408981cf011a033c33c8019014e196c0e78113011a06bc196830f0d0619d41c188bb0c3204fc0978680827f0b94150408d834602344aa41138cf20064053865b039e011c1a4805f061e19d445d80af0f1e08142438723013f143c2f4405f80be19da023c1cf0cf2006405380470cb500161368004808f011c04f80cf83861e3c33a409f81360d3c187867511c222ec24684630226033c102404783ce1a0c1d181c3061602bc196848f013e125c25584c1027e1864023808d033d04fe3c682b3027e16ea0f3c32d07060e842dd41cf814e19f20d9c34b0cd106be1a68668834f0d2433b41a38cd20d3433b41978bc223fc2f8412f821e0b8423f4129838e0cb418688c1096e)))) (q (q (ReplayFast.packedGroup 6 0xf41c5815503a6036c03686490102194439a83d10395016602c83650c9901662e586e304061e9a022c0290036011c01e80bd0672252c324401f8d8a171c1bf880b01ca016425d84c108da1214274801f01220e540228623028603ec1e786cc827304e40af81d30df504e61f583c502be074c37e4059842a133a01fc4a50c9100a601f830b004a006c01d81390d8e1bbc370821506ca07f4376893f100a055425e80ef0eaa00a402c864a8273006c09c83c306120c2c00d8245048608fc252877f00fa1b9c0e3834b02e21b8a09cc1750d8900fe012801b007e1b1c37782670dc100fe00d803f017a04e432441438b061b2a094c5d307821752012c22f0036009400c410b831a00840ab40398072073a04fc383013d02f61c1837b0dc902ce37383c10dd5029614a8172813f0e04375407d91fa1b8203bc333017901ae20583e1028a10ea033c33911bd00ee00c801b025200ec01e806b0c9100ee094801b004b00f43248153013d00861e081bc803b08543cb401b803a006c354401d8002042c00dc0f3014a01dc115802f0002169400e85cd00421b1c37081ff005a085c4ad84bd09761d5423680250036019c00c4021805e00042d286e1069a00ec01086f309e60cdc48c807d0ddd01de115802f0002169437085cd00021bb403b86c701660d34244883f0ddd04be0c586f481e7018433b40d583fe1c2201dc00102ba0c6c3dc87c304fa217a00ec01d00c2006200ec03b003a02960008816803b00bc00080a504561ab437080010b4a1b1c0df86ef03fa04bc25d85cd08da0072052c02f000208ac36386ad0dda1b842d280770b9902360d2814280fb0074237825480770d34000838b00fa1d0c01d86ad0be61abc35986ab04ae023201dc001005e08ac370834d07161d0c00086f100fa048405286ef00761bca052c38300021bb42d280b302ee07bc05281250c4e03cc06a895883a70d1c3e641d1842e18220e5c7790539035606680d480f707fc03d406b8c8a01ac2cb41c9870609220ddc33706721b72002c0050dd104862d285cd02421bb20dcc29310a220620bac243048a05d20d9c38307021c4a0cec7a70dd9061619c818483230cdc1d7417982f21c6c1e0871e831700fc32a4185866e0cbc38841738dea0f0437841718182091c0f4836680bf0f0402f416d838e0674495416383fe20aa0a3c26b0e52092a09cc213067206d209bc283055d04b60e4894c80d70ce403540f983d603e2095c47b1169046e19288ba822f086408d410b89461ab2043c1c7010d03fe18684b709560612043c0870f6d02f60e58950814306cc32d40879026129a041c21901e2042a03ec31b068a0e2c48e8369052d01de0ff8076805f00bc00081da805f01f40508329000204dc0178083025a01f414f802f0cfa01f405081d5116e07ec01780790bd101f601780a100fa19d414d8087005e19f419a85e90b7607fc0b88685033e0a3c0968349122502a60ff823c810f0284041802f0cd20d3441480ef010e0c9c14d808b0cfa23c414782590bd102860178018810700bc03ec0010cf501e61c1832f109101a61c183a680af0ed409a4051864603b404c404b84c6242201bc6cf0d8d00be0208001059500ae0ff8744804f0dec3cd4005878a1baa000c0010c92000401e86788003000446c4003865222ea000c38300020d2414680510676085c07888af056601e40fc400187060bf40288069000600041918005117601f419d838702c604ac013400580a201a4001802b0c8a00bc002807c805f19441df819f0b6d00ae028812b00d2000c19d83870002058c013c21701e2015c04182b3092e124c127824d009611d4260879d051206ec0dc82d5004e04bc1d7802b03f60ecc11c400387060bf40348051005e1e3c01b823b0c9e191410b80f1053a07f423b84630a0a04d4013850f07660ed400180ab03b2193201bc051007a041c0db80bd0ffd00be0288069006e0284017864f0ca2193410b80a8814300dc05040bf812e1fbc04c40a18ca2193c1028644806f000402880370652028201bc05100d200dc050802f117618ac316862903a602a607883bf0f3d028619f80f101421c8c23184d7077e1bfc14e86cc80170e24076811f0752002c16d406980d20d241468051067603c445782b310d601e60b984bd08861c8c108840480d301a408b805080d3014403488af0566015a034c00100a20e0c19d8069006e03c403c809d010602ac28882fe80f3085c24b849309821e7443583b105661e3410f8445041d01a6028815f06760e0c0c84065822a1282000c051000209a4009864080bb0cec0b6400180a20004034828d0ac21f640a380650bca17dc2ff85e3051a092c03c825100ba1652032c28d0ac2026c1d680a903a20e0c1468561015e03c441e849108c6019410740a984f61932034c0690c0a181c2f9838500a20cfc15884630bca0f1419f812b01fe02fc22a827f0b2a232c2ff4069800201441c1833b022e07dc10b80f101521c1c032847708c601a2054c0f1078a0284107849702721e32000c05100020cb41a4834502be0e0c26f8463044200041a2834902be0cb4028818b044a1ad405486b6844b0a1c028418b8df602a437e400192c20004028815f06760e0c26f84630316088630285ff0be61f742f2418b867607dc32682870c810006000818f0315015e4358471097a) (q (ReplayFast.packedGroup 6 0x2a02ec1a30d8d008601080010012017436186d30b92067c2fc405d8042072417d404784da25da020c1fd01fd008601086e100121b1c2e6819f0bf9008619d800900420b24193832300f500860108047005e026c039806f00f60ea405588bf01e20102023c0eb008e0174091814f00e601fc1d480df015603bc45f8041813a125c26080410cf2256c2dd407f87160da4039807b817a01ec37280a90ba101ee2728253125d0086039802109ca22fc1d480ab007d01e636985fb0b960b1c2d14021801201ec03f80210db21bdc30085d112162522010c37f004201e42fc4021804202a42e4407f8bf604f4372407b889e02f417584d7096201ec3d9807f074d01ee36981990dd101e647485fe80e700243e7406f8a22047406680be80cf0334069404d809a03ac06180c7024501361c5814f0896003201dc03b0b19003613784288017144406280cb023a011c18e834302b6102c13982c50246112c2c2829101f100260048013001622ec19480a08017002400980a1009a002c004809b06520034032c04b02d6014e12d86d4809b0cec02681db00a600bc1c184d700ca1c8c2fe86ed044e1692032c04109ae1c8c2f4867d044e1662029c00b0daa1b5c2fc82570ced0136005815d0481005e37383c30dc10036006827903120522006c32904f20344288811d1029002e004801301420ca400b838b01d6002c0c480c70186012c091814f089610a4212821b001a1102018c8e50dd9002e00b800b0012004c050809b00a600c40148083006b1dc42fe4029927a169200bc029002d00c60f286ec80530e0c0ed400d8052003426540178012004c05081db002e205a014c32901860ba408f81e1009a068401a8010802f0ca409c400b8012004c0508017008e0ca41c580eb00ca00a40ef800b09f609dc138811f00260284194805d0246053c1c584410061002e004838b00ca078c0ef832901d606b422f800a8053002400980a1065203ac023838b00ca0174091814f03b6132c45b827703f6019c1ba80df015605f40bf80291262125a033c791010a0afc453406581a20d8428840298682229404e812501de060a005c00b005201d43fb400b81d6011c02e8123029e0e2c106835880130024001800a80ab054426086d9126a1b6a022c5b50c1617ac032860c801b0ea40068072804b01bc36f400b8142002408d800b04d622ec19080450112092c13f800100aa0d04012860300cd015604486df035e0154037c3c10db5015626a84850dae02bc36c88970b91011600480010236002c45d8321008a02cc06486d305d6051a022c71706fa1baa005c96d0013026c004800b12460252005c00901160114037800b00aa1bba005c32901d600a421e800a80df002419481a500f20ea41c482e901da04cc055815d10d207ec1d981b300de1c2c09a860880df01bc2f64079834a002404580450ddd015602a800880bb039c38e40558116011418240098012076a01dc7530a1d002602e80a1007613cc004807900aa127c0fd80d1038a20ac36a405580aa233c09086ee80f3127c0fd80d1038a01e441588f280f30f2400486fd015e13cc46787010912175201dc05d04f2127c0fd803b03660cec03c80d1038a135c25881310da901e641a86ed00f217f201dc18b067600ea02ec1db014a03740d980a100ba00bc42684bf01d201ec05386ed015e00fc2fe405d8bfa01742d2407b83a201ec0fa80af03f611f438740e98c220cec10b803f074e02bc0fd847d0e3103760c582b5070a213425f886b117d01ee03d8608814f11f40fd83410e8a029a064c33506821c32004c0a5001213ca022c045102d02560c480c900a501961008744808b028406e8095008a03ec0c4810d09e6044c032837d065204e407440fb8136014c279810d06fa044c26b80fb0da61ba40ca86e2821b04ec37540458676025406e80a1005e026c02984f3071a0b0c08684d70e4604bc02286ea821b13cc0a0809b00a60114086414189e6135c27887070dfa085c07883b50321014e3ac851100a6040c4ab413d8da6065c371413b86fe029419486df02730d04404412f8e2a089c2d8410d8b4e1be407882d2812b028404d813b014a04bc0d280450de1019603280950dd503ee19480fa81bb02841c680c9014a04bc06e80958dce011619d83290f4201ec27180ab012e025408680e100890376097838d0192029419d837d0652037407dc80901d31b540c0893881bb1f840fd837d1091005e23e849d0462005a064c27901a2144424f811d06d605a41f240c1866a0d0436b407b86760d72036c74b002901960b0817880a704740294059827a0052023c0c900c901161e08140807f0cec140403b85da127a014c321040e09dc0d5402584d61d74152824a804308540da401f8666071c0e0401b895a12e40b640158142005400cc0e90031005600d8019007a06b41758021045e007c01d8389004a027c0148351068e030418b818f03a606ec09c830d096e00540d84029813e06b417583390c9a071c3be82510496093413f82b3007d00960df864d0672071c3be884f04a212cc12684bf056621ac3244021804a06da00fc0250052006c00f86cb0ba21b9448582dd102601ea00fc06d008a006c01d80250052007c023803d00b2055406e81d300421942036c045003600ec0128029003e006401e806d00b306b4175805880db) (ReplayFast.packedGroup 6 0x1e1c01586e8805b009c014878f0d8a000c0098389004200143c386e3015e00ec2fd4029803a000c0138013016600a402e848d009e137401086e7005a02bc0e3803d00c100b600e8021004e000c00980b30dd6013c27886e3031e1ba4001802b822e17ea014c0030d8a00240ee40278086000a010c0010da5007619d8002802b1ba409b8648801f0f04033400d80ae12140728203004e02441ea805e8017194432486550c8e007431b400380720bec04680fd002a02d401480bb00160ee4000821d01d601ac0c2800d000600ac0af81c9001d002e07e8015005202ec00080b5061e0ca40168033043a0ee417581b70102002c01085f8805b005407e80b500b202e441480f501ae048c08c80928053005407e80bb016a03b4191892300a2010443e804b0051003e000802b02be003c10b80448043082c036802100b600d4016852680430bdc2ed400f80aa12fc000823b00d200d42de8797005d003600a80eb00620104001820b01fa02ec00080b50716003c0eb800d00ea00cc0f68021008e088c11c87f504c201c2020c01501fa03b4191892300a621f4020406d841615dc01a85db03fa175a00ac01501f9018e03181e7127d0036006801480830c8c020406b816a0d2c05b40679112015a024c18f00d5007e024801e80cb01244a540238092008a031c0491009018602488c080bf012440f405d8092137a02bc04909a9015602484d880a70c8c07683890d4d013e02484d6809b0124043404b816a003c05a80df01ee08ca024c38305f5010e00386aa808302d40a5800f01ea037a017c5dd0002177a007c14d0acd003605a805900da0034187882901ea035c06d81230eca059408c82ab084d003602c80b9075202d441d818701ae036409180a302f60034288800f046a00bc082403f84da0c640d4806a807b23243a64037800e028201ac20101a900be1818062804b0f04216837d1161007615c805e801701240e4400780720cec005808d00560024012801d000d00ae1938034803b1b441e086cc800f0094046800100121b0c0058009004a1b4400385c70d8a0e142fb8675003a0ae425f874910aa1b2c01e86c8804b0234000800b00560c9c191831d005e04fc04780250252071c185894304fe093c159873f016500be015800b011a000401786df06461b641be84db09c60c9c36d831d0dae215428584e1126a12ac21685910b1e010c04585c90f36080c0cd825111220e4412680e306a60d5c15983d7083604443a7402f811a00ac18e832300160b0c017830d129612ac2e586e511d61b8a017c5fb0c0201042ff402b811a00040058035005e1b7c2e486db078200ac33b402f8016023401a810b006e00ba01ec0cb075100de005809e805f002c0468035006e0c34260802f0baa16cc2e5801d0b7500be18684ab0016023401a8007018606f401e810701da0e2424e802f013100f647582031122038424e8970805700ac36940378e0a1b9c2e9802b0d0100d60758923087609b408e83e8800f02340008035063a030401a8323064e02340058009058600dc004800b011a00d41938323063a0b0c000808b007a23b42cf86d10d9a1b2c2e1816f016200b40038934807b002c01a831d011a0c8c1938001001200f436b86db0b421b7c36c85c9126a11a40d3403d8002012c047813f06ca02ca01bc5f7000216542fc8603025900d619d80310016027c005808d006a000400480370bee17e44038603061a12ac2d9887f0bf500de04d800b011a00d40008009007a02fc01b803f0d86167c36886cd0d8a1b2410a83c100ed00fe005808d006a000401f818d011e04fc059836503fa015436f403f8012002c0468001009500f6005808d006a0004004803d0d861b4436686c50cea08541e08798807b002c046803501d60004004803d0752063c055815f007e01e201ec0010876082c025818d027e02cc09481fd043a0bac2bc803d0f2a0f34328404b80961b4c33b86df12ca1b62025c30d0956012c10a85a30dca21cc2e5404b80960e9c09587b30629012e36286d30256168a01bc38901da0ea4434810900cd00d63ac878d008e059c13a40218042013a018c115019a025a017c86900530ef43f9830107a60e92010c91f0ec1002e01b800b002f000433b800100c1002e01b800b063a0c9c010800900ba014c0188017005e00a401a80b10096073414c887510fd00de005831d064e008401b804d061601bc17d80650101013618e8970806f002400586c5063a022c47683230d62202c02b85f68017002c00080f30016008401b81c300160004010830b089e0bac02682fb00e6007c2e7407380ca25c2026c00b089e03ac01b80090d8a1b242fb8101010602ac2cf83a9009901960ff81c707e21ea439f403783ae1d64023816700e9002e010809b001600dc3ac8511020601941c58073005e24cc0334065801200dc03285110156002c0b586c30b9207c42fc4073819e1b52032c00b00421b4c0b5807c806f002c032802080170084004800b00e6248c3ac851101c202ac03d803700fe173c2e881c7024d01fe10981ff02ea067201bc6e30dca00dc2e5407b8d921b14365880b037101ce005802100120174037c0170062071c0b1804b8412173201bc203038e0e4a005c1ad0042002401b804b0a22002c055807d02ea17340f885fc8097113c0254037806e0174005c11d03e6))) (q (q (ReplayFast.packedGroup 3 0x17ea002c00d06220c4c01486e50006009c0098021016600143c786c500361b8c024803f08160ab4128826504be09fc14587810326168c0f483731156126c11b8010803702bc0e3815912ea12bc12e84e6801b000c01380290dca004c010800d016600143c787870d8a1b8c057801b091a08b2006c01d004e00a4372805d091a000c00686e3015e08b2006c02700521b9400180130dd6007400686c500121e3c31286e7021e003c01280ad04a200563e585a2801b009c01486e5003a008400180130dd60054373800d0b9500560018787002900a600180270026008400e838900521e3c37586c5005a013c02684f10dc6) (ReplayFast.packedGroup 2 0x400686510f1e003c32240118712041a007c1fd00c5002e00686508003000c00483cb001a004c000800a801b000c0038268801300dc00140058052000c0138013003a1bac37280050d8a00243c786250dce043c0078025015e02b412880150dc5001600e8005009e003418883130006008402686e30046)) (q (ReplayFast.packedGroup 1 0x23640028009042a000c0038011000200340098065003e23bc3268785120d001e00180070032005c002801d001d004600e80050022005c46c800f80ca) (ReplayFast.packedGroup 0 0x11a0004001878f0015000e0db8017003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14445 : (runProg 6 (evenMask 217) (s14445,get4 s14445 0) p14445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h69 h75 h85 h89 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14445 := ⟨⟨⟨⟨⟨Z141,Z1934,(R Z3047 u121 121),(R (R (R Z7123 u25 25) u71 71) u89 89)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2203,Z3456,(R (R (R Z7441 u25 25) u77 77) u89 89)⟩,⟨(R u96 Z1236 96),(R u112 Z2478 112),Z3854,(R (R Z7726 u25 25) u89 89)⟩,⟨(R u96 Z1608 96),(R u55 (R u49 Z2692 49) 55),Z5862,(R u96 Z1608 96)⟩⟩,⟨⟨Z310,(R (R (R Z2029 u71 71) u101 101) u119 119),Z3147,(R (R Z7216 u25 25) u89 89)⟩,⟨(R (R Z962 u3 3) u17 17),(R u112 Z2273 112),Z3615,(R Z7482 u77 77)⟩,⟨(R Z1357 u89 89),(R u113 Z2554 113),Z4761,Z7852⟩,⟨Z1749,Z2783,(R (R Z6830 u25 25) u89 89),Z1749⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R u9 Z2096 9),Z3210,(R (R (R Z7309 u25 25) u75 75) u89 89)⟩,⟨Z1025,(R (R Z2345 u77 77) u101 101),Z3668,(R (R Z7587 u25 25) u89 89)⟩,⟨(R u96 Z1450 96),(R u49 Z2591 49),Z5065,(R u96 Z1450 96)⟩,⟨(R (R Z1815 u67 67) u97 97),(R u49 Z2898 49),(R (R Z6941 u70 70) u77 77),(R (R Z1815 u67 67) u97 97)⟩⟩,⟨⟨(R Z612 u75 75),Z2166,Z3326,(R Z7405 u77 77)⟩,⟨Z1095,(R u112 Z2429 112),Z3793,(R (R (R Z7705 u25 25) u89 89) u101 101)⟩,⟨(R u96 Z1556 96),Z2664,Z5425,(R u96 Z1556 96)⟩,⟨Z1857,(R Z2993 u121 121),(R (R Z7038 u71 71) u77 77),Z1857⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z1972 u70 70) u101 101),Z3054,(R Z7138 u71 71)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2226,Z3491,(R Z7454 u77 77)⟩,⟨(R u96 Z1245 96),(R u49 Z2496 49),Z3868,Z7736⟩,⟨(R u96 Z1644 96),(R u113 (R u85 Z2714 85) 113),(R (R (R Z6306 u25 25) u77 77) u89 89),(R u96 Z1644 96)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u112 Z2064 112),(R Z3157 u121 121),(R (R Z7242 u25 25) u89 89)⟩,⟨(R (R Z988 u67 67) u81 81),(R u112 Z2280 112),Z3633,(R (R Z7513 u25 25) u89 89)⟩,⟨Z1378,(R u113 Z2558 113),Z4876,Z1378⟩,⟨(R (R Z1762 u66 66) u97 97),(R u55 Z2791 55),Z6843,(R (R Z1762 u66 66) u97 97)⟩⟩,⟨⟨Z472,(R (R Z2130 u97 97) u121 121),Z3249,(R (R (R (R Z7345 u25 25) u75 75) u89 89) u101 101)⟩,⟨Z1030,(R u48 Z2364 48),Z3710,(R (R Z7691 u25 25) u89 89)⟩,⟨(R u96 Z1457 96),(R u113 Z2615 113),Z5113,(R u96 Z1457 96)⟩,⟨Z1822,(R u49 Z2910 49),(R (R (R Z6983 u25 25) u70 70) u89 89),Z1822⟩⟩,⟨⟨(R u9 Z625 9),Z2170,Z3357,(R (R (R Z7412 u25 25) u77 77) u89 89)⟩,⟨(R u85 Z1125 85),(R u112 Z2433 112),Z3810,(R (R (R Z7710 u25 25) u89 89) u101 101)⟩,⟨(R u96 Z1560 96),Z2673,Z5486,(R u96 Z1560 96)⟩,⟨Z1863,(R Z2997 u121 121),(R (R (R (R Z7071 u25 25) u71 71) u77 77) u89 89),Z1863⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1977,Z3101,(R Z7157 u71 71)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z2237 u75 75),Z3500,(R Z7460 u77 77)⟩,⟨(R Z1328 u25 25),(R u113 Z2507 113),Z3875,Z7785⟩,⟨(R u96 Z1652 96),(R Z2755 u50 50),(R (R Z6499 u25 25) u89 89),(R u96 Z1652 96)⟩⟩,⟨⟨Z379,(R u112 Z2071 112),Z3181,(R (R Z7247 u25 25) u89 89)⟩,⟨Z999,(R u112 Z2287 112),Z3644,(R (R Z7517 u25 25) u89 89)⟩,⟨(R (R Z1407 u75 75) u89 89),(R u49 Z2577 49),Z4915,(R (R Z1407 u75 75) u89 89)⟩,⟨(R (R Z1788 u3 3) u33 33),(R u55 Z2813 55),(R Z6860 u101 101),(R (R Z1788 u3 3) u33 33)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z2136,(R Z3261 u119 119),(R (R (R Z7350 u25 25) u75 75) u89 89)⟩,⟨Z1039,(R u112 Z2378 112),Z3759,(R (R Z7696 u25 25) u89 89)⟩,⟨(R u32 Z1520 32),Z2628,Z5172,(R u32 Z1520 32)⟩,⟨Z1846,Z2956,(R (R (R Z6987 u25 25) u70 70) u89 89),Z1846⟩⟩,⟨⟨Z697,Z2177,Z3384,(R Z7421 u77 77)⟩,⟨(R u55 Z1167 55),(R u48 Z2462 48),Z3820,(R (R Z7715 u25 25) u89 89)⟩,⟨(R u32 Z1581 32),Z2677,Z5566,(R u32 Z1581 32)⟩,⟨Z1869,Z3021,(R (R Z7079 u71 71) u77 77),Z1869⟩⟩⟩,⟨⟨⟨Z261,(R u55 Z1996 55),Z3117,(R (R (R Z7191 u25 25) u77 77) u89 89)⟩,⟨(R (R Z934 u66 66) u81 81),(R u48 Z2253 48),Z3506,(R Z7473 u77 77)⟩,⟨Z1350,(R u113 Z2550 113),Z3879,Z7822⟩,⟨(R (R Z1733 u33 33) u50 50),Z2776,(R (R (R Z6782 u25 25) u77 77) u89 89),(R (R Z1733 u33 33) u50 50)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z2079,Z3191,(R (R Z7300 u75 75) u77 77)⟩,⟨Z1018,Z2315,Z3651,(R (R Z7578 u25 25) u89 89)⟩,⟨(R u96 Z1440 96),(R u55 (R u49 Z2587 49) 55),Z5036,(R u96 Z1440 96)⟩,⟨Z1799,(R Z2888 u119 119),(R (R Z6933 u70 70) u77 77),Z1799⟩⟩,⟨⟨(R u9 Z525 9),Z2161,(R u112 (R u96 Z3300 96) 112),(R (R Z7370 u75 75) u101 101)⟩,⟨(R u85 (R u69 Z1076 69) 85),(R u112 Z2388 112),Z3769,(R (R Z7700 u25 25) u89 89)⟩,⟨(R u32 Z1535 32),(R Z2651 u50 50),Z5292,(R u32 Z1535 32)⟩,⟨Z1852,(R Z2970 u50 50),(R Z7003 u70 70),Z1852⟩⟩,⟨⟨(R (R (R Z771 u71 71) u75 75) u77 77),Z2182,Z3395,(R (R (R (R Z7436 u25 25) u77 77) u89 89) u101 101)⟩,⟨Z1201,(R u112 Z2472 112),Z3825,(R (R Z7720 u25 25) u89 89)⟩,⟨(R u96 Z1603 96),Z2681,Z5794,(R u96 Z1603 96)⟩,⟨(R (R Z1897 u5 5) u33 33),Z3033,(R (R (R Z7119 u25 25) u71 71) u89 89),(R (R Z1897 u5 5) u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z1943,(R Z3049 u121 121),(R (R (R Z7125 u25 25) u71 71) u89 89)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2209,Z3458,(R (R (R Z7442 u25 25) u77 77) u89 89)⟩,⟨(R u96 Z1238 96),(R u112 Z2481 112),Z3855,(R (R Z7730 u25 25) u89 89)⟩,⟨Z1624,(R u55 (R u49 Z2693 49) 55),(R (R (R Z6250 u25 25) u75 75) u89 89),Z1624⟩⟩,⟨⟨Z320,(R u48 Z2048 48),(R Z3152 u121 121),(R (R Z7238 u25 25) u89 89)⟩,⟨(R (R Z983 u67 67) u81 81),(R u112 Z2274 112),Z3619,(R Z7486 u77 77)⟩,⟨(R Z1358 u89 89),(R u113 Z2555 113),Z4778,(R Z1358 u89 89)⟩,⟨(R Z1759 u97 97),Z2784,(R (R (R Z6831 u25 25) u89 89) u101 101),(R Z1759 u97 97)⟩⟩,⟨⟨Z459,(R u9 Z2099 9),Z3211,(R (R (R Z7321 u25 25) u75 75) u89 89)⟩,⟨Z1027,(R u48 Z2359 48),Z3670,(R (R Z7688 u25 25) u89 89)⟩,⟨(R u96 Z1451 96),(R u113 Z2603 113),Z5082,(R u96 Z1451 96)⟩,⟨(R (R Z1817 u67 67) u97 97),(R u49 Z2901 49),(R (R (R Z6948 u25 25) u70 70) u89 89),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨(R Z614 u75 75),Z2167,Z3328,(R Z7406 u77 77)⟩,⟨Z1111,(R u112 Z2430 112),Z3794,(R (R (R Z7706 u25 25) u89 89) u101 101)⟩,⟨(R u96 Z1557 96),Z2670,Z5429,(R u96 Z1557 96)⟩,⟨Z1858,(R Z2994 u121 121),(R (R (R Z7042 u25 25) u71 71) u89 89),Z1858⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1973 u70 70) u101 101),Z3080,(R Z7140 u71 71)⟩,⟨Z883,Z2227,Z3495,(R Z7455 u77 77)⟩,⟨(R u96 Z1247 96),(R u49 Z2499 49),Z3869,(R Z7769 u101 101)⟩,⟨(R u96 Z1645 96),(R u113 (R u85 Z2725 85) 113),(R (R (R Z6307 u25 25) u77 77) u89 89),(R u96 Z1645 96)⟩⟩,⟨⟨Z353,(R u112 Z2065 112),Z3158,(R (R Z7243 u25 25) u89 89)⟩,⟨Z989,(R u112 Z2281 112),Z3639,(R (R (R Z7514 u25 25) u89 89) u101 101)⟩,⟨Z1380,Z2574,Z4892,Z1380⟩,⟨(R (R Z1763 u66 66) u97 97),(R u55 Z2807 55),Z6850,(R (R Z1763 u66 66) u97 97)⟩⟩,⟨⟨Z497,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3250,(R (R (R Z7346 u25 25) u75 75) u89 89)⟩,⟨Z1031,(R u112 Z2375 112),Z3713,(R (R Z7692 u25 25) u89 89)⟩,⟨(R u96 Z1458 96),(R u113 Z2616 113),Z5132,(R u96 Z1458 96)⟩,⟨Z1828,Z2946,(R (R (R (R Z6984 u25 25) u70 70) u89 89) u101 101),Z1828⟩⟩,⟨⟨(R u9 Z631 9),Z2171,Z3359,(R Z7416 u77 77)⟩,⟨(R u85 Z1126 85),(R u112 Z2437 112),Z3811,(R (R (R Z7711 u25 25) u89 89) u101 101)⟩,⟨(R u96 Z1561 96),Z2674,Z5488,(R u96 Z1561 96)⟩,⟨Z1866,Z2999,(R (R Z7073 u71 71) u77 77),Z1866⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u55 Z1989 55),Z3103,(R (R Z7173 u75 75) u77 77)⟩,⟨(R (R Z930 u66 66) u81 81),(R Z2240 u75 75),Z3501,(R (R Z7461 u77 77) u101 101)⟩,⟨(R Z1330 u25 25),(R u113 Z2511 113),Z3876,(R Z7802 u101 101)⟩,⟨(R u96 Z1658 96),(R Z2757 u50 50),(R Z6726 u70 70),(R u96 Z1658 96)⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),(R u112 Z2073 112),Z3182,(R (R Z7293 u75 75) u77 77)⟩,⟨Z1005,Z2295,Z3645,(R (R Z7519 u25 25) u89 89)⟩,⟨(R u32 Z1414 32),(R u49 Z2578 49),Z4946,(R u32 Z1414 32)⟩,⟨(R (R Z1789 u3 3) u33 33),Z2840,(R (R (R (R Z6890 u25 25) u70 70) u71 71) u89 89),(R (R Z1789 u3 3) u33 33)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z2144,(R Z3262 u119 119),(R (R (R Z7351 u25 25) u75 75) u89 89)⟩,⟨Z1040,(R u112 Z2385 112),Z3763,(R (R (R Z7697 u25 25) u89 89) u101 101)⟩,⟨(R u32 Z1530 32),Z2645,Z5181,(R u32 Z1530 32)⟩,⟨Z1847,Z2962,(R (R (R Z6989 u25 25) u70 70) u89 89),Z1847⟩⟩,⟨⟨(R (R Z719 u70 70) u77 77),Z2178,Z3385,(R Z7422 u77 77)⟩,⟨(R u85 Z1175 85),(R u48 Z2463 48),Z3821,(R (R Z7716 u25 25) u89 89)⟩,⟨(R u32 Z1582 32),Z2678,Z5628,(R u32 Z1582 32)⟩,⟨(R (R Z1893 u5 5) u33 33),Z3023,(R (R (R Z7084 u25 25) u71 71) u89 89),(R (R Z1893 u5 5) u33 33)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R (R Z2025 u71 71) u101 101),Z3130,(R Z7193 u77 77)⟩,⟨Z936,(R u48 Z2254 48),Z3564,(R Z7476 u77 77)⟩,⟨Z1352,(R u113 Z2551 113),Z3880,Z7830⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z2780,(R Z6786 u77 77),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z2083,Z3206,(R (R Z7301 u75 75) u77 77)⟩,⟨Z1019,Z2327,Z3661,(R (R Z7582 u25 25) u89 89)⟩,⟨(R u96 Z1444 96),(R u55 (R u49 Z2588 49) 55),Z5045,(R u96 Z1444 96)⟩,⟨Z1808,(R Z2890 u119 119),(R (R (R (R Z6935 u25 25) u70 70) u77 77) u89 89),Z1808⟩⟩,⟨⟨Z565,Z2162,(R u112 (R u96 Z3306 96) 112),(R (R (R Z7400 u25 25) u77 77) u89 89)⟩,⟨(R u85 (R u69 Z1082 69) 85),(R u112 Z2390 112),Z3771,(R (R Z7702 u25 25) u89 89)⟩,⟨(R u96 Z1546 96),(R Z2652 u50 50),Z5301,(R u96 Z1546 96)⟩,⟨Z1853,(R Z2971 u50 50),(R Z7004 u70 70),Z1853⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z2184,Z3433,(R (R (R Z7437 u25 25) u77 77) u89 89)⟩,⟨(R u32 Z1203 32),(R u112 Z2473 112),Z3842,(R (R Z7721 u25 25) u89 89)⟩,⟨(R u96 Z1605 96),(R u55 (R u49 Z2682 49) 55),Z5817,(R u96 Z1605 96)⟩,⟨Z1924,Z3034,(R (R (R (R Z7120 u25 25) u71 71) u89 89) u101 101),Z1924⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z1962,(R Z3051 u121 121),(R (R (R Z7126 u25 25) u71 71) u89 89)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2217,Z3488,(R (R (R Z7443 u25 25) u77 77) u89 89)⟩,⟨(R u96 Z1241 96),(R u112 Z2487 112),Z3861,(R (R Z7731 u25 25) u89 89)⟩,⟨(R u32 Z1642 32),(R u49 Z2698 49),(R (R (R Z6252 u25 25) u75 75) u89 89),(R u32 Z1642 32)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R u112 Z2058 112),(R Z3153 u121 121),(R (R (R Z7240 u25 25) u89 89) u101 101)⟩,⟨(R (R Z985 u67 67) u81 81),(R u112 Z2275 112),Z3620,(R Z7487 u77 77)⟩,⟨Z1360,(R u113 Z2556 113),Z4847,Z1360⟩,⟨(R (R Z1760 u66 66) u97 97),Z2785,(R (R Z6832 u25 25) u89 89),(R (R Z1760 u66 66) u97 97)⟩⟩,⟨⟨(R u9 Z465 9),(R u9 Z2102 9),(R u55 Z3222 55),(R (R (R Z7343 u25 25) u75 75) u89 89)⟩,⟨Z1028,(R u48 Z2360 48),Z3703,(R (R (R Z7689 u25 25) u89 89) u101 101)⟩,⟨(R u96 Z1452 96),(R u113 Z2604 113),Z5096,(R u96 Z1452 96)⟩,⟨Z1818,(R u49 Z2904 49),(R (R (R Z6960 u25 25) u70 70) u89 89),Z1818⟩⟩,⟨⟨(R Z616 u75 75),Z2168,Z3335,(R Z7408 u77 77)⟩,⟨Z1114,(R u112 Z2431 112),Z3795,(R (R (R Z7707 u25 25) u89 89) u101 101)⟩,⟨(R u96 Z1558 96),Z2671,Z5481,(R u96 Z1558 96)⟩,⟨Z1859,(R Z2995 u121 121),(R (R (R (R Z7057 u25 25) u71 71) u75 75) u89 89),Z1859⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1974 u70 70) u101 101),Z3081,(R Z7144 u71 71)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2229,Z3496,(R Z7456 u77 77)⟩,⟨Z1307,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z3873,(R Z7770 u101 101)⟩,⟨(R u96 Z1648 96),Z2734,(R (R (R Z6308 u25 25) u77 77) u89 89),(R u96 Z1648 96)⟩⟩,⟨⟨Z354,(R u112 Z2067 112),Z3163,(R (R Z7245 u25 25) u89 89)⟩,⟨Z992,(R u112 Z2285 112),Z3641,(R (R Z7515 u25 25) u89 89)⟩,⟨Z1395,Z2575,Z4893,Z1395⟩,⟨Z1765,(R u55 Z2809 55),Z6851,Z1765⟩⟩,⟨⟨Z501,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3253,(R (R (R Z7347 u25 25) u75 75) u89 89)⟩,⟨Z1036,(R u112 Z2376 112),Z3715,(R (R Z7694 u25 25) u89 89)⟩,⟨(R u85 Z1501 85),(R u113 Z2617 113),Z5165,(R u85 Z1501 85)⟩,⟨Z1834,Z2952,(R (R (R Z6985 u25 25) u70 70) u89 89),Z1834⟩⟩,⟨⟨(R u9 Z637 9),Z2172,Z3372,(R Z7417 u77 77)⟩,⟨(R u85 Z1128 85),(R u48 Z2457 48),Z3813,(R (R Z7712 u25 25) u89 89)⟩,⟨(R u32 Z1573 32),Z2675,Z5497,(R u32 Z1573 32)⟩,⟨Z1867,Z3009,(R (R Z7075 u71 71) u77 77),Z1867⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1990,Z3104,(R (R (R Z7177 u25 25) u75 75) u89 89)⟩,⟨(R (R Z932 u66 66) u81 81),Z2242,Z3503,(R (R Z7467 u77 77) u101 101)⟩,⟨Z1347,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3877,(R Z7805 u101 101)⟩,⟨Z1712,(R Z2759 u50 50),(R (R (R Z6737 u25 25) u71 71) u89 89),Z1712⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),(R u112 Z2074 112),Z3189,(R (R Z7294 u75 75) u77 77)⟩,⟨Z1016,Z2312,Z3647,(R (R Z7520 u25 25) u89 89)⟩,⟨(R u32 Z1420 32),(R u49 Z2579 49),Z4960,(R u32 Z1420 32)⟩,⟨(R (R Z1791 u3 3) u33 33),(R u55 Z2841 55),(R (R Z6892 u70 70) u71 71),(R (R Z1791 u3 3) u33 33)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z2159,(R u48 (R u32 Z3274 32) 48),(R (R (R Z7352 u25 25) u75 75) u89 89)⟩,⟨Z1041,(R u112 Z2386 112),Z3765,(R (R Z7698 u25 25) u89 89)⟩,⟨(R u32 Z1533 32),Z2646,Z5182,(R u32 Z1533 32)⟩,⟨Z1848,Z2965,(R (R (R Z6991 u25 25) u70 70) u89 89),Z1848⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z2179,Z3388,(R (R (R Z7434 u25 25) u77 77) u89 89)⟩,⟨(R u85 Z1185 85),(R u48 Z2465 48),Z3823,(R (R Z7717 u25 25) u89 89)⟩,⟨(R u96 Z1601 96),Z2679,Z5777,(R u96 Z1601 96)⟩,⟨(R (R Z1894 u5 5) u33 33),Z3025,(R (R (R Z7096 u25 25) u71 71) u89 89),(R (R Z1894 u5 5) u33 33)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R (R Z2026 u71 71) u101 101) u119 119),Z3133,(R Z7199 u77 77)⟩,⟨(R (R Z959 u3 3) u17 17),(R u48 Z2255 48),Z3569,(R Z7478 u77 77)⟩,⟨Z1353,(R u113 Z2552 113),Z3881,Z7831⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z2781,(R Z6788 u77 77),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R u9 Z2090 9),Z3207,(R (R Z7304 u75 75) u77 77)⟩,⟨Z1022,Z2333,Z3663,(R (R Z7583 u25 25) u89 89)⟩,⟨(R u96 Z1445 96),(R u49 Z2589 49),Z5062,(R u96 Z1445 96)⟩,⟨(R Z1812 u97 97),(R Z2891 u119 119),(R (R Z6937 u70 70) u77 77),(R Z1812 u97 97)⟩⟩,⟨⟨Z567,Z2164,(R u112 (R u96 Z3309 96) 112),(R Z7402 u77 77)⟩,⟨(R u85 (R u69 Z1084 69) 85),Z2401,Z3773,(R (R Z7703 u25 25) u89 89)⟩,⟨(R u96 Z1548 96),Z2659,Z5397,(R u96 Z1548 96)⟩,⟨Z1854,Z2988,(R Z7008 u70 70),Z1854⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z2185,Z3452,(R (R (R Z7438 u25 25) u77 77) u89 89)⟩,⟨(R u32 Z1215 32),(R u112 Z2474 112),Z3847,(R (R Z7722 u25 25) u89 89)⟩,⟨(R u96 Z1606 96),(R u49 Z2686 49),Z5841,(R u96 Z1606 96)⟩,⟨Z1930,Z3035,(R (R (R Z7121 u25 25) u71 71) u89 89),Z1930⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z1967,Z3052,(R (R (R Z7127 u25 25) u71 71) u89 89)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2223,Z3489,(R Z7451 u77 77)⟩,⟨(R u96 Z1242 96),(R u49 Z2495 49),Z3866,(R (R Z7732 u25 25) u89 89)⟩,⟨(R u96 Z1643 96),(R u113 Z2712 113),(R (R (R Z6305 u25 25) u77 77) u89 89),(R u96 Z1643 96)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R u112 Z2061 112),(R Z3156 u121 121),(R (R Z7241 u25 25) u89 89)⟩,⟨(R (R Z986 u67 67) u81 81),(R u112 Z2279 112),Z3632,(R Z7488 u77 77)⟩,⟨Z1369,(R u113 Z2557 113),Z4868,Z1369⟩,⟨(R (R Z1761 u66 66) u97 97),Z2786,(R (R Z6836 u25 25) u89 89),(R (R Z1761 u66 66) u97 97)⟩⟩,⟨⟨(R u9 Z469 9),(R Z2104 u33 33),Z3234,(R (R (R Z7344 u25 25) u75 75) u89 89)⟩,⟨Z1029,(R u48 Z2361 48),Z3707,(R (R Z7690 u25 25) u89 89)⟩,⟨(R u96 Z1456 96),(R u113 Z2605 113),Z5109,(R u96 Z1456 96)⟩,⟨Z1821,(R u49 Z2907 49),(R (R (R Z6982 u25 25) u70 70) u89 89),Z1821⟩⟩,⟨⟨(R u9 Z619 9),Z2169,Z3337,(R Z7410 u77 77)⟩,⟨(R u85 Z1122 85),(R u112 Z2432 112),Z3799,(R (R (R Z7709 u25 25) u89 89) u101 101)⟩,⟨(R u96 Z1559 96),Z2672,Z5482,(R u96 Z1559 96)⟩,⟨Z1860,(R Z2996 u121 121),(R (R Z7061 u71 71) u75 75),Z1860⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z1975 u70 70) u101 101),Z3092,(R (R Z7145 u71 71) u101 101)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2232,Z3498,(R Z7458 u77 77)⟩,⟨Z1327,(R u113 Z2506 113),Z3874,Z7776⟩,⟨(R u96 Z1649 96),Z2750,(R (R Z6497 u25 25) u89 89),(R u96 Z1649 96)⟩⟩,⟨⟨Z378,(R u112 Z2070 112),Z3179,(R (R Z7246 u25 25) u89 89)⟩,⟨Z993,(R u112 Z2286 112),Z3642,(R (R Z7516 u25 25) u89 89)⟩,⟨Z1404,(R u55 (R u49 Z2576 49) 55),Z4903,Z1404⟩,⟨(R Z1786 u33 33),(R u55 Z2810 55),(R Z6858 u101 101),(R Z1786 u33 33)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R (R Z2135 u73 73) u97 97) u121 121),Z3260,(R (R (R Z7348 u25 25) u75 75) u89 89)⟩,⟨Z1038,(R u112 Z2377 112),Z3756,(R (R Z7695 u25 25) u89 89)⟩,⟨(R u85 Z1507 85),(R Z2626 u119 119),Z5170,(R u85 Z1507 85)⟩,⟨Z1845,Z2953,(R (R (R Z6986 u25 25) u70 70) u89 89),Z1845⟩⟩,⟨⟨Z694,Z2176,Z3380,(R Z7418 u77 77)⟩,⟨Z1148,(R u48 Z2461 48),Z3816,(R (R Z7713 u25 25) u89 89)⟩,⟨(R u32 Z1579 32),Z2676,Z5508,(R u32 Z1579 32)⟩,⟨Z1868,Z3020,(R (R Z7076 u71 71) u77 77),Z1868⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R u55 Z1993 55),Z3105,(R Z7188 u77 77)⟩,⟨(R (R Z933 u66 66) u81 81),(R u48 Z2243 48),Z3505,(R Z7472 u77 77)⟩,⟨Z1348,(R u113 Z2549 113),Z3878,(R Z7811 u101 101)⟩,⟨Z1723,Z2768,(R (R (R Z6768 u25 25) u75 75) u89 89),Z1723⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R u112 Z2076 112),Z3190,(R (R (R (R Z7296 u25 25) u75 75) u77 77) u89 89)⟩,⟨Z1017,Z2313,Z3649,(R (R Z7521 u25 25) u89 89)⟩,⟨(R u32 Z1430 32),(R u55 (R u49 Z2586 49) 55),Z5015,(R u32 Z1430 32)⟩,⟨Z1796,Z2879,(R (R (R (R Z6921 u25 25) u70 70) u75 75) u89 89),Z1796⟩⟩,⟨⟨(R u9 Z524 9),Z2160,(R u48 (R u32 Z3280 32) 48),(R Z7363 u75 75)⟩,⟨(R u85 (R u69 Z1071 69) 85),(R u112 Z2387 112),Z3767,(R (R Z7699 u25 25) u89 89)⟩,⟨(R u32 Z1534 32),Z2647,Z5192,(R u32 Z1534 32)⟩,⟨Z1850,(R Z2968 u50 50),(R Z6992 u70 70),Z1850⟩⟩,⟨⟨(R Z723 u70 70),Z2180,Z3390,(R (R (R Z7435 u25 25) u77 77) u89 89)⟩,⟨(R (R Z1199 u71 71) u119 119),(R u48 Z2471 48),Z3824,(R (R Z7718 u25 25) u89 89)⟩,⟨(R u96 Z1602 96),Z2680,Z5792,(R u96 Z1602 96)⟩,⟨(R (R Z1896 u5 5) u33 33),Z3030,(R (R (R Z7118 u25 25) u71 71) u89 89),(R (R Z1896 u5 5) u33 33)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R (R Z2027 u71 71) u101 101) u119 119),Z3139,(R (R Z7204 u25 25) u89 89)⟩,⟨(R (R Z960 u3 3) u17 17),(R u112 Z2269 112),Z3613,(R Z7481 u77 77)⟩,⟨(R Z1354 u89 89),(R u113 Z2553 113),Z4745,Z7832⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z2782,(R (R Z6829 u25 25) u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R u9 Z2093 9),Z3208,(R (R Z7306 u75 75) u77 77)⟩,⟨Z1024,(R (R Z2343 u77 77) u101 101),Z3665,(R (R Z7586 u25 25) u89 89)⟩,⟨(R u96 Z1446 96),(R u49 Z2590 49),Z5064,(R u96 Z1446 96)⟩,⟨(R (R Z1814 u67 67) u97 97),(R u49 Z2895 49),(R (R Z6939 u70 70) u77 77),(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨Z591,Z2165,(R u112 (R u96 Z3310 96) 112),(R Z7404 u77 77)⟩,⟨(R u85 (R Z1090 u81 81) 85),(R u112 Z2428 112),Z3774,(R (R Z7704 u25 25) u89 89)⟩,⟨(R u96 Z1549 96),Z2662,Z5406,(R u96 Z1549 96)⟩,⟨Z1856,Z2991,(R Z7021 u70 70),Z1856⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z2189,Z3455,(R (R (R Z7439 u25 25) u77 77) u89 89)⟩,⟨(R u96 Z1229 96),(R u112 Z2477 112),Z3852,(R (R Z7724 u25 25) u89 89)⟩,⟨(R u96 Z1607 96),(R u49 Z2687 49),Z5842,(R u96 Z1607 96)⟩,⟨Z1931,(R Z3046 u121 121),(R (R (R Z7122 u25 25) u71 71) u89 89),Z1931⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14445 ok14445)
