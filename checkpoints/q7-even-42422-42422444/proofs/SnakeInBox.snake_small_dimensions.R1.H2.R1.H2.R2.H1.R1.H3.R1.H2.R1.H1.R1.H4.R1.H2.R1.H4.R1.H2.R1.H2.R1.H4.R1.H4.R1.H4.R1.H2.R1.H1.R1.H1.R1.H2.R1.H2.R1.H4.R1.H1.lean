import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s28715 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 1949898) (lf 90117)) (node (lf 11879702697) (lf 9372026966613175435342) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125297806) (lf 10067443734) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 9076491721079005593622) (lf 16846332147) (lf 16846332147))) (node (node (lf 9961593105863934074890) (lf 9371846792941266337816) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 9076653869361651826838) (lf 738678859104550926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 16778870920) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 97866870046746) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738707979) (lf 6862972508620426952734) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341879) (lf 945847192018108454) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 1071954577244700684) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 9076843009546522525732) (lf 3383707) (lf 3383707))) (node (node (lf 161631833489447) (lf 9371864818334892130348) (lf 161631833489447) (lf 161631833489447)) (node (lf 1646665) (lf 1157559258746617938) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 9002749776382260445198) (lf 16443547813) (lf 16443547813)) (node (lf 3473729) (lf 137452510920754) (lf 3473729) (lf 3473729)))) (node (node (node (lf 891803995751956616) (lf 7895891089861657165840) (lf 9076897078030818508882) (lf 891803995751956616)) (node (lf 1089973376620331187) (lf 88520082391052) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027432081) (lf 891802895300214820) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576213) (lf 909824991330451478) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7674638256168252850312) (lf 8855148809891132719132) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622745) (lf 1157559254183215118) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 135255903240310) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711438235534524476) (lf 127553684439066) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 10478164998020239958028) (lf 7600896314765679738910) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516145) (lf 1157552659529269298) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 1098989369148997644) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 7305793449980110340134) (lf 3408153) (lf 3408153))) (node (node (lf 128105521160357) (lf 9298122879135705120814) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 16510099574) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 7748434229762512535566) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457357) (lf 9076689904751377694788) (lf 3457357) (lf 3457357)))) (node (node (node (lf 221195) (lf 7379472327789397770256) (lf 16779214964) (lf 221195)) (node (lf 12416622757) (lf 127554154463336) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 137450094657574) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 1126008768560676886) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1252030385236410391) (lf 6863008536317934354460) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 138001528610971) (lf 141303217307670) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368585) (lf 1071934786035105804) (lf 14564368585) (lf 14564368585)) (node (lf 140204578693311) (lf 909824992269975588) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 86441664369572614550765582) (lf 9150548917749667250206) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1450145) (lf 1157560357318737988) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 5682272792713718054926) (lf 17114587295) (lf 17114587295)) (node (lf 3522847) (lf 1098989370893828134) (lf 3522847) (lf 3522847))) (node (node (lf 483339) (lf 9371846809433940754486) (lf 483339) (lf 483339)) (node (lf 12249052440094493409292) (lf 891789701160681484) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132506789159081) (lf 1071965572495360014) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375457) (lf 134153572876356) (lf 3375457) (lf 3375457)))) (node (node (node (lf 112160656195725) (lf 5829873772398985314328) (lf 112160656195725) (lf 112160656195725)) (node (lf 93696104730989123407855638) (lf 747686058225090572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368581) (lf 130855038156868) (lf 14564368581) (lf 14564368581)) (node (lf 140204310323415) (lf 16778444822) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10330573028833030774806) (lf 8043708243428550230044) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389107741) (lf 10805788698) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 9002704739286475030540) (lf 138003676356819) (lf 138003676356819)) (node (lf 3187075) (lf 1071965573971755044) (lf 3187075) (lf 3187075))) (node (node (lf 29140078370853) (lf 9150404808059149271080) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358554284229) (lf 1654817) (lf 125358554284229) (lf 125358554284229)) (node (lf 2105565) (lf 7305604285601620901902) (lf 2105565) (lf 2105565)) (node (lf 3309867) (lf 1126035157913878566) (lf 3309867) (lf 3309867))) (node (node (lf 131403519221927) (lf 9298140900131284402234) (lf 131403519221927) (lf 131403519221927)) (node (lf 1504253957957607438) (lf 111060204978190) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 1144046262788341966) (lf 9003056021156922195982) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3506545) (lf 15973531718) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 4630814725) (lf 3416479) (lf 135255903780982) (lf 4630814725)) (node (lf 11879686289) (lf 9150666042126304673878) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 882790198487318554) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 909817294748942358) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892837519) (lf 9372026936926361485336) (lf 13892837519) (lf 13892837519)) (node (lf 8120639543) (lf 1157522970298957838) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415303) (lf 1098993766927073362) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302006923448) (lf 7748515301152875118618) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10404369013426501148682) (lf 6862999530218191224862) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325111) (lf 17248337958) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 909834886264160268) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 135250937036836) (lf 3293455) (lf 3293455))) (node (node (lf 1035927981531660455) (lf 7527091332868290822190) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12101532535098593321030) (lf 141304023105618) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16577798375) (lf 7305658328797149446158) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 127555295051826) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13490135177) (lf 7379400270195359711248) (lf 135255500439656) (lf 13490135177)) (node (lf 1482805) (lf 88520753479702) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 11006967844) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 9076599807470062682134) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295670937) (lf 6862945485923151052828) (lf 14295670937) (lf 14295670937)) (node (lf 16711622809) (lf 141304022548494) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 137455463366774) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245789) (lf 135250265948186) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14832345229) (lf 8855274911780210950174) (lf 14832345229) (lf 14832345229)) (node (lf 1564861) (lf 1107983375673507890) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 115458116829196) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 1071964474594328614) (lf 3522841) (lf 3522841))) (node (node (lf 8560118009301034123428) (lf 9372062977818008420398) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560226109437932765320) (lf 141303620681844) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361844068098088) (lf 9002812826777043746830) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3195219) (lf 13557596228) (lf 3195219) (lf 3195219)))) (node (node (node (lf 42332338626565) (lf 7379517363785671557136) (lf 137455464202358) (lf 42332338626565)) (node (lf 16443154597) (lf 17248927880) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230546) (lf 945853787410153522) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69827109511255) (lf 130855440924694) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10671562903) (lf 7379535384781250838556) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029082) (lf 137449759227926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564270233) (lf 6051207673089068548108) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099197104318) (lf 7305793448880598712356) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8191210140627843104910) (lf 9371927861033094037534) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 13288128545) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 7231799294908138962958) (lf 761945) (lf 761945)) (node (lf 3326245) (lf 9076743931454231822374) (lf 3326245) (lf 3326245))) (node (node (lf 97318390243469) (lf 9150548930943806783542) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 9396355084) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855486620552901755048) (lf 1044946173754671118) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490145) (lf 1126034060415500356) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1171471) (lf 8043483061248158040088) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 945844441829752844) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416773) (lf 1044943974328762438) (lf 16443416773) (lf 16443416773)) (node (lf 9372063017957968363734) (lf 1126034057328492566) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12416393353) (lf 9371927859933582409756) (lf 12416393353) (lf 12416393353)) (node (lf 16980091067) (lf 137449759260698) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 90169349013516) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260675) (lf 945866983428735012) (lf 3260675) (lf 3260675))) (node (node (lf 1315075283132653572) (lf 7896107275837910876200) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 179226167279687) (lf 15973564577) (lf 179226167279687) (lf 179226167279687)) (node (lf 1777825) (lf 1071941383239188494) (lf 1777825) (lf 1777825)) (node (lf 3227955) (lf 8560172053591711318066) (lf 3227955) (lf 3227955))) (node (node (lf 1071961176731410598) (lf 9371864833728054919240) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131405666967751) (lf 130851414278158) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712428351662) (lf 135249460641806) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3211639) (lf 1108016363505369158) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1368201) (lf 3539325) (lf 1071984268756713554) (lf 1368201)) (node (lf 1466419) (lf 9372063014101892137072) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 10335879194) (lf 5436416017) (lf 5436416017)) (node (lf 16309182643) (lf 9076536757075279380502) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898509) (lf 6715326497336932417564) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825541145) (lf 141300801323022) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 1099005861554978920) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578660539) (lf 8560181047596826542106) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 981886983952629915) (lf 7527091324072197799966) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292335) (lf 1157560355305472038) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 1071964472849498124) (lf 14832804045) (lf 14832804045)) (node (lf 3440913) (lf 137454926725156) (lf 3440913) (lf 3440913))) (node (node (lf 10920940896786848227366) (lf 8043618181331607306286) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 110514274869385) (lf 1157559260223012968) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 91268994875406) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 134152364916786) (lf 3162439) (lf 3162439)))) (node (node (node (lf 110512261177481) (lf 6862900443329807499280) (lf 137454927282280) (lf 110512261177481)) (node (lf 11363716799950966136882) (lf 97867340513330) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 185823505596499) (lf 882796795557085222) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641074869) (lf 8560172038198548529174) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14228553880) (lf 8043555121041219354652) (lf 14228553880) (lf 14228553880)) (node (lf 34638576115739) (lf 882794047717539862) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973385241) (lf 6124958620587021942796) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 909818395200110628) (lf 2089087) (lf 2089087))) (node (node (lf 34636696870935) (lf 7600959365160463040542) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105535) (lf 111063828299809) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 1071984264059093004) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 108862791794726) (lf 3293467) (lf 3293467))) (node (node (lf 3959808045) (lf 9372026952319524274228) (lf 3959808045) (lf 3959808045)) (node (lf 120410416455883) (lf 1157560360539963508) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835915945) (lf 8560172033800502018062) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342675) (lf 8560235113882099269700) (lf 3342675) (lf 3342675)))) (node (node (node (lf 42333143932933) (lf 9371765723749927010320) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339772698647) (lf 141303754063990) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368595) (lf 1098976174741028914) (lf 14564368595) (lf 14564368595)) (node (lf 1684415537923154006) (lf 8560235088593331830806) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14429659287) (lf 8043618171436002656284) (lf 14429659287) (lf 14429659287)) (node (lf 4094124085) (lf 801725404724740122) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905947) (lf 8559964867118130970636) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056893) (lf 1071964474460110884) (lf 1056893) (lf 1056893))) (node (node (lf 270365) (lf 7379481348182792060968) (lf 270365) (lf 270365)) (node (lf 1459208065542299652) (lf 141303217700934) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 106390194915959185433296928) (lf 82472901722126) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260711) (lf 15973269542) (lf 3260711) (lf 3260711))) (node (node (lf 96768634421388) (lf 9372026953419035902006) (lf 96768634421388) (lf 96768634421388)) (node (lf 990906280989769924) (lf 137448349827084) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203907735783) (lf 137452510625806) (lf 140203907735783) (lf 140203907735783)) (node (lf 3211625) (lf 1107996572296069190) (lf 3211625) (lf 3211625)))) (node (node (node (lf 43432789811215) (lf 8043492068447412797464) (lf 43432789811215) (lf 43432789811215)) (node (lf 135801968418967) (lf 130852689379340) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 1107994369112064070) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372063017957162926262) (lf 9002749782979330211866) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1269787) (lf 8043537107742221467678) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 945846092506480676) (lf 12684992669) (lf 12684992669)) (node (lf 8191345281055680184474) (lf 7305658327697637818380) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326211) (lf 1098989370759610404) (lf 3326211) (lf 3326211))) (node (node (lf 125906229502117) (lf 9150548923247225389096) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181639) (lf 135253487263862) (lf 13893181639) (lf 13893181639)) (node (lf 1892581) (lf 6567779558648170446862) (lf 1892581) (lf 1892581)) (node (lf 3391797) (lf 108863597101106) (lf 3391797) (lf 3391797))) (node (node (lf 3288719377) (lf 9372026963314640552008) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 693636815114158102) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161131920359472) (lf 137454926544910) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3342711) (lf 1126035160061362246) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1630351) (lf 3473791) (lf 134154512400466) (lf 1630351)) (node (lf 168229171789875) (lf 88520216551438) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948559) (lf 137449289351194) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 7748380190965030502422) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114908697043081) (lf 7600770212876601507868) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639145) (lf 10805690382) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 16375677044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052860663316666) (lf 9076689881661633511450) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 33537051025421) (lf 9150404802561591132190) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325167) (lf 1157533967831318578) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 945866981818122252) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 7231925408891845099558) (lf 3211543) (lf 3211543))) (node (node (lf 128104447402149) (lf 9150485876150976970798) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 1949857) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1125991175837499406) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 137454926839858) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1812045835) (lf 7895918111459421437968) (lf 16376512628) (lf 1812045835)) (node (lf 12685058227) (lf 141300532838470) (lf 12685058227) (lf 12685058227)) (node (lf 119861130461395) (lf 11141185574) (lf 119861130461395) (lf 119861130461395)) (node (lf 134705544077493) (lf 1126007669049032726) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 30238650343447) (lf 7895990175650529263644) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916399648923) (lf 1157552657650221078) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384981) (lf 909805199449767948) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889951) (lf 9002758795676143108132) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 34636696838159) (lf 8043708244528061857822) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105533) (lf 1157540566109143108) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 134149814779916) (lf 17114587351) (lf 17114587351)) (node (lf 3473693) (lf 1126008769634418726) (lf 3473693) (lf 3473693))) (node (node (lf 483373) (lf 9150422830154240180278) (lf 483373) (lf 483373)) (node (lf 14631403723) (lf 693631317556019212) (lf 14631403723) (lf 14631403723)) (node (lf 136904835899561) (lf 9076680867865308987406) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359067) (lf 1071984267817189444) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112710479126669) (lf 9371864802941729341456) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239992635415) (lf 725162012774154252) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 111063828856900) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672183) (lf 1071984264730181654) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14429905047) (lf 9371783744745506291740) (lf 14429905047) (lf 14429905047)) (node (lf 4094074909) (lf 111061480194074) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 7305604284502109274124) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105597) (lf 909835987386417188) (lf 2105597) (lf 2105597))) (node (node (lf 1319069) (lf 6863008542915004121128) (lf 1319069) (lf 1319069)) (node (lf 125907840344261) (lf 137452242346054) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105567) (lf 6051225688587089690638) (lf 2105567) (lf 2105567)) (node (lf 3424553) (lf 1099009162103128102) (lf 3424553) (lf 3424553))) (node (node (lf 1433647) (lf 8043708259921224646714) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 747675612596191246) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 9002956941965119864846) (lf 140203773452495) (lf 140203773452495)) (node (lf 3408241) (lf 1126015368851767366) (lf 3408241) (lf 3408241)))) (node (node (node (lf 43433863536651) (lf 8855256894083166552088) (lf 43433863536651) (lf 43433863536651)) (node (lf 7010591510958326464662) (lf 1107974028415385612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 1654920) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 1071947981114359834) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738724379) (lf 7527046288075924013086) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 882796797234806822) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 909824990659362828) (lf 8389369947) (lf 8389369947)) (node (lf 3449251) (lf 115459727441956) (lf 3449251) (lf 3449251))) (node (node (lf 125356406571173) (lf 6715398563727063498796) (lf 125356406571173) (lf 125356406571173)) (node (lf 127008023109831) (lf 14094180434) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 7748371179367729233934) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 13557448754) (lf 3350935) (lf 3350935))) (node (node (lf 3288670225) (lf 9371909871923351961676) (lf 3288670225) (lf 3288670225)) (node (lf 131406606491847) (lf 882787999464062998) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507191877809) (lf 7305604289999667413014) (lf 132507191877809) (lf 132507191877809)) (node (lf 3449251) (lf 130857454616680) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 17314168836) (lf 3219847) (lf 16376217716) (lf 17314168836)) (node (lf 11879702673) (lf 9150548947436481200212) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125265038) (lf 1098960781578240022) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662547) (lf 6567779563046216957974) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961593105864873598986) (lf 9371864807339775852568) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9076653868811560468630) (lf 1157515273717448718) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 1044950571398529106) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456441) (lf 1071954578184224794) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10404224882845128286218) (lf 7379481342685233922078) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228243487) (lf 1157540564095877158) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 9002812825677532119052) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 1126027461198151716) (lf 3244301) (lf 3244301))) (node (node (lf 161631833538599) (lf 9372026947921477763116) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535120453701) (lf 1108000967859552338) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 9076536752677232869390) (lf 15369543845) (lf 15369543845)) (node (lf 3506497) (lf 8560235103986494619698) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10268844169) (lf 5829873768000938803216) (lf 1126035160866668626) (lf 10268844169)) (node (lf 133053122248883) (lf 141296640524300) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027399313) (lf 111061681373220) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576181) (lf 7748434234160559046678) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7674638256168252833928) (lf 9150296715071022415900) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 1107974028549603342) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 16779165832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025498824769596) (lf 1071984264998617114) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10537361549) (lf 7822257243650597011486) (lf 10537361549) (lf 10537361549)) (node (lf 499761) (lf 17248436274) (lf 499761) (lf 499761)) (node (lf 6376054863) (lf 1107996568403755020) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 909834888008990758) (lf 3424537) (lf 3424537))) (node (node (lf 128104447385737) (lf 9371909855430677545006) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 17248993398) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 8560090969007209201678) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359055) (lf 1126008771647684676) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1155085) (lf 6715398548333900709904) (lf 16779231350) (lf 1155085)) (node (lf 134702591025317) (lf 141302814539880) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369477) (lf 882803392626851890) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298262528114529304756) (lf 945866982489210902) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1252047977422454807) (lf 7896026204447548293148) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 138001260109979) (lf 1157559254720086038) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885013) (lf 9002650696090946486284) (lf 16711885013) (lf 16711885013)) (node (lf 140204310388959) (lf 97867541135396) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7010483411371519295630) (lf 8855419026968287068190) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105521) (lf 945864784204152902) (lf 2105521) (lf 2105521)) (node (lf 9371950412022486253726) (lf 6051207674188580175886) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178789) (lf 1107996570148585510) (lf 3178789) (lf 3178789))) (node (node (lf 1342104577880981514) (lf 7896134305132256542774) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1495245659191222284) (lf 111060070760460) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 136904835670185) (lf 9002902898769591320590) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408225) (lf 135253084520516) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112161729937549) (lf 6715317487938654404632) (lf 112161729937549) (lf 112161729937549)) (node (lf 101717107957927) (lf 801729253753634828) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443449557) (lf 1107993269600436292) (lf 16443449557) (lf 16443449557)) (node (lf 140204310323383) (lf 1108016360284143638) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1261056277933719577) (lf 8855419025868775440412) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685107381) (lf 130852689494042) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356811) (lf 6567779557548658819084) (lf 138003676356811) (lf 138003676356811)) (node (lf 3195139) (lf 9002902910864219226148) (lf 3195139) (lf 3195139))) (node (node (lf 29139809902597) (lf 9371765736944066543656) (lf 29139809902597) (lf 29139809902597)) (node (lf 125358554316997) (lf 1654945) (lf 125358554316997) (lf 125358554316997)) (node (lf 1810593) (lf 7748326143371455447054) (lf 1810593) (lf 1810593)) (node (lf 3359023) (lf 7305793456577180106802) (lf 3359023) (lf 3359023))) (node (node (lf 131404458746023) (lf 9371927876426256826426) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858300615) (lf 945833996200853518) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144046262788341934) (lf 9076842997451894620174) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3539313) (lf 134153707094086) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1170973288927690757) (lf 3441021) (lf 137455329689716) (lf 1170973288927690757)) (node (lf 16174686381) (lf 9372026971011221946454) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 891797397742075930) (lf 7583965261) (lf 7583965261)) (node (lf 16577880243) (lf 90170020102166) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 6346391615862070296604) (lf 13892968591) (lf 13892968591)) (node (lf 3825639465) (lf 882794047180668942) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631495) (lf 1108000966181830738) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854496202495295672) (lf 107762474844186) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120409073885339) (lf 8043591150937750011934) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 130853025095718) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 7748515293456293724172) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 16778559524) (lf 3326223) (lf 3326223))) (node (node (lf 1384489) (lf 7600878309163263246382) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 17248878696) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 909818393723715598) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 1071984266609229874) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13490266249) (lf 8043483056850111528976) (lf 16779116648) (lf 13490266249)) (node (lf 31339638579237) (lf 88521021915162) (lf 31339638579237) (lf 31339638579237)) (node (lf 1522266157846528083) (lf 130852890673188) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028021) (lf 7305793441184017317910) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295670941) (lf 8043537106642709839900) (lf 14295670941) (lf 14295670941)) (node (lf 1531963) (lf 725164212468531222) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 5534662810227242549260) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245757) (lf 16778477594) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615939724) (lf 9150422816960100646942) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564857) (lf 1157560356110778418) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 1071972169431007244) (lf 6375989279) (lf 6375989279)) (node (lf 3195163) (lf 9076680881059448520742) (lf 3195163) (lf 3195163))) (node (node (lf 8560118005452542083208) (lf 9371765743541136310324) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 135255903445110) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621357445551554600) (lf 7305793436785970806798) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3227987) (lf 130855441301572) (lf 3227987) (lf 3227987)))) (node (node (node (lf 24740957921293) (lf 7527091316375616405520) (lf 1126035163148370036) (lf 24740957921293)) (node (lf 9002857885867424759972) (lf 134151224230004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262711230532) (lf 1044932979212484658) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827109511223) (lf 1098989369820086294) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100615985504407) (lf 7600896313666168111132) (lf 100615985504407) (lf 100615985504407)) (node (lf 1126004373065261210) (lf 141304022614038) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711884953) (lf 7231799293808627335180) (lf 16711884953) (lf 16711884953)) (node (lf 9445881518900173848766) (lf 909834887874773028) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8191210140627843072142) (lf 9372026940224896368670) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 13288874054) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 7305586271203111387150) (lf 761937) (lf 761937)) (node (lf 3162407) (lf 127554489745446) (lf 3162407) (lf 3162407))) (node (node (lf 103915460010125) (lf 9298122883533751631926) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 130851280060428) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150634525732254580904) (lf 13557153806) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3514795) (lf 1126035159927144516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 25839664226315) (lf 6715326495137909162008) (lf 25839664226315) (lf 25839664226315)) (node (lf 105015642841255) (lf 1157540562351046668) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 13288669254) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372063017957968363702) (lf 7305649328194964455450) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14563877001) (lf 9372026939125384740892) (lf 14563877001) (lf 14563877001)) (node (lf 12685058221) (lf 141304022646810) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 1071946880663191564) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 1044946175231066148) (lf 3285391) (lf 3285391))) (node (node (lf 1315079681179164676) (lf 9371846801737359360040) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 179226167328839) (lf 17248927946) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105553) (lf 9002704740385986658318) (lf 2105553) (lf 2105553)) (node (lf 3277107) (lf 107764085456946) (lf 3277107) (lf 3277107))) (node (node (lf 1071961176731410574) (lf 8855401035659521736776) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858267791) (lf 1098956383531728910) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 16778379278) (lf 1974385) (lf 1974385)) (node (lf 3252619) (lf 137454927003718) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1630345) (lf 3359103) (lf 9076843034835289964626) (lf 1630345)) (node (lf 32439284441139) (lf 9372081028500401651824) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 130852219584538) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 7231871356900223533078) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072140) (lf 6862900449926877265948) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 945844441963970574) (lf 8120639529) (lf 8120639529)) (node (lf 118211661586583) (lf 1108013060809736296) (lf 118211661586583) (lf 118211661586583)) (node (lf 138005018534075) (lf 108861986488346) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 119859250954395) (lf 7896026205547059920926) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819292319) (lf 141304022745126) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 9076680866765797359628) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 9076897052742051069988) (lf 3457297) (lf 3457297))) (node (node (lf 10920940896786848227364) (lf 7600959373956556062766) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 128107132035271) (lf 1108013062487457896) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 1071947980309053454) (lf 16040911015) (lf 16040911015)) (node (lf 3211591) (lf 135251876560946) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110512261243017) (lf 7379409277394614468624) (lf 9076897090125446414440) (lf 110512261243017)) (node (lf 11363716799950966136868) (lf 107762945163332) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 120410953392339) (lf 891803994811842598) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461525) (lf 107762206408726) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14228553884) (lf 9297933718055750565916) (lf 14228553884) (lf 14228553884)) (node (lf 4228341787) (lf 891801246972297238) (lf 4228341787) (lf 4228341787)) (node (lf 8120901705) (lf 6567680478356856487948) (lf 8120901705) (lf 8120901705)) (node (lf 1720445434923302974) (lf 8560036937906308562980) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 52228882915351) (lf 8043681222930297585694) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548473) (lf 111063829061700) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 9003056020057410568204) (lf 17114587355) (lf 17114587355)) (node (lf 3375389) (lf 1071965574105972774) (lf 3375389) (lf 3375389))) (node (node (lf 3154485259) (lf 7896044233139708969014) (lf 3154485259) (lf 3154485259)) (node (lf 119860593524939) (lf 141304023400566) (lf 119860593524939) (lf 119860593524939)) (node (lf 128108608430249) (lf 107761669537806) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391829) (lf 115461874925636) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42334217805837) (lf 8043618164838932889616) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508503) (lf 16778535048) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330785989) (lf 1107983373995786290) (lf 121510330785989) (lf 121510330785989)) (node (lf 1684412239320891446) (lf 115458787917846) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 118209782161559) (lf 8855274910680699322396) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124077) (lf 1157522971104264218) (lf 4094124077) (lf 4094124077)) (node (lf 1558297154291458074) (lf 82472767504396) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 1056889) (lf 9002893903664964468772) (lf 1056889) (lf 1056889))) (node (node (lf 270361) (lf 7895990182247599030312) (lf 270361) (lf 270361)) (node (lf 1459212463588810756) (lf 1157559257941311558) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1827037) (lf 1071939184215900174) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 134151559610406) (lf 3309863) (lf 3309863))) (node (node (lf 103365905588364) (lf 9372062982216054931510) (lf 103365905588364) (lf 103365905588364)) (node (lf 8117504253868195217548) (lf 675618018558132238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735759) (lf 8560235084195285319694) (lf 140203907735759) (lf 140203907735759)) (node (lf 3309929) (lf 137452511084614) (lf 3309929) (lf 3309929)))) (node (node (node (lf 43433863553039) (lf 8855148807692109463576) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802505322663) (lf 141303217225740) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470535) (lf 137452242141254) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372058511608756486326) (lf 7231871359099246788634) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 17044376608779) (lf 6420241643651337650206) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091053) (lf 17248321572) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675162) (lf 91268860657676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 1107996570014367780) (lf 3350935) (lf 3350935))) (node (node (lf 98967590600869) (lf 9372026945722454507560) (lf 98967590600869) (lf 98967590600869)) (node (lf 127008023060679) (lf 16778870945) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 7231862345302922264590) (lf 1990885) (lf 1990885)) (node (lf 3424565) (lf 9002902918560800620594) (lf 3424565) (lf 3424565))) (node (node (lf 7583703087) (lf 9372062992111659581512) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491851) (lf 738672811387944982) (lf 131406606491851) (lf 131406606491851)) (node (lf 13577380161131920359472) (lf 9076897040647423164430) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3375481) (lf 14094516306) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1368215) (lf 3506559) (lf 135254024044626) (lf 1368215)) (node (lf 168229171806259) (lf 141302814277665) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448465) (lf 747687707224096804) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 91269531746326) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114910844559497) (lf 7822131141761518780444) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416639129) (lf 130852689395726) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 16509894774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135045111048782010) (lf 13557252122) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 51129237069837) (lf 9371765731446508404766) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 945853789087875122) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 1044946173620453388) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 7305712385186817523750) (lf 3277079) (lf 3277079))) (node (node (lf 97318121808009) (lf 7896134300734210031662) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 2105582) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 7231925395697705566222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342663) (lf 909835989533900868) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106507) (lf 8043492064049366286352) (lf 16510730358) (lf 106507)) (node (lf 12148170917) (lf 13557309576) (lf 12148170917) (lf 12148170917)) (node (lf 133055269994707) (lf 130853024890918) (lf 133055269994707) (lf 133055269994707)) (node (lf 9298276040563618513108) (lf 909835986446893078) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 47830836387863) (lf 8043564128240474112028) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001394393267) (lf 10805755926) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384969) (lf 7748272099076415275020) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889919) (lf 9076545771971115532324) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 52228882882575) (lf 8043735266125826129950) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515697) (lf 1157552660737228868) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 135249326424076) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 1044946175365283878) (lf 3490077) (lf 3490077))) (node (node (lf 368651) (lf 7896107283534492270646) (lf 368651) (lf 368651)) (node (lf 14631420107) (lf 738667313829806092) (lf 14631420107) (lf 14631420107)) (node (lf 128108474212521) (lf 7748524301755060109326) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391835) (lf 9076843027138708570180) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112711552868493) (lf 7896134284241535614992) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258023) (lf 1157507577001721868) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295916741) (lf 945863683014803524) (lf 14295916741) (lf 14295916741)) (node (lf 136905775308983) (lf 15973138454) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870386419859607) (lf 7527172387765978988572) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107765) (lf 945844442769276954) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 7748326142271943819276) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105593) (lf 7748524313849688014884) (lf 2105593) (lf 2105593))) (node (node (lf 1319065) (lf 7379517376979811090472) (lf 1319065) (lf 1319065)) (node (lf 125908377247941) (lf 141304023007302) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826977) (lf 6125012664882062114830) (lf 1826977) (lf 1826977)) (node (lf 3457321) (lf 1108016361357885478) (lf 3457321) (lf 3457321))) (node (node (lf 4228243495) (lf 8043735281518988918842) (lf 4228243495) (lf 4228243495)) (node (lf 44535523106831) (lf 801718808124735502) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203773452463) (lf 9076743918260092289038) (lf 140203773452463) (lf 140203773452463)) (node (lf 3441009) (lf 127556637229126) (lf 3441009) (lf 3441009)))) (node (node (node (lf 43433863667727) (lf 9150404799263056248856) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925158) (lf 137449759145996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 15973564552) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445145505848) (lf 9076545766473557393434) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 32437673615371) (lf 7895981169550786134046) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228341791) (lf 891803996489564198) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 7748434228663000907788) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 127554355527716) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 7895990184446622285868) (lf 1368103) (lf 1368103)) (node (lf 14430101703) (lf 17248698450) (lf 14430101703) (lf 14430101703)) (node (lf 15638241477) (lf 8560027918612425900046) (lf 15638241477) (lf 15638241477)) (node (lf 3375425) (lf 130855441154098) (lf 3375425) (lf 3375425))) (node (node (lf 7583703081) (lf 9372026965513663807564) (lf 7583703081) (lf 7583703081)) (node (lf 122609439662223) (lf 111060741849110) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011731607728) (lf 7748326147769501958166) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3473785) (lf 1099005865984163944) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 2483134469) (lf 3375485) (lf 16510435446) (lf 2483134469)) (node (lf 16174686383) (lf 9372026969911710318676) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 1107967980832997398) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 7231862349700968775702) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 7896134288639582126104) (lf 11745239183) (lf 11745239183)) (node (lf 3825655861) (lf 747686058359308302) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415315) (lf 14093975634) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360888) (lf 9002812833374113513498) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10404368998033204142090) (lf 7895990176750040891422) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8523341871) (lf 1157552658723962918) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 9076599801972504543244) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 15973253156) (lf 3211535) (lf 3211535))) (node (node (lf 15503532199) (lf 9372080991117006307372) (lf 15503532199) (lf 15503532199)) (node (lf 48933166964805) (lf 1157560358258262098) (lf 48933166964805) (lf 48933166964805)) (node (lf 1099005867796758692) (lf 6567788565847425204238) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3522881) (lf 115460666966066) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11342585993) (lf 6715317483540607893520) (lf 15973810280) (lf 11342585993)) (node (lf 133053390684339) (lf 88520216608782) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948497) (lf 945846090828759076) (lf 16174948497) (lf 16174948497)) (node (lf 134706483601589) (lf 8560090973405255712790) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12147990681) (lf 9297870667660967264284) (lf 12147990681) (lf 12147990681)) (node (lf 12416524441) (lf 1157560353694859278) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 1108019657879502964) (lf 5973401685) (lf 5973401685)) (node (lf 1711438235534327868) (lf 15973171226) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 121506572230797) (lf 7896044219945569435678) (lf 121506572230797) (lf 121506572230797)) (node (lf 466993) (lf 130853830402098) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 137452510609420) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 7748515307749944885286) (lf 3473689) (lf 3473689))) (node (node (lf 128104984289417) (lf 9150666020136072118318) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769540) (lf 2048161) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 97866064740366) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539279) (lf 945866985576218692) (lf 3539279) (lf 3539279)))) (node (node (node (lf 15944059559947) (lf 7379481334988652527632) (lf 1108019664724607092) (lf 15944059559947)) (node (lf 16443187381) (lf 2105480) (lf 16443187381) (lf 16443187381)) (node (lf 51132995625029) (lf 891810591881609266) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040562678857908) (lf 1044946174291542038) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1252047979033067543) (lf 8043600157037493141532) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 855787295844221082) (lf 1107974029086474262) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564368537) (lf 9076437672385918910476) (lf 14564368537) (lf 14564368537)) (node (lf 140204310388927) (lf 1071954578855313444) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191075032088930599054) (lf 9150566932148176764958) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105505) (lf 1157540566243360838) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 6124994650483552600078) (lf 778329) (lf 778329)) (node (lf 3195173) (lf 137452510822438) (lf 3195173) (lf 3195173))) (node (node (lf 1417261) (lf 9371900852629469298742) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 945832896689225740) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579048063176) (lf 1126008768023805966) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440993) (lf 16778821700) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112161730035853) (lf 6862891440528599253016) (lf 112161730035853) (lf 112161730035853)) (node (lf 101717107957911) (lf 882794047046451212) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206597) (lf 137452107923524) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310192311) (lf 137454926610454) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10268893321) (lf 9150566931048665137180) (lf 10268893321) (lf 10268893321)) (node (lf 12685107373) (lf 1157559254988521498) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 7231862344203410636812) (lf 122610245001371) (lf 122610245001371)) (node (lf 3219847) (lf 9076689887159191650340) (lf 3219847) (lf 3219847))) (node (node (lf 29140078338053) (lf 8043618178033072422952) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630279) (lf 1654913) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 8559982882616152113166) (lf 1777873) (lf 1777873)) (node (lf 3162419) (lf 909834888814297138) (lf 3162419) (lf 3162419))) (node (node (lf 131404458745999) (lf 9372026955618059157562) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967755) (lf 1044913188003184654) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080995317645164718) (lf 15973072910) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3178869) (lf 135253218738246) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1171593) (lf 3473789) (lf 137455463907446) (lf 1171593)) (node (lf 16174686377) (lf 9298276023513268551766) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 945840593270620186) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 1071946881334280214) (lf 16846315731) (lf 16846315731))) (node (node (lf 927837191354318991) (lf 6420178592157042720796) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639449) (lf 1157532865903755278) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068499) (lf 15570370664) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067032763) (lf 1071964473789022234) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 102265185861787) (lf 6863008537417445982238) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819325087) (lf 141303217438758) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 8560172032700990390284) (lf 16980353243) (lf 16980353243)) (node (lf 3375377) (lf 1099009161968910372) (lf 3375377) (lf 3375377))) (node (node (lf 26940786663461) (lf 7896026214343152943150) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125765) (lf 130857454280808) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 7748380186566983991310) (lf 15638257831) (lf 15638257831)) (node (lf 3293509) (lf 9076843017243103920178) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92919001391241) (lf 6346391609265000529936) (lf 1099009166532313192) (lf 92919001391241)) (node (lf 33538661834789) (lf 90170759118884) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823237144659) (lf 1107975677414391844) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641205973) (lf 909834886935248918) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12080873624) (lf 6862963500321660567580) (lf 12080873624) (lf 12080873624)) (node (lf 33539064487963) (lf 1157516373765963798) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385289) (lf 5682236762817187397644) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609606779068) (lf 1108016360552579098) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1302559) (lf 9297996769550045495326) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 141304022843442) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 9076743917160580661260) (lf 8523603999) (lf 8523603999)) (node (lf 3244315) (lf 909835987520634918) (lf 3244315) (lf 3244315))) (node (node (lf 8560118009301034123400) (lf 8043618184630142189620) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 141303754899574) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361843598065704) (lf 909834886398377998) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3277139) (lf 1098989372907094084) (lf 3277139) (lf 3277139)))) (node (node (node (lf 42333143965709) (lf 7896026197850478526480) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 141303619846260) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 11946491954) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440148023) (lf 1107996569074843670) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118208171548823) (lf 7822257242551085383708) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126003273486450842) (lf 738678859909857306) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1794139) (lf 7305586270103599759372) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 8560172045895129923620) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 9372080983420424912926) (lf 1318945) (lf 1318945)) (node (lf 46734143692805) (lf 17248600134) (lf 46734143692805) (lf 46734143692805)) (node (lf 1056857) (lf 7748308128972945932302) (lf 1056857) (lf 1056857)) (node (lf 3211559) (lf 9003056034351061729318) (lf 3211559) (lf 3211559))) (node (node (lf 846773498580074636) (lf 9371909859828724056118) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 1098955284020101132) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052579047833768) (lf 130855440859150) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3539297) (lf 13557612614) (lf 3539297) (lf 3539297)))) (node (node (node (lf 43431850270731) (lf 6862900447727854010392) (lf 43431850270731) (lf 43431850270731)) (node (lf 135802505322675) (lf 1044923633632083980) (lf 135802505322675) (lf 135802505322675)) (node (lf 1761367) (lf 130855172374598) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968232630) (lf 90170288537626) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14564139161) (lf 9372080982320913285148) (lf 14564139161) (lf 14564139161)) (node (lf 12685058205) (lf 882795697723179044) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 9076536751577721241612) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293443) (lf 13557334052) (lf 3293443) (lf 3293443))) (node (node (lf 1315079681447600132) (lf 9371864816135868874792) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 118211393167559) (lf 134153975636084) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 9076491716680959082510) (lf 1712289) (lf 1712289)) (node (lf 3309875) (lf 1071964475399634994) (lf 3309875) (lf 3309875))) (node (node (lf 8781505959783715618958) (lf 9150548940839411433544) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439695047) (lf 1107963582786486286) (lf 122609439695047) (lf 122609439695047)) (node (lf 1657395039200673840) (lf 1099009160492515342) (lf 1657395039200673840) (lf 1657395039200673840)) (node (lf 3277175) (lf 9076897071433748742214) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1237135) (lf 3383707) (lf 1126027464285159506) (lf 1237135)) (node (lf 1378133375436881971) (lf 9372081032898448162936) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448525) (lf 1098962980601495578) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 7305658333195195957270) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035389090458612408334) (lf 7379409283991684235292) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8120639513) (lf 1044923633766301710) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 137454523842664) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144052860663513306) (lf 1071965573300666394) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 119859250970779) (lf 8043600158137004769310) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325175) (lf 882803394304573490) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 108861046964236) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 1126034058268016676) (lf 3490065) (lf 3490065))) (node (node (lf 97318121824421) (lf 7896107279136445759534) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906183) (lf 1157560359734657128) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 9002758783581515202574) (lf 16577781959) (lf 16577781959)) (node (lf 3227975) (lf 16778674226) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900812294652559497) (lf 7526983229984559317008) (lf 1126034062831419496) (lf 900812294652559497)) (node (lf 101716973740197) (lf 141300398620740) (lf 101716973740197) (lf 101716973740197)) (node (lf 133605361361107) (lf 945847190340386854) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461493) (lf 1071964473520586774) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 116560313417880) (lf 6715398554930970476572) (lf 116560313417880) (lf 116560313417880)) (node (lf 3959840795) (lf 1157533965952270358) (lf 3959840795) (lf 3959840795)) (node (lf 5973286937) (lf 7231763265011608305676) (lf 5973286937) (lf 5973286937)) (node (lf 14093889002893308837950) (lf 91270471270436) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 34636696870927) (lf 7896125284738862252062) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 111063828799556) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 9076842996352382992396) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 9002902911963730853926) (lf 3391773) (lf 3391773))) (node (node (lf 385069) (lf 8043618185729653817398) (lf 385069) (lf 385069)) (node (lf 119860593524939) (lf 639588122027474956) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905372803301) (lf 1071964472983715854) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424597) (lf 9076743947946906239044) (lf 3424597) (lf 3424597)))) (node (node (node (lf 81000834017453136196747268) (lf 7527172381168909221904) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 34638307680295) (lf 725157614727577612) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206611) (lf 137450899963954) (lf 134705007206611) (lf 134705007206611)) (node (lf 1684415537855774774) (lf 9076743922658138800150) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 12282224791) (lf 9150422815860589019164) (lf 12282224791) (lf 12282224791)) (node (lf 4094124061) (lf 882794047985975322) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 1071939184081682444) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 9076680879959936892964) (lf 1056881) (lf 1056881))) (node (node (lf 270353) (lf 8855220874082240544808) (lf 270353) (lf 270353)) (node (lf 1459212463857246212) (lf 1107994370789785670) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1827033) (lf 9002686725987477143566) (lf 1827033) (lf 1827033)) (node (lf 3326247) (lf 135251071254566) (lf 3326247) (lf 3326247))) (node (node (lf 103365704188044) (lf 9372080996614564446262) (lf 103365704188044) (lf 103365704188044)) (node (lf 990906280989769868) (lf 693632417067646990) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203907735727) (lf 115458251046926) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342697) (lf 115462009143366) (lf 3342697) (lf 3342697)))) (node (node (node (lf 25840603750411) (lf 6715371531134182948888) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802505322647) (lf 1098955282677243916) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641470487) (lf 115462278021202) (lf 52232641470487) (lf 52232641470487)) (node (lf 2039929) (lf 7748380193164053757978) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 6715389548831227346974) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 130852890877988) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029609626) (lf 7231925394598193938444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3416479) (lf 137452510806052) (lf 3416479) (lf 3416479))) (node (node (lf 125355869667493) (lf 9372062974519473537064) (lf 125355869667493) (lf 125355869667493)) (node (lf 14430052551) (lf 17249026250) (lf 14430052551) (lf 14430052551)) (node (lf 1990887) (lf 7305649321597894688782) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 1126008770439725106) (lf 3359031) (lf 3359031))) (node (node (lf 3288702993) (lf 9372081006510169096264) (lf 3288702993) (lf 3288702993)) (node (lf 122609439694991) (lf 747680010642702358) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192074449) (lf 6125012669280108625942) (lf 132507192074449) (lf 132507192074449)) (node (lf 3408249) (lf 1108000970611015762) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1630359) (lf 3539327) (lf 16778936402) (lf 1630359)) (node (lf 102816619602099) (lf 2105377) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432137) (lf 801730902752641060) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768852) (lf 9076545764274534137878) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7674566190327676371080) (lf 7895918118056491204636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622839) (lf 141303217242126) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 2048136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144052310303523002) (lf 115459056353306) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10478020867438799962124) (lf 7379535385880762466334) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516157) (lf 1157540564901183538) (lf 516157) (lf 516157)) (node (lf 6376087631) (lf 13557137420) (lf 6376087631) (lf 6376087631)) (node (lf 3293463) (lf 909824992404193318) (lf 3293463) (lf 3293463))) (node (node (lf 128104984289445) (lf 8855401021365870575662) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906181) (lf 16375881844) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 7305712371992677990414) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 108864805060676) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1812062219) (lf 7895963147455695224848) (lf 2048238) (lf 1812062219)) (node (lf 134702322573477) (lf 115459526557778) (lf 134702322573477) (lf 134702322573477)) (node (lf 133055538430163) (lf 1098969577671262246) (lf 133055538430163) (lf 133055538430163)) (node (lf 9298276040563618513076) (lf 108861718052886) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 47832447000599) (lf 6862999529118679597084) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001394393243) (lf 17248206870) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 8559928838321111941132) (lf 16711885015) (lf 16711885015)) (node (lf 140204578824415) (lf 1125991177313894436) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 86441664234464075638292494) (lf 8043744273325080887326) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515681) (lf 13154656324) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 16778362892) (lf 17114587343) (lf 17114587343)) (node (lf 3359007) (lf 13557350438) (lf 3359007) (lf 3359007))) (node (node (lf 483375) (lf 8855337975369133785142) (lf 483375) (lf 483375)) (node (lf 1679437) (lf 801717708613107724) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 8560181040999756775438) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539291) (lf 1126027463345635396) (lf 3539291) (lf 3539291)))) (node (node (node (lf 112711552966797) (lf 9372026932528314974224) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258007) (lf 725164211797442572) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443416787) (lf 1044942874817134660) (lf 16443416787) (lf 16443416787)) (node (lf 140204310421719) (lf 134150485868566) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1253401) (lf 9371846795140289593372) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 1157540563290570778) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 8559982881516640485388) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105585) (lf 8560181053094384680996) (lf 2105585) (lf 2105585))) (node (node (lf 1319057) (lf 7896026211044618059816) (lf 1319057) (lf 1319057)) (node (lf 116561924391109) (lf 115462278226002) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810649) (lf 6567734522651896659982) (lf 1810649) (lf 1810649)) (node (lf 3506473) (lf 137454926741542) (lf 3506473) (lf 3506473))) (node (node (lf 3154436111) (lf 8855419042361449857082) (lf 3154436111) (lf 3154436111)) (node (lf 52232104501263) (lf 882783601417551886) (lf 52232104501263) (lf 52232104501263)) (node (lf 131407143362735) (lf 127552879132686) (lf 131407143362735) (lf 131407143362735)) (node (lf 3457393) (lf 1071984267951407174) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9961448981879765196810) (lf 9371765728147973521432) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 9076653869361651925142) (lf 1157507577135939598) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65427317907527) (lf 134153975693428) (lf 65427317907527) (lf 65427317907527)) (node (lf 113643749955257345633878072) (lf 7305712378589747757082) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50029859659787) (lf 8043555122140730982430) (lf 50029859659787) (lf 50029859659787)) (node (lf 8523341883) (lf 1157533967026012198) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 8560090967907697573900) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 1071984265669705764) (lf 3514795) (lf 3514795))) (node (node (lf 30239724216359) (lf 9371765739143089799212) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503909063) (lf 130855977885778) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 90169483231246) (lf 15638241445) (lf 15638241445)) (node (lf 3408193) (lf 1098989371699134514) (lf 3408193) (lf 3408193))) (node (node (lf 7583703057) (lf 9372062994310682837068) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491791) (lf 945838394247364630) (lf 131406606491791) (lf 131406606491791)) (node (lf 1153054011328954544) (lf 84672461881366) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3506553) (lf 1108013065238921320) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 4630618117) (lf 3391869) (lf 2048202) (lf 4630618117)) (node (lf 11879686313) (lf 9372062998708729348180) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 747682209665957914) (lf 5436465229) (lf 5436465229)) (node (lf 16846348531) (lf 7305649325995941199894) (lf 16846348531) (lf 16846348531))) (node (node (lf 13892722831) (lf 8855401009271242670104) (lf 13892722831) (lf 13892722831)) (node (lf 3825655833) (lf 1157516373229092878) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 130855977680978) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812229816) (lf 7305793443383040573466) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10404369013426366930954) (lf 8043564129339985739806) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341855) (lf 11141390374) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 7305793435686459179020) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 134151425392676) (lf 3244303) (lf 3244303))) (node (node (lf 12282355879) (lf 7379517380278345973806) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 137453047652434) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 7231871352502177021966) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 9076743938051301589042) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11342651529) (lf 6862891436130552741904) (lf 134155988795496) (lf 11342651529)) (node (lf 133053390700723) (lf 141296774742030) (lf 133053390700723) (lf 133053390700723)) (node (lf 1728595) (lf 1044925282631090212) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 97866601611286) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295474329) (lf 9371657643955939688476) (lf 14295474329) (lf 14295474329)) (node (lf 16711622825) (lf 137449759162382) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 137455329149044) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025498824769596) (lf 134150754304026) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12684861581) (lf 8043618172535514284062) (lf 12684861581) (lf 12684861581)) (node (lf 96718788214909369626001440) (lf 141303217537074) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 8560235083095773691916) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 107763280150566) (lf 3490073) (lf 3490073))) (node (node (lf 6789194545579406164104) (lf 9372026949020989390894) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7969930299079227113608) (lf 2105594) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621361844068098120) (lf 1071954577378918414) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3162451) (lf 1044946177378549828) (lf 3162451) (lf 3162451)))) (node (node (node (lf 15944059559941) (lf 7895990169053459496976) (lf 137455329984628) (lf 15944059559941)) (node (lf 12685058213) (lf 15973228680) (lf 12685058213) (lf 12685058213)) (node (lf 64327135158341) (lf 111062620897330) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 13557219350) (lf 2023543) (lf 2023543))) (node (node (lf 1252047979033116695) (lf 9371765730346996776988) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1126004373065261234) (lf 1157560354231730198) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711885001) (lf 5682272791614206427148) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099733975230) (lf 9076599815166644076580) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843104918) (lf 9298140884738121613342) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445588753034933305504) (lf 1157552660871446598) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 6567716508253387145230) (lf 778321) (lf 778321)) (node (lf 3309861) (lf 115459861659686) (lf 3309861) (lf 3309861))) (node (node (lf 3020201997) (lf 8855401025763917086774) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082829) (lf 1044912088491556876) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063144) (lf 945866981952339982) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473761) (lf 137454926987332) (lf 3473761) (lf 3473761)))) (node (node (node (lf 918828892453732493) (lf 7895909108658213191704) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802102669491) (lf 891801246301208588) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832804037) (lf 111063963074630) (lf 14832804037) (lf 14832804037)) (node (lf 135805189939383) (lf 9076897045045469675542) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14563877015) (lf 9298140883638609985564) (lf 14563877015) (lf 14563877015)) (node (lf 12685107357) (lf 1107974029354909722) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356763) (lf 909817294077853708) (lf 138003676356763) (lf 138003676356763)) (node (lf 3227907) (lf 1126008769500200996) (lf 3227907) (lf 3227907))) (node (node (lf 1315079681447624741) (lf 9371783751342576058408) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179225630408775) (lf 2105546) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105561) (lf 84671925010446) (lf 2105561) (lf 2105561)) (node (lf 3195187) (lf 7748515314347014651954) (lf 3195187) (lf 3195187))) (node (node (lf 855780697969049742) (lf 9372062984415078187066) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300559) (lf 9530572814) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144046262788145326) (lf 134149948997646) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3342709) (lf 16778838086) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1237129) (lf 3506557) (lf 127557442535506) (lf 1237129)) (node (lf 16174686353) (lf 9372026973210245202010) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 1044919785072951322) (lf 7583965257) (lf 7583965257)) (node (lf 16846315699) (lf 9002749780780306956310) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175854093) (lf 6641539521041959993372) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639541) (lf 891801246435426318) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631447) (lf 130857454076008) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578857179) (lf 9076680874462378754074) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 119857371906203) (lf 7379517371482252951582) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325179) (lf 1107976778603741222) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 107761535320076) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 1108016361223667748) (lf 3408145) (lf 3408145))) (node (node (lf 57727112241189) (lf 9150404811357684154414) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 141303217979496) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 8560036925811680657422) (lf 16577847527) (lf 16577847527)) (node (lf 3342661) (lf 15973367858) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110511187435657) (lf 6420178585559972954128) (lf 1108016365787070568) (lf 110511187435657)) (node (lf 64324987412517) (lf 91270270746662) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823505580115) (lf 801732002264268838) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905641205941) (lf 7748515298953851863062) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14228357272) (lf 7379472334386467536924) (lf 14228357272) (lf 14228357272)) (node (lf 4094124059) (lf 1157522970835828758) (lf 4094124059) (lf 4094124059)) (node (lf 8120901717) (lf 6051171644292049518604) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609204125884) (lf 7305658340891777351716) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 17044242358287) (lf 9371783745845017919518) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564833) (lf 891820489163980868) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 127552744914956) (lf 14967070935) (lf 14967070935)) (node (lf 3277083) (lf 8560181054193896308774) (lf 3277083) (lf 3277083))) (node (node (lf 8560118009301034107016) (lf 9371864822732938641460) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 17249026286) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 7748515294555805351950) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293523) (lf 1107996572161851460) (lf 3293523) (lf 3293523)))) (node (node (node (lf 42334217707533) (lf 9150404794865009737744) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772796951) (lf 135250735857782) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771155) (lf 130853830197298) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826975031351) (lf 137452510691350) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12282175639) (lf 7896044218846057807900) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998078618) (lf 801725399423000602) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398278171) (lf 909809597496344588) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056895) (lf 107763145932836) (lf 1056895) (lf 1056895))) (node (node (lf 270367) (lf 6715398561528040243240) (lf 270367) (lf 270367)) (node (lf 1459212463857270853) (lf 130855172579398) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 729121) (lf 8559964868217642598414) (lf 729121) (lf 729121)) (node (lf 3227943) (lf 9076843010646034153510) (lf 3227943) (lf 3227943))) (node (node (lf 103365905588388) (lf 9150666024534118629430) (lf 103365905588388) (lf 103365905588388)) (node (lf 114912724033677) (lf 1107962483274858508) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052578913616040) (lf 1107996568537972750) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178857) (lf 130855441317958) (lf 3178857) (lf 3178857)))) (node (node (node (lf 25840603766799) (lf 7895918115857467949080) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968418983) (lf 17248124940) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587159) (lf 1098987169857306694) (lf 48934106587159) (lf 48934106587159)) (node (lf 9150697582724241866934) (lf 1071946881602715674) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7969822190145161576584) (lf 6715371534432717832222) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091061) (lf 891802896977936420) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 7231871351402665394188) (lf 138003407790235) (lf 138003407790235)) (node (lf 3318163) (lf 130855441039396) (lf 3318163) (lf 3318163))) (node (node (lf 99517413531813) (lf 8855401018067335692328) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486189767) (lf 141303620386932) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445732885817342951584) (lf 6125057700878335901710) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326259) (lf 9076680887656518287410) (lf 3326259) (lf 3326259))) (node (node (lf 3288719401) (lf 9371909869724328706120) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717255) (lf 137448484044814) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200477232) (lf 1108016359747272718) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 3309943) (lf 1126034060549718086) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1368207) (lf 3408255) (lf 15973630034) (lf 1368207)) (node (lf 168228903354419) (lf 88520082333708) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448521) (lf 1107970179856252954) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 909818394260586518) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035389090458612408332) (lf 7526983236581629083676) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416639157) (lf 1157552657113350158) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1949832) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144052860663513274) (lf 9002902905366661087258) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1286173) (lf 8855256897381701435422) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 891810593559330866) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 1126008767889588236) (lf 16980353229) (lf 16980353229)) (node (lf 3522833) (lf 1126035157779660836) (lf 3522833) (lf 3522833))) (node (node (lf 101716168335525) (lf 8855337970971087274030) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 141304023285864) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 9076545759876487626766) (lf 16577781927) (lf 16577781927)) (node (lf 3260743) (lf 1099009162908434482) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006739467) (lf 7600770206279531741200) (lf 1126035162343063656) (lf 1006739467)) (node (lf 12416622771) (lf 108862456791110) (lf 12416622771) (lf 12416622771)) (node (lf 1089990970954121427) (lf 1044926382142717990) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664330421) (lf 9076680872263355498518) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1237015) (lf 6862972507520915324956) (lf 1237015) (lf 1237015)) (node (lf 11584834534455804051482) (lf 1157540563022135318) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8120901657) (lf 7305550241306580729868) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889967) (lf 1071947981785448484) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 52231030431771) (lf 9371864810638310735902) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548449) (lf 945863684692525124) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 15973056524) (lf 14967038159) (lf 14967038159)) (node (lf 3440925) (lf 9076689888258703278118) (lf 3440925) (lf 3440925))) (node (node (lf 3959791627) (lf 8855274924974350483510) (lf 3959791627) (lf 3959791627)) (node (lf 13826097355) (lf 675616919046504460) (lf 13826097355) (lf 13826097355)) (node (lf 132506789388489) (lf 9002893891570336563214) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424599) (lf 127556503011396) (lf 3424599) (lf 3424599)))) (node (node (node (lf 95118293082253) (lf 7600959357463881646096) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307680279) (lf 1157503178955145228) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832804051) (lf 891820487486259268) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672215) (lf 127553416003606) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14429708439) (lf 9297996768450533867548) (lf 14429708439) (lf 14429708439)) (node (lf 8389107771) (lf 891801247240732698) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 9076473701182937939980) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105599) (lf 1126007669988556836) (lf 2105599) (lf 2105599))) (node (node (lf 1319071) (lf 9150368779262130241576) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 1157560357452955718) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827025) (lf 9076473702282449567758) (lf 1827025) (lf 1827025)) (node (lf 3408169) (lf 16778575910) (lf 3408169) (lf 3408169))) (node (node (lf 846773498580074636) (lf 8043681238323460374586) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989720716) (lf 738668413341433870) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132507191861423) (lf 1071972169565224974) (lf 132507191861423) (lf 132507191861423)) (node (lf 3285391) (lf 1071972173323321414) (lf 3285391) (lf 3285391)))) (node (node (node (lf 43432789794827) (lf 7896026202248525037592) (lf 43432789794827) (lf 43432789794827)) (node (lf 135801968320663) (lf 1098966829160628236) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 127556905926760) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 91269800181786) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50029859676187) (lf 6862963501421172195358) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 1157522971909570598) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 7305712370893166362636) (lf 6241869909) (lf 6241869909)) (node (lf 3424517) (lf 8560235096289913225252) (lf 3424517) (lf 3424517))) (node (node (lf 125356406538405) (lf 9372080988917983051816) (lf 125356406538405) (lf 125356406538405)) (node (lf 15503794375) (lf 1157552661676752978) (lf 15503794375) (lf 15503794375)) (node (lf 16242229476) (lf 909817294212071438) (lf 16242229476) (lf 16242229476)) (node (lf 3391803) (lf 1044946176170590258) (lf 3391803) (lf 3391803))) (node (node (lf 7583703085) (lf 9371900864724097204300) (lf 7583703085) (lf 7583703085)) (node (lf 131405532717199) (lf 801723206171246614) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192074417) (lf 7231817313704694988822) (lf 132507192074417) (lf 132507192074417)) (node (lf 3424633) (lf 15570911336) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1630375) (lf 6715299469142098378768) (lf 1108016364310675538) (lf 1630375)) (node (lf 102266796671155) (lf 16778535041) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948557) (lf 882795696045457444) (lf 16174948557) (lf 16174948557)) (node (lf 1675405039931916340) (lf 7231925400095752077334) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7674638256168252850316) (lf 8043492070646436053020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 1098966829294845966) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 134156391612532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 9076743924857162055706) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239958042) (lf 7527109338470707314718) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516153) (lf 1044932980890206258) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 130855440842764) (lf 8523604059) (lf 8523604059)) (node (lf 3326231) (lf 97867675353126) (lf 3326231) (lf 3326231))) (node (node (lf 101716168319113) (lf 9150548926545760272430) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502109321) (lf 17248977012) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 909824990793580558) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391821) (lf 1071965576119238724) (lf 3391821) (lf 3391821)))) (node (node (node (lf 122891) (lf 6715389541134645952528) (lf 135256305746036) (lf 122891)) (node (lf 16443154611) (lf 141301338144850) (lf 16443154611) (lf 16443154611)) (node (lf 133055538446547) (lf 1107976776926019622) (lf 133055538446547) (lf 133055538446547)) (node (lf 9298276040563618382004) (lf 1071965573032230934) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 47832447049751) (lf 8043591149838238384156) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001528610995) (lf 130852689461270) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384921) (lf 78074720927756) (lf 14564384921) (lf 14564384921)) (node (lf 140204578824383) (lf 7231925407792333471780) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 86441664369572614550798350) (lf 8855401012569777553438) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105529) (lf 17248583748) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 1108016359613054988) (lf 14966972575) (lf 14966972575)) (node (lf 3408159) (lf 130855441055782) (lf 3408159) (lf 3408159))) (node (node (lf 385035) (lf 9150485880549023481910) (lf 385035) (lf 385035)) (node (lf 44535388872717) (lf 882782501905924108) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 108861181181966) (lf 136905372803241) (lf 136905372803241)) (node (lf 3318163) (lf 15973515332) (lf 3318163) (lf 3318163)))) (node (node (node (lf 94568470151309) (lf 9372080975723843518480) (lf 94568470151309) (lf 94568470151309)) (node (lf 65424633159703) (lf 738678858970333196) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 13154451524) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805995245751) (lf 135249997512726) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10330573028833030774806) (lf 9371864809538799108124) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389107757) (lf 1157552657918656538) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 84671790792716) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 108862657576996) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 8855256902879259574312) (lf 1351717) (lf 1351717)) (node (lf 125358017413317) (lf 127556906131560) (lf 125358017413317) (lf 125358017413317)) (node (lf 1810641) (lf 7231817309306648477710) (lf 1810641) (lf 1810641)) (node (lf 3244331) (lf 1126034058402234406) (lf 3244331) (lf 3244331))) (node (node (lf 11142112670088899641358) (lf 9150566947541339553850) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12322848423588720590862) (lf 891790800672309262) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140203773255855) (lf 1071984264193310734) (lf 140203773255855) (lf 140203773255855)) (node (lf 3482023) (lf 1126027463479853126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9961593097067841052682) (lf 8043618169236979400728) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 9076626847213796245654) (lf 725164211931660302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 135253487321206) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554793) (lf 7748434236359582302234) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50031738740763) (lf 6715398556030482104350) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309023) (lf 141300801519654) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 97865930522636) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 9003056033251550101540) (lf 3547567) (lf 3547567))) (node (node (lf 161631296618535) (lf 7527172396562072010796) (lf 161631296618535) (lf 161631296618535)) (node (lf 1035945575865450695) (lf 141303217799250) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16443547845) (lf 1071946880797409294) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 1107996570953891890) (lf 3440961) (lf 3440961))) (node (node (lf 11879702701) (lf 9372081008709192351820) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 1044917586049695766) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 1071941383776059414) (lf 16577896691) (lf 16577896691)) (node (lf 3539321) (lf 137454524383336) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p28715 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17b604b8711072f1be439180e283f71b5c36d89d30dba274436c89d50d9a29140fd85ed0fb61be43fb8a1d072e271430a84af0cf90e5e36b86db13a6291450e8b8b072e0e8436e89d103f617b43ed86f90eb22cfc5a683810882273425484b710fa00cc4b18193001245161b4914386a6450682e8790943b0a4c14a8963006621f24e6ca450dae1b744e881fb0bda1f6c37c87f70e46287436d89d30db22754366867d0cf6185c4e689ab01c244d22f6c6d70dba274436685ec83f707ec0fe8963006221424e6c0b70c8e1b5c2b3855917160e5c5a684a108fe273289fc1fd082617ca89ec2db0d4d44ee17085070cfa1a9c89cc7f5226f20244035135815221f283cd0790b8d44ce30a84af09fe19f4898c44921f61fd2897c78f0e9205b2896c7470f1b1efc3c647298dfe1ca2895c507024144a653781c715e544863069120a24f183c1618226a0bf1604302905ea24b10c43d6c0030f5a1f5c37451238b1e1782890c6d90dae1a54276808a8eab1d5459ccb3906d1443615a88b384b241ea456c8ad05ae0b4c45948ad915a0b7c46b50f5883a44320d5c1ad0356081c87a4cef83ba33ba88fc3310ab2052288ec57b06c5446e23480b0a233160c0bb51178afa05da88ac3570165444e3078222a22318042bb510f83fe074a886c357074d44263c983689263105c2989109126215bc1d884c106c5442e2ac855b068d17f636e85fca21314242858362a20f0ec41ff509d8efa0c9a4c9c16f039d24c620b909d0add240e498807300e2240a498c93100de264a879d0f3064d44160b781aea13b0e341ff4671a13a19a2336c66d0aea19c2881c60b0449440637f87cca1ff1be43fb50fd82b2146402e812aa1f720243d947c98dfa1f242a848138aa21f0438088130d6943e62aa83fea1ef0dc401050f58b0205e2879c77b21e3205440950ef876213c238cc8030e3143b64048770a1d704243d5872d8fd61cb2874c01f074d439e2bd8360a1cb11a412550e38c1e089a2e1c5c30d1543860ad90c70ace0d1a86fc12104661cdc3fc8772a1bb181c2bb50db82de0bac12550d98b1a15da0a1c1570285435e28b86aea1ab0c2416250d38482065c0bb50cf815a433c05950d184760892867c4c5218d433611d80aca1970fbc1dd50c98c1e15da077c15b099203ba863c15b01dd43160ab830d028542762cb859500411d3684e874ca187020c860d0bb0f2942fe17090b6a17b163c2bb50bb8fd61c1a85cc6b70b1e19ca35ac6cf0d6942de3688507064e04843be90b590121cd2859c6d50be20c9c3ee87df0f0142c622d843ca15f182421f50ad871e0dfa855c5810aed42a63058576a14f09240bc471b8ea21b963eb871a811705ec36e86d706860cc45cd86e50bc2178c04581e6a1332d041b347998f7e1e62373c6e700051bce3aa84310de61ec2848d0630e592c6605780e509412a9600681ac8dcb2d9c8488b9b0b0e16442c78b190db21b5c3078695099a05ec36e85670ab20d0c19884e9093242645528ba308ee429421883d90f52179c37281e70e9a1e4c0c1817f06d2097c504909b802a2ae2504c6dd0db62822552c6dd0dae07642f383d907ee42940ee8aa4a1331b6436b8b190c1e1a542748b7aa1232e6c2c88b4c8ddf000c376c6ef0dd942163798754a0fb1d541b58b398de61e6a58ccb9b02f61b7436d86d90dae15842ac8b390c0e163c34a869720fa1784334866b099a0aac27883d908da09341f78b190436420c3b38b45163b1b943c9836a96332c748518b1896731b6436b833906622ce42b990848e0b200c3824b3986622e6c36e86d90dae0ce459c9090a0f741ec0c14b3986621b6436b8339167242625d8c17f16831e643df875296730f6484d817b06620cfc13d8b9b0dba1b6c26690a709d20fbc1d88b4d16722e145d886e50f260d9c1c08b41172a161c2e24b4187020e1c1af8b4097631b6c36c87a9085e11041b18b41088e2ec4300863a96731b7436d86d90dae096c85486e50ece086c15586970aea178c0ec81830ea61bbc3cc836b06ce11dc1c085c516ee0e1c1af8b38a1531b7436d874d0f2606041b58367031611dc1c089cf0b9e2dda853c3310db21b5c2b085590672429c27849cf8dba1b6c2d185a5139d28262d185a51411426e36c86d706720cc484d8b1d214f1834842509b96562e6c854909b084e15842ac84cd214e13c2854c6dd0db21b5c19c8331212342442f050a787b20fbc58c90a588ee428e1b590a18862427e3c9909d90061ea284dc6d90dae0ce41989099858a1a623c4c3550dc31e2437086df8dbe000a84bc00902d91d263798748a12b0f2c1b15093a0ba1e9a829c00320a605b2848c5752109423e23b9082a11b003c0d6508b8f7e1eba844c04f14dd421e3eb87aca10b0b1434b50838862086c840c7af0f7e1db283fc18f030141f636d86d7067e0cc4334866b092a09e283dc74d0dca1d9c10d50798ae21b7436d856b0ace162c1d385cea0ef413c3b35075842e1d9c372874d030141ce12c8ac6a0e3096c10d506f8eca41b64008742a0d708bc10c506988b602ca833c6db0db2117431d50658fae1daa831c7eb0dcd418622d83629353193c4d4505f8db61b6411e863ca0bb20043c4505b856a086a82cc23f0c79415e0b590558006414e3a188010dbd414640187928ebf1fac3af504f90061d32826c5970cd5) (q (ReplayFast.packedGroup 6 0x1b74509856b0ace0d141a18025014225dc00c8085010e16841d385e70b9a2e3a1a5c6d90dae15ac1a283430672028c0eb885f211226120d5c63f0c26173c36d86d70ad6159c1a1833f06720cc40d580af016618e4124823f126e43840d3801d01a2033c1d381f7139a19144f9834b140d06ae31f86db0dae159c2ac833f0662117431280ad0c7206ac009800f09361dc42b885730cd224dc14082228ee31b6c36c863d0ce3181449b41ab8c721b7436d86d90ad6159c1a1833f06720cc4870801d01a2033c1d381f7035615e43b941ab8ace15ac1d386130db61b5c19f81ab12da19162b3856b074e0a242f986dd0dae1b344f8896b11ba27bc2d084a9227518e61a1833f06720cc4008801b21c1189622e863f0c261b6c36b85670ab20d0c19f8331049218e411f80a90c4a24dc4b1801f0036005c24d867104fa07dc3228771035d19162b3856b074e1b7436d86d70d9a1734428897d051217cc4b588dd0c8a22024bec6dd0db6159c2b583a70b9a1b5c4b6c5f313e5258e36e86db0ad6159c1a1833f034e258c83c83ae92c70cfc1a181a70dba1b6c36b85cd10a2258c4f989750b46290a4b1c33f0686069c42886dd0db6173436b86cd12c625ac46e8881052619162d0864492c7167c52148518dba1b6c2e686d7142225cc4f885a514851e76595907316211c3e2b5856706860cfc01280610e1e00ac87481a68e1f15e436e86db0db227342e280ab0e1d1dc636e86db0ad6159c1a1833f034e0e9c2c685c48c7f11a44b140258ad60d141a1833f004a1e740d342318c2e0b6c118867d0ee220243fa45cf8b9e1b6c36b89fd0db227fc19f833910a218fc125897d173d18fe4b6818b0c7e1b7436d86d70ace15642bc85c70aea162c2c49067169a12645d18b7b08ee27e24b6c5cf15e618fc36b86db13fa1b644ff898113ee18545cf839712c627341148b3f070200244b683509303173c579863f0dae1b6c4fe86d913fe11044d78b3f001226041148617173e15e431e8601174d26be42885cf0db61b5c4fe86d913fe27044d7861708d22e7a4e0c33f067243924d5c3a106bd26061aa896da25a05aa428c8df008618fc36d86d910a22e7c2bc860520b124de591833f066200440078b0904f22af412c81f68e2f1bfc38b48df8686173c36b833903ae44a44c04859801e09e231fc5cf0c7e173c36b86db13fa1b744fd8343067e26045c5859f0b4227a44b681af0062018c89445cf8dae1b6c4fe86dd13f6173c4b685a110b205d42be8b8a90b31b6c36b89fd0dba27ec2e7896d0b422e2c36d885902e21b742e785c70b0e2e6a42cc6db0dae27f436e89fb0b9e25b42d086d913fe26bc0bb86170b0215f45c847738b8a1c3e2ba863c8b9f173c36b86db13fa1b644ff870f0c2e18544d789f702de02ac032470f8b9e010c0af86db0dae27f436c89ff0e1e21643b988df00ca141c170816f135e0a3c441c15121bd1dce2e7805713551c3e3878249173d1c3e36e86d713f6104c0fe81550b9e010c0af86db13fa1b644ff86cd135e0b6c14789c1110608cc3b887730dea1be4387877d0e6e024c19389372256237a49bc0690db61b6436b83450246029c88f8397126e04d457249c18db61b5c4fe84b7051e1b644ff82db0dba27ec20981fd02aa173c021815f0d9a15641a2833104661dc437a870f0e421df404980df064e01a405b8139029624da2e7c3430672074c2e789ab973e231e2c090a68b9f1b5c36d89fd0dba27ec4d5859f13d216844b689c110b21b644ff86170c2a26bc4fb816f1302173c46349c18ad60d141a18031014526ae36d86d713fa1b644ff89ab135e27144e889c111be2e7c055861513ed27465c5857d06860ce40e98174938b1b5c4d58249135d270636b89ab135e2e2c2b58345068605bc0d189810146173c42c49ab971615f436d86d713fa1b644ff86dd067e0cc41148617173e417c31e8b230aea17fc2e38ba303322c2413d825b03ed25f630b89ae918f02ac46f48518db61b5c4fe86d913fe185c30a89af13ee02ac05488df1106054428382e1024212dc14a80e30fbb1cd440487208fb71bec3ee479d802e0282322c4b7227518fe1a18339039d173e08b81c50096019c53745cd8b9e15c42e645f3947228d41c38a42881f1f7c3ce43978c8a15cc31f41fb86860cfc55241f78dba1b6c36b86cd13a2274c0fd89c1081e12cc2cf88c710fa054c14a885112fa07dc2f983970fb5214636b86dd13a21b6c4e981fb1382167c36c89d506860ce4428861713562e2c0e786dd0db605c40b785ce90a321445cf48c790a2271436b86db13a61b644ea8b9f0c2e451a428c9c50dae1b744e886db13a607ec4e0859f081e1b644ea86cd0c2628742bc85c50aea18f4428897d03ee0b7c2f987d90dea201c35385070156231a428ca1d0af21b6c36c86dd03f617142ba863d0b9e184c4e286d706860ce40b781d7226a010c36b86dd13a21b6c4e981fb1382167c259840f0d9a0a5433e87f70df245240a98711118e015c42881fd012d452636b86dd13a21b6c4e981fb1382167c25986d913aa1b3489d5147815226aa4e2c6d90dae275436d89d3138a18540fd8a1d139a2e7a50ec6d70dba27440fd89c10db6274c2cf8b8a939b1b7436d86d90af218ec2ba85c486970d2c59f49638afe0d8a0fdca450dae1b744e886db13a607ec2d0802b12c5) (ReplayFast.packedGroup 6 0x25cc4c1808f8b3a2202017c77d0e7e1c8436c86d70dba284c170815100461b6c50886cd0ad60d141a1828f0e4622241d78545095212cc50589f10eb60334069894b03ee0bfc193814100d2027c42e808f005d1d6e1a1833f06720cc401490e0811f1b7436b8567067e0c840fc808f12e60504019894b019a431a017c6d70dba1b6c50883af096627c42548a0b0e421c8c444828f0efa1b6450982e102a2008c3668a5b019a034c4a581f705fe0c9c0fc89730066288a016c02d005e04ea09ec7c30e7e1b6436b86dd1426141c0a880230db62844366856b068a0d0c32681f70196252c2938551027a01a4048809f10b90ebe36b86db0dba284414786d91426185c36687f50cfa1c8439183af11111c9e505864d03ed0ebe39386d90dae1b7450986db1422185c11480230ad615841d78ac3072e00943acc46907ad0ebe2ce86d70db61b745088229022e008c2b5834506860cfc07280a310ba013446f83af0276006c0d643af8ad6159c88a83ae8e4f008c52d80e514451c8e1478151096e037a2f6c7df0eb5152e0a9877089ff1b6436b86dd1426141c27f88eb01562812281c7f90e450dee3bf832686e315ec2e2432383ce269a16fc6dd0dae1b6c2ac834506860cfc198801d0032007c0a581ad034e252c2c5857d06f617145058371017628040388a7c832307e436b86db0dba284414a84b702a61b342b585670e461d643fb80e1016e08c41d6859d032219ec0bd864712f908c636e86d70ab20d14198837100322804513814b00e2252a011c6d70db61b74508802311120a5425b80430db2284c19c823106460b8416f88eb1306048c87e80570b9e217420685dc84631b5c36d86dd1422008c4448295096e010c36c8a130462152c283850311d6173c02e8059130621740fa85dd82a617b21e0c7230ff21c42118c6d70db61b74508802311120a5425b86cd0782177400c800d002e26042ce82310cf619f4323861312fa1dd2118c6d70db61b74508802311120a5425b815300861b6450986cd0ace15641a2833f06621fd43fe86f50dfa1cd439388ed01be23ac0918147129602ec05c8a0b03ee126c13c8427042244cc1188985940a02ac4d849818ad6159c1a1833f035a0eb4428497d8dba1b5c2b38559067e0cc42508281141602f40fb45dd8bba2d9a2f9c56b0ac20094833857f07a1177636b86dd0ab20f0419883450296252c36d8a110046222414a84b702a61b6450985dd141602ec06f87750e42184c37a897c8bbb1b5c36e855906620d140a5894b0db628440118889052a12dc366856706f6126c25084270c8e1774309845d0cf244c450245dd8ab2159c36b86dd0046222419883450296252c1bd84a10c8e126c30486db14220a5425b815300861b6450986cd0bba10f407189630e42185c2f9437b8dba1b5c2b5834506860dec0098a01014221740388a268eeb1b5c36d86dd1422008c4448295096e054c02186d914262b0c06f86150c2e1c8450285f393621bd4055873511da23aa2eec6d70dba156419883450296252c36c8a130db628442b3849b086613ac502861515ca2a840978ac287831b5c36d86dd1422008c4448295096e054c02186d914261b342b585670ab20d141a1833f016e006c0078015003a037c05087210e46217437a86f90e6a1e7c3bf87c511da23ac091911f12961dd42a885210a56149c5078a0114160ffc20183b101b2173c0fb83c105fe0d2419383a703e227c442889a70be6069c2ee857d0b891dd636b86dd0ad60d0c1a280a110ba159c2ac84090822103450089f10b9e0ffc1e583a680471b5c36e86db1422008c00780cf01a207dc3368a0b0c9a294209cc6d90dae1b7450986db1422185430b8a05015226c2064c8150ee9008e1a1833f06720cc487080430dba1b5c36c8a130db6284401380290192008c00689730b9a04ec4a5885d0526286c55c8a9703f204e409790bf15be048c475497d8d9a201c353497796a62b0c36e86d70ace15645c0849b12db11e45054963852a19e407187fd129b1f2c3934937802e07a2476c2e10241237630b913c88171bf40a9872701c504ee36e86d70276167c205413b8dba1b5c09d89f091030d0c19f910490bf1fa43e047bd8ad60d141a18087013d1bee37d87128193159c2ac8345067e0cc406490c7001a052a37fc6ff0f791fa640a873c8ee706a400881ae8ee3038c3ee81208e1f1d9c338c8030fd119163d6842c8c731ba40014625969a2dec23b8ba2881716944b941ab8b0205da012c025148904ee2d0896a814b1b6c36c80a7014a0e5a012c0110026003c01285710ae624dc36d86d90dae159c2ac833f066208fc111839705021174042c49b0cd1009601286710db61b6431e80ab0c75009631f86130b9e1b7436d86d90dae06ac5098a1511da102c0a88505010a004c007800d004a25dc14985a10c4a1b6436b855906620d140a5894d0db62854366856b0ace0e9454b8b3b168e2ae44fa813b070a154433e90ff0f89189601280850dba1b6c2e68029015a08fc49b4025810a0d2c00886d90dae06ac47686dd0c7e173c36d8343067e06a4012802b0af21714387885f0b0e0134539434b84921604056802702ed02160d5863f0dba1b6c36c856b0ace0d0c19f808504921604867863d02ee007400d8575035a0e9c2e240858b9e0214030834a810b1b6436b86db142a))) (q (q (ReplayFast.packedGroup 6 0x236407f88a68147028c49780f713c5047e1ab83d681a72bac15a8b2c814b008c36d86d713ce16844b340a381f203d44a440918b221782016c17d160900965828b9504b62c82011c02500261b5c36d86dd142200b44758091004602944448153004a1b3425b89630c8e159c2ac833f06620044007828109421c9a011c0250122008c1a286d70dba15ac2ac834306620034008800f013e2a840a5885d129601bc191402581a6009401185610db21b6c2b580a30eb20e5a051c6d70dba00b447580a5023e1b5c36e88890ad60d0c1a280230146217416f801d0462214208fc6dd0dae008c2b0802d11d602ac50284ff0db628440528889052a12dc01280910d9a15ac2b383d7069215fc22583610f660eb437a859d0fea19f2069c0911499009604880251499024636b86dd005a23ac36c8a130db6284430a8617130900b636c86d70dba284c17085070db6284408f8a05005a024444484b701a5024601686d90dae1b7450982e10a0e05443668214805b024401680b70dba1b5c2b08559068a0cc40788147129603d407b89e5141e13d427886930242222409c85f316dd047e048802d016e1b6436b86dd14260b8428386db14221b342b08559068a0cc430a84af023e03c40a3894b01ee283c27884270d46202c37c813c823f1b5c36d86dd14221b64509861505c2141c0a886cd0321034e0a8829501c61f7408f40918dae1b6c36e8a110512281425786d91426185404880d301e20b842838151022e1b3408f80af0e6a009c01486f512e604ec3fa82930cf90a2604880d30dba1b5c1448a0f09d603c401686d914260b8428381510d9a159c2b0828f08d6184c0c8428f816e1b7436b85670ab20d14198800d0026052c24d894b141602ec444813908d225da048c6dd0dae034c0168289141e13ac14786dd0dae02441928a0481231b5c36d86dd14220d0c1988339067e00b405b90e111120a5425b815101221bd439080e2864b1b5c36e856b06860d1401180a310ba00b405b8567144608c402690f511bd0a3e36b86dd06860cc419c833f016e4384444856b068a008c051885d0ace156442882df147e126c4b68a38851313342ac802d016e0cc41a280d3022e043c0a580890775037e19f833104f2165c13e40d38dba1b5c0698a0f0dae1b741988559005a02dc1a281471296148407b86d914260b842838151023e1ccc38087b909a5034e36c86d70dba284c170850702a21b3406980df1112085609c8191823e1cec37e880f0d4d037e06986d70dba0cc42ac802d016e0d140a3894b0db2284c36d8a110ace158405d80b9141607dc0c880df140a10cc279849d0cbe1a5a06fc295096e0b8428381510db61b64366833f0662110430a8ae5023e0e5c11f873501be09f20c8c02d0dae1b741988559016e0d140a3894b017202ec36d8a11096e034c26686d914260b84283815105560484502861515ca047c1cb823f0e6e2b4c37c9083027b1ed422441218dae1b741988559005a02dc1a2814712961b6450986db14221b342b38561096e0a5405d80b9141607dc219849d0c8e199c32f85770242184c30b846b1362160c10e89c082430b8428386a3227219e206fc6f50c8e1fd433c40d38dae1b741988559005a02dc1a28147129604bc01180df01a6173c1db87bd10ba013452b800d1445034e36e86d70762034c50040df805a04bc05b81170ace0cfc06f8121218e04e41a58aa082431b7436b802d01e615ac1a183450046027c42e812f14ae011c00186e90dd61dac07a8117111202b405c82290476085454440df816e1b7436b8343067e0ce4198800d0032005c8708889130202ec05c897d0afa282c0fb85890cbe15da069c6d70dba0cc42ac802d016e0d140a3894b01ea27940798133025e008c2b58343067e0ce40698805100e202c38086f50df21e8c3e180df001a005c05190e1034e217444489730322214206fc6d90dae1b74509850702a2008c36d8a110d9a15ac1a28343013e295c541885d000a1024001855107be1bc425484b31671034e36b86dd0662156401680b7068a051c4a5802d0db21b5c36e8a1305c2141c36d8a110d9a0cfc19c88dd0d4e26c4309824b043a04e40fb80b9111100b636e86d70db2284c170802d0dea201c28386cd0d4903362c18360819702a401a40918dae1b7440386d914260b8428386db14221b3430a86a6811f0b84283802f82a20482016c6d70dba054436d8a110e4200b444484b7052a037a016c6d70dba00bc4d887f50db628441a1833f06720cc404790e1027202a45618a05049212bc0168293004e25ca016c33f0272008c52d834306620ce487086d70db61b7450886cd0cfa00b442e804b03ae260a047c0230dae1b742b583450686023c42e80e50145023e36b86db0dba28440668a0b09521f0c39f86d91426141c0a880230d9a023c18f828903ee032c072894b0a4e15440a080911445023e3fa86d70dba00bc4d886db1422033450584a9011e1df436c8a1305c2054401186cd06720cc4193813901ca19e432681f70196252c17d89e5043a0b14078813d1445023e36e86d7064a07e40fa897313061b5c36d86dd14221b3409c80e5011e19f2066c6d70dba00bc4d887f50efa1b6450982e102a2008c36d8a110d9a15ac1a28343019a034c4a581f705120bfc193813901ca02a40518a0510ba12bc0fc81f50cfa) (ReplayFast.packedGroup 6 0x166419883430b2207b42c5873d171d008e0118597005a006c2d1402d804615642b38597093206142b585930b1a2e3c2b3802d00220eb206fc07300f620e2018c24d20f5008e01280310b1e022c0348331068607b401180df0b121c8c3898b8f03531b6c21540318046009403485670ab20d0c19f8331093209ec01881ed011604ee0fb8bac8063008c01280690aea1b6436b86cd0c2a1a5c2128023004a01a41a1833103ce161c19f827b0ace156424c813b0352193c0d6871306620cfc13d80690dba1b6c1a285590e72052c4e389c90ee2167c01889ba8c9f0cc419f827b005a192c39187388c971b7436d870c8c2b15d436c86d706720cc416382c509de1a52212cb5b0e022eca09dc5870dba1b5c0fb85e716ae2c445ca83d90275008e2b385590046163c212849b001e2922212c0250046163c045806906620d0c0f685590ad6100c2c486db0dae0d143368271029610943ad8b50884b01a436e86db068a15ac1a1899b133a267c4828071171e211c39e859f014200c44ca40238ace156424c802316ae2eb40128b1103ba0d0c198806903ce1b6c2c3865f172a0f6409d84250e4e1c4c215c6fd0ed6255c2cf895082771b7436d899d133e0dac2d08bb08047159c2ac8499004a01a41a1833103ce008c045864b03ee09342ac856b004a01a420185750ae21b6c36c89a1133e2c345bf81830ea62dac3df83bb0f5e133421584410c2a18ec5d4408b83ba2c32011c02500d2159c2ac84990b0e197c1ec808b0e4e008c12687130c4a00b40128b47160a06a4383402d8db604ec3be40238e4e161c1a18331004a01a40f381f70e2a06a43998023005906a60ee8b0481170094034865f07b2159c2ac84990aea1b6436b833f06620a040d48695224e13340458afd214a2c0a0d4c7410aea088c11d83430b0e1b7436d833f0352193c4e389c912ba16845c54771909a01bc489470188ee2e22327cb1304be2b2a325cb5108ee2dfa09dc6db0276282438040238db6008c325864f0ee100b636d86d70f3a008c016896a8f3b192c32789ec8eff1d9c401879306cd1df609d89ed0b4225a23bad09903051d6e5bf847915811d0e400874302d1037e36d86d70ace156406f46fd8dba1b6c3ad46f983061bb600186ed0ea5168e21286f916ad10962d18424804b1bf401287750b1e165c36b85750db21a5c161808b16191dd619880250b1e165436b85750db21bf434b86950db6159c2ac8339058a13b454e801501bf037c24d866c8ee328244b847418b461be65a2847b1569168e23b847f156d04ee36e813a804b00942c9874083f711e439a40258dfa168c36b85750db21a5c34a84cd004a0aac5868bad011644841618b7f164e096c841847700322d42012c6d70aea1b6434b80250586022c58440258b22161c36b85750db21a54266869705560cfc19c833104f60b1427686f903f6009439980150e731ce4556879d04ba2bda012cb21168e2e54012908f16ed168e36b85750db21bf434a8a87011613bc5484425970a11e4563413b92de28244f540238db61b5c011813b084a168c4f9473d8dba1b6c39e476b8b42168c4cc475b934a25542d289968eb315d4275843e8e83005c54e473d933e254c2d0899c8dfb1bf45d7473586d61bfe001879310061b8a37ec5930b22163c2c38b750dba1b5c55483f70bce0eec0ec86ff09d62c4c2b3855909321be40fd83bb099a1cd439e8b570dfa097c00a8ab48e7b0eec26686fd002a1b7436d873d04be2adc23b86f302fe28244f585a113d91cf65638b8508f21bcc218817f0f52282439dc80322111bf619f83310dfa1cce36e86db0e66273c4de85a1137d1cd65ca8b4716ee11dc379818304be426a37fc7350b26163c2ba833f06720cc416586fe8e6b0fdc1dd85930e6a13ac589859116b6163c26686dd0dae179c0ec8bb3165a2e2412d84770de6060a39ac5930662163c19f827b06720b1c36e86d70bce07642c380d30e6a1cf439d8b128e7b164c2c386dd0db626dc4dc85a103f6256239dc58f0b26005439cc79d04b6097c5574735960a009483d8b208e671b7436d895f12c2167c4ad47278b22161c391c56b0ace003c1d647158b26161c389c343067e4232386c9c712ba16844e444258db61b5c09d897483ef1b6c36b842503ee192c324898c83ef1b5c36d842503ee19344d14707a0fa060a380c59f12e11bfe11386fd802a0a0237cc56b0ace00341d646f58ae20d7a200c56b0ab21b3420046eb80e201cc48346e9847602ca366c56b0ab2197c2c883fe8d47240c42b4693825e199e041800320c61c1a32fc6dd0dae0d0c19885e70bc2164c0f3462182a20a44071461783ea012c2ee45f38c4218cc2bb409f8412027a212c98f1352267a074c0e901610eae212820f01410ea61d48565075517c620a91068b9f1074285856e8b671b542f845618db20a8c315868689ff0b8435241478c0e051a259c57b135512be2a9855707a912a625d8537082e15ba224c55110be05021efc6ff0e810ebe001909102050dc6301845d08790c96303869686471d540c0431d871e0dc216fc29303250a3e1e58060851314042a542318f961c52049c1fd0826024a10ac46906c106462ff8579028f16242bb413d8b6615da08ec15500e214ac049870d0e2620543ef873d0e7204fc18e811c827317fc2bb41218afe15da051c0a311d2)) (q (ReplayFast.packedGroup 6 0x17820fbc33906620c940fb82c486ef18341bb49c5a25e0d424e0c0230dba1b5c1f785e0937f00f437749bda26e1bf24ddc0230aed245e86380b090f321e405d8916937300240b449b7a10210ba4d8c6ed030126be15586989357140c071440b88160c9a4d4c38706a2269e8a083668d4b0b84283880f0d49269609582ed0161268e30790d085e30bc40e949a1898212e41bf499f95162a342b7499d8c1a13b421e499b8dfe0d9a4ccc6750ca5265e35391372139201e1268806932b096c0c0498f8c1a42c24c6c25f03012616220843a930713b440449818142018a4bec25d043525de17581ff068d25d634e86970a1a23a24b9c5930ed525c65358a69068d25be56e8adb068d25b633b85ac92d7096c10b4969883e17f24b3c20b0bf5258e114817692c3096c4abc1810316255a4afc1a302ed256e0bb8641031619d40c0865312b300b43a84957900e05da4aac0e501611fb623d87ec92a711dc1b44421a1e61aca121c1a1048606aa04fc421013d2546236842c929711b41b549498742439a497d0650c7123b682a816891d71a7434a82e90d5923a617786ac91bf0a7434348a7914e0182141c60d087509fe141832b04fd237615a907091b300345f94471870a11c41b448a785e2073a444c57b071e0d7a441c4570879220622d90e690bf0a9c343485d8c1a161c2bb48578c1a15da428c4d709c215ba40ac69b0d5a0ca4349480b9e4a07746d748098c1a10fa370c6e106a1201e1148216900b107c2fd48038586166a400c4190bf504960878159024a15ba3fcc6010fef15e42bb47c784ba1f1a3fac441085d1fb612f80c68fd7005471f47e5882a0d7a3efc1dd0fbb097c0c147d78e32031a3b8c7710fdd1f4630787ca8f9f07740c147cd899a10c23e5c57b0aed1f1e11782168f8b0e0422083608b4b194c2d281808f8708a415582208f830e1c1b447bf8cee187a3dec35f06c60e0422087bb86d21ee684f842c8f671bbc3b68216857b0af43d947b78c021a7434d86bf0d560d1a207c243032e06aa1c4c709081e0e223dac58302f11ece16083468f5f132c05847a3845205ca3d0c31302951e7e11482188f3b11dc23d8e068f270bcc3564787845e05b610b906f02d9048630081208f0b16443b5478385ca074a3c0c44708591df63e4881a8ef70e0406647798b060d8a3bbc60f058608923b8d08b08591dbe39d86e28ed718048554763847e08923adc00f18651d6630782248d63195421886b1099a1a723a1c00f1c29185e2088616823b102408e474185b2220a39ec6d312c505460a890b6851312c414446218962188227fc6d109fd170e36d85c28cfb1b4c33e467b8da619ea359c6cf0d6519e636986788d431b44350409782aa025a071c15301c503860a980e08d4f1b4435346a58da21a922f7c6d50bdd000e3bc80028e731de43b7471f8ef21c7a398c7bf0e611c763df871c8e671f7c3d0400b8ff2002a397c7f90f6d1cae40487ba8e4f20243cf472390121dda38ac7d70e5d1c0e3f587028e27200c3e8470d90021f92385c8010f9d15463e685508e131f1c2a847018f8a154237ec7c30aa11bde3e08550864f1e0c19346f18f020c9a005c6f70015000e37880028dc71b8c00146cd8dba008c36b85e0827f053c09f409582aa02520a0c14f028117c629885f0813f057404f409382aa024a365c6d5227d1b2626090f48d8f1b6486b46af853e436a04ec15d013902860ae80a082570564095414b82ae052a2fdc6dd0bf51ab636c86ae8d171b6c34546938dae1b2a344c6db0d111a1e36d86868d0b1b6c342414582ae05120a4c1570291197e36b86c88c9f1b5c363464b8db21ab21d5c15d0755185617890fc8b470c9c2a891010f09166e09181128b33003c623456b8e861d2a200c0191db10df63bd832686e70c9c3c3878486df00f43494345902a1d8a13bc3cb03ad0216335827701090cfe3c988030e550c9636c86d7064907de36c86d709de181c34a41a98c3628320c2c2ab20f5034e3bc870a814b1efc384408b88fe0daa012c91300e22132011c025030a2e9c011912106fa2bfa012c0250b2602940128593175d009601281f700462dd48908afe804b022c01280690b0e1b341be8b968117022c0d480d283ef0df45d741a9804a01a42c786cd06fa2eca069cbaf014b0df45b5408b86860cc4012806903ce0cfc323834504f602942c8808b03520dcc0fb40a58c8e0d142ce802500d2008c2b385590b361b3430a837d014a034c3ac84eb0942035c08a40a5804a01a42ce86470b361b341be83450c2a0cc41a181e70ad602943238331067e09ec36d85670ab21ce425089b90c92192a1a2c6470b3a0d0c198802500d2079c1b7865f01160d142cd436f86860cc4012806903ce10042cc859106de022c0d4459986fa008c323859d06860cc4012806903ce159c2ac85990eb215ac25045998b3a0d0c198802500d2079c2ba833f06720b2c11382810ad71c8c0d481dd162510ae33b8652884b13ac1dd437d804615d41bbc6d90dae13a434a413b8ca61e5c016c7d70fd9008e012806906860cc401185910b3216540f6802d08da022c09d8377004616542cc858b067e0cc4389828086ef009401185990b22022c0348331068607b42c58b8f068b0ddc0d4402d804616641a1858b067e00b400981ac805b009401185990b22022c1be802500d2) (ReplayFast.packedGroup 6 0x270c12f8afa81e715b41a085fb08f6221c0ae815916161f7412f87ed03e6213446180f30239221e0ab815b138e24fc05c8886956f00942bc87f90aee18142b1855b1596109c57e4ab388f6420a53bc579067a0cbc13e82810c0a4362514caff1596109c2b4855b02ae056c4cf803f145200545724a2982b2055c0ad84ef021a28a410e80ac94530cdc19782c680db01b401f8aa2933f036c00e849880db0034527406b959605740ab84cd008a0064006808d03b2005c514402582ba055c4cf802503b201ac046803b14a900964cf8025002a011601d8ab6804b2b2c57f899f076e0ef421385690ab6133424e80250b160dfc01d838f14ee29f45324025899a2b2c57f899f008a005c2b4855b1596109c24e84cd15e62c0c851803b14b229540368024808b05740ad80451566003458184310f5241448278369070200d40c5817f14c200dc5424a29802a01165598b03084e15a42ad849908621ea48278a29161e29e45628045030528a651487dd145d2ace197833d0502109c2b4855b093205740ac8a6716aa2acc57d847b04be2b62581c47708f22b124cfc3b7077a2b2c0ae8159099a0a3c4cf800d167a29f45254aff876e162457f857715d215f454fc3370682073c575499f933e29f401f8a9e933f15a42ad856d0ac600fc4cf4aff9596182c2b1855b084e181c57ecaf709e529f60008a7c95ef05640ab8337065e061a022c15d02ae05640ad804495e7299c01b8a8e906f11e412c908280d705740ab807500f201ac41b404590ce01140ea4ae98ada158c3e583d695b3213402288c28ee71dcc01a4acb95b201045748adb09de2b2a574c04109d213ac5744aeb82ba056402f4ae5808229fa56fc15d02b2018256ccad300822b6256ec58f0c1215da569c15702b22d7447e8b72959713ac5c349c5801227123b9c33d06821dca563c0e10a060dea561c2e10d4d2b063028222957b24bc10d4ab982ba056c0c5803514412ade01f8a54956b0e1c51b48218c1e0aec34b44a38476445a0eac839017220820e8c1d1066a075214bc33b06660a5c0e9817287830a5425b80e10782025224fc4a30aaa127a25dc4bb09312abe037830302812ab614a86788a8315040a546f587961bd2554c6730cd612243454aa58392072c0fb4aa187e20eda54ec59721b92a5e1fb83b6884711e421643ab888202ba04ec1990b1a00441d5809d08461722050c1990b1a00440ba83ab0392172421180a09523048c0864149863615040a44a8d888202c2544c50d0c952a1e12081728273160409c4a83870e0d4253ec447110929ce29986910c9d29be26384c3019929ae34c8a698d3a18043564a5b8bc2295e2f482050bf929461a38537019a12e41664a4d8b061de41dc835f098214c428484170599289e2978a26937b26f43534a498a220b3236bc2470dad29160ba82eb02ed290e3358673097a1a2a51fc53d0cbd26ee4dd85ac94730e1c1a94a3589d22022513c4bb06ed288e1e4838d0599287614c8a1b840e0b940fb4a15833216342e54a13833205d2508c15902b64332442c88506a9283e3d8842c941700fc0014885a12610ba42dc4792145061e163810c804b057442d8157107201ec42388850172009405b833d065e061c1404a0982b2056c0574a07843a0432442c15d02ae056c442882100e221ba4e0c611087526ee3cc87d2935f031c1b5871f0f35265e25c89778a6e0b32498c58f0d6e19a2457c2710cda1a44113464da09e41441b4864d03011b7600486dc90a312f43444841897210cc24e48298b0e1fe22a7c5490a9a153c17e89968f6f1254304843a8b870a9c2e1428585ee0a1484e46658a720c54332864e8b7716ec0268053108116ee457804f105104f62dd813c8b5f17f432585af0db31fe435646d7824e02b2366c4cb0d15188e31185768c4b13a41dc45cf8c0e42f22b7c50b0a2210f2104c06500c208240504567879a0eda011c02312ed156601187b6824b008c09244a98046214215ec02305790dde01185ce868f008c25442cf804624c2166c0230add07de0118346810b0b3419482ce80472e6c5d386cd07b215645b383770ace008c0fb89c10932281c4dd86010db21b5c5a68b230c4a2e7c1b590a30f2e13344d78084940f2e9c5b3837716f51b6e23d81a9825e097448940858db61b648329087043210b430c81a880472e9c04280232191281626683d9077528061de83d9076d27fe07b88d693fb00dc37749bb810a26ea4fdd081043127e61e584b293ef062c0bb49f58c2210fa409c52d060e204a433c89d0172219a431c8910176218a47ec4ed021d23de44588fd01f223da4f9c47f04be0c8a4f8c259042d27be302857693c3278407a88e693d70a041134085810a2d9a4f2c00906a11cfe87f8700864b111c1a94085864a021236ec353225a26e2192c9c1173502165a680230dba1b5c4f589e50ae60c9404286250ae61cfc01186dd0db21b5c5cd85e107b20dac3cb9087174e1f3434a408580461b6c36b85670ab20212040c03f01011cfe4f28b7a805f050439f90b5005d27ae2f18b9a93d313ac1dc49e787ae048c08749e586ee2e9a4f1c3cb076d275622e843a93a7096c38349d180120d524e7c18f02fd27361ec8706936f26dc10c4963849a08a411143438316258a19cc3bd06a10cc63dc836a864b008c36e86d706860cc40f481e707ee)))) (q (q (q (ReplayFast.packedGroup 6 0xa44143828d12ca26d44d685bf06f6277405184130a5a07e435686870b86278432389d70a0e12d440941f982b621fc0ac88d102ae249c0a686130c6218ac4ed89e10a0212c44de41d78192055c4938159066e15b42b183410daa1b3c3688a1f13ba028c4f085fb0bfa174436c40f581920b5415980f502b621fc0ac88d102ae249c0a683370ac60c9c84e894d226e07e44b2862113b6075c35689e10a0e13fa0fcc0c905aa0acc07a815d10a616fc0fc841313b90b560ab892702b20c1c17f80a306f626d2159c159019223440ab8927066e158c16c82e1135a17bc4f041f982b621fc0ac88d102ae249c2b4814d064e42744a6913703f2275c2e181d713b61404258837d0b4507e64a684b501c5075e309862913c2141c35340f582ba214c0fc81fd12ca16fc4ee40c982ba055c0a6815910d2032407a82d51076075c2a2854d0a9212c425584b5096e24ec49e8933128a0acc16f80a305f60c7c1b981f903fa23c41f08942863f15a40ab8291051a23c448586310b850bee2b4833d02ae207440886b50c8e1a1c30986290b810b7e2b4855b067a0cbc32b82d38d122bfc34342b382ae056417b82fd122a0dec05141d782ae032407a815d10760b54434814d02b20acc47881f905220b4c051831f12861b5420982fb05ee24541bd89450b42177414881f902ae056419b83410086012c47b80e303ae1c940af85ed05bd0bee14882fa863f05740ab883b029a15b41a085fb0ba6175449c808d120e102437582f914321bc2169c869052205740ab80f510760b540a686cf05fa0bea159c157019203d40ae883b10d205340ac83370ac60b4c159831f050e0a541468915128a242c2df894308260dec05185610c8e196c49e85250d6a206c3e488710bdf18ac356456182ae03d40ae883b05aa15a419e85610d12237c43889470b3a184c353880d0fb61b2a1bdc5690ab60cf419786590d122bfc46f42b385660dea2eac56d068217542fd437b819203d4169815d02ae20ec0a68159066e15b42b1834106f607c40fe8907128617ec1f085d70baa24cc49c80a314d61044294864b0d6621c43be45c18d4e251a1bdc14d019203d416982d506f6140c071886887c315b41a085c10bf90b4e0ab86d50da6250c2df89448193056419b856302b6032447386ad05a618ac31480b485f707e420542d38ac60cdc0ac80c911ce1ab43098157113e0bec0ae882b10d215b41a088e5052a12dc1f085fd11c607f420985ef05a60b4415688b1117e1a7c45585a10cfa2c7c3fd823d0df6075c02180968d3f0cdc1a089928bdf05640ae882b082607f414a86d3029a0dcc3f185ee8cf729a432543e18ac60cdc32586ad0c021a740fac55b065e064457f40c982ae056444f82fb02ba20ac434856d0d3e0b5c06488e5174a1a64350859d07c207d40f881fd116222ec47185d512cd0f8634f8699096e0a54368815902ba20ac0ab889f0ab6053419783730ffe1e943f1867b0c8e1a4c4ff90b311c6174c470852b00e20f82350c295174a1b440ac815d105605342b683410bfa238c0fe841306e642cc408869f0d4219dc5d088c58c0e1a6a1bec13301c1032634f80c904c31a645d240c98d3e15a42ad833d065e032432786870c021a6a064c2d70da2055c0ac889f05f605744158869029a15b41a0815b0c8e196432b88c501b602e41438ac90d6e17ec47181fd056a0df4064826091ab05740ab883103fa24a2436c15702b224ac07b88d49043055c0ac882090cb055c0ac815b10ca03dc43649ff82ba056441586cb0812238c2e988e090e303d4283894690d3055c0ac815b10e203d4434473f8da60a5425b873f0cf516fe2b683410b7e17f2378c0950df61bc2410c9ff12590886137860b0446182c13786b70442164c33590b905462c744108695057e2c84589862f0aed2c8629782a3097a164c0c4801f0036078424d81f70866282258ec5930d6e09bc3058821057e0884335862b162606240f081f70ac623a2589c59304de182c35b866b217212f434585b90aed2086137860b044d088615d882105de0882588c3190bb607b42cb869285730ae41124b0d838e05a2584c52f09352c160a9814f08f2030a581c72d0209143e287812a95ff193c414869295fb0a8c318868a95e700f4001446588be11941664ae58082000a56cc3b9082a0eea565c50b07a92b163898744956f160c8304a1d888202ca4cbc30902f228740d5456f882a18342b7860d1012265c21e4aa1889a439a53bc451090e10e2514c2bf04da089a4e3c5890f9500960128b628b93162c1c7857b0b9124fe0cc85c880d715b42b183d115bd00960ae8159004a0ec40308045004a0ec40ac815d00c201aa49bcb1d0f5101ae00a8937004a0f6456584cd214611e40354937926e00941d88aa115be011249bc02507622b7c08e40f381e600dc01e8a5c81e7295401c8a7e804b03cc0ae800d02b224dc1478025127d270e35b9122927f010451549378076288208ec03b14cd0096079800d146603cc1a0800d004a0cf400b81ad076e0ef4565856d0ac6133453e83d7065e13bc19b815702b20434163834115d6073c5ce823d035503ce01f8a9880db05740ab8341065e24dc046406b80762962012cacb084e15a42ad84cd15fe0094035804300da28a424e8a77156e16342c58587157611ec21887a920a21c6482780f30116) (ReplayFast.packedGroup 6 0x229427c82d70d4e203c3e484b1095612dc44d889d114618c416f888f01460a342a740e1866e158c325860101c218d42bb40e182b2056c2f980b48193024c04a80ff02b2055c07c815b0ab60cdc2b1832f0a36147c44e80a301921a4c32f865d0cc215dc34d86ad0c6618d405a40c982b2024c04a80f901fe055c28e88990a3e028c19b85630bb2032416b82d1114a223c35686350c45032604a809301fe03e40ab81590a3e028c28e88990bbe223417c815b10c2146c44e82df11460a542a2815d104602e445081fd0daa053420540b98126025407c80ff02ae05642b683410bf602e428f851d0146174c44c40b98126025407f80f901ea02e40ab81590ada0d042fd85fd01c2229416b84f90da205740ad8569067a05343e48551101e1ca43538613019203dc45185bf0d0e00d452986b70d3103de0ab815b02b204c443040c981ea055c0ac815b10c2032409888a281eb055c0ad815910c212d425b88950192228a05cc09502ae024c07f80f902b215b41a085fb0bfa038445282d70da20574411815b10c205342a384090822226444a80f50bae0324051888d11460bf40f8829508410256049815d02ae05340ac83370ada158c1a08865012a224c418811f017221b414a80f70a8e104c20484111252248448e85fb01ea175c2d780a31202208418281f105c2108207bc157012a024c4328159112602e443684b7023e13ec0a680f70146147c3e483370ac619ec352882082630a5407140f7823e024c43280b910da12dc0ab8159012a224c27d814d01ee154414a872901c503de04980b910da055c0ac8095112613ec432851b09a21474492892101ea24a407b81310bb204d45d286b7026504d60ab836d07de24742cf8b5e826715a42ad83370ac61264306869b023210f2098c4b702ae156c19b8563065e1a4c32f86470cc2197434d85770d5a184c3198aad2262248a07bc09502ae024c28e892101ea146c492855b066e158c19780f70d26197c32e81910d5a1a6a07bc59d012a055c494809302b2224c27d815d1062038436588210fb244dc27f40f58ada0d042e985fa8173047c0ab80950126056407a80f70172146c28f892505be028a08fc157012a056419b856d0ac60d0436a86cf0da224a4051892d0bfa07d435640f782ae02540ac8893012621942b4833d096212ac25a8923124a247416f80a30192235407b811f0d121a2c57e865b0c522424486882105b60a341808150823f032446a8157125203d40ae88310b3a025c11887e10b6503de0ab815d10620564449856d0ac6010c026811f123d03262b68341019103d60ab815d106215b41a08413082224a448e80c98b7a17f205cc09302ae056404a889309f605343e48551101e1ca4049815702b2025444984fb10ca0cdc2b180b90c261ab427f88208173055c0ac8893066e158c561892d0d5a18ac484828d01c502560ae8159012603dc41380b911a6104c0fe8157012a028c36780c90a4221942b4833d029a0cdc2b186b31032206c3ed85b30b3a046c325882109f21f2425b886d01ea1a2a08dc3370ac629aa07ac613102e44dc40d814d02b213e435387c905b612c445e8631119902e604a856d068217ec2fe80e104c102560ae8159012603dc41381570ada0d0404a88d30bf617542e988b7011a01bc54c409582b2024c07b88650ad2156c19e8157065e056c07a8131012a21b41bd82df1182036c05c8ac90d6e0b4a04ac15d02b203dc41388b700de104c0fe86d50a4221940a684b7012a05642b4815d02ae0cdc2b6856309f213dc26788d7119a1ab4070811b0b2217640468a951526167c22c83a5119104c604980f702b203d445b815d104e1484432855b066e158c19786930262191c43684b7026613e446b86ad0c26046c55686610cc61fcc46788c10fd202fc55740f58192024c29080f710ca156c0ac83370ac60d0419780f50d26191c098886d096e04cc27c88d70d5a184c08d8aad0cc22c4433187f3119e01a446087e9017e0502099c09310ca12dc14a815d02b203dc413841303fa1b540648521029a0cdc2b183410e7e168c3e485a10ffa22a433c86130d5a208445682db132622f2098c15901ee21940ab815b06f60b7c46080db01722aea07ac15d02b203dc41384130daa1484432814d0bb6177c4658071023603d4436837b05be230446780b90956112207ac4b701e9046e0ac83370ac613e427b88d7119a04662f986ac81eb05740ac8827082607f436a814d012b154438b8094819305740ac809301ee209c432815706420c1c09a813106060bfc05188b7118217541bd88d310da104c1e0409382ae056406489270126277407a83070606028c2ea899081eb056406488d102ae249c2b68341012627742fd85fd01c22784170850702b621fc07a89df096e0a540eb815d10a6053408c80a30a5a1acc40d881d0f920dcc20481f113b2175c4c841198ada0d042fd815d10a6055c493814d0baa174c4c889d903e214ac20485a281c30cdc2b1864b10521ab2049c15b019221fc07a89df096e0a540eb815911a205744298157124e05340fe841301c2024c08c85dc81c3056c43f815d10a6055c493813502620f02049c133082607f42d18327023608c44a68093025e0382099c1fd026e04cc56340f583ae03240ad887f02b223440ae885302ae249c2b4833d029a0cdc2b182b301ea)) (q (ReplayFast.packedGroup 6 0xd1677685812005077e1a281de90cb06e410c41b7836e0862429c3870cbd21064298840906320c472b48619e9615e47a948538afa160481348419e0e15e477d483b9fee15f477648318af2397237fc6ff0cbd20ae7fb85792005209e004800719cd208667485831a1d1e9609787a4827704ec0eb481b9f1215e47c84819800a00ec0e39052902f15fc687481387b2252a381cea10af23a9a02ac70300a9204635b869c901f0f24475480d831e0c1a3ffcec30b063daa2b5c18f0ad6273a3fec44708451fee01c80028fd3197c84f84228f730e1c16cc479088e1ee432f414985b2052406d47e38b0233a23f0c20b0bf91f6e36685831f6d1f6672c83f71a9d1f5e2238a388f9b00e437747cb8a0241dc37d47c982121cc43b647ada1860d9a3d3c1dd11651e9623f80c68eff13bc1dd46a1870e1e6c3c78367140208c2227c44f086d01fe01e86a1025e01fa3bec47704b6153c0c047639f8215e47db454f8a9e1d4a37dc18f0df515363b3854d0ed9152612c85488e7f1f5c3b34549818e1b9438c87970f5215220cfc19f150d1cf61ec86a08e4f0ee41c383388e4b0764390407fa18201fa390c6b70bc51bee12c81808aa3154406180c70e521bea38bc0c3018e1bee14380e28def000c378c79b0f621522375c57114b51b6623c90a10cbd16d64e185b505f11b36767857b1df503ee3d490830e3203ec06346cb88c20e7c1ae46b58d6e12c2353c387134e08c2352c5710d6e295c4e146a188f20daa34fc5fd0bc9156623c85588cfb11e449b84228cf70eec1db84cd077a2212331c47913c60f2c1ec8559077119863d684228cbf11e41b4454da0a21532313c6270d2d19762a9855d0935195e0fb910b0ad2126a094c6570251196622582cd07c60eda32bc01317cd192e2358a08841f082c10780628c6b0eec1db852f0a1613ca319c3ed089518c617581ce85db092c17680ae8c570a8c3454629854212fc8634623822e041a2edc2e305a9150613781888957108c15a89fa8253372c0948a990a5637aa094c4ab025105562b985710bb504a66e58d7d1baa36fc004812902a90f86840842c825315041f0406582520192310c77f043112ae2558dd48c2f370c2238dba88970f1c22545f387762b644bb45ef8d6e1a5229ac535028917b618b814a8bbf056c0ac80ac8bb71adc33543e187c236fa2ebc6b70821175613782228ba30eec56c84110d72100a2e1c00f17ad17062848511077116fe0c785b784be06042d9c9590855168e2b885a28b5f06d40bf45a3872a16dc16685330bc1121e24384510875167e274843c8ac30f941e383b68ab31334851454f8f321536845854986d60f643e683ba8a8f269c1a945459aaa003c5f54541801e2f9a296c387051914ae27486250ade0eea292c9cf036a05a228fc67505f114763a6817e8a371d3421645078e320312280c22f13e113fe23682fa89f3010415a892f20d512c62b985710bc216d433544ab888e379a208c57308220ee2225c3cd0599080e279807280bf080c02f44218082358a208c3cd11d5103686380ef081712fc1bf4409808235aa1f0c4791aa10f0e26680a2878311e45728a0e8717111c0aac42d0f521e9c828905d06aa28041b5411f82aa047a09ac4b102690df62ca8aa8814316044cb409d81420272142c2d105090dee1c58a2286e7181c4574327949a0eda190c0730ab10c7e25a86168637054c39e4307800a2c3214bc299052d08562bf8214860b0e7455043018a5e210217fc57d14250bf62be8a1485f7181c85c42f98c0e24c2170c61121a104de187813685bf130c57e42db8636150216cc2a90d990b5e1878a7285ab184411342d38b060d7a159c61104490a36223826192a611dc3dc4231870e27920fcc32d067609e20fac4fd0785075e23f836882a3182c1388222829b07fc0f341418ae20f141af8417076d04de34885330cbd04d6071844b21f61c82099c35515ca1e3a07bc41101ed04c62ff90bc823f103402686fd0e4e0f0a08dc4770f79046656b83ef15c504462cb857681f3161c3e540f58c12124421f40e187ee0eea064c6050ec502e622c86030879028e1de83b8812b068c0ba409388ee274a039c15702b204445708569067a05740ab814d02b20cdc2b1815b0126025407f80f910c2208c05c88a10daa07f420980c900e6028c08d82fd0c961acc4528817103243c427c82d7226e1f6c37b86a70b6612dc309859d0d16228a039c0e101920564049809501fe05740ab80f9104602e445084130daa053419b856301ea01cc08f86cb0fc204643e4411f8126025407f80f901c203240ac81570172228408f86b71749047e2ce807302b2055c0ad88610ad20cf419b85630d12228c14a811f023313e427b88a50232226a08fc0f502b205740ab882308261b540ad8861029a03de4d5870080e705640ae81571046104c0fe815b10c215a419e85870b22164c2c785db0bb21a24446808d1132228c0398aa3151e2a54542859f0b4227cc1e040e182ae0564049809501fe03e40ad88610ab60cbc07080f70d26198433180db113a224405e8abe81ef0cdc2b18a6b1749038619b856301c21ab41308563066e1ab42ad832f0d26231432f40f582b2055c0ad8861095612dc44e82df1145038606481590126025407f815d02ae03e441180b91142104c0fe86d502b621840a6861301c2) (ReplayFast.packedGroup 6 0x3ea080c17704520ad408040fd832203f2080c21912021db207ec59d03f203f407180090b12040460d857d21ba3102080c59d03f203f40718589020215f40d190dd02ee08a42558193888e3d7a080c00908f23ae43fe82b50f521eac3d887190e5a1ce410d821901fe04bc0068d6e81ff030c06e80010452084c45880ac81c7002423c825912021d4c3b681830302086c10b81ef055a0a2c0c9875d0eae253487682330ffa0b643d4838501c503f60fc83fb0af217fc02083c1056a1bbc220876d0f3e234207dc47904b203fc07d810101fa21b207fc25908f218e489280ff115d0fee0fc83fb0f0a23b461e43fb83f20fec3c2c44707810fee02084790cc2110431c86e5001a23b46ca82b5025e0ebc061811701ba02ba0fcc3fb003e1e1400483fb03f223344948579002224246104929802224a249ec71f018d1e161fd801f0f0902d643f83af016a0862495c58d0ff11e164958784925331bc2238928919b004463847858f0a07e41fd858d0ff23fc23c2c1f907f63fb415a80410dde13e43b68ee5043206644a543fb83f224f42bc896100120fec2c58785119a4444490c013188123362c587f9056a006412e907b03ba004c5f74785801215e42ce87851242092475d47858f0a403441489908f0b162c004857901e202dc213899312ee11040098ca104920fbc3c280b102ee18d41bf82a501dd0fee2bc8fe507f620a47998ee1068611044664961927a07e44b0892b11da162c3fc8f6092c307e447688d692b323b479c493d83f2256422389611252111c49e801318fd24f649e899384b20ad410d876d2116255c4c8c013194125de0098c2c92cb1e243d883c292c3256422381f912523f924accfe30026326249ec013187d241e2be857691cf23b47af43fb8af2241c77341f9927a07e41fd88e70b3a20ec0a348e7803e00240a3857909f201044738f4087f724f47e681f987f6007c0fc49478e72416a0fcc3fb028e15f42ce80b7042207e44b0801312b2251c223884092b3001c4ac494795ca224e3d8878f112507e630385890aca12241ca86810cde19a417c81f90d76251a4b0c009028e15e4572888f088e23b47a948ab915609e24accbbb145a22824a3c2790bf622ae14c85cc87f7051c2be83fb11563b7a1fdc3fb028d250e0088c20911f1ec43c7888e927b250c49e90070af2251c7f3493d928624f44ac8fd292bf068c88b495b803e3d124acc013190124f60c8893d128f004c00f8947088e329a4a3c9570f620ad44a3495787de10bc26683ba928f1ce410d8259188124f67f78447128e24f479c4947856a09645ac8589128e086c68b876d0ac21e34845842f099a0ee41dd83bd079a0fcc1a789d1059a0e0477386810b96068c639494b8452445a4a3c007007222ba4a1c9431fd5251600f8f5c9287004c651493d802231ca49dc25b0f9d0cc61ec833092731e5c3cd9065126f42144b043e188ee0f82499c3bb0d1e1782498c4470f7524b630a83b891ab09640c18507837a086a071c0e30a0d1cfe1c388530db21e44266905d0e4d1ca623c825d0caa0d3448086d90cbe1db43cb897d01ff1b9407f80c68d670e1c02086fe8cab11e412e88e501f6040407e85298e7e25f207dc47901f610c2158c67d08461ea4338871908f2235412e82b10caa194c06285290e521aca495c04111c91c3e387865292530ad446a48d79e6e0ad423d825d11ee157c2668d891e5a038479948cd84b218042bb8fe91dc211ec46b43e187c210b43d487b1209e1ce4466896a924f0e1c0c78322924b09644ab48cd8452084c46643e188ee0f848384923897219ba490cebb187e257c7a7420d883e083248fc5cb041b08342fd491588ee10b2485c6750cd52426124819902ed241e124895f18e524063cc908b0cbe0d3421147fb800e1fea088c5ff022123de12e8ab28b6f11ec2db41c1838206fc83d48f18452062c83a48ed8082239e15a88ae91cb11ec12e8639224a1b9483280c701fe25f2471c2b504b62212394c2950e510d0e23d842d04b20d0a470c4f100e5237e01d8cb8859304bc0844203865e158c19b82c90405231612e88c4913f096412e8f488abf00f4097855f0c7121fe01e812f113e18e240ec87f0cd1146e3ee847b0a351ca6071872910390d0e3d487b1209e1ce40c0834312d51f3600387cc91af15d4124895a8abf1b9406343b58abe155c20e84f30769235623d83e112f9234e2ff88d18cfe1902467c67f0cd123364fb818091970c3c34948c98a2e0f5a462ce0104b239ea460c9990c810ce61c08338917f096437c48bd9cae15f470548bb9e0a160481c48b79afa16046f348b384b21eca458c117020522be12c8abc915b07741b748ab801213e222acddd0af2379a21bc2cd0952115421b43fb8af23f8a1f5c3fb07d60b323e4c7c9043522a60ee89ce914b13bc1dc40b58452045c21480b501ba030a08fc505023d228e1798696914318cc27184db0cb1227e38a81088ee311ec12e877108551fbe84587ee8c670eec31983b891370c440f34899899a175c79c4895a1d610ba449c3c306a9223e4e883c3878610ba3d3c2b50f4d22160ee907a90ff19bc18a8a3e90e30a7434542db8ae60b6a3edc18f11d91cce7d485831dd91b36366857d0fb51c2639987088ec71d8c2bf857b204d21b639f821a85b714d486282db0d3921a606380ff0435))) (q (q (ReplayFast.packedGroup 6 0x2b4058851502550e8e2c58576834b142429982cc8137026c0d283a300690b2601e82c88e031e7423c8ee48d67184421e45a78b82169a33cc23b02a113d628583b109e9196611a82670c651956305826f0b2e19ca31dcd811c1e04bc73845e78bd2179c2c385fc8c671844111423d8c0a08f411180a10449189e301843b0afe128a0ebc2170ece41440eb44c78332445a151c6010c8618ec26382a30d11185e030841b010e082230ac2f90b9e0bec14e857b0d1517462ba83b9087a10fc28885a7897217ca294c509097214bc16644a389460d82281c7af0c810b1e163830d021d12ae51383c9068e0eea251c363144e10f2205c36106be12e452443c387960d7a0c2c57913dd03fe0d184a281c702d407f80b702f60f0c25580e300420fdc2818c0b0efe31ca071c4ab016a03fc2818e9304b212ac205800d016a140c7f38dbf01c607740c2440b895602d4003840b0a062f02205c4ab016a001c000825901fe140c66c800d0815140e48087530eda2352205ccb703ba1f3c83d87530556029468b84ef08161dfa255c3c301fe0fbc1dd8013193a13bc60843c3886e0f0c7f044378026325a205c11507b204b404143fb80262f2a1e1c4790de2421439c88d48783111c44941ab849206aa1dac08902290e5656c81c18a320f5a05ac259038202d21bec60d086d0c6e20b83b4813b15f404e43118c121752156c1231342093c057425785560452080c10109ca18ca127c4c9081508ce89286e103e711b41c0837e83e31b8c82787ce837b0e541bb413383ba00fc45f41018c66137432c40fd824602b2071c4ef0b3502d645781bd117d01fe05a847901fe038c07e838710a61fa416c86d90f221e543cb879b088a110c39484d10e1642ec37290650ff62b944348001049e01fc008801717c103f607180ff01fa004463b40e381fe02d423c810101c60e1c42986d912021e5c3b686e510d2096479e410181fe02d407e80fb0d663cea071c0b501c603fc07e8f3a81ff02d423c810101fe0e1c42987e905b21b643c887950f2e1e6c22284430e521334268905d0e1642ec37290650ff61c9c4348001049e005c03f801117cd01fe5828479025e01fc061871707b60c6c28185a70daa1c0207fc101002204040f8801703e602d423c80fd17ca04bc15a80ff08461ff43948c910266324a0f9c10101fa07c40048011184d07c605a81df95ca04e623c86f0820302d423c810102be04e41c388530fd21b6416c87910f2a1e5c3cd844508861ca4266905d0e161cb43af86e520ca1fec434824f04b2095c3938001056a086411487411ea606ac0818581031604bc0bc85ab0b5a071433c81c30fe607cc0ef407f88f204bc03f8083018607c418d85dd0826169a09cc101016a11e407e80f101c60ad409c8c37001a363c09780ff0ffa10c47a684cd118e24b41a540ff8f521eac3d887190e5a1ce406380ff043104e607e80b501c60104080847901e20f048928441088e13347a683b9118e092430a80b2820302d40208101070e214c37f87970f360024832908511aa3ad2080c041016a11e407e80e31d66002437b40b58202007c1568f3d056a0ab41198101016a0004009801917b204bc61d859107de0eec26688f7112a30fc223813918790ac60068c78855b040400980190f4e2f9a119c101016a00241198c1b0f4e00645eb4233802604020d4c17911e205d2080c1010352004463341a982020ab47964101816a001c00481011286005c000801117be2f0409782b518e606a4638847b04ba14a20d4c597153a1dac6378447112a13342eb85d0820302d40048007000203c405b8211084e04041568cf11d5e30cc15a800d1b1204bc119849f04fe3cdc23d825d035243144d94233856a08cc86e876b1e6a111c44a84cd11321742156c1f90f4e36fa0fcc00d18d5064e0068c208203040479c87a71b8904060068c72816b02d4080801f032507be10382f303a5064e4768f3c82033f3405ac101003e010405a88e51fc902d6080801f008204040fc81ef084e0ad415680b5032635d2156c00312c907e602081ef03f20ad405a8dbe83f3000c44741ef802e04020c9c617026716040884101820223b4099804111ca00646cb8f5b15e60ad43d880b512ad04ce47688d7020303f4080813311da064c00c8f5705623adc2c08d91007a2bcc3d88f59088e0f0c3c4419391da04cc2ca90dd0032366457987b11eba04c40c98956826704040fc88ed1d5e160479a8447056a04cc1de8c33001a07bc1dc41f991da25642e78f32820303f408081f9055a23b47a882b18ae200642b982b0816b00f431c90650dca110409780b485630fbc35b89c30bd208140f3832b06220c2c1be862702a90ab64768f3083f323b47ab4101820207e4145c59521b907e647681f90467163c79941f9a1ba04020f7cd89099a21fa080c10111da04c47ae410189f2239a07ec28b03de002407e81f9002208cc2be8199020108ce1198c2c851703f40f780090022163464e90dd0afa30a20f7c28b03f203f4156892b03de195465442ad851607e40f780410caa19842238ca4851707e4145857903de1e1464c428b81fa16340fc90dd03de06443c28ca683df004407ec59d03f2038c07e81ef051615f42ce80e30202068c1198c3e8517002475d82338e520ac41c287e883df03f42ce81f901c619547aa40e381c6) (ReplayFast.packedGroup 6 0x181c33745bb80e22b54545887f1561152e47b8b0e892f01c4555847f15cd059e0c7816685bb299c0028aee852711b489241ed8eaa060a0b8c6ed02fd01c60388b6281e7161c864407183da28440b88073065e0cdc0ab815903da043c16583b911322bac2b4801d0ada003c00a860f0776156c20182dd075a0d0400d81e70ac60f5c24b85710b1e17641b0869511d618dc22c8223093209340798a8515462a4c547847700e103ce0f6817100e60cbc19b815702b2043c165860f0ada005400e855b0776100c24b85d90d2a158c1dc889915d60f5c2b4800f05ba0eb42b8836111d618dc111824d01e6006c14944978ada07b40b88073065e0cdc0ab8159021e0b2c30783b90ac6226457583d70aee0d6c50442dd915e0b7454f8ae885270a4c58342dd915e241a14ac797005a10aa149ca21145a00140f84171802a2d8c0b8800f116105c60f6817116f2056c0ab846d001e007406d8271149e11dc51b417183da006c5b1815b0ad2156c0ab8293049a267c00780db092e05441a0832f03ce05c432384cd120628dc850836b07b20a54523429383da006c5b185bb04e2054400e800f0526289214ac60b0ada0d042c783b70bca2ba42fe42938c1615a42b68293074e271c1d6429386820cbc0f381710c160cf4351864b106606b4149835f21520ec42c7886d02ba055c42142938d4615a419e8159066e0d040ad857f03a61a2c057835b052a0a4c45a894f131225e40298ab8852b05740ac815b107e212c412881f109e014c16e8505096a0a542a5429382ae05640ad806f112223bc47a886b12320a4c18f48338b1215ec574835e8c97192c41946a382ba055c424898700de243a325c5690ac6064432541718ad205740ac856d051e0824575806b074e22641d8817115161a8c8548589106516ee5b1815d02b216ec147800f00d628ca2ddc34103da0cdc2dd8a110399211e26691248b7716ec00d800f145d16ee0ad85690ab6055c4cf8341065e006c0f3801d01b201c654c815d02ae05640ee88b9120a211c4bd807100961c1c53344f5801205aa1d2c15902b60d5c05741ed83da003c518406b80d62baa13dc28f16c5061e19b832f09d201cc0c382c483db003c51d81ed1252055c0ac815b11c20d0419781ed002a006c0f38929125e15b42b488d7003a0e94274883309d6156c0ae8159154e1a8c27a806103da084419e801b065e09ec3db892f002a007446b8833125213a42b68569074a156c19b83b708062b7422e85df049605c453d815d02b216ec46d8855009625fa497c92903da055c0ac815b11c2006c0f68211067a0cbc13d87b70b121824108833d066e11742ef89070495238647080da9253084419b832f00e623c416248d791aa07b239dc73b0ecd23560ac815b08b602ba0f6c1ed001e28f20f6c1ed0422235419e83370bbe24a42c1824a91ab003c00d894303da055c0ac88d7021a043c15584cd11a9235e108833d066e0d044a58589035a235c468815d02b20cdc1a0817512520a3c0e943ab875610ba46aca09088223544db41ed83da055c0ac810f125e13bc5b1492f842224220f6c94303da084449783650ad215b4007894d075a08524a1c211125e0d942b4855b02ae056c24c894301b507b610885690ab6055c0ad81ed1286267a0f6c211040624bc1b285690ab615b41a0832f12ae0e9400d8015001e20cc4ac85cf080607b43518a9a92b3084410183650ab615b42b18341065e15c42c085fd11ae2a7c0f383d7076e1c842014957842225362c48579129743741014943867a0cbc00d827a925f00740078a36925b0e3c87349298ad2158c325490995ee080e2ad82029207293c24a8a3c91ff11e423f8b8290fb06642c6818890ef21ec43b864910f920ce4198a3291ef096459448f182ae056408748ed8b224322473d04f0fbd210e4c5884300e223fa46bc55b066e158c19788d6830f055c0ac8337065e23f40c348e583ba15aa470c433015d235e16288e084ef0cdc1a0827691ab08a42ef48d18496177a2f7c6070bdd22be2ad856d0b16161c201488f94c6296452e82b510fd1a8e0ae81570d4504960358124886b07740bf412586820cdc0e9406b869215a40ae81590ada056c44c806b024a223c45784e91422177c057801306961abc0b88435006a15dc1d285872079223e1a4888f108a01cc0ab8159066e0cbc47e88cd94220b12447c0730ad2156c0ab83370ada0cbc447412591320d2403588af14220494458c4e914a522be1a488458ad205642b1815b0bbe02bc124846a90672ad452046a392061a8c422807b10651a8e0ae81570d45226619b8341039d225626682ab00e504962b4855b02ae0cdc2b6832f00e60494162488f824a0b2a436c1dd161521a616280728fe7118423382cc81db03b405847e98c16088a3cac2a7040e06b211ac30f0595065e0cb82350f2a05da3d7c57b0b951e7626187ae8eaf15f43ab47958ae6088a3c2c38722891d5e3ab91168ebb44643abca1b02f1176e13785db062115062cb85408e831a2442884c30875131625f84c508751cae305904d0caa18ae25e862a8bab182c2ea40958afa025215dc2bb0eb11bf637e872b09a51ca62c1817485e3081c1784303843a1acc055811280cb2bac166844b00c904fe181813e8b4b19c4827905108ee096c2d289528e4f2374020892e8e2f099c11b82228a2b)) (q (ReplayFast.packedGroup 6 0x13c0ac815d04f6002c027875500e215a42ad833d02ae056419b804900ce001451688d50026252457882dd09360034234811f08f2177c540816f025e092c0c38a071599019e024804f0eaa01c42b4855b067a05740ab833706820cbc0ad8a2111aa004c4a48011074225c416e849b001a1104530803508f229540c5867d0846037c28e4049809e0cf419b8341065e2354508804914c625c4037821500ce013c06684410af61d542b4833d14f21a1c1a182fd14c101be197833d009e235419b8341009225c43aa838f14ce0e040ac815b024901260248a11009e23540378a3d14621d5403885690ab60cf4197827d093a293c23d825d030d01be0278a1111aa019e2c480668093013c0ae815b0742068c01a400b80de0124005804f0eaa01c42b4855b067a05740ab8159065e056c46a8a11011e09f424e81cc811f284402788d50b061d5403885690ab60cf40ae815702b20cbc0ad808f1296165c2ca827903a9023e0d8808e83ab126c0e6c16f030e02ec4318047103d06c60ad8159015e110405682291422013c46a875500e20cf4197824d04f2004451e8a31042e1db48458423003e28da047c15b02b202b405782df1422013c46a8583011e173c484418782ba05644618047109905be3aa815d02ae05640ad80bf10ce011c0ea408f82b605640578441015a08a4508804f11aa01c419e8157066e0d04197810f021a133415581370cda195c0098a3d136e28c2005c00b14ce004c510400b809e01bc0af83490eaa01c42b4855b067a056419b856306820cbc1b2884b11aa298c4b8849b08f22884008800b14c209e439b82591186023c4e5834b0d5901462c790a8809301bc024804f019a11043aa816f00a2290446a8a1108d228f45188a4b0ee2293c08f8a370b2a019e0338908823f1d5403885690ab60d9423c849b023d014602788d5002601c42b4855b0936047c0ad815d002600d40088a1100a2177a0b7c04f14422354009832f067a0cdc1a089710eaa01c42b4855b0936299c23c818680cf013c2c190dc8093013c037858302be1d5419e833706820cbc0d88049109623544b8847908f6299c53c859521ba2422024c04f074a0122028c16f009e160c3aa805108f22c040338b1a80a3013c2c1875515f6019c58b404982ba055c0ac80511046012444b405182ba055c0288047106906c60e681b1023d073603781870363013c038833d066e0d0419788d506ea195a0c3c15f0eaa01c419e8157065e2884425801114c609e45308259122501be027875500e215a42ad833d02ba055c19b8341065e056c0c3800514da288446a801300d625c424d82dd070211e432f87910f2e1c2c372806f1072031c43782870362063c0088a60836316ac2d6841303fa12dc2ee406f809e061c0028a2100260b74197833d066e0d0446a897114da1d5403583810cbe1e6c84284790ad2156c038849b02ba00ac008800d14c229540c789cf00de20f20c3c04f0eaa05640ad8a2d11aa004c57882dd00d60e04092c65f0f2e421c05784410845047e0ae815702b220e4023889c80d705740ad877280cb07740b8404f80d6013c59e81250ad2156c2b6856300ca0f5a08cc3870dc1030601d8a5c80d7013c59e85630ada01ac1e9406d907e0eea033c2590351013e060886d174a0464452804f066e0d04197804300ce133403988cd0399019e3aa80c1174a04644528ad500ce2a2c0978071067a055c197806d162a047c519801115f209e412c88251221047e0608067174a04644528ad5056a16ea036c0c100ce2a2c5d28119114a2b5401e804f038a21242dd82ab14221d644488aec80cf030408c8ba500ce1d52027c0c1174a04644528ad50eaa013c0978a8b00cf006454b806d0772189459783d9099a216c59b404f818205740ac8067009e2992029c7550c721c540294119966603065b180c1000e05740ac884f174a061c060800700122b7c4228a5e81831d5419b834116c60304021811f023204bc02781cd108a2e94508818682332e945b18625174a2d8c452811f018200dc3aa832f066e0cf41a0896f076e0ee426681b108f204620d8c32f066e0cf41a0912512dd047e0608ba516c622943aa833d066e0d04197811f14fe00641dc803b0c4a2b5c266888b12dd047e5d28b630c4a047c549800d1479047e5b183b7023e00641f78a9a823f2d8c3aa811f08f22a3c54b8b4e823f2d8c1dc84cd018200e489240c1974a2d8c56f88a514ba1d5419e833706820cbc02080c114aa006454b806d0c4a299c1ec81fb12e10306452807107721334060884b111d030652e80410eaa1b8c38c87050dbe41b40978a1700e20cf419b8341065e1334274888f108621fc4b8860f05560abc3ac8227045209340b590530abe030414881b108de11d4144807d023e1e22027c04f1059014e0978103112a210a027c15d02ae05640278897009620d2027c15d02ae0564029804f104522461149052911711e4892487b866e0cbc419c2cb106521b656f8a6490d711ec892482d82ba055c0ac88f9111601344164849800a212242acb430c8e2b5a427c00900c2212e5088a5e909328445764843825e2c0c373483f87b21cd2419c0730ab6055c0ac8563021a13ca412c15d02b2014402488248eab01c455d46a388822822325c00520a50d561aa8af30f1d191e27588f08c6f21ec05d89c88bb3) (ReplayFast.packedGroup 6 0x10f21d2c4bf015d0e76091861686fb09c40a8862f02a90dee29885f106ba0d8c20b857307fe10ec26a80ba86ef27d410e86b286b3018c095434f81aa1e821a5c01505510c6618c864e868f114c1b18573110507ce223842d03e60d4a1a1c60313a90d061ce90e6834f0ccc0d342a98552132c863414b861a052a014c02901dd0bce288841d00e50bbe76f81c71a29069e19a82ef05e605e40d3433d9d5a37fc12f8e78866f0b8c185807086631134039432f811a0ee2193c3cb01bd0c7e22684c9098a15cc1b041fd88b207f2181c00717750bf6219864285bb092c1b042cf87d201ca166c4db077109de22d8276857b13b489383030eed06c62988509089a06c4039808d0fc90abe0c1871b018d0a4684a89e308820cc2144d003045e3bb2143c607102109f625c849884f70e1c1a7427784ee10ea13cd07d02fd08f62b084db00e5002e005823c84ef002c25142538016102a125c00b0fe5087600585a68407002c2f941fd8016189a0fbc00b0ba1069600581a483d7002c3ae41e9801612aa0eac00b0ead06f600581bc8203002c08041cd80160df20d8c00b07d5061e00588a082df002c295415d8016112a0adc00b0b450566005846482af002c55240a180160282092c00b0add047e0058a1a823b002c528411180160dea06fc00b064d008e00580228183002c25440bf80160af205ec00b06ed02ee0058346811b002c167407380160b32038c00b03ed01be005804f076e0eec1ab852906fd0136005804f009a01aa027c3c5076d013629483ba8093001c3c2404597de004c6e2400b808a002c0268ad300910136024864716f2002c022404b8afe0442012c5972151002e3aa8479004a002c423804a808b0114266804a808b0114012c025009501160058003008a01343d8804f02b2056c46a83ab168501360268b6280d7162c85640538b2a19a2026c01908da2e64027856d06820cbc2c883ef06fe007c1c781e70d3d011602480f116c6011442a804f02b20574147811d00a501160248b630c8e013c0ac815d051e004c00c804500160132033c4911305014e0059124809b449451e404b91e2012602780490ab60cdc2b1832f0596049403940498092012c0338ad7092e013c0ac815d16c60a3c035856900e2156c250800b146a1bdc56d404b80922e84024856900e2156c03384a116c6012c51a8755009e05640ae828f00d6002c0ab804d11fe06c439a875307b202340ec80170fba2c1a026c0671695012e024856900e2156c03384a116c6013c0ac815d051e01ac037804b009a1d540058af30f6223545a1847b0d4610b2026c755025e013c0ac815d051e002c23f80530ede157c129815702ba20e40ad886f066e0d0418f81d311f5012e3aa806f025e013c0ac815d16c60a3c03580490ad201c42ad80670942002c0ab8b5514f2014c46a88ff0abe20e4026804b126a293c47d8277142200442a5406f8eaa013c0ac815d16c60a3c03580490ad201c42ad80670942002c5478aa308fe000c51a86f1152501ae02080c080cf019c19b832f10d2013c2ad856300d601ba047c1210d5901ae035855b00e215a402484e9093a02ec00c804f02b2057414783370682074c00f808e8177013c2b683410b220fbc1bf838f076e17f41ac89330aed01ae027818700cf28442ad80710ad2012406f849d009e004c0058755067a15b41a0832f10f6183c00f81a700ce00642c880f903ce17f42f283d9145628944568a2e80cf0cf419780710502013c05e85c900ce01ac2b4833d0d1202ec4e4895d0b422e3205dc569067a1a24197855b0d26055c05d891b123219245d540bb8ad20cf4344875502b602ec31b887710ea16845c940678eaa055c0ad806710f2221a05ec56d068217ea035c75500d62c2a047ca7115c62c2c08f8a9a80d7097c5d540678eaa055c0ad8887017e02f44394049809e23540e6808f0c16013c0248203138e019c5714049839a156c2b1804900d613c40fe8b7c80d7012404781cd009e182c4e38b7d00cf013c03885690ab615b40334049839a023c305804f00e215a42ad856d0406271c020804900cf163c2e786b7024205bc3754049809e023c30581cd0406271c005856902ba055c2b68341065e0124266806703d201ac00c808d0762003431c83ad210e01b63fa835c80d7023c0e6820300ce013c30589c700e201b486485950042023c508800b0eaa01ac1c086ff169d01b6027815902ba0a3c027858300161bbc3a38b0b14e22e344068af480cf013c30589c700e215a42ad833d0b2e09bc090868b03aa1762024c04f011e182c0e68203138e002c2b4833d06820cbc039806d219204842c1868b0092004c00c81af03d6150431c90871412019c22089510bb10126027860b138e15a419e868b00da01cc038833706820cbc32b80490cdd01b62ca800b0eaa2d3c23c806c840707342ad856309e22da40fec04f066e158c2e785ef0afe1ab20eac01f0935073619b832f01be20ca0d8c00b0ddd05be30a83ef0935023e0b7808e830f2354101416f867a013c2c183370afe2342092c8d509e5023e02788d5011e002c3aa82030b9e04945718b7d161603ec5924125969e16544a5411f86820cbc0f4875502ba055c0ac812f03ba20bc446804b11e5037e46a804e811f013c2cb88d5129501be46a84f080cf01c419e832f04f2012610e85de8017))))) (q (q (q (ReplayFast.packedGroup 6 0x1d242b984f512c606021b7cc990af2323214ec611087618cc1cb829d0cb61d0219bc5730ae20544138882c85370f3c1ae40c7897e1bda04fc29f066d016e02d809e80f70dbc502887e80f315cc14d82a1044501de01f88b280cb00fc032407580ea0abc06389af0dca01e431c407580ea1e6c1b5807b00ee1be203ad085000601d40c148338ae623aa417c57f0af61a942b28614905b1adc17d85cf0c5e19aa412c5c10982208e1fa8072903f004c611426988f609a2408c04100763362407c3f300e520160028bbc8e1f19dc23d825d0e1e1f1a0dad04f036a273a3fac3cb11490b2615a82c88b8b19c484386b0841b172c10685c48fe7247c2e247e59b6a077479443b1876202ca3cec4d500e5173633a85cc8ef7089408f87e88c5f18bc315444b8c0e112a39bc03d1085140e23185028adf1dec39b42a587de15ba14cc58f0549065614c81948e5709bc3954701816e1c023cac57512651dee05b88c48933155c24c423d89c608f2076c24101d907ae2c181ea8ee713ac0f4451d8bfe14722cfc60d0b3d0c0e004830281430924050463780120d4a1c9c57911a50ba6174863685e71304179415b8726056a0e8c1d1040e229a394c07102ae06743944769897a01ca3aecd7d038e32fa3acc4190bd112662b2862904ea12621d2c4b907490bde1fb877e850b0bdc1424757801202d23aace5504b6388a39bcdf504b63802391c30b066a0b12390c6c51b191c6e29c88ca8e0b1a6c299869680470c2c01146f78a1614bc03946c59ab636146a2807f1b0d14c6285853121dd136660f8c5d031e30c216fc59509220dfa08cc0070231032e1d0894912be068c06541378c6618444fa89c1026e19cc2c482de846b1adc11a445789b2115c21c43b1876210ea354c4e907651a8e1f683e300e6130c254469f883e259a0ffc57514b617a44af809503fe091c0e9441786c60d7c20b824a8d2701c40ab819b02e51a3626183408c8f155c32343178f1e1d243c5904f030213d412683168d17162c1c7857b0b8a130c496465f8d520f52151c8290545195e1f683e30496125c08883628c4b189427483bd07760f644d44649822e2872323c3f314b5190e0c78c8e8c6f1a3454446298aae159424d4627950645043e045fb8d22290a2f9c3c500e505664f183c3212a105c0ac45df934608ec08f9112826f0b54337866d0b1e04da027c3e3009d177612488c703561e5432045d5870e1dba2e8c57b04ed16ee11c82ba8b4f122c2d1c45300e516862c1823b023e088a2b7c59106fe0bcc1db456d89d20dc217ec6030d1a0bf22b4d1430f81158e2b885750c81156e2b98465870e11943e0453b87ce0eda129c41f04a5131e30882768847183413b414b8a76052a207c203087d0fe61b083a98ae610ea167c3f9059d0c5e1148ac08627054c0a784790dc61c6406142a9847e2b02102c9c30bd2081444d42738476440a134c12f032f10ac063871f0fe1050e362827314850186030800918510186030810d803e31aa030c1d7032e156c030857d098e0bfc869823b0392055c626810d028501860cb81d700c2111c21187a920a2214c64641d7803630020cbcc85193a05bc63c410d8482048c0cb887d06120c4c0864197866e0c5c086406180c2321464c82490ab6103c00d90cf0246002c6268c01028701fc60840ab97c62f4c5ed807f17a9018600d801700c2158c5f5406180c202ac64c858108ba180c32040ab8492326204ec25d03ad018600b801b003e156c00082a9028608a411d824918a2300c03080af022e048c60a812f056a040c3968769043101861248241002e007c22882df01561a1c2be82ff0332163404e806104d207240ab81890d92078c402893e82870aa436b8349098e1e7405880ad075211740918c1518de300c3458c91025e0cac0cb83870286314416282b51239158e2c0824908ba180c32082a90161156e003801f0036156c5e8816f1785156e0038bb717822f142ad8bbd0ac62f1c26382ff033216341148249048e2f343fe87b10e72085c126910f0311158e1c382d9179a2f444b98bca8ab72edc5e08bc508f20d240cb823b0016131c2ea8bcd0d0a2f1c1d48bcf093e0e1c33b89ec827719dc23f825d0275152e1c389528a57097c157419585020654038419784c6065a1b9c37302a20b7c168c57b028d0ade2b290f8850b0b4410982850e460ada0d8c38f0b1615ec248860906fe24b40d8843e823f0c240bc81770532047a294c4c3124514762c488ce82b305641ab84e307710cd6194833503cd13c62c78720899707140cf44b78ae20edc1dd89690a16178416b86c30d2213ca255c4410ef512a6304843d08761354242807283d3116c8588573077207a41b044a38a7e10920f4c35703d210e21bac4eb03ee0eac251835706ea10e2251c3c507920d84226807309160fb41bf416d845e00140e3816c84d309a41398156854b1adc4e18a5b0bf225a20d6c2a50359125e1af8361082a092a073c55d01ce0f4a176c2ed01611256087814b0225124e091859b0032052c087447587260dfa237c5e506320242232c46d130a0d4a22cc18f09e90d463cc878d06ce28041a8444b89de229435b880e875715cc27583ab087d104e22880728817116c4ce43eb87d639342498fd087d7124424a8e3a87d311744ce43d3934a02ba1d8c629015d0eae2b984eb043a) (q (ReplayFast.packedGroup 6 0xfbc1db806f07de1644152837f083a0eec26f81bd05e612a4127c24f14b50a9603783ef0b221244245848307761bdc20f846e849f0c6432785e5065a25a2037c3ef00de0eda055cbbf000a307a037c3ef0b2210340c385550776007c00c80ab06560cec03781e706fe17940de8968815711ac037c40d030e122423683ef0efe093c2c88013003a0a9403780af022e00641dd84cd003e05bc1e583bd081202ac25a8bf909fa357c7478e730de61f7a27ec4310f561cb4082812f17b912d67178daf1f6a3a24792880b0a5502ae0b784cd081202ac25a84fd1bb63a7c39b8e5489fb08a427e8523047608fc0948e530e6e3a72291ce231cfe1cdc6d044fd89fa36343938d6289fb13f470c87371ce913f603b87271bf512d628b8c35191630345f1823b093b238c62440ab82de4494004849d015630b460b823b00fe314a055c4310f52413c055823b047e306c3ef8128815702ac3ef84fd185d12760048e1b17a62fc46028bf311c608ec5fb4409896a127411f8408893b00fc02084210d8a35740718d4088d70fbc3bf8591049e004c00e840d00320eec29a84cd030e155400f816f079615841de822906fe0e040de8a5b05321afc348868f0502089c235849d096b00fc0208d5e893b0fbc3bf8591003212d424e876b08131024210c03f0841102653e803f081112d60dd89c4893b00fc0208d5888d711ac12484b50939145e0048c24896b12d429186e100122fcc28b8c1a896b1b840048c1c88d712d42ad8c5b08d615a66cd81dd1e31156e2918bdb03ba30ba291c0ab03ba13f225ac49d096a02ac27e8517180a238c5f8451781c6443460644fd97ea30d403f8c06896b31246288bf718a630bc223851a893b310c62d846b88d62fe460487a717b911ae3908e131ce61b6c795440d8b220fbc1278013003a0a943bf806f0776136c1e942a585421032127c3ef0b220a94199806f0162093c00e8013218d01be2c883ef00dd0a961f78591096a01be4d0801d02de0eec03783b70b82138c23582a5093a20a414c44b587de1dfc05880b3049e061c095850f0a320eca252c3ef0a660eea216c38f0af610b41b04433a21e074c10585e4885b0fbc0264153870e0d4207bc4b502a603da203c6010d5618f2157c12f03ba0aba14ec45d05390cc60ca8172862f05ac2b4430f8ae615c411382230d2218ac335429584be11fc14a87c083eb1d248428573031e41fc4b184f4834b137c26a8331138105ae1cb80a8826f111c23d864481531edc04d408f811e33fa04dccf31a2a02a404d907f0ea61e643c6813702d600242ad416b826e02a404d907f0ea200b43a9879902be1d04309859d0ae61614858845b087611b41b4842b070234ec1ae84850dee0f1468e41378152026c83f8751005a1d4c84587990b3a057c09b87410c2634a42c2816b08f21b620b5c59d06d610b41b4842b07b211041c08d3b06ba34dc14c8d3c826f41fc3a5870b20da1d4c3c69085031e0c5c1c384f50c6e16ac2d686d50c3229d40fa40a99a5e15ec68787630c4d026e126816b19e61b6412f8d3b1a5e15ec68787631a52023c67f8573013610f469e84e91a39026e04d8433043a347204dc5730446089c1718571138210fc3378137015214a4341830f034a01c404d8bc882d733cc0478407062e0934004818f0ae613f41118d0319ee0e1c25287450f1605ac3eb863719f618644dd855a89fb00240c7822909ea1d143a384a519ee345c89388110ddd1296827817f03b21c4c82885730ae20e1c3e083670b5a16ac23683d90cea19342f5866f0bca34fa203c741049a023c36c825f19fe34ec20391271a79101e2b9808f19fe088c11382e30c2616742b88237148608d469b42f58e722372118c7810fde10aa0fac78f0f360e1c1b38369046218dc291840703ea13f4252870885d316bc0b441b98372414a047c2e9011e3472174c5170ad20024687857b1a5e0bd45e4800f19a61f2c17445178a2e1d9483682f5102e2084687822f0af605ac697818f0fc5205e28b87390eda1bbc17a804119be34741d583c11a51145e17a906b0ad10bd63a083171a71023e2b9857105560ad466f8d3d114a13bc56c869b02260bd428b808f07ad1f8e67987b780222f222b4c4bf0ad220823b1cd1d0ec634542b484bf00120c5c69c80190782282c65f47638db20c5c69c84470ad212fc004867d07b219ec68e46d999a6003c5e445698ad2189e6948d1d02de34f22b4c3971a2a0e1c18b8bc91a720b64313439780262f2218bcbc9062e004c68a4317872e34a418b846d06850c5e309836f070e1f8c0048317088215a218bc3971a520c5c174c01119e50a762b9843d0af20894174829c862f184c1b787e3062e249c67f825904b6334c3db8d3a872f184c1b787e300120e5c313c00f19a50e5e1c384790db21d8c3134317831e00241cb83170f36156a3b1c3bd099a0ee468e4741902e34e215cc239057114ae097852a8e0733440078bc68df311dc37846d18f020dba0dbc0090e921ce400181b7212d196e117803f0c72414c83288648c3b0cd488744bf9a5e15f467443cf8da21b4c30e436f905601ee03d803f08aa00341b7407b879e21841b788410ec600240068455001e077441886ef117e1d4c40d8183049a15cc11382ab044621043b18009047e01ec3819127208101ee0ee807a879f00441b74397a10a) (ReplayFast.packedGroup 6 0x1d4c00183cf0b120fec3ae90530452444c15d824d04da099c03881831bca17dc39243fb8b12437402080090dde0f043a9868c879f026c02081f9031e002400183cf1bca161c86483c100f50f3e020800900061bbc3a983cf0b0e432400483c10d190f3e00186f92075026e04d83cf030e0fec004801301220e3463043fb813600641fd809b0122379402081dd0dde1d4c4e7902487f7026c1e7809108a6162c00c808d1f7e2b943fc86aa871b0f2c1c6846106b90f3e04d8091079e00141fd404d8af624b432b804c879f0f3c04d80190082024431584530136192c00c83cf01221fe43628fbf0fa219bc6f684f91b4d19be33784f9189d1b163fc8ae500320244355c3c10cde37b2346c1dd139e01ea337c7f90b3a01ec86e90c9208a238c7cb464b81360064325466d80821bbc3a38643060e34c2325c3cf0136162c04880410c5600145e5462b8dde1d1c315818f101a0194660462b8c8601946ef44a78c8607e21e7c013013505a600480410dde1d1c3ae8168877f1d4c4ca428f83860ad47c541f980121a3204dcc6b013600240fc8f9d03a30f2c1dc82cd09c602661f7835d014e026412540a787960d741478063014e074401a41f98d46026e0fc809b1b7e01940c78fda871308bc325435f838e27f40ee90530ec218ac0e1409b813619b43fc84531fc601041c48f9d13f231aa046c3cb13c60ee42bd808d06bd0e2600183c0813719b43fc859d08a6026c30389c71fc63e741c48d14813719b422982ef03f219bc3fc809b077e3dc41179052877f1aac7b9409b8ff2167486487d11fc63e740bd809b0713111c3fd87b10f1e1f9c3c0842f13a20c941e784d1099e0efc2538b4907111aae7f688e31b851a2e50583c08cdb19b434586a3800a3452345c66d05de19bc7f085870fb63f6a341c2290d161f3a337c0f1102119b6229866d0012050462b800f001a38ac6d58f9f0b1e3e8423d83908cdb07e4341866f0b1e0104635866d0dc6413c7f287df1b7d1a560c7868d8dde415c3a9822903021a2e12691128d07161c7f0414182820cba337cfdd06f23702336c00f1c790cbe2b886f507960cbc4f141418ae21bd484a89e302822092289cf8319f616e46d0444f9a5616e46eb4379831e01920e6c57509d2113c1dd8ad906f20fb40e6444f8906113a1bbc4e906ed0bce2cf8a350c1a13a407a848b05e51226048901685e71224289869b05e61a52229c453012219a60b790168b0b097c2af445382de3f521adc35b08a61612327cea30b223a4226bc4d70b2a163c74a44d79d5a164474c448d801230220d7c1af03111216303845b087642c4246848509ae03041f7829a853b08fc14e428584262b4456782848c9b08a410f45c18c06170231bc25d0f6518b621d862d05f118d62bf81308c5f413c82886b7030205fc12681d905f6204c2f4462b855618aa310c2290c4118ae11491028b9315e40a3431d8b920c74345885e8c4f15ec211403384920854019911a8bff160c2ff824908d20e4c2ee42738c161684139461988f2096419144ab8b0624e42c183e10956254a2f9c96d158a13d22f2c3870f8207b43cb90650a0d047e11d8633023e0aca2e0c57907450fbe1cf83ee8987163c35b82f90986169a2dec3b915b223222dcc1c7000a23922d7c25b04b2393221ec52f0ed10876304843d043a42ba2d5c5b90c5d16a648585a88b4f19a4438867288bf15fc22f90948b4730d4641818f184912a630484a909be10f22c2c3b307cb0f9440740bb8752116c05d835c89e70f9c41143a988b60ea41b142ad89e60ab21a3c4d5068d159e1db83b907ca0a92279c44d071a0d72156c04f09e60a941f682ac87f3116c1fc455b91c63eba209c4150a22104a291c50b0a450bae17581d28a67116c21c452b8b2a1824351881c8a47144421c44fd8d1a11ba25cc6030fed0f8e25c85a286db120c245831b09e6122c241831b07c60db42d3835c89e7013c15283b289bb34a40e38ef8896b081c3c144a580263162244c8eb0e362052237c58b071e15ec3f9442d8c4602ca1f7c39b00e50bce0de82f282b315fc0ac439184be0aba19cc58b0ff10c6e1e485f28633183426b888285e7124438d42ad868e01ca149c4f70df908ce3048276822313ac0fb410187220852048c01d008b0fbc2c88111008a0ab4080406f886a30c2022c3ef02220eec009801f0ace06f4213806f0b2200641b284f30a660c642f4809103b239840228c191952310423d852a82230fbc1dd81bd084e01bc1f782330c6a0fbc2c8831b085a0edc18c83c9022108ce1f784e509ba0edc08880130466317a088c3ef0b22013c216811100e60dfc24482f284670fbc1db83bd0776133400f81bd00320ce4149823314fa00ec6588cab1986038c0058cb28467006414980130466001c5da4293802601bc149800717a108ce0de83ef076e0ef41dd84cd0b2208ca19cc01300de00645f7801306060a4e1f783bb099a0edc0de8591007e282c3c7833905260dfa18dc1bd084e01bc1f7859106fe0c6c1dd83b70a160f5a235c175148a10ca171c22705c6088a206cf471f0a3a74204c727203506f60de806f203902461f783b70a16007c0378591003218d4279837f0a6617a404885f70b7a226c33643198a66191a179c06f07de1644179841f049d0bce03783ef0b22179404884a506310a9626f879c837b))) (q (q (ReplayFast.packedGroup 6 0x547c980fb1cbd05a604d808f000a00e400186f90dde1d1c017880d02d20034814849d0c860c1a0b4c60f000a00e400186f901f2271c81d402f811e05a4017816f001a2f12017c16901360aec0178cf5056a08b4055800f1996096423c854d043508b667a872704cd00be0478069013600240208ae50dde1b9c3b6872d001a2ef415a80fb0432086c44986f1045a095422284730852041c0178108894f34140c88d02857705a4047809b0576129c00680aa894f0aec02084a70d2a3432253cae50df2344c02083ce857700240208ae50d2a1be41e0800d178e2f3c0c88bcc82d3023c04d82bb02d2003428881c70072001437787470ec21db42534511838e00e400286ef03f21d1c3b0876d0a223122253c4a70a23114c18344a79ece3db427480e088a70ad42294169857600e4002808f013605ec3778747001a129c0b484d9060d05a6002803900061be40028c4309f205a2253c00d000a00e400186f90dde1d1c1e08169101a324c336849d952e0fdc14c42bb811e0aec00683e382de321215dc039000a023c04d80030576003409c80050072000c37c86ef0e8e0f8c002803900061be41e086951922324c5ff84a706fb0df402843e387c620343078e3102a209c47dc840d8b1e20b21f1c80d1f750aee00680050072000c37c82bb18c60f3e0a380030de23efc23683f70b690aee00283c102d305a40c88c9882d332944148ca082cb11e42a786fa81731be4842898c815311e40978548811f05a404d80b90152059415d83cf197a063c047828f1975023e6598cc1011e1df42e78cc4879f010400286ef000a1d1c4068da3079e377c27c86351bc10aee0208db1196a20340029054851f13a44c74165815202e402081dd051e34bc0c789cf00ca1d3c3a8875f20ca33fc15a81c302ca0862147c1dd000a16e40e389fd0ec2070c15a8f8884cf344c688808f0b9d02a605c80a9008232fc00286ef0e8e20346ee40a98172026c1b2828f04ce0aec054860f0a710aee1b280a90576173c69b42bb83ba34bc4e790850df234ea133c60f0082099a147c04102d20f8c687426d922a1f144a940b9817232fc0b4826d01720014147857b028e0aec4148da50e4e13e46f9428f996a366c002872709f236e40c88db6817309b4147849d081a15ec0a385110c4a183425980b91291144669688e319f51036002857b028e05ec078842308191276147857b028e09b424e85108c4b2ef44718bce8a2333fc4718d3a893b026c0ee8041051e09b400281c713fa1d840e182b50af6051c1aa8f92851f09b4020816901360d941478cf511c6344c0548146851f077400281c713fa1d840e182b51ed502e61e28511017109b60b4860f051e09b46d980f906ee375a136c28f008209b41f1849c8a7309dc694449d82de2f121f1c60f04cf00140ee86ef0ea61d843e7824d04cd09b6147804102d2026c307826d000a14e4259894901f214441e28d2b017313a405c8a35093a0f8a29cc16f1a15127629c88ea851f183c020816901360a3c24e8005196a03e4660449d80820a3c307849d138e36ca24ec041051e183c1aa8db901f237ba1aac0030df10a3e1b2826d000a0a3c05480f2851f001469b426d8c1e0d9437787530ec207743e7824d04ce02a40798d3684cf071c40c87c3038505a6136809b04ce05a4004828f17c618945f2428f851e0024362428f990616e45e24267808209b4004809b06aa099c14781f917c50a3e020828f028e002437781f90c950a3e0208009051e1274645458590520aa412687cf17d1144e23f858488ab20a480f444f9cce20a4731426d8012026c02081690cde11540fc80410012026c136851309f21bbc3a387530d561a3422785cf202109b6303804104d91b1602081f884db002437787470ea609b4355cdd3101a32ea136c1dd0f9e273c1268d2704da088a354c46d08821e12227c18f00821b8c22786838b1e18ba337c1690082002404d84550322051c1aa81f90012195c377864a8caf368427c8dd88c971d4c34684f91f0911560b480410012026c1aa84550c5607e651a859f08da11040fc462b9b421c9c6ed44558082002404d828f06aa05a40ee804100121bbc3a987cf08aa003c3aa4455917e1f747c3435582d20104004809b06aa3754004809b00821bbc3a9835502d21f3c1268d2904da444a1aac4e90d6611044fa846d03f31cd40fc8788851f28d42cf846d08821cd41aa81f987b20ef435441698082002437787470ec21db40fc8267051e11540c7816888ab368c65e82b5060e071c229c21b02fa070a1e7cda30e4e378a147c26703f2010400480030f621bbc3b08753079e10d43e7818f049a0a3c17d846d0f021a342e7428f83ba0a3c0e38d30879f099c0fc804100121bbc3b08753086a07740c783cf11c63e221e7cf8d1a6a0ad40e381c284cf07e413383cf0ff200246d283fb89f2379a1e7c0090b12161c15dcdef0e4e369a133c1f901360104004800304ce1fe41fd800900061ec415d84f9088e24547c942bb9f22238c81f426783f216242c3903b11c63e3a0fcc09b0082002400187b103f2063c13383cf057632f440c82291bbe05440288d4f0ffa115215dc267008207e40c7800900061bbc3a987cf049a0aa41e082ba879f099c04d804103f2063c00480030df240a215dcd330d062062136c2291031099e02080090dde) (ReplayFast.packedGroup 6 0x1b3407942d7805e3c12133c02f04ce0b360178ef884cf3b0c6be859d04ce001c67584bf01e50aee0078cc884cf01042dd860f0b3a000c377878f0fce1d4c21a87cf031609341139113057e08a411b80711e0a03cc2fb836f088e0c9430f83810b9907e6036802f03bf024478240db9c161f7c784406d9dbe00be0b7802f00da036a0b4cae50d41054e500899a81b70034642409b81360edc1dd84e302b9026e1fa84f302ba0b32017c16f013600bc03680db02a6002415a81691b5e07445f14169910a09640e7415382a607e437787470ea605a46e9818f0a4905a60fc800302a605a415d81ce82d31a843d382d682a702340b480091b5e1e9c0a9416983f208440b486ef03be192c0a341df89f21c9c22a902082d318ac0c8865681b700bc036809b06ca05ec0b780db03be02dc01081d11f65054e717800f18b5036e036816f03f205a404d83490012054c37780030ea61a846e980db0f9e1f7c307824d202605448084153801205bc13382d702a61d1c3a984f520fe10d4114824d2226368216bce51001e320a15dc1f90dde1d4c45681dd07b2273c4f18fb084cf05ec0c785a3001e39420fcc0f1084105a6036802f011a05a40b78fb282d30024036809b02de19a40ef81f91b4226fc28987531f0e05a40a341f99052002407980410dde1d4c0b4812883bf05bc0e7ce53001e321204bc09709021cbc3884169915a1f7c3e783d9049a1ad480d40a78a3e16b204cc3cb13c605a41dc406f8df21c7c3f6406d805e026c0368211014e01bc04c83cb13c60504166853b07ea0484279824b001a185c043835d024e018c07dc4c9039e0cec17640998172005405380fb013200240ef409981f602e415a8041002a029c57286ef0dce1bc43b6872d043208a404c81df9c6e127471a40fb802a029c07d8009001a2fe207dc59d01720ad402080a709f22b9437786e70de21db439688310432051c11480991c6d02e617a86f8814f03ec12c84790de2421439c818102c6085a037c06d005e026c03783cb13c6050404683b907b2048426690a5056a029c64d8c99191a325c835818f0c5e1d9a053c3cb0772003c365823d1cb501be036809b02f60ad403780a7001e077c00484d917ba31843be8885086a318c12680b883bf01b415a8041013605ec57287270dde1b9c378876d0e5a11b410c821b0452093404c84d903f2019417d8db4814f0ad405380091c6235240c788e3110a10d471b824d1c6a02e684282fb08da1bc2053c2b500822b9437786e70de21db43968219045238cc04cc099112501be03780830b3a0ad402084f915ca1c9c37786e70de21db4396807b0432051c114809911263f0a04cc441085210b2037c00f00de0024719406f8b3a13e43938831028e113a036c02f013601bc331809b00da01bc00681df0107002462f406f805e01b400a809b00de0f2c4f182cd0a760f641fa84f304960034043911d06ba018c1c084c9038a0d9c0588791045241b40b38bfe80df01b400a800d0106026c036801500820264037800d0d2a2ffa04cc015001a2fda037c00d00de020e0048bf880df010457286f9180a06441e783c1180501b6017809b06ca05ec03783cb07720b34271806d016e0264010406d813600bc037808d010601b46a3800f17b501b60ee806d210a273c7c44083813600bc1e589e30772138c20b857307b213348528141024202340bd80b90e2e029c3cd908504ce020c6ee426783ba273c646800f1cad029e1e589e30772138c1ec836506d60d9c236838106ba092c1b9841b014e008205cc08d017209566ab800f17d902e60ee806d210a273c814406d87960ee426689e307b201b2041d07f049a17ec113406d8f361ec41b3838100d901be04d817b010601bc23c81df001202e41338f6f1ed215a40c7827907b209547b642678172183c09c90851f860aec6d8907f04ce36d215dd08503ba273c7db40b988f202e41c8818f1b61099e1268151881a088a069c5610d4901be041809b02f6034c004830702a20aec37c908500de003c71888a91a9101be26c806f17b905460a88e32845b183c51441518c1e003c0a88271081a3182069c0410106026c069822d1b361a546d840d380821b8c8278ae50df20f0435080d31c4a003c62540d38c1e034c6f08de31a9e0df46ef40d38d1a1f3c2bb824d055240b42c790328107026c13381df05ae077c00484790272034c7e181471b66010409781dd055e020c1268fbf08130f6435a42d7801211e41c88db284cf099c00482d684cf099c16b43079c3e003c62142d79c66003c62f42bb9c6e003c631426780821b8c8278ae50df20f0413382bb028e06443468da8857738a40078c5284cf0104371904f04ce051c0c8868d0a89099e1338e67001e3292133c5851052003c731425585320eda116c17b137e1d4c0ee8065139e13640078e3083f33eec1bc8db881b73e0c0fc8f68811f04b406d402f805e023c0068bc882d313341ec90a4805f05a4017816f007200143778747101a403a017c08f005e05a4116857b028e0a3c00284091f0908b6116816f0c1e05ec07885bb001a005480b849d152e0fdc07083c509c6143c12580af01660a8407783610dd61afc16b89ea845b05bc30780f9202d05a6017808f02d2026c116800500721bbc3a3880d00061be4814849d204908b6002803900061be42bd8147000a)) (q (ReplayFast.packedGroup 6 0x2a402a80d500761dfc1ec80050dde1cd43a38477017220346f28ddd1bd220a422540d580aa1dfc27780a9008a00ec1ec800500061bbc39a874708ee11e405c880d01aa378c6d88ddf07820dbc2e740d5800a02e412a8191103216f411785ef1bd902a602a877f09de0f6403681c7000a03ec6d2406d89de1dfc05480f080ab00e46b38047800a00ec37787610ea6071c0ee80650f9e070c0c6824d055620648718284808b00e4023804500da01540028397008e011401c806d0d46015602a8d150122007465f813319a9015645283bd0efe13bc06a83ed003a125408b81c70076015437340d585de0354007803b0172352c12c87db0f0e37046de88291b85035605c8bde80db01b406c80d5000a331c5dc804d020233743e58ce081ab035466381331959036600e806c81ab01b40488d69017300ec0e389fd03ba1d4c3b081830386084c829406d80da3362022c0d50efe13bc1ec80b901e23dc40228013100a04a205cc0a9001e02e206ac03901aa036406a8047007233646b08e7d1bf2001401b86e3209e16e43ef8e9109ae1f4206ac0470072007466c8d611cfa183c2dc8e9101f23a52023c17b01aa011c0738119008a1f9406d8127196a352401d88be824f04cc71a41199a0e36ac71580050265039e07388a50efe1054277804701aa002405a811907da070424a411980121dfc1ec84ef1a96046466640e781aa00e4073804701aa00e400480b51bf201146ff404781aa011c3bf84ef024e03c47b180451ed9049e3bf83d909de00240788127008a1dfc27780f107b204a668081c701f6369a093cd9d19ee04660e380fa81e3183c16180f10a7a1a7207dc03b13fa07740688761025a095c0e140f1a24e0b0c3d08114808f035401c804701cf3a1c0228e8c808f00e4004804701b3011475240479ac239f44088df90dc6239c02340d581aa00740078c5680db35840368e950b7208bc74888291d2d035600780d5003a2f0206ac01d00122f7c6368a0b0b720f04634882918dd034601f81dd0ccd02e600e8c44815313bc89382c301aa0452036c81919b1011e66c8d6110220d7c74c4039884e00bc01c804700da02a40068bf300fe307a036c427007201b404d85550aca1574023821101e20f2c4f1845f0496003430b808706ba049c07d83588153109c00a803880db109c023803900da02a405c802f1e12181c00689c7093a30aa054c0a9084e00e4023802f002a0344664807f19c903460178007018b003460f40a980da109c023802f00820ad43938ae50dde1db410d824d023101b6213806d0073011c01781f9007202a41e589e307720f6426690a510b6428c2368d7d005e03c415a8885049a382c1978121011a003c61686070ce605242ec40a983f2011c01780a917ae00bc0078d4304b211e44a386f08153011c15a888504b2238c01780c5007207e4023802f01e202a430389c702522fcc61586b70b1e18d407380d901a2103452183330a29039e30386150986039a094c607138e0d940078e0d0b9e1adc2c786350c8e04a432e8629093620cc35285310d9504a630386150986157407583d282331bc478484ff1e0900e60fc8047005e00e409480a9056a02e444280c5049a04640a9c5cf05f6055425e823d07720f3410141299ae601fc2e18d42823338340078c2a818b38440078c2c8073011c01782b50072028c4428259018a381400780aa814735cc0038cae8073011c15a802f007207e400186ef0e4e1db410d824d00721bc4236806f80de046417d8ceb1da2028c77e41199daa33b40518f0080df046430382fb032201bc1e08f0c82333b54787882907823c4a06ec38d030d036e00980aa818b0c0c00382ba807300e401e8cae81470e1c0a9811880df3b444e38f0e808f011c017800d185101b600c806c808f00bc02381f900de036c6b88d79014635cc1e589e3065e0ee41ec90c9099a429442d8d831afe0cdc6a140a3805e35ec1c38bd7001e350c23c885305b21e443cb8d8120ba1b94154823f1afe093406280dd01621104231827b047a028a06dc02f1d8601bc0fc8047005e036c77c802f06ca05ec094802104ce0744138426788ee0e447054129805e0d5206dc06f03f200bc77c802f06aa00bc30781dd007a04a423c812f07220abc126911304ce0e1c42987ad0f360f6484283b71e0a0a6406d42679dfa10347804129805e382a037c047005e02340378d731afe01ee414812880df011c046859d005e01bc75f82f51da101be0fc8047005e3b0c166802f06aa01ec017860f04ce15e4782806f088e382c23c89010cfa0abc3a983d9049a0eec11380db0d2212c2037c5610ae200bc0788e0f0c7611e403782af1e26093435b85d705f619ac26d843c84cf0d9407981471c1a3c3c380839080f700bc2ce803d00061be41e0807b01e6051c7874047859a00bc761802f1afa00bc67481f904ce00bc1b58f09064a0104307802f060e0df439880a503ba11e409782af00fa093402382270556040a1becf0505ae382a183c60f0ea61f3c1269113081a3c12138ced5060e09341388e0506e711e4157436b805e11dc1c88e0b06ab003c614432580821bbc3a987cf049a183c017835522263c142068f08860f183c76881511da90b5e19b85ce84cf0b3413381f9005e0b5c6b88ebf0af6051c76384770722380c0078c1c85af00bc16b859d05eb) (ReplayFast.packedGroup 6 0xaac1b4807d0186040c08484fb01ed04661b2846d08f20464094c5cf0c6a185415b882e824f00bc04b8477072231e4017800f1c8d04960078e208233003c72640f3856a221412c80f1801e38b2073c0091f5103760028bc7176e1f2c5e640d98f621ce43d4904f132a058c4b540d58d6e181c14386970a1a1ab2068ccf91a3634843e58cce8173238c80240ab8012129204bc02f012d02a601784a51f35028e0179000812f3f34043c01318f101560178ff300aa018a040c3791ff101560178055010226fc3b68761007a01947bc8453056a058410c4081937e1d4c03d860f15e61ec44df87530f9e400412680f91f520aa480184470f02245423682fb200901560178ff300c60154017803d0dde1d4c03dc8a91fed01560178fcd005e015400e807b1ef204cc723407b8af623b48004055805e01547bc84f9200220a480140558b16167401e8639210e1b7c82e860f1f524004414805503e60f6400e88ad1c8d018e0178dca80ab20ac1d18ffa808f09642af402f82de00ba01cc1bd06720bca017c039005e3be2022c0070ba900be02284ef0efe2294092802f05ee00e40068c868087063c3508749210a000c07889b8805f05bc01c8dd5007200bc0238e9d114a0f2c7d98039005e011c74e877f07b2015402180631faa002401f81dd117e019406886ef0dce266c39a818d0ea642ec1c283830a4e24ec04b808080c7004c01c81bd190d01560318e9c808f00e4023877f114a13bc092807b00aa32ec0028be3001e02d46a640558072011c277877f114a04946948039008e015403dc4ef0efe2294092806380da3e12023c039005e011a02ac0050171011e0b78cdb008e358a022c02f007205bc74e4039808a015445283cb0072018c17b8101002a3b440068c1d01c62fca031c0630072011402a88a507961dfc1ec806d00f635cc75f81dd01b638140078c1e80f700e4043807b01c6382a043c03906a901ee01c805500da3b0a01cc04500aa22941e5803900c601ec17b8fbf002a040417b800d189e038c600407b914a0f2c1de877f07b201b403d80871ed638cc23c825910b619f406d89af0a4213dc0ee813f07be134a043c6a7010e038c6a880091416396c1e08e5710523972043cda5001200fc0fd8e2680f722941e5800f18be01b445283bd0efe0f643538c4d17ce00240ee8a0b01260f041b78c9b028e3232031c04500aa22941e5877f00c60bdc1f88f9f002a1dfc1f8810105ee3dc40718e3e80c7011402a88a5079613bc3bf8063010e01ec7ce408780da1dfc277807b1ee2038c71e407b87da124a031c00f003a31aa02ac0391cda011401c80550796278c1dc83d909c601ec051809b001a105c230857b06ba021c1c084c900c60d9c05881c50f2208a48368167181d028e01c804500aa01ec0bd80a306ca074401040a3801e00e4608407b81ba3a4a02ac03900aa00346084055808a00e402a8009091a357c0078df700f611e4746854f0f9e1f7c12681531d1d01ee0098e8680ab00e4745803900aa028c6b48bd5001e35040718d5d00f635941c3818f0d4227cc0fa85cf1ad9028e0bd803f14161bbc35083c10ea61f3c34680a3001e3a840a3856f067a03cc4148e848147304c6078829182901be06a8c0e80ab015403780a9007e282c37183c1209e24ec3468ea905163a4a02ac05500de028c054cd61012235a2051c60f007e077450586e30782413c4e7868d0aee193c079858b1d2901be74380911d19015673e80911d05011602280a900aa04643bf82f709de04041ec80151d8a236423c82590de226bc39c812d04ae086a02ac0451afa015408c877f07b201b4054804503ba3b0c0498f0901b23c1202ac045023201b40378caf19c6339401f80e301ce0152037c045015204643bf83d900da00ec02a8007014602ac75f81dd001e036c7024055808a02a408c877f07b20d9439a846d08ee01bc02a8d8280df02a43778753000601143e7824d00dd046602280391cd902a605484ef008a04648658ede8233011478240e79992003c18140a9808a00e473580911cdd0116022806901ce02a43bf88a505ee04041fa83e70636046400a824b001a0d040938bbd1a5e0594669412787b2001401d87350dde11dc23c8747101a1f641688e62823302a408c80448153039c0228039015200540938cdf02523a8474081651bf9049e02280e70072049c66f41298af6051c002803b00061bc423b8ea8824f00ec002800d0c1e1b7c836880d182603e475040e7808a039c17b800d192d0466006877f07e20bdc636410189de1dfc16183b481cf011401c80e7001a2ee2078c1b3139d039e022803901523a2c01d8005001a000c07386a1181d039e01d8003078230544148c1281ab064460a40a9808a00e400c800d18150156452877f082a13bc1eb85bd0aa617bc2014045808a0154054877f00da0f6406a8cff01e232fc073816b1a5e2f242e7816501f7003c72d40f18af6051c65f80e783ba024c69d40d98c6a112a06ac0a9114a0ef43bf83d900da015402280d501ce036401f8cb501c62ed40078caa81b303640788cb50d4e32f2078c73508f21bbc3a981dd139e1c0a073c17b001202ac65a8cef001e332c06dc25908f21c1a06cc73508ee11e40b5814719ae003c5e740d5996633d401f80090d4e000c39a8cfd078211dc25340a980aa00e466f4055808a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c7402a8f80808f0164048804700a7007c0d88dd0808f0164023801f00a6024400e80c880a702440c34047808e016404880531dea02440338ef3007e018c37787531276007c7584063821206ca029c05900a602ac0994053808e01640488063003e014c7a24063815602444ad809100c6007c7a140638122007c01f8637045e0fa47a0404780b202440238ef500b202440238e9b003e3ac402988e31de5011e02c80911d36018c02a803d012202ac37780470eda11b428083432015018e02c80911d3600f402c80910156007c7a2805300c63d0c236816a81570244055405980b23e6402c8f11003e01640df8db5038200746a941c18eae364a0dfcf5d1f8e002400e81331cc906f601e86e3209e18e483286fb0a0240c42e09046837713ac1b84187803a393a02cc059084e167c22e816480b301640d9801f030d018e377876d00c63d0c78e83430f8e3d020c3c1871ddd06ce4138d09000a3b2a0d8cd8b00aa35da064ce0900aa385a02cc1b1003e01640b780671d3600740d980c901ea133443f8187056a3b0202cc01d02de06c400f80c9021201620c3c0631e7d03266c580631aed01660d8816f1d36007c0d980c908da20242668737022e00f43778753002601642c581870412185c23a41b39c12018c70b40599e7e3dec02c8eee8193157c0648f4304ba3c720d8c16f003e004c0d88055184506c675880091e45032602a8eee80a7007c2ca801d00a603220cbc60308ba036a0c8c23b0662088a0c6c611023e08ec170801d04460c24140833300f20b2c07e829682b702cc0aac17705e205e2068c241222d03262c888570c1a1244316815a80fb03440a78155019201aa029c6090aee1244009860901ea10ec284807d21ee0b3c340852900a60c542e988aa80fb03d430484910876142403e40c9883203220c3c52307a2107420a837e82e30a5c140416b84ba157a0adc60902b610ea0b3c57d0c060924121845d0a06245a0b2c09105e5058e048852a82331adc08c4161889a0d6a0adc607098505562b284fc82a7181c20641518c161dea06cc59701b102a600080a8829f162c18e414b806617fa01cc427007100ce01981aa82870f241a3410186ea27a2036c10100d9027e100809e827f182c38b405582be015208cc58f040903c60a7844881b716042ee40d98656050a068c1b10b1607f418e848b071e15ec12988888193162c18e846f10020cec34340a9837606fc2b54097801a31da049c74d122901560178c79001a015203dc47b17f501560178dcb00c600bc02a8e9b015201ec04981091fe5024e002840b1a3101ee064806301a200bc02a81dd012e31e40bd800f200201ec7fb8b6116ca391c3a5818f0126036c385900507b20362054c063001200bc02a8e9b027e0324031800901a20154017817b015207745988b3518b23e9c7d58093031e273c7d7874b0e1603641ec80db01e1036635b858f0c0e270c10285eb0b51032603180d1005e025c08c80c90c4e3fca064c57b028e401406c80c9127504fe09f81091f4904fe00280091a1104660318009005e3ea2049c0d904b611dc0498915086207b41ed83dd095a0a4a054c063001202a2031c11900c5049e37783be82330464068802f027e049a0a4c25b0b6624ea093c03f03ba049a09fc03f03ba22fc377875312760b44726800f18fd04b601f86ed1275046601781191b9504a6153866a8233034401781191f51049e45f8171031e03ca084c1230211046601f86ef0eda1d843a9874703ba10d40c1811902c2084c0e1411990ca425a084c4ed130623f42cd80d7029503460178f79005e015474d80d1000a0b0c8938d1d10062a44273834e81e739140078c7681cf181c35b88a301a903460178dcb005e3de401780551d36449c126803f03e103265a0826c814b096415740a388fe16fa02ac02f00aa372a040c37106860a74064823f05f901f60ad82de80ab00bc02a8c7880ef1adc2c7875909e1016672486fb1ff1015603e821100aa1834017831900ee002400280a306ca03cc22d90b104ee17442bf843b09c2003c06883ef090a0d7414d84a1018e0e9417680b100b20a7c01a407780fa00f402a802f0dc6029403b8081001e04242c780e70c5d01de017800f021217241448076821300f40ee88e3117e3932052c03d0c721c54306800f014a11b402388e307d5039e0c78e4503ba22fa03bc4f900ee392a052c43f002613341648e3a80fb00bc7bc80a3014a002402a860d005e039c0078fa903fa116c26390b1138211b47238391055e01f4126830e81ef11fc12f819681cf18342e88fa8814b0154306802f014a003c01e86e30d2a413c72280810f9e144c12681511ff90296007900110ba00f4371904f0f9e09347238513115a102480240a3805e004c7e6405580c601540178ff280ab00bc02a809701ce0d9405180a511c60ad4442824d04b203dc081c00f18f103de72686070b1e1adc2e781290c6a19ac314865d087a20ca052c2b5014a003c63d40a5910a096472440a3805e015404b80e706ca028c0938f790c1e029407c8c7f0b1e1adc31a871705ae04a45218bfb08da093415740a5805e015404b80e70146049c0bd81dd0232183c07c800f00fa163c35b86350e2e290c12689cd040901f60ee800116e239347fe812f055e09440c789cf049a09e43a9822707ba1e64052871d0e62) (ReplayFast.packedGroup 6 0x12c6f88099011a009204cc0990036399204cc00914161ec43cd88530ffa05a481790450b1a0612025c1d10002012c2cb801121ba2fa4046c00914161a2c05e404b83a200046f28029011a002450586f9009502360048a0b0f361ec442987fd06de43242c690248097006c73140018002004462f400181f206e4008804b18ea012c01481bf00362ff45f18101181a04bc1e580050002321c046856101b2278c1dc820919160f64266811701160cfc082404b800a00a404c804b044206f464080d98c16088413780f701b2089c17182cb02162f22025cc7b0052012c04ccc79000a326c04c8bc8837300446428011037106f630589c6837303e463c81b917cd06ee01e90428373006c0d88c0081ef18142bf806e809709bc30583650096271c3f4822701ee40f207cc0f9003e36fa085c3cb0ac20ee4085820881f3007c7f380f903bd06de00f8fce81f300a4307806d03a2164c04890c900360b6c7ce80f90122006c110849f00da07047ea8fdb1d263f947f18e3d0cee11ec0978269128209343428237222506ce23f873b12f906c623c8a0b0de105ae3c7879b08c905a650586f880530044014413588b6050c1e9845b03d20dec18f84df036100a60148c28821b1a2420340f5800a34f2061c23d07720eec1f9815c805300440144083951a0d4a016c02d055606f201ec003018500a601e808318f200f4002802902022f22061c79b01e900f662680c3007a00a408681351b9637ac495877f114a0f641de8ddd0d4e36ca09ac03d018604d46f540c3807a030c01481bb07d232020acc3ab00dd030e086803d018632745058c790c02184c64b81f300dd030e086803d018640740e090168187282c061903d200e15fc09886f92085030e0e0900102421be42cb903a817b1a841b7403d817a372c01f86ef0eda00f40614111862e348c68f85cf1a49030e80180bd805202f4061816f17dd030e01f80c3045e13ac08886ef20ae1ecc3b6818b049a41ac0c4801b0556045425185ec818705bc65340bd817a030c5f58db317c608bc0db40c38cb6326205ec0290ee604340148c9d114a0f2c05e8beb0eba2ed411781b2817b22941e5803f017a322426e8389178902f601f88a50796000c37c80bd045e20645e440bd993e112c65240b7816e0872014cc4d182200a463c80c3000a00240ac8c650afe02f45e4415998be05645e440c3800a00240008c5f056a2f2464c8c97079641ac2b083b90eda082426687310c4500a60148d670052372c01480c302d215b46f54169818600a46f581691baa01fc00d8d5082d336cc09ac1c11bc9030e1fd802998f200a4608403d845e06e483540298052043427c8af301860d2401e8603039a164c2bb816906dd00f627c803d0c721b9464f801b02d2300c1b7816b15ba3292061cc9903fa317a037c5930aed00a60618e9d018600a40868a0b18121be4350868b00de305a061c029021a321400d84f9056a26fc3b682190456030c03f8c008187030c5fc40299822006c0868135042a11a42bf909506c60f241e980290666091409580b2826b04d44df876d007a13e415a82191cba08a409786610c920eba09ac4f92031030e01e86390dca04bc445866108f2133c09a80c283e70dbc3508c5e839b318464f86a1039a323a0f8c4c90759077e00f8fcc8383164c09041b7836e0f020b0c1c109d205842cf41d1803e3f82086c0110219044e27788a5072a044a0e6c58d097107062c98856837f00145e2414589c605120dec4770d6106ce01d905283630c6c1db41a5870e31da0c6c3c70a75061e275842513d22b64201855309461dcc4f3416b84ba1e920b2c3a70fe5058e01d86ee828b13cc1dd413391020c141cc814300e60a94247853282030f2c1ce89e281ef1cac34886b907762b6420140c981923bb2033c34900cd03260648eb481eb1ec413640dd8d661aa44fa40c9805e3c2a05ec469212902de152808588a212a203ec12f01ed019e399842280c7003c70b40598e7224da029c89f0eaa386201cc0190071013e0409006808f010474d403980a6007c023804f031a00e2027c04f010e02440238df0809f013c0238067010d013e02780538b2a12443048087008e03d421d84d509be058c16f89a1017a0eda027c047009e021c0489048809f011c05b804f00a6004c60c4053825e011c00f805300263152029c0b704fe013c042825d010e0ad448681450a6a0fb41dd404f810e13ac4f4804f084a10e41f68412809f021c4f484eb0906122c24a85190405011e04380470122109c1794047810e00e40e6876a807300e402380911bc9011e0298039808e077c0238ef5008e00e41a48eef0b221ccc42b4047808e00e403e8091003a018c02c8013055a0f2c0278091020207f406480551cc9032604880c900aa3e62064c0dd012201540de8eaa81570154806407d808e0154803404f809e0db40d289f480c70db41568a350792013c0b182df06ae12a2023c039008e02441b68a35128901660fe807c808f007c79e4039808e016401c80911be100e601c805900c600bc0488f1080c7016401c801f02de3af201cc05900c600e4040c0912079018e0318009008e0164048808106f240c2040c01f008e2482033c091003a3992031c04700b202447e3404780b2011c213808102c9016640f9007003e015479e4047808e01640488ec1003e)) (q (ReplayFast.packedGroup 6 0x31ec2e78c7e817704f405d802b00aa009402d81351d36311c05c815b9b8e050e2558dce827b00ac05d8055004a03d62c185cf2001031e1948247020902ee0bd802b00aa0094063802909c6154c05d805b0b060d9407a81792232056c3c984b50d921a6429e83b281eb05ec0158055004a031c1c080bb01a2160c0a380290aaa1a1c2718553026a08a412388e901ea0cb436081d314d605d4155830d031604f43cb879b20ca42140bf821903ba369209ec36906ce11b41ec85428267405c81d84ab1f1d031e05d80d10b06051c01485550d0e138c02d813505a6031c09941358c1e0552099c6c709c6154c07a86c114d623ac3918575041a0fcc2f440f5858a01c434d819d02ea082c2ba85c6818f0ca41238a45034e041438286990aea1af410640bb8c02029610a813d035500ae01580a5156e02ec1e59006817700ac0528ab708b6033420e80bb200e116c0a1877307a60624063813301dd02ee01580a50b06116c0668ab7083a08cc05d845b007205b407a40bb8056029422d80cd073e2adc20e8143054a080c0b840a5a00e00ac22d80a513821acc297861102861dcc05d83d3026a13140b082a48177050c05d413580561dcc01c8134814b00ac0528169200d03d61fc83a9083a03d20b4c45b028600543b9800d02d2062405dc3cb0176278a0c4c33307a604ac15080b2814b0294803416d895e0f542ae8519163103d61d48acb0a650296015816d004a116c01c81430ee602940c483c506ba0ea405d838108da278c7f383690f3637ac75580f515e506263b9814303fa116c06382ed01620f4c19d863107962602063c45b007207c41fc836106ba15cc06340a580561dcc0b8846d001e0292063c0c7216102967ca8deb1d560294730417188b605c41fc8533073e0a920b8c39b078a0d720b6c02b08b625240bd816d026631e20b6c45b129200e4010416983fa116c176831f218d058618d853a82b33f347bc805189564012015c02b00a2401c0278f0b193a40740068deb20563f9c0ee85b9139e34f43a9800f13c61e6439e8e6080a332741d08215200e27e400780511e1641047ca8d3d1cc209640b64051a00e013c785901d0af6327400689f9207a37ac69e8fe700a200fc00281ba80970aac326402b82b20584803802b009e160c7f3903d203a3e5473084ab08f2410c3de804b019632720b0d0070052160c81e83270b0e0fcc23581a3193905660078c9c805300a416987790732092a015c17b200e00ac64e415584760552015c58304e608ec015911882ab1684112402b82aa00ac1e14155833608ec0bc8155096a074c056821f0652045e072817081f3231c0d580f9040e06b2085c0cb05a60d8c23383ee81970f241e283ef05b902563a9876d1249016e259809500b6032a029c21100a5041606881d4820300fc46f40f98492446a068c1a101a103de3fd816a81b324b423388890af6173c0a785f507a900b612d85a50a961d9c3d48797005a41c204cc78f0fad02363a6893a80e73c2c037c02f1dd9012e2c786c30c8d00a61e283c904960d0403940258002032200dcee7005e3b62000c0111852006c6f58001003605bc6e5401b80520004046801b0442012c803401b80520004046801b0c22056415e900680370004012801b1c8e006c0b78e60804b00a4000802500de02f40b7809908fe410a04cc16f007e3aac7e28009013101be05e801100520004308808d00de15ec0b0859301b20b5417182cb06560cb40f181ae81b300a4000808d02c2036411c826304d6164c00d861100e2078422d89c102860ec4332812b0bc60f2c10740d9805200040468161056618cc13582cb05ce41a205ec01118f102360469000813318442af824d0c660b54171822905560b2c82b887f0616062c26681f703110236014800106ee40f2025c26f05aa08842ed83110c22056403782cb046a078c32a904d0b561502012c001004a00e47f3402582de007e01c8fcc800300040258ff2800300040258dca8003007c000804b0052023400d80991c9e036401240998036088472480d915390236025808d003e00a4000900d01f2402200fc08d009600a404c81b70442007c7e8408d811a000400480bd0036012c0088bfa817b00fc23b8313141602f43f886cf0da6194205ec477111607ec37186ff017a134426783db0e320e140978550811b012c0468099803e3f4a046c04b0036023400f8e3a811b00a430780010012023489382c3049a00fc04c408d80520004025801f008e023204cc47b0dc6171431c404b809603dc014804b0132040480e822120350406000804b020200a480e801b1ca601b401f800908fe041487182ab1d3a21fc5028734820b11fc0368009049a157c74e41018132012c0488fd481ef00445f1409980960044643404b8132012c0088bee8097012c04c800101ee006c73040f7801206c2025c099009602447f340998096164c000802900da0884864801b013203e40808d571a820024572879b0f6203da080c00908f21cfc1c5836e81f3164c86480d90012282c3cd87b101ee006c1108e5e81ef11dc2a586d081b30024505879b0f62214c3fe836e817b11e4322886b0ede1cd4222844307060f7437e4099812236fc00d80911c7a0244036803f013202360468e92813302441108fe4811b002423d81370abe0934154801118dd012e000802903a2) (ReplayFast.packedGroup 6 0xdc4fe86e30ea61db403d868281371adc2b88607042205ec01884f100ee1f842fe819f065a216452140318d6e181c0bd81d9066a443c06a819f055600c4521408f8d6e15c430384f100ee1f842fe819f0336290c4038172803300647df90171a6e3a9400387fb0f1e22ec3eb90248117001c0b1407d82be04047d48ff3062e001c001878f068a1f5c7fb407b831601ec0c1824d02a6290c0b9833b0666074a03dc18b03b205f42788077042e1f843d14059802601642e7806b9f7e019e80b80e301f6325a02cc60700460164800858f0d6e01ac15580670ece1a0c0c5817702ea09040ab83091485019e10c821b045209340bb8129148501660bd900100d60aac02c818b096a1a0c0bc87670f3d01660bb817505d600ae30e820b09e1008e015802303560924463857d00ce18043fc85b10c8218f4231809b03dd014612d83e108ee016422087f1118100ae011801300a201ec414802a80a306ac0ce81a304921804068857d0b120e4c33f805108c60be420386b700e219ac13a80a116120c8203dc02300cf20a480040518c0216241c9867f08c6101c03886bb0a3a19ac24c81648047008c7ea80510046004c029cf9d01c638f40078c6a80a33f34011c0510b0e03442be801302f6008c0338ff3152e0fdc07090dd0aee00543ca850b0d1e014a033c02300a2161c2be806721ba406c6ea893b11c61d4c74e87990efe0f64642808b001e394a033cff3004701ec02885870afa01f401180e321ba005400680671809008e028807d0b0e15f41088023200a096c23b80590f361fc44a98653070219d42e581a318f1008e2c380d10afa181c35b806b018e008c27885e90bee0ff405f90d505f619ac3408103093501f603d805100fa161c2be90dd00ce038c044ce5f001e326a03ec07b00a215f4108807d200a0f8402c879b12a60d340968dca80fb161c068857d0d6e01ac063802309e201dc2f485f707fe02fc29b90d505f501ee02880131f66161c2be801300e643740338fc280e7004c7d4405380a617d42f481a907ae07940ab406b8d6e181c4ba80e702f1008e068857d0616041404f802302e90146028806b1fae01cc7e780e30fd501ce0098f9e80d701ac80b857d2002019c81d406b8afa051a028c57d2002051c028406780b21be2028c013005700646f2903b11c63a9200cc4ef114a1dfc56c84030a7e154c4f3401380560154009828f00cd004e01580550026009401780510801004e00c8013005604d403e80911f1d006601581351ef2004e03e801900fa004c026c091086d004e035807d0056004c026817b014a31dc5f08c7d18ea052400e807a80d701f4009807318fd013603e807302f600ac052806b009a0222035c38f0b16034449684610d0e1ebc0ce8013003a431c444814f083e092c23385830dae08343568729059e1af403585e706020c2c34c408980fa05ec01580a500e6053c44480d90d3e00742c185af035101f6015805100fa0c9c04481611fc102260288c6a80fb01447e64073805601442c1828b0b9e3f82028c02b00aa01cc01581350b06014403e808901be0f2404780cb1899023e2aa8144811302ec0154051805601540378089064e023c0284089805601540bd80890afe11a410a863f014a10740178f050cbe18d41514089823a00ac03e80cd0112003463a802b00fa0334044800d095631fc01585830b9e31ea044c58309de22943bf8ad907920f641fa808909e6125c1258115070203b415582c10c4207aa066c02b019a03d208ec02b01eb015403740cd80fa033407a8015023a0844015813302c2321208ec1430956084415a813301c2397c266883681eb0144066c58306ca00ac04780df024a051c1e483c50196092c06681f107a5023e07a802a80fb00ac03e808f0fea015401280bb826a160c80085cf06ca05647f9408f82f600ac02a8025014a023c09a80bb189a05847c740bb80560154012817b014a023c0158055004a04d47bc40a58c02029405d408f80560154012816d011e056c015816d011e0154012811d02c2052a08ecbe309562fb2047c16d00fa00ac02a80250b060d940bd803f03ba04f445283c50efe0f241ec811d02d205841f980210636125c26483810eea1eb4126808e82d300ac02a8169004904f609e816d8056015401285830b9e01f41b29001114a0f1409284030efd04f6015805500a2009205dc4690066036a03ec02b00aa009409a80bb00fa0c9c7bc40bb80560154012807d017604f4193815a827b0c9c05c8e9a8177015401285830b9e40040a090dc80a301447f9407d805601f402a8025026a02ec019810b02c2049409940bb817600ac02a8025026a313205dc02b00fa015401280bb027a05840b4c1350265058608584e30aae154c01983f30d7a07fc475413d817604f45f1802b00aa00942558de8829737bc2558dd6827b00ac02a8025017604f40a1cea909563a7209ec0bb11c6326a05dc02b00fa0154012817b029602ec092810b8b06042a092c6070aa6138c35c88ea817700ac02a80250056160c2e78c9680fb04f405d802b00aa009409a85831d363ddc6cf8c4700663df47bd85cf1efe01f4092413d8056015401285830286058474d813d001e238c3d38e4c82c33a6c09e802b00aa00942c185cf001e1e9c724413d80563a6c02a80250b0604f40a1cdcd1b8e173c0a1413d91c6))) (q (q (ReplayFast.packedGroup 6 0x2c02fc0190756401a023c0490016011c00c8c1917de238c6548add1945015e4719042808f002c0bd801f007213ac0108a77008e0eec2b383e508ae146406b810e808f00e40c3400b80a6015c00f80190102011c00c803501fe003c7f3800b0032410473087b92055011e023805780324072029c01900a3004c7e2404980323e52023c01900263f1400c80351f2a007c00c80e3006f003c730403580323272018c23b0ae6088c112830902460ae407e80cf00f21a4c867402d82460b1c2cd402b848e072c0bc401fa00e006600c816f0032004c00f811f04760b842dd82bf00563ea401c8fcd0c66057c1a2883b18f21a4c32c8265200a0a54723402b803e006417082bf047618cc08f8571057a16ec18c860d0072057c009851502560a5c26286e900e211047e690011f520c5c003883b070e03742a380c10d220f642fc85e0803f007c7bc802b0562372a015c02b00e600642c0857d200200b42b8803902f601a40848e9b0172017c035402d803218340af883b062e001c018816a805700ac00fc01f003100ae0bd80190c1a400442e85cf006a00ac016885d0b9e3df47bf8f77052a1664710402da00200ac0098f64805700ac00c885d0b9e05ec3068035130600dc236804704b6179400c885d012e006442e860d0b9e05ec01a8983006e011c12d846d0212372401681dd03da003c0d24047930611b44ce84411ffa01240888109001a31fa01bc46d00263e9c7d68faf18b205240068dac8057173c015804702f60064306885d0b9e00d474d82b5006e096c46e88e320f61d9c3b6876503b6414482787310f1a1c342388995031605dc114804d070e1f040d9846d08fa0a0c404844108a21334060827b0f7e041c3e4840516da1414078404d812e372201bc5cf200900ae009802b001a316201ac45d0686092432080db01d22142015ce9b0ab636b200ec00701ed006600e8051003a3f540bd80191346177c307823b04461ddc15f857d006a00741559017005600dc2dd804d201d00ae1fb849d005501361c38e9d008209340bd8dd503ba1f3c3ba874f07b21d7c08c8c850386014c2658692806f004c7d94035803a3fca00cc01d00323e1200ec01d009a021a00ec01d006a08ec3bb80371d26183c11d8223049a177c4d182bf0556002c2dd80411fc23f347f1844718d600346df81dd0f9e1d4c3a7908b0f9a1d7c2178d150386133400781c50bae064201bc0350bbe15f411d8777003a002c01b8ea11d4e0e1c16c89311bfa11dc33c8ea8806f177c2be800b006e003400a8c99191a1ee460040378c1e177c11d8223049a15f4005815f006e015c1c3806508f20b6415788b680cb09340bd8d511cb639740ee84470eea09841ec81191cbd015e45e83731bb900de126857d001619e401b8387001e32641468c9a806f0dbc8148ddd088e024c3e74035806a00640068c4c806b007400c80370b0215f47c48f711f220e1c16c8034806f007400c817b00ae3e3c7c48f711b4a0e1c0ee85cf1f2611dc49887bb03da3e44220825f0c0200dc71340598492140c0614057803a00647c785871b4a1fe486e81dd1f223e4c223851b006b31340078e26803b00740098fbf01223ea2015c015096e0cec140401d803200740af801302f600ac2b98fbf1f521ffc036823b0b76268c11182bf00b2014c061800f01d606440ca80b1015a130402b803480b3004c62f4053822e1452015c0130bbe3daa00ec013005600742be8fbf093a3ea200ec01d1ed500ae0af801302f6014c7df858f21ba1ffc11d85bb027e08b4038819b02e60724015405382be004c0bd8fbf0b1e43743ff86790041007611d81508033006400e805189123fca00ec01900a2007402980e30122396a029c0510032004c0488fbe80a3021c00c401d803a006201bc24912aa036a011c0230a8d00b67228d1b000e02d2011c3d90cf5006601180190c02160446381ab0492081c0168fcd1fc204c428180c303a60ccc086402d803206ac0c58249118e16043008023002601440338053006e00b47f9901b132a1d44832850311ba030c74e84b5022500b61c38601005a186480285031cbe030c00a8d3b1bd2001c0324037a01e00dc81440538c02014c02c406780ce400202cc1312049014e1c3858f0d6e014c12682fb0cd611b433a89bb0f81014e0c083230e9611b438580a680a316047df81311f863ecc01bc58100a1006600980191f9a014c7ea40198046006401b805900ee406c80c900f052a073a03bc0e30112096c23b8077070e16940f687670a0d01de0718e57204e00543c0808d1bb901667f9900504b611dc7fb8231200500de00c802300263f0c7d98fb71f8211dc0a48c5f001a36ca00cc023003200dc7e6849d1fc100de00c8023002600dc24e8fa91fe63fdc801838705b2040c7234037802640047df901701c6005472d40318076001c0014019804608440bd80191f9a3f8435b85cf006e3f842e7858f00260c5c7ce803b000e1bbc3b68c6b0062023a01bc05f0ac2104406984f100f617f200cc023042205ec02c8571003200dc35b805f09e201dc2f4806b0bfa175c03dc5f1041d017e19a80d50e460c2c091814d00be079a035c6b70c0e01dc2f482b707fe14dc2d34037802601ac800401980b2008c0af801300fa006404d8c5f062e001c01d8037000637546f380991bb900de35b85710c0e) (ReplayFast.packedGroup 6 0x1400b83e3000a0054048801718d6000c00380010b26008400d80910002160c54e84270b26007c00c90c90ed632646268c9b191a11dc33b87bd078a0f2418d824b005e29bc1b08a0d14060e0430d809d03ad008600280150122005c6358003000e00042c9876b0042326462f87b10ffa075a010cbe718be018450540178022000a00ac0030022325a003c0170005001605e80039e7a00a47ab8c391ea2000c00380051e4e1fd473b40059ea2000c0038cf3001a00ec21380151e4e39dc090844b00da3d540028f1e800f024461c8f571e6239dc17b802109de1dfc6c883d9007e00ac00781fb092a001c0918cf280073d440148023084e00540488c391e623d5c02080031d6a1dac7a9800f1c3601fc16c8f1f070e03fc7a540038012000c00781391c35008e7a88029084e00540488f2718723d5c79880231e3e43242c18eb5004a206418b83cb13c6003c1dc83d90ab2386a012cc39001a3644307822904460934015813908f204bc49e40239872003415a8f57084e00540908f5301223cc461c8041000a3d5486e85831d6a41ac39c8139005500167ab8427002a04847a980050b0615ec75a8f4b0e1e009a002c0911e6211dc21380150522046c01e8cf307920f140028023004a0d84125805b003d00a67a3816f1ead008e1d083ef003f1af4323401b8b060c9c0cc82ff148a10cc1f98028802b005400985930b223cc400a80390282007c2c9801b0b1e15c47aa8cf3000a00ec01e401f803e164c75a401f8b26007c7ab402187e613941dd401f802a0084011801f005a1af4085402d8aea0054016810a805f1e4c47487b4805b154c27188ea803f161c2c9801e8047006c01a858f0b263d0c23b85871e76008400a85750ae2055400f8f1d1e82008c3d4867108560974031402382aa3c7448a844106c20e0409d80628043164c61c401f806603e200dc0310026005600a802d003601547e2401b802a00b400580471d95005601680150036015480e401b805a002c012800d002a00b40058c24802b00b4005858f00360054004801f1859005600d802d0b1e00540058ef3001600bc78b40158042006c01680150b1e161c02a80ab206e0e1c011844106a21d1c3e9804c8043006c016800b0b22163c77280551fe1006e01685910b0e012400d800900aa15d4022818f0152049c0108f748037002c00d4049805a00542c9847700920e1c2a587bb0f221104836870b009a002c064404d88b2063c11485ad0cea158a024c02d0b0e01240058055005e3baa024c00b1ffe3c0c00486f9141632540068dea808f00b4005802f1dad01160058edd00aa3f7a016c5931e4e00c401a8039008e00542c785931eaa161c2c98f4b08ee164c2ba8571005a152c266879b01c2364401f8a0b008a002467980590049011e2c98f568073164c79e40358b22164c798402d88ee42842a54015802a00b4018c5931e8d00b600a802d0062164c79340318062164c7a940318b0e164c7a5858f0b260e1c16c852d1c3a003c61f402d8b26161c00a85910b1e15c47908f2f1e6e3cd42238f39005a3abc2ef8f1b0ee21d6c70a402d9e6a3cdc0048c33001a362401f81370e8500562c8800b002a00b476480551f4500b600a800b005a3b4c02a8fc8805b00542c3800b005a3b3402a8fbc805b0054005802d018a0092016c0150b1e01547e58055002a028c71c800f18c9005600a800b0b2200b477180551fdd00b6005858f0b0e00b478a802f1de100b6016838700aa063c82589f31cd2003c653402d80163bfc02a9034802b00b40188447002a00240c78035070e1f5c36e81b50f1500d62c8858f031e01547f885b718e6003c7204015801616440128193001600942c7838712620b6423b80151c2100c6005802d0b1e164c01880350192002c28b8055031e31d4811838712da0d443e94035870e002c01a8ff51dd219dc0518009031e16b472185f30fa60394114878d010500d6005802f2046002c0068025031e00241c3896d0faa1d2484282e88063002c2c88edb00aa3f62016c00b0b0e00b477b8055202900b62c3858f0b22002c0168025001a309a016c0551fbe015481b800908ee00b4004838b01e500b623b825f00ea0e2c026402b9872009e0078e1a804326c44b19056803f0034012401d809e3f9a00cc4bb04fa0d82005c03500160074170823b0c660c2408f8019003e00c416586d70396009c0b9401f802600647e2800b003a0b8411d86330612093400c801f05960b940b9818b03021d4c0458d3c803f0074005805f023d00760298049003e00740058019001a00841d5800f1cc237ac3d38eaa80430074005800d003200b401580211bd640f47558add00ad00b600c802d008e34f2016c00f003b0074024402189d600b200ec01d001600640098021007215c42be8fc5207a401c1fb8a9701c2137c0238d3d031a0574042824e808f001c03240398072011c029403982f6002c0108039003a00647308259035240f480383f7152e03842b08add00ba137c152845101da02bc1d880b3069603bc2ba86af0b96093a023c021008e0072032c0b51cc1011e0058019207a401c7308d3d07ee02543e684251d5500e60b381968043005400ec019200e0194023857d0ae6002c01c8019002605ec00e8021090e40f42b08567054a0f34207401d80723f147558c731a7a00748154065808e)) (q (ReplayFast.packedGroup 2 0x3c2c0018f9500263f14004800d1bd6077401f86ef0ea61d843e7824d000a34f40e388190096070a002d00700163c2c81e80031f2a004c7e28005205600346f58009007e1bbc3a987cf0b0e06148208561001e1a2c730901d04be02dc82140058012010c00e400380163c2c0288757006d00060018011193a) (ReplayFast.packedGroup 0 0x2000c02a800b00dd000e0008c9d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28715 : (runProg 6 (evenMask 217) (s28715,get4 s28715 0) p28715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h53 h57 h67 h74 h85 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s28715 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R (R (R (R Z7808 u37 37) u54 54) u55 55) u118 118),(R u1 Z4 1)⟩,⟨(R u96 Z1232 96),Z5834,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2027,(R (R (R Z6774 u4 4) u54 54) u118 118),Z2027,Z2027⟩,⟨(R u113 Z2924 113),Z7305,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z323 u3 3),Z5020,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1411,Z6114,Z1411,Z1411⟩,⟨Z2212,(R (R (R Z6862 u4 4) u37 37) u61 61),Z2212,Z2212⟩,⟨Z3086,(R (R Z7439 u54 54) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z638,Z5224,Z638,Z638⟩,⟨(R u32 Z1579 32),Z6422,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),(R Z6988 u55 55),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3341,Z7555,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5480,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z6644,Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z7092,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3617,(R (R Z7711 u37 37) u61 61),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z4745,Z7830,(R u67 Z139 67)⟩,⟨(R Z1302 u81 81),(R Z5954 u4 4),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2071 112),(R Z6797 u4 4),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2978,(R Z7345 u37 37),Z2978,Z2978⟩⟩,⟨⟨Z404,Z5069,Z404,Z404⟩,⟨(R u96 Z1451 96),Z6160,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2240,(R (R Z6879 u4 4) u55 55),Z2240,Z2240⟩,⟨(R (R Z3180 u54 54) u61 61),(R (R Z7474 u54 54) u118 118),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨(R Z697 u10 10),Z5260,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1629 32),Z6512,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),(R Z7013 u37 37),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,Z7588,Z3433,Z3433⟩⟩,⟨⟨Z1030,Z5575,Z1030,Z1030⟩,⟨Z1860,(R (R Z6682 u54 54) u118 118),Z1860,Z1860⟩,⟨Z2646,Z7121,Z2646,Z2646⟩,⟨Z3675,Z7739,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4803,(R (R (R Z7847 u54 54) u61 61) u118 118),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u74 Z1347 74),(R Z6006 u4 4),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2136,(R (R Z6817 u4 4) u61 61),Z2136,Z2136⟩,⟨Z2996,(R Z7369 u61 61),Z2996,Z2996⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5127,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1508,(R Z6280 u55 55),Z1508,Z1508⟩,⟨(R u112 Z2279 112),(R Z6897 u55 55),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3253,(R Z7514 u37 37),Z3253,Z3253⟩⟩,⟨⟨Z749,Z5300,Z749,Z749⟩,⟨(R u96 Z1655 96),Z6564,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),Z7053,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3467,(R Z7609 u37 37),Z3467,Z3467⟩⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),Z5671,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨(R Z1946 u37 37),(R Z6722 u4 4),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2673,(R Z7141 u55 55),Z2673,Z2673⟩,⟨Z3758,(R (R Z7760 u54 54) u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4904,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1383,Z6050,Z1383,Z1383⟩,⟨(R u74 Z2177 74),(R (R Z6844 u4 4) u55 55),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3042,(R (R (R Z7391 u54 54) u61 61) u118 118),Z3042,Z3042⟩⟩,⟨⟨(R Z590 u4 4),Z5167,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1535 32),(R (R Z6330 u54 54) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,Z6943,Z2333,Z2333⟩,⟨Z3318,(R Z7535 u55 55),Z3318,Z3318⟩⟩,⟨⟨Z894,Z5360,Z894,Z894⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R (R Z6609 u37 37) u54 54) u118 118),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2479 112),Z7073,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3524,(R Z7632 u61 61),Z3524,Z3524⟩⟩,⟨⟨Z1181,Z5745,Z1181,Z1181⟩,⟨(R (R Z2001 u37 37) u55 55),(R (R Z6740 u4 4) u37 37),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R Z2834 u117 117),Z7160,(R Z2834 u117 117),(R Z2834 u117 117)⟩,⟨Z3831,(R (R (R Z7787 u54 54) u55 55) u118 118),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3875,(R (R Z7813 u37 37) u55 55),(R u1 Z45 1)⟩,⟨(R u96 Z1241 96),Z5857,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),(R Z6783 u4 4),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2933 113),(R Z7312 u37 37),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u67 Z344 67),Z5053,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1420 32),Z6128,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2223,(R Z6866 u4 4),Z2223,Z2223⟩,⟨Z3103,Z7446,Z3103,Z3103⟩⟩,⟨⟨(R Z644 u9 9),Z5236,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1599 96),(R (R Z6432 u54 54) u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),(R Z6993 u37 37),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3388,(R (R Z7559 u54 54) u118 118),Z3388,Z3388⟩⟩,⟨⟨(R Z984 u81 81),Z5523,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1843 u4 4),(R Z6652 u61 61),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2603 113),Z7098,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3632,(R (R Z7718 u54 54) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4758,(R (R Z7835 u54 54) u118 118),(R u67 Z176 67)⟩,⟨Z1307,(R Z5966 u4 4),Z1307,Z1307⟩,⟨Z2084,(R (R (R Z6801 u4 4) u54 54) u118 118),Z2084,Z2084⟩,⟨Z2984,Z7351,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z501 74),Z5077,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1458 96),(R Z6168 u61 61),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),(R (R Z6883 u4 4) u61 61),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3190,(R (R Z7481 u54 54) u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u74 Z715 74),Z5264,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1643 96),Z6526,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),(R (R Z7017 u54 54) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3439,(R Z7593 u55 55),Z3439,Z3439⟩⟩,⟨⟨Z1037,Z5585,Z1037,Z1037⟩,⟨Z1867,(R Z6692 u55 55),Z1867,Z1867⟩,⟨(R (R Z2650 u50 50) u51 51),Z7125,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3699,(R (R (R Z7743 u37 37) u54 54) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z260,Z4839,(R (R Z7851 u55 55) u61 61),Z260⟩,⟨(R u74 Z1353 74),(R (R Z6016 u4 4) u55 55),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2159 u10 10),(R Z6832 u4 4),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3005,(R (R Z7373 u37 37) u55 55),Z3005,Z3005⟩⟩,⟨⟨(R u67 Z543 67),Z5138,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1515,(R Z6290 u61 61),Z1515,Z1515⟩,⟨(R u112 Z2286 112),Z6918,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3261,Z7522,Z3261,Z3261⟩⟩,⟨⟨Z774,Z5306,Z774,Z774⟩,⟨Z1712,(R (R Z6581 u54 54) u118 118),Z1712,Z1712⟩,⟨(R u48 Z2461 48),Z7058,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3496,Z7616,Z3496,Z3496⟩⟩,⟨⟨Z1133,Z5695,Z1133,Z1133⟩,⟨Z1955,(R (R (R Z6726 u4 4) u54 54) u118 118),Z1955,Z1955⟩,⟨Z2677,(R Z7146 u37 37),Z2677,Z2677⟩,⟨Z3762,(R Z7767 u61 61),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z300,Z4916,Z300,Z300⟩,⟨Z1395,Z6074,Z1395,Z1395⟩,⟨(R u74 Z2182 74),(R Z6850 u4 4),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3046,(R Z7396 u61 61),Z3046,Z3046⟩⟩,⟨⟨(R u74 Z605 74),Z5186,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1549 96),(R Z6346 u61 61),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,(R (R Z6954 u54 54) u118 118),Z2338,Z2338⟩,⟨Z3323,(R Z7539 u37 37),Z3323,Z3323⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5376,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6614 u37 37) u55 55),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z7078 u55 55),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3557,Z7691,Z3557,Z3557⟩⟩,⟨⟨(R Z1196 u85 85),Z5760,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2009,(R (R Z6744 u4 4) u55 55),Z2009,Z2009⟩,⟨(R Z2839 u117 117),(R (R Z7165 u54 54) u118 118),(R Z2839 u117 117),(R Z2839 u117 117)⟩,⟨Z3852,(R Z7792 u55 55),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3879,(R Z7819 u55 55),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1254,Z5870,Z1254,Z1254⟩,⟨(R u48 Z2048 48),(R (R (R Z6788 u4 4) u54 54) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2939 113),Z7318,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z357,Z5061,Z357,Z357⟩,⟨(R u32 Z1430 32),(R Z6140 u37 37),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2229,(R Z6871 u4 4),Z2229,Z2229⟩,⟨Z3147,Z7455,Z3147,Z3147⟩⟩,⟨⟨(R Z668 u69 69),Z5249,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1603 96),Z6444,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),(R Z6997 u55 55),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3394,(R (R Z7563 u55 55) u61 61),Z3394,Z3394⟩⟩,⟨⟨(R Z1014 u4 4),Z5537,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1848,Z6664,Z1848,Z1848⟩,⟨(R u113 Z2613 113),(R (R Z7102 u54 54) u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3642,(R (R Z7724 u54 54) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z186,Z4773,(R (R Z7839 u55 55) u61 61),Z186⟩,⟨(R Z1330 u10 10),(R Z5986 u4 4),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6808 u4 4),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2988,Z7356,Z2988,Z2988⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5097,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1478,Z6254,Z1478,Z1478⟩,⟨(R u48 Z2255 48),Z6888,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,(R Z7493 u37 37),Z3211,Z3211⟩⟩,⟨⟨Z736,Z5269,Z736,Z736⟩,⟨(R u96 Z1647 96),(R Z6537 u37 37),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),(R Z7023 u55 55),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3447,(R (R Z7600 u54 54) u118 118),Z3447,Z3447⟩⟩,⟨⟨(R u21 Z1044 21),Z5649,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1899,Z6704,Z1899,Z1899⟩,⟨Z2663,Z7131,Z2663,Z2663⟩,⟨Z3706,Z7748,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z265,Z4848,Z265,Z265⟩,⟨Z1368,(R Z6024 u4 4),Z1368,Z1368⟩,⟨(R u74 Z2166 74),(R Z6836 u4 4),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7377,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u67 Z547 67),Z5143,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1520 32),Z6307,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2308,Z6926,Z2308,Z2308⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7527 u55 55),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5330,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6588 u55 55),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R (R Z7063 u54 54) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3503,(R (R (R Z7623 u54 54) u55 55) u118 118),Z3503,Z3503⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5704,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z1971 u118 118),(R (R Z6730 u4 4) u61 61),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2818,(R (R Z7151 u37 37) u61 61),Z2818,Z2818⟩,⟨Z3794,(R Z7774 u37 37),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z309,Z4932,Z309,Z309⟩,⟨Z1402,(R Z6086 u55 55),Z1402,Z1402⟩,⟨Z2197,(R Z6854 u4 4),Z2197,Z2197⟩,⟨Z3050,Z7408,Z3050,Z3050⟩⟩,⟨⟨Z618,Z5203,Z618,Z618⟩,⟨(R u96 Z1559 96),Z6374,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2343,Z6962,Z2343,Z2343⟩,⟨Z3327,(R Z7543 u37 37),Z3327,Z3327⟩⟩,⟨⟨Z927,Z5405,Z927,Z927⟩,⟨(R u67 Z1798 67),(R Z6623 u37 37),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u113 Z2506 113),Z7084,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3564,(R (R Z7700 u54 54) u118 118),Z3564,Z3564⟩⟩,⟨⟨(R u32 Z1209 32),Z5785,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,(R Z6764 u4 4),Z2016,Z2016⟩,⟨(R Z2865 u55 55),(R (R Z7169 u55 55) u61 61),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3857,(R Z7796 u61 61),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3884,(R (R Z7824 u54 54) u118 118),(R u67 (R u65 Z127 65) 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5883,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),(R (R Z6792 u4 4) u61 61),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,Z7325,Z2962,Z2962⟩⟩,⟨⟨Z392,Z5065,Z392,Z392⟩,⟨(R u96 Z1444 96),(R (R Z6150 u54 54) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,(R (R (R Z6875 u4 4) u54 54) u118 118),Z2236,Z2236⟩,⟨(R Z3155 u117 117),Z7459,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z679,Z5255,Z679,Z679⟩,⟨(R u96 Z1607 96),Z6500,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),(R Z7009 u37 37),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3424,Z7578,Z3424,Z3424⟩⟩,⟨⟨Z1019,Z5548,Z1019,Z1019⟩,⟨Z1856,(R (R (R Z6674 u54 54) u55 55) u118 118),Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R Z7106 u61 61),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3649,(R (R Z7729 u55 55) u61 61),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4778,(R (R (R Z7843 u54 54) u55 55) u118 118),(R u1 Z199 1)⟩,⟨(R u74 Z1339 74),(R Z5996 u4 4),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z6813 u4 4) u54 54) u118 118),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2992,(R Z7361 u61 61),Z2992,Z2992⟩⟩,⟨⟨Z518,Z5109,Z518,Z518⟩,⟨Z1498,Z6272,Z1498,Z1498⟩,⟨(R u112 Z2269 112),(R Z6893 u37 37),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3249,Z7498,Z3249,Z3249⟩⟩,⟨⟨Z741,Z5287,Z741,Z741⟩,⟨(R u96 Z1651 96),Z6544,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),(R (R Z7028 u54 54) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3455,(R Z7604 u61 61),Z3455,Z3455⟩⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z5660,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6716 u4 4),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2669,Z7135,Z2669,Z2669⟩,⟨Z3733,(R Z7755 u55 55),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z288,Z4875,Z288,Z288⟩,⟨Z1374,Z6038,Z1374,Z1374⟩,⟨Z2170,(R (R Z6840 u4 4) u37 37),Z2170,Z2170⟩,⟨Z3032,(R Z7384 u55 55),Z3032,Z3032⟩⟩,⟨⟨(R u67 Z558 67),Z5147,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1531 32),(R Z6318 u37 37),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,Z6937,Z2328,Z2328⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7531 u37 37),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5352,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1750,(R Z6598 u61 61),Z1750,Z1750⟩,⟨(R u112 Z2475 112),Z7068,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3510,(R Z7627 u55 55),Z3510,Z3510⟩⟩,⟨⟨Z1148,Z5727,Z1148,Z1148⟩,⟨Z1977,(R Z6735 u4 4),Z1977,Z1977⟩,⟨Z2830,Z7155,Z2830,Z2830⟩,⟨Z3827,(R Z7781 u61 61),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z316,Z4998,Z316,Z316⟩,⟨Z1407,Z6094,Z1407,Z1407⟩,⟨Z2204,(R (R (R (R Z6858 u4 4) u37 37) u54 54) u118 118),Z2204,Z2204⟩,⟨Z3075,(R Z7419 u55 55),Z3075,Z3075⟩⟩,⟨⟨Z628,Z5213,Z628,Z628⟩,⟨(R u32 Z1574 32),Z6410,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),(R Z6984 u37 37),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3333,(R (R Z7547 u54 54) u118 118),Z3333,Z3333⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5419,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1808,(R (R Z6634 u54 54) u118 118),Z1808,Z1808⟩,⟨(R u113 Z2550 113),Z7088,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3613,(R (R (R Z7707 u37 37) u54 54) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u32 Z1218 32),Z5806,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2020,(R Z6769 u4 4),Z2020,Z2020⟩,⟨Z2876,Z7298,Z2876,Z2876⟩,⟨Z3861,(R (R Z7804 u37 37) u55 55),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3868,(R (R (R Z7809 u37 37) u54 54) u118 118),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1235 96),Z5840,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2028,(R Z6776 u4 4),Z2028,Z2028⟩,⟨(R u113 Z2927 113),Z7309,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z326 u3 3),Z5028,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1412,Z6116,Z1412,Z1412⟩,⟨Z2217,(R Z6863 u4 4),Z2217,Z2217⟩,⟨Z3087,(R Z7440 u55 55),Z3087,Z3087⟩⟩,⟨⟨(R Z639 u9 9),Z5225,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1580 32),Z6424,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),Z6989,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3375,(R Z7556 u61 61),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5505,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1819,Z6646,Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z7093,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3618,Z7712,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z4751,(R Z7832 u61 61),(R u67 Z172 67)⟩,⟨(R (R Z1304 u73 73) u81 81),(R Z5956 u4 4),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2074 112),(R (R Z6798 u4 4) u37 37),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2979,Z7346,Z2979,Z2979⟩⟩,⟨⟨Z405,Z5070,Z405,Z405⟩,⟨(R u96 Z1452 96),Z6162,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2241,(R (R (R Z6880 u4 4) u55 55) u61 61),Z2241,Z2241⟩,⟨(R Z3181 u61 61),(R Z7475 u55 55),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R u74 Z702 74),Z5261,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1633 32),(R (R Z6516 u54 54) u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2406 48),(R Z7014 u37 37),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,(R Z7589 u37 37),Z3434,Z3434⟩⟩,⟨⟨Z1031,Z5576,Z1031,Z1031⟩,⟨Z1863,(R (R Z6684 u54 54) u118 118),Z1863,Z1863⟩,⟨Z2647,Z7122,Z2647,Z2647⟩,⟨Z3680,(R Z7740 u61 61),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z247,Z4814,(R (R (R Z7848 u54 54) u61 61) u118 118),Z247⟩,⟨Z1348,(R Z6008 u4 4),Z1348,Z1348⟩,⟨Z2138,(R Z6829 u4 4),Z2138,Z2138⟩,⟨Z2997,(R Z7370 u37 37),Z2997,Z2997⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5132,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1511,Z6284,Z1511,Z1511⟩,⟨(R u112 Z2280 112),Z6898,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3254,(R (R Z7517 u54 54) u118 118),Z3254,Z3254⟩⟩,⟨⟨Z771,Z5303,Z771,Z771⟩,⟨(R u96 Z1656 96),Z6574,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2453,Z7054,Z2453,Z2453⟩,⟨Z3488,(R Z7610 u37 37),Z3488,Z3488⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5681,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R Z1948 u37 37) u54 54),(R (R Z6723 u4 4) u37 37),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2674,Z7142,Z2674,Z2674⟩,⟨Z3759,(R (R Z7761 u54 54) u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4909,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1388,Z6058,Z1388,Z1388⟩,⟨(R u74 Z2178 74),(R Z6846 u4 4),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3043,(R Z7393 u55 55),Z3043,Z3043⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5183,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1546 96),(R Z6334 u55 55),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2335,Z6948,Z2335,Z2335⟩,⟨Z3319,Z7536,Z3319,Z3319⟩⟩,⟨⟨Z897,Z5362,Z897,Z897⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R Z6610 u37 37) u54 54) u118 118),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2480 112),Z7075,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3536,Z7688,Z3536,Z3536⟩⟩,⟨⟨Z1192,Z5746,Z1192,Z1192⟩,⟨Z2004,(R Z6741 u4 4),Z2004,Z2004⟩,⟨(R Z2835 u117 117),Z7161,(R Z2835 u117 117),(R Z2835 u117 117)⟩,⟨Z3832,(R (R Z7788 u54 54) u118 118),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z3876,(R (R Z7816 u37 37) u61 61),(R (R Z61 u4 4) u10 10)⟩,⟨(R u96 Z1242 96),Z5859,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),(R Z6784 u4 4),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2934 113),(R (R Z7315 u54 54) u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u67 Z345 67),Z5058,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u32 Z1424 32),Z6130,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2226,(R Z6867 u4 4),Z2226,Z2226⟩,⟨Z3104,(R (R Z7448 u54 54) u118 118),Z3104,Z3104⟩⟩,⟨⟨Z654,Z5242,Z654,Z654⟩,⟨(R u96 Z1600 96),(R Z6434 u55 55),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),Z6994,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3390,(R (R (R Z7560 u54 54) u61 61) u118 118),Z3390,Z3390⟩⟩,⟨⟨Z989,Z5524,Z989,Z989⟩,⟨Z1845,(R (R Z6656 u54 54) u118 118),Z1845,Z1845⟩,⟨(R u113 Z2604 113),(R Z7099 u37 37),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3633,(R Z7719 u55 55),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4763,(R (R (R Z7836 u54 54) u61 61) u118 118),(R u67 Z177 67)⟩,⟨Z1309,(R Z5970 u4 4),Z1309,Z1309⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6802 u4 4) u55 55),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2985,Z7353,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z504 74),Z5083,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1466,Z6234,Z1466,Z1466⟩,⟨(R u48 Z2249 48),Z6885,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3191,(R (R (R Z7482 u54 54) u61 61) u118 118),Z3191,Z3191⟩⟩,⟨⟨Z721,Z5265,Z721,Z721⟩,⟨(R u96 Z1644 96),Z6528,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),(R Z7018 u55 55),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3443,Z7595,Z3443,Z3443⟩⟩,⟨⟨Z1039,Z5597,Z1039,Z1039⟩,⟨Z1868,(R Z6694 u55 55),Z1868,Z1868⟩,⟨(R (R Z2651 u50 50) u51 51),Z7128,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3701,(R (R Z7744 u37 37) u55 55),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z261,Z4840,(R Z7852 u61 61),Z261⟩,⟨Z1355,(R Z6018 u4 4),Z1355,Z1355⟩,⟨(R Z2162 u10 10),(R Z6833 u4 4),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3006,(R Z7374 u37 37),Z3006,Z3006⟩⟩,⟨⟨Z544,Z5140,Z544,Z544⟩,⟨(R Z1516 u85 85),(R Z6292 u61 61),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2287 112),Z6922,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3262,(R Z7523 u37 37),Z3262,Z3262⟩⟩,⟨⟨Z775,Z5309,Z775,Z775⟩,⟨Z1723,(R (R Z6582 u54 54) u118 118),Z1723,Z1723⟩,⟨(R u48 Z2462 48),Z7059,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3498,(R (R Z7618 u54 54) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z1138,Z5696,Z1138,Z1138⟩,⟨Z1957,(R (R Z6727 u4 4) u55 55),Z1957,Z1957⟩,⟨Z2678,(R (R (R Z7147 u37 37) u54 54) u118 118),Z2678,Z2678⟩,⟨Z3763,(R Z7768 u61 61),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z303,Z4925,Z303,Z303⟩,⟨Z1397,Z6076,Z1397,Z1397⟩,⟨Z2183,(R (R (R Z6851 u4 4) u54 54) u118 118),Z2183,Z2183⟩,⟨Z3047,Z7402,Z3047,Z3047⟩⟩,⟨⟨(R u74 Z606 74),Z5189,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1556 96),(R Z6348 u61 61),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,(R Z6955 u55 55),Z2339,Z2339⟩,⟨Z3324,(R Z7540 u37 37),Z3324,Z3324⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5381,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6616 u37 37) u55 55),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z7079,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3559,(R (R Z7692 u54 54) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R Z1198 u85 85),Z5775,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2010,(R Z6745 u4 4),Z2010,Z2010⟩,⟨Z2840,(R (R (R Z7166 u54 54) u61 61) u118 118),Z2840,Z2840⟩,⟨Z3854,(R (R Z7793 u55 55) u61 61),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3880,Z7821,(R u67 (R u65 Z118 65) 67)⟩,⟨Z1255,Z5871,Z1255,Z1255⟩,⟨(R u48 Z2050 48),(R (R Z6789 u4 4) u55 55),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,Z7322,Z2946,Z2946⟩⟩,⟨⟨Z377,Z5062,Z377,Z377⟩,⟨(R u32 Z1431 32),Z6142,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2230,(R Z6872 u4 4),Z2230,Z2230⟩,⟨Z3150,(R (R Z7456 u54 54) u118 118),Z3150,Z3150⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5252,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1604 96),(R Z6448 u61 61),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),Z6999,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3395,Z7564,Z3395,Z3395⟩⟩,⟨⟨(R Z1015 u4 4),Z5543,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1850,Z6666,Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R Z7103 u55 55),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3644,(R (R Z7725 u54 54) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z187,Z4774,Z7840,Z187⟩,⟨(R Z1333 u10 10),(R Z5990 u4 4),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2110,(R Z6809 u4 4),Z2110,Z2110⟩,⟨Z2989,(R (R Z7357 u54 54) u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5100,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u21 Z1480 21),Z6258,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2259 48),Z6890,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3235 u55 55) u61 61),Z7495,(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨Z737,Z5272,Z737,Z737⟩,⟨(R u96 Z1648 96),(R Z6538 u37 37),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),Z7024,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3451,(R Z7601 u55 55),Z3451,Z3451⟩⟩,⟨⟨(R u21 Z1045 21),Z5657,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6712 u61 61),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2664,(R (R Z7132 u54 54) u118 118),Z2664,Z2664⟩,⟨Z3708,(R (R Z7749 u54 54) u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z267,Z4854,Z267,Z267⟩,⟨Z1370,(R (R Z6026 u4 4) u61 61),Z1370,Z1370⟩,⟨Z2167,(R Z6837 u4 4),Z2167,Z2167⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7378 u54 54) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z548,Z5144,Z548,Z548⟩,⟨(R u32 Z1521 32),Z6308,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2319 u37 37) u61 61),(R (R Z6927 u54 54) u118 118),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7528,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5334,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6592,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R Z7064 u55 55),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3505,(R (R Z7624 u54 54) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5706,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1972,(R Z6732 u4 4),Z1972,Z1972⟩,⟨Z2821,Z7152,Z2821,Z2821⟩,⟨Z3799,(R (R Z7775 u37 37) u61 61),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z310,Z4933,Z310,Z310⟩,⟨Z1404,(R Z6088 u55 55),Z1404,Z1404⟩,⟨Z2200,(R (R Z6855 u4 4) u61 61),Z2200,Z2200⟩,⟨Z3051,Z7413,Z3051,Z3051⟩⟩,⟨⟨Z620,Z5208,Z620,Z620⟩,⟨(R u96 Z1560 96),(R (R Z6384 u54 54) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2344,(R (R Z6966 u54 54) u118 118),Z2344,Z2344⟩,⟨Z3328,(R Z7544 u37 37),Z3328,Z3328⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5414,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1799,(R (R Z6626 u37 37) u61 61),Z1799,Z1799⟩,⟨(R u113 Z2508 113),Z7085,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3566,Z7702,Z3566,Z3566⟩⟩,⟨⟨(R u32 Z1210 32),Z5787,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2017,(R Z6765 u4 4),Z2017,Z2017⟩,⟨(R Z2866 u54 54),Z7170,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3858,(R (R (R Z7798 u37 37) u54 54) u118 118),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3885,(R (R Z7825 u54 54) u118 118),(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5930,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),(R Z6793 u4 4),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,(R (R Z7327 u54 54) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z398,Z5066,Z398,Z398⟩,⟨(R u96 Z1445 96),(R Z6154 u55 55),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2237,(R (R (R Z6876 u4 4) u54 54) u118 118),Z2237,Z2237⟩,⟨(R Z3156 u117 117),(R (R (R Z7463 u37 37) u54 54) u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z680,Z5257,Z680,Z680⟩,⟨(R u96 Z1608 96),Z6506,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2402 48),(R Z7010 u37 37),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3427,Z7579,Z3427,Z3427⟩⟩,⟨⟨Z1027,Z5560,Z1027,Z1027⟩,⟨Z1857,(R (R (R Z6676 u54 54) u55 55) u118 118),Z1857,Z1857⟩,⟨Z2626,Z7118,Z2626,Z2626⟩,⟨Z3651,(R Z7733 u37 37),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4779,(R (R (R Z7844 u54 54) u55 55) u118 118),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u74 Z1341 74),(R (R Z5998 u4 4) u37 37),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6814 u4 4) u55 55),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2993,(R Z7362 u37 37),Z2993,Z2993⟩⟩,⟨⟨Z519,Z5110,Z519,Z519⟩,⟨Z1499,(R (R Z6274 u54 54) u118 118),Z1499,Z1499⟩,⟨(R u112 Z2273 112),Z6894,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3250,Z7499,Z3250,Z3250⟩⟩,⟨⟨Z742,Z5293,Z742,Z742⟩,⟨(R u96 Z1652 96),Z6548,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),(R (R Z7029 u54 54) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3456,(R Z7606 u37 37),Z3456,Z3456⟩⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),Z5666,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6717 u4 4),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2670,Z7138,Z2670,Z2670⟩,⟨Z3735,Z7757,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z289,Z4877,Z289,Z289⟩,⟨Z1375,Z6040,Z1375,Z1375⟩,⟨(R u74 Z2171 74),(R Z6841 u4 4),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3035,(R (R (R Z7388 u54 54) u55 55) u118 118),Z3035,Z3035⟩⟩,⟨⟨(R Z561 u73 73),Z5148,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1532 32),Z6322,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,Z6939,Z2329,Z2329⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7532,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5353,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1755,(R Z6600 u61 61),Z1755,Z1755⟩,⟨(R u112 Z2476 112),Z7069,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3512,(R Z7628 u55 55),Z3512,Z3512⟩⟩,⟨⟨(R u21 Z1159 21),Z5733,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1984,(R Z6737 u4 4),Z1984,Z1984⟩,⟨Z2831,Z7156,Z2831,Z2831⟩,⟨Z3828,(R (R Z7782 u54 54) u118 118),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z320,Z4999,Z320,Z320⟩,⟨Z1408,(R Z6098 u61 61),Z1408,Z1408⟩,⟨Z2205,(R (R (R Z6859 u4 4) u37 37) u55 55),Z2205,Z2205⟩,⟨Z3077,Z7421,Z3077,Z3077⟩⟩,⟨⟨Z632,Z5216,Z632,Z632⟩,⟨(R u32 Z1575 32),Z6414,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),Z6985,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3335,(R (R Z7552 u54 54) u118 118),Z3335,Z3335⟩⟩,⟨⟨Z936,Z5425,Z936,Z936⟩,⟨(R u67 Z1809 67),(R (R Z6636 u54 54) u118 118),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u113 Z2551 113),Z7089,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3614,(R (R Z7708 u37 37) u55 55),Z3614,Z3614⟩⟩,⟨⟨(R u32 Z1219 32),Z5813,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2021,(R (R Z6771 u4 4) u37 37),Z2021,Z2021⟩,⟨(R Z2890 u118 118),Z7300,(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3862,(R Z7805 u37 37),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z3873,(R (R (R Z7810 u37 37) u54 54) u118 118),(R u1 Z41 1)⟩,⟨(R u96 Z1236 96),Z5849,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,(R Z6777 u4 4),Z2030,Z2030⟩,⟨(R u113 Z2928 113),Z7310,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u67 Z332 67),Z5030,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u32 Z1414 32),Z6118,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2218,(R (R (R Z6864 u4 4) u54 54) u118 118),Z2218,Z2218⟩,⟨Z3100,Z7441,Z3100,Z3100⟩⟩,⟨⟨(R Z640 u9 9),Z5229,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1581 32),Z6428,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2363 48),Z6990,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3384,(R (R (R Z7557 u54 54) u55 55) u118 118),Z3384,Z3384⟩⟩,⟨⟨(R u67 Z972 67),Z5508,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1820,Z6648,Z1820,Z1820⟩,⟨(R Z2574 u118 118),Z7096,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3619,(R (R Z7713 u54 54) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4756,(R (R (R Z7833 u54 54) u55 55) u118 118),(R u67 Z173 67)⟩,⟨(R (R Z1305 u73 73) u81 81),(R Z5958 u4 4),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2076 112),(R Z6799 u4 4),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2982,Z7347,Z2982,Z2982⟩⟩,⟨⟨(R u74 Z497 74),Z5071,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1456 96),Z6164,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),(R Z6881 u4 4),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3182 u54 54) u61 61),(R (R (R Z7479 u54 54) u55 55) u118 118),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z706,Z5262,Z706,Z706⟩,⟨(R u32 Z1636 32),(R Z6518 u55 55),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),(R (R Z7015 u37 37) u61 61),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,Z7590,Z3436,Z3436⟩⟩,⟨⟨Z1034,Z5581,Z1034,Z1034⟩,⟨Z1865,(R (R (R Z6686 u54 54) u61 61) u118 118),Z1865,Z1865⟩,⟨Z2648,(R (R Z7123 u54 54) u118 118),Z2648,Z2648⟩,⟨Z3688,(R Z7741 u37 37),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z249,Z4816,(R Z7849 u55 55),Z249⟩,⟨(R u74 Z1349 74),(R (R (R Z6012 u4 4) u54 54) u118 118),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2141,(R Z6830 u4 4),Z2141,Z2141⟩,⟨Z2998,(R Z7371 u37 37),Z2998,Z2998⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5133,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1513 u85 85),Z6286,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2281 112),Z6899,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3255,(R Z7518 u55 55),Z3255,Z3255⟩⟩,⟨⟨Z772,Z5304,Z772,Z772⟩,⟨(R u96 Z1657 96),Z6576,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),Z7055,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3489,(R (R Z7611 u37 37) u61 61),Z3489,Z3489⟩⟩,⟨⟨Z1095,Z5692,Z1095,Z1095⟩,⟨Z1951,(R Z6724 u4 4),Z1951,Z1951⟩,⟨Z2675,(R Z7144 u61 61),Z2675,Z2675⟩,⟨Z3760,(R (R (R Z7762 u54 54) u61 61) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4910,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1389,Z6062,Z1389,Z1389⟩,⟨Z2179,(R (R Z6847 u4 4) u61 61),Z2179,Z2179⟩,⟨Z3044,(R (R Z7394 u55 55) u61 61),Z3044,Z3044⟩⟩,⟨⟨(R u74 Z593 74),Z5184,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1547 96),Z6340,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2336,Z6949,Z2336,Z2336⟩,⟨Z3320,Z7537,Z3320,Z3320⟩⟩,⟨⟨Z900,Z5368,Z900,Z900⟩,⟨Z1765,(R (R (R Z6611 u37 37) u54 54) u118 118),Z1765,Z1765⟩,⟨(R u112 Z2481 112),Z7076,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3553,(R Z7689 u37 37),Z3553,Z3553⟩⟩,⟨⟨Z1194,Z5749,Z1194,Z1194⟩,⟨Z2006,(R Z6742 u4 4),Z2006,Z2006⟩,⟨(R Z2836 u117 117),(R (R (R Z7163 u54 54) u55 55) u118 118),(R Z2836 u117 117),(R Z2836 u117 117)⟩,⟨Z3842,(R (R Z7789 u54 54) u118 118),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3877,(R (R Z7817 u37 37) u61 61),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u96 Z1245 96),Z5860,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),(R Z6786 u4 4),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2936 113),(R Z7316 u55 55),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z350 u69 69),Z5059,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1425 32),Z6132,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2227,(R (R (R Z6869 u4 4) u54 54) u118 118),Z2227,Z2227⟩,⟨Z3141,(R Z7449 u55 55),Z3141,Z3141⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5247,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),(R Z6436 u55 55),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),Z6995,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3392,(R Z7561 u55 55),Z3392,Z3392⟩⟩,⟨⟨Z990,Z5526,Z990,Z990⟩,⟨Z1846,(R Z6658 u55 55),Z1846,Z1846⟩,⟨(R u113 Z2605 113),Z7100,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3639,Z7721,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z184,Z4769,(R Z7837 u55 55),Z184⟩,⟨Z1312,(R Z5974 u4 4),Z1312,Z1312⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6804 u4 4),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2986,(R Z7354 u37 37),Z2986,Z2986⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5091,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1472,Z6244,Z1472,Z1472⟩,⟨(R u48 Z2253 48),Z6886,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3208 u118 118),(R Z7484 u55 55),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z724,Z5266,Z724,Z724⟩,⟨(R u96 Z1645 96),(R Z6532 u61 61),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),Z7020,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3445,(R Z7597 u37 37),Z3445,Z3445⟩⟩,⟨⟨Z1040,Z5603,Z1040,Z1040⟩,⟨Z1869,(R Z6696 u55 55),Z1869,Z1869⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7129 u37 37),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3703,(R Z7745 u37 37),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z262,Z4843,Z262,Z262⟩,⟨Z1360,(R Z6020 u4 4),Z1360,Z1360⟩,⟨Z2164,(R (R (R Z6834 u4 4) u54 54) u118 118),Z2164,Z2164⟩,⟨Z3009,(R Z7375 u37 37),Z3009,Z3009⟩⟩,⟨⟨Z545,Z5141,Z545,Z545⟩,⟨(R Z1517 u85 85),Z6294,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2295,Z6923,Z2295,Z2295⟩,⟨Z3264,Z7525,Z3264,Z3264⟩⟩,⟨⟨Z777,Z5312,Z777,Z777⟩,⟨Z1727,(R (R Z6584 u54 54) u118 118),Z1727,Z1727⟩,⟨(R u48 Z2466 48),Z7061,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3500,Z7620,Z3500,Z3500⟩⟩,⟨⟨(R Z1142 u85 85),Z5697,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1959,(R Z6728 u4 4),Z1959,Z1959⟩,⟨Z2679,(R (R Z7148 u37 37) u55 55),Z2679,Z2679⟩,⟨Z3764,(R (R (R Z7771 u37 37) u54 54) u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z304,Z4926,Z304,Z304⟩,⟨Z1399,Z6078,Z1399,Z1399⟩,⟨Z2189,(R (R Z6852 u4 4) u55 55),Z2189,Z2189⟩,⟨Z3048,(R (R Z7406 u54 54) u118 118),Z3048,Z3048⟩⟩,⟨⟨(R u74 Z607 74),Z5192,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1557 96),Z6362,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,Z6957,Z2340,Z2340⟩,⟨Z3325,(R (R (R Z7541 u37 37) u54 54) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5389,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1796,(R Z6619 u37 37),Z1796,Z1796⟩,⟨(R u112 Z2485 112),Z7080,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3560,(R Z7693 u55 55),Z3560,Z3560⟩⟩,⟨⟨Z1199,Z5776,Z1199,Z1199⟩,⟨Z2014,(R Z6746 u4 4),Z2014,Z2014⟩,⟨(R (R Z2862 u54 54) u55 55),(R Z7167 u55 55),(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩,⟨Z3855,Z7794,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3881,(R Z7822 u61 61),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5872,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2058 112),(R Z6790 u4 4),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,Z7323,Z2958,Z2958⟩⟩,⟨⟨(R Z378 u4 4),Z5063,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1432 32),Z6146,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,(R (R Z6873 u4 4) u61 61),Z2231,Z2231⟩,⟨(R Z3152 u117 117),(R Z7457 u55 55),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5253,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),Z6494,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),(R (R Z7004 u54 54) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3397,(R Z7565 u61 61),Z3397,Z3397⟩⟩,⟨⟨Z1016,Z5545,Z1016,Z1016⟩,⟨Z1852,Z6668,Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z7104,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3645,(R (R (R Z7726 u54 54) u61 61) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4775,(R Z7841 u61 61),(R Z193 u66 66)⟩,⟨Z1335,(R Z5992 u4 4),Z1335,Z1335⟩,⟨Z2115,(R Z6811 u4 4),Z2115,Z2115⟩,⟨Z2990,(R Z7358 u55 55),Z2990,Z2990⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5103,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u21 Z1483 21),Z6260,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2260 48),Z6891,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3236 u55 55),(R (R Z7496 u54 54) u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z738,Z5279,Z738,Z738⟩,⟨(R u96 Z1649 96),(R Z6539 u37 37),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),Z7025,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3452,Z7602,Z3452,Z3452⟩⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z5658,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6713 u4 4),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2665,(R Z7133 u55 55),Z2665,Z2665⟩,⟨Z3710,Z7752,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z272,Z4859,Z272,Z272⟩,⟨Z1371,Z6030,Z1371,Z1371⟩,⟨Z2168,(R (R Z6838 u4 4) u61 61),Z2168,Z2168⟩,⟨(R (R Z3025 u51 51) u57 57),Z7381,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u67 Z555 67),Z5145,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1522 32),Z6310,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,(R Z6928 u55 55),Z2326,Z2326⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7529,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5336,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6594,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z7065,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3506,(R (R Z7625 u54 54) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5707,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z1974 u118 118),(R Z6733 u4 4),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2822,(R (R Z7153 u54 54) u118 118),Z2822,Z2822⟩,⟨Z3800,(R (R Z7777 u54 54) u118 118),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z314,Z4940,Z314,Z314⟩,⟨Z1405,Z6089,Z1405,Z1405⟩,⟨Z2202,(R (R Z6856 u4 4) u37 37),Z2202,Z2202⟩,⟨Z3052,Z7416,Z3052,Z3052⟩⟩,⟨⟨Z621,Z5210,Z621,Z621⟩,⟨(R u96 Z1561 96),(R Z6386 u55 55),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2345,Z6982,Z2345,Z2345⟩,⟨Z3331,(R (R Z7545 u37 37) u61 61),Z3331,Z3331⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5416,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u67 Z1800 67),(R (R Z6628 u37 37) u61 61),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2512 113),Z7086,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,(R Z7704 u61 61),Z3572,Z3572⟩⟩,⟨⟨(R u32 Z1215 32),Z5788,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,(R Z6766 u4 4),Z2018,Z2018⟩,⟨Z2872,Z7294,Z2872,Z2872⟩,⟨Z3859,(R Z7801 u37 37),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3886,(R (R (R Z7826 u54 54) u61 61) u118 118),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1281,(R (R Z5934 u54 54) u118 118),Z1281,Z1281⟩,⟨(R u112 Z2067 112),(R Z6795 u4 4),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7330,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z401,Z5067,Z401,Z401⟩,⟨(R u96 Z1446 96),(R Z6156 u55 55),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2238,(R (R (R (R Z6877 u4 4) u54 54) u61 61) u118 118),Z2238,Z2238⟩,⟨(R Z3157 u117 117),(R (R Z7469 u54 54) u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z692 u10 10),Z5258,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1627 32),Z6508,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z7011 u37 37) u54 54) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3428,(R Z7580 u37 37),Z3428,Z3428⟩⟩,⟨⟨Z1028,Z5573,Z1028,Z1028⟩,⟨Z1858,(R (R Z6678 u54 54) u118 118),Z1858,Z1858⟩,⟨Z2628,Z7119,Z2628,Z2628⟩,⟨Z3656,(R (R Z7736 u54 54) u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4793,(R (R (R (R Z7845 u54 54) u55 55) u61 61) u118 118),(R u1 Z205 1)⟩,⟨Z1342,(R Z6002 u4 4),Z1342,Z1342⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6815 u4 4),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2994,(R (R Z7365 u54 54) u118 118),Z2994,Z2994⟩⟩,⟨⟨Z522,Z5116,Z522,Z522⟩,⟨Z1502,(R (R Z6276 u54 54) u118 118),Z1502,Z1502⟩,⟨(R u112 Z2274 112),Z6895,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3251,(R Z7500 u61 61),Z3251,Z3251⟩⟩,⟨⟨Z746,Z5298,Z746,Z746⟩,⟨(R u96 Z1653 96),(R (R Z6550 u54 54) u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7030 u54 54) u61 61) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3460,(R (R (R Z7607 u37 37) u54 54) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),Z5668,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨Z1924,(R Z6720 u4 4),Z1924,Z1924⟩,⟨Z2671,Z7139,Z2671,Z2671⟩,⟨Z3741,(R Z7758 u61 61),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z293,Z4900,Z293,Z293⟩,⟨Z1376,Z6042,Z1376,Z1376⟩,⟨(R u74 Z2172 74),(R Z6842 u4 4),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3037,(R (R Z7389 u54 54) u118 118),Z3037,Z3037⟩⟩,⟨⟨Z565,Z5156,Z565,Z565⟩,⟨(R u32 Z1533 32),Z6324,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2330,Z6940,Z2330,Z2330⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7533,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5357,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6602 u37 37),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2477 112),Z7071,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3514,(R (R Z7629 u55 55) u61 61),Z3514,Z3514⟩⟩,⟨⟨(R u21 Z1160 21),Z5743,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1995,(R Z6738 u4 4),Z1995,Z1995⟩,⟨Z2832,(R (R Z7158 u54 54) u118 118),Z2832,Z2832⟩,⟨Z3829,(R Z7783 u55 55),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5001,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1409,Z6108,Z1409,Z1409⟩,⟨Z2206,(R (R Z6860 u4 4) u37 37),Z2206,Z2206⟩,⟨Z3078,Z7435,Z3078,Z3078⟩⟩,⟨⟨Z633,Z5217,Z633,Z633⟩,⟨(R u32 Z1576 32),Z6416,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),Z6986,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3337,(R Z7553 u55 55),Z3337,Z3337⟩⟩,⟨⟨Z941,Z5453,Z941,Z941⟩,⟨(R u67 Z1811 67),(R Z6638 u55 55),(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u113 Z2552 113),(R (R Z7090 u54 54) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3615,(R Z7709 u37 37),Z3615,Z3615⟩⟩,⟨⟨(R u32 Z1221 32),Z5815,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2023,(R Z6772 u4 4),Z2023,Z2023⟩,⟨(R Z2892 u118 118),(R (R Z7302 u54 54) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3863,(R Z7806 u37 37),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z3874,(R (R (R (R Z7811 u37 37) u54 54) u61 61) u118 118),(R u1 Z42 1)⟩,⟨(R u96 Z1238 96),Z5851,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),(R Z6780 u4 4),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2930 113),Z7311,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u67 Z333 67),Z5043,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u32 Z1419 32),Z6120,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2219,(R (R Z6865 u4 4) u55 55),Z2219,Z2219⟩,⟨Z3101,Z7444,Z3101,Z3101⟩⟩,⟨⟨(R Z643 u9 9),Z5230,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z6430 u54 54) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),Z6992,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3385,(R (R Z7558 u54 54) u118 118),Z3385,Z3385⟩⟩,⟨⟨(R u67 Z979 67),Z5522,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1821,(R Z6650 u61 61),Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z7097,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3620,Z7716,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4757,(R (R Z7834 u54 54) u118 118),(R u67 Z175 67)⟩,⟨(R (R Z1306 u73 73) u81 81),(R Z5960 u4 4),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2083,(R Z6800 u4 4),Z2083,Z2083⟩,⟨Z2983,(R (R Z7348 u54 54) u118 118),Z2983,Z2983⟩⟩,⟨⟨(R u74 Z498 74),Z5072,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1457 96),(R Z6166 u61 61),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),(R (R Z6882 u4 4) u61 61),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3184 u54 54),(R (R Z7480 u54 54) u118 118),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u74 Z714 74),Z5263,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1642 32),(R Z6520 u55 55),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),Z7016,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,(R (R Z7592 u54 54) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z1036,Z5583,Z1036,Z1036⟩,⟨Z1866,(R (R (R Z6688 u54 54) u61 61) u118 118),Z1866,Z1866⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7124 u55 55),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3697,(R Z7742 u37 37),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z258,Z4820,(R (R Z7850 u55 55) u61 61),Z258⟩,⟨(R u74 Z1350 74),(R (R Z6014 u4 4) u55 55),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2144,(R (R Z6831 u4 4) u37 37),Z2144,Z2144⟩,⟨Z2999,(R (R (R Z7372 u37 37) u54 54) u118 118),Z2999,Z2999⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5137,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1514 u85 85),Z6288,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2285 112),Z6917,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3260,Z7520,Z3260,Z3260⟩⟩,⟨⟨Z773,Z5305,Z773,Z773⟩,⟨(R u96 Z1658 96),Z6580,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),Z7057,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3495,(R (R Z7613 u54 54) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u21 Z1101 21),Z5694,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1954,(R Z6725 u4 4),Z1954,Z1954⟩,⟨Z2676,(R Z7145 u37 37),Z2676,Z2676⟩,⟨Z3761,(R (R Z7765 u55 55) u61 61),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4915,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1390,Z6066,Z1390,Z1390⟩,⟨(R u74 Z2180 74),(R (R Z6848 u4 4) u37 37),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3045,Z7395,Z3045,Z3045⟩⟩,⟨⟨(R u74 Z595 74),Z5185,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1548 96),Z6342,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2337,(R Z6951 u37 37),Z2337,Z2337⟩,⟨Z3321,(R Z7538 u61 61),Z3321,Z3321⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5372,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z6612 u37 37) u54 54) u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R (R Z7077 u54 54) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3555,Z7690,Z3555,Z3555⟩⟩,⟨⟨(R Z1195 u85 85),Z5751,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2007,(R (R (R Z6743 u4 4) u54 54) u118 118),Z2007,Z2007⟩,⟨(R Z2837 u117 117),(R (R Z7164 u54 54) u118 118),(R Z2837 u117 117),(R Z2837 u117 117)⟩,⟨Z3849,(R (R (R Z7790 u54 54) u61 61) u118 118),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3878,(R (R Z7818 u54 54) u118 118),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u96 Z1247 96),Z5865,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),(R Z6787 u4 4),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2937 113),Z7317,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z356,Z5060,Z356,Z356⟩,⟨(R u32 Z1426 32),Z6134,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2228,(R (R Z6870 u4 4) u55 55),Z2228,Z2228⟩,⟨Z3143,Z7451,Z3143,Z3143⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5248,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),Z6442,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),(R (R Z6996 u54 54) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3393,(R Z7562 u55 55),Z3393,Z3393⟩⟩,⟨⟨Z993,Z5529,Z993,Z993⟩,⟨Z1847,(R Z6660 u55 55),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z7101,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3641,(R (R (R Z7723 u54 54) u55 55) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z185,Z4770,(R Z7838 u55 55),Z185⟩,⟨Z1316,(R Z5978 u4 4),Z1316,Z1316⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6807 u4 4),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2987,Z7355,Z2987,Z2987⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5092,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u21 Z1474 21),Z6252,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2254 48),Z6887,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3210 u118 118),Z7492,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z735,Z5267,Z735,Z735⟩,⟨(R u96 Z1646 96),Z6534,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),(R (R Z7022 u54 54) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3446,Z7599,Z3446,Z3446⟩⟩,⟨⟨Z1041,Z5624,Z1041,Z1041⟩,⟨Z1870,(R (R Z6700 u55 55) u61 61),Z1870,Z1870⟩,⟨Z2660,Z7130,Z2660,Z2660⟩,⟨Z3704,(R Z7746 u37 37),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z263,Z4846,Z263,Z263⟩,⟨Z1363,(R Z6022 u4 4),Z1363,Z1363⟩,⟨Z2165,(R (R Z6835 u4 4) u55 55),Z2165,Z2165⟩,⟨Z3018,(R (R Z7376 u37 37) u61 61),Z3018,Z3018⟩⟩,⟨⟨(R u67 Z546 67),Z5142,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R Z1518 u85 85),Z6305,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2302,(R Z6924 u37 37),Z2302,Z2302⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7526 u54 54) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5328,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6586 u55 55),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2467 48),Z7062,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3501,Z7621,Z3501,Z3501⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5702,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1963,(R Z6729 u4 4),Z1963,Z1963⟩,⟨Z2680,(R Z7150 u37 37),Z2680,Z2680⟩,⟨Z3793,(R (R Z7772 u37 37) u55 55),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z308,Z4931,Z308,Z308⟩,⟨Z1401,(R (R Z6084 u54 54) u118 118),Z1401,Z1401⟩,⟨Z2193,(R Z6853 u4 4),Z2193,Z2193⟩,⟨Z3049,(R Z7407 u55 55),Z3049,Z3049⟩⟩,⟨⟨Z616,Z5196,Z616,Z616⟩,⟨(R u96 Z1558 96),Z6366,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,Z6961,Z2341,Z2341⟩,⟨Z3326,(R (R Z7542 u37 37) u55 55),Z3326,Z3326⟩⟩,⟨⟨Z920,Z5404,Z920,Z920⟩,⟨Z1797,(R Z6620 u37 37),Z1797,Z1797⟩,⟨(R u112 Z2487 112),Z7082,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3561,Z7695,Z3561,Z3561⟩⟩,⟨⟨(R u32 Z1206 32),Z5778,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2015,(R (R Z6747 u4 4) u61 61),Z2015,Z2015⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7168 u55 55),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,⟨Z3856,(R Z7795 u61 61),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3882,(R (R (R Z7823 u54 54) u55 55) u118 118),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5879,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),(R Z6791 u4 4),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,(R Z7324 u37 37),Z2959,Z2959⟩⟩,⟨⟨(R Z379 u4 4),Z5064,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1440 96),Z6148,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,(R (R (R (R Z6874 u4 4) u54 54) u55 55) u118 118),Z2235,Z2235⟩,⟨(R Z3153 u117 117),Z7458,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z671,Z5254,Z671,Z671⟩,⟨(R u96 Z1606 96),Z6498,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),(R Z7008 u61 61),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3399,(R Z7566 u61 61),Z3399,Z3399⟩⟩,⟨⟨Z1017,Z5547,Z1017,Z1017⟩,⟨Z1854,(R Z6672 u61 61),Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z7105,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3647,(R Z7727 u55 55),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4776,(R Z7842 u61 61),(R u1 Z195 1)⟩,⟨(R u74 Z1336 74),(R Z5994 u4 4),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2130 u97 97),(R Z6812 u4 4),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2991,Z7360,Z2991,Z2991⟩⟩,⟨⟨Z512,Z5104,Z512,Z512⟩,⟨(R Z1489 u61 61),Z6268,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2261 48),Z6892,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3248,(R Z7497 u55 55),Z3248,Z3248⟩⟩,⟨⟨Z740,Z5284,Z740,Z740⟩,⟨(R u96 Z1650 96),Z6542,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7027 u54 54) u55 55) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3454,Z7603,Z3454,Z3454⟩⟩,⟨⟨(R u21 Z1050 21),Z5659,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6715 u4 4),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2666,Z7134,Z2666,Z2666⟩,⟨Z3719,(R (R Z7754 u54 54) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z287,Z4860,Z287,Z287⟩,⟨Z1372,Z6032,Z1372,Z1372⟩,⟨(R u74 Z2169 74),(R Z6839 u4 4),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3031,(R (R Z7383 u54 54) u118 118),Z3031,Z3031⟩⟩,⟨⟨(R u67 Z556 67),Z5146,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1523 32),Z6314,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,Z6930,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7530 u61 61),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5337,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z6596,Z1749,Z1749⟩,⟨(R u112 Z2474 112),Z7066,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3509,(R (R (R Z7626 u54 54) u61 61) u118 118),Z3509,Z3509⟩⟩,⟨⟨(R Z1147 u118 118),Z5712,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1976 u118 118),(R Z6734 u4 4),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2823,(R Z7154 u55 55),Z2823,Z2823⟩,⟨Z3823,(R Z7778 u55 55),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z315,Z4996,Z315,Z315⟩,⟨Z1406,Z6090,Z1406,Z1406⟩,⟨Z2203,(R (R Z6857 u4 4) u37 37),Z2203,Z2203⟩,⟨Z3054,(R (R Z7418 u54 54) u118 118),Z3054,Z3054⟩⟩,⟨⟨Z622,Z5211,Z622,Z622⟩,⟨(R u32 Z1573 32),Z6408,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),Z6983,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3332,Z7546,Z3332,Z3332⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5417,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u67 Z1801 67),Z6632,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z7087 u37 37),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3591,(R Z7706 u37 37),Z3591,Z3591⟩⟩,⟨⟨(R u32 Z1216 32),Z5801,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2019,(R Z6768 u4 4),Z2019,Z2019⟩,⟨Z2873,Z7297,Z2873,Z2873⟩,⟨Z3860,(R (R (R Z7803 u37 37) u54 54) u118 118),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4739,(R Z7828 u55 55),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R Z1301 u73 73) u81 81),(R Z5951 u61 61),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),(R Z6796 u4 4),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7343,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z403,Z5068,Z403,Z403⟩,⟨(R u96 Z1450 96),Z6158,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2239,(R (R Z6878 u4 4) u55 55),Z2239,Z2239⟩,⟨Z3158,Z7472,Z3158,Z3158⟩⟩,⟨⟨(R Z694 u10 10),Z5259,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1628 32),Z6510,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),(R (R Z7012 u37 37) u55 55),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3430,(R (R Z7583 u54 54) u118 118),Z3430,Z3430⟩⟩,⟨⟨Z1029,Z5574,Z1029,Z1029⟩,⟨Z1859,(R (R Z6680 u54 54) u118 118),Z1859,Z1859⟩,⟨Z2645,(R Z7120 u37 37),Z2645,Z2645⟩,⟨Z3672,(R Z7737 u55 55),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4801,(R (R Z7846 u54 54) u118 118),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u74 Z1343 74),(R Z6004 u4 4),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6816 u4 4),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2995,(R Z7366 u55 55),Z2995,Z2995⟩⟩,⟨⟨Z531,Z5122,Z531,Z531⟩,⟨Z1505,(R Z6278 u55 55),Z1505,Z1505⟩,⟨(R u112 Z2275 112),(R (R Z6896 u54 54) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3252,Z7512,Z3252,Z3252⟩⟩,⟨⟨Z748,Z5299,Z748,Z748⟩,⟨(R u96 Z1654 96),(R (R Z6552 u54 54) u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),(R Z7032 u55 55),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3462,(R (R Z7608 u37 37) u55 55),Z3462,Z3462⟩⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),Z5669,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨Z1937,(R Z6721 u4 4),Z1937,Z1937⟩,⟨Z2672,(R (R Z7140 u54 54) u118 118),Z2672,Z2672⟩,⟨Z3756,(R (R (R Z7759 u54 54) u55 55) u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4903,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1380,Z6046,Z1380,Z1380⟩,⟨Z2176,(R (R (R Z6843 u4 4) u54 54) u118 118),Z2176,Z2176⟩,⟨Z3041,(R (R Z7390 u54 54) u118 118),Z3041,Z3041⟩⟩,⟨⟨(R Z588 u10 10),Z5164,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1534 32),Z6328,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2332,(R (R Z6941 u54 54) u118 118),Z2332,Z2332⟩,⟨Z3317,(R (R Z7534 u54 54) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z883,Z5359,Z883,Z883⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6606 u37 37),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2478 112),Z7072,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3521,(R Z7631 u61 61),Z3521,Z3521⟩⟩,⟨⟨(R Z1173 u55 55),Z5744,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1999 u37 37),(R Z6739 u4 4),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2833,(R Z7159 u55 55),Z2833,Z2833⟩,⟨Z3830,(R Z7786 u61 61),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5007,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1410,Z6110,Z1410,Z1410⟩,⟨Z2209,(R (R Z6861 u4 4) u37 37),Z2209,Z2209⟩,⟨Z3080,Z7437,Z3080,Z3080⟩⟩,⟨⟨Z634,Z5223,Z634,Z634⟩,⟨(R u32 Z1578 32),(R Z6420 u37 37),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),(R (R Z6987 u54 54) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3339,Z7554,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5464,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1812 u97 97),(R Z6640 u55 55),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2556 113),(R Z7091 u55 55),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3616,(R Z7710 u37 37),Z3616,Z3616⟩⟩,⟨⟨(R u96 Z1229 96),Z5816,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,(R Z6773 u4 4),Z2025,Z2025⟩,⟨(R u113 Z2921 113),(R Z7303 u55 55),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3864,(R (R Z7807 u37 37) u61 61),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28715 ok28715)
