import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s30440 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 8043537104443686584344) (lf 2113540) (lf 2113540)) (node (lf 134702591025317) (lf 6125057697579801018376) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443416787) (lf 8560090973405255712790) (lf 16443416787) (lf 16443416787)) (node (lf 66528306077785) (lf 1126027464285159506) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1252030385236410391) (lf 9150404802561591132190) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 138001528610995) (lf 107756703039500) (lf 138001528610995) (lf 138001528610995)) (node (lf 1126021967399051474) (lf 1107993268392067098) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3326211)) (node (node (lf 99517413531813) (lf 137449759113224) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 137452107366412) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 134151425392676) (lf 1990885) (lf 1990885)) (lf 3473717)) (node (node (lf 11879686309) (lf 945853789087875122) (lf 11879686309) (lf 11879686309)) (node (lf 745551) (lf 1044932977064558606) (lf 745551) (lf 745551)) (node (lf 132507191877809) (lf 9076743938051301589042) (lf 132507191877809) (lf 132507191877809)) (lf 3277175))) (node (node (node (lf 9740061028098951421956) (lf 8855148809891132719132) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 101717107957911) (lf 1125991175434846216) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 9076689879462610255894) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578857147) (lf 1108016365787070568) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 10268893321) (lf 8043708244528061857822) (lf 10268893321) (lf 10268893321)) (node (lf 16980091067) (lf 1107967979624251404) (lf 16980091067) (lf 16980091067)) (node (lf 14832804045) (lf 1099005860212703258) (lf 14832804045) (lf 14832804045)) (lf 3457297)) (node (node (lf 1035927981531660455) (lf 91270269943822) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1630279) (lf 1949708) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 8560172046994641551398) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 3288719405) (lf 14093533217) (lf 3288719405) (lf 3288719405)) (node (lf 122059751022790) (lf 1098987168514752526) (lf 122059751022790) (lf 122059751022790)) (node (lf 9224480056519836713138) (lf 8560181070686570725444) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3383707))) (node (node (node (lf 42334217805837) (lf 7822257242551085383708) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 9076680864566774104072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 16778444822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153060609204125884)) (node (node (lf 33537051025421) (lf 9150566937645734903848) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 882795691481792524) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 91270471270436) (lf 8523603999) (lf 8523603999)) (lf 3293467)) (node (node (lf 89464347826477860678565896) (lf 1157560354231730198) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729259987013) (lf 130851950215182) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 9076743931454231822374) (lf 132506789388457) (lf 132506789388457)) (lf 3162451)) (node (node (lf 16174686377) (lf 882780298318807048) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 16509747214) (lf 16174948557) (lf 16174948557)) (node (lf 139104664461493) (lf 1126027463345635396) (lf 139104664461493) (lf 139104664461493)) (lf 6198817656675055681552))) (node (node (node (lf 82209907429036952849055752) (lf 6715371534432717832222) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622839) (lf 9003056017858387312648) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 945847186716147738) (lf 14564384921) (lf 14564384921)) (lf 1056895)) (node (node (lf 122058542678175) (lf 9371927876426256826426) (lf 122058542678175) (lf 122058542678175)) (node (lf 96718788214909369626001440) (lf 137450093854732) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 8560181053094384680996) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408169)) (node (node (lf 128105521160329) (lf 1044925284308811812) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125705) (lf 891802890870751246) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203907735727) (lf 7748515314347014651954) (lf 140203907735727) (lf 140203907735727)) (lf 3178857)) (node (node (lf 31339638579237) (lf 130851010625544) (lf 31339638579237) (lf 31339638579237)) (node (lf 133055538446547) (lf 8560027923010472411158) (lf 133055538446547) (lf 133055538446547)) (node (lf 140204444672215) (lf 9003056051943247773766) (lf 140204444672215) (lf 140204444672215)) (lf 9150512881256066826256)))) (node (node (node (node (lf 2483134469) (lf 6198817663272125448220) (lf 2483134469) (lf 2483134469)) (node (lf 16443154597) (lf 90169080578056) (lf 16443154597) (lf 16443154597)) (node (lf 16443416773) (lf 1125997773444235286) (lf 16443416773) (lf 16443416773)) (node (lf 136905775554793) (lf 16778936402) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100615985504407) (lf 7822257243650597011486) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124085) (lf 15972024332) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 13288128538) (lf 6241869909) (lf 6241869909)) (lf 3514795)) (node (node (lf 98967590600869) (lf 141298250317836) (lf 98967590600869) (lf 98967590600869)) (node (lf 1459212463857270853) (lf 130855171833868) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15638241477) (lf 1108016361223667748) (lf 15638241477) (lf 15638241477)) (lf 3522875)) (node (node (lf 26941189316623) (lf 891820489163980868) (lf 26941189316623) (lf 26941189316623)) (node (lf 6241755205) (lf 1107983372787269646) (lf 6241755205) (lf 6241755205)) (node (lf 9445818464106941382832) (lf 9076843017243103920178) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3424633))) (node (node (node (lf 110512261243017) (lf 6862945485923151052828) (lf 110512261243017) (lf 110512261243017)) (node (lf 135802102669463) (lf 8560090965708674318344) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 1071972170102095894) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144052860663316666) (lf 16376512628) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12416393353) (lf 8043744273325080887326) (lf 12416393353) (lf 12416393353)) (node (lf 12684992669) (lf 97859890528268) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 16375513114) (lf 14832738461) (lf 14832738461)) (lf 3227927)) (node (node (lf 1384489) (lf 108862456250382) (lf 1384489) (lf 1384489)) (node (lf 179226167279687) (lf 134156391448588) (lf 179226167279687) (lf 179226167279687)) (node (lf 9076870068535266164902) (lf 1126007670122774566) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227975)) (node (node (lf 3288702993) (lf 137453047652434) (lf 3288702993) (lf 3288702993)) (node (lf 130856783569094) (lf 14093533198) (lf 130856783569094) (lf 130856783569094)) (node (lf 1675407239156768852) (lf 9076689904751377694788) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3539327))) (node (node (node (lf 25840603766799) (lf 9150422815860589019164) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653868811560468630) (lf 1071965572092706824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 1126034057328492566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14093889002893308837950)) (node (node (lf 120958896832669) (lf 8043618184630142189620) (lf 120958896832669) (lf 120958896832669)) (node (lf 12819325087) (lf 130852889853964) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 7231925407792333471780) (lf 14967070879) (lf 14967070879)) (lf 3490079)) (node (node (lf 128104447402149) (lf 141299189956634) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 91262015455246) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803273) (lf 9076843010646034153510) (lf 136905372803273) (lf 136905372803273)) (lf 3293523)) (node (node (lf 168228903354419) (lf 9126903816) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948497) (lf 16779165710) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040563618382004) (lf 16778821700) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 7895918111459421437968))) (node (node (node (lf 114361021759633) (lf 6862963501421172195358) (lf 114361021759633) (lf 114361021759633)) (node (lf 12416524441) (lf 134149546344456) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 882803388063301658) (lf 16711885001) (lf 16711885001)) (lf 2105599)) (node (node (lf 270361) (lf 88519812956168) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 1044932977064558604) (lf 1564833) (lf 1564833)) (node (lf 2105567) (lf 9076689887159191650340) (lf 2105567) (lf 2105567)) (lf 3391789)) (node (node (lf 8560118005452542083208) (lf 882796797234806822) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502109321) (lf 137449959620622) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773255855) (lf 9002893911361545863218) (lf 140203773255855) (lf 140203773255855)) (lf 3285391)) (node (node (lf 64324987412517) (lf 6567716504954852261896) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045651) (lf 1125990076862726166) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204310323415) (lf 134153707094086) (lf 140204310323415) (lf 140204310323415)) (lf 6862891440528599253016)))) (node (node (node (node (lf 13745036271621) (lf 6715326497336932417564) (lf 13745036271621) (lf 13745036271621)) (node (lf 65424767508519) (lf 6567788562548890320904) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 107762206408726) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854497302812360920) (lf 9076897078030818508882) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 117658348617879) (lf 9150422816960100646942) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094074925) (lf 747680004065902604) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 137452241600538) (lf 6241820701) (lf 6241820701)) (lf 3293449)) (node (node (lf 1368103) (lf 115459526115340) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 14093533196) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 7231925408891845099558) (lf 15369543845) (lf 15369543845)) (lf 3440961)) (node (node (lf 11879702695) (lf 130855038361668) (lf 11879702695) (lf 11879702695)) (node (lf 14765654221) (lf 13153894414) (lf 14765654221) (lf 14765654221)) (node (lf 16443662547) (lf 135251876560946) (lf 16443662547) (lf 16443662547)) (lf 3187075))) (node (node (node (lf 109962438312073) (lf 8043564128240474112028) (lf 109962438312073) (lf 109962438312073)) (node (lf 100617327796375) (lf 9076599799773481287688) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 127553416003606) (lf 122609976631447) (lf 122609976631447)) (node (lf 1711438235534524476) (lf 16779214964) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 50029859676187) (lf 9371927861033094037534) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 127550328356876) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 135255903092762) (lf 6376087631) (lf 6376087631)) (lf 3408153)) (node (node (lf 26940786663433) (lf 1318926) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023060679) (lf 137455328985100) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500509225) (lf 1071965574105972774) (lf 66527500509225) (lf 66527500509225)) (lf 3457353)) (node (node (lf 11879702701) (lf 2105582) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 137453047005198) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028083) (lf 1071972173189103684) (lf 139104933028083) (lf 139104933028083)) (lf 6715299469142098378768))) (node (node (node (lf 1215997190170869775) (lf 8043699236229295472668) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825639449) (lf 8560235080896750436360) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 891802890870751258) (lf 5973385289) (lf 5973385289)) (lf 140204578824383)) (node (node (lf 52228882915351) (lf 7896134305132256542774) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325175) (lf 801731996492808204) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 7305793448880598712356) (lf 17114587343) (lf 17114587343)) (lf 3309861)) (node (node (lf 128105521160359) (lf 127554154201114) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485861384) (lf 127550328356878) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052579048063176) (lf 135251071254566) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3318163)) (node (node (lf 133602945179827) (lf 137448080375816) (lf 133602945179827) (lf 133602945179827)) (node (lf 185823237144659) (lf 882787994900316182) (lf 185823237144659) (lf 185823237144659)) (node (lf 2023543) (lf 9076897070334237114436) (lf 2023543) (lf 2023543)) (lf 8043537100045640073232))) (node (node (node (lf 14228553880) (lf 8043564129339985739806) (lf 14228553880) (lf 14228553880)) (node (lf 33539064487963) (lf 1108016359344619528) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241869907) (lf 11945787418) (lf 6241869907) (lf 6241869907)) (lf 3162371)) (node (node (lf 1319065) (lf 801729253485199368) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 1107983372787269644) (lf 1548449) (lf 1548449)) (node (lf 2105565) (lf 1071972171041620004) (lf 2105565) (lf 2105565)) (lf 3506479)) (node (node (lf 1433773) (lf 1044926383820439590) (lf 1433773) (lf 1433773)) (node (lf 8560262142083443769540) (lf 945847186716147726) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1144046262788145326) (lf 108863597101106) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3506545)) (node (node (lf 134702591025331) (lf 1071939183813246984) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308438262711230532) (lf 8560036930209727168534) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9372063017957968363734) (lf 1108016363505369158) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 6862900447727854010392)))) (node (node (node (node (lf 22541666230281) (lf 7600770212876601507868) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424633258023) (lf 91268592222216) (lf 65424633258023) (lf 65424633258023)) (node (lf 47834326425623) (lf 1126007669049032726) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854496202495295672) (lf 134155988795496) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1253401) (lf 7896107270340352737310) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 945838390622994444) (lf 8389107741) (lf 8389107741)) (node (lf 14832853205) (lf 1098993765584617498) (lf 14832853205) (lf 14832853205)) (lf 3211535)) (node (node (lf 161631833538599) (lf 1318924) (lf 161631833538599) (lf 161631833538599)) (node (lf 116561924391109) (lf 15570108428) (lf 116561924391109) (lf 116561924391109)) (node (lf 15638257863) (lf 9002812839971183280166) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 16040452263) (lf 13288611910) (lf 16040452263) (lf 16040452263)) (node (lf 6375989263) (lf 137452107366414) (lf 6375989263) (lf 6375989263)) (node (lf 16577880243) (lf 137454926839858) (lf 16577880243) (lf 16577880243)) (lf 3473789))) (node (node (node (lf 24740957921293) (lf 7896026204447548293148) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802505322663) (lf 8560172030501967134728) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 1126027460258627606) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067245757) (lf 137455464202358) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1270064574955225115) (lf 8043618178033072422952) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228309039) (lf 135247849275404) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 137455463219226) (lf 8523604055) (lf 8523604055)) (lf 3522841)) (node (node (lf 26940786647049) (lf 16778534926) (lf 26940786647049) (lf 26940786647049)) (node (lf 126458200129735) (lf 882787994900283406) (lf 126458200129735) (lf 126458200129735)) (node (lf 132506789404873) (lf 8560235097389424853030) (lf 132506789404873) (lf 132506789404873)) (lf 3244363)) (node (node (lf 11879686313) (lf 675614712372756488) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 1108013059601661966) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 127556503011396) (lf 139104933028021) (lf 139104933028021)) (lf 5829873768000938803216))) (node (node (node (lf 1187857) (lf 8855419025868775440412) (lf 1187857) (lf 1187857)) (node (lf 8120639513) (lf 9076743914961557405704) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 1107975676205760538) (lf 8120901657) (lf 8120901657)) (lf 9445881521099734106334)) (node (node (lf 86441664369572614550765582) (lf 8043735281518988918842) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9371806279240076607646) (lf 11140382732) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 778321) (lf 1071964474460110884) (lf 778321) (lf 778321)) (lf 3227943)) (node (node (lf 101716168319113) (lf 747687708901818404) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 135247849275406) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579047833768) (lf 9076897053841562697766) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473761)) (node (node (lf 133053122248883) (lf 891787497707782152) (lf 133053122248883) (lf 133053122248883)) (node (lf 1089990970954121427) (lf 1107967979624284182) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1684412239320891446) (lf 1071972173323321414) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 8043618164838932889616))) (node (node (node (lf 30238650343447) (lf 7527091324072197799966) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107379) (lf 1126035155900612616) (lf 12685107379) (lf 12685107379)) (node (lf 6107586587) (lf 137450899259418) (lf 6107586587) (lf 6107586587)) (lf 3227907)) (node (node (lf 29139809902597) (lf 1044923633363648520) (lf 29139809902597) (lf 29139809902597)) (node (lf 1450145) (lf 1044942872669356044) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 127554355527716) (lf 2105553) (lf 2105553)) (lf 3309875)) (node (node (lf 1417261) (lf 137450094862374) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 1107976775717404686) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13577380161131920359472) (lf 8560235103986494619698) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3342709)) (node (node (lf 12148170917) (lf 130851010723848) (lf 12148170917) (lf 12148170917)) (node (lf 134705007206611) (lf 9076545764274534137878) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957162926262) (lf 1126035160061362246) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 8043492068447412797464))))) (node (node (node (node (node (lf 872488965) (lf 7600878297068635340824) (lf 872488965) (lf 872488965)) (node (lf 16443187381) (lf 6567779555349635563528) (lf 16443187381) (lf 16443187381)) (node (lf 14564368581) (lf 97866601611286) (lf 14564368581) (lf 14564368581)) (node (lf 113643749955258445950812216) (lf 15973630034) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1252047977422454807) (lf 7379535385880762466334) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16845889723) (lf 108856348885004) (lf 16845889723) (lf 16845889723)) (node (lf 137453853442267) (lf 137452107366426) (lf 137453853442267) (lf 137453853442267)) (lf 3350935)) (node (node (lf 125905692598437) (lf 10804641804) (lf 125905692598437) (lf 125905692598437)) (node (lf 42336097181701) (lf 945864778902454284) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990887) (lf 135250937036836) (lf 1990887) (lf 1990887)) (lf 3506485)) (node (node (lf 12684992677) (lf 1044932980890206258) (lf 12684992677) (lf 12684992677)) (node (lf 181425459019852) (lf 11945787406) (lf 181425459019852) (lf 181425459019852)) (node (lf 1153054011731804368) (lf 1126015367509590066) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3309943))) (node (node (node (lf 9740205143287027277828) (lf 9150296715071022415900) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 135802102669491) (lf 7231925392399170682888) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 1126008768560676886) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578660539) (lf 137454927282280) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12416393367) (lf 9150512888952648220702) (lf 12416393367) (lf 12416393367)) (node (lf 12685058221) (lf 137449019981836) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 1108013059601661978) (lf 16980353237) (lf 16980353237)) (lf 3490065)) (node (node (lf 126455515512999) (lf 97867339808782) (lf 126455515512999) (lf 126455515512999)) (node (lf 47834058006599) (lf 16375513100) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 107763280150566) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 3288719401) (lf 130855977885778) (lf 3288719401) (lf 3288719401)) (node (lf 130855844044998) (lf 1107994367903711246) (lf 130855844044998) (lf 130855844044998)) (node (lf 2007157) (lf 108864805060676) (lf 2007157) (lf 2007157)) (lf 3408255))) (node (node (node (lf 9887797112474236461060) (lf 7896044218846057807900) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 9076653869361651925142) (lf 1126007668109508616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 1099009161029386262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089087)) (node (node (lf 51129237069837) (lf 8043618180232095678508) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341855) (lf 945846087204503564) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 1071947981785448484) (lf 14967070935) (lf 14967070935)) (lf 3391773)) (node (node (lf 97318121824421) (lf 137449759227926) (lf 97318121824421) (lf 97318121824421)) (node (lf 40136939708425) (lf 1098960780235292686) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 127554489745446) (lf 136904835899593) (lf 136904835899593)) (lf 3195219)) (node (node (lf 16174686353) (lf 891787497707765768) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 2048014) (lf 14027432081) (lf 14027432081)) (node (lf 139104664330421) (lf 15973515332) (lf 139104664330421) (lf 139104664330421)) (lf 6862900443329807499280))) (node (node (node (lf 114910844559497) (lf 6862945487022662680606) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416622761) (lf 9076842994153359736840) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 11140382746) (lf 14564368585) (lf 14564368585)) (lf 1056893)) (node (node (lf 1318945) (lf 10805583886) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 882803388063301644) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 108862657576996) (lf 1827037) (lf 1827037)) (lf 3424553)) (node (node (lf 6789194545579406164104) (lf 130852889853985) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147913) (lf 945846087204503566) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507191861423) (lf 8560172053591711318066) (lf 132507191861423) (lf 132507191861423)) (lf 3211625)) (node (node (lf 64325255864371) (lf 1107960283042791432) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 90170020102166) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 9076843028238220197958) (lf 140204444672183) (lf 140204444672183)) (lf 5829873772398985314328)))) (node (node (node (node (lf 4630618117) (lf 6346391615862070296604) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424759972) (lf 1071946880394756104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 7305793441184017317910) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775554777) (lf 1099009165055918162) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118209782161559) (lf 7896044219945569435678) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124077) (lf 135247849177100) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 130855171833882) (lf 8389369947) (lf 8389369947)) (lf 3547567)) (node (node (lf 125355869667493) (lf 91270269943820) (lf 125355869667493) (lf 125355869667493)) (node (lf 1459208065542299652) (lf 1098987168514752524) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 15638241445) (lf 137454926725156) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 34637770711055) (lf 1044942876494856260) (lf 34637770711055) (lf 34637770711055)) (node (lf 5167947789) (lf 137450899259406) (lf 5167947789) (lf 5167947789)) (node (lf 1153054011328954544) (lf 1126027462137675826) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3449251))) (node (node (node (lf 92369178460297) (lf 8043537106642709839900) (lf 92369178460297) (lf 92369178460297)) (node (lf 105015642841255) (lf 97865662087176) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415255) (lf 9002956946363166375958) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135045111048782010) (lf 16510730358) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 14563877001) (lf 8855419026968287068190) (lf 14563877001) (lf 14563877001)) (node (lf 16980091053) (lf 107756703137804) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 16509747226) (lf 16980353181) (lf 16980353181)) (lf 3277079)) (node (node (lf 26940786663461) (lf 108860308766734) (lf 26940786663461) (lf 26940786663461)) (node (lf 179226167328839) (lf 135255903092748) (lf 179226167328839) (lf 179226167328839)) (node (lf 1908841) (lf 7748524314949199642662) (lf 1908841) (lf 1908841)) (lf 3260743)) (node (node (lf 7583703085) (lf 137454523580449) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 130855977238542) (lf 1712209) (lf 1712209)) (node (lf 1675407239156768820) (lf 1126008771647684676) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 5756068777307456864272))) (node (node (node (lf 43432789811215) (lf 9297996768450533867548) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655861) (lf 9002902895471056437256) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 1126035156840136726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204578889967)) (node (node (lf 1302559) (lf 8043708256622689763380) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 1098968476816801804) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 7748434241857140441124) (lf 14967038159) (lf 14967038159)) (lf 3178789)) (node (node (lf 97318121824393) (lf 107762944606234) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259970569) (lf 97859890528270) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803241) (lf 1126027461332369446) (lf 136905372803241) (lf 136905372803241)) (lf 3342675)) (node (node (lf 168229171789875) (lf 130851010609160) (lf 168229171789875) (lf 168229171789875)) (node (lf 1728595) (lf 1108019656671526926) (lf 1728595) (lf 1728595)) (node (lf 9150688575524852891828) (lf 1099009164116394052) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 8043492064049366286352))) (node (node (node (lf 14295670937) (lf 8043555122140730982430) (lf 14295670937) (lf 14295670937)) (node (lf 16711622825) (lf 135249057988616) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 891810587452260378) (lf 14564270233) (lf 14564270233)) (lf 2105597)) (node (node (lf 270353) (lf 88519813054472) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 11945787404) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 1126008769500200996) (lf 1826977) (lf 1826977)) (lf 3522861)) (node (node (lf 8560118009301034123400) (lf 891803996489564198) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595131529) (lf 801731996492808206) (lf 128106595131529) (lf 128106595131529)) (node (lf 1144046262788341966) (lf 9076680887656518287410) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3408241)) (node (node (lf 11363716799950966136868) (lf 7231799291609604079624) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 64327135158341) (lf 7231871356900223533078) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310323383) (lf 135253218738246) (lf 140204310323383) (lf 140204310323383)) (lf 7895909108658213191704)))) (node (node (node (node (lf 40133315338245) (lf 6862900449926877265948) (lf 40133315338245) (lf 40133315338245)) (node (lf 34638307680295) (lf 7231871349203642138632) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470535) (lf 1071964473520586774) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302812360888) (lf 1126034061355024466) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 963870386419859607) (lf 9297996769550045495326) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094074909) (lf 801723200399654924) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 1044950569250865178) (lf 8389369933) (lf 8389369933)) (lf 3326217)) (node (node (lf 1324087980348211239) (lf 141301337702412) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125907840344261) (lf 130855977238540) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099005867796758692) (lf 7748434242956652068902) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3473729)) (node (node (lf 16040468655) (lf 945864784204152902) (lf 16040468655) (lf 16040468655)) (node (lf 14765629636) (lf 130855037599758) (lf 14765629636) (lf 14765629636)) (node (lf 16443662515) (lf 16778674226) (lf 16443662515) (lf 16443662515)) (lf 3219847))) (node (node (node (lf 900812294652559497) (lf 6862999529118679597084) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135801968418983) (lf 1125997772504711176) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 1071984264730181654) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711438235534327868) (lf 16779231350) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 50031738724379) (lf 9372026940224896368670) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 213004) (lf 4228341807) (lf 4228341807)) (node (lf 8523604059) (lf 16779165722) (lf 8523604059) (lf 8523604059)) (lf 3424537)) (node (node (lf 57727649128487) (lf 15973228558) (lf 57727649128487) (lf 57727649128487)) (node (lf 1035945575865450695) (lf 137455463219212) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1621361844068098088) (lf 9002902911963730853926) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3539273)) (node (node (lf 11879702697) (lf 2048161) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 15570108430) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576213) (lf 9002956971651933814852) (lf 139104664576213) (lf 139104664576213)) (lf 6862873421732043227152))) (node (node (node (lf 1216014782356914191) (lf 8043708243428550230044) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8120639541) (lf 115457848393736) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 1044925280483049498) (lf 5973385241) (lf 5973385241)) (lf 140204578693311)) (node (node (lf 34636696870927) (lf 8043681238323460374586) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 882796790993436684) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 7748515306650433257508) (lf 14966972575) (lf 14966972575)) (lf 3326245)) (node (node (lf 128104447402121) (lf 1318938) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614661) (lf 213006) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579048063144) (lf 16778575910) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375457)) (node (node (lf 133603213631667) (lf 738665108095483912) (lf 133603213631667) (lf 133603213631667)) (node (lf 185823505580115) (lf 10066542614) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511223) (lf 1126034060415500356) (lf 69827109511223) (lf 69827109511223)) (lf 7379481334988652527632))) (node (node (node (lf 14228553884) (lf 6862999530218191224862) (lf 14228553884) (lf 14228553884)) (node (lf 34638576115739) (lf 137454926495752) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398278171) (lf 130853829492762) (lf 51133398278171) (lf 51133398278171)) (lf 3187075)) (node (node (lf 1319057) (lf 882794046778015752) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 137450899259404) (lf 1515697) (lf 1515697)) (node (lf 1810593) (lf 9002956954059747770404) (lf 1810593) (lf 1810593)) (lf 3162419)) (node (node (lf 1532077) (lf 1044926381672955942) (lf 1532077) (lf 1532077)) (node (lf 7969930299079227113608) (lf 11140382734) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1144045712428351662) (lf 1071965574911279154) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3539313)) (node (node (lf 103915996995749) (lf 9076473698983914684424) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307530437) (lf 91269531746326) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372063017957968363702) (lf 137454927003718) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 7379409281792660979736)))) (node (node (node (node (lf 40133852274697) (lf 7822131141761518780444) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633258007) (lf 1071947979906400264) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 8560181045397803286550) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204713140467) (lf 135255500439656) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10330573028833030774806) (lf 8043681222930297585694) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685107381) (lf 10066509836) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 137453047005210) (lf 14832853197) (lf 14832853197)) (lf 3244303)) (node (node (lf 100617059377319) (lf 135250735710220) (lf 100617059377319) (lf 100617059377319)) (node (lf 125358017413317) (lf 130857453813772) (lf 125358017413317) (lf 125358017413317)) (node (lf 15638257831) (lf 9076599816266155704358) (lf 15638257831) (lf 15638257831)) (lf 3178821)) (node (node (lf 16040583343) (lf 130855172579398) (lf 16040583343) (lf 16040583343)) (node (lf 12322848423588720590862) (lf 1044943972181000206) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16846315731) (lf 9076897060438632464434) (lf 16846315731) (lf 16846315731)) (lf 3506557))) (node (node (node (lf 42333143965709) (lf 8043600157037493141532) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802505322647) (lf 107761266884616) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976533143) (lf 15973138454) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153060609606975676) (lf 1126035163148370036) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1270064576834273307) (lf 7527172394363048755240) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228309023) (lf 16777429004) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 7231871364596804927524) (lf 6376054815) (lf 6376054815)) (lf 3195163)) (node (node (lf 31338833158153) (lf 1157522970835828758) (lf 31338833158153) (lf 31338833158153)) (node (lf 126458200178887) (lf 891795194289242126) (lf 126458200178887) (lf 126458200178887)) (node (lf 128108608430249) (lf 115459861659686) (lf 128108608430249) (lf 128108608430249)) (lf 3293515)) (node (node (lf 11879686289) (lf 738665108095467528) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 137454523580430) (lf 16174948559) (lf 16174948559)) (node (lf 136905641205973) (lf 1071984267817189444) (lf 136905641205973) (lf 136905641205973)) (lf 6198808649475800924176))) (node (node (node (lf 9346855575561) (lf 9150566931048665137180) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 1126015364691017736) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 137449959620634) (lf 14564384981) (lf 14564384981)) (lf 9445881521099733975230)) (node (node (lf 104464343359638) (lf 8855419042361449857082) (lf 104464343359638) (lf 104464343359638)) (node (lf 516153) (lf 130853024088076) (lf 516153) (lf 516153)) (node (lf 761945) (lf 9002893903664964468772) (lf 761945) (lf 761945)) (lf 3260711)) (node (node (lf 128105521160357) (lf 882795697723179044) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035271) (lf 16777429006) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052578913616040) (lf 1126034058402234406) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490145)) (node (node (lf 133053390684339) (lf 945830694041534472) (lf 133053390684339) (lf 133053390684339)) (node (lf 119861130461395) (lf 137449020014614) (lf 119861130461395) (lf 119861130461395)) (node (lf 1684415537855774774) (lf 1126015368851767366) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 7600959357463881646096))) (node (node (node (lf 47830836387863) (lf 7600878300367170224158) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001394393267) (lf 1744945164) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 891820483057057818) (lf 138003542139091) (lf 138003542139091)) (lf 3260675)) (node (node (lf 1315075283132653572) (lf 130852689346568) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 2105505) (lf 13153894412) (lf 2105505) (lf 2105505)) (node (lf 1712289) (lf 9003056033251550101540) (lf 1712289) (lf 1712289)) (lf 3326259)) (node (node (lf 26941055082509) (lf 891810587452260385) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443753096) (lf 882803388063301646) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13577380161131920359472) (lf 115460666966066) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3162487)) (node (node (lf 134702322573477) (lf 1098953083653931016) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832804051) (lf 7231925400095752077334) (lf 14832804051) (lf 14832804051)) (node (lf 9372058511608756486326) (lf 127557442535506) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 6715371531134182948888))))) (node (node (node (node (node (lf 2483101701) (lf 8043618169236979400728) (lf 2483101701) (lf 2483101701)) (node (lf 12685058213) (lf 7231862342004387381256) (lf 12685058213) (lf 12685058213)) (node (lf 16443449557) (lf 1071954577915789334) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955258445145505848) (lf 134154512400466) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1252047979033067543) (lf 7527109338470707314718) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16845856947) (lf 127550328258572) (lf 16845856947) (lf 16845856947)) (node (lf 137453719216338) (lf 945864778902454298) (lf 137453719216338) (lf 137453719216338)) (lf 3449251)) (node (node (lf 125906229469349) (lf 10804740108) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734143692805) (lf 1044943972181000204) (lf 46734143692805) (lf 46734143692805)) (node (lf 16242229476) (lf 16778559524) (lf 16242229476) (lf 16242229476)) (lf 3391803)) (node (node (lf 103365905588388) (lf 11946696754) (lf 103365905588388) (lf 103365905588388)) (node (lf 1679437) (lf 130853829492750) (lf 1679437) (lf 1679437)) (node (lf 1153054011731804336) (lf 127555295051826) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3342711))) (node (node (node (lf 9740205152083120300036) (lf 9297870667660967264284) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 101717107859607) (lf 7305712368694143107080) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 8560235088593331830806) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144052860663513306) (lf 1126034062831419496) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 14563877015) (lf 9371873817837565493278) (lf 14563877015) (lf 14563877015)) (node (lf 12685058205) (lf 90162369609740) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 137454523580442) (lf 14832803997) (lf 14832803997)) (lf 3522833)) (node (node (lf 126456052383911) (lf 141299189956622) (lf 126456052383911) (lf 126456052383911)) (node (lf 1468220762757857351) (lf 16509747212) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16577781927) (lf 1071964474594328614) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 3288719377) (lf 1098993768604794962) (lf 3288719377) (lf 3288719377)) (node (lf 130856783577295) (lf 137452241600526) (lf 130856783577295) (lf 130856783577295)) (node (lf 68727597867093) (lf 1071965576119238724) (lf 68727597867093) (lf 68727597867093)) (lf 3473791))) (node (node (node (lf 9887797121270329483268) (lf 8043618171436002656284) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 9076626847213796245654) (lf 8560181037701221892104) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 1108016360284143638) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1720445434923499582)) (node (node (lf 10478164998020239958028) (lf 8043618181331607306286) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325111) (lf 1044925280483049484) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 9002758795676143108132) (lf 14967070927) (lf 14967070927)) (lf 3490077)) (node (node (lf 101716168335525) (lf 90170758299674) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874311) (lf 1107967979624251406) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899561) (lf 1071984265803923494) (lf 136904835899561) (lf 136904835899561)) (lf 3227987)) (node (node (lf 1466419) (lf 945830694041518088) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 134156391448590) (lf 16174948553) (lf 16174948553)) (node (lf 134705544077493) (lf 134153572876356) (lf 134705544077493) (lf 134705544077493)) (lf 7379409277394614468624))) (node (node (node (lf 96767761850504) (lf 7895963155152276619294) (lf 96767761850504) (lf 96767761850504)) (node (lf 12416622745) (lf 1126027459319103496) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 130853024088090) (lf 16711885013) (lf 16711885013)) (lf 1056889)) (node (node (lf 270367) (lf 16778535041) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 891810587452260364) (lf 1564857) (lf 1564857)) (node (lf 1827033) (lf 1071965573971755044) (lf 1827033) (lf 1827033)) (lf 3457321)) (node (node (lf 8560118009301034123428) (lf 137449960644644) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035269) (lf 11006148622) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773452495) (lf 107764085456946) (lf 140203773452495) (lf 140203773452495)) (lf 3309929)) (node (node (lf 33538661834789) (lf 137448080392200) (lf 33538661834789) (lf 33538661834789)) (node (lf 48933972369477) (lf 1071946881334280214) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775308983) (lf 1126027463479853126) (lf 136905775308983) (lf 136905775308983)) (lf 6198808653873847435288)))) (node (node (node (node (lf 4630814725) (lf 6420178592157042720796) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 9076536749378697986056) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 7748515298953851863062) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 1108016364310675538) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118209782210711) (lf 8043618172535514284062) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 16777330700) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 1098987168514752538) (lf 6241869853) (lf 6241869853)) (lf 3178761)) (node (node (lf 125356406538405) (lf 97867339808780) (lf 125356406538405) (lf 125356406538405)) (node (lf 1459212463588810756) (lf 1107994367903711244) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16443547845) (lf 1126034058268016676) (lf 16443547845) (lf 16443547845)) (lf 3375425)) (node (node (lf 1360121175547961358) (lf 13154656324) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 120960239378628) (lf 945863679390810126) (lf 120960239378628) (lf 120960239378628)) (node (lf 16577896691) (lf 15973367858) (lf 16577896691) (lf 16577896691)) (lf 3506553))) (node (node (node (lf 109961364504713) (lf 8043555121041219354652) (lf 109961364504713) (lf 109961364504713)) (node (lf 105015642841239) (lf 1071954576976265224) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631495) (lf 9076743922658138800150) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052310303523002) (lf 2048238) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 7969822190145161576584) (lf 9150566932148176764958) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091037) (lf 108856348983308) (lf 16980091037) (lf 16980091037)) (node (lf 9298154428528259072156) (lf 2048026) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3293463)) (node (node (lf 22542605918217) (lf 115459526115342) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393167559) (lf 16779165708) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 8560181054193896308774) (lf 66528037642313) (lf 66528037642313)) (lf 3293511)) (node (node (lf 3288670225) (lf 1949729) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 1098993765584617486) (lf 5436465225) (lf 5436465225)) (node (lf 1675405039931916340) (lf 8560235113882099269700) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 5829855753602429288464))) (node (node (node (lf 43433863553039) (lf 9371783744745506291740) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655833) (lf 9076689871766028861448) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 747687700647411738) (lf 5973401673) (lf 5973401673)) (lf 140204578889919)) (node (node (lf 17044242358287) (lf 8043618185729653817398) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 1107975676205760524) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 97867541135396) (lf 17114587351) (lf 17114587351)) (lf 3195173)) (node (node (lf 128104984289447) (lf 108862456250394) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874249) (lf 107756703137806) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 15973269542) (lf 132506789159081) (lf 132506789159081)) (lf 3391829)) (node (node (lf 168229171806259) (lf 1098953083653816328) (lf 168229171806259) (lf 168229171806259)) (node (lf 50033618231379) (lf 137455328985102) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298262528114529304756) (lf 1108016363371151428) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 9371657637358869921808))) (node (node (node (lf 12080873624) (lf 6862972508620426952734) (lf 12080873624) (lf 12080873624)) (node (lf 16711622809) (lf 16778330120) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 945853783786012698) (lf 16711884953) (lf 16711884953)) (lf 2105593)) (node (node (lf 1319071) (lf 738678858701897736) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 130853829492748) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 8560235096289913225252) (lf 1810649) (lf 1810649)) (lf 3359023)) (node (node (lf 8560118009301034107016) (lf 945847192018108454) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035209) (lf 882796790993436686) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144046262788341934) (lf 1126007670928080946) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3457393)) (node (node (lf 101716973740197) (lf 7305586267904576503816) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327672045637) (lf 7305658333195195957270) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204310192311) (lf 16778838086) (lf 140204310192311) (lf 140204310192311)) (lf 8043483061248158040088)))) (node (node (node (node (lf 40133852209157) (lf 7379409283991684235292) (lf 40133852209157) (lf 40133852209157)) (node (lf 65425170161715) (lf 7305658325498614562824) (lf 65425170161715) (lf 65425170161715)) (node (lf 65427317907539) (lf 9002893895968383074326) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445854497302812229816) (lf 1126035160866668626) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117659959230615) (lf 9371783745845017919518) (lf 117659959230615) (lf 117659959230615)) (node (lf 8389107765) (lf 882787994900283404) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 14093533210) (lf 6241755165) (lf 6241755165)) (lf 3178765)) (node (node (lf 161631296618535) (lf 127554154201100) (lf 161631296618535) (lf 161631296618535)) (node (lf 125908377215173) (lf 1098993765584617484) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 97867675353126) (lf 16040927463) (lf 16040927463)) (lf 3506497)) (node (node (lf 131403519221927) (lf 1044943976006484038) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 1098986069003108366) (lf 1695823) (lf 1695823)) (node (lf 16846348531) (lf 1099009162908434482) (lf 16846348531) (lf 16846348531)) (lf 3391869))) (node (node (node (lf 15944059559941) (lf 8043591149838238384156) (lf 15944059559941) (lf 15944059559941)) (node (lf 135801968418967) (lf 7305793433487435923464) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 9003056025554968707094) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025498824769596) (lf 1108019664724607092) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 50031738740763) (lf 7379508369780556333096) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 15972122636) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 1108019656671526938) (lf 6376087583) (lf 6376087583)) (lf 3473689)) (node (node (lf 57728185999399) (lf 135250735710222) (lf 57728185999399) (lf 57728185999399)) (node (lf 117661570236615) (lf 747680004065902606) (lf 117661570236615) (lf 117661570236615)) (node (lf 1621357445551554600) (lf 9076689888258703278118) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3162443)) (node (node (lf 11879702673) (lf 2105594) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 130857453813774) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028069) (lf 9076743947946906239044) (lf 139104933028069) (lf 139104933028069)) (lf 7895891089861657165840))) (node (node (node (lf 1216014783430656015) (lf 8043735265026314502172) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825541145) (lf 1071972169162571784) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 11006148634) (lf 8120901705) (lf 8120901705)) (lf 140204310388959)) (node (node (lf 52228882915343) (lf 8043699252721969889338) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 945847186716147724) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 8560172045895129923620) (lf 17114587295) (lf 17114587295)) (lf 3162407)) (node (node (lf 97318121808009) (lf 15973228570) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502125765) (lf 15972122638) (lf 119310502125765) (lf 119310502125765)) (node (lf 8855486620552901755048) (lf 1099009162103128102) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408225)) (node (node (lf 102266796671155) (lf 801715503818194952) (lf 102266796671155) (lf 102266796671155)) (node (lf 185823505596499) (lf 130851950247958) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440148023) (lf 1126035159927144516) (lf 66528440148023) (lf 66528440148023)) (lf 7896026197850478526480))) (node (node (node (lf 116560313417880) (lf 8043591150937750011934) (lf 116560313417880) (lf 116560313417880)) (node (lf 1414164371881812018) (lf 9076897037348888281096) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 6376087635) (lf 1098976173398310938) (lf 6376087635) (lf 6376087635)) (lf 3195139)) (node (node (lf 1351717) (lf 891801246032773128) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 891820483057057804) (lf 1515681) (lf 1515681)) (node (lf 1777873) (lf 9076743930354720194596) (lf 1777873) (lf 1777873)) (lf 3195187)) (node (node (lf 1532079) (lf 11141390374) (lf 1532079) (lf 1532079)) (node (lf 8560226109437932765320) (lf 130853024088078) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1974385) (lf 9076689894855773044786) (lf 1974385) (lf 1974385)) (lf 3178869)) (node (node (lf 12685058227) (lf 801715503818293256) (lf 12685058227) (lf 12685058227)) (node (lf 14564368595) (lf 1071947980845924374) (lf 14564368595) (lf 14564368595)) (node (lf 9372063017957968232630) (lf 9076897071433748742214) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 7600770210677578252312)))) (node (node (node (node (lf 40134926016521) (lf 7895918118056491204636) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424633159703) (lf 9002758780282980319240) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 108861718052886) (lf 52232641372183) (lf 52232641372183)) (node (lf 139105067032763) (lf 16779116648) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107210760) (lf 8043699237328807100446) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107373) (lf 130851950215180) (lf 12685107373) (lf 12685107373)) (node (lf 16980353243) (lf 15570108442) (lf 16980353243) (lf 16980353243)) (lf 3293455)) (node (node (lf 127005875364007) (lf 10804740110) (lf 127005875364007) (lf 127005875364007)) (node (lf 125358554284229) (lf 1108013059601661964) (lf 125358554284229) (lf 125358554284229)) (node (lf 16577847527) (lf 7305793449980110340134) (lf 16577847527) (lf 16577847527)) (lf 3195205)) (node (node (lf 131404458746023) (lf 1107994370789785670) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967751) (lf 13288128526) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 1126034059207540786) (lf 16846315699) (lf 16846315699)) (lf 3539325))) (node (node (node (lf 42334217707533) (lf 7379535384781250838556) (lf 42334217707533) (lf 42334217707533)) (node (lf 135801968320663) (lf 1071964472581062664) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068439) (lf 134150485868566) (lf 135804653068439) (lf 135804653068439)) (lf 9445872513900345000124)) (node (node (lf 1270064576834289691) (lf 7600977385056530694184) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341879) (lf 747687700647411724) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 7305658340891777351716) (lf 8523604047) (lf 8523604047)) (lf 3244315)) (node (node (lf 57727112224777) (lf 10805755926) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 1044917583901540366) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 1071972171175837734) (lf 136905372803301) (lf 136905372803301)) (lf 3342667)) (node (node (lf 16174686381) (lf 747672307484426248) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 1949710) (lf 14027448465) (lf 14027448465)) (node (lf 136905641074869) (lf 9003056050843736145988) (lf 136905641074869) (lf 136905641074869)) (lf 6862891436130552741904))) (node (node (node (lf 82209907429036952849072140) (lf 9298140883638609985564) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 127552476479496) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 882796790993436698) (lf 14564384969) (lf 14564384969)) (lf 9445881521099197104318)) (node (node (lf 122056529404054) (lf 9150566947541339553850) (lf 122056529404054) (lf 122056529404054)) (node (lf 516145) (lf 1098969576328445964) (lf 516145) (lf 516145)) (node (lf 1056857) (lf 9076680879959936892964) (lf 1056857) (lf 1056857)) (lf 3309863)) (node (node (lf 128104447385737) (lf 891802896977936420) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 747687700647411726) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203907735783) (lf 1126035157913878566) (lf 140203907735783) (lf 140203907735783)) (lf 3514795)) (node (node (lf 133053390700723) (lf 1044909887320080392) (lf 133053390700723) (lf 133053390700723)) (node (lf 133055269994707) (lf 7231862349700968775702) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204444672243) (lf 127556637229126) (lf 140204444672243) (lf 140204444672243)) (lf 7896107262643771342864))) (node (node (node (lf 47832447000599) (lf 7896026205547059920926) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845873339) (lf 90162369511436) (lf 16845873339) (lf 16845873339)) (node (lf 138003676356819) (lf 13153894426) (lf 138003676356819) (lf 138003676356819)) (lf 3293443)) (node (node (lf 1315079681179164676) (lf 1098966828892192776) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 9445588753034933305504) (lf 130855037599756) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9445732885817342951584) (lf 9076843009546522525732) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375413)) (node (node (lf 33538124849165) (lf 891810593559330866) (lf 33538124849165) (lf 33538124849165)) (node (lf 647245) (lf 891810587452260366) (lf 647245) (lf 647245)) (node (lf 132507192074449) (lf 1071972171981144114) (lf 132507192074449) (lf 132507192074449)) (lf 3211639)) (node (node (lf 16443154611) (lf 1107960283042889736) (lf 16443154611) (lf 16443154611)) (node (lf 134704470319301) (lf 7305712376390724501526) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 1071984268756713554) (lf 2039929) (lf 2039929)) (lf 6862945483724127797272))))) (node (node (node (node (node (lf 4630585349) (lf 7896134288639582126104) (lf 4630585349) (lf 4630585349)) (node (lf 16443220149) (lf 7748371176069194350600) (lf 16443220149) (lf 16443220149)) (node (lf 14832804037) (lf 9002812831175090257942) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955257345633878072) (lf 135254024044626) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1252047979033116695) (lf 7600896314765679738910) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1126004373065261234) (lf 114700) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 137453853434066) (lf 1044943972181000218) (lf 137453853434066) (lf 137453853434066)) (lf 3482023)) (node (node (lf 125906229502117) (lf 90170758299660) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128261) (lf 13288128524) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 1099009161968910372) (lf 16443580645) (lf 16443580645)) (lf 3473723)) (node (node (lf 1433647) (lf 1157560356110778418) (lf 1433647) (lf 1433647)) (node (lf 5436448837) (lf 1098976173398310926) (lf 5436448837) (lf 5436448837)) (node (lf 1153054011731607728) (lf 1071984266609229874) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3375481))) (node (node (node (lf 9740205152083657170948) (lf 9371657643955939688476) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 135802102669479) (lf 7748434226463977652232) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 115458787917846) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663513274) (lf 1126035162343063656) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 119307280507017) (lf 8043735266125826129950) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091061) (lf 91262015455244) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1949722) (lf 16980353229) (lf 16980353229)) (lf 3211543)) (node (node (lf 126456052433063) (lf 107762944606222) (lf 126456052433063) (lf 126456052433063)) (node (lf 179225630408775) (lf 2048012) (lf 179225630408775) (lf 179225630408775)) (node (lf 15503777959) (lf 9076680881059448520742) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 7583703087) (lf 1108000967859552338) (lf 7583703087) (lf 7583703087)) (node (lf 1071978771065200838) (lf 1044950569250865166) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 66528305913909) (lf 9002902928456405270596) (lf 66528305913909) (lf 66528305913909)) (lf 3506559))) (node (node (node (lf 9887797121271134789636) (lf 8855274910680699322396) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9076653869361651826838) (lf 108860778528776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 137454926610454) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1720445434923302974)) (node (node (lf 14832607389) (lf 7600959373956556062766) (lf 14832607389) (lf 14832607389)) (node (lf 12819325103) (lf 11006148620) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 1125991177313894436) (lf 17114587355) (lf 17114587355)) (lf 3359007)) (node (node (lf 92919941079177) (lf 91270269943834) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 137449019981838) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 9003056034351061729318) (lf 128108474212521) (lf 128108474212521)) (lf 3277139)) (node (node (lf 32439284441139) (lf 1044909887320064008) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027399313) (lf 135255903092750) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618513108) (lf 135253084520516) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 7526983229984559317008))) (node (node (node (lf 114359947894920) (lf 8043537107742221467678) (lf 114359947894920) (lf 114359947894920)) (node (lf 16711622837) (lf 15973023752) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 1107976775717404698) (lf 14564368537) (lf 14564368537)) (lf 1056881)) (node (node (lf 270365) (lf 88519812939784) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 945853783786012684) (lf 1564849) (lf 1564849)) (node (lf 1827025) (lf 9002902910864219226148) (lf 1827025) (lf 1827025)) (lf 3506473)) (node (node (lf 8560081976655523119240) (lf 137449960382500) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455598217) (lf 130852889853966) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773452463) (lf 1071964475399634994) (lf 140203773452463) (lf 140203773452463)) (lf 3342697)) (node (node (lf 64325524299827) (lf 6124994647185017716744) (lf 64325524299827) (lf 64325524299827)) (node (lf 51132995625029) (lf 9002749780780306956310) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204310421687) (lf 15973531718) (lf 140204310421687) (lf 140204310421687)) (lf 6715317487938654404632)))) (node (node (node (node (lf 1122313) (lf 6641539521041959993372) (lf 1122313) (lf 1122313)) (node (lf 31339772796967) (lf 1125990075923202056) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 8560172038198548529174) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775456441) (lf 137454927102034) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 100066162573463) (lf 8855274911780210950174) (lf 100066162573463) (lf 100066162573463)) (node (lf 8389107771) (lf 738672804676943884) (lf 8389107771) (lf 8389107771)) (node (lf 6241820749) (lf 1107994367903711258) (lf 6241820749) (lf 6241820749)) (lf 3211529)) (node (node (lf 125356406571173) (lf 108862456250380) (lf 125356406571173) (lf 125356406571173)) (node (lf 1459212463857246212) (lf 137452241600524) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16443547813) (lf 1126035157779660836) (lf 16443547813) (lf 16443547813)) (lf 3408193)) (node (node (lf 11142112670088899641358) (lf 13154394180) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13960323268) (lf 1044942872669356046) (lf 13960323268) (lf 13960323268)) (node (lf 16846332147) (lf 134152364916786) (lf 16846332147) (lf 16846332147)) (lf 3539321))) (node (node (node (lf 109962438246537) (lf 6862972507520915324956) (lf 109962438246537) (lf 109962438246537)) (node (lf 135802505322675) (lf 9002812823478508863496) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804653068499) (lf 1126015365630541846) (lf 135804653068499) (lf 135804653068499)) (node (lf 2072701) (lf 135256305746036) (lf 2072701) (lf 2072701))) (node (node (lf 32437673631771) (lf 9298140884738121613342) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 115454224056332) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 134156391448602) (lf 6376087639) (lf 6376087639)) (lf 3326231)) (node (node (lf 57727112241189) (lf 127554154201102) (lf 57727112241189) (lf 57727112241189)) (node (lf 127007486189767) (lf 1108019656671526924) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642281) (lf 108862791794726) (lf 66528037642281) (lf 66528037642281)) (lf 3342663)) (node (node (lf 7583703057) (lf 1949825) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 1108000964973576206) (lf 5436465169) (lf 5436465169)) (node (lf 1675407238955171892) (lf 115461874925636) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 6198790635077291409424))) (node (node (node (lf 43433863667727) (lf 8043681221830785957916) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639465) (lf 1126008767621152776) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 882795691481792538) (lf 5973401625) (lf 5973401625)) (lf 140204578824415)) (node (node (lf 34636696870935) (lf 7896125297933001785398) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292319) (lf 137449959620620) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 1125997774383759396) (lf 14967038111) (lf 14967038111)) (lf 3260709)) (node (node (lf 101716168335497) (lf 115459526115354) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877768) (lf 115454224056334) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835670185) (lf 134151559610406) (lf 136904835670185) (lf 136904835670185)) (lf 3539285)) (node (node (lf 102816619602099) (lf 1107960283042775048) (lf 102816619602099) (lf 102816619602099)) (node (lf 1522266157846528083) (lf 137455463219214) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298276040562678857908) (lf 137454926987332) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 6862945479326081286160))) (node (node (node (lf 14228357272) (lf 7379481342685233922078) (lf 14228357272) (lf 14228357272)) (node (lf 1531963) (lf 1099009160089862152) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1044932977064558618) (lf 1794139) (lf 1794139)) (lf 2105585)) (node (node (lf 1319069) (lf 747686057956655112) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 1098976173398310924) (lf 1548465) (lf 1548465)) (node (lf 1810641) (lf 115459727441956) (lf 1810641) (lf 1810641)) (lf 3457327)) (node (node (lf 12550791341) (lf 1044926379994693665) (lf 12550791341) (lf 12550791341)) (node (lf 128107668906121) (lf 891803990382395406) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080995317645164718) (lf 8560181060790966075442) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3482023)) (node (node (lf 12416622771) (lf 82472499068936) (lf 12416622771) (lf 12416622771)) (node (lf 12544308438262711230546) (lf 7748380190965030502422) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 135805189939383) (lf 1099009164250611782) (lf 135805189939383) (lf 135805189939383)) (lf 6198817661073102192664)))) (node (node (node (node (lf 40134925950981) (lf 7526983236581629083676) (lf 40134925950981) (lf 40134925950981)) (node (lf 30239992635415) (lf 7748380183268449107976) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 9076680872263355498518) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302006923448) (lf 15973810280) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 117659959279767) (lf 7600959365160463040542) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094009373) (lf 891795194289242124) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 130855977238554) (lf 8389369885) (lf 8389369885)) (lf 3244301)) (node (node (lf 161631833489447) (lf 270348) (lf 161631833489447) (lf 161631833489447)) (node (lf 1026937276964864197) (lf 137453047005196) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16577798375) (lf 1071954578989531174) (lf 16577798375) (lf 16577798375)) (lf 3522881)) (node (node (lf 12819226791) (lf 13288874054) (lf 12819226791) (lf 12819226791)) (node (lf 5302181903) (lf 1107993268392067086) (lf 5302181903) (lf 5302181903)) (node (lf 16577880275) (lf 1108016362163191858) (lf 16577880275) (lf 16577880275)) (lf 3416479))) (node (node (node (lf 42332338626565) (lf 6863008536317934354460) (lf 42332338626565) (lf 42332338626565)) (node (lf 105015642742935) (lf 7748515291257270468616) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 9076843001849941131286) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245789) (lf 137455329984628) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1270046982769180699) (lf 7896026211044618059816) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8523341883) (lf 134148203429900) (lf 8523341883) (lf 8523341883)) (node (lf 6376054863) (lf 137455328985114) (lf 6376054863) (lf 6376054863)) (lf 3490073)) (node (node (lf 57727112241161) (lf 135248588226574) (lf 57727112241161) (lf 57727112241161)) (node (lf 126457663258823) (lf 801723200399654926) (lf 126457663258823) (lf 126457663258823)) (node (lf 1621361843598065704) (lf 1126008769634418726) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195211)) (node (node (lf 16174686383) (lf 74767730311176) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 1099005860212703246) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 1126015368717549636) (lf 139104933028053) (lf 139104933028053)) (lf 8043465042451602014224))) (node (node (node (lf 1216014783430770703) (lf 8043744272225569259548) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639529) (lf 9002956938666584981512) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 130852889853978) (lf 5973286937) (lf 5973286937)) (lf 140204310388927)) (node (node (lf 52231030431771) (lf 8043708259921224646714) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325151) (lf 1044926379994693644) (lf 17114325151) (lf 17114325151)) (node (lf 778329) (lf 107763145932836) (lf 778329) (lf 778329)) (lf 3211559)) (node (node (lf 128104984289445) (lf 16778534938) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147973) (lf 134148203429902) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 1108016361357885478) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3440993)) (node (node (lf 1089973376620331187) (lf 882780298318823432) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 120410953392339) (lf 1098960780235325462) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537923153974) (lf 115462009143366) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 7527109330774125920272))) (node (node (node (lf 1237015) (lf 6863008537417445982238) (lf 1237015) (lf 1237015)) (node (lf 1414164371881811994) (lf 1126034056388968456) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 6376087579) (lf 1107983372787269658) (lf 6376087579) (lf 6376087579)) (lf 3219847)) (node (node (lf 29140078370853) (lf 945844441561317384) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105529) (lf 945863679390810124) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 1126015366570065956) (lf 1777825) (lf 1777825)) (lf 3277107)) (node (node (lf 12483674284) (lf 17248337958) (lf 12483674284) (lf 12483674284)) (node (lf 8560262138234951729288) (lf 1098969576328445966) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1657395039200477232) (lf 1126008770439725106) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3309941)) (node (node (lf 134702859460787) (lf 9127018504) (lf 134702859460787) (lf 134702859460787)) (node (lf 121510330785989) (lf 9002758787979561713686) (lf 121510330785989) (lf 121510330785989)) (node (lf 9150697582724241866934) (lf 1126034060549718086) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 7895918115857467949080)))) (node (node (node (node (lf 40134926082057) (lf 8043492070646436053020) (lf 40134926082057) (lf 40134926082057)) (node (lf 101717107957927) (lf 9076545756577952743432) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 1071965573032230934) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578857179) (lf 1099009166532313192) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 10330573028833030774792) (lf 7896134291938117009438) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685107357) (lf 1098960780235292684) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 130857453813786) (lf 14832853149) (lf 14832853149)) (lf 3440913)) (node (node (lf 100067236446375) (lf 90170758299662) (lf 100067236446375) (lf 100067236446375)) (node (lf 125358554316997) (lf 137454523580428) (lf 125358554316997) (lf 125358554316997)) (node (lf 16040911047) (lf 7748515307749944885286) (lf 16040911047) (lf 16040911047)) (lf 3260741)) (node (node (lf 1071961176731410598) (lf 1044950573076250706) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131406606491847) (lf 130855171833870) (lf 131406606491847) (lf 131406606491847)) (node (lf 16309182643) (lf 1126035158719184946) (lf 16309182643) (lf 16309182643)) (lf 3359103))) (node (node (node (lf 42333143932933) (lf 7600896313666168111132) (lf 42333143932933) (lf 42333143932933)) (node (lf 7010591510958326464662) (lf 9002893888271801679880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 135249997512726) (lf 135804116066455) (lf 135804116066455)) (lf 1153060609606779068)) (node (node (lf 1286173) (lf 7896125290236420390952) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 801730896981164044) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 7748380198661611896868) (lf 6375989279) (lf 6375989279)) (lf 3277083)) (node (node (lf 57727649128457) (lf 130852689461270) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166964805) (lf 10066509838) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789388489) (lf 9002956955159259398182) (lf 132506789388489) (lf 132506789388489)) (lf 3359055)) (node (node (lf 11879653521) (lf 801715503818178568) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 16375513102) (lf 14027432137) (lf 14027432137)) (node (lf 139104664461525) (lf 9076843027138708570180) (lf 139104664461525) (lf 139104664461525)) (lf 8043483056850111528976))) (node (node (node (lf 82209907429036952849072136) (lf 9371927859933582409756) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639129) (lf 1071984263790657544) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 891803990382395418) (lf 16711885015) (lf 16711885015)) (lf 9445881518900173848766)) (node (node (lf 999903581619609750) (lf 9298140900131284402234) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 499769) (lf 1107976775717404684) (lf 499769) (lf 499769)) (node (lf 729121) (lf 1126007669988556836) (lf 729121) (lf 729121)) (lf 3326247)) (node (node (lf 128104984289417) (lf 945846092506480676) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906183) (lf 882795691481792526) (lf 128107668906183) (lf 128107668906183)) (node (lf 140203907735759) (lf 7305793456577180106802) (lf 140203907735759) (lf 140203907735759)) (lf 3539297)) (node (node (lf 1482805) (lf 9126920200) (lf 1482805) (lf 1482805)) (node (lf 133055538430163) (lf 7748371183765775745046) (lf 133055538430163) (lf 133055538430163)) (node (lf 136905775538391) (lf 1071984267951407174) (lf 136905775538391) (lf 136905775538391)) (lf 8855364976076177129488))) (node (node (node (lf 47832447049751) (lf 8043600158137004769310) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325107) (lf 97859890429964) (lf 12819325107) (lf 12819325107)) (node (lf 122060556427474) (lf 130855037599770) (lf 122060556427474) (lf 122060556427474)) (lf 3318163)) (node (node (lf 1315079681447600132) (lf 1107974028146950152) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1613893) (lf 1107993268392067084) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 15973253156) (lf 1892581) (lf 1892581)) (lf 3391797)) (node (node (lf 1351112876781576204) (lf 891810591411847218) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 745549) (lf 945853783786012686) (lf 745549) (lf 745549)) (node (lf 132507192074417) (lf 9002956961756329164850) (lf 132507192074417) (lf 132507192074417)) (lf 3252619)) (node (node (lf 12416622757) (lf 137448080490504) (lf 12416622757) (lf 12416622757)) (node (lf 14295916741) (lf 7748434234160559046678) (lf 14295916741) (lf 14295916741)) (node (lf 66528440393833) (lf 9076843034835289964626) (lf 66528440393833) (lf 66528440393833)) (lf 7895963151853741735960))))))
set_option maxRecDepth 524288 in
private def p30440 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d46720871c9e9f04642b8c0010ae21b727a6c231012d3d2e195872780021c9c3c986749e9310341954f47809601344384e5390de1f6a34dc0cd00ae0004729869a8b7f039c12a809e8b6716cc2df85049e8b06ec0344f43898e197a7a0c0a900e10dde11681dd0592023a1bac37509ea0dda79fc3b707413cf61df849b09f915e633385789e770f1c0344f39834e15da79bc66b04ce16e430a4f35853218ca799c5951e453bfe2848efe9e1f138c27383908cfb117426583b909f912562708f0f01b10316075803b092a031205bc0010cfa02da798c59108020f7a350c25908b21384350809a85f70bec08b4f2f87220c62796c5191e270d5c789425784ae0502352c3510d4a1c643994f2b8ee21a8e3ae86a29e5306bc1da805c9e4f102418e4f258b1a141c791c5170a0914ee29d850491c310d404848b186b20c6a362c75d0d8922562c6850490bf14641bd484d8a1a1412413c89510be213405a8826912b22c444a80b111c13c862c88e42916302cc05788b09e3f147c2b54f1d86b200b278dc1cf050d3c66288831c9e2f01ac01946e58ede1b92359c78b0d653c5638882e09e2714242a8468581d21a1234fc6b30f161a7a35bc75d0d6d3c460458e808d131a2407486b7013d3c3e36387528d431acc3c587568d0f1a1c35046c78f421b1a786c6f50efb1e4c3be4f0b87a239c40e44f0986fe0f4a783c40d1e0b1d1c1e8467b8cf60002781c0a101293c06287810c9df7102477d4eff86d60c6a3b5cef301f91a2e34586a48dd31dac374492583d61bfc358476d8a1e2492398c30b1de603ea2adc6870ed915662ad84ff0ab1173e3b787308b93173c28085c89dfb140c2a84efb8a1a0c7a1c6c31107191a16030869f0d0a1acc04f4ef98202061277bc329061a3bd672687248af706bc1da857a8f2b1e5c3ca40ff8e461b4c07f4ef38da21c863a887209de3049c0ba81dc8d731a2c35c4eef82020592776c3d50e8f00043a387690cf53bae28e856a9dd3147c19d46df804a1b54346c7910d190bee36f82fb06513b9e21a833a9dcb19a426884fc9dc7127c0644ee18592038276fc1b90202058a768c3bf1da13b76284831e9db71384324879f0ea53b3e077849f1d9d3b66077829f058a0bf276bc89708fd3b56288810c9da7142c0864ed186220dca767c4c509f917e626288c70bf1162e33783c50b1513a627484eb05f93b36337858a918f126424d831e8e1f1c3c17045f9877217e427e489787b60f742cd848290df225c026804b10dd225e44b8049118d3afe75f82e08bf30d541d045f58bea140c2fc4ecb8b32076a764c5950be13b1e345875e9d8b046c11f47898d0a1e22761c0ef095203223a6c7970e991d6e344875b09c13b0627283a09d7f1c343cfc7a10f3d1aee35d86a78f261a9a75ec47919ed1bfe3cb86fe9d770b141638e9c8d7b1dfc35e4eb98a120c7275bc28104563ad62ce81dc9d67153c30c4eb18a22043a484c909120e0bf2757c5950a093ab62c785049d570404754c2a304153a9e15181b905f93a9625386409d4703b407887ee9d4319442b64e9f83fe05140864e9d8a4e049a74dc1f903b53a662338e809d2f07e40364e958b3a1412056c0f108d602b2740c0f10159036e07682c901b51b5e74086d69d271ce43a24e919cf61ca2747c51f0a093a3628e85049d17015c36cc6d91cf71dfc34d4e6b8c9614742fd46498cc21922734c663092e0b84062870f0d871e5c3614e638cce15e4170876d0ede1c4a4c3c3ff07bd1dae3cb876a92930d5c19949418a1e141249dc5990a091cfe3d0873e924b0824087472d8db61aae3b486aa85d719ac3348e7b05d51a0e74683268cff1d4439646798cf2000233ece530d7919de00085718cfe19f227cc6830dbd13c636f832b05f71a0c39742eb93620444335866909e213a417585950a3a1894735847e85ef19dc393832a85d726c4088866f0cd619a427884e905f60bdc17582410ae213fc280856b0ada18943138395030e11bc13780e11282398c4a4892508fe13e449d80cd017a015c35d86998f261a624a0c2eb0ae2044417b8241130e26c433586690a02189c137866f09fe15b40c38e69128213a417582fb01c226c433586690a02189433784ff0ad613c423f84f989f213a41d08e7f886a025a2b8c9b10cde19ac3348e7f0ad615c428181750c4d39a673481189cff26c4337866b0cd23a2c73f4e638432398c72c4e8d8e5a1d4436e4e8b936213e427884e908fe166c282851f07413a2620b8e8786563a161ea8e838e4e3a063c987429cff18a4312850302ea15b239cc77f0e711c6e18786738e3619cc338c671000139f600680fe8da71a0c3694e7b8b3a39e614286269cef39343a04e478002391c07f4e759ce20f4a3a4c7510e9139ce3b487469ce31d243a886f8928308644a04e6f825e045a736c395067539ae336866905ee0bac2f885f3086e08fa734c6d70cee1bd40e64e6782e6043a732c1730215398e08c8e619c821bd272fc1c91cbb1bd472dc6770dae045a4a0c2171281396610c81cc8d971e443654e5783d2072a34ac7910d2939561ff80728def1da437b4e538efe19e2728c3ff063d1cee3a8873a9c9f0cac39bce450e6d39363c8871a9c9703f4724c0011c8f1b2c3c886709c8b1e4c3934e43886a0f82720c7930dad38fe3378669033215b271ec5250be5) (ReplayFast.packedGroup 6 0xbae1758976a123051c018508f801a0c3a846c12f0229422e0a3810a9ceb39d40e5508989f21d9a843c20d03be076280dc129203542167be832a81ff03fc185508384860492840c40d1d6541fe3ca87149fff3ffc29b507d8bfe175a83dc00d01f541e63cf8646a0ef130416186469cb7396c36650758ae2045a839c6930e5d41c60a38122a0df1acc04f46898d120b82398c00d06821cc2836c00b20d70d041858ef59dea0c9a834c299092e1e6c31950678ad2197a832c2610c2d418e0348067037e00c2830c0c9054a01c282fc4ed09ca119c2308ed6a0bb129482dc29f0191416624c8482a0af167474d5055836e161a829c2d301c141463938326a09f17fc299504d8bfa1762825cf5d0391412604c8030a08f0b3412150458c6a1e54387504388360f42820c20d024940fe10c8116a07b087408b503b881a40e61f183dca06f14542825035881a0f8c1ec503387763b32818c4d301c140be10d81cca05b19ec35f80b8a0570a8c0d882fca053147c19b49138c5a189c24e8fe09223244c48882fca04f067475050258bfe14da811c219039116ae2ff85aaa043144480381c10636407e1e08ecc9eeb16740f98f74a03b06f42c3501b83be043280cc2191f7b045c0948fbca02f057408650158f021b6a7decfbd0219402e28d900aa0272dec1a189d4a0230284038500f882e0ca2806c3bb066d402e0a481229d7f3afc3235009872a103419a50078a22162c0e081bd021508061008f00a00b0f0c76f50038a1605741b18554a0030f447ffc33d1ffb103419c4ffb881a176a500c00714013fe627f83369fef10347fac3ff07b93fc621a8ee706720ee47f84ff384ba19441214ff186723f141af8fca9fdf1bdc33d4fed8b360f7c1ee84211f953fae1ce8fac9fd3392407d4fe78c56189c16886689fcb18b431282a10c813f8e08d85589fc30a9c3204fdf872a3ba27eec2610c293f6e1ce835b066d3f362cd83df07ba0c6423e8fcc9fb3166c1ee4fd79f4a1b42124c3850631091612482e504893f5609b81169fa714241ab831a9fa30fec1ef4fcf84d618527e6c45d08913f2e23d847d09f93f26315864105c6197a7e3c3fd07b93f162cd83e09f871d2c7594fbf8a363efa7e0c67306153efe0a8822502493ef60ef81c89f77190c2ed4fb98a3606540a681229f6f163c7dac5070a093ece10d8f909f630dac75c4faf86b20c727d6c353066d3eae28c8357066d3ea610c85da9f4f0edc18d4f9d8a323e727d2c0050ced3e8e10e81188d931b241704fa18f021d8a3cbc7970f053e7e2ce8f949f3b0d5c19c4f9b88be18527ccc46f07a93e5e73987749f2b14242824f93814200c2509c00d000a284a7c8c1e903913e3e19e83e306393e362ec8531022d3e2e1a083289f130a9c3354f87868e0ca27c2c20d025204927c1c14702113e062ff85ac9eff0ca47bece8307a13dee04286ab0cf53de600386769eef19dc37c81c89eeb09ec0ed4f7384ba090a7b8c58f0c5a18ac328863905f93dbe23680709edb08140874f6b828a090a327c64f0ad53da629081950286048a7b3c1c90b5a1d643794f4586860ca27a1c3bb03823b3279fc13d000a03ea736c40d1cd93a4e7498774834f069c78a4f3b8e921b4279cc2ab0c8115d60c385750add3cd602d80030cf21a5c0224f298b3a08c40ee4ee38252061c091484d8b1e2132762c51f0efd3ace1f583d09d4f02840374e698eb61e9a4a0c511063d1e5e3a483d08f2719d472283288f230f4473b830e8eff163c4a0477588f20f523b7c39706551da62bb855b0ea91d8e2ed83d50c8611bc31646a181d21a823b0c0e71cd116fe22985be8ebb199c79c47518cc63cd238cc2631d4d1c2e12e8ec48cdb19b475946078cca181a302c6650c09191e33086468c8b198432246038cca180a318c6630c610186075806080bb03ac02e409f81d2027a04dc0e901350276074809c8c6b198c31a46338cc618ca2bbc6670aed1c2638c87088dd71c6437546c98eba1b22000c70b00011bee38586fa8d5f1c2c35746938e161a4a360c7510d811ab63a886ac8d231d4434846ef8ede1bba382c7970e091afe3b486be8d2f1dfc34b475f8f261d8a347c7930d1d1d663c887748eaf1e443b044e18ebe13823aac75909c11d4e3ab84e08e2b1d5427047138ea61382170c71505c11a0638982e080031a0400046758cea000202fc0eb00bd036607280d89dc3131479f46698cd23d0a76fc0f31e893b460798f3a9d8f03ac794457b8cce15ea755c4631da13a960778ee29c7f03b477047a184c63b7a335c66b1d4919be1318eaa80cf03cc033406581e60192034c0f300d1032607780c881bf03b406f45898cde16222c3c66f0b0d161633785848b0719bc2c146418cd6190230cc66d0c31197e334865e8c2f19b430b46158cda1852309c66d0c251846336861081bb03b406e40e181da038232ec6690cb9196e334865a8cb319a432c463f8cd618fa31ec66b0c7918ee335863a8f170aa476147118a4238fa371c2e10e221e2c371471785c2138476387168e1b1c3417043a985c21c6438b43a38752139c1d146ed8f421bb27b2ce450d99232e0f488ca9ec708340e64f61801a0c327afc20d03b13d7672286f49d173a2c08c469d8ea21a727adc41f06553d662ff85d89eaf0cac2ec872b0f031da43c04f5589e204627a9c4791d11)) (q (ReplayFast.packedGroup 6 0x18bc2ee91c18c5226ca76dc0f301e200b22eec62f09ee13ac17a82e90bba196c30a858f0c55177631780ed01de207c3f680f10bba178c2f0883b012601e43158942912303cc07687c3035e223a424c0ed01de224405888488fe303b40778eda8fd303b407780f10fd202c43f851bf81e603bc3df857b075e21642af88528ff302bc24b88ae8fdb03b407780f10ff202bc3f6454b89f60be42a58ecca37b017c34386808d9301e412686c901b13b6e76d8892a37716640ee51b984b6091a0cfc2d50ace067c292865ea36f09e40ed5155a35645528dac4c3088546ce32d90450cbd46c622684b709c146be13385bd0c3146b67748f3b205146ae19c83b9067546a60668080a34f1af405e51a589360e428d1c75f0d9939462888e50a3430d6419c5105800e44128cfc3e300e546761f58f8090bf1394273833b10be0cd2864c3b70b3640ac2cd8fc521920f7a8cdc30b06fa0c9a8ccc5171f29465e28c83570a12155217bc2f70e8546562068e86a14b0bd407682e901e2023c85280909dd7192c77551938a4206642b747f581da03c43fa807d113d46461ee85bb0be123ae4a6834311d5463e1b1816491c303b407888e0a31b14742cb850481ff003407f518b81361acc78a5189853218d28c3c59303b14616024891ea3073fbc0e6518187c601d28bfc34b068223d213dc59d04f6189a8bec25f024945ee1de913ea2f3098c12d8124a2370d2c2ff830d223614da388c49909861c428bbc363066d3b7e0158031078e3b7a3dac7c900f21ed234fc3971e95112e018802b08ba0f1c27e409d84b2116404e869f00bd111e22584e5088d45d602482bf01b145ce1c383890ea545c612e81b3023605aa26ac2590c05037e26a80de811b167c04681dd0593036c16480e1086245c2046c59f059e0234070917189920f828b7c46308b60ce28b6c4e309de0e928b5c3d11cef39dc186516985a213342f6865ea2371c843b2467d865a19f418d84a11e3140362c5900d1d990f2688d8589079200ba8b3c5251d5d459610282fca2c71a340125161846e049a8afc41907a145760a3850b0a36402c086908b22b70494166825b05d54246848826504be443e887810ca12300ac7689090a2b318ec32084e3093a197c31651579d3e0bf28aac37b0671454e5c283971ae5454616b84d501c1453e1f18070a29b127431f514b83fe04228a4d14902453d0e2908f42a29313fc0855147819201d28a2c1490a16042c0b8900aa287142c79951418a1e225289fc1b500d144f61f590dca277131c311865aa27311a42328f18a26f18a489ac62d0b1e1902899c4d122630b4432d512f8ad644b62b9912b836e3b3233ec67d09963c6422d84fc9e77130c79d512987160c2a893c4cf20a541fe83f8634a24b147c2b7512383fe448a4d8c3d313623e02891c159021944861a5830aa23f116c224511d80b6009288dc3c50b11444e0a39112a23311a430c51179ade0d0c6b15115894213f2889c10b05460432888c43f0129443e27f8124a21b0a9c7584393876e0e921c7c39309de0e3a885c5f30bf6117c30c510989a21972883c6930e4544161a1830aa20709ac2a2816ca0cf1344833510184d2023a87fc5ff21fb435429b50fb86820c3287cc3dd20b20f8287bc1910382048a87ac153024543ce2908572a1e30f240e180689e77117479d50ef8a4e0cea046c2cf011a133c06f50ed89920382875c1990a4243a486882cf01c143a626984d50ae50a760dc829d05f9439e0a4851b0aad439619683a0a1c703cc07890e2a14303b407890a0a1c7051c0154e9781de03c474b50dda1ba0c3a870c285090142c629190b0a1bf1db420550dd9cee0f4a86dc4191d0d436607780f100dd201e07980ed01e2201c3da804b0fed435e2cf83dca1ab19fc3b250d38a4e0cda868c1990a42049a867c0030ce9433626780dca197021c19586af0e5d432622d84cb09f9431e28e864b0be13d0e2b685731e86048a862c59d03b517567208e450652175408b4ef3801a3bca861c59d03b1430610b9074a17f17947ee50bd88be185a822c5151f6d137e26d84dd09be0adc82250bb886e165c1ee466d84d619b285cc4cd05a217b432d50b7855618fa844c1370a6e422408b454788ba11ac04a453b8a8e14ea85ac53f1d9914e6766863f0a7242ce7db8640a16310fc19d4e3f899e38fa857c46d0c3142b60558369005942ae2ca8e8ca057126c25083de9cdb1a6435380571cda021a7f8cbff07d62fea175c2eb20553fb61758ff09ee30bac7b84fcb85d63fb279ec2eb1f953cee1758f3c8cfb0bac33e45f985d617e2767c2eb1d9d1c6617587189db30bac76c44fd85d613f217ec2eb05f90c9620b83249db702c442549b58e421dda4d8c7490eed235679d83d28ed700343b5830c913b04a4086486b89820b0c76d48698d5602023c8c3eb0f211fae40e80790fd51f9e408807b0fcd2146428889d015e2352405c80b10d602cc434471187ae11fa175c9b505d61c444d84f858ebe1df429b8f850bb122de09b811490c3107c10e82fa8ff7218445b807b0ff542a610b81c8a14f1c8418650a5887e090246fc8df015e2172851c69900a94286118808ea13f1b2c07e509d88f20f4a84dc00d061542661f5830ca12f1bdc0e44ef3861a3bcc83d46bb819a02f435d8086a12b10041ee509380361a124bbc59b0a09) (ReplayFast.packedGroup 6 0x21241da809d0032004433b88290dba170c08d81130ac225e432586c8818303b407780d5111a030446d80d105860afc41384bd1189034607780d5108a03b444684fb05f2030446d85871d9a030c46f8299092e03c440281ad11ba116412c82b101e61f6407180d1104e130432387a70f521d6c1d483af034a235c2b188c481a313ec17c858701e61f64076888d01c612f42af88c511ae069425f83af0e2d030e17884f30c7e411432040c181e2035440281ad11ba116412c82b101de211407987d901da223417a80e305e213cc17c81af076a035c46f863f0c82163c06880c305260a5c06088c911861a142e0800f003222e408087a102da146c28240d181e2201407987d901da223407782c301a6033c15f82bb104e027446288cd0bba003c00c91711171030e06883b5035e1c5c17080c30d461adc76380cd013503460d780d081af06bc22c825905320acc068c0d701a2462a159c299092e0ed40d7845904b21c5c06786a0835b0ac406a80f1100a03bc42280f30fb203b444684f705ea038c17884f307e206b412a824d04a222e446688c90a961d3c46d8827076a130415986410c2a19b446f85d111a6125c22b886a856703c440280ef108a03b444680e30b4616f42dc88d911be1244229907e85630354076888d01de0bc427d84f305f2199c330866311ca236c41388df0b0e3b342ae90b2835b035424983f1035a03c440280ef108a03cc3ec80ed111a038c17884f305c21c3c35b8795056622e400c85bf11b20ac432088df092e1d42159c0d509260fc40d680f30fb2152c15983b511b5124e076888d01de0b0c15d88270e9e23321f8c0ef01aa2114076888d05e213cc149829911921e6446f42b381e22014077884501e61f64076888d09ee038c170870f0d6e1e5415988d30cda0ac446c849108a6470c38b42b38d6e115c31842b18b4616dc46f84970c6906b607987d9035a06bc45c854b11b5035607980ed01c603bc3f680d5015e0a343e582b309ae137426d8453089e115c22c88a71152226c45682b105b6209c1f88493075206b40d788670d1222aa249c4f701da0954128886710ea16f433643f189ee0bd407687a90f3a19242e886150b4616dc24942db89ee13ac17a82e90bc20ad630b91b30c290ac607680ef05620adc43f874f104d0ace07680d5015e03cc3e5828d0fda038c07782db10ce00640d6825507e2209c15988ab0cce0ed415a82b110fe1d3c456852f0d0a09540d6801901da03bc17882f90072202c04f81850d6a03d43728256856b095415a42b381e603b43e580e309f60be42c3855f097a228443883af1e8e0acc47191bc87e31fb412a80f301da02bc3e5828d01c6198415b82b485b703b406a80af01e61f2c3f680e301de0bc427984bb07e20b6c126825904a221fc45688750a9622ac1da874f104e1e3c2e885e5115212e432487a70eb61fe43ccc5b90c811e3e07680af01e61f2c14684f705ea3cdc30b8fdd0ff222bc29585a30c6a1e642ad857a8e9f13dc27582f505d2178c30b91b31fb90fc606a80af01da03bc1f882b305620adc438887f104e046c2e185610d8a1b2627582f505d2196c120859d0c551b1632589b28ac313ac17485608b87046c27582f505e213cc17c82e90c7e19042ee901d02ca197c2f5877e8ac3197c32e85950c5512f627d82f90ac2161a1f8c0d5015e12ec07980ed0f96038c07782f109f613cc17c83f1034a06bc43888ab0b0e1a242b18561113622844139137076612f431f86470ff239a2249c635115d0fc606a80af01da0fc443a87ed01e61f2c07184bb051a3c5435982e10c621b141d4874f0f3a0bc427986c90c82168c2e188a7092203121f8c0e301aa02bc25d828d1e2a1acc3f68493013d031604f80c507e200447e046c981aa02bc07687f90ea222ba344c4fb05f2153476646318036027a25dc0ed0cce1994455854b1159124e07680d5015e03cc3e587ed05e213ec27982f90036226c24986670cc622ac29c88ae8927035407680af0fda03cc3e5801b1136077c14680e301de13ec27982e10d8a03144288493071a229a249c0ef01e2460206ac0ef05e213cc078849310ba190406a85b90b6e01d215ac019035a1a2206ac4f305e203bc249885d0c7e1904076881f056a1fb427d82f910b618c476688591cc60354145828904e220b441a84bb105614bc4c181fb030912ee17882f91df1035607780f30f7e0ed40d7845904b219942d180ed103e13ac07182e907521c34170878f0dda1a8c30384d50a5a14bc2e8884f1056197c06a84bb0092012c418906710a512ee07680ef103e038c364818d1076407441840d581de03cc3df80ed103e13dc27d84bf09760354429885700be0cb40078378a03b0bd417c856702361dfc0b24e6381de124c42e84f305e2215689a863e8c6313cc178863f0c82163c31685dd89d60ba479291b2892703b4077881f056a03cc3df87ed09f618bc14785dd10b626cc31484930a5618c40d481a5035e20b441888590ac24072318c62f0c52116412c866301de03cc3df80ed103e13ac07182e907521c343c787730dda18142e8865f237e398c42c855f0ac2214c418804b0319124e12c866301de03cc3df80e309f60be47668859035e0ed41d48e630f3a03bc17c84fb1d9a216407684f30a5a213c31886330b4a124c42a838d10a1470e068809a8bbb))) (q (q (ReplayFast.packedGroup 6 0x191c41287a30f4a1e7c245828f0f2a156c38986350af211642d1852b0c32208a04ec0c3022603bc060803b016a03cc07680b30f72012c41083b50cce038c17884f3018a0274067857b0ee2034c3ad40cf818200ec05a80b30186044c07780ed00962084362852b013a031407780ed01e21f8c27b84eb05ea0bc427982e90cb6185c41182590a5a205406780d101a7122c244882501a6206a068c0c501de03cc07687b9076a199c07887e301c641bc3a940cf81de03cc07687b9076a199c27b80e305e213ec279800f06f62134320882509160a3c38a87950c65027607780f301da1ee41da81af01e21f8c27b82f50a2a147c290851d0ace159430b880d1032208c0268935125224bc490852d0a5e1754430867500220272061c0ed01de030401d80b5016603c43f184eb05d2030c067865f0bd217ac049881d102201f449f40cf85e213cc89b89b281870bc427980c30c82470427982f10c821582062c0ef01da03c43f1844f08b2207416d88228187044c07780c1007602d407980ed01661ee40258821076a06bc33380f10fc6038c2d180c3104a122c14786350f361d6c229844f08b2206c40e88230b7a0b6c407882704a2137a061c2f109e618fc2c780c30b821412061c0ef01e216cc03a404b818200ec05980b501da03bc27d82f90b0e012c25984b1104e157c40c404b818200ec05a80b3018a012c07680ef09f60be42c38ecd01862094147848b0cc603cc3dc80f10fc613dc17a80e30eb613843cd86b90c6a168c067881500360344411854b0c2a00cc480864b0c51034607680f101de1f8c12c809e819f031407680ef01e61ee407887e301a21a24411880904b2006600c809e818b03b407880ef0fc6115c22c881501a2208a025c03b01da030405a80b301de13ec17c85871d9a030c412828f0cc603cc3dc80f10fc6038c26c83af0766206440a80d50ac60344413880d10460adc0d282591d7d00ee06080f301da038c07782f109f613cc17c87e90096204c3e1811b018a212412c803b09b20ed41d783b3111e221c441858701aa158c29c882710da1fc416081a505323afa01dc0ed009603043f480ef10260314424845902361234071803b104e12cc3ad82f109e6215483487f0807703043f480c51092116412c811b01da03bc0258813091a13ac07182f109e60ba4089875b0f1a1e6c01d865f0ba2033c301403b823603043f480c51092116407680ef0096204c24680e30226138435c868b0eb61e3412c80f30f8613ec17c819f110e063c76684bd0a56030c43686070fe2069402685a50c620174444803b1105063e076804b023603043f480c5109211640778813091a038c089875b0ee2063a0cfc11b01821fa4062884908b203b4077804b1026123407181130eb61dc406a818f911e22442bb411388ee030206ac4fb05f2157c2c340c5823603b402580c101de035408980c5095e12cc44582db104d046e076804b01de0bc427d84f305f2199c3308663111e209c4498ecd0bba1902089c0ed009603bc40980c10fd213dc17a8453089e115c444888b11060b6c41380d1112200ec08986170c3246bc2f285b710e621dc3f8829504a20af43b0411381a22244076888f01aa03cc3e1852b0a9e218c00c80610d461dc42bc403b81da03cc3e180ef102613ec279803b071a2212068c4fb05f2034206ac0ed01e61f0c27d82f9076a0ecc447888301a3152476640c5818203b4077804b10261234071875b0e2a13843cd86c30e9a1ae406080ed01de012c409848d0fd20bc427980c5019f168c32087510fe1031607680f30f8603bc40982f109e6462444986410b6e16e4444887304a20a4c31880c4809703cc07780c101621ef40688847076a06bc076804b104e198406784b50fd213dc17a80e305e213cc32387a50f4e156c2bc852b01ae18fc3f8848b0eb6116442480d50c31035e17884f3226d03562d187a30f2a1e9c07180ef091618d43ad829508a620cc2de884081a3012c27d82f90b0e3b3406191c0809703cc07780c101621ef40258847097a20bc02489308097033c07780c101621fa427b84eb05ea03b417480f10096034406a88490e9e0b6c41b809300f2250c32582b481ab03cc07780b10f7a20bc02483b5035e199c25a87e901c6116406a875b0e26138437887710d8e1a2c0c7857922ea017c2978079022e00442b840d581de13dc17884fb09e6122c24484731096210432080c301aa147c497892d0a5a0ff41b8883c81a3030405880ef009620bc07987bd096a1fa427582f109e60ba432f865d01a217442ca884908b2035c245884b0c82168c06a84d50bd217ac3c38843106e1b1c03f91748097033c06080b109d60be4174804b0cbe19742e8859501a2212406b819f01a9035e06087e908b2096407980ef01621ef41da8667096a038c17884f30eb61e3430185a30c8218aa068c0ef01621fa407680f10e9e0b6c41b809300f224f2025c0f301de02c43de83b50cce12d43f480e30ace15a441f804b01aa0344424874f05b620dc4218079089e1252068c45901a1035607782f109e6122c244884b1082034e2d9864081a303cc07787bd076a06bc33384f701c613ec3ad871309c21dc439f868b0af20e6c02f852b0a5a0c8400783791079033e07980ef018202c43de87e901da0b7416180d3019e0afc15d8827105e20dc25e874f108e) (ReplayFast.packedGroup 6 0x141c5df4ef5886612f2763cddd0a0e37a274dc38b061d3a6624e847e90c7218c0e64e8588720e7c19d4e83813201d2738c1df017e0f3403a8099010514c60f485309cd71b7408b4e698b82189a731c2ab0c4d06de0db85dc9cc302f403f81cc9c7f1afc05e479788361e5a4d9c41b04361e5e3cb8f5893071d243c14427884e0d8419c49438e961c8c800830c927f33842838ce6926339a483b492f884e0ce2305c4270c152396261847e91c731f42868ca88387070c0e0802e91bf098430c48dd8a02036a46dc12f1fd123660de903290eb14047f248319062142c43a48d787020f52427c84f0a1a142470c48d588321dd206fc3970d350186066805700a6062403040db8ed2036c06f862c919b0d044094277919a09da469cd430a0e353a466c50b0a1e386213bcd010a0e33e2067c0cf04ed22864508dfa91931c9c40948c587d64272461cac70a222bea449c89318a922e666b850d1a01215e0668856915f38142878cee915b143457d48ab9b5e143470248a9872a3d22453cc9d0a0e32a2450c5071c09226e325862c9127144463e4891999a223e2888d64911b0fac8af488b90263a0c8af488988320fac7be8812910f06fc15f488582de3e0a441c02b1da200c243fc50f158d21de0de8ecc90eb20c42888db890e7192c0cc8f4290e30fac87d486d8252012a435c1990561219e2df8e611081218e05e86c10df121762ff841f04363d5a42dc6f90395216620f821b2195215e20f8086908b21148b28f828c17140427f860b0be1215609688539cb603f241ac343106921461f188d4909f37142838db8908304bc420484b824e097409148499ce20f52423c26f234d21160ac914a908704a481f4841842e045a41fc20d0132021241ec21905f520ee27f912e906f10647428812906b3bd488248338246049c12e816c8b4b04f42d2483199ae142467c482f841a2042416c23d024920ae20c86c490330e1440c482986860c9a413c3eb104b11e429648238832208623c8e86903f06d417e481b89fe192c8968eea90330cf418c42f788320bdc8af48158ce60b0a1e7c47900021d2c1e7481388320ca2408c199024d203e27184ed088513a617e84e909ee110a406c4c520b111de0508f03224e023a0dbc2d702a6048c0928477036d202e19e840d0911017602e8534901304bc09689dc900b08d404a47f984160a9403747f184ce18623f6c26508c23a023f4c0bf01751f8e14d83f08a6300342984121846604823e1c12901f91c4e28084ff0e251efe81187bd9ce20f423d4c21b1f663c347ac47a785ce0bcc0a690828f4b049c7b981228f430d74016479d85c60bbc176824302da04923cdc50109fe10848b783dc81470284051808b024a1e6609381b302d91e3e09e84e08f1b089488081248f0f192c3124771829e04923b5c72306191da626480dc8ec303c4077806c836f0cb40db832d0ab20eec2b185868eb710841af84888ea71c8c18746cf81fa425c36741b7836e15623a8c501055a3b64313474f8742131426581688e9b1b4c37d87088e7f07a438445318d9639343ac80fd061a14c42d647138c9617ca387c6d10df21c2638480fc8e17140427f85f70be6118426684428e1304a482081c88de308cc0ec442b8a0213fc11e864b097a04942f9842b0a8a09ac30c46e584620762364c12f0d451b16000874b0ee91b0e23286108d6304bc81246a3843a045c80a8f588d1313fc34446a181321ab4042468b83d2408a344c35f0a7e13f4263856a8cfb10941fa83dc8cdb01c404c80268c933bd41864635850a0e6a318c28503b50b761a082dc8c0f126427e45eb8bfa12ea2f4c6cb0de6395a2b0c561039117761b183388bab10cc1ee45c38d4e02122dfc1e9215116ce33f87212335169607e85a70a6d15ee09781e901f915e61bf852c8acb04bc1a0876a8ac308342fb455f868604b43b5455d890200ea2a5ce81015a1184199453980da3a64039452d8e8e0f4a270c007223503ae15a8176818303ac06041a98a323fb201ec1a90079137e1d691b089bb051c84844db8a2219f226cc03b1ee1135e2c88fc680bb06bc02e42978b720a5a26ac50d1e4d05a62cf83e082cf05a41798166897f142c87344bd8b2a39aa25dc595218d12d61e290b48967066487944b18a42409a24bc59f1d35125628c90028927147c7ed4491859a1c2a149c2cb0525123623291ae85af14648bb40df85ae037a244c5270671121e871915c890b09b4857447788be42fa239c2cb2275113e25390b687e3167c0ee43af8a220c6a1cdc59f03b50e361a082e18baa14da16ec3eb05b7403c20b8f7c8587001c1a5830c857f0ef403442bd8a4e1412061c341213501761da805d1e56030a15dc48709c6121215ac0a11e0638fc04742b3883e0ca2158c525047a049a14cc599046a076214bc2a704ce18f427686188527188c263865c807b00f40bf42598e9a1ac208dc11b0d6906b621f8338833f002c38d418f876a030a08dc55b0aed044e2c68e8c81c717fc7c240d78a4a141206ac62b0c52165483340d3881a0242068c5151f29033e384879c818b165c21983e0818706bc2bb40c1835e0ed43b440b38b2607f40ed409d82ba042a025c199024500ee4a984f705ea03cc07680e301de0bc427980f1018200ec05a80b30fc61ee402588210cce06bc1da8113013a209c06b82b70c7e)) (q (ReplayFast.packedGroup 6 0x2fc04c806e84af20ac074c0770796158407482570016003400386090f9624fe8a289ba8f971f2c28381b68c13095c003800d01d2158449f860923662766283851b1d59182620d821b0c12033404386a70e861dd249fcce9090e293212bd10504ad06de28d81b68f97146c16b85dd06c6054c265855708be1112371ce3f016e39c40e542578ac201dc074851b038a095c3d383cb127e141c75686e305762f3c0668a7908f238e40328b3321d6016c3e546e38a361774363840d041a1b8a49fc56101d2095c28d80010e7a250c1f584790d8a2cbc206838b227643ba363c51b02a60492304cba1225a27642438b6081d315840748a750016003400386090a32001c006800b0a0e3ab43638ae1001a002c28385191d5a106c6988ace8d8f2b34104893e8c13141c586841b0c121b1c8228ce51a6342443ba4a7581d2158453a825696bb1a9c3a183d494eb441428385191d5a38ca469c40d0d891b8e84b8bce84af441412b46099a6e411469842578ac237aa074c5610c12234c005800d000e0fac2958a750836086c83b83d104e609c43a1874b0d4e39043be86fb010e021407481c9019a09440ef825716ba142c086815d1379095e2ed85d91f46045c33081a30dc6095a53acacd118a1d2c37d893f03be072410b8ade927f142c086815d139d234e41386098ac218244698a7500162b2c5978add08f224fc87d4a75a20a38ba469c00d220a003428c8d590d8a471c20685dd14e918262b08df5239644122b0c5610a0e234a2b0c6090a2e1584005800d000e402c0db89c88ac318242b085950a2e3de43628825081a0fac244853b009638a2805cce3090e291a7bcc8271bd134362838f328c1318242b0800d00163ccc4b3c50b158d24fe295827691a73ccc2b046098ac201dc46986090a0e165428b81c50d8a209420683e31d9217dc834864d04b608fa469c561127e234c41385170a5609dc75748d3904e145c29586c5081a177453491c711a63aba49fc8271a66085c7a38f71104a19e413781df07c61a5c7a7818702ee05e40398b0b017e45722b0c93f0ac23434003800b12ce145c29591c920162b3a686c967104e3de48a28d0c92cf145c4b38f798a0e035a4b3c00d23862cc41c586c510163f022b0c93f0ac23de400391cd238a141c8e78967198e470451051cf8b1a141c23c85170eea0f4c20683e30bba41a41048a0e92cf085c3a1874b0d4e390437d80e9039a0724139827103be045c1278966a39b24fc7bc800b0ac223143a1874b0d4e390437d8ae12392085c07481cd039209cc13881df03c6259a8e4c50b1a09259e003852b022e046409481a3021a05044b386e2a38b002c5984f798ac2145c4138f790a0e163441283e320d2077c7b88209198d3de603b882507c6356c6868f710a161b140ef8f6d00e201cc206810d04d2177478ace8109da03222b0c517001a47148e485070b1a182441283e320d2077c7b88f1514423de42b086c49e2b17741b1840d0aae3c543ba51c9801a356c362840d0bba29dc8e3c12d218124fe8e491c7127e001c8d9493f8a56209c49f8df70b1a20941f19069041233aa8e3d1cd238d1b1e28386c719d547360058b0ea397002c58551c7a38e209c6fb51c9a38a3c946fb4561881a1be42b051c78a0e163441283e320d2077c7b88d36a38b003441351c3801a0fac0f4874d1285470610491bf82ba3b4a8dec0cd042e218a8d9cceb090e293a8d8c41722d521b6290886c85b70d0416d51af8e561cbc37b91a789f240623dec4170f79462e1f58f7ea2d700348b545c3813e170a826c4191e960e0477647c383be1f0a05ac6ab016a021a786cf0d0bb11ef63de83d10e861d2c72086fb209a408a492c925013d46261a0812f05f5402e0d8890120153ef610b8fbca09b077c0e3904c8f7b105c3de8e58a307116c2fb40e981ca03a4040500ba01606c45325017882e0f42363c209202e293a182c67f0e92204c182915e81b31b1c06c51818016000206bc58d01ad1dae000876a905f1484417517788361a8a8bac4cd0cb13c5678a8740a2cb164c282515d8716011a8adcead1c11455e0ef81291cbd452e12e8240a2770e541c15135800e2832896c41b07d61ef47d9511b806200b40df8164a20b106c10d867b1dda1aac37b8087016a40ba880cf6d22ad39b60668e6ca1f7106c84883d4a1e7106c1e89091842e4242873c38b15b1431e06680bc9cc31af437b8e609d0b148c7424e7787d639dc462455d85d213cc17882870ab942fe1c58a9aa16f396c07d50b5a0ca172a859c65f0c4942be09783d10dae045a854c4cd0cb9427e19e9028a12f033483fd07f0cf538fe0668e3f0cf542463a1874b1c821bec08b901b2045420e0058676a0ff1aac0434f6d83063db283bc41b0f7a40ba0d8d0e3036141be2c690698c12172a833c6090be106c68899071028e422c092810d03620b348bc82fca017402c0a4810d22b6042a826c89d022d0bae8bc82eaa083002c56a50338596197a813c5cd0b8e407613390bca02b41342e55003842e3d3a7f6c38b211d24fe49f850f0a163782379c6f30eb23e027edcc310a162f8a7e3c50109fe10fc2fb4771987a143c5f14225844a1dc27c2ccff0a1e38a27becb650a1e2efa7b8c2171eed3d260058ac29e8f085c8c14f37800e3cae1a58fc09e4f0cf41f1830c9e2b04a484f4ef99766) (ReplayFast.packedGroup 6 0x267c1ab81490aad1576275855ca14b071485251fb81e603c4015802d23f304a419e82faa3eb03b407891f4a3ef03b4078843f0121262e20c841f134d262639c8678900f13ac27d83a101da266c40388d100f2227a437c98b10de26228fac235011d45fe2ff9088931721bc4c5834711e5266e1cb899a90f7147c74a47f581da1fd443d4e53872e0c9a4cac09107ae01ba4acc3431f811e1e2ca8786926704f409b89588fa703cc07687d291f7148c49d486fa2fe23e41a18994874f13ec27583a705fe13dc1b980f301da266c47d893306861f4e4378e530fa6013c3e24e5381e603b472951f38806101c27e51f1858626d64da8f80a3df16640ec51ed84d647ae0dc816aa21f05140f6910ea3d3132c2225139a272185a7b7c4651edd478e28591e2a1ab0d1c29b90d5065106ee2888155037600ca8f3c3411ded478e8f18ed2a3cb3b548f1c29d021d47868bd80328fc708cc3f186eea3bf131c0b441218a4a04828eec525046606ca8edc63b0c8211ec2519114a3b3185c85e846507b906ce09281b3024d44960ca8123038244928ebc63b229a470431f46698ada0e7c32d465f8cbe19a4266816888cf118423383dca3ab0d7401750918b3238f4848845f0fe11bc62cc86f08b170b9c2a4858a813b142c04e51d388b6128c27e51d1859e025406e434f9bb611e4648432386460d3a40fc2cd103d473e1628246a39b144408551cb895619028e4c4790171471e0c081550215452e167914a837706ec08551c58a4e06c28e0c3f916dd46e62ff834b21113c4612f8f108dd700341a0905082ff1bac0bf4f8d8efa3904722841704323e3480751b3844607bc0ec4691833a4582074c6910e42009c074830c9dbf028476f493f8a0e10045b7859107ba41bc261893f089145960368071094a032241ec4171079457628c85049e2311847884f67842e3d9a8abc06302be0db4019418d833606328a7cc8308f236da82bc28520ad452629090f70ad93af675e8c5aa27707d40ea512d8b26076a88ac59f07bd41561dd856320a943ee12f8ea500d9024e85d8437046a0a640358092a00706642908233024d3cee10f878d20063cea85bc4ed090542462cc82330a4a17ea834c3f123720e6a805c59d236d2d7620d8b5d010d400e1108265011d2e960a18ba49ce30a247384ff38b3e07627bcc50103b13cee28181d89d330aa40bb4e8389560322738c24f0e193986118811e9beb02840484d318b323a32672c27f050a196a5d2c181032245225b7c59107bd1846234861096c3163c2e685c708d2099c30b464f8a3e0e7c3274a85897642ac25e82610a12186253ac34720a12496492831c927f3dbc2e54925863e3cec1ef48d582521b3a422c31d0636116c88a48378682466a411c2cd047d204628391648f4f08247804751868604b417d470385de1d42380c51b0f4d030633380c089bb0bcc26e44278a46109a377c5970de1177628c85dc835b148c0d64609810a18240e441eb83be01c2074c099229d027e04f86ef03d6002c04f80e9150a1bfe1cb88228ddf0d0423c883683d720ac04fc1eb013e001c00587010a4e1bbc38189b708f2272c408820d0dfe0fac4e6877f13a11c0e29390e320e2065c0c8817110891c06377809f00162b6423c81eb013e002c10b8a870dfe2c8459383eb1d8a2c8a37fc0cd07a61d0c3a2874b0d4e1af437d91a90172072404c80bf03be01b237ec10f22ae042a377c09f0ddb0034370c00b158d0cfe0cc8521024507ae04f800b160d06360c982fc813f0cfc0f5809f0a4e03a403b81c50dc206348828e2a8dc307ac04f852701d201dc0e286e10dcf0664371c8110246097412182d11e851b868828e388d6f3a6431345c3838240320f5c479013e03a40f5887300021b1439e840d21de0e54590827187160e0a0f5c09f0dc209bc293847907960aec01d8bc3019a209433c83e30d7a38b405c8199102202fc091817704721c64039418d833220440918ff31e8504d685c8f42813f027c09a91051aa104d6370827104e611e40748217220a3dc441286790cea077c1f183eb0d7a1a9c09a80cd0172020405f8e82826b19d47208f71177221048609003026a04cc0f5818d0dde1c0204fc6e104de03a4291809f1aa6165428285c31a99027e370827104e603a410b8f71104a19d41f583e50d4e390437188412182400c7ea8135026607ac37e87030dda1adc0c6809f23511b8e29186e104de38742ca85051c2e170e2ca83cb0c9618b4313849d08fe139c1cf881a867f0cfc8828dea867f03a419f8ded10e6379a243d0f71d990cfe19f86751c821a9c000874b019a03a43708825118a09c41f284871bba34bc10b8f7101023f5486082551249121e07486751c8237744208d2e867f0cfc0748ba510e62e7a19fc33f0a3a2e7a19fc33f090e2e943bf8b60890f121c2e146e188f21b1433c8e610cf5170e0748b9a890f2dbc09790c0867f209c5d04257869604f488e41a3825e42da0a0c67b0dee1aac1f180cd0dc503a612b8007001a002c0a0893f04ae0034005814101d2121c363820d083229f406680870d4e1d0c46a414181d2095c295814100162b620a0c007001a106410b83050dba1be408c8117039a07240d18271049e050437386e10d6e1bfc0f5888d11121d0c19f85c2816b085c20c867b1dda02d47a3460983be026403845618106)))) (q (q (q (ReplayFast.packedGroup 6 0x5c17a80f301da0ba407887c90fee004447387cf21c6243411f890b042e21f20d7c7b70f5e005c27b84eb05ea03cc07682f105f20ba407888f30012001448a88e713463c7476d891108861f7419e841910261c9439587570d56240c3e480870fee093436f85350a6e0ed40d784590d09240e479800912031ebc470c8e1120523ce3db87af002e13dc27582f501e60bc417c82e901e2242400188ed13463c744af84430fba106440e87af123e03344a2481d81e603b407787c9006a2072475c3411f8123a610b86fc8f6f26343db800b123123860668904900310647a547b792320e2c3db871a8ffb24e44d487af08f238fa3f7c4191dd91f9620d8eec8fa30d0c82847cf9d2e241a3e2c0cd20591f060fe86348f77147c756438d825e0e323dbc3e321b11ece0ef8e468f5f005c49e47ad8012391a3d5c00b0e9f0e2c38d46df825200aa2e2c33d1e3112062ca85f6802b03cc07680f10f8a00543d6414981e603c41b5802c81a7146400b84f709d614247ce8f3312ee111200fc59d050a077200dc28507e1005e0a4801f050a00ec00d846f002e034c19e84eb01da13ec27980f1012211fc38888e711d210344708f2f11ea23cc1c58556803f005c480801b81a60cf476d40178292428400b801b128e007c4b690d901630f8c412401f81a6052485088e1134625ac1a18968802f003c069814921420bd407982f901e2005400980170dbe1eba00dc149003602c400f812d1d2e2512058c00f01a605242cf88e1129a23ac1a3894b12a203444aa401f8036052407680f10122023c206820d022e1b743a4801f08de00ec1428956803f0f544a7401b8036238400f80ed01e2249a00fc0d3029213ac07980ed01de13cc078801d003e1eac3d680b1015e1edc87087b28037034c0a484eb01e603b407784f301e21d3c00d801d003e1eac3d680b1015e1edc3d982850902171474b895c8b8b034c0a483430b89006e007814921420bd417c801b0dbf3a5c0b1401b8e9e052427580f301da03bc27986df01a6052407680f100361fbc74b918524091d3e069812d05f2052485082f5001e03d40b184eb01e603b407784f30e9e006c36fc7bb0f8202bc05887cf0dbe1f423a7c14909d603b407784f301e21f943f780af01621ff440086df850a120a069c14921421d3c74b80d312b61b7c487896b0fba257402d812d12e11b7e0a4874f1d2e428407680f1011e083436f890b120e04b4002907492e300944b2c68d0ce11b7e4ad874f00b6000c07680f10292023c1068091081a238474b90a112ca1b7c4b68eed08de1f4c4bc46df825a1b7a4b2c0f101da0524048840d11c2257c776846f00760a144b246df8dbe045a4adc1491d2e1d3c85080ed01e2240c490891f000604b4493c08f113319dc1068e6a8fa70a1401d474f81a61d3c0a490a101e603b407887d312d623d4047820d005604a483a47d381e203b40a4808f11c213ac279847f12e200ea3a7c74f0fba1f4c473800911d91f76487800912b91f4e0a490a105ea03cc17c80f11db6463c015474f9d2e05222e2ce971346256a069c0ed01e217140694373881a1e4a069c0d3029242844ba40d381da03c406991f7001e4294190814909ee13ec19482fb0e5e04b427c81190e9e1f4c3ee83731346480a3eec0f301da1f7402488988fa70524493892c8e9f47dc8fa8321029213dc2758441124e13dc19084eb23ea1104194872f09f204640c391f7001e052427d89a306e61d3c3e951f7a3ea0c848fb80ed01e2034c3c991fb11ce002c4d188f2a3f7052485091fb1216002c4d18968a14b47d419084f709d603b407883cb214947d68fa814892f305248508978a40f103477652058ae204520a4c149130925c60e7876092c3145474a493392c224cc4b84961825a04dc4b049279d2e268c48f8751124d480e74b895e932f0f8c847486f801a03f20a4c86f029223844cb4995830a05da437c86f029203b407780f11329480627584f309053d8e0ba81991fcd21be0a481c505ea03b417882e901e200ec1438fc5086e21bc90081490b36071417a82f10a3614147db850b134f082c3b0486f8292269c47084f701e613ec0788371005a052447089a710de0ba417881c500760a1c7e2840d04de0ca439586f71ec54806120808e9ec703b40788f63011d269e0a489a381de03c41ff806e8e6f00147a54557872e1dbc39b8382874f146c7ca4149838a0e9c0a489a70aae268a36cc0550db204524d1c55d2156268a8ffc00523fb04b4725455785ea0bc43b085570a22082a75cce57132300147f745ef9d5e15721d3c0f101da023c0a483a7038a03b407880910bde3ae20a4c149064247da1d3c149064247dc27d84f702920c848fe837109d60bd407980ed09e60be4078808f012208f42f791ff0a1e0594766803308fe00ec0ba83a10ade0e9c4c851ff81da03c40e2855d011e02442f78eaca3fb0714686855ca3ef13dc27580ed01e2429622080909d7321342ae41498292269e07780f100de1d841f181df01da03c40478091041a103478549a586ae3ae24cfc0030ced052607680f1132605242e2c20d011d05268528527038a03bc07881490aae01bc3b085c51d5a15722abc4f709e6102c86c4149a14a47dc4d38527038a13dc17a80ed01de0bc40788761012201bc0ef840d081207244d2861504161bd4288877d1eb2) (ReplayFast.packedGroup 6 0x73c7344093811a024a40fc2311d3920762b9833b102f190c7fd481390d219ea406c2a11d05201e0e0825d01690a6e14d82c51e350ece325856c80930ecc0244803850218b416881dc8fff22c41ac8ff88ffb13141d247e787661f9a03ec07d0d991fee14180b48fef164484a41a58a7a3b3202fc5410a09012602481a500bd1fd6136846d1d01199e236826d0c29069e33381a68fe717847cd47eb876e0e423f3c45704a2424a163c29b058e02d23eec5270246049476a91cd05d70b3417547d5800e002c4dd47d39aaa07a468b47cf9a8a04f466147c98436085c50f47c794460d0451247b9944628941a08a288f6f445c3dac3470696357a220c4cf08811ec61ce80d28f5f00343b54761a3a20382396c38b1ac915262a4837a8e33119403a401187fe004236fc4c510bd1a2629390ef235613140694685814201b415491648c0f131424c83f301a603bc7d345f98a323b9c21a814109e517be39680868abb052c0a780b489fb213432044fb8b2a226a18dc3b706ca0c6a27bc4cb06360edc19744f387ba20341f044eb86c600ba274c2ed04c6459226dc00d1dd912fe1cb908488b30d04184401180220f72225c4f1022911161dc83c51dd50f660ee81d91d760a6c05a43cf826e1382008c01112490bae00882ea876b004440f418d80220632197c01110890bf600891f285f300448e942f580224792178c01123c50ba60089100853b0044344424d802246b20d7c011089506a600884da82c70044864414980220a720a0c011035103ce0088fca81e3004479e40ef802217e2076c0111dc9035e008871881a7004427e40b580220bf203fc01109fe0cec26291ab07ba1e6c303407b8b76119424286190452025203cc4ff047a04942fb854504d616ec2328618807f10347ac403b9f7618b201bc2352375004e0098336806b143406b40338a4a24ea00bc5191291005627f832f0635004601a87b71346005c1f18037002a00443d78033133a264c4a6841b079d00ce00a87af1316004433a867b1c8a39cc1e8876f1259005e3d7801509ee005c2758037089200cc01f803b04de00441428079131619d403d807d9c8a1dba03cc7af006e0054008899d12fa264c4a68929028241da01fc59b07b100de01b87b705e20ba4019803b050e034c01b82e9006600ec07887b701e63c741378017002a0bd412182f9007e144403c816b1d3a05bc08781df00fa072c4c2407d80223fba03dc01500221ebc4918935123a441449640798f6e1444732403f85d200dc00b801505ea090c07887b701e63c7427b84eb05f205b403c8527007d01e607887b701e63c7417a82f902da00dc1748017002a090c27b84eb024a00fe03d803f1346111201fc03f00f100ce01987b6806f3a5c07887b701e63c7400a801709ee13ac17a82f9006e111405a816300fe01f401fc03f0f5d02d6275801709ee005401b844501e21edc0798f1d09f60be429390ef1f3a20cc0cc83a480ff13ac00b84f7088a03c43db80f31e3a0bd417c82e9048e058c03c807d9f3a01ee49988f911da04bc47740798f5e03b407887fa807f00fc03f807d1d4500fe3d780ed01e21ffc03c8864802b1edc4d18035002a13ac279847f0fa500d690087b71346254c01d826f00221ff200ac2f50f6e005428882f10a1a269a00ac01705ea0ba401a823f00221ebc27b84eb006e157475785951d1a148c221801512422474494892d016a248a01bc9a30f6d00d63db8525134617ba00ac99b09d613ec1d287af01e21fd4403807f002900ce27584f3134611fa00ac07b1005004e2918444802300443db8013002a0024001814911d9005600987b7120e00140a488e680271edc28482f505e20be417489a31d2e004c48689110066135400a87b71e320f8c28487af09ee0bd448d861521e612fc48540338f6e268c00987af06ae2384126401380263a5c3db89a30066000c47b88f10f5e005c27b84eb05ea0ba4121844511fe106c10d803680671edc74b89a30a12005628b85ee80271edc07980f106d605740194011835e004400987b70f5e005c27b84eb05ea03cc07680ef05d203c44d18e97006a090c2228014806b3a5c3db89a30a221ebc00b84f709d60bd407980ed01de0ba407885ef0a4a148c11f8443002b005401b807b0fce00d43d8403781e603bc41c80350fa900563d780f301da03bc078807f0fd600d43da4013920200460d7803700221edc78c83e30a221ebc009801511f2268c74b840911ee23c447e89b311fe00fc22c88f4807f1ebc00b84f709d60c8420c8443103900563db89a301e21edc0798f1d002e13dc2758443103a03c43db80f31e3a00cc8718e97007e1d82009c7b701e603c447389a31e3a0932008c0ed01e2005400880130fe5093617482f505e20be448887af002e13dc2758443121e106412640378f6e06bc28880f50f5e0bd417882f905d20ed401b87cf1346244420c841b121e246c22cc5230bdd00de3db80370622436201fc1010f6e14443d7803f083225b44748980807f1edc28887af12d623a44be403781e603b4077803f0f7200dc40b403f81e603b401f80350f8d0ed60d783b51d2e20743db8511002e13dc27584590662268c2f7844488b31edc00b84f709d6268c22143b5835e09343db851101ea005c27b84eb05ea0bc417c82e90f9e268c2748445066217ba126c0f50f5e)) (q (ReplayFast.packedGroup 6 0x3cda101c2031e8111661a0845920760ca2483c13d000a03f2330c511120d13061f584be88a71984260425989ea096214bc0f5052d094622982508b0314742c0419d8a4206723e3c00712b11ed63da87c6a06708cc8484eef83723bba27bc35909ed200e2ce88028b9b10242e640798a0201e217ac51105e940be29091248e070bb4381491d8b1a24723f5c49b0fd53fae28f8feaa05b06448a44e9984f23a6280fc50720dd1876150861c924f126c49348158a3643d2348c5210d2112d60de84b48b4b00142d2435b800e205214ec35b05390ba65d282e89ff717dc26685f291ff0d1c09b88ff1f0d3fe60b6816704ba3a72498c51f0671130607284c112610b4e16982cd011d3f2e26584cd0ae5019e033802c9f770eec2b94fab8432086c5fa4b75976a2d9c5ba8bc516821b245e341af8e2201ca033c0d308c201a403381bf035d3e9e10c91889ef32e441c58a86864711341914bff985a08645ff4f6f81e23f127aec1e103ca16c259acb3516e13c5e26690329dcb18ac26386269d7f0ea426f4b6b8936130c0694b3596922dac59a809f16d93a0e6108397168933162918433066523ae00588ea943b0dac7d891bf02ba3c5a4d9c6ef04661494772448d9fe6167c0b490d7136617ec28b848c92eb130c85b8448890306b4858843f0a3208f4158882d012e153c16985f50ad21202113c239044e02d23f6c7ed07b907c60f881f701691f3e0fe912d08023cc403a849f20b505560aa81088e33002c54846c3841201ca31ec7230da61c74720811710de08344ba463b8a4e048a240d0b1087e148c24091090be916e62ce86308b6f14641ab85090aa211944d245898c6e0e42215c0a100590fbe21590aa84b30da485680ab00d2052c01840478d2a3934023830f017e467a128c25107de096404d4583824e059225cc1c102c906960d285830b1212e413680750b6b0ab474145b18cc23afa2c4c5b70d8512e613385b90c2509b6236826d0c2d0b0633082c109721c5a2c1c51d0b0512ae6628a1d027a351a14bc2970f9e286a14bc12d025e297a0d2c1a505de0bcc14b861909da190214bc2970b6216d48558582834b0a5c2d881a52156162214bc5b1052e18ec2c6848509560bb415687190c3112ae24282970c7a128c25580748c773d7476682ef0c753d762da85048b633d747b786130b6214127b7c2f31d9939c633082b720f239c27aec5b5034a0bcc309461d8c3a453279ec59f04623b940ec4f1d89ce13d42214e4f9c9e0e0a78dc12f10a526ce1f885f70bea14741494607a16210fc291859721762194721860713653bae7f98ee5858e0fc25b7c3fd16dd3b6e1f18ed98132217a760c2090eda1e9c8f685ca9d4717dc2f982cb21510b1e0d9812722f20b1a74bc509002139ae0fa900a9cd33d2c1be871a9ccb0f841ef83f7885a0fdc0694e5b8a2207e40a481d89c7f16446a2c50d0021330e27f85030b9511d623a84b907a92d7628088e78682239c7c549bb867247a419b49b3a2de17e48aa49a98a4e122401481249233142448c49a787820cba4d1c59f002126762cd8010933714341fe831c93270d0c003919a931b0284047498b863a261628083dc9303039c07291c892fb04a476a47b1873e1ec227bd1a109ee0cda4bcc40700e125d60ef918692db1294205496b83fa461a4b4c4171eae0cac84285a72095257e25e84bb1ede237a4aec3eb082e12fa4adc00712af002c4e4495184360334357cf59010e1abc3c242eb8a061404092810d02460bac0854949929207e44a881db03b214e45d28ed88de307f437847d5801a1f524aac57d0765254e242870a92a307e4372419d833a3d0c1688126929f08f425e494d8682403a0abc1570215252e2cd90369293087c887494789ea3b0248dc1531235251601a9199090924f610d8b5c927308347bb49358b3246cc3788525046647740ee82c7024d24ce2918433125b0f84494c3dd067646ac262849922de034a493c4c5076e034a492c4690c29248e0fc8f7902190c6e28485dd1f6222c416b845b0942132c18d80d292430d5c28c84330671182635586f70c110526162810f021a09740a441b18a2206c248fc4652305247628b90669237146c091836b1dfe00bc1e1913e876714741d945c587c6171248ccf9d1f560d5c27b49159eb63d7481745cd8b2614342e6912d101a01ca105c25b04820b8c10541cf839e07447f3422d845a09fc0ea49119eda043408781b901692116422811485d70474175490f8a4e0492486c2191fa916063258eeb225e160480f431184d205aa0ddc31101423c740dd83c300d1242e038825b0ff1241e3c584a9120e043a484c4ed014a217a483c2a50191241619c8df5012202941bd4903847a0ac482980969203151c8aa48ffa0e6009a11bd161046e0b4c04748fd868627da47cc0a107c237d4264876091ef028c1ee48f381420f1a051c0a300e201bc8bc88f2878f00c401583c706e123d605083df07ba01c40378431054a127c1058263035d1fe63fc807091e70a9410548f1825e0864477ce5b10dd23b61a588e9843245fa473c40d20720c32470c39720d5226e17782f3041521f6097886e90d33f5484486dd0b4e429a35ac09b031e156c35a4865886a01fa42fd06100dd04d60cc813521a11fb63f6806e908b0134012407f8a0201fc1f040ed867646ac07648398a02) (ReplayFast.packedGroup 6 0x2a6c07487650a6a14dc0d385fd0c021acc7e385f701362c1c20688fe80f30764575405d85fe0e3c128832103c2168c0f589c900f22b64283850f02ce1c540ef887f04ee04f40068501164e01741bf84050c622baa202ceed218206d4588405d8696448445f88bb0e3a0cb43478e410ebe22f4012884500b909462d181eb139201e4283850f02ce09dc1a5887f027a0bfc12841e18b4609dc03c81eb0a0e143c0b389c9069621fc09e82ff03c2094658383750dd60e3c1be88ba83c310340f589c90e2a077c28382ff09fe455419c84ed08d245bc23585c903d6272438a81df164e18e48a3407983d6272438a81df0a0e0bfc27f861d153601e41288b0703c210348aa8489014a11a431e41e18c3a09440da8b110b4609dc0f589c9069621fc54d912515d645ac1f2871503c20034338813d0d1a1d5c01280270d6a14d2128c0790c3a168c0f589c90e2a09dc1a5887f027a0034280840516220f742068f871dee1c943468e4d004e44842478250880b168c0f589c904ee187454d834b10fe003428787930a0213fc2068417164a08f441681b3220617da03cc5a303d6272443f861d153609dc1a5850705fe13fc1f1840508022c448b5840d22aa01e458382db164918762d1827703d627241a5887f0a0e0bfc27f861d07c60b0c38e8e45080a100458888cd160e4554206916a8c7b01d42da85c88c3b168c0f589c90e2a09dc1a5887f027a00340ef86710d1a19b20f5c87f001a143c28384ff03d62c1c30e8aeb0c7a203456c86030cee19c400086d10df239344a18709061a2c440ef833d0f3641fc79880731d9e434a406c1eb160e18f430e8aeb10fe00342d1827709fe04bc86081b516221c7e00089428c7b07ac58383e310fe00342d1827709fe18f4094812f15b22a1c0928123041a061c01580a1153619d47368ab28c7b07ac583861d15d621fc006863d15b21c7c038809901422a6c4068a870cf61aac04080cd156520360508a9b041a086c4d48b2508662c443c4c09f15651c7e43f84ff03be081c367820d024a049c0cb855c8c7b430454d80a100e2077c367820d04324444592461d8b4609dc30e8ad910fe04bc006850103fa22640ec461d83d62c1c28084ff21ca44940fe81db0c7a0f8c8b784010c3a0d744dd463d8a0e01cc038880d04da172230eca9b16222c9420d81eb160e21fc27f861d22d601c419e80ab1375187654d8b2503d62c1c43f800d09fe45bc31e833d061a1c7c73990431622187403f463da2de0ce44dd861d885a0fe4069460386ba434c2f2c39d164107ae0f58b110bca10343fb45e58b4609dc1a0887f001a1e4a2b2c50107be141c0ed861d0bc907ae2d18277068221fc00688a11536229c56c812f0aca479c19483e30e4a1b2c05081eb01f915962d1827710fe229c56c812f001a228454d840d081e105c592856507c60284781880500e2083457581df0d9d15962d1827710fe04bc1a0800d122e15941868ef30e3a18f41488e410ebe2bac84681170a6e14d40f082b9034e1e2430148a78b4609dc43f800d11422a6c453840d082e2c9411e8f02914f168c13b887f001a228454d834109fe45ac1f180a100e208dc103910f0aba00aa450c34111911e560f890d88e2b21fc00685a310fe09dc72489068cd322b459141b595362194583402b806200ac0da8ed08ccb476c153900a8b9b07f42e646638686462a302d0b90c0918ce27f80b5205e065409188070cd11816899833a8b5b19f447945a9886601fa16fc1e91eed0a564b38b1884a7272458883432131039e331838722e61c543c48795052a094c30240e581ca039c05c425385be094c31985ae852b16b42d482950c65198e33186650b5109de13b912c909f0e5c3e84277909e0e2c13b800d0a0213fc77c8ec71f821c6c000833d07c61cf419b8395070611bc1ef88a108f2229a77cc84f07163be413b884f001a0e5c34f871b000240ec39e88a1229b0f341c1503b8a021a7c81d871a8da713e4369850110de421c08b514994d2141c52e512d9646141c58c5125846244722f2c59f07ba3fcc2e482610bca476288ec50109fe3bc25b5c46116d5004e27a84e700263c7222bc4570135445e5e183971bd93d7e12e82631fe521a628081df1ebe21a22f4c5e920dd443e2ae8122a213140412f826503b1158628083df07ba11bc2068561017144161a5911ca20314041198ce521eb05dc06b81daa0ff0ffc20085129e9f41fc000872f0656013c7a750f38a1a142440d84f51509439627f823307b306cc28083d922f20762871c52709ed43862048070a1b3402c861821f0169088673580b503de088486150c982be02d285bc35508420ce24b2c965004d42b60028009137d24be1aa892ea15309a48be50a788f2360a852c127109620cc17382429e1b17fc20d821b1e1a3eca156c2ad2395235610688d4a143086472e493d819a24f284ac8b90a1e3712076d16901d93f5e7eb89068d6f140435b5093843204bc72ece5d1f21424610c88548d6f3a1432586b709f54226288806b03fe41e6056831c8fdb1fb4039507789fe3cf4280851311ef0ffc47b5073816a07d48db506f83d2241a835c13d01f93ffe2ff8fff1eb1419e21f90b11bea0284269876090ab001442a5061871e0e4476684a11f61416e26590e4819f033c3194689893245bc344504b83b605248f749598716))) (q (q (ReplayFast.packedGroup 6 0x1bd41ff83dd0efa00fa0a5c67f084e2c642298ad906de168c07a85130a021154583814b162211661ff83dd081a1dbc543414b8e921ab41e58419029511563a486ad06de168c07a8513084e2c642298ad909fe16a48d08b11081a052a229c36f10ce069c4614427884e2a6c1b785a309fe028422983870a2620540a9802a88a72a6c05084ff084e08941b785a3038a0bfc284851111862c6483b87f903d22c441f1831508a6083411e81c90de62c92229c42b09fe049c781917b081a0cdc54384bf160d109e54d836f0b462b6403c88c315f603d42848b19025e39741068219164a07ac58380a11e06023c2068437087a2c4420e833d06521cac7cb8ab2883b02842158031037e059417280e0880b083407543d1881a10648d08b068297053c0a580770a12168c0e2850109fe0f441f187f9013200a42428085063208342c18ffb0e1638f41e3d0d30ad20e4a1c4c123024a20fc01541b5836a2a1a1b7c66900ba2c8a179c2951186069c56c8ac7038a13fc4ad838920e2051c092802b041a0b34854824305e62c442d48b07061a1bec1adc1c903be05c47c1430d91860a541a085010e5e1c8c193837d08b10bce4618ac7052a069c56c83890f122a6a0dac1b510fe2c8c14a88c309fe0bcc58888a107d61c7c58342f3836a0a5446181a715b22b1c27f8671000219ec726872f05e60c341ad833d06822724583860320e2051c89f802e85e7230c14a850107c60f742068f8b0c122c1c10d85a9164906d614a88c3034e2b64563850115360e241b78b11036a0d0417983e306e60f721b7c8c3158e0a540d38ad9071221fc591836f160e19cc438436f91862b1c14a81a715b20dbc1c4c4ff12b602841c3d071028e00aa1b7c8c310fe2c8c1f584ff0e3d0d86038806d22de25b2181c29504a707a413b40e780f2069c14a800d00021e1433a86a70e360e1c1c48723061a039c1818b2504a22c447348252860708742ed85d9010e115422940e780f2069c14a800d0cea390458c840d01ce107c81e8b07025a17744e440e7834e0a5400680010e460c3422687790e362c940d3825116220e2403c805d1646245c073841d04a716a4583425180f2069c14a800d00ba2c8c48b83eb00021c6c3a587230ef20e2482183d31d664264257844d01cd01e602e8b2304a22c441f581a7052a003403c8b0704a6069c02e8b2304a22c441f58295001a0cf43398f6084a713fc783833880f30174591825116220fac54d81a7052a003418189c904a60cf47c981290cee140436886dd01fa045c0ef81e9041a01e2129c05d1646094458883eb034e1ebc14a4251953606d4129825113910c26280846706de00c2129c1a7052a1404096830307c60f7485d840d164a3d143a8872f0432094a181c343034e0a54096805d1646157c7b081e90e46094e3698aea84a3069c14a805d164609440948253086e2c9418190a115d50c0e0d38b1904a205840af80a10a020ddc83942538a0223e2128c0a1034e0a54006850100620cf43c9840d11f1069e02e8b2305fe026c4e481a7160e0d041288b1104a62c942ff8a87160e14ac2808397064e1c943ab8537025216b454d841f043a3d5a129ca8700ba069c5838303164e0d04194872b0d561ca435e8251162214ac04d89c902220c245598253086e0f5c54d80cd0ac10c262808fd110ea192c590430384a22c440d3852b01362724088840d04a50bce1cb864884a7094c02e82ff0a2614041f083dd09fe0fd418185f70be20bcc26384970c4643e2181c4850c3209ac1e342f385e60bb412d90fa85e7140427f823f0c320b442f842538a020f7427f807b0be245446fa4251834e2c1c1a0805d01362724591918b1112103420b8a9b164a02842958b271642257c25d807b0fe20786276885e834f017459181a7164a17fc17f852b0a26026c4e48251067a094c58881e108362a6c17987650eee14dc8ce812903be3b7c08442f380ba2c8c1f587210e923c2418442c384820bcc441425381362724128835d06c2069c592805d06422c8c28081b500fe10b410e840d01a63d643c186ad010a02641fd8fd1093e01ba128c1a7164a026c4e4832100ba2c8c27f8339081a078458881b5043a1a8c7ac81290f061a8401841e180ba2c8c2ff850107d63acc3a187410efa1d642ec8f81041a08640ef8078834f017459184ff0b522c440d3833d066e07841ca87451ce61ce433d8303070611e455941a780ba16a458881a716460944206843f1d662a6c3a287410d7a393418485a906fe2c9c5908a8715661adc13790c684a3017404d89c9084e14ac5938b2112be1fc425d41e1a1020ce20d3c05d164614041f183eb0baa2c4204dc05d1646140409b80070696026c36e86d50cfe1c843ab82c3213214dc1f18b110bfe0f745ae8b2508662c1a04dc05d05fe14ac2898fd5041a0784082809b12462baa04dc05d05fe14ac28981e1020e026c7ea820d116e001c09b800f164640fc10b8b25153607ac0d38b0683c33f5410681370a56017428081d915d640fc10b8b25153607840f5d111090a3f1a0f0c05d16463f54106850103b22bac04d88b70696001c09b800f05fe14ac2898b0706ea22d408181a7834e19fc3908b5d04a5069e0c386f9039603a61378176813722dc7ea82b9041a0d2c003813700ba2c8c48b850109fe077c434824b15d640fc10b81e7164a) (ReplayFast.packedGroup 6 0x21261fb8f6f09e60cca1aac3f306aa0c6231fc3ff1315126e41f83ff0936131476b445f81a6117c2328896889f113c886863e8fd71fac589483f87fe0f6a406c5911f69201627f87f18a0600423f5cbab00b629523d7c3ff0f5d152e24f854a8f9f14342c89027093a2dba3d7c359076e3ebc18c8f2f0a0240aa0e0cecd2256070431d4797885a1ad47f580d28f130e742d2828507e20e6c834902f04b602d47f584931eea144a3b9c35306391d461338f9a876f0d4c7d7831909fe0edc7d647279fca3c5c7e4471f8fd201ca38ac36701a51c2e5fe8b7d019a31aa379c35713351b4e28c8fb68d6b166c23d8fd08d67069c4ce46a38b36034c078843107c11a8605087ce8d13165c008467386b23ebc035911a8cdb149c1ee868907c10d7e28c91ab06be0ce2334c525018a10cc34483dc8cb70d6426a46498016001c4dc45e78bce44c22a5c0730a9601ba31ec00b000e26da31bc3e30c11170e2a685c28c6300347a44575916e15d42f2461d800e3d4489046199092408a301c6030012000c5024603958200144e04601801a001c50345e5826e14d22a5c2650a951786096886e8bab2b2c1f58ac086bf0d7c06941438286051405a45778b3a15dc1f845a58b3a0a041f8839b05a215de41c89128ad3219421a8ee712ee13ca2b2c4170edd15862a1911884e309c40d3455f8c6e144a25fc279097d14ce280913119ca077227cc4ff0ada15bc266c4d10cb512fe151817682ab06040aa44af8802159222ccf5f21910f66280827921e90dbe0c8829584f202d20b7c50109fe41c40fc8f8302de076a0d3c4ff007e01e414a88c306de2bac56381a715b2449454d84bf21ca0f64592820d095e116458883eb0f2d12be03c88c3052a069c56c8ac7007e12bc57544bf80f2230c01f8aeb158e0a540d38ad9160e449454d836f068222245888459095f14044a4445989fe41c40fc8885092d11560ef8e4a888709f4113414b82963e4a1b0c0a106c1109e390874920023d821a2c571207909461068ffe829713fc19b88870855039e3ab86cb069604f42d284e080f301e429580f506de168c289803f15d60d1428084ff16422c9c14281db03ba244c0ef820d0c86192c59285ff0bae1dec3658759120e3e042d589c907c618bc1ac83190c561fac19b407982960bfc13b85a301ea144c1a2807904a22c4407383e316422c9c24980f280f300fc57580791536052c13b800d068a13fc56c90e507b22c941068389162201fc206844287130fac20d8f0480f3052c01f8aeb00ee449403c8ad8868b05fc1a283891622052c0068b0704ee052c01f8aeb224a109c54d438982fe0e2418a845504662c9222ad11d06290f1e4838f651f0d0e26583834502fe0e243348b11062a17fc20b911d041a3d647ab87830e92235a1c4c34502fe00fc02e800d06820f1c2298ae7224a0e2454c445387d646c21c4c5ff0682107c159872b0f020e242ec43c786822bbc58a912511922a7a1a2c299068a2c92186c5010cfe1c8418683288713083488e4345865600340bf803f15d62c1c8928a9b083e0d144e487271e890d1601f8aeb224a2a6c20f82ff00ba03d4289800d0d8e08340a98815007e2bac8928a9b005602647bd432b853205fc3348315224a2a6c5838afb164a142420f8b190bfe0cac4e4911d041a3d643c186ad223a08ac10684ff010a0e2404c855d07fe07d4038432b827a435218ac03f15d50a660bf803f13662baa0bfc17f15b106ae00681a380020c520bfcb0708a60f1c73786dd0cfe1c840bf81a3001a2d720d1c17f08a60f1c73786dd0cfe03d40d1866880c700b4018806302c9068e2d1852b0a021164289417f88a60f1c73786dd0e9219fc01f8455162205fc0028aeb1392068c2068419082e2a6c59280a11009068e46b832a82ff114c1e38f1b03be39bc36e8749007e05fc8af8a9b215e105c5758299164905fe22983c71cde19a478d81a305221b543ab812f0b4e14dc2998345035615dc0bf877288ab39bc27c800d0629114e1e38ad908a62c642848afb04a22c4401f8aeb21ae0f8c07344539632142457d840d00f20034221cab3212e2a1a213c74711190f461be86ea878f0834280803f15d6077401f8aeb050a2c9a1b0c4ff06c10e1e75989831eb10c56391872f106d0c3620690391ec107261cb9050836b07a4725409b87d61c7a01fc03f139207240da8ad9061a0a5404d88c2861b00fc4e481c9036a2b641b781e923f906d61b781b503d20c0e33b82f389fe1c3a0e4c03f13920014179414b9632142457d403f807e052c56c403f807e259c2848afb001a14ac1818f71084d052e01f89670a122bec006852b060624e4363403f884e01dc0e284ff1632114c56c803f158e41c40a38387024a42a4166824302962c442d48b07061a0bcc000414b8f12230a01fc4271632114c56c836f0b46140427f80f503d2144c01f8125041a072437a86a7071210341e88ff5162100fe2138b1906de168c07a8513007e2c942298ad900ee071428084ff029e052c37c8f9108aa0f1c10685f7062a442a1e3c501128a186420187f8862b03d41b785a3099a0f1c18a840305fa110c2f28012878f13342f084ff024e053c3fc80290e160f1c18c445595b2053c1b785a30a02261c1ff83dd0b5211bc3fc840d160e00a418c83850aae2a1a01fc36f0a023c3410d8fb31622)) (q (ReplayFast.packedGroup 6 0x3472e82290c173cc464e42299cba3bdc0bf8c5507963abc2898229193a04bc757800d18e2329c325860b158210fc833915484533abc2ca8285003e3b2c2e088390c563b942f6864b08fe45b419d41eb887e06b40f584bb0452158272ece5d1def325463e817f1dee3c8c7848f45993a0034798cc89068207245a94f2b8c6a20e400f4e6d9cda007a791cc4f18a6165428285a915493c861c5906c9def3bdc64a4f13887e06b42a184ba9def3bdc295817f18aa25dc63e8277001a3c4c63881e9194e3dc47bb8bd31e2f083421b84bc9e27165473c8f0b8c96329a784c17f1e0f16a44bb4e798cca39e277bc17f0a0e3aba0bfc17f18c531e663c8c91194a086420b8f8d025e1f3e3e784f088bb0cf426a4441931a3c0c267845d08812f6e4ff8cb71922329420b812f128a1b2419e8bdb099f06fc2674edd870a3b720bfc17f1959126e198843509363b9a267c98d1e06133c20e44258f7e167c1ff898721ae25d42128431090613bc815849f06323a9c1bc47bf8b3e0cc41ff89872056435c21684828b6f465c78985b71f9d05fe0bf8caa8ef7083400f417f8f7e31540bf884d1dee21342ce8505003e0a1410681db03be244c3218c9d025e32a42ff85d70ef6069c365800901f93be60048f769def32a464e812f1df11efe3df8caa9da307a48ff47bf82fe315476889191dee3c1c7d883e31f3e32a46448c71082e1efa783cef71f3e32a44fb812d1df342846384ef78a123ab2779c12d000a1822768ced119293b5e0f490909da314244ce47738ee603ca3e7c74311ad135e3e784d691bf00245554453994a32440978341082e114c41e82fb196e237c63c45718ae22432767c0a120c610aa2d9c3410b6505fe0bf8cac9d9b077c4814eb384de39f60bc8176871b1d7c637838d18d539a60bc8e7c861b10d4461417f98fa05fc1868e6918a939b6106859d050a076c0ef8f1a9cd308346318c9d025e003483a4e659e5627da0dec1bd1d2923861c588e0837b163c14281db03be096c2e081cf107207dc31582d1031a02d42378177037a05e42b78e7d072a1b4439d8270954b314455288eb871623aa0bfc17f18fa397662a8fb7195238f61f5800d16dd118e1f58b6e82ff05fc63e42df9dbe05da0bfcc63192a0c3471e820d18aa3edc0bf800d19520b7c638417f92ee166c1068665050a18d4642862b03be11bc0068c8916a605fc1cb838b10aa214c72789f7025210342314e3d9c7a09140a08c949c7b32540a08c8499cb0914642c977050a1694834430d861a32aa5b7c5790e35109e2838976861b109c631830d16de315463e801f1912105c64e8fa718e131660948f9296df0c3462a801f18fa3edc6448417195231c41f587bf83d21efa186cc7d16de31541868513003e25dc62c430d98aa168c00f8ead1912325413b812f06820c3436e903f0dd60e5c5a54c59990a324c64c8c6d025e0d040f488fe96df31f462a801f1f6e00346388ca904320b7a213c4271956318c63e8c55003e3274638800d16bb04bc3044ac1a1822f4a54cc40d00fd23ee10c81e9025e1b3a213cfb711f6109c62c8c81196a0fac006874f1571109e63e8fb711f63154631801f19520fac638868b084e1be247dcfb718fa31540068c63192a32a40a0801b17a623ec6384a5183be21524d4d11d1d29266e8168ff8931702648b2490381421a14036807120ba05da047c08f224e02521aad0b1087e0d5426989028f2b3adc3ca4033a1ca00ca4c2c4171e89260e10484d5005243824b6c3e312cf17f47b342a58a1a0284204831f1d4e01c41528ec292bf106410b8f0a8377144445881bb1f5d251687f900e927f0d6421d49298a2246bc4944911882e0d1c87f8f86845b07e41168910925314443de85c5201d248e20688ba908708647bb867703be1b744218f00892b057424a90f109d506fe21581bf1f2510ee2158f93087606fe0df825d02c910ee781898d08761072236c523087e44448aa846d0bed198e20b86628c1315c481f448d8a163c8a159c41f04360ffc31f8609067a1cac159429382d2435c1f8848d098e0a4c32590588993028478183ff12150b0e6fa80a11e060b3c16144639f26435c0b4849906da118c06984c91be9245e1a18f60920f02843fc48f587fe23d247fd025234621ba47dc1e91ee123ce1b6857d0ab1088621286a3044202848ab46a18d4207f449f48df841a25aa3e7c433085a108428683fd0f9e1dcc06948cd9eea02d20a4c1f90291230e2c889291e4122fe2cf8568818b24a406241499fe605241cd46698b2e19a245ec50722b922ee7818df5059e40c4877833b048213fc89148b790ca10d48e28f031bea0b3c8918240916b11ec8e048ad81a61ec41ae90288e2b0e542ba436986d21c52232c5a911f50b1e28e864b097611942fd4255858e076200cc25500310f6e21a83da914f2ed41cb8dde914327241c58a3a89e313c408b437186e200ba44bc76101211a0e0ef80468bcf0d1c34188b689a313442f347ff859e43b22fdc5f111be17ea1cfc39f1dd1197680383ae8a97285c528812f140d0d5621f809686a70b2c32e401586aa22c43ff8359005e005428083bd10920c62198c3ff111a0c641ac835507fe10b421a8319063e0d4c19683310a0239942a580d2911b0ffc4c2831e910b167c336446388c6117486b487f81320082434c2fd0631) (q (ReplayFast.packedGroup 6 0x327c643851d1946105c142801f041a2d442b288e10e5523be02e851f194d23862818e731f41214e14280b287a30f4465646258a3e32ca2d9c9f7194a0f464fb805d0a0613fc5528b57071a0f442d9852113f516ce02e89f7154a2d5c1c6885307a300341e8852116a62d244708aa687a30f440d58c8a87a3149c632438d80ba0e3428e8ca6871b01741c684ff133a31f21c6c05d13ee2d5c5528625194e147c1c683d1001a04bc08b88ef0dba16cc64748ef801a04bc81f86dd0cfe1c8441b8c8887a30864655438d801a31dc635838d06821c741e8830a90a7140c27f8b4c8c4b18d40ef801b041a2a94097850309fe23bc008862510a523be0ef820d025e23ba5abc9f719392a965528805189d2a966298aa50a3e315a5a9c5210a3e317a5a6c01118fd0ede1db80f29563105c5aa8f81156927ee0088c5c93ef017428a8ca691c700248264477847a11dc1584759850e05da380c135234119560cc8597026a3d0c32a90f88dcf07a44178f76899b0664348883321ee40b426691928d9b066438090d11096090c17182c513291556854816c80bb017465641bd9f7e08c40de81268887107c34f405d8d9a110c373805c88e30d1c0e4444384aa315402e86cd08862f44471884d13ee07a455889fb08e232c4868820d1df22ae2238c1e90aaa2d340048aad072e159474489690e4a1cac23882150eb21bdc2d581cb051e033a5a6cc89156f105c34f49fb992e43441068ef9155d15562aa8b5493ef32d464c8c8d16ae105c34f8009156d238e5e8884d1236238c28389f691c732d464c8c8d16ae27ec20b8b4c88871b3402e8c5504aa2f440e2884d05fe166c4bb8f951912238c64e8cab16a60e5c42e844317a52f464268bd118f631ac63b8c7518da105c6408c6f0bfe31cc8688b4b041a0e5c7ab4c81882e246c4fa8b4b169b001434f425580ba1b3412a86e78b2a46645a642558d9a017448c825518f61b9c6534c7b850a007c1158ca7218a066406b804a97a321343328c7084ab315402e86cd123209545588bd103d2329c868804b041a04a47c886cf0dea00243af877d1ffe2ae25e8c84d19512ac64268ca1193e07a48688ab100951556868804b041a04a42aa8a7a95630834094855515610956366825518e12aae42683ee92130cf4206863e91fb143426a8409054a0c7c1df890906f123de20b8eec8de71bcc26b48df8bfe04f429b44439d2e23da0a6c59b0ad101762218c830886313c02e814d0d9a237c63d88fd17a2106455548fd90d631fa46fc595189e0af487288fd18d1189646f8c4e888732b4221832100ba1b342ca8ca70c960664259902d07660eec1d084cb098a12f431284fb0542089a628c3950965110e6568443029a01743668f63191231c48e18b4d1f6e32a25a6c873194d110e6288c5b0d9a01740a683cb22ce315c32586b721a240b4221405d829a017462a8f671902105c555cb4d15563e06004869e9ecf32ac00684170d3e2d4a7b2c27d221d017662a8c8900ba31f2283c1e90a0d1f8e10681290aab00243674507800a3e94387405d80ba32b20dbc153102a06dc1b182d70a0e41542aa460b9f7e08c440f81bd8366065c1b7913b016901760a686cd0c1606f43f1805d1d5939960cc890280bb00346538c9d18e20664868804b033a212c106812904860174367838b03be240c73241bd803e3a540de85128c173edc30587e39952470c638460b9f6e003412a8ca917a60e246554355847a0d520a6c14d19290be60f481dd8cee1c3a0a6c2f91959048611987e320060fc40ee827f0c1e02d41b7814d02410be636682f90c163d8c6348c4f22ce23f647e81e911c523f662788df0605182e47e86cd18aa0034334860a91fb1b3462a866911f93d8e119801e85f30be464a42558b3a08c412a8f2885f30be465645c3826a012c86881990912170c7b0c6050ad93d16115821f0332012c1ec863284a304a4128449383922d6217cc2f90d9a31542498f4518f9124e4bb8513092622d42cd85690f3601fc2168ca71e57066445690a4892725dc2cd82850c6a006c75b8f2b0f2a170432f819109253d7e3d8902e895f07f42574f51801206d246ac8d521a1035e06b81769e9307a472e4f31872e20a217cc2f91959017e0cc804b00be15b2785c59111790be662a82f918fa1b3447ec00d194e32245a981990392205447e466592ee166c332828500363adc7518e791ec6124e7728f0a85f31b347db8c950eb605042cd897700fe10b47918ca70926066486880f301e2212c12182f91d7618aa791c9770b36199400d8eb71d4639e47b18f0ba202012a751c6650c6a073c00d4e5d84363dda44ac3dd0b7716ec25d46cd82fe318a18ac50d022508a6004867682ff32b4751822902fe225472e8c55025e329c8558c8918e232a445481e90d9a03f4004831491533904722864b022e04541068187097a22a42b94e5d9cba327244ac17f1d4608a472e8c9d18aa329c85581eb1e4508a6114817f0a1a2252751c17f1d4632b42cc82851d963c2c4894f2398e232a44338bd29e13166416390d694a3007c31a820d14a13bde3258e788f5b05e43d6485b8cee216a751c5cd045139760bf82291cba32b20eec5991d46077272ec5091d5d10f63b0890481c300dc11a827f131a3c0c21e80e0845308a465640c58866165c0624ac1880242ea114cc7d18aa) (ReplayFast.packedGroup 6 0x83e33a8e41022237fc6c08a751cde210452c84cf17fd068633d86f71c0e35ec10c8f91208a381205ec04f062e19d424780bd177a0ec45d940d9976a2e142ac8bc4817b19ec35f89810cee1b7436880010e9611e447b8bb9126e04bc7368e6f211a392c07d8b89041e084c0d081e5038e20ac3ba870d017a104c06c448f80021d2c24785950eea46645de840d1722192c462891d177d123e23c88f717810c5e02780010cea1cbc39e88d7062e0e5c2b281c908f20cf41c183850af20f8c180848f10de1474454812f063236e22bdcdbb0af6372a247c3191b8d0ec60978ab8862f013c33d86bf00021cf439786750a561a7c1cb8565039211e44c08413081e0cf41c183850af20ec41f18301091e0c5c4b08517131e370c3aa88a90b9e04b41a849619b8e0c5e284831691af19dc36e859d050a007c0ed83ad841a077c08c8187057103965bd8ed11729013e02780e51bae235c1d68d7b1bf604bc7258e0303d2147c4268e04875b235c2ce83ad1bf5235e284831b0a323a546bd8a53025a19dc36e8eaf207e381a027c0e5009e2e7446b89610cee1b745c18bb3025e392c81f8bbd03d22f0418a8bbe92c3235c3bdc6770dba1dec5d9404f81ca258446b8999009e2c8428f884d16322bac2ac8b22809f000439e867b0d7e19dc37c86dd0da211e4437851f109a3164097908d01f6061c0bc817704de02ec05e8041009e0e0a62ccd851c321a2c2df8e1b186207ac855486f88f219ec35f8d8d1c2e3bb409788251c9621bc83a499991ae26625edc07910f526662ce867b1ce611e44cc851f1cda0a141ea81db081a077c8d091ff14b926667368e1692c303944b089990cee1b7423c8de71ae23774776812f081a41d481f820d097a37aa4ccc96113312aa648981da93331674142801f03b608340ef8f1b1bb9258633b86f90a1225844cc8de7215635c46f5868b1bd126668228de692c325846f3454b822204b42a5492b867a24c246dce6d1735235e41283e313491fce097903e8f77148c27b477b825e1dec08b40e581ca36bc33b867b0dba1afc7398da308f21fcc6b28eed104a1eec6dc812f1c96045c437c1df038e0f323ddc6d30f7607a46e247f38cf639cc2ce8285003e076c10681df0f763c6c6dc47bb87aa10342ee8bda8e2f19ec35f8d6317f6423486388db030e3aca341cdbd1ad2210460a4559825e06d222ac18d02ed0c8e12b9107224103960728323162219ec73988c500f22c8c3dd8b2086470394148832317510f9e341867086470a44191838b0cee3f0436886f9067a0f9c7028d7b03d216fc8ff886f184e316452943e787163f0419e86710d1a19dc36e81110da637ec1f3843b189e294a1f3cd7b1bf6210461343239cd616741c58fc1067a0a1400f832303b602cc489825b0a32077c19c91ff1c961fcc529812908510a461c5829087cb027c61d43ad825e0a1422a81da864719dc3688323025e21f42ac9074864716746fe8285003e076c12d81df031a0ae673e8e46852311e433d80011f8239cc39e833d07aa40241c1419f83be05ee0c3890281cb31ac6eb8b070cf61afc07280010e7a39cc33b86dd0da20e2c0cf8fc107060f941f383ad11ae12dc1918aa91c9641ec08a829102f61c5c08b892b0572092c75f471781ca41d415c824b009e1c5c05e81c712fd0c8e25b83ad025e04b419185cf13321d52635c4791bad319e10b909698cb000c53a4c618006016c1a3813712e125a610c896898b7458c3924c57842e10647aa498b931600822f2c3470bc9315613784fa98a72d7c0058a7c8dc31b8466b4c4f826e4412626c00315991c7e10e841f09e117ae2f58536879b0f8c1e6871e97b747fc51d4bd984323dda5e9c67f0e922f4680b8f8f201d1826096860896a7430c0ef91fe908b003409688290686211204bc09713e12d4638d90351e952d3620f86248d071a0c7234b4b843a215a5a4c20d08812ae628e88a885c3000433a876705c127f61e1842a8ab3077c4fe4429805e43c42ac40a78852029c44b4ab1801a002457c4aa9801a2aa2557c5170a2a37c23d9c1790f652aa633b8e4b154f1b740ef811713fb083486148ef9b42357c6d388671815189610e909688a701744fb83d1092607c4190850318b6326c659851d1972114c6418c5b064232e463c8417194a04441e385cd17b50f1e0978347078e421c17d41f18c4a32420ebc503023a065c0f881d689270f4402e8c550926238447789fd0a3a1484633841716921a7c0048aa693fb23846328525156232c2477cc610a42325a470cb5318ca149c645449396ae01744fb83d111c231544778aa9155e124c28e89fd13f206ac63f8ab91cde1b741148ab49573083410b8bd501420a9415a808f195e05dc55a81e90f5927f6002834703922d52249c12f0f9e0c8424989fd1cde1b741148ab893fb0444106821713f9124e002834709251f3e20b8f8d04321f3a4fecbd9088227f2557c3d119292aa66368c730a3a31dc20b8b4b1f022aa2477c8ef19112ab6639851f18d529ee73e80fa91c32ab453d88e107a2017455785250a4232c464b8ab119152abe6308c5f18ca2a9c5a4851d00122adc6334aad80ba23846268aa58a42315a53dc8e100ba27ee293851f18c9238647783d113ee017462a88e1025e007c736820d0012045c36e8aaf155a2ad453d867f0a3a159455c48e19926)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85c06f80811ee2014c0c487e68bc715dc00087230bc6191232dc59b1d2e302c6d485bf1a1a369a322c5770d6a19142ee832b086638aa322caaf0a5619ec37b89771d8e16fc60e45e38b363a5c35a85f9014219f442f86a307c6139c44b84371b523fb458645778b3614ac33a8e410cf61bdc10c903f1f2204a413b894b22ba379c34f81c9169a103419e87f71f26310a1bbc67b0dee166c60d8ddf18ce16fc325851d215610348c88de08657166c1bb407ba15610dc85d807b097500e601b859b007215dc2f1800d00120caa311c3851c9d0cae1908ae3065600422f1c037007215dc2f182c90bc6166c00086750d3e0724720840d067a0f741f0863f07c611bc38b86230ea50b2635a859b014219f41b9885f0d46454416484e70c5a1c443b0442b8d6a166c050867d10be1a8c200836d08563e4c02c88f902521b64206818709e2240c106866f01d5188e1a0838b15d1178e1cb859b00021a7c39e840d07c211bc1c183851dfe35941c5827112962bb22bbc039006e166c088808d0c6a007c10686b51cd607f406485e3001a00242bb83970c462ac41b9812f152a13c438f840d15fe3c2457e46238222188c57e4577803e0a1431a83ff1346435c75384ff0aee339432591688c4718d40fe8e6b050a088428a83b119c9178e1d680368af30e2c7278383081a1cd41ee8e4d132d15661cb86ea84930da41244431883e08743574373822237d41b984cf08620da21b9c321022237d44c685ad081a133c10691f8859b0cf41b94039806e00e400680090ab20b343d78ae28ab30444572859b003e2bd471f83ff13461ad486b885f1cf213fc05091690c9632121dbc3ff076d0b3e31184f5107500e601b82cf007215642bc43779d1e1e6c1bb45798b36000433a86770e46390436886b50f5e15e4097908d01f6392c0c3817903be05dc13e91650192119c03983e306ee2bb43a78d6686ef166c1bb8e8e8af32ba46b1859b0716361c84d8e8f067a1e6c3d890288ab300dc166c111011a0a1400f842908ca41a4171824b85ce0b344ca417d82ca220a05bc2ef1136459201cc2cf006e0eb46b7812f12fe25ec2cd86750cee392c72086d11ae6423408b80fb15ca061c0c58189049605e40be870d02ee1e7c13782c91d9a2ff4385821d016e35d432280390c960ecc87887cc875b18d400f82850cea39041d644598b36390c21a80a1085211f43b04413882621ea214c4351be9104e3cd837780fe10b445642cf806e166c74b82ce861315dc1cd42cf806e166c08882cf0bf20b5c2ee85191e1645741ca8421086610b464286b50f621c9c237898904e2359a167c0371ae2166c088808d0c6a0a1400f86a11cd6088448982d120d2116428b893b0bc617b4184842906da3dba110c6b50b3602841bb82211be909ee0028009136d013e004800d150100de01b804f00122a1a01bc037009e0024588420b819a2162059c40d087901e6004800d15ed00de02780050012044403c832108260e5c23c8e89017a00dc743840d016610f44e7839700122a840e28009054a3c0c6fa8b2f04160b3a059c39708f23a240028009153a272c0048b2b054a3c0c6fa8595165245443ff827b04de18b201bc0bd0ab202cc51589b9050a00dc4e740b3817a15e454982851cd602cc1d88aa08af30e5c190857915e2465421e457981c22c922acca9d13962bb40708b2a859f0b3c3ff9031119513f60f4895e891f05dc0dc8ede887b42ac18a8a85128e43ca209c00500120034209839708f2436c7438e89081a2bf44e08aff097a083454a8df50476032c8768c5510c5104e004800d15c60a141cb84791d1202f457f8037152902f61cb90da80f3013c0048079017a123c28f843d109a13f4209803f0ab215e475781eb0b9f001400489c71372219c4e64579800a00244e74559800a00244e39093139900fe01f84f6882711e400280d1063626942ca83e307a6104c53544fd80122baa21ec51f08f200240068ae3087a2bfc7578009007d10f60028009001a104c27e83d5081a106c4e0851f23560e7c54a80a1087913f60028009001a104c1ea840d0bba2702247c04f00122c1a209c74b0df61d0c720903f01f2408a1d8c64b0b2a13ec18bc627093a190213dc1e91cae39d437c83e30d821fa4753422f8012003457a422384de46f205ec0bd009d06860048b08817b00245904079809e002405e81a10a3a01e474a41a18b3a0014004800d050a007c0ed8b0913962bf432d8523234245a448940bd809e002405e8bdb160d02f62ce80050012003408880bd050a007c0ed81cf04b62c244e58afd054e19cc49f835909fe13f427689ba817b1674004800d050a007c0ed81cf16122bf40fe8f891fa5013e05e8ba90446068402780bd064219d434f8e41081a08bc13d851d0c9612f425d820d0232061c1d98573077606941d084c50f0d09ee0e4833d072e35f46fe86751c82044453a8a55099e2104614422f8d3e103433a8e411c0612f425d820d0232061c1d9853d1e65088e0d0804f017a19ec33a8e6d03921aac720833d04460a1400f8037041a309408b80cd010204a4824854a84471a7c20686751c820c8428b8e030c9612f448e820d044608bc08c8187076615cc2be857f074202d4271900b1fc209ea107c33d1ca5068646b804f017a0e5c33a81c91c820cf470181a1041e35ec81f812f1bf5) (ReplayFast.packedGroup 6 0x18c04c8b3f00c2085c7bd42498d6a166c5be8b9b025e430459d80a10cfa1a8c2738897086e2e8c10c86cf03be07a40388401174103e601b86b50032166c74b8b9d05ae17741958395085a10cc07c872708de26247bc838281f314642134081806e1ad400c808101f2116420984650f82166c0888635050a07bc83482e702fa01ac1ee840d16e903e6040801911b5020601b808d003204441108b9d0a320a62030cb8917022cdc0978344803300640308009000a2722030c019006e000433a872f0d1e3904040806101f2092442283970ede394c53a840d067a1fdc31f91ff03d236f2124c6751c820004397867b0dee166c3b78e53081a0cf41ee87f70c7e092416382530432298c2ac8a4084a739bc7c88a608493297c2ac8a3c81f319d4720868f00021cbc2cd852b1d2e03e4422876f081a1fdc8ff81e904ee252c6e540f98b363a5c000873d0e5e0e5c3b7840d07c211bc450838280c3020433a8e41003200dc2cd806101f204b481f824904a6147c2b4850523fe07a413b88411faa083477a8c3e84a719d4720812d207e19dc368867b0dee094c420906f1c56181c21987f71885094e7108607086630cc3fb85bf1c3d092633a8e41025a40fc33b86d10d6a0924129908d1faa061c1068deb0a3a192c85583b3097a1c4c2b9842f0776117a129c59b1bc614741bb864b0cfa10dc3fb85fa8493377c6f8884120de307c5608dee81f319d4720867b0dee166c12982970a3e15a44bb80f9025e210481f85a913e503e607c8248852f044452f8297108240fc4f8860714e1094e33a8e41148a04bc420903f022e29244f68f17149901860408019006e14ac03083690a32094a1b4c6751c8204b481f852b155e094e4bb825323fd0186295867b0dee1ad4523851912ee018407c8a6b086612ec30685430f62331207cc2191f224522030c5a900c10206000872f003200dc07c832101021dbc729840d067a18fc1b48a510f6d0da619083ad0f71020633a8e410d1e0004397859b1d2e02040968845022e08345a98d6481f319d472080010ece00dc35a80190b360da407c812d14a20ff41de851f0ad225dc2d484110f361ec484f85748823300481e8d88877b04b433b86d10cea39043478d871fae423479f81df030e05e40bb83bd15d90ff609686770da219d4720868f1ade3f5c8468f3f03be061c0bc817715ca0ef613e805b131503e601b801906d219d4720859b01f20ef45128a290a3e04bc2b48977022e27a410e85a914610ef62cd81111cda291428f856905310da633a8e410b360da40968a511ae214642fc89770b52300c81e8d9086d328ac2cd8111148e14642fc82999e0e3212124c59b148a298c29184330a0a0f7452f85bb058d03e65168e6d14bd02061d68a2a80c319d47208e2b207e04b453340398a32166c284892106ae1dcc1fe83f30b6e21241e08fd2803300dc2cd80390d6a0064006800900c202041cb82c901f20a641ff898707ba11bc23e840d0492393a14cc3970b360a640668217219610341ee87f706d20b1c6dd88671b950da66df88671ba10a661cb86b5181e305c0978299081a10bc211844b01a6304c0c383518c9614747dd83b28533166c1ee87f7058e304a07cc3970642166c2e8820b152a0ffc4c383dd1f9a11bc2068622810300dc01c801900c20024006859b010203e414c83ff07ba10343d78a97019a085c04386ab0db6113214cc6b50b360a640668351065624cc6e64351842e07144778da10fee210420685ee8533302c4998c1681f31ad42cd85d101f20ffc4c383dd08fa0da43d78319089213d41c840f98012003435a822f06562bf2040c6b50b36044422c867d0d46133c1b38af480c3002400681c5001e166c2958e9701020e5c215829906a2033410b90cb1d161034208818707ba1fdc1f183f51ede0eac07c81170dba19fc34e8e530d4a018207cc00d025203e41de89551b850ef66e68dd112ce23ca1a8c59b1d2e2a5214cc39704162a52040c59b1d2e002400686b501020a641a885dd065610cc6e643518b363a5c32d8c0b1b521bd406682171a1a145c3538da51b4e021c32581e9081a17c44b683dc8533166c74b85f915e902062cd8e97001a1ad410c8081045e0b5c2ee832b09960e941de84eb0f4204a404c903f0dba1ab48d48c108103166c74b85f9045d006601c81c5006e166c088867b0cea19dc37b8e410da20064040869f0392103419e83dd0fee18fc14c84cf06a215ec34182c70b7e305a1a8c59b0d3e10341f0846f07ba0e5c2ac85790c8a30dc1638c3285330c8433a8e410cf61bdc10c903f169a3e4473781290b5a30d2040c0370072006433a8e4100021c8c35a811101020a641a8857706561ebc6dd8841182515de33a8e41183a21041bb8de286a319ec37b86751c82020435a859b06a20cac2bb8c670b7e210420687f71c3d15de4998c4486a319d47208351152e11364208ddc86a3166c1c5871b07c60f742068c6718390a6635a859b08b2028433e86a3099e139c19e8367112e10dc6d4830b07162c32040c6b5207e04bc6ee832b1c2d006633a86990cf61aac000873d001e166c2958e970aee178c1cb869f0392103422683dd07c20fd423788f901e20e0c1d5829907160d4439986b91822033410b80812182006402942998642191461f82991e6519160e483970cea1a6433d86ab019a)) (q (ReplayFast.packedGroup 6 0x16046ac8d2703d23f5c50f83591c96355c094851f2052005485b892702c516062cd86770df21ddc6a781e91cae3e447d985ab04de18bc3138bf3041a454473f40e796e6330468a80e71aa635443fb840d086a16645f940e78af6354c2c08d1b1a32345c33880e7065628422c0c57b1aa616042068421085a10d42d986770da21be48378f910d6a16dc5fa88ad13cd16de10d87c9115a355a2d9cd5917ee166610d9097092516062cd867107ba0f8c38d838b0a622b72195c6b5065515ee0a08d428aef00446924141828245140a0850b0a3225dc6a94151934a0fdc25083c10721050629581510aee16042bd85a30a323c1c0a086650d9a36322bdc5190a5615ea2c0c1410b022f8c2c0852b0a3205040db89ef0b3225da2c0c5190a5616045ab8b651e0e340c4bb821b00fe169620690968b0306dc28c8f070b01166628382768b0314ac7db85811cba29ac2838e2e8b0307a42bdc27712ed15de29581510a3205042bb82991a2915de660852b02a205042bb8bf30a3225dc7db857b0b5235422bdc21b1eee07143e945778a56054428c81410b3625dc5f985770866192c25d83dd07f60fd429e85798f6215aa2bbcd510a560544822821b1eee07a46a745758a4e1c022b4c5270b8513263fb84c88ac7166c73c455980164412245c3c120c1033e24580ce8a9746ac482454381ea152a191c00b064514fe0058c4e83af06440eb40a789ca029a02fc51b00bd07ae78981ea8243146c09042c78b2a0b1a274c599209509a613484e884af002c12b44a78a4a2aaa1fbc5190b6d0f6617183d886df065c1b743f387e60fda227c4a7089d145e75b90d889d7130c36f44cf8b2e24ca0dbc51b036d119628c8aae88bf260c3d3444d8faa180a225c523125d10de003912084c7098c777442b8772416a213c5251059104e07a8060808f002c02344118a3e20721fec50f1d810f6e29383da87cf07a4387404b873e147c19c804b099a00a444b43db8cd2170a1abc51f21a21814259433b86ae14244d38fd2865f0d5c284857d1f3a10b4197415182a2354c48c851907ce10d419c84810bba0cec1dec5190332012c868854d1ec10cee21a8339067a0cec46191ab0ffa0f6c1f183bd19be1d3c56743bd8ed60ef21f3ce2d0a3219a436643e187162bb21deca431ada0dde2838dd282a305441bb8d4a875b149c7a2850486ef149c775820d110a3cf420683bd0b6505466a985190cd23bac30283770a323bac3ad8669110a167c785815107590dde2d985191dd60834442840d0b3e17e41bb43bd9872425c5dd43ad875a0cb41de85631fc50ef6293863b0ada150415e43ad8a4e0cdc78f853f05790dde62390971791054630a8fdd02a2243a1b6c36d140d0dce1c58ac286db000c561436980c233ba1a2c2850b3a2aa2061c38b01850c4e36e87650ae90b8620d903d0dae1dd2167c47909250b3661090ab183d0b268228d66852f0e2c1f3426b86020e0a129c4170832305a124c38b2279088620c869e81cb29348558a4881b309ac2f94063872e2dbc00081c90d3e1cf4180914c806f085c01b40618032124a01cc5950c96398c1d8403788323d3a00cc037003200e403080e50442018c002812d0b3619dc00086750dba1cbc12483ff00220f74286840d01b23e1c55c8b81207e2ee2124c0050cea04b45c78b93068e0b8455c8b9681cb018401c8019006e166c74b80630442092407242218b360d0c00280010f261c8c2069039122d018e002812d0cee2a9c8ff406180720c8400c80370b360184110800d0012018c129829705920ffc4c383dd15120b3421180f1088a0c647708580859b166c4c3847d07fe0f7400886b51f9a112418984f51e5d0b265c78b39172a219c5bd42978b3635145c842538642166c08887c115020ffc4c3801115123bdc2d2847d0b360f747e6844920d23b84167406384420024006801900c600da124c59b1d2e094a110c061003200dc11082490cee1b745c18b3f10822eca124c037003201843bd822184420922129d0451725092633b86f9167e09245c185bf177d09268228bbc84431f042cd8111177a145477b8c8481f3107c36440618072006401b8061001a002403182c9136d018e2cd8e971501018603180370072006407c86b50b3619f435184e7022219dc33a86dd044220240308ab913c1088605084cf059a225a07cc59b1d2e2e4433b86dd0da21ad42cd867d0d46277c1b68f930252481483d8117030e05e42024063806e1ad42cd803900320234031800d001203e41b989b681f3166c74b822113ad018e01b859b011a1ad401c801900c60dcc73689dc80c7023411089de80c3278c4ea8809207d00e600c803700c62e7401c824914a20014096859b0cee1b7459f903d04a6018421983dd058e03e2129c7f708662f02124c435029a1fdc28f808101f3001406c40818b3610d41ee8e4308fa225c0358634807300dc00c8063173a04b42cd80390bf2020459f8fa50da21b7437c903d01f22dec5cb85bf1a1a2e5207cc5e117062f040f48d0d177d02062cd85f90a32044414c40638032018c00489b70012003400c803701020edc540408180122a0a031c01913be006401b859b010203e4124845900c624cc030c25300c219dc86086f9025e16fc5db4253966e2cf45a288fb1685018e00c803708b204443fb84010406103421980f306ba) (ReplayFast.packedGroup 6 0x5360228bc280ff2e0c022c17f02c60112024c59b091a0a72022c17f018a005403f8045009221940a440498222092c751404580fe05fc00a80c5022236344d789ad1c56086433b867917b21b7437c869703be0c3408c903f1cb2370c0c4818b0252093c144838f164204340848681071613fc43288dd02f21a1c79a8fc119ca21e4024804481e304348f5810e80ff05fc00a81110a3e053414c80c502fe147c4bb850b029a005403f8c3f1b22386c8608137065629aa03fc51f12ee14440a68ec501ea01fc6018c111fb630f4476832b13dd01fe28f8977043a19dc36e878301e23e8c81e8187025201fc208840d065a41247bd40f1843a147c4bb850b0dba03c46c28fd5145503c635a86dd207a04a47d181870f06087428f859b1d8a3d1c7b8826f03be042479c862b0c4e190c2ed840d07ba0fd43d880f10ade0f14199417f899e05fc06283e7802a04441d6c59f029207e424b886503b20b1412382ed221207e48b2438d90ca0cbe3f8849a82ff133c0bf41f787162a4a0bfcd93002a03140bf81f6861b2f6481f81df12f907de33b86dd1c6631045ec903f10ca406a0bfce2d03ee05fc6c9430b83fe3b4a0bfc015018a32b4633840d00fe3dc40ef86770dba38cc44e903c818b00540bf80c50543104c67f417f802a0314209817f16c90a7628f89770b3610cc44a82c682ff031428f814d002a044414c80c5002a147c0a6841317c60054062841302fe10341c68c67199905fe28f807f12ed031626780c481e7077c73440c5978605fc71c80f3018a109414e817f1a150a7600a80f302fe0314046829d188e167c21a8e4321ae416421484ea853b087433b86dd1cde388a0bfc0f3018a0054682829d0a3e22fc0bf429d8a3e22fc14e8c4082ff312c2cf817f041a07640ef8e4b025e389a14ec21d02ff147c2cf83d1212e103449640f39c5a03142cf85f91882031400a80f3081a38cc31289f681e7167c28c816921ae12641fa87b106660a7428240c59b26031400a80f302fe147c685812f2182311c21a87f682ff0c34295817f188103ce07980c50b22168c0fec2770a090316062851f1b32031400a85230a3e03cc6858e3911f638da079c5190a3e388a062c0c503fa03cc00a8c410936364c7198e1d1c6234146e481e911e107f67168d9303ee00540fe82191c6507f60798015188238c4682843503d2177442a8a6c81e703cc71681f78b2e16a474640f383ee00540798217043a36420fbc0151b2605fe33b86dd1a0a210470e40f381e600542ee840d1786044484b817e81e703cc00a4141865e0fda079cd050103364c7188ed114d9005600a8081028219a40fe80f2839f087c1158517016a0a9c0e740f381e600540408527110a10b43348f2282df05bc4a440f39c5a005404088850842050407981f70f2a22d47af41f78a4e19a42cf8ef1110a1084832821f0456181418582ef03ee40341cd82a10b920fe42bc430b8cd2475c05a86330b8e40bc1fc87b081e7020400a859f0a4e3bc410f822b02820c2c74a80f30a263da4466430b810200542cf85271de219a41d64195816a06548874081899e354c040830b029a039c28f8d248617354c00a824b1aa6005475180151aa6147c14c40819aa6005404080151aa60c2c125c635003e0a140fd81f7049641a2185c0151aa63a8c00a851f117e354c35a87c11d2a0004391830b084210b43c480d28617147c86b830b07ea1ec20fec4010fee10842cf84af12d607f485a4331834e3a3a185d0d71e4e0cca071c5270a221ebc85b8e9f07fe0cc4740866100dd005600a8669002a16040a080e306160f9c5de430b87e6149c0a6830b1b190fce1f38527029a16cc2068c3b194e16ec71543e78a4e0534185c19d21a23dac19f40e3802a16040a085b70616038c5de430b8616038c6c6430b81c6149c0a6859b057a38ac61d807f0436169424940e38a4e038c0a6897700fe1e6c45a842d1e55038e18580e30b7e2e12071c30b0a4e05342df8c050b66103429386770cea1e0c6ca8d9701c63d6419e820d21a63a741ca81870d36124a185c30b07cd03ce4bb8feb00fe0fcc07943e78a4e05342df85b3081a2d045e28b670f522f1a185c527029a166c4bb849300fe10342df830b0f5e0f9c5f18c3d0a0e27ba1f3d097043638d453885071a110c2e03f840d07ce304c6218be503d20bcc0d387210e760e2c185908f067a0f8c86983df072a11bc13843e78a4e19dc84b821b07cd16fe29389770f3601fc3cb85128b6f00542c085b70a4e168c13b8eac8b77086c84b45b7802a16042cd8141057a144c293814d0b361ebc3ce83ff130e3a943f645b38b3619b22c0c0150cd21602269c4e50749012e2938ee7086a46ac02583a509a6152c293849a8b33235419f4581802a05042bb4251867e0944868457b90da3ffa2bbc5691c590f9e68483e71c6900562bb8d530a4600540a0877f08663534163c597058e0f722bbcd15002a354c2d98d530af6166433b85810a3e13fc2cd85768b031e0c2c045998af6354c00a8d150b3216ce7628d4c8b33166c00087230cee1e0c2c0851f1aaa355c56d838b0e3610dc1f18a1b07ba11642068fab1eb116060a68d4f17e635442ff821b12ee2a642ec44d7873e225a00acd53002a058e2918f0681cf166c4328010802b330407380150282135c69140158282354c0738d431a2a))) (q (q (ReplayFast.packedGroup 6 0x8dc42f849f0b6a138c859430d861a335a187c30f02f90c366e18413061a348a196c3e3014201c43fc889b061f09a4441430d8a3e08943488195033209f40bb82a312050be61f18906851b00546bd828d05330054677428d829a077414684130532003400a82f91c221b9c6a042f98826005417c8d391a7e07a4050843b067a23fc09488830056226c48142f9801a1b9c00a8e048533005415782991c190abe00a8d3c853300546fe82990a4e0894006801503d22c4c1c580a10ff20f8c4da830e85330054705428d802a33bc128851f0826003400a8d3b044a1a440ca82ef201a464c8688199067e09f45888395041a04a426c838b009211bc39d838284a3005470141dd802a36ba0a6c01503ba1f2c2ee840d05ae14641b189bb09ea132c1d281f7208a09443ba814d0e96027c37d8c3d17c630fc3458bf284a307dc6778019001a2fbc6a08b350b76344a0fbccd70032348a0eec28d061a07741288299029b11e40a682af180e07dc89e42af88f2209c3f28d9a8533027c23c829917ce0fac4628741151e39340058e9a8533147c209829907d6470c0f48bf113622fe214cc413001a2fdc8688199067e08344258129153e090c024838b0ca21cec628838284a30774186851f002a0a646bf8ccb1af2360400684130002344c3b3878504a10a6600a829917be30ac006841303d216645f74299802a0a646798cf516c633b410d80cd06d21abc65f840d09120cf431883731f810a6628f8015001a104c14c8d4105f2384214cc21b1e920cb469f41dd861a00540ee8d6119922fec6b58d6316f635a4209841b019a344441786ae83bb0a640ee8bdd055e3054868833f03d21f8c54a41dd88f20cbc0ee8cdd19aa2d7c20d895083bb147c20981e903ba3c346938aff00120be20eecd2115620772197cb95127a374214cc51f002a334c6da8dad181a0a646d98fb304361bd43af877d0af50c3628f858f0a0a0c342c785a3065e0e6423c835d1b22333420d84da873300546bd432f865e027c1aec51f0a0a1dc40308bf3033a43447b9833e865f00541ae8c2704360cba1aec0151c0d0cbe28f8505002a22bc1b4800d1a760cb633b8199067e0cae0948048861b35942d1830d08f22e44608893d1b8d0c3600a88aa861300546d842af97d6104c5ee42999a3e104c669428d9b86363400a827587ca380a136ccc71a9641ac51041ef82920eda0e1c61d1fa905be09b90c082cb42a474040e781121d82071c527065e43ba018c0db110209b4308861302b200c205cd17523be1962035c977050a0c2202ccfef1cb1012636886f901f63acc0e6403b84de00ea00ac049002a1efc073801580920054267859f029205bc1d6405383f218d200ac0490b3e005422684cf00a6147c195892d084210b44568fd107f6127c0378073015207d4747818d0a6615b42b990f1065a00bc0e18541016a160c11584b880a738b40248015089a133c02781c51cd61ad41da808d07a2116431a801f053207bc10682470a320abc173880305a205f40b283c908de11f404c905f00d6034c86b83ab06ba1034017805900a6038c030830c80a71aec06691a90d5239ec35e805100a602e41cc828d04ea1c1c382855b0f461d7432388b280d7167c054806b03b2473c1cd43b58b3e149c4428ef11d6e1084216821f221e157406983b523a90ede21983f8865f46ac26991548093012419780e781ce0edc2cd86b507fe261c7ec87ed10be108475282ed1d010cbe024832f002a0cac6e1800b16410f9e86687691f890cbe1978015071b2bec0018a3a865f012400a800b000e272c28f82c3834e25da024c4cf0091012e66f800514850126024804b071a22dc1f3404b80920cbc1618049086a177402542c3886a10a4781914b05850cbe0248865065e113400a43c5878a00340038a02878b33240028a228283284c0a0404f809e314a13dc27b13a6000c53e4049802a0f1402483f31526002c3d78bfa87e727a40018a92809301241e280150f5e30640058aa281c71c645f54049878a012400a84af0a22038c24d83f30dfa086462544eb84321bf2071c01501c612be3248a95000627aa24dc9e700062a421e2c49b078a00543d78af3001635b224dc3c5002a28cc0018af28867001c00589be882328a40018ae887f3288c0018ae2878b0f143d78015164e002c6e443c5878a012400a821707b6144437e83f387fe39443c58e55211201ba199c3331482002c4e743c580920f1428883f307fe3eba1f9c3c5009200540718a2100062b821e2c04907ce0fcc1e28d2887e7005400583c515c10f9e00a83db92b6290c0018b00878b051c26e852720e2411c09243338006001c57f430d97ba002c547429d80122cb20c5d13519b9058e0068162809301246858015043a0054002800903150876062817f99be002c5674141940232ea062c00d0189012600a804902fe050410e8cce82830504682424b959e000c50741418de605043d785ce843b1ebc856417f802a05fc024418b8f5e27420bfc6f302820f6c66380050f5e28820b1c00915c50536006800b157d012600a804919be03160048b0080ff32ec0048ad280930054005800d159d0116005800d1579005626780c507ce053406280150092011200ac015008b01145de4015829a01fc062851f12ee14442858015008a03d45e08f7d17662e44476832b13bd) (ReplayFast.packedGroup 6 0x24640924133802a04cc0d481b588263802099c1a9002a104c5d881a9002a07140098543032e06d40028413022204cc768805b1c2611744b841b5882600545d88413002a36dc0d88b16832f00540e28013032d06a60e28013002a06a40dd8a171a72001409e81c1024a0c540da8d3e83830abc0ddc1a90a460714009825103320cfc868883304720bbc87b81b907661d620d4c1a9002a00c20d4c1a9038a004c293825103320cfc8688833041a06e40bb826f132207320d8c38b064506a60e28013002a285c2938125035229542e1884d0dce295a0d4c015038a004c00489c4824b071409241978826296a092c1dd024a006414c8197002a2ea20cbc527002a18040cb85070cea1a3c00a8b111c0a095c13b915a832f00545294195a1a2066410680488033004c00c8c7082fb2ab402e414b86b213dc0a58066814f086c20d867b0c6e3c12009c0a702fa06ec053817d0a2213dc28f83591e320ebc25080151e1e0e441c98013066905f60be80a70032065428889fb09ed019e1ac80152342019c19b4195864200640bfc8e100b9029e0538019195903fe0f8805c814f03fc0bf80a7003206540d4867716de1be41f183eb036207040509067032d07065ea8ec517ad06c67b890c103be04a47808ca88353002c559419780e2077c10490231969065600a8c9482ff029c0bec01908a503fe00c8c7c80cf132c4dd84f500cd029e053801918c5029e05385270032471402e40a78032318c00c80a681ef002c5b740a789fe01748388199194d019e23084ed00cd018683a901b1eed00fe29391c2807705c40cb80f70169006600c8359007600fc28f8feb20520ce40d48d93199a029c0308d14807f363401dc17d08f200641ac803b0a3e3fac8148339072a132c20683d50e8a1ce41c1838510d100ee23c8359007e03fc3dd84f7063a22c428183e3070a0f4c3a187450e961df439c86fb07060e5419a840d0e2238b471582190076396207fc511054238b201fcd4d08f20d6429381b121c61224286840d007e0f5467f8e2900121d2407f417d8032094428f835920523fac19c81a9002a00c4053c51f06b23fac19c831b0aea434419f819d038221cc12e80a7048505ee005912882672b540308b16806334ec1b48e08803304cc018801902f611e46c6851f1b261dfc112417b80623592099c0310731022e37d91a6806304cc0458019006205ec0be817f164e069c855417d8a4605f4716417b972211e46918dc30a4600546e49141215607ac35b8223182100c6099808b003200c40bd8195013e05fc5938ec5164a125410c8b1916462a6c4918386832b2c840bfc00b052105f623c877f1c520924590417b9a9a147c23c8d530efe05f2018cb911b9212546e18ec50a3e348c23c8031238e3db48069123016a063475040319b8e086400a850100620d8445d81df081a1862018c4951b72371c6e285ff048a30440668030826700640ee808b026609442918015024a450470490ab162207ac35b800b184e09bc7a34133803207740458251002a125428f8125134237ec7038e0904321dfc5888e0500160e2c8c090830bfe3ddc02c90750e363f043c286dd0bb2175c14481e3026611441f6834905820462092c0151a75022e00c808b02f6149c83881990a4e41c40a38125041a471407a835b0df21d244628f8482f7149c00c90710332370a045c08b003103de1028f828117005429390710332380a00cc0191b2607dc00c82a30116027c8338c40811707dc00c808b0546027c07b8cc717d2343c10c817f0cee2f6436e81df02f6046207bc2a3001a027c23c80f7240e177207bc00d1aa619dc36e8eed081a0b5c07b81951c7103de0068bd9207e04bc07b8297163d0b5e62587f318710a8e00a8e08811700640fb82a3013e022c1aa8c408117022c2bb42a3802a33dc00680151c1e09d68688199067e083409482038cee0122045c0150bba0d8c16b87cb0d8e054c40a808b23c107de6e480198032080c0fb8275199a027c8338be284eb07dc66b4237850608da0fbc1f70826345413a820303ee104c00c809f20ce2fca13ac1f70826348a0fbc0190a460054151827503ee3632151c0190a46005413a8dc2851b069c8b342038032148c00a820306d232fc6788275a15609d435b420380320054209820321561adc69d852304eb3aec11bc1991ec9080e20982af002a35f418481f7802a0d5413a414d8716069a07fc1e905e5029e868833f2326022c443842b0059006605385dd05ae10341ca80ff08f21dd43a28739070606dc0fb838b21ce006456340ff802a33bc00c80a7002a06dc69d40a7829a0a3405380ff0619065605084d681ff1b841488ac6814f08dc146814d014e104c186847901fe065468c824915a10656006832d07a643743a0838b15ba14c456b417d9a9e092456c40ff8826003487390dd07c6028421d820300e20cf40be81df01fe0b9c0c98179048203aa053c237029a0a341868479014e0654112cd8f04922baa0cac00d03323b342cc40a78a3e0894348819505de029c30b8639201a193c456819904fa05dc26c82a30932172211bc28d029a0c3411b8cfe85f3341c56482498016092211bc41305f2345c293800d08f208dc6ca824915d90be617c84131a990be629391c3044a003423c823716520e2c17c90dc846f00342c78b21071643741f180a11d4e)) (q (ReplayFast.packedGroup 6 0x546bd8019215a149c42689191b1a066419f817d106606e444d817704de11e433c88251dda1af41e6404b814e338c025801504ae004c2268cff0332434419f825d041a19dc7bb86f903be073413781770372061415480b100e5012e009804b0a4e213448c859500be112c8b38127024602dc41980bf121605d4489840701d902fe036897922ca03b4381404b802a095c0098527123202fc50480031592012c19840d59412000c56340bf923202fc12e80fd01aa340a07ec91919f1035648c8123041a149c42680d503320cfc7fc902d1a02190c33b85ff0f06175a06ac1df1a0e282c4b18ac9219e17fc3af877d0cf220943628fff0bae1af420a83cd027e39c205fc9390245029e06a80bf014e0354160814f054203f45858b0902db1484426414f92362c1458182bd109a2c245858199040e0a2c54b8f0d1619029e06a80a7017f006405f41238a4e243c0d9826902d902fe293884d0222008c02f8a670a0e38a2053c0d50582375c053800901fa2e742498dd7014e002405f81230a363edc6f4412391fa292c6f0813d058637ba05fcc1d08f21f1441280bf07c601bc03981df04ca0c0c83c40fd83d2166452481e90a0e3f5c13640a7973a124c23c8009024603f460e80a70f8a209405f83e300e6077c18191671bd503f623c80a1054a03f40ef8e651bdd048e24984790012168c0f4859901fa028460f80a70606459c6f840fd801202dc4418129029e03f442887f881ab048c5838019024a0354088802300be2bf206ac2291536035401e41238222048c009802300be06a46e181250453149c04f82548353044401180d500be304c088802301aa017c0d48b4081ab120406a405f8b2a192c0cc833f00be266a0d4c1250a4e470c1c5811100460d544f88c4306461b4c0d44123824614846f341238012379c0cc812304524342161d0d1041a06642cc804903d23e945254207833243ac3c68691046e443c4818177040e3aa2160c2c305810b5e00a8da485870b0c0cc800921a20cfc114c20d025208a402442c3802a379a160c2c3002a0af62908b0885630e2c39842af868605ea151c52112ed0a86004800513850a66004800513890a5e37287c31cc10a461df85888517165432591991e850a2620b8762831f04440c78d6c84db146c6ef425d954a017212bc125199509466b98c05105631ca121c59d050a149c15e89a9006606dc7f3855f03b617047f0409188d6024211ec045197508e61a18964844b16548cc8525047a0ac421381b30aaa023a111c4170d89086e39787231325085628d8f3c8407445488f816883ef313450641f19c7e0ffc05088f51d4e217c28084a9063d078e001805b214619d20eec0030275070609b891083771d2c5e84165868e05920cac0cd0861059638a832682770d1c3c941399d5e3872093c165215208f43cc842681ab148c0d6843f047a240201ec03d1232008c2098e331de6104c0e2801314ca04bc81f86dd04522742011c03d1232008c6a881950046149c01e80d50b8638e206ac507109a38ba011c03d1232065400286770da204e406a803d038a004c1368d4b0046077c6ad845d024d04e606a8576824f001409e89650132438206ac12701aa00f448c802396e607a40ca8005024a0c847eb8e5d000219e43388eb91c963ddc723896f12e62fc43a58e7b0d1a09bc09d8139041a08540bc828b02ee0ea40bf808f15b2061c3ba88250132016c1f4802309be0152093c0d5032a00f448c8005024a07140098321024e12ac6a3817f16ee3f5c338882503be2b7434683e300e2016c43f4127909a147c6a640d5807a246429381950a0e03542938195007a06ec43681a881ab149c0ca8005024a0714009813d038207a42f4874d0d9e09bc3a587670ef2083481285ab121e049c0d9833d0c5e05b424490d305ca10347cc80d48383065409e803d0377149c42680051c5206648688197841a080a0cac03d038a004c0ca8a2114e6149c48c85c2832b065401e81c5002628640e280130a4e213453386e714d1065601e81950012071400989d0832b246400481c5002626f44e581a70a4e0af4025c199067e20cc0dc902d0c4205da01ec03d0826012c719800d0c12104c0e28141802629b2025c03d082637540e28013007a012c304803d038a004c2098a428097104c025403d831e354c0ca81c50026063c0a0803d024a1b4c5b783eb1a9d0656691818f807a04940c7800d032a27dc00086c50e461034244833d077a05ec5964195824a00fc00689f70da600043628723081a122419e817b1645063e0c780050265063e01e81c50026063c51e85190a560714009859903d207f451f858f1485063e0e28013089900f60c78195032e00f46a14197831e348a0cac18f038a004c50c418f824a063c01f800d038a004c2938321032e0654293803d035307f4711858f1c3d065e092818f001a149c0e280130642299c0cac199067e43440bf8ff9214a04a41068479037240b481784cd009205dc1ca873b0c4209c4747418f838a004c2268133826621b46e141338cee06546e1403d800a3e947eb80010ce21b443b281e50e461a34012c005027a0d2c79f8437004a14d401e86e9031d049600a8cef0352049409984130a3214ac0e28013002a06ec36e8197025a3b4481f81fd1c2a163470941bb8cee3e940068a368353246409941258266) (ReplayFast.packedGroup 6 0x1a220a7c14f01f6002458b817d029e03ec00983970012063c435804908f2436c551418f872e002402484791d122cca0bec14f053a03ea0a7c01301f6053c004800d00f2069c0be83971d1211e4024417da2ce2bfa0a9c3971041053e0098049003a246c07d8009051a04f429081418332081c371413d9c56380c1cb8f52824f069c1518afc81f703ec093801d002604f45c28b8b0a420cfc0cc82370252054c0bb8b8102f20ac453f413d84ea049c5de41338f0209bc14440fb824e03ec5c84127824e03ec6b28013027a0072093c127002603ec09982750cee1b4437c81ab1c2e38b428d859b0e7e07f2093c013003a03ec0938d65027b06ac6c68d850273054c19f4127824e09d47014127802603ec13a81268197000406540fd923621cc32a40fb803a04e407e833f0252066429086770da203ec0bc8177046e364a09ccd8d01fb09d45de801301fa1a7c48481c881fb09d45de82750026380c076c13f0091032e39781ba812f1e1c2518874803b00748568049003a004c04b80cb01da2dfc71f80fc8197004c00e80cb01fb404c5bd8fc1071629fa065c01d002627540768b7f170e19d43af8b851716166c0688b8110e6032c5c440ed88f220ac5c288f7166e21ac5c44097803a004c04b80ed02720004397839701fa29d44148d6d0592358a09cc32100021cbc1cb8139027a0504435814f1812360c85387ee829f0664290858f0c960ecc25983bb074213147e58787123a06942f84141872e20a46b085651ad504f63e88d6682730e5c000873d144e288c23c905107060c045b740ed872e03b453a8d930b1e05b41d38d8681db28cc0b68a2c812f004c00e809701da03f400087230e5e264c6b240fd944628cc51682a320760e2c4df40ed812e00740098a2b072e29d4076859b1b2503b61d38d8481970d1c46f4097803a004c04b80010e961c8c06580ed1ac20d0c0bd8ae681db00043a58d8f0eea105c20c80ed01fa21ac7f8882481fb23146b340ed918a35aa065ca2f144e23145114097803a35ec009801d0002025c19080cb01da21ac05884790fde3022076c013064209441128d988197000439785650e7a0e5c23c882514ea0e0c1f18edd1b11025e3978a270aca20ac5188a2d14660fbc4f4401d803a002400289b7089a004c00e8049000a002404b80a313a1025e00280090532272c23c839703323a244e7828b13a1015e002800905321bfc4dc401d803a0126249805d0a4232ca00ec013003a012433d86f700ae2ec45e490d101fa08347c88bcc80af20ac23c8bc9168e23dc4358bce8093007400980570146012433886771c9a03b45c982af151101262cd89e113ae26dc290833f21a20664094820d0b3201240f48721018607f202bc05704ea27845c983430f8e0df4828405780ae05b45de405780ae066414586e7175a088c5e5405797562f1436281e90606105c8b38bc6803b004c33b80010da21be43978723003a015c065809701fa29cc4c98dce81fb148440680fc812f025c868820d1f22374c4c98a76819719dc3688e3f01da025e5398e370a0e41bc28d8e2280af19dc02b839701da29cc3e88dce80af00043978057041e135202bc6770df21b4402b81e90e12166428d8a7320de388a02bc13f1c25007600986750d320004391872f0cee1be409c80a3028204f40f48f911c9616641068129023e061c1cb869f1ca6037c02a8057081a0074065809682831fdc206869e827b19dc076813c81471ad42cd83ff1c7e267474b8fd910be13fc05190a908ce3a0209cc0130cee05040768138828319d434c86770df200d40a081e91f22392c2cc820d0252047c0c38397027e1fac02a40358b1e1354204850d006a0e9c5b08291063d0506702813f872e000439e882508f20f8c1c18819039104f66e5899314dd04e600087230e5e049c52a8db10686466a093c0631b85048e53283431b81012e1908c3713e63a0c53a40138026048c0258cea8247006400a801300962da467b8acf141e342c001833f02520974053880b0d8900fe48d83ff1c7e028c2644013802600fc0258d7681fb04d43fb403f8096004c587800904ea37ca011c46b06f1004e009804b1b25004e293804b022200fc009800d028204940118e3d1f4a000436886f912861c241f181df203e38dc00680ed8332434419f820d0655004e01f80ed0096004c5218527031e3c941bb403f824a03b402580fd007e050400685270222008c33b80010ce21b4437c87650e461a3438481e5004a09dc09c40fd8026290c0028dcf1b820664868813d032d03b648c804b002603b400285270222008c33b844b024e141c36886f9006a1c2471b81df1fd63a1417e807081db03b400489d081db0444011803514e61b9c53b40bf82da02c632585950a4a0344253843d0a0a203c78e88751036251c8da40a780b625c2048c38b158d017e66a800b1589012e0258d710096029c5c180151af6017c0488199067e05f41c7852710963ee400c83c500021d2c3ba840d09120e7c29d854d06be12c42b68825016a187c30d83e3018e12b2048c17d00320f143628001081a1cf4877839508f20e0c1f08d6680bf006400a805f1ac2095c6bc8a2703622b9a02fc0190122017c071840d02fa00641e286c4812305f400c83c50a4e02c48758199214a234c293848901224552058c01911a6038a053c04b199a)))) (q (q (q (ReplayFast.packedGroup 6 0x109201ac01d006a00546f94035802600747b18eb70cbe167c00a801b0c6a01ac14281df023a05dc0bc89131c8e38fc1174033803618d40358285023a01e200ec035003a015c5d8401d806a004c025801d009e004c49a80350096383200ec013006a012c00e803f006a383c00ec01d0066003400982850092037c33b81870da216e403cc0f302ed012e01a804b00f202cc00980fd185d02ce00980a3009700d47078013006a00742e88033001a012a03cc01d00660034221404fa00603f4616403fa006385200ec01d006a382200ec013014600d4009801d1bb100d6009803f009e015c01a8bc8809f013c019800d1056012202bc0130146004c7b1805680cf1f941c08800809f00fc5e1803f0026028c5cf801d926a149c2ce801f050a028c74a90c51fce170400e403f802624d4019800d007e0884027801300ce38e407e8c4a80cf004c0518056807f013c009803f2006028c719404f809e00cc0068ab680af00cc00680130b3a007c14281db039e077c0c882b8809f00cc0068013022200fc05180fd02fe015c61180fd0146066429085d106ae18ec74e860510960e74115902d0ada02d413c83d91d3205dc7478877036e03ea01fc03f009e004c01989351be224d417f82431c71013e01f8de700ce004c027807880cf00cc00989350a4e0bfc071806700f324d471c405788f21f9201fc03f0066004c6f382ff048638b201fc05700f2149c009803f1be501e602b8079002602cc0de8c1e8167004c027860b188d01e66f385d100660bfc00980e31c5a019e2ce8505003a007c14291691072431202bce2d083600cc009800d003e0444106909702fd00d607e8b468067004c019803500ae2e34033900300f202cc07e8c0c8167110c6da4067806a36c402bc03500ae2e640768b9280af035c01a806700ae00cc004914f072e3a2457f4067806600d400982851e520124129815280af00cc01a8057229e23dc6ea405780260a1479482530d3d00d6019803500ae0024059801300ce2a22059c0570026019c0098935027a329a02bc27b002602cc07e80568167001400489ca80af015c0244035806a00cc05f801301462ec407e80a3200630bc000872f016502fe01a80331756004c49a8e0f00970a14794804b185102ce1cb8f5b1c29012e34f841f1c1900d600980350096019e290891b21a20cfc49a8199014608ac2ae8279097e076c7a1913109a2139c2439192809700cc00989350092012c5e482851e5220ac5a0404b9c5a02fc14284ff1e52032c34f8419188900d600989350066004c01a804900ce03f405181990cee1b4402580d121a20cfc0e9812914f5012e000872f14f2012c7c38e2680cf03f40518ab710562d1a01ac03500ce146c00980bf1c71019e01980350a12032a01ac033006a019c5e38a7108e23882025c4190095019e0198ab7179100d600982851e5200d4190804b08322004464869f114e0d1c4f14035882e1a7c4f0813b176900ce01a80330012004c0d080a3161d00ce01980350026019c05180c480cf11341218dce8067004c48c80670066149c05185c280cf00d448c80130066001400480b300ce272a076c0a30025019e2938066817f213400e4035806a03b405f8dda81f7087c0e88538817f02fc009900301da02fc01a801301f603f611890d081f70d3c6fc87e5184503b605f8521006a004c8018199067e4344094822b0c0a15b4403827902ee05e47f440d7926a004a05fc0351c5902ce2938013103e08c48928191011e243c8718554806b004c01a80a39d6e0664142833f01ae16e2027c04f0a36204400e4035806a370a027d0e522cd00d600980350a1a3a5414281d70b721ecc0bb403f850a3ca460f40359ec600762ce8285003e3f9c1159159054e4312009c01d199a00745b2803f0026007467f804f006a028c0598cff0546024481d40a3803a33fc02780350a5620c415140978c96166c04b83de806b00d400e86e1006a013c009801d0146166c0008cf901631c8c39788e68147007466b404f809e0074677404f803a013c67f80a3016202ce09c895a8163028c03180128147007401a8cd6809f013c01a8013003a012405880a319da0e5c23c809f1d122f8423b8cfc8147004c00e8035009202c4051863100260d04024839708f2394c394872b0e7239cc1c18307213902c667f8cd3072e11e405e8e871d122f74206894f19b9028e0518cd6809f00d4009801d19fe0124027895b19a60e5c23c80bd1d0e3a245ee840d129e062a027c013006a007402780a380c6068c676404f99aa11c45024035803a341400e8035009e33fc48d819d0a42066407e81f10f49013e009801d19fe00d448d819d02da148419081990162081c3d24035803a3414051801d006a0db41258035002600741cb8cff064202fc0fb8e8908f2097201fc01d1a0900d600e8cef01da004a00ec0b301f6013c01a801d016603ec004801306422a24290803f151a0ffc12c859b1fb2261c26180fd089100d605980fb00122a3405980fb0012007448d801306422a2401a852101620502059c0fb024e058c059812701f600243598af28167004c09380fb00122b9c5798049072e0c8423c8e891d0e2bb40598af0824f03ec0a7817d018a0024006812682fb007448d814f01f6002400986b3053a148401f8e3f072e05f458f8b3115462174599417d834e) (ReplayFast.packedGroup 6 0x105c2788b49188102f628e80e100ba11e45e180bd1881035e06b80e301f503f6002834701f9035e5328005194a11e406b88f71c4d03ee7198e31038229b2040c04f00660204286811301f617346bb8de51bf204bc10c8b0f001241d207dc08100661434089803d0b9a135419e801914662e2c096807f15e5020604080308097012c2738367083a06fc4c64081810203ec6f6851f029503ee07f8ded08f214741ac91a12052103421c8feb072a0bf418c83851d260e0a079ced11c4902060198081009e00cc071811102ce29b4019804f000a04b415d80ff08f220948ff83e303be38cc0388e1d1c6217fc24288c081c7147402e8a6d01af11e400291ff104a19e477681df0d7a3b2c13783cc809f3824027803301c6135419e84091f6203442c98f251c66364c06b8a6c81c7013c2048fb1134a03442c98f25006637e46bb8ef3149d013e0278e0880cf016c62d8e52809f00cc027806701c603cc7d883e31882364c27e8e3081e7038c6208a6d000a4132071c04f01c60202033c0d10066013c2d08ded002f269420184070f62005c21c85df06763cb2027c0f3009e0c840338fb107c6310488b82f680cf013c07985091a6231047198a6d000a019a027c5091a62013c6f640f381c624642848d3101f603ca07ec0cb03922f3a07dce3314da445c20b873681e724646f640ed867a01fa071c36b1dfe27f476740df837e110206bc12d107903561a38c65133e0e5418940d3956a000c4fc40c583f20312067c00300c1031672d81da8123117c0488076817f09a407840b9979e2d1c1708b5a816f14740b240778eda1e9c03b81b9062102ce36e86f91f79029e28891c7016a14740c686570ada122c32e40a38a223db404b805903f208b429c91651d8602b41d740979dfe02748028a1c8123102426a87a71df608242a7844f0b9100c60098030811b0a3c0674087802a26ea03fc003014d017e558805e80fb011403f407980b20bc201ec0f5007901de10490e080d71374009405982b60c2a01ad181016100ce5b28033006a004c65f8369006633dc01ac06b006a338c67f80591a0a147c426858f0b46214c00c81fd19ae28240488f3680b300d46718d0500ee01e400c8059089a00043a5849319b2231468340599a0a01dc03c8019089a19dc000867b0dba1be43c1874b0e461afc24988250eea26041f185d5081a01f402c892b02f5016666d8cc9140a337481180590432105481f85a7049e079c13981310b62175a03ec019215612ec25e81eb0fea09843fc40799cd60a14862801f04b60834249847900f20be466c4079850a21ec0c681770dc2147c23c867700023bb43c1873d081a3ba419c83950ac212d413884bb0ada336c66e88310c8641f203bccff1a0a01dc03c801900fa33e466680d5141215c4681407d803242ac0f58cf9199a0354504816f17c501e6682851f05fe0a1443d8e6b003e0ec4418820d02960354504813720e901de4d284071fa6142485583f70afa0e42027c1511fa500d60198cef1a0a00d41cb82cf1d12340a01ac04f1a0a33fc18a851d0b1e168c0fe803519ad015e10c8f8d129a1bd43a1872b02663962027c033002634140278369197d013e02b8013009e32ec11e8062809f341402b804f00ee340c66b895d1a0101de67f864b068a3332027c057072e01dc03c80630016013a03cccdb12d2337203bcd0500ae33fc16790ab034e144c2958277049220c202bc03300ae33ba035c0131981015e0358d031a0a105c02b856480d7341467f8321087a10343b780578e5639cc3ba8492809f2b2c4b48acc8097004c0508ecf016e0dac1874033806600546714049868e23a2019c04919fe00cc00a80130096165c74683151a0a10f404b840d085e108c1eb846f08f6155c0698385088a0c62025c39705fe34142cd83ff133a0f7441888b91a06330420685ff04323d5a024ccff0066341402483150c96158c66640498b3600cc67f80d1072e0bfc6818ccd19f2006c402820d1d2a22e42ff8ff71ead00fe2378382806700540198ce2806b1b840d1403399ae341467f8397158e0244370906d19f240ec4a5401d87ea217a009c01d19fe035c0098035003a33fc019804f002500ce0098935002600cc051801d16d200cc00e801300960f2c01f8033003a004c024801d04ba00fc75e8033083603341ea87430d4e20bc043404f814633da025c0a31a1d012607e8be8807f03b4019ccff003b004c00e89b3002600740198035814600fa019cbbd002600cc8018013003a00cc01a803f8a423cf42cf8015033201244ba803f21ad012600a81691f96080a01fc4f3009d00d600980a30067004c00e89b3002600740468049006a00cc623803f1b9e3d34206807d009500ce02b800d1c9200ca02bc01f0462015c6084049803a004c0248233052610bc11983f10dde3d8c09083530de240ca024c01d0092004c035800d0cee1b4471c80339d6e197c019406b9c72015c6e64049806a007400a8013083e0e5c3b783a30e561aac03580b9083e01dc00a8013011a01240668857114a227c10685d312ea3fcc45191150b7a1d42035c0150746107c03b80131d6e0f9c024865f019a215c452889f041a174c7f988a3203a27643a840579c7e3a8a01ac013003a00d405180151bd9013e24c8483098e12ca025c00d0b3e08c479d829706de0fc201fc013042a)) (q (ReplayFast.packedGroup 6 0x10342fe90fd1f15024608b82fb0daa10343ab85ea8047143c011407387660d4443b4057929a015c397850101150086325851d0b2a008413780728103192c2ca83510ae6251c1d084cb0bf501ce0e581cd03be083408680d9221501be18b862c809701cc036891f08161214050880f0bed00e62858f6d00b200e428580bd012e02d201cc0590a163db40e280bd016a450c008811101260e8c01c815d00ee111c1228e2b04322ef47018417072e234201cc50b1b8638ac7018a6701161cbc4c2402384321ef420b808b07c61e1480a40218c9616544898039021d005e0058060802300442098017133a144401940178022104c01980110a22012c088802300de024400b8019010242ac5158d7b17062bac6c78d851b22433c02d8003026e1a3c720875f022a045c8bb90250042413c0c48211069a046c22b40818022012c04040178096005c008806f1ae10246008804b00de005c48c8d708097012c048801100de006400881110046024448c82190a221bf40c080b914ce29740518a688173086428886fd0302004408880230172147c7f5900d0c9e0bf478c833d019e2c648bf8b228173033c59040a3811617fc28f87850bae190c0b8900d0ad9012e008804b01222464037801917822c947038a6b1c36035c6554091802e0444008804b014602446f340a38a2237ac10c8a47019e2c1a04bcde701270a0c28a8651033615b4018857d0742138c262913681070864067404b8022144475785232156005c6f340238b1e012c01140779dbe042a011c40908be0ff200bc011082600cc28881110046020c85580910022104c01985110046020c855801700de044403b8093012e2dfc5c389d503822e2204bc097144e31845734097812e159420b872b1ce61dd44fa81c118e9025e5788c611461024e6bc8d890822032a041c011082600cc040c06f1b19008e008841300660444040808300460246288912308be01bc04840238022104c019806f004502467b691c7031a02d414186510122091404940838102004420980330a22448c22f80111eda471c04180b48103005c0088413006614440888077012e02e485580810146276c5d78ba700922eb2051c92913c62a2c5dc80a3179502e65aa8bb5178a27845d58a89014704dc0ee8003133e0d1c63284b7081e20944b8876507d203042f24097822200442098033002e01dc28880972156028c6fd8a5318c20d1c05c88e91629028e0088511215624a40518a6b0173318459240a3963a328c5318003027d025e1cb80a3012e2c4c6fe8c6114a9028e06989f914ea327a04bc13f012e299c6308b20812f297c0018b1a81270b6406e80db0a0643a2048c0a105a6240c441866f02ed020e14185110b2a19343168627118e1902040cb5912522d3a037c59d0189005e00884130066025c02c85111eda028c037808106ca005c4a0840705fa104c0198511017a02d432991430506190489b8ee501de140c0188022802f00448a1805900de24941b2851101460c8475580168103004420980330a223db402c806f017a02d414191431e320ebc20184070c2a3c3c1c8866b08fe0f0477e862a80df163c025c4d50a761e9a018c18d0ae5008e7018d8d125238aa00bcf6d00b202f405a8283234a0e44335862b095218a4281865105aa161c0bb85530cde01ca008c031002e0ffc00a8f1900de39441df801106f2008c0f04011802e0ffc0188f191ca2012c2888689081a3db402c80110a06052400a8f0f067a38b40c680b90c8602041948dec81031cac3c08d931f5238ca037c017006214441ff8f191ca20efc34483ff002a01bc025c63f111a0efc025406f9e1e0e4427684a91d4e1122025c88d234a20fa011c3ff002a008c31f831d063214045b589868063005c1ff8031222a435c26189a30a1213fc2378015084a120c1e884ef093e0e840378099012610345e18e2d188244bc06685ed01060fc442386a8806300cc00b809101c238fc0888081009600c2070c0171c7e02441ff90bb0103364c0408c40814f3f2c2244091802e0ffc28486891f6238fc01980319b2638cc5368ed71c61005e0888031012238247168bc30062005c0538e1d14da2c9c65680d7826e000c03f85c51049029e00b80310a223db48e39123014e02d40c680d703f2031413f8ed50a06075481082d10ad9035e00c8ded1b2624a471940179c1238b401885111eda016405180bd016a025c28a80d1031a168400b86570ada15cc593857d072a0e8478784cb075e250419e858b07c617d411d8ded20a2222c00189ee817b06040ab40b98ada15cc1e083a08103038470e4031806238b2027c18701d100c60278033010200c428684d50b9a044c19e80b91c02360c70a812f207e1b7433f8e53176102e626a833d0a1a044c2e68321017a04bc47e80b91ca6072439580090d562aec5998b4b154502f66c589ab1c4e105c41e821917a6403c09586f90f061cac8118e590bb639cc15b84751eb900c60188081009e00cc05e811101ae012c07180f315e630240048221171503ce09780f3209a219c0048b3081e72a8c7a88c4881c72c7c4718c3881c3219c71840d781ae038427f851d025e03f451987cf14f1038606b805d01c227444f28009027d0386002834701aa072454640d79b1603cc53240bd809e00cc04080d71c3a02f40978321022238cc718911701f2) (ReplayFast.packedGroup 6 0x1dc08080ea80a70d040914047802200841ed8bc300c637b201ac18d050e02d40c081768063063428e8657006223642b640279e2a14e2010c02100a6008400a80471ae2009c01080470a161ad400a80110222379c6d18b071bba32240a6800b1e6e291c01a8b9d183a1c6c10b8edb00d9011e013804700420126285814d034e002c475903b1765011e01380f51122009c042801117220044010850b0a1e13fc07a8111072e36e4449909515f6035451d80351822085c0ca80cd0182432c20682c6806b142c2cd80150b5a028403d8103020a09a4047916505c60902013c0210d6a166c00a80111eda032403a8027006a357c572838b008e35bc5be8d73012e289429f9107086d011e00a894b1ae500d601380350092008400a86b51eda032403a89770b36020c8558097008e2c145858b0d11da270a023c38b0016008400a8001008e1c8c6f1843701c9020e00a81110a522c242e88015002e1eac10b83e321760b32024c021129600d40138977002a2c241c5804708c900d601380210d6a3db406480750b3600540088af505ae42ac04b8da9010628d2013c0210d6a3db406480750b36005401a80490122028c1cb915314fe2e045c390ab012e002c1a080b11712009c4ea40a38d6a3db406480750b36004405190ab012e07bc05c8aef15e226fc57483430436009e349802681730e2c83688351451028e6c38f2115d9024601080350092166c4a5801522a600fc5764049806a008435a8f6d019201d42cd801500222b8c0248d6316f6359c04b8a230f6a0edc09b806680930044010894b1acd00d601086b51eda032403a859b0022012404880352156025c05c863d0146068c1be87c713b902e6010859b00220e5c051c03f0146086458c89c923722c8a051cb1d0666068a01ac0a3176a00d454440a3872e2c8401fc00b071646045a8873d007d0246010894b228638ac10c8017164101d620086c2809300842cd8111012202148558075012e004408880750092030204bcf6d01a60a0c03f40498432025c51d80491b89025e57c80cf14710246010894b010b00446e1407f8ca201ba013c3cf026e0f8c76c8026808f002c2758bd902f2077c023407588021fdc10485cb07fa3d0485e4035801600d2010d05700ea00846bd4075a0ae01d4010807f111e143c04b407f804201d40488019022201fc04280978032025a03fc02100ea024400c8011076e288c5718b7b1ac604dc0088d670a3e31a403f8479067a3ff4776409180321b4c048809780220edc049c4631b1d02460088d6480eb01d401080911706142c0a68d71034e024c6c2409180ea008400880911ae236145c18aeb0e5a024e1cb906c81233db402c80bd016a024c6c64075802200846b2406d819a204a030c3cd0ee900860308021002201b46d781c500322c447038a53071608640e18dfb0a16033a036c0210a46165428280112286071400c80611b5e01b433a868f034e2ea4529853f1bf501b6005800713890186010809100c2071400c811100da255c04b80a300e901b60488061038a00640888007012e01b4051c50f010b1e9c10480be80db001c0368084812f142c369808596de0fac717808516450246030852322823abc0e28019018a01b403acb6f07d629a2036cb6f07d6069c4ac827680c301b40e28019002201d451d801101ea19dc36e8dc704322434418806080eb071400c8011071901b60088523228645040e28019147601b42ca85230a0a370c6dc81eb026e4304608406d838a00641c6403981421a14038806d094a437a011c46d01ce152a010c0230042375a011c021004600e43b6820902f22c1c1c58046807337a40518b06804700446d140218046008401c88eb162100e601080391bf5008e01080111b5d008601c80210b1e1db43d3820902f204a40118075012242fc0238a9a8123163c10487a7025201d40088c108047163c10480230f4e04a4287811101160f8c04b80b911d62c840488b2481732c6400586751c2e2ae470d4097802202e46e38011172200441cb9085081a2bec6308a3b012e034a045c20920220ff2023c00b008e19c202bc26902d5008601c81c500220444010808b088e09140658057042e10641c780db119e41341a083071115015e06d8057187d032e0e28111048a094c6088217071e233c6e38dc506fa25a2045c0210072022c06c80db068223ac0658b3e81b730c4826800b16310366031800b16320d0454d80cb91122c8a045c01117220e5c6088c571b86061c28e80808043008401c80cb0116015c4758b248117032c70d841701b6036404540db9f863862065c011172200441cb80c112d23712060c0111b8d023e050808f01d5008601c8021018223ac0d380c111d63db406580d3150e018c00389c88183030406ccbb301af018c062c00b034d03067b680cb01a6297400380631765008601c80b9004213fc0088595018a28ec0508dc30c9602040ba808f0762244c06040c5818a02040c385e7072e2e42010c0b900223db406580d3004228ea069cf6d238e448c05a40cb8b2a0a0c326806e804304dc062802115721bd2062cb9318c22bf2060c70300d902e60088db881470fac07b40858432005a03ac217022e1b7436d86ad0e921bdc20c808522be0f540e6809907c611bc13780750b6a18aa04bc23b1e0502461a0851d0c96024410684bd0be6))) (q (q (ReplayFast.packedGroup 6 0x1c941f186cb0eae020c43e812f03be14dc2fe8cc28107015c022406d808a005c036807b882600ca036c045002e00cc0068515082e1b14652405f802e01b2022c0450a42147c697404580be147429080451a4e105c62e87750e8639143b78b6c808b002c02f808300f6021428a8521010e350c1a085b903f601140e48b72810f147428a85211a960d046ae84170eea1d04726817b15c1020e04180858a42318a041c51d0a42017c00585150106349c20b87750e8639142b28b6c8107140c04183411a85020e23c809f1a8635445f9841705b60f541f187430e823914726808b064a33041be909a80f7148468a405f8a4201ea005c52100be002c03dcd1f2082148428f8d2b0a2a34e41a081c916e1002e02f807b00161484691400b8a3a14542908083010a148428a851d0106002c043851d0a2a14846a4834110e21c747228e5316f1021e20b838b0f21002e005808595ae0b7456f40838a3a14846ac85151a8e0d044a687251c9a05ec56e407b8a42017c28f8d1d1a6e148428f8d3307d6147469a85151a5a01ec65e800d0f1e285462f838917da037c19e8e7680f7148428f8d330a3a34d428a8d2d0a0613fc04b8a1509c2406c8f8405f8a3e017c03d807f802e33442098daa80f7017c00b807b19b6104c6e9407b80be145400b807b19aa104c6e0407b802e00cc02f851d0826375409784130a42145428e851f00be01ec00b80f90382251419e8c1901be290a03dc01700ef334c2098db680bf005c02f807719e6104c709407780be005c28f807719ce104c6fb4077802e147c28e85150a42140c01980770682005c209812f1c7620f443084171b3a31248c483c7041a110453b4077802e33ec2098e2480bf017c71e805680bf017c28f851d002e0da46ed801706d20d0403b867f0e4200cc006883680ef005c3b28cf70d62385202fc05f0a2a005c0da8cec80bf005c28f851500be01b667084131bc9017e00b85150a3a017c67e84131c4d017e28a801700be0fac03640758a4610fc8aa406d8e8e405a034c12f00a5015e00b803280a741d48438e4a809305641004047904a3ddc000885b0a5a084c3bc808d0b5d00e65ec8e2d231a38ca01ac0010cea1cbc3b38e41016d00862ce8020805716740158285006a3a540ed81ed020e115201ac2850b3a00ac03785670b7205dc0f68181004500ae0f991b6804701fc05a4021850201fa00bc023002e125c0fc8ff3058a00840aa8075052900860118017092e07e47f9814909fe167c010827922ca097c788802702d208d423984f302ea15cc7164017802e00840184017806a005c0118015004237b200bc0390056011c01180211786310471682170166463400b86ad1c662d2c55d40479eda034c08880a100ee0b4c8b2815d04c605dc16280ea803b13b400e402b80422f0c015850b0046005401080111bda37241ed8053039100e60248022805700ac01ac0211b2500ae010802b006300446e4402b808e04440158f6d0042004407881df07b638b401a82e702d6042c0188038805700845e18021004600546f68021004600ac00883db109e19dc36e86f9203229e2003c0070fa100ae2cb848c80530e2c41a40238022008c0108dc88047008c0108e0880470044015802303f2015c0aa8075005214040ed827f052900a60fc807509d23db4086822d1cce45940ed80ab0052140c043405783f2012c27f85010a16076c0ec827922ca097c78880270112152a025c1f91eda011c1168026804700ac00c80210022012c27f85010a1e142c1ed80930046310404f8cac8047008433b86dd00021e14716801112860f8c0118e33207e08645ec81290232077c084818700e20604052900d22aa205c2b64023887e3a14011404b80ae0084025405780560044010801907b6011c7b6801900420044716818d1d1e00d402b85a11c66210c6c940578a3e42c40d6843f0cae08ec1dc85470bea15242b6402b805607e401080570a02142c0ed81d904fe09e48b29109016a06040aa8109004e45c4403823509f238b202bc02b03f200847b6810f021a011c0c08129016a08b413f81d5041a37b408b86dd1c8231041828674804f009c8b2404783fe09a4086402b805600846f680d7178500ae0108f6d0056011c8b280a10097310402b8d92808f00ac8918f6d008e06340108d930042012c6208057842e027c00b8aba8097077c03b81290202101472f4047804238b2015cf6d005600840088111008e04340879165025206e404c805707b6012c6f68069047228ca034c843047229e2025c5a1206e38b2023c02b004237b410481df004200441ed80391b3e28cc3318d9c80732f64719402b808e0084008811100da13fc280850f0a1600e4015806902e204242488953009601c48b280c7123e437a034c07502aa142c287850109fe01ec17191650156254c24282c505a205dc2f881031e3a01a41b8407b82aa02d411f818300960a7c0bb407585da02a48b2402b8a16143c28084ff03fe0814082810700ea05dc015882312a501d614d8075050d00e6050807b00e200e4481845b09ca414c6fa407b81420414083802b01d60a6c0bb406d808e00847b680d3224601b48df810f006238b2036c04701a60084104806d00f6066c716407b9c5a31046f6851d0cae15cc20c8395210a0fac6ce809f196d01d6165910a80db034c050823b05a6) (ReplayFast.packedGroup 6 0x35340058cc116e60024691809f17e611e400080051a9a001c00780631dda118c697840d1a9e00f449886d30c963b2423480748023004c00680091a7635340058001198200140038e950b72077c7eb8d4304ee3e7c2318d22801b00340038013001233046a68d15050a006c31a81df04b62b64735818d0f5a05da006c0070b3600540008013001233040028d4d1a5e19dc33886750da23934722800d1a9e41bc6a18b7301a23cc4691400d800200540048d2f000a353400390451a8620dc71f8d22801300c4003ce2d0002003c0038ded0a3e00246a98013174a06648a2884b0ad2067409a80b510d60ba419c91ab040a14441bd80ad22de01c2004c0171a0a00446e48e2d000e37b400a80251c12364c0178001025a001441283eb00a6164c7184007800e354c0048dc9064238b4000800f002614840cc851105d23db40258e9f0a0a1a446c9802718820824844800d1c661684159801d014d00360098ba5044e4342004c3210002445c0148b26800f2f0c00080111b92005c682812d000a0d0c0038971009a4812000c0090042007c6a9801700662f0c0088dc9001a006470480011959006600c8021003e354c2cf80111b9200241909117007e2c9a00cc021003e364c0128d528013007c6f68009003200aa004c01f1c5a37b428f80150042354c7048a6d002e004402b8dc9001a2c9c017809b0012164c03481fc80030e5c23c8001104a072439e826a805700ac00f8025146500be1e8800b00b900261e5800b08f2002433b8eed00021d94206873d005e0e2c12483831fbe37da017c02f0022374a017c47900123bb42068825002236ac2ee83391b820cf409785370b4e392a015c021003e2882010c013003e38b4290819920e2451419f819d21a2212c0a1820d030605dc137829b04f20bd45198dc9039a256c7f7401f803e005c0108d4d005e008400f8017006a012401580191a5e2b6401b8d230a22448a01bc01711d601646a1402f8042007c00b802f006e286401c818d02ee017c00b8c6316e6006469783970076450c285894b1aa23d4c69d403b802e2dcc00c8d2f072e345463180731aa2082c5f9868502023b7a01cc017030602741028f751d6200646918ad91a5e23ac6a14037803e008400b8d4c805f008400f80171a9a007c010802d030205d4142828304de005c01a91c70032027427f850f16e6020412082b5005d00d600f8021002e2862010c01f004200d40a2833f14cd00d600f914500422e94016803502ee060c533819d016900d60cc8a66805b09f43fd4021974a01ac01084ff007641c2010c06b028e0bac5d2908b222605c40b980b5023e0b443d3806e803f007c03d80131a99007e03d801316e6004c016801f004200646978d431982124c0d58d230046002456c40238d3e072409f840d067a18fc69d402180260a1475a859d03b6096c4298e6b00420ec40c68023091e091a016c0131431007e009801f00f6286200fc013003e01ec6a6401f8a2a007c06885091f623bfc1b5884d0b2a128401a803703260e4424583c30aa2199c01640378a2a05dc8028391005a15f43338550806b007c06885151dfe188401a856d0afe122a01ac01f01a209f413785950a2a3e7c1b5831b00260634019816108263e4c5b9802f806a2fca00fc01f006e05d40c9864b0b2a145427d8627093a00e41d88913055a0bb479980450976158429e8545005e0afc2b54045835e13ea01cc80d11ca247201bc64b0b2a0ecc2bf80370c4e05dc1558184806f0ecc2bf864b0a2a15cc1a8827d05060a1405a80190c1e0e847e584ba803f004c822807b00fa145469190e7006e0a142ce801f218a0d1412d81f50ca2008c123818d02be0b7a01bcd23003200dc697897720762dca01bcd2f1aa2348c6a78d3b082e13045b940359a5e34546a88397122900c600b807a804b005c03d8017004a38b40188d051bda003401a8063178500d670480171a0a00340d18e1d0a2a203471881e900722f0c0a6903a804b38b400b8125002200541908057007a17440128dc91c3a104c0068035006e0fac0f48046806f104c71840358b1a22f46f64025806a005c09281c5003200dc0418b6f025e104c33b80010cea19ec72590750da21d943a587230d1e1afc0ef81e5038e009403089fe806f071400c8083007a04bc209807720ea083401b90c1008900de21f81ad067a259404c8094806b104c00b8035010a021c01b8011043900de097841300222e6403f80371c9648140cf8044810f00446db4085882606ac6f640358826020c01a8413034637b201ac0770022375401a807e8107104c006800500ef0044521404580223062005c00b0022148428f8d2f008a148428e8d51082e318c3ba87431c8a15945b9406d9a2a017e01581fb0b71011602285211a750116008800b808a005c00580770016011400b851d00be33742098dd480bf002c022851f00fe011402b800b008a104c8a78e89072e2e62005c0450a2a002c04184131c02020c022851f0016017c03684131bb6000439180c280db104c58b405f802e18c2005c045002e00cc022841300be002c28e85150356389a02fc00b008a147c28e801719d2104c6fc400b808a005c03d8045002e01b400580330a3e005c3768515010a2d7402f40858a3e14546f280170dda35dc097889912d501b6022800b082e01b41a0894d1efe)) (q (ReplayFast.packedGroup 3 0x6642908ba5228a212c0ce802d016a060c0bb4009800a00240038d4d00da00245b980010012318c6a68005001e2b64001805b219e19dc338868f0d321be434a800b02f20034021801102ee061c0c981e300a201941ca8397070202bc69787d7049a1f62008c0050012001c000826f0506072c0ef80791d6204246a18d2302521562006c1790002000c33d86bf219e1a6402d837d06fe010402a804f0175002e0008ad900063cd41c290e71a46250472883e3104a34ea002c0070926004c0068009002234546a6800b000233040028007002e21346a781e916e63f5c6a18919004634ba00bc013001a002469d80111a2a) (q (ReplayFast.packedGroup 2 0x2ef45908ca70006003400a85271c061b14008840d025203b4244400d80022c84001805b1c2e16146f38347001e003403385251dc5003e0008003068e003c1cb805b00ce0e8c03287df0fb604a429783750fc23b5413391388023001c00a87dd0efe380c6e1809b1c5100360008397068e01547488e528017) (ReplayFast.packedGroup 0 0x28007000200245d2800b228a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30440 : (runProg 6 (evenMask 217) (s30440,get4 s30440 0) p30440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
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
  intro h3 h9 h37 h50 h51 h53 h57 h69 h74 h85 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u37 Z2687 37) 49) 53)
  have u55 := (R u53 (R u49 (R u37 Z2693 37) 49) 53)
  have u61 := (R u53 (R u49 (R u37 Z2698 37) 49) 53)
  have good : Claims4 f s30440 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4947,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1348,Z6793,Z1348,Z1348⟩,⟨(R u74 Z2172 74),Z7347,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3066,(R Z7822 u61 61),Z3066,Z3066⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5255,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1505,(R (R Z6891 u70 70) u71 71),Z1505,Z1505⟩,⟨(R Z2344 u77 77),(R Z7451 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3327⟩,⟨⟨Z920,(R Z6026 u61 61),Z920,Z920⟩,⟨Z1723,(R (R Z7000 u61 61) u70 70),Z1723,Z1723⟩,⟨(R u113 Z2508 113),(R (R Z7558 u54 54) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3568⟩,⟨⟨(R u85 Z1122 85),Z6506,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u53 (R u37 Z1885 37) 53),(R Z7122 u71 71),(R u53 (R u37 Z1885 37) 53),(R u53 (R u37 Z1885 37) 53)⟩,⟨Z2876,Z7716,Z2876,Z2876⟩,Z3855⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5069,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1389,(R Z6817 u61 61),Z1389,Z1389⟩,⟨Z2217,Z7368,Z2217,Z2217⟩,⟨Z3144,(R Z7838 u55 55),Z3144,Z3144⟩⟩,⟨⟨(R u74 Z593 74),Z5287,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1549 96),(R Z6930 u70 70),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2385 112),(R Z7476 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3395⟩,⟨⟨(R Z984 u81 81),(R Z6118 u71 71),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1765,(R (R (R (R Z7027 u54 54) u55 55) u70 70) u118 118),Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z7591,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩,⟨⟨(R u32 Z1203 32),(R (R Z6633 u54 54) u118 118),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z7142 u71 71),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2942,Z7735,Z2942,Z2942⟩,Z3881⟩⟩,⟨⟨⟨Z267,Z5141,Z267,Z267⟩,⟨Z1408,Z6846,Z1408,Z1408⟩,⟨Z2236,(R (R (R Z7391 u54 54) u61 61) u118 118),Z2236,Z2236⟩,(R Z3210 u118 118)⟩,⟨⟨Z679,Z5409,Z679,Z679⟩,⟨(R u32 Z1581 32),(R Z6949 u70 70),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),(R (R Z7496 u54 54) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3447⟩,⟨⟨Z1015,Z6288,Z1015,Z1015⟩,⟨Z1821,(R (R Z7064 u55 55) u71 71),Z1821,Z1821⟩,⟨Z2667,Z7616,Z2667,Z2667⟩,Z3697⟩,⟨⟨(R u96 Z1245 96),(R Z6721 u70 70),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),(R (R (R Z7165 u54 54) u71 71) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2990,(R Z7758 u61 61),Z2990,Z2990⟩,Z4768⟩⟩,⟨⟨⟨Z379,Z5196,Z379,Z379⟩,⟨(R u96 Z1446 96),Z6871,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),(R Z7416 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5746,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u32 Z1642 32),(R (R Z6970 u61 61) u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),Z7533,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3509⟩,⟨⟨Z1035,Z6378,Z1035,Z1035⟩,⟨Z1853,(R Z7086 u71 71),Z1853,Z1853⟩,⟨Z2822,Z7690,Z2822,Z2822⟩,Z3793⟩,⟨⟨Z1309,(R (R Z6744 u55 55) u71 71),Z1309,Z1309⟩,⟨(R (R Z2135 u73 73) u97 97),Z7314,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3031,Z7784,Z3031,Z3031⟩,Z4880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5057,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u74 Z1353 74),(R (R Z6801 u54 54) u118 118),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2182 74),(R Z7352 u61 61),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3080,(R (R (R Z7826 u54 54) u61 61) u118 118),Z3080,Z3080⟩⟩,⟨⟨Z544,Z5261,Z544,Z544⟩,⟨(R u32 Z1520 32),(R (R (R Z6897 u55 55) u70 70) u71 71),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z7456 u54 54) u77 77) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3337⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6048 u70 70),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7005 u55 55) u70 70),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2551 113),(R Z7562 u55 55),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3596⟩,⟨⟨Z1154,Z6534,Z1154,Z1154⟩,⟨(R u37 Z1929 37),(R Z7126 u71 71),(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2891,Z7721,Z2891,Z2891⟩,Z3860⟩⟩,⟨⟨⟨Z187,Z5077,Z187,Z187⟩,⟨Z1396,Z6833,Z1396,Z1396⟩,⟨Z2224,(R Z7379 u55 55),Z2224,Z2224⟩,⟨(R Z3155 u117 117),(R (R (R Z7843 u54 54) u55 55) u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u74 Z605 74),Z5298,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1559 96),(R (R Z6935 u70 70) u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z7480 u54 54) u77 77) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3425⟩,⟨⟨Z989,(R Z6134 u71 71),Z989,Z989⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7031 u55 55) u70 70),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2626,(R Z7596 u61 61),Z2626,Z2626⟩,Z3645⟩,⟨⟨(R u32 Z1215 32),(R Z6650 u61 61),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2029 u71 71) u101 101),(R (R (R Z7153 u54 54) u71 71) u118 118),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7739,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3886⟩⟩,⟨⟨⟨Z308,Z5145,Z308,Z308⟩,⟨Z1412,(R Z6852 u55 55),Z1412,Z1412⟩,⟨Z2240,(R Z7396 u61 61),Z2240,Z2240⟩,(R Z3236 u55 55)⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5603,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1601 96),(R (R Z6955 u55 55) u70 70),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),Z7512,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3465⟩,⟨⟨Z1019,(R Z6308 u77 77),Z1019,Z1019⟩,⟨Z1830,(R (R Z7069 u71 71) u77 77),Z1830,Z1830⟩,⟨Z2671,Z7621,Z2671,Z2671⟩,Z3704⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z6726 u54 54) u70 70) u118 118),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),(R (R (R Z7169 u55 55) u61 61) u71 71),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2995,(R (R (R Z7762 u54 54) u61 61) u118 118),Z2995,Z2995⟩,Z4778⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5211,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u96 Z1456 96),(R (R Z6875 u54 54) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),(R Z7434 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5958 u71 71),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),(R Z6986 u70 70),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2475 112),Z7537,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3528⟩,⟨⟨Z1039,Z6410,Z1039,Z1039⟩,⟨Z1859,(R (R Z7094 u61 61) u71 71),Z1859,Z1859⟩,⟨Z2833,Z7694,Z2833,Z2833⟩,Z3823⟩,⟨⟨Z1316,Z6768,Z1316,Z1316⟩,⟨Z2142,(R Z7319 u61 61),Z2142,Z2142⟩,⟨Z3042,(R (R Z7788 u54 54) u118 118),Z3042,Z3042⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨Z152,Z5061,Z152,Z152⟩,⟨Z1369,Z6807,Z1369,Z1369⟩,⟨Z2198,(R (R Z7357 u54 54) u118 118),Z2198,Z2198⟩,⟨Z3099,Z7830,Z3099,Z3099⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5265,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1530 32),(R Z6919 u70 70),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2361 48),(R (R Z7460 u61 61) u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3357⟩,⟨⟨Z936,(R Z6074 u70 70),Z936,Z936⟩,⟨Z1749,(R (R (R Z7017 u54 54) u70 70) u118 118),Z1749,Z1749⟩,⟨(R u113 Z2558 113),Z7578,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3616⟩,⟨⟨(R u85 Z1175 85),(R Z6554 u55 55),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R (R Z7132 u54 54) u71 71) u118 118),(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R (R Z1974 u70 70) u101 101) u118 118)⟩,⟨(R u113 Z2927 113),(R (R Z7725 u54 54) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5110,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1400,Z6837,Z1400,Z1400⟩,⟨Z2228,(R (R Z7383 u54 54) u118 118),Z2228,Z2228⟩,⟨(R (R Z3180 u54 54) u61 61),(R (R (R Z7847 u54 54) u61 61) u118 118),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z622,Z5306,Z622,Z622⟩,⟨(R u32 Z1573 32),(R (R Z6940 u70 70) u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2403 48),(R (R Z7484 u55 55) u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3433⟩,⟨⟨Z995,(R (R (R Z6150 u54 54) u71 71) u118 118),Z995,Z995⟩,⟨Z1799,(R (R Z7035 u61 61) u70 70),Z1799,Z1799⟩,⟨Z2648,(R Z7601 u55 55),Z2648,Z2648⟩,Z3656⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z6676 u54 54) u55 55) u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),(R (R Z7157 u61 61) u71 71),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2973,(R Z7750 u55 55),Z2973,Z2973⟩,Z4739⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5160,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z6863,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),(R Z7402 u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3252⟩,⟨⟨Z737,Z5681,Z737,Z737⟩,⟨(R u96 Z1605 96),(R Z6960 u70 70),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),Z7522,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3495⟩,⟨⟨Z1024,(R Z6326 u77 77),Z1024,Z1024⟩,⟨Z1844,(R (R Z7076 u71 71) u77 77),Z1844,Z1844⟩,⟨Z2675,(R (R Z7625 u54 54) u118 118),Z2675,Z2675⟩,Z3756⟩,⟨⟨Z1284,(R (R Z6730 u61 61) u70 70),Z1284,Z1284⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7297 u77 77),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2999,Z7766,Z2999,Z2999⟩,Z4794⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5230,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1472,(R Z6879 u55 55),Z1472,Z1472⟩,⟨(R u37 Z2300 37),(R (R (R Z7439 u54 54) u77 77) u118 118),(R u37 Z2300 37),(R u37 Z2300 37)⟩,Z3317⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5986,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),(R Z6990 u70 70),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2479 112),(R Z7548 u55 55),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3542⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z6426,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1865,(R Z7100 u71 71),Z1865,Z1865⟩,⟨(R Z2837 u117 117),(R (R Z7700 u54 54) u118 118),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3831⟩,⟨⟨Z1337,(R Z6775 u55 55),Z1337,Z1337⟩,⟨(R Z2162 u10 10),Z7326,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3046,(R Z7792 u55 55),Z3046,Z3046⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨Z158,Z5065,Z158,Z158⟩,⟨Z1375,(R (R Z6813 u54 54) u118 118),Z1375,Z1375⟩,⟨Z2204,(R Z7361 u61 61),Z2204,Z2204⟩,⟨Z3104,(R (R Z7834 u54 54) u118 118),Z3104,Z3104⟩⟩,⟨⟨Z565,Z5271,Z565,Z565⟩,⟨(R u32 Z1535 32),(R Z6925 u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2375 112),(R Z7471 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3384⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z6082 u54 54) u70 70) u118 118),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z7022 u54 54) u70 70) u118 118),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2604 113),Z7585,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620⟩,⟨⟨(R u85 Z1187 85),(R (R Z6583 u54 54) u118 118),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1992 37),(R (R Z7136 u61 61) u71 71),(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R u113 Z2934 113),(R (R Z7729 u55 55) u61 61),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3877⟩⟩,⟨⟨⟨Z261,Z5132,Z261,Z261⟩,⟨Z1404,Z6842,Z1404,Z1404⟩,⟨Z2232,(R Z7387 u61 61),Z2232,Z2232⟩,⟨Z3191,(R (R Z7851 u55 55) u61 61),Z3191,Z3191⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5368,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),(R (R Z6944 u70 70) u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2407 48),(R (R Z7488 u61 61) u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3439⟩,⟨⟨Z1001,(R (R Z6166 u61 61) u71 71),Z1001,Z1001⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7058 u71 71),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2660,Z7612,Z2660,Z2660⟩,Z3665⟩,⟨⟨(R u96 Z1238 96),(R Z6715 u70 70),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),(R Z7161 u71 71),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,(R (R Z7754 u54 54) u118 118),Z2985,Z2985⟩,Z4751⟩⟩,⟨⟨⟨Z353,Z5183,Z353,Z353⟩,⟨(R u32 Z1432 32),Z6867,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),(R Z7409 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3258⟩,⟨⟨Z749,Z5733,Z749,Z749⟩,⟨Z1624,(R (R (R Z6966 u54 54) u70 70) u118 118),Z1624,Z1624⟩,⟨(R u48 Z2458 48),(R Z7527 u55 55),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3501⟩,⟨⟨Z1029,Z6350,Z1029,Z1029⟩,⟨Z1848,(R (R Z7080 u71 71) u77 77),Z1848,Z1848⟩,⟨Z2679,Z7630,Z2679,Z2679⟩,Z3761⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z6739 u71 71),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2130 u97 97),(R Z7305 u77 77),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7778 u55 55),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4854⟩⟩,⟨⟨⟨Z518,Z5249,Z518,Z518⟩,⟨(R u85 Z1497 85),(R Z6883 u61 61),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u37 Z2313 37),(R (R Z7443 u61 61) u77 77),(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3321⟩,⟨⟨Z897,Z6006,Z897,Z897⟩,⟨(R u96 Z1655 96),(R Z6995 u70 70),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),(R (R Z7552 u54 54) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3560⟩,⟨⟨Z1095,(R Z6446 u61 61),Z1095,Z1095⟩,⟨Z1869,(R Z7105 u71 71),Z1869,Z1869⟩,⟨(R Z2865 u55 55),Z7712,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3849⟩,⟨⟨(R u74 Z1341 74),(R (R Z6789 u55 55) u77 77),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2168,Z7330,Z2168,Z2168⟩,⟨Z3050,(R Z7796 u61 61),Z3050,Z3050⟩,Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4994,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u74 Z1349 74),Z6795,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2177 74),(R (R Z7348 u54 54) u118 118),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3075,(R (R (R Z7823 u54 54) u55 55) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5258,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u85 Z1507 85),(R (R Z6892 u70 70) u71 71),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z7452 u61 61) u77 77),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3328⟩,⟨⟨Z922,(R (R Z6030 u70 70) u71 71),Z922,Z922⟩,⟨Z1725,(R Z7002 u70 70),Z1725,Z1725⟩,⟨(R u113 Z2512 113),(R (R Z7559 u54 54) u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3569⟩,⟨⟨(R u85 Z1126 85),Z6510,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),(R (R (R Z7123 u54 54) u71 71) u118 118),(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨(R Z2887 u118 118),(R Z7717 u61 61),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3856⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5070,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1390,Z6829,Z1390,Z1390⟩,⟨Z2218,(R Z7369 u61 61),Z2218,Z2218⟩,⟨Z3147,(R (R Z7839 u55 55) u61 61),Z3147,Z3147⟩⟩,⟨⟨(R u74 Z594 74),Z5289,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1556 96),(R (R Z6931 u61 61) u70 70),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2386 112),(R Z7477 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3397⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z6126 u71 71),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1770,(R (R (R Z7028 u54 54) u70 70) u118 118),Z1770,Z1770⟩,⟨(R u113 Z2615 113),(R (R Z7592 u54 54) u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3641⟩,⟨⟨(R u32 Z1206 32),(R Z6638 u55 55),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2026 u71 71) u101 101),(R Z7143 u71 71),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z2946,(R (R Z7736 u54 54) u118 118),Z2946,Z2946⟩,Z3882⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5142,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1409,(R Z6847 u61 61),Z1409,Z1409⟩,⟨Z2237,(R Z7392 u55 55),Z2237,Z2237⟩,Z3211⟩,⟨⟨Z680,Z5459,Z680,Z680⟩,⟨(R u32 Z1582 32),(R Z6952 u70 70),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),(R Z7497 u55 55),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3452⟩,⟨⟨Z1016,(R Z6290 u61 61),Z1016,Z1016⟩,⟨Z1822,(R Z7065 u71 71),Z1822,Z1822⟩,⟨Z2668,(R (R Z7618 u54 54) u118 118),Z2668,Z2668⟩,Z3699⟩,⟨⟨(R u96 Z1247 96),(R Z6722 u70 70),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),(R (R (R (R Z7166 u54 54) u61 61) u71 71) u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2991,(R (R (R Z7759 u54 54) u55 55) u118 118),Z2991,Z2991⟩,Z4773⟩⟩,⟨⟨⟨Z398,Z5197,Z398,Z398⟩,⟨(R u96 Z1450 96),Z6872,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z7418 u54 54) u77 77) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z777,(R Z5883 u71 71),Z777,Z777⟩,⟨(R u96 Z1643 96),(R Z6982 u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2472 112),(R (R Z7534 u54 54) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3510⟩,⟨⟨Z1036,(R Z6385 u55 55),Z1036,Z1036⟩,⟨Z1854,(R Z7088 u71 71),Z1854,Z1854⟩,⟨Z2823,Z7691,Z2823,Z2823⟩,Z3794⟩,⟨⟨Z1311,(R Z6746 u71 71),Z1311,Z1311⟩,⟨Z2136,(R (R Z7315 u54 54) u118 118),Z2136,Z2136⟩,⟨Z3032,Z7785,Z3032,Z3032⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5058,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1355,(R Z6802 u55 55),Z1355,Z1355⟩,⟨Z2183,Z7353,Z2183,Z2183⟩,⟨Z3081,(R Z7827 u55 55),Z3081,Z3081⟩⟩,⟨⟨Z548,Z5262,Z548,Z548⟩,⟨(R u32 Z1521 32),(R (R Z6899 u70 70) u71 71),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2351 48),(R (R Z7457 u55 55) u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3339⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6050 u70 70),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7006 u70 70),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u113 Z2552 113),(R (R Z7563 u55 55) u61 61),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩,⟨⟨Z1165,Z6546,Z1165,Z1165⟩,⟨(R u37 Z1931 37),(R (R Z7127 u61 61) u71 71),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R Z2892 u118 118),(R Z7722 u61 61),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5083,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1397,(R (R Z6834 u54 54) u118 118),Z1397,Z1397⟩,⟨Z2225,Z7380,Z2225,Z2225⟩,⟨(R Z3156 u117 117),(R (R (R Z7844 u54 54) u55 55) u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u74 Z606 74),Z5303,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1560 96),(R (R Z6936 u70 70) u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z7481 u54 54) u77 77) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3427⟩,⟨⟨Z990,(R Z6135 u71 71),Z990,Z990⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7032 u55 55) u70 70),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2628,Z7598,Z2628,Z2628⟩,Z3647⟩,⟨⟨(R u32 Z1216 32),(R Z6669 u61 61),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2030,(R (R Z7154 u55 55) u71 71),Z2030,Z2030⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7740 u61 61),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4733⟩⟩,⟨⟨⟨Z309,Z5146,Z309,Z309⟩,⟨(R u32 Z1414 32),Z6853,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2241,(R Z7397 u61 61),Z2241,Z2241⟩,Z3248⟩,⟨⟨Z724,Z5627,Z724,Z724⟩,⟨(R u96 Z1602 96),(R Z6956 u70 70),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2432 112),Z7515,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3488⟩,⟨⟨Z1021,(R Z6310 u77 77),Z1021,Z1021⟩,⟨Z1834,(R (R Z7071 u71 71) u77 77),Z1834,Z1834⟩,⟨Z2672,(R Z7622 u61 61),Z2672,Z2672⟩,Z3706⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6727 u55 55) u70 70),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2083,(R Z7170 u71 71),Z2083,Z2083⟩,⟨Z2996,(R Z7763 u55 55),Z2996,Z2996⟩,Z4779⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5217,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1457 96),(R (R Z6876 u54 54) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),(R Z7435 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5970 u77 77),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),(R (R (R Z6987 u54 54) u70 70) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),(R Z7538 u61 61),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3534⟩,⟨⟨Z1040,Z6414,Z1040,Z1040⟩,⟨Z1860,(R Z7096 u71 71),Z1860,Z1860⟩,⟨(R Z2834 u117 117),Z7695,(R Z2834 u117 117),(R Z2834 u117 117)⟩,Z3827⟩,⟨⟨(R Z1333 u10 10),Z6769,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2144,Z7322,Z2144,Z2144⟩,⟨Z3043,(R (R Z7789 u54 54) u118 118),Z3043,Z3043⟩,Z4915⟩⟩⟩,⟨⟨⟨⟨Z154,Z5062,Z154,Z154⟩,⟨Z1371,Z6808,Z1371,Z1371⟩,⟨Z2200,(R Z7358 u55 55),Z2200,Z2200⟩,⟨Z3100,(R Z7831 u61 61),Z3100,Z3100⟩⟩,⟨⟨(R Z561 u73 73),Z5266,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1531 32),(R Z6921 u70 70),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2362 48),(R Z7468 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3359⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6076 u70 70),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1750,(R (R Z7018 u55 55) u70 70),Z1750,Z1750⟩,⟨(R Z2574 u118 118),Z7581,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3617⟩,⟨⟨(R u85 Z1178 85),Z6574,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R (R Z1975 u70 70) u101 101) u118 118),(R (R Z7133 u55 55) u71 71),(R (R (R Z1975 u70 70) u101 101) u118 118),(R (R (R Z1975 u70 70) u101 101) u118 118)⟩,⟨(R u113 Z2928 113),(R (R (R Z7726 u54 54) u61 61) u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3868⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5116,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1401,(R Z6838 u61 61),Z1401,Z1401⟩,⟨Z2229,(R Z7384 u55 55),Z2229,Z2229⟩,⟨(R (R Z3182 u54 54) u61 61),(R (R (R Z7848 u54 54) u61 61) u118 118),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z628,Z5309,Z628,Z628⟩,⟨(R u32 Z1574 32),(R (R (R (R Z6941 u54 54) u70 70) u77 77) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z7485 u55 55) u61 61) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3434⟩,⟨⟨Z996,(R (R Z6154 u55 55) u71 71),Z996,Z996⟩,⟨(R Z1812 u97 97),(R (R Z7036 u61 61) u70 70),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7602,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3660⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z6686 u54 54) u61 61) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),(R (R (R Z7158 u54 54) u71 71) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2978,Z7751,Z2978,Z2978⟩,Z4740⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5167,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),(R (R Z6864 u54 54) u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),(R Z7405 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3253⟩,⟨⟨Z738,Z5712,Z738,Z738⟩,⟨(R u96 Z1606 96),(R Z6961 u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),Z7524,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3496⟩,⟨⟨Z1025,(R (R (R Z6330 u54 54) u77 77) u118 118),Z1025,Z1025⟩,⟨Z1845,(R (R (R (R Z7077 u54 54) u71 71) u77 77) u118 118),Z1845,Z1845⟩,⟨Z2676,(R (R (R Z7626 u54 54) u61 61) u118 118),Z2676,Z2676⟩,Z3758⟩,⟨⟨Z1293,(R Z6734 u71 71),Z1293,Z1293⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7302 u54 54) u77 77) u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3006,(R Z7767 u61 61),Z3006,Z3006⟩,Z4816⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5236,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1478,(R (R Z6880 u55 55) u61 61),Z1478,Z1478⟩,⟨Z2302,(R (R Z7440 u55 55) u77 77),Z2302,Z2302⟩,Z3318⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5990,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),(R (R Z6991 u61 61) u70 70),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2480 112),Z7549,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3553⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z6427,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨Z1866,(R (R (R Z7102 u54 54) u71 71) u118 118),Z1866,Z1866⟩,⟨(R Z2839 u117 117),(R Z7701 u55 55),(R Z2839 u117 117),(R Z2839 u117 117)⟩,Z3832⟩,⟨⟨Z1338,Z6777,Z1338,Z1338⟩,⟨Z2164,(R (R Z7327 u54 54) u118 118),Z2164,Z2164⟩,⟨Z3047,(R (R Z7793 u55 55) u61 61),Z3047,Z3047⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨Z159,Z5066,Z159,Z159⟩,⟨Z1376,(R Z6814 u55 55),Z1376,Z1376⟩,⟨Z2205,Z7364,Z2205,Z2205⟩,⟨Z3132,(R (R Z7835 u54 54) u118 118),Z3132,Z3132⟩⟩,⟨⟨(R Z588 u10 10),Z5272,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1546 96),(R (R (R Z6927 u54 54) u70 70) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2376 112),(R (R Z7473 u61 61) u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3385⟩,⟨⟨Z967,(R Z6094 u70 70),Z967,Z967⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7023 u55 55) u70 70),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2605 113),Z7586,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3632⟩,⟨⟨(R u85 Z1189 85),(R Z6586 u55 55),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2002 u55 55),(R Z7139 u71 71),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2936 113),Z7730,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3878⟩⟩,⟨⟨⟨Z262,Z5133,Z262,Z262⟩,⟨Z1405,(R (R Z6843 u54 54) u118 118),Z1405,Z1405⟩,⟨Z2233,(R (R (R Z7388 u54 54) u55 55) u118 118),Z2233,Z2233⟩,⟨(R Z3206 u118 118),(R Z7852 u61 61),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5373,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),(R (R (R Z6945 u61 61) u70 70) u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),Z7491,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3443⟩,⟨⟨Z1003,Z6252,Z1003,Z1003⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7059 u71 71),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2664,(R (R Z7613 u54 54) u118 118),Z2664,Z2664⟩,Z3668⟩,⟨⟨(R u96 Z1241 96),(R Z6717 u70 70),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),(R (R Z7162 u61 61) u71 71),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2986,(R Z7755 u55 55),Z2986,Z2986⟩,Z4752⟩⟩,⟨⟨⟨Z354,Z5184,Z354,Z354⟩,⟨(R u96 Z1440 96),(R Z6868 u61 61),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),(R (R Z7410 u61 61) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3260⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5743,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u32 Z1628 32),(R (R Z6967 u55 55) u70 70),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2461 48),Z7528,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3503⟩,⟨⟨Z1030,Z6362,Z1030,Z1030⟩,⟨Z1850,(R (R (R Z7081 u61 61) u71 71) u77 77),Z1850,Z1850⟩,⟨Z2680,(R Z7631 u61 61),Z2680,Z2680⟩,Z3762⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z6741 u71 71),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7306 u61 61) u77 77),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7781 u61 61),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4860⟩⟩,⟨⟨⟨Z519,Z5250,Z519,Z519⟩,⟨Z1499,(R (R (R Z6886 u70 70) u71 71) u77 77),Z1499,Z1499⟩,⟨Z2327,(R Z7444 u77 77),Z2327,Z2327⟩,Z3323⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6014 u55 55),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),(R (R (R Z6996 u54 54) u70 70) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2485 112),Z7554,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3561⟩,⟨⟨Z1107,Z6497,Z1107,Z1107⟩,⟨Z1870,(R Z7118 u71 71),Z1870,Z1870⟩,⟨(R Z2866 u54 54),(R (R Z7713 u54 54) u118 118),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3850⟩,⟨⟨Z1342,(R Z6790 u77 77),Z1342,Z1342⟩,⟨(R u74 Z2169 74),Z7343,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3051,(R (R Z7818 u54 54) u118 118),Z3051,Z3051⟩,Z4940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5007,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u74 Z1350 74),Z6796,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2178 74),(R Z7349 u55 55),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3077,(R (R Z7824 u54 54) u118 118),Z3077,Z3077⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5259,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u85 Z1510 85),(R (R Z6895 u70 70) u71 71),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z7454 u77 77),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3333⟩,⟨⟨Z924,(R (R Z6042 u70 70) u77 77),Z924,Z924⟩,⟨Z1727,(R Z7003 u70 70),Z1727,Z1727⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R (R Z7560 u54 54) u61 61) u118 118),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3591⟩,⟨⟨(R (R Z1147 u70 70) u118 118),(R (R Z6514 u54 54) u118 118),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z1924,(R (R Z7124 u55 55) u71 71),Z1924,Z1924⟩,⟨(R Z2888 u118 118),(R (R Z7718 u54 54) u118 118),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z3857⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5071,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1394,Z6830,Z1394,Z1394⟩,⟨Z2219,Z7377,Z2219,Z2219⟩,⟨(R Z3152 u117 117),(R Z7841 u61 61),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u74 Z595 74),Z5291,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1557 96),(R (R Z6932 u70 70) u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2387 112),(R (R Z7478 u61 61) u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3399⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6128 u71 71),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R (R Z7029 u54 54) u70 70) u118 118),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2616 113),(R Z7593 u55 55),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642⟩,⟨⟨(R u32 Z1209 32),Z6642,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2027 u71 71) u101 101),(R (R Z7144 u61 61) u71 71),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2958,(R Z7737 u55 55),Z2958,Z2958⟩,Z3884⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5143,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1410,Z6850,Z1410,Z1410⟩,⟨Z2238,(R Z7393 u55 55),Z2238,Z2238⟩,(R (R Z3233 u55 55) u61 61)⟩,⟨⟨(R Z697 u10 10),Z5537,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1599 96),(R Z6953 u70 70),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),Z7498,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3456⟩,⟨⟨Z1017,(R Z6294 u77 77),Z1017,Z1017⟩,⟨Z1824,(R Z7066 u71 71),Z1824,Z1824⟩,⟨Z2669,(R Z7619 u55 55),Z2669,Z2669⟩,Z3701⟩,⟨⟨Z1254,(R Z6724 u70 70),Z1254,Z1254⟩,⟨(R u112 Z2073 112),(R (R Z7167 u55 55) u71 71),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2992,(R (R Z7760 u54 54) u118 118),Z2992,Z2992⟩,Z4774⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z5202,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R u96 Z1451 96),(R Z6873 u61 61),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),(R (R Z7419 u55 55) u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5951 u61 61),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),(R Z6983 u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2473 112),(R Z7535 u55 55),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3512⟩,⟨⟨Z1037,(R Z6398 u61 61),Z1037,Z1037⟩,⟨Z1856,(R (R (R Z7090 u54 54) u71 71) u118 118),Z1856,Z1856⟩,⟨Z2830,(R (R Z7692 u54 54) u118 118),Z2830,Z2830⟩,Z3799⟩,⟨⟨Z1312,(R (R Z6747 u61 61) u71 71),Z1312,Z1312⟩,⟨Z2138,(R Z7316 u55 55),Z2138,Z2138⟩,⟨Z3035,(R Z7786 u61 61),Z3035,Z3035⟩,Z4905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5059,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1360,Z6804,Z1360,Z1360⟩,⟨Z2189,Z7355,Z2189,Z2189⟩,⟨Z3086,(R Z7828 u55 55),Z3086,Z3086⟩⟩,⟨⟨Z557,Z5263,Z557,Z557⟩,⟨(R u32 Z1522 32),(R (R (R Z6900 u61 61) u70 70) u71 71),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2352 48),(R Z7458 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3351⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6058 u70 70),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7007 u70 70),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2556 113),(R Z7565 u61 61),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3614⟩,⟨⟨(R (R Z1172 u21 21) u55 55),(R (R Z6550 u54 54) u118 118),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R Z1971 u101 101) u118 118),(R Z7130 u71 71),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R u113 Z2921 113),(R (R (R Z7723 u54 54) u55 55) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5097,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1398,(R Z6835 u55 55),Z1398,Z1398⟩,⟨Z2226,Z7381,Z2226,Z2226⟩,⟨(R Z3157 u117 117),(R (R (R (R Z7845 u54 54) u55 55) u61 61) u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z616,Z5304,Z616,Z616⟩,⟨(R u96 Z1561 96),(R (R Z6937 u70 70) u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2399,(R (R (R (R Z7482 u54 54) u61 61) u77 77) u118 118),Z2399,Z2399⟩,Z3428⟩,⟨⟨Z992,(R Z6142 u71 71),Z992,Z992⟩,⟨Z1796,(R (R (R Z7033 u55 55) u61 61) u70 70),Z1796,Z1796⟩,⟨Z2645,Z7599,Z2645,Z2645⟩,Z3649⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z6673 u54 54) u55 55) u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),(R Z7155 u71 71),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7748,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4734⟩⟩,⟨⟨⟨Z310,Z5147,Z310,Z310⟩,⟨(R u32 Z1419 32),Z6854,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),(R Z7398 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3250⟩,⟨⟨Z735,Z5658,Z735,Z735⟩,⟨(R u96 Z1603 96),(R Z6957 u70 70),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),(R (R Z7517 u54 54) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3489⟩,⟨⟨Z1022,(R Z6314 u77 77),Z1022,Z1022⟩,⟨Z1837,(R (R Z7072 u71 71) u77 77),Z1837,Z1837⟩,⟨Z2673,(R (R (R Z7623 u54 54) u55 55) u118 118),Z2673,Z2673⟩,Z3708⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6728 u70 70),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2084,(R (R Z7171 u61 61) u71 71),Z2084,Z2084⟩,⟨Z2997,(R Z7764 u55 55),Z2997,Z2997⟩,Z4783⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5224,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1458 96),(R (R (R Z6877 u54 54) u61 61) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),(R Z7437 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5974,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),(R (R Z6988 u55 55) u70 70),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),Z7546,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3536⟩,⟨⟨Z1041,Z6422,Z1041,Z1041⟩,⟨Z1863,(R Z7097 u71 71),Z1863,Z1863⟩,⟨(R Z2835 u117 117),(R Z7696 u61 61),(R Z2835 u117 117),(R Z2835 u117 117)⟩,Z3829⟩,⟨⟨Z1335,Z6770,Z1335,Z1335⟩,⟨Z2153,Z7323,Z2153,Z2153⟩,⟨Z3044,(R (R (R Z7790 u54 54) u61 61) u118 118),Z3044,Z3044⟩,Z4916⟩⟩⟩,⟨⟨⟨⟨Z156,Z5063,Z156,Z156⟩,⟨Z1373,Z6809,Z1373,Z1373⟩,⟨Z2201,Z7359,Z2201,Z2201⟩,⟨Z3101,(R Z7832 u61 61),Z3101,Z3101⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5267,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1532 32),(R Z6922 u70 70),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2363 48),(R (R (R Z7469 u54 54) u77 77) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3372⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6078 u70 70),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1752,(R Z7019 u70 70),Z1752,Z1752⟩,⟨(R u113 Z2602 113),(R (R Z7583 u54 54) u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3618⟩,⟨⟨Z1181,Z6578,Z1181,Z1181⟩,⟨Z1977,(R Z7134 u71 71),Z1977,Z1977⟩,⟨(R u113 Z2930 113),(R Z7727 u55 55),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3874⟩⟩,⟨⟨⟨Z258,Z5122,Z258,Z258⟩,⟨Z1402,Z6839,Z1402,Z1402⟩,⟨Z2230,Z7385,Z2230,Z2230⟩,⟨(R Z3184 u54 54),(R Z7849 u55 55),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z634,Z5342,Z634,Z634⟩,⟨(R u32 Z1575 32),(R (R (R Z6942 u55 55) u70 70) u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2405 48),(R Z7486 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3436⟩,⟨⟨Z998,(R Z6162 u71 71),Z998,Z998⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7055 u71 71),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7603,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3661⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z6688 u54 54) u61 61) u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),(R (R Z7159 u55 55) u71 71),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2983,Z7752,Z2983,Z2983⟩,Z4745⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5173,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),(R Z6865 u55 55),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),(R (R (R Z7406 u54 54) u77 77) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3254⟩,⟨⟨Z739,Z5720,Z739,Z739⟩,⟨(R u96 Z1607 96),(R Z6964 u70 70),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2437 112),Z7525,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3498⟩,⟨⟨Z1027,(R (R Z6334 u55 55) u77 77),Z1027,Z1027⟩,⟨Z1846,(R (R (R Z7078 u55 55) u71 71) u77 77),Z1846,Z1846⟩,⟨Z2677,(R Z7627 u55 55),Z2677,Z2677⟩,Z3759⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z6737 u71 71),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7303 u55 55) u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3009,(R Z7768 u61 61),Z3009,Z3009⟩,Z4843⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),Z5242,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R (R Z1488 u21 21) u61 61),Z6881,(R (R Z1488 u21 21) u61 61),(R (R Z1488 u21 21) u61 61)⟩,⟨(R u37 Z2306 37),(R Z7441 u77 77),(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3319⟩,⟨⟨Z883,Z5994,Z883,Z883⟩,⟨(R u96 Z1653 96),(R Z6992 u70 70),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2481 112),Z7550,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3555⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),(R (R Z6430 u54 54) u118 118),(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1867,(R (R Z7103 u55 55) u71 71),Z1867,Z1867⟩,⟨Z2840,Z7703,Z2840,Z2840⟩,Z3842⟩,⟨⟨(R u74 Z1339 74),(R Z6782 u77 77),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u74 Z2166 74),(R Z7328 u55 55),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3048,Z7794,Z3048,Z3048⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨Z160,Z5067,Z160,Z160⟩,⟨Z1380,Z6815,Z1380,Z1380⟩,⟨Z2207,(R (R Z7365 u54 54) u118 118),Z2207,Z2207⟩,⟨Z3141,(R (R (R Z7836 u54 54) u61 61) u118 118),Z3141,Z3141⟩⟩,⟨⟨Z590,Z5280,Z590,Z590⟩,⟨(R u96 Z1547 96),(R (R Z6928 u55 55) u70 70),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z7474 u54 54) u77 77) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3388⟩,⟨⟨Z980,(R (R Z6110 u71 71) u77 77),Z980,Z980⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7025 u70 70),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2612 113),Z7588,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633⟩,⟨⟨Z1192,Z6594,Z1192,Z1192⟩,⟨Z2009,(R (R (R Z7140 u54 54) u71 71) u118 118),Z2009,Z2009⟩,⟨(R u113 Z2937 113),(R Z7731 u61 61),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3879⟩⟩,⟨⟨⟨Z263,Z5138,Z263,Z263⟩,⟨Z1406,(R Z6844 u55 55),Z1406,Z1406⟩,⟨Z2234,(R (R Z7389 u54 54) u118 118),Z2234,Z2234⟩,Z3207⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5382,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),(R Z6946 u70 70),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2409 48),Z7492,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3445⟩,⟨⟨Z1005,(R (R Z6274 u54 54) u118 118),Z1005,Z1005⟩,⟨Z1818,(R Z7062 u71 71),Z1818,Z1818⟩,⟨Z2665,(R Z7614 u55 55),Z2665,Z2665⟩,Z3670⟩,⟨⟨(R u96 Z1242 96),(R Z6718 u70 70),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),(R (R (R (R Z7163 u54 54) u55 55) u71 71) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2988,Z7756,Z2988,Z2988⟩,Z4757⟩⟩,⟨⟨⟨Z377,Z5185,Z377,Z377⟩,⟨(R u96 Z1444 96),(R (R Z6869 u54 54) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),(R Z7413 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3261⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5744,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1629 32),(R Z6968 u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2466 48),Z7529,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3505⟩,⟨⟨Z1031,Z6366,Z1031,Z1031⟩,⟨Z1851,(R Z7082 u71 71),Z1851,Z1851⟩,⟨Z2818,(R Z7632 u61 61),Z2818,Z2818⟩,Z3763⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z6742 u71 71),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7310,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3026,(R (R Z7782 u54 54) u118 118),Z3026,Z3026⟩,Z4862⟩⟩,⟨⟨⟨Z522,Z5252,Z522,Z522⟩,⟨(R u85 Z1501 85),(R (R Z6887 u70 70) u71 71),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2333,(R (R (R Z7448 u54 54) u77 77) u118 118),Z2333,Z2333⟩,Z3325⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6018,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),(R (R Z6997 u55 55) u70 70),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2487 112),Z7555,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3563⟩,⟨⟨Z1112,Z6498,Z1112,Z1112⟩,⟨(R u53 (R u37 Z1874 37) 53),(R Z7119 u71 71),(R u53 (R u37 Z1874 37) 53),(R u53 (R u37 Z1874 37) 53)⟩,⟨Z2872,(R Z7714 u55 55),Z2872,Z2872⟩,Z3852⟩,⟨⟨(R u74 Z1343 74),(R Z6791 u77 77),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2170,Z7344,Z2170,Z2170⟩,⟨Z3052,(R Z7819 u55 55),Z3052,Z3052⟩,Z4941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z5030,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u74 Z1352 74),Z6799,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2180 74),Z7350,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3078,(R (R Z7825 u54 54) u118 118),Z3078,Z3078⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5260,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1515 u77 77),(R (R (R (R Z6896 u54 54) u70 70) u71 71) u118 118),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z7455 u77 77),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3335⟩,⟨⟨Z927,(R Z6046 u70 70),Z927,Z927⟩,⟨Z1730,(R (R (R Z7004 u54 54) u70 70) u118 118),Z1730,Z1730⟩,⟨(R u113 Z2550 113),(R Z7561 u55 55),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3594⟩,⟨⟨Z1148,Z6528,Z1148,Z1148⟩,⟨(R u37 Z1925 37),(R Z7125 u71 71),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R Z2890 u118 118),(R Z7719 u55 55),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3858⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5072,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1395,Z6832,Z1395,Z1395⟩,⟨Z2223,(R (R Z7378 u54 54) u118 118),Z2223,Z2223⟩,⟨(R Z3153 u117 117),(R Z7842 u61 61),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z600,Z5293,Z600,Z600⟩,⟨(R u96 Z1558 96),(R (R Z6933 u70 70) u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2388 112),(R (R (R (R Z7479 u54 54) u55 55) u77 77) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3424⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z6130 u71 71),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R (R Z7030 u54 54) u61 61) u70 70) u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2617 113),Z7595,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3644⟩,⟨⟨(R u32 Z1210 32),Z6646,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2028 u71 71),(R Z7152 u71 71),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2962,Z7738,Z2962,Z2962⟩,Z3885⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5144,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1411,(R (R Z6851 u54 54) u118 118),Z1411,Z1411⟩,⟨Z2239,(R (R Z7394 u55 55) u61 61),Z2239,Z2239⟩,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨(R u74 Z716 74),Z5543,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1600 96),(R (R (R Z6954 u54 54) u70 70) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),(R Z7500 u61 61),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3460⟩,⟨⟨Z1018,(R Z6298 u77 77),Z1018,Z1018⟩,⟨Z1828,(R (R Z7067 u61 61) u71 71),Z1828,Z1828⟩,⟨Z2670,Z7620,Z2670,Z2670⟩,Z3703⟩,⟨⟨Z1255,(R Z6725 u70 70),Z1255,Z1255⟩,⟨(R u112 Z2074 112),(R (R Z7168 u55 55) u71 71),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2993,(R (R Z7761 u54 54) u118 118),Z2993,Z2993⟩,Z4775⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z5203,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u96 Z1452 96),(R (R (R Z6874 u54 54) u55 55) u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),(R Z7421 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5954 u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),(R Z6985 u70 70),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2474 112),Z7536,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3514⟩,⟨⟨Z1038,(R Z6399 u61 61),Z1038,Z1038⟩,⟨Z1857,(R (R Z7091 u55 55) u71 71),Z1857,Z1857⟩,⟨Z2831,(R Z7693 u55 55),Z2831,Z2831⟩,Z3800⟩,⟨⟨Z1314,Z6766,Z1314,Z1314⟩,⟨Z2141,Z7317,Z2141,Z2141⟩,⟨Z3038,(R (R (R Z7787 u54 54) u55 55) u118 118),Z3038,Z3038⟩,Z4909⟩⟩⟩,⟨⟨⟨⟨Z141,Z5060,Z141,Z141⟩,⟨Z1362,(R Z6805 u61 61),Z1362,Z1362⟩,⟨Z2191,Z7356,Z2191,Z2191⟩,⟨Z3087,(R (R Z7829 u55 55) u61 61),Z3087,Z3087⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5264,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1523 32),(R Z6918 u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2359 48),(R Z7459 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3352⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6066 u70 70),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7008 u61 61) u70 70),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2557 113),(R Z7566 u61 61),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3615⟩,⟨⟨(R Z1173 u55 55),(R (R Z6551 u54 54) u118 118),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R (R Z1973 u70 70) u101 101) u118 118),(R Z7131 u71 71),(R (R (R Z1973 u70 70) u101 101) u118 118),(R (R (R Z1973 u70 70) u101 101) u118 118)⟩,⟨(R u113 Z2924 113),(R (R Z7724 u54 54) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5104,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1399,Z6836,Z1399,Z1399⟩,⟨Z2227,(R Z7382 u61 61),Z2227,Z2227⟩,⟨Z3158,(R (R Z7846 u54 54) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z621,Z5305,Z621,Z621⟩,⟨Z1572,(R (R Z6939 u70 70) u77 77),Z1572,Z1572⟩,⟨(R u48 Z2402 48),(R (R Z7483 u55 55) u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3430⟩,⟨⟨Z993,(R Z6146 u71 71),Z993,Z993⟩,⟨Z1797,(R Z7034 u70 70),Z1797,Z1797⟩,⟨Z2646,(R (R Z7600 u54 54) u118 118),Z2646,Z2646⟩,Z3651⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z6675 u54 54) u55 55) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),(R Z7156 u71 71),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7749 u54 54) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4735⟩⟩,⟨⟨⟨Z320,Z5152,Z320,Z320⟩,⟨(R u32 Z1424 32),(R Z6855 u61 61),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2249 48),(R Z7401 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3251⟩,⟨⟨Z736,Z5674,Z736,Z736⟩,⟨(R u96 Z1604 96),(R (R Z6958 u61 61) u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),(R Z7521 u61 61),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3493⟩,⟨⟨Z1023,(R Z6322 u77 77),Z1023,Z1023⟩,⟨Z1843,(R (R Z7075 u71 71) u77 77),Z1843,Z1843⟩,⟨Z2674,(R (R Z7624 u54 54) u118 118),Z2674,Z2674⟩,Z3715⟩,⟨⟨Z1281,(R Z6729 u70 70),Z1281,Z1281⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7172 u61 61) u71 71),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2998,(R (R Z7765 u55 55) u61 61),Z2998,Z2998⟩,Z4788⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5225,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1466,(R Z6878 u55 55),Z1466,Z1466⟩,⟨Z2295,(R Z7438 u77 77),Z2295,Z2295⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5978,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),(R Z6989 u70 70),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2478 112),(R (R Z7547 u54 54) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3540⟩,⟨⟨(R u85 Z1070 85),Z6425,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1864,(R Z7098 u71 71),Z1864,Z1864⟩,⟨(R Z2836 u117 117),Z7699,(R Z2836 u117 117),(R Z2836 u117 117)⟩,Z3830⟩,⟨⟨(R u74 Z1336 74),(R (R Z6774 u54 54) u118 118),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2159 u10 10),Z7325,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3045,(R Z7791 u55 55),Z3045,Z3045⟩,Z4921⟩⟩⟩,⟨⟨⟨⟨Z157,Z5064,Z157,Z157⟩,⟨Z1374,Z6811,Z1374,Z1374⟩,⟨Z2203,Z7360,Z2203,Z2203⟩,⟨Z3103,(R (R (R Z7833 u54 54) u55 55) u118 118),Z3103,Z3103⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5269,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),(R Z6923 u70 70),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2364 48),(R (R Z7470 u55 55) u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3375⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z6081 u54 54) u70 70) u118 118),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1759 u97 97),(R (R Z7021 u61 61) u70 70),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2603 113),(R Z7584 u55 55),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3619⟩,⟨⟨(R u85 Z1185 85),(R (R Z6582 u54 54) u118 118),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u37 Z1990 37),(R Z7135 u71 71),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u113 Z2933 113),(R Z7728 u55 55),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3875⟩⟩,⟨⟨⟨Z260,Z5127,Z260,Z260⟩,⟨Z1403,Z6841,Z1403,Z1403⟩,⟨Z2231,Z7386,Z2231,Z2231⟩,⟨Z3190,(R (R Z7850 u55 55) u61 61),Z3190,Z3190⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5357,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),(R (R Z6943 u70 70) u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2406 48),(R (R Z7487 u61 61) u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3437⟩,⟨⟨Z999,(R Z6163 u71 71),Z999,Z999⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7057 u71 71),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7604 u61 61),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3663⟩,⟨⟨(R u96 Z1236 96),(R (R Z6713 u70 70) u71 71),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),(R Z7160 u71 71),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,(R Z7753 u61 61),Z2984,Z2984⟩,Z4746⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5178,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1431 32),Z6866,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),(R (R Z7407 u55 55) u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3255⟩,⟨⟨Z740,Z5727,Z740,Z740⟩,⟨(R u96 Z1608 96),(R Z6965 u70 70),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2457 48),(R (R Z7526 u54 54) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3500⟩,⟨⟨Z1028,(R (R Z6346 u61 61) u77 77),Z1028,Z1028⟩,⟨Z1847,(R (R Z7079 u71 71) u77 77),Z1847,Z1847⟩,⟨Z2678,(R Z7628 u55 55),Z2678,Z2678⟩,Z3760⟩,⟨⟨(R Z1302 u81 81),(R Z6738 u71 71),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2110,(R Z7304 u77 77),Z2110,Z2110⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7777 u54 54) u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4850⟩⟩,⟨⟨⟨Z512,Z5247,Z512,Z512⟩,⟨(R (R Z1490 u21 21) u61 61),(R Z6882 u61 61),(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨(R u37 Z2310 37),(R Z7442 u77 77),(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3320⟩,⟨⟨Z894,Z6002,Z894,Z894⟩,⟨(R u96 Z1654 96),(R Z6994 u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),(R Z7551 u61 61),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3559⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z6432 u54 54) u118 118),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1868,(R Z7104 u71 71),Z1868,Z1868⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7704 u61 61),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3848⟩,⟨⟨Z1340,(R (R (R Z6788 u54 54) u77 77) u118 118),Z1340,Z1340⟩,⟨Z2167,Z7329,Z2167,Z2167⟩,⟨Z3049,(R Z7795 u61 61),Z3049,Z3049⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨Z161,Z5068,Z161,Z161⟩,⟨Z1388,Z6816,Z1388,Z1388⟩,⟨Z2209,(R Z7366 u55 55),Z2209,Z2209⟩,⟨Z3143,(R Z7837 u55 55),Z3143,Z3143⟩⟩,⟨⟨(R Z591 u10 10),Z5286,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1548 96),(R Z6929 u70 70),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2378 112),(R (R Z7475 u55 55) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3394⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6114 u71 71),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7026 u61 61) u70 70),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2613 113),Z7590,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3637⟩,⟨⟨(R Z1199 u71 71),Z6630,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2020,(R (R Z7141 u55 55) u71 71),Z2020,Z2020⟩,⟨(R u113 Z2939 113),(R Z7732 u61 61),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3880⟩⟩,⟨⟨⟨Z265,Z5140,Z265,Z265⟩,⟨Z1407,Z6845,Z1407,Z1407⟩,⟨Z2235,(R (R Z7390 u54 54) u118 118),Z2235,Z2235⟩,(R Z3208 u118 118)⟩,⟨⟨Z671,Z5384,Z671,Z671⟩,⟨(R u32 Z1580 32),(R Z6948 u70 70),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2410 48),Z7494,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3446⟩,⟨⟨Z1008,(R Z6278 u55 55),Z1008,Z1008⟩,⟨Z1820,(R (R (R Z7063 u54 54) u71 71) u118 118),Z1820,Z1820⟩,⟨Z2666,Z7615,Z2666,Z2666⟩,Z3680⟩,⟨⟨(R u96 Z1244 96),(R Z6720 u70 70),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),(R (R (R Z7164 u54 54) u71 71) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2989,Z7757,Z2989,Z2989⟩,Z4763⟩⟩,⟨⟨⟨Z378,Z5186,Z378,Z378⟩,⟨(R u96 Z1445 96),(R Z6870 u55 55),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),(R Z7414 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3262⟩,⟨⟨(R Z773 u77 77),Z5745,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1632 32),(R Z6969 u70 70),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2467 48),(R Z7530 u61 61),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3506⟩,⟨⟨Z1034,Z6374,Z1034,Z1034⟩,⟨Z1852,(R Z7085 u71 71),Z1852,Z1852⟩,⟨Z2821,Z7688,Z2821,Z2821⟩,Z3764⟩,⟨⟨Z1307,(R (R (R Z6743 u54 54) u71 71) u118 118),Z1307,Z1307⟩,⟨(R (R Z2134 u73 73) u97 97),Z7313,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3028,(R Z7783 u55 55),Z3028,Z3028⟩,Z4879⟩⟩,⟨⟨⟨Z531,Z5253,Z531,Z531⟩,⟨(R u85 Z1503 85),(R (R Z6890 u70 70) u71 71),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z7449 u55 55) u77 77),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3326⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6022,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1712,(R Z6999 u70 70),Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R (R (R Z7557 u54 54) u55 55) u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3564⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z6499,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u53 (R u37 Z1879 37) 53),(R Z7121 u71 71),(R u53 (R u37 Z1879 37) 53),(R u53 (R u37 Z1879 37) 53)⟩,⟨Z2873,Z7715,Z2873,Z2873⟩,Z3854⟩,⟨⟨(R u74 Z1347 74),(R (R Z6792 u61 61) u77 77),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2171 74),Z7346,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3054,Z7821,Z3054,Z3054⟩,Z4946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30440 ok30440)
