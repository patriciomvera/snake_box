import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s32731 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7895891089861657165840) (lf 1106053) (lf 1106053)) (node (lf 11879653543) (lf 8855419053356566134862) (lf 11879653543) (lf 11879653543)) (node (lf 181424653697099) (lf 9076707886164538376200) (lf 181424653697099) (lf 181424653697099)) (node (lf 131957100478636) (lf 7748542331546732412970) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 112710479093899) (lf 7822230218754297856024) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015105872015) (lf 1157536164304470028) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 891790796242714638) (lf 14027448525) (lf 14027448525)) (lf 136905641107641)) (node (node (lf 188437) (lf 9371756724247253647390) (lf 188437) (lf 188437)) (node (lf 16711622837) (lf 111061479538710) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951430) (lf 747687700647411732) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3440925)) (node (node (lf 990895282853224602) (lf 8043708253324154880046) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548465) (lf 1157560357452955718) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 891820483057057814) (lf 14967038159) (lf 14967038159)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 9371702673355143708688) (lf 13355786375) (lf 13355786375)) (node (lf 163831125229611) (lf 9298239996915272777818) (lf 163831125229611) (lf 163831125229611)) (node (lf 42336231399437) (lf 882782497342128140) (lf 42336231399437) (lf 42336231399437)) (node (lf 958579) (lf 7748542346939895201862) (lf 958579) (lf 958579))) (node (node (lf 7527046286980775231620) (lf 6346391615862070296604) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 891801246435426318) (lf 11879702701) (lf 11879702701)) (node (lf 7718264915) (lf 6125012664882062114830) (lf 7718264915) (lf 7718264915)) (lf 16980549853)) (node (node (lf 30238650343447) (lf 8043708244528061857822) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 1157540563290570778) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 909820588183601172) (lf 14564270233) (lf 14564270233)) (lf 3506473)) (node (node (lf 270367) (lf 7822338320538517733428) (lf 270367) (lf 270367)) (node (lf 178125984563269) (lf 639585915219591176) (lf 178125984563269) (lf 178125984563269)) (node (lf 1826977) (lf 6272631660065350516762) (lf 1826977) (lf 1826977)) (lf 3309935))) (node (node (node (lf 92919001325701) (lf 7896107262643771342864) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538124849165) (lf 141296371154952) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758931085) (lf 6125012663782550487052) (lf 13758931085) (lf 13758931085)) (lf 138555110105268)) (node (node (lf 113810124972175) (lf 7379481341585722294300) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716799950966136852) (lf 91270269943828) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 134704738771155) (lf 9076563774274997141518) (lf 134704738771155) (lf 134704738771155)) (lf 2105597)) (node (node (lf 1269787) (lf 9371765736944066543656) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 882796797234806822) (lf 16980091037) (lf 16980091037)) (node (lf 999920078253801626) (lf 1098993765584617492) (lf 999920078253801626) (lf 999920078253801626)) (lf 3473729)) (node (node (lf 99517413499013) (lf 9371864826031473524794) (lf 99517413499013) (lf 99517413499013)) (node (lf 179226167328839) (lf 945830694041583624) (lf 179226167328839) (lf 179226167328839)) (node (lf 2023655) (lf 9076563780872066908186) (lf 2023655) (lf 2023655)) (lf 3408249))) (node (node (node (lf 10403045515) (lf 7379400274593406222360) (lf 10403045515) (lf 10403045515)) (node (lf 11611185293) (lf 141296639574028) (lf 11611185293) (lf 11611185293)) (node (lf 122609439662223) (lf 7453367388276404027404) (lf 122609439662223) (lf 122609439662223)) (lf 140204310192311)) (node (node (lf 9346855575561) (lf 9298140883638609985564) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819292327) (lf 135247849332756) (lf 12819292327) (lf 12819292327)) (node (lf 65427317907527) (lf 93461307113492) (lf 65427317907527) (lf 65427317907527)) (lf 3293449)) (node (node (lf 837756402579759242) (lf 9371756733043346669614) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819226783) (lf 1157540564364312618) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 909817289648668694) (lf 16980353237) (lf 16980353237)) (lf 3424585)) (node (node (lf 127005875298439) (lf 8855365006862502707272) (lf 127005875298439) (lf 127005875298439)) (node (lf 119310502125765) (lf 7748326140072920563720) (lf 119310502125765) (lf 119310502125765)) (node (lf 131956832010408) (lf 7453250307880231714852) (lf 131956832010408) (lf 131956832010408)) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 6420169578360718196752) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 9298239990318203011150) (lf 97318121808009) (lf 97318121808009)) (node (lf 113813212455051) (lf 639588114242846732) (lf 113813212455051) (lf 113813212455051)) (node (lf 8523751471) (lf 9076743933653255077930) (lf 8523751471) (lf 8523751471))) (node (node (lf 112709673787525) (lf 7379535382582227583000) (lf 112709673787525) (lf 112709673787525)) (node (lf 855780697969082510) (lf 88520215658510) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14027432137) (lf 1107963581577723918) (lf 14027432137) (lf 14027432137)) (lf 8523849787)) (node (node (lf 679959) (lf 8043600158137004769310) (lf 679959) (lf 679959)) (node (lf 4094124075) (lf 134151224066070) (lf 4094124075) (lf 4094124075)) (node (lf 5973385241) (lf 909817289648668692) (lf 5973385241) (lf 5973385241)) (lf 3178789)) (node (node (lf 17044242358287) (lf 8855401021365870575662) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515681) (lf 1157560357721391178) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 1107993268392067094) (lf 14966972575) (lf 14966972575)) (lf 3514795))) (node (node (node (lf 891803995215036551) (lf 8043555114444149587984) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 102816082649227) (lf 9372063014101892137072) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912724082885) (lf 1098955282677137420) (lf 114912724082885) (lf 114912724082885)) (node (lf 942163) (lf 9076897071433748742214) (lf 942163) (lf 942163))) (node (node (lf 43432789811215) (lf 7526983236581629083676) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686313) (lf 945844441963970574) (lf 11879686313) (lf 11879686313)) (node (lf 117661972979906) (lf 7748326143371455447054) (lf 117661972979906) (lf 117661972979906)) (lf 1040503)) (node (node (lf 5838725143) (lf 9371900839435329765406) (lf 5838725143) (lf 5838725143)) (node (lf 4094009373) (lf 765702107411333156) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 891820483057057812) (lf 50033349713947) (lf 50033349713947)) (lf 3244331)) (node (node (lf 1319071) (lf 9372080995515052818484) (lf 1319071) (lf 1319071)) (node (lf 117111478853765) (lf 7231763262812585050120) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810593) (lf 9002749782979330211866) (lf 1810593) (lf 1810593)) (lf 3441009))) (node (node (node (lf 110512261177481) (lf 9371846788543219826704) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390292621) (lf 765686712101060616) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 7748326142271943819276) (lf 5436465227) (lf 5436465227)) (lf 2023543)) (node (node (lf 113811198697611) (lf 7379517370382741323804) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685058213) (lf 141298653020180) (lf 12685058213) (lf 12685058213)) (node (lf 134704738771141) (lf 9076680867865308987406) (lf 134704738771141) (lf 134704738771141)) (lf 3219847)) (node (node (lf 6107144219) (lf 7600842279266732589100) (lf 6107144219) (lf 6107144219)) (node (lf 4228309039) (lf 909818394999078950) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 747682203089190934) (lf 8389369947) (lf 8389369947)) (lf 3178821)) (node (node (lf 98967590576260) (lf 9371873833230728282170) (lf 98967590576260) (lf 98967590576260)) (node (lf 118211393151111) (lf 738665108095549448) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 9002893898167406329882) (lf 16577781927) (lf 16577781927)) (lf 3506553))) (node (node (node (lf 13624369291) (lf 6715326495137909162008) (lf 13624369291) (lf 13624369291)) (node (lf 3288719399) (lf 1157509776025010188) (lf 3288719399) (lf 3288719399)) (node (lf 999913480378728590) (lf 9002902897670079692812) (lf 999913480378728590) (lf 999913480378728590)) (lf 1117028512710705334)) (node (node (lf 82209907429036952849072140) (lf 9372080982320913285148) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974287311014) (lf 88521021014038) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441748167) (lf 115454224023572) (lf 119311441748167) (lf 119311441748167)) (lf 3244303)) (node (node (lf 981886983952621706) (lf 9371765740242601426990) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 516153) (lf 891820489163980868) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 882796790993436694) (lf 16980353181) (lf 16980353181)) (lf 3162443)) (node (node (lf 1035927981128999046) (lf 8855365009061525962828) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14564270279) (lf 9076545756577952743432) (lf 14564270279) (lf 14564270279)) (node (lf 1925291) (lf 7453250308979743342630) (lf 1925291) (lf 1925291)) (lf 1144026468625399884)))) (node (node (node (node (lf 11074084997) (lf 9371648630159615164432) (lf 11074084997) (lf 11074084997)) (node (lf 11879653513) (lf 9371927890719907987540) (lf 11879653513) (lf 11879653513)) (node (lf 8634058124478226456770) (lf 7748272099076415275020) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 201219084517422) (lf 9002902928456405270596) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 95118293049477) (lf 9298059816646293913624) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719401) (lf 1157509776159227918) (lf 3288719401) (lf 3288719401)) (node (lf 14027399313) (lf 765690004797308942) (lf 14027399313) (lf 14027399313)) (lf 8523571259)) (node (node (lf 3557007381) (lf 7822320294045380313118) (lf 3557007381) (lf 3557007381)) (node (lf 12685107371) (lf 1157515274522755098) (lf 12685107371) (lf 12685107371)) (node (lf 14564384981) (lf 882796790993436692) (lf 14564384981) (lf 14564384981)) (lf 3326245)) (node (node (lf 86441664369572614550765582) (lf 9298140893534214635566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105505) (lf 5239505895649074839560) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 1107994367903711254) (lf 761945) (lf 761945)) (lf 3228003))) (node (node (node (lf 1188972293469110281) (lf 9371729694952907980816) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1053944579064430763) (lf 10805583892) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 112713566560397) (lf 747674506507763724) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528305913909) (lf 9076897078030818508882) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1216014783430770703) (lf 9371657643955939688476) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16174686353) (lf 1107974028549603342) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369477) (lf 7453223274187839537166) (lf 48933972369477) (lf 48933972369477)) (lf 1153061708849987774)) (node (node (lf 13745439023113) (lf 9298140884738121613342) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 1157533966891794468) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439131) (lf 1107993268392067092) (lf 121510733439131) (lf 121510733439131)) (lf 3457325)) (node (node (lf 1351717) (lf 9150512902146787754038) (lf 1351717) (lf 1351717)) (node (lf 954873085387358340) (lf 9076437670186895654920) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2105553) (lf 7305658335394219212826) (lf 2105553) (lf 2105553)) (lf 3539313))) (node (node (node (lf 7379454313395251101828) (lf 7822347307946563190800) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234469) (lf 1157533965012746248) (lf 11611234469) (lf 11611234469)) (node (lf 6375989319) (lf 6272640659568023879692) (lf 6375989319) (lf 6375989319)) (lf 69826975031351)) (node (node (lf 113811198828687) (lf 9371783744745506291740) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098981675520925860) (lf 141300532297748) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716114) (lf 7748542316153569624078) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3350935)) (node (node (lf 50031738740763) (lf 9371783753541599313964) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 1157560355305472038) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 909811792090447894) (lf 8389369933) (lf 8389369933)) (lf 3342661)) (node (node (lf 161631296618535) (lf 8855419042361449857082) (lf 161631296618535) (lf 161631296618535)) (node (lf 8486466157489704943750) (lf 909801896485765128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711999689) (lf 9002902905366661087258) (lf 16711999689) (lf 16711999689)) (lf 3219847))) (node (node (node (lf 24740957921293) (lf 8043492068447412797464) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243495) (lf 1157516373094875148) (lf 4228243495) (lf 4228243495)) (node (lf 5436465225) (lf 9002956940865608237068) (lf 5436465225) (lf 5436465225)) (lf 113643749955258445950812216)) (node (node (lf 114908697059469) (lf 7527046288075924013086) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639529) (lf 91270269943830) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 747682203089190932) (lf 135804653068499) (lf 135804653068499)) (lf 3457297)) (node (node (lf 85835946946058649289785356) (lf 9297996778346138517550) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 466993) (lf 1157559257807093828) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 1098969576328445974) (lf 6376087583) (lf 6376087583)) (lf 3342667)) (node (node (lf 31338833174565) (lf 9372026965513663807564) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564270277) (lf 9002776794681489833992) (lf 14564270277) (lf 14564270277)) (node (lf 16980467885) (lf 7305793452179133595690) (lf 16980467885) (lf 16980467885)) (lf 5756068777307456864272)))) (node (node (node (node (lf 13221798021) (lf 7379409277394614468624) (lf 13221798021) (lf 13221798021)) (node (lf 32438747504683) (lf 9371927891819419615318) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 693631310173995020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200477232) (lf 9076707919149887209540) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 6346382602072256233604) (lf 7822347312344609701912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583703085) (lf 1157516373229092878) (lf 7583703085) (lf 7583703085)) (node (lf 63227757764691) (lf 945833992576483342) (lf 63227757764691) (lf 63227757764691)) (lf 1702429936029745210)) (node (node (lf 46732801187861) (lf 9298059819944828796958) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325083) (lf 1157532866709061658) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 1098969576328445972) (lf 14564368585) (lf 14564368585)) (lf 3260711)) (node (node (lf 999903581619609754) (lf 9372026949020989390894) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1663171) (lf 6272523563778688778248) (lf 1663171) (lf 1663171)) (node (lf 1827037) (lf 1098993765584617494) (lf 1827037) (lf 1827037)) (lf 3211631))) (node (node (node (lf 110510650499207) (lf 7896026197850478526480) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 1157503178686709768) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 909804095509020684) (lf 114912724033677) (lf 114912724033677)) (lf 139104933028021)) (node (node (lf 87420906365063) (lf 7822194192156302082076) (lf 87420906365063) (lf 87420906365063)) (node (lf 1523892) (lf 88521021014036) (lf 1523892) (lf 1523892)) (node (lf 64327672045589) (lf 7231889366900686536718) (lf 64327672045589) (lf 64327672045589)) (lf 1056893)) (node (node (lf 101165808427144) (lf 9372080983420424912926) (lf 101165808427144) (lf 101165808427144)) (node (lf 12685058205) (lf 1157559255659610148) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 1107994367903711252) (lf 122610245001371) (lf 122610245001371)) (lf 3522871)) (node (node (lf 160532187676709) (lf 9372026953419035902006) (lf 160532187676709) (lf 160532187676709)) (node (lf 1468220762757857351) (lf 747672307484491784) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1925351) (lf 7305676349792728727578) (lf 1925351) (lf 1925351)) (lf 3252619))) (node (node (node (lf 9597722763) (lf 9372026932528314974224) (lf 9597722763) (lf 9597722763)) (node (lf 11879686309) (lf 1157559253780561928) (lf 11879686309) (lf 11879686309)) (node (lf 114912858300559) (lf 7453250294686092181516) (lf 114912858300559) (lf 114912858300559)) (lf 13798732086116386258998)) (node (node (lf 7600842271574581174410) (lf 9371864809538799108124) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11437512784544570728470) (lf 115459526115348) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 52232641470535) (lf 9076897040647423164430) (lf 52232641470535) (lf 52232641470535)) (lf 3514795)) (node (node (lf 120409073885339) (lf 9371927868729675431980) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325179) (lf 1157533967294447658) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 747687700647411734) (lf 14832853197) (lf 14832853197)) (lf 3260743)) (node (node (lf 96218610196615) (lf 9298239979323086733370) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 6125012661583527231496) (lf 40136939708425) (lf 40136939708425)) (node (lf 16174882985) (lf 9076897047244492931098) (lf 16174882985) (lf 16174882985)) (lf 3342715))) (node (node (node (lf 1207006484530069517) (lf 7379481339386699038744) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 97318524477583) (lf 1157532865769537548) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448785) (lf 693632409685622798) (lf 5436448785) (lf 5436448785)) (lf 16712130777)) (node (node (lf 114910844559497) (lf 7600842271570151194654) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416639129) (lf 141298653020182) (lf 12416639129) (lf 12416639129)) (node (lf 999917878962176198) (lf 909811792090447892) (lf 999917878962176198) (lf 999917878962176198)) (lf 3424537)) (node (node (lf 85837127663781805736230924) (lf 9371846805035894243374) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564849) (lf 1157540566243360838) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 909820588183601174) (lf 14967070935) (lf 14967070935)) (lf 3277139)) (node (node (lf 101716168335525) (lf 8855401038958056620110) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 7748515291257270468616) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16174915757) (lf 9076680883258471776298) (lf 16174915757) (lf 16174915757)) (lf 7379382255796850196496))))) (node (node (node (node (node (lf 1138821) (lf 8043465042451602014224) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 9298140911126400680014) (lf 101716168335497) (lf 101716168335497)) (node (lf 181425459003467) (lf 9002956938666584981512) (lf 181425459003467) (lf 181425459003467)) (node (lf 138554170245292) (lf 9002920928561263624234) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 112711552835723) (lf 7527091320773662916632) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 945844441829752844) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448521) (lf 909805195020632078) (lf 14027448521) (lf 14027448521)) (lf 9445854497302812229816)) (node (node (lf 221205) (lf 7379517371482252951582) (lf 221205) (lf 221205)) (node (lf 16711622825) (lf 141300800765974) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 765702099425329172) (lf 8120901719) (lf 8120901719)) (lf 3473693)) (node (node (lf 8117414157133615939724) (lf 9150512897748741242926) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548449) (lf 1157540566511796298) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 909834881834975254) (lf 17114587351) (lf 17114587351)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 6420241635954756255760) (lf 11208351879) (lf 11208351879)) (node (lf 102816082665643) (lf 9372026973210245202010) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249052440094493458500) (lf 891789696731086860) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7852679251) (lf 9076707920249398837318) (lf 7852679251) (lf 7852679251))) (node (node (lf 7527046286980976582788) (lf 6420178592157042720796) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702697) (lf 1157533965415399438) (lf 11879702697) (lf 11879702697)) (node (lf 12470512453668972429395) (lf 6272586617472006963214) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 16980549821)) (node (node (lf 47830836387863) (lf 8855364983772758523934) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107771) (lf 1157559254988521498) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 945849385739436052) (lf 16711884953) (lf 16711884953)) (lf 3522857)) (node (node (lf 270365) (lf 9371864822732938641460) (lf 270365) (lf 270365)) (node (lf 178126521434181) (lf 639585915353808904) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810649) (lf 7231862351899992031258) (lf 1810649) (lf 1810649)) (lf 3342703))) (node (node (node (lf 110511187370117) (lf 8043681215233716191248) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068316686594672508940) (lf 738678858701897736) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14832738445) (lf 6272586616372495335436) (lf 14832738445) (lf 14832738445)) (lf 1135043461982617780)) (node (node (lf 113811198713999) (lf 7600842270470639566876) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568025198314593222676) (lf 141298384551956) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330785989) (lf 7305793436785970806798) (lf 121510330785989) (lf 121510330785989)) (lf 2105593)) (node (node (lf 2080612379) (lf 9371873823335123632168) (lf 2080612379) (lf 2080612379)) (node (lf 1564735) (lf 1157532867514368038) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 1108000964973576212) (lf 990912328639266970) (lf 990912328639266970)) (lf 3506497)) (node (node (lf 98967590600869) (lf 8043708259921224646714) (lf 98967590600869) (lf 98967590600869)) (node (lf 118211393167559) (lf 1098953083653881864) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892551) (lf 7305793443383040573466) (lf 1892551) (lf 1892551)) (lf 3424633))) (node (node (node (lf 11476787339) (lf 7526974227183351070744) (lf 11476787339) (lf 11476787339)) (node (lf 12684992653) (lf 88520081457164) (lf 12684992653) (lf 12684992653)) (node (lf 999913480378728646) (lf 7748515293456293724172) (lf 999913480378728646) (lf 999913480378728646)) (lf 1144050661371723990)) (node (node (lf 44531361898505) (lf 9371927859933582409756) (lf 44531361898505) (lf 44531361898505)) (node (lf 16577454263) (lf 135250735710228) (lf 16577454263) (lf 16577454263)) (node (lf 65427317907479) (lf 107756703105044) (lf 65427317907479) (lf 65427317907479)) (lf 3326217)) (node (node (lf 981871590655615114) (lf 7600878309163263246382) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325167) (lf 1157559256062263338) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 945846087204503574) (lf 14832803997) (lf 14832803997)) (lf 3457353)) (node (node (lf 819750800968704134) (lf 9371873840927309676616) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 13490512069) (lf 9002704737087451774984) (lf 13490512069) (lf 13490512069)) (node (lf 136354878521512) (lf 7305793448880598712356) (lf 136354878521512) (lf 136354878521512)) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 7379400270195359711248) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 9372026966613175435342) (lf 11879653541) (lf 11879653541)) (node (lf 129207314784459) (lf 639588114377064460) (lf 129207314784459) (lf 129207314784459)) (node (lf 7583948847) (lf 9076897056040585953322) (lf 7583948847) (lf 7583948847))) (node (node (lf 95118293082253) (lf 7600959361861928157208) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780697969049742) (lf 141296773791758) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948557) (lf 693632409685639182) (lf 16174948557) (lf 16174948557)) (lf 8389353531)) (node (node (lf 679963) (lf 9371765731446508404766) (lf 679963) (lf 679963)) (node (lf 4228341803) (lf 141303619682326) (lf 4228341803) (lf 4228341803)) (node (lf 8120901705) (lf 945846087204503572) (lf 8120901705) (lf 8120901705)) (lf 3195173)) (node (node (lf 52228882882575) (lf 9150548926545760272430) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105529) (lf 1157559258746617938) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 909835981346619414) (lf 17114587295) (lf 17114587295)) (lf 3539297))) (node (node (node (lf 1122313) (lf 9371720687753653223440) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 9372081028500401651824) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027432139) (lf 1107962482066096140) (lf 14027432139) (lf 14027432139)) (node (lf 2007157) (lf 9002956974950468698186) (lf 2007157) (lf 2007157))) (node (node (lf 43433863553039) (lf 7600770212876601507868) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686289) (lf 1157540562485264398) (lf 11879686289) (lf 11879686289)) (node (lf 119860996235458) (lf 6125057700878335901710) (lf 119860996235458) (lf 119860996235458)) (lf 8523800671)) (node (node (lf 5838921751) (lf 8043744273325080887326) (lf 5838921751) (lf 5838921751)) (node (lf 8389107757) (lf 1157518573728776228) (lf 8389107757) (lf 8389107757)) (node (lf 6107586587) (lf 909834881834975252) (lf 6107586587) (lf 6107586587)) (lf 3309867)) (node (node (lf 1319069) (lf 9371846809433940754486) (lf 1319069) (lf 1319069)) (node (lf 117111747289221) (lf 7305550239107557474312) (lf 117111747289221) (lf 117111747289221)) (node (lf 1777873) (lf 9076536759274302636058) (lf 1777873) (lf 1777873)) (lf 3457393))) (node (node (node (lf 110512261243017) (lf 7600977371862391160848) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686315) (lf 1157518571849728008) (lf 11879686315) (lf 11879686315)) (node (lf 5302214727) (lf 9002704739286475030540) (lf 5302214727) (lf 5302214727)) (lf 69827109511255)) (node (node (lf 96217938911367) (lf 9371765730346996776988) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443220149) (lf 107762944606228) (lf 16443220149) (lf 16443220149)) (node (lf 134705007206597) (lf 7453376396575170412558) (lf 134705007206597) (lf 134705007206597)) (lf 3252619)) (node (node (lf 50031738724379) (lf 8855220876281263800364) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 1157536166049300518) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 765696601867108374) (lf 6241869853) (lf 6241869853)) (lf 3195205)) (node (node (lf 1368103) (lf 8043744288718243676218) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093634) (lf 747672307484508168) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503777959) (lf 9076680874462378754074) (lf 15503777959) (lf 15503777959)) (lf 3539321))) (node (node (node (lf 13624500363) (lf 7379409281792660979736) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 738678858970333196) (lf 25841409253391) (lf 25841409253391)) (node (lf 999913480378695822) (lf 7748542315054057996300) (lf 999913480378695822) (lf 999913480378695822)) (lf 1144050110474928310)) (node (node (lf 82209907429036952849072136) (lf 7379454321087469649950) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 141297579147286) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 134148203397140) (lf 135804250415315) (lf 135804250415315)) (lf 3293455)) (node (node (lf 1286173) (lf 7600896323561772761134) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 909834887673495620) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 891803990382395414) (lf 1826911) (lf 1826911)) (lf 3195211)) (node (node (lf 1035927981531652230) (lf 9298086866831360507980) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512009) (lf 7231889363602151653384) (lf 13490512009) (lf 13490512009)) (node (lf 15772246187) (lf 9076680881059448520742) (lf 15772246187) (lf 15772246187)) (lf 1144031966183538774)))) (node (node (node (node (lf 13221568645) (lf 6346391609265000529936) (lf 13221568645) (lf 13221568645)) (node (lf 12416524425) (lf 9372026969911710318676) (lf 12416524425) (lf 12416524425)) (node (lf 8043708269824413548682) (lf 9002650696090946486284) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 201218144714798) (lf 9076689904751377694788) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 112710479093893) (lf 9371846792941266337816) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719377) (lf 738678859104550926) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 882783596853772302) (lf 16174948497) (lf 16174948497)) (lf 7718264891)) (node (node (lf 29139004497941) (lf 7896107270340352737310) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107355) (lf 1157516374034399258) (lf 12685107355) (lf 12685107355)) (node (lf 14564384969) (lf 891803990382395412) (lf 14564384969) (lf 14564384969)) (lf 3162407)) (node (node (lf 105014032031887) (lf 9371927869829187059758) (lf 105014032031887) (lf 105014032031887)) (node (lf 9445588753034933305504) (lf 630578715964833800) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 945866977925742614) (lf 761937) (lf 761937)) (lf 3260771))) (node (node (node (lf 1188989886728896521) (lf 7379508356586416799760) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1053937981860438154) (lf 725156514947497992) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832738507) (lf 765688905285681164) (lf 14832738507) (lf 14832738507)) (lf 68727329169461)) (node (node (lf 87420906365067) (lf 6641584557038233780252) (lf 87420906365067) (lf 87420906365067)) (node (lf 12550856885) (lf 1157560353694859278) (lf 12550856885) (lf 12550856885)) (node (lf 64327135158341) (lf 9076536752677232869390) (lf 64327135158341) (lf 64327135158341)) (lf 140754602934462)) (node (node (lf 84628054252200188107210772) (lf 9371927861033094037534) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 909817295487451172) (lf 12685107357) (lf 12685107357)) (node (lf 121510733373595) (lf 909835981346619412) (lf 121510733373595) (lf 121510733373595)) (lf 3506477)) (node (node (lf 1315079681447624741) (lf 9371873831031705026614) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 954875284410613892) (lf 74768267247624) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1712289) (lf 7748380193164053757978) (lf 1712289) (lf 1712289)) (lf 3178869))) (node (node (node (lf 7379454317793297612932) (lf 9371873810140984098832) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12684992683) (lf 909815644542287880) (lf 12684992683) (lf 12684992683)) (node (lf 5302181903) (lf 9002758782482003574796) (lf 5302181903) (lf 5302181903)) (lf 13798732086666477846614)) (node (node (lf 6420178585566483398790) (lf 7600977378459460927516) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 111061479538708) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716100) (lf 9002920913168100835342) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3416479)) (node (node (lf 6107389979) (lf 7600977387255553949740) (lf 6107389979) (lf 6107389979)) (node (lf 12819325111) (lf 882798996258062378) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 945840589646282774) (lf 6241755165) (lf 6241755165)) (lf 3162439)) (node (node (lf 161631833489447) (lf 9150566947541339553850) (lf 161631833489447) (lf 161631833489447)) (node (lf 1646665) (lf 945830694041600008) (lf 1646665) (lf 1646665)) (node (lf 16711999657) (lf 9076689881661633511450) (lf 16711999657) (lf 16711999657)) (lf 3244411))) (node (node (node (lf 42333143965709) (lf 6641584554839210524696) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154436111) (lf 765700456734605324) (lf 3154436111) (lf 3154436111)) (node (lf 7583965263) (lf 9076743917160580661260) (lf 7583965263) (lf 7583965263)) (lf 13872528070710259286072)) (node (node (lf 114908697059465) (lf 7600833264370896437278) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639513) (lf 141298384551958) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 765696601867108372) (lf 135804116164807) (lf 135804116164807)) (lf 3490065)) (node (node (lf 85837127537679366701088780) (lf 9371783754641110941742) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788214909369626001440) (lf 1157560357318737988) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 1107976775717404694) (lf 8523604055) (lf 8523604055)) (lf 3391821)) (node (node (lf 22542605918217) (lf 9372062994310682837068) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495625) (lf 9076563770976462258184) (lf 13490495625) (lf 13490495625)) (node (lf 15772262573) (lf 7453367404769078444074) (lf 15772262573) (lf 15772262573)) (lf 6346364587667236257808)))) (node (node (node (node (lf 882795696314450053) (lf 7526983229984559317008) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1342104577880981547) (lf 9372026971011221946454) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1679437) (lf 738667307118788620) (lf 1679437) (lf 1679437)) (node (lf 1974481) (lf 9002956971651933814852) (lf 1974481) (lf 1974481))) (node (node (lf 7526974222789667537028) (lf 7896134288639582126104) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288670225) (lf 765700456868823054) (lf 3288670225) (lf 3288670225)) (node (lf 6107603027) (lf 1098956382188781582) (lf 6107603027) (lf 6107603027)) (lf 2072701)) (node (node (lf 2080579607) (lf 9371846796239801221150) (lf 2080579607) (lf 2080579607)) (node (lf 12550758555) (lf 1157533966220705818) (lf 12550758555) (lf 12550758555)) (node (lf 16711885013) (lf 1107976775717404692) (lf 16711885013) (lf 16711885013)) (lf 3309863)) (node (node (lf 8191210140627843104910) (lf 9372062977818008420398) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1728707) (lf 7305541231908302716936) (lf 1728707) (lf 1728707)) (node (lf 1827033) (lf 1108000964973576214) (lf 1827033) (lf 1827033)) (lf 3244399))) (node (node (node (lf 110512261111943) (lf 8043600150440423374864) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941055131685) (lf 88519813005320) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432077) (lf 945832893064855564) (lf 14027432077) (lf 14027432077)) (lf 136905641074869)) (node (node (lf 96216999387271) (lf 8043555121041219354652) (lf 96216999387271) (lf 96216999387271)) (node (lf 1523894) (lf 141297579147284) (lf 1523894) (lf 1523894)) (node (lf 64327135043605) (lf 7305676343195658960910) (lf 64327135043605) (lf 64327135043605)) (lf 1056889)) (node (node (lf 118759605141657) (lf 7600842277067709333544) (lf 118759605141657) (lf 118759605141657)) (node (lf 16980091061) (lf 1157560355171254308) (lf 16980091061) (lf 16980091061)) (node (lf 120410684874907) (lf 945866977925742612) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 99517413531813) (lf 9372062982216054931510) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 882780298318872584) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892547) (lf 7453250302382673575962) (lf 1892547) (lf 1892547)) (lf 3277175))) (node (node (node (lf 10403029131) (lf 9372062961325334003728) (lf 10403029131) (lf 10403029131)) (node (lf 11879686285) (lf 1157560353292206088) (lf 11879686285) (lf 11879686285)) (node (lf 114912858267791) (lf 9002776796880513089548) (lf 114912858267791) (lf 114912858267791)) (lf 140204444672215)) (node (node (lf 7600842271574581174406) (lf 7822347314543632957468) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639143) (lf 115457378631700) (lf 12416639143) (lf 12416639143)) (node (lf 65426781003847) (lf 84664140349460) (lf 65426781003847) (lf 65426781003847)) (lf 3547567)) (node (node (lf 102815008776331) (lf 9372026947921477763116) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819292335) (lf 909820594022334506) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 765702099425329174) (lf 16980353243) (lf 16980353243)) (lf 3293511)) (node (node (lf 100616656707719) (lf 9372026955618059157562) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101460473106039095304) (lf 6272586614173472079880) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16711753897) (lf 7231871364596804927524) (lf 16711753897) (lf 16711753897)) (lf 3391869))) (node (node (node (lf 95117487743115) (lf 7600842268271616311320) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015105904807) (lf 891801246301208588) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965257) (lf 747675606019375118) (lf 7583965257) (lf 7583965257)) (lf 16712130745)) (node (node (lf 7674638256168252850316) (lf 8855220868584682405918) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 107762944606230) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101266) (lf 945840589646282772) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3490073)) (node (node (lf 103914386186381) (lf 7600977388355065577518) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564833) (lf 1098987171535028294) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 945849385739436054) (lf 14967070927) (lf 14967070927)) (lf 3293523)) (node (node (lf 92919941079177) (lf 9150548944137946316878) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 9076680864566774104072) (lf 1663051) (lf 1663051)) (node (lf 16980222125) (lf 7453376411968333201450) (lf 16980222125) (lf 16980222125)) (lf 7526956208386795044880))))) (node (node (node (node (node (lf 1597573) (lf 9371630615761105649680) (lf 1597573) (lf 1597573)) (node (lf 12416524455) (lf 9371927887421373104206) (lf 12416524455) (lf 12416524455)) (node (lf 181425459019851) (lf 9076743914961557405704) (lf 181425459019851) (lf 181425459019851)) (node (lf 138554572898476) (lf 9076707904856236048426) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 86321394720901) (lf 7600878297068635340824) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780697969082534) (lf 1157540562351046668) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 16174948559) (lf 945833992576466958) (lf 16174948559) (lf 16174948559)) (lf 8523849843)) (node (node (lf 679957) (lf 7527091324072197799966) (lf 679957) (lf 679957)) (node (lf 16711622809) (lf 115459526115350) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 882795691481792532) (lf 5973401625) (lf 5973401625)) (lf 3490077)) (node (node (lf 990895282853224588) (lf 9298086850338686091310) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105533) (lf 1157559258209747018) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 945863679390810134) (lf 14967038111) (lf 14967038111)) (lf 3440993))) (node (node (node (lf 13355835527) (lf 7600833256674315042832) (lf 13355835527) (lf 13355835527)) (node (lf 96218878664843) (lf 9372063002007264231514) (lf 96218878664843) (lf 96218878664843)) (node (lf 100344237589254090412032012) (lf 909804095509004300) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974963) (lf 9002956972751445442630) (lf 974963) (lf 974963))) (node (node (lf 1171471) (lf 6862900449926877265948) (lf 1171471) (lf 1171471)) (node (lf 11879702673) (lf 909815644944941070) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 7231817309306648477710) (lf 120410953392339) (lf 120410953392339)) (lf 1153060609204125884)) (node (node (lf 47832447000599) (lf 9371873817837565493278) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074909) (lf 1157560354500165658) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 1098971775351734292) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 270361) (lf 9371873829932193398836) (lf 270361) (lf 270361)) (node (lf 178126521466949) (lf 6051171642093026263048) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810641) (lf 7305649328194964455450) (lf 1810641) (lf 1810641)) (lf 3375473))) (node (node (node (lf 110512261111941) (lf 9150485859658302554128) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068316686594672459788) (lf 1157516372826439688) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8117504253868195217548) (lf 7231817308207136849932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136355885252788)) (node (node (lf 96217938911371) (lf 7822203199355556839452) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416622757) (lf 93461307203604) (lf 12416622757) (lf 12416622757)) (node (lf 134705007206611) (lf 7453367389375915655182) (lf 134705007206611) (lf 134705007206611)) (lf 2105585)) (node (node (lf 32437673631771) (lf 9372026945722454507560) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 891803996489564198) (lf 4228341807) (lf 4228341807)) (node (lf 999919527894007962) (lf 1108019656671526932) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522881)) (node (node (lf 94569275629700) (lf 8855364999165921312826) (lf 94569275629700) (lf 94569275629700)) (node (lf 113812943986823) (lf 1107960283042840584) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892519) (lf 7453367395972985421850) (lf 1892519) (lf 1892519)) (lf 3449251))) (node (node (node (lf 13624270987) (lf 8043483061248158040088) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 141296639590412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8191291231262545068174) (lf 9002893890470824935436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144050661371723958)) (node (node (lf 44531361882121) (lf 9372026939125384740892) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577388711) (lf 135248588226580) (lf 16577388711) (lf 16577388711)) (node (lf 65426780905495) (lf 108856348950548) (lf 65426780905495) (lf 65426780905495)) (lf 3178765)) (node (node (lf 981886983952629915) (lf 7896026214343152943150) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325151) (lf 1107978977626996778) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 1107975676205760534) (lf 16980353229) (lf 16980353229)) (lf 3490121)) (node (node (lf 1035927981531660455) (lf 9372026963314640552008) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 110514274869385) (lf 9076491713382424199176) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355549610152) (lf 9076707901557701165092) (lf 136355549610152) (lf 136355549610152)) (lf 927848737299611694)))) (node (node (node (node (lf 106661890015364) (lf 7600761199080276983824) (lf 106661890015364) (lf 106661890015364)) (node (lf 12416524453) (lf 9372062995410194464846) (lf 12416524453) (lf 12416524453)) (node (lf 120410282221707) (lf 6272532573176966791180) (lf 120410282221707) (lf 120410282221707)) (node (lf 8523472943) (lf 7453376426261984362564) (lf 8523472943) (lf 8523472943))) (node (node (lf 112710479126669) (lf 7822320290746845429784) (lf 112710479126669) (lf 112710479126669)) (node (lf 855780147877691534) (lf 88520215674894) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027432081) (lf 738668406630432782) (lf 14027432081) (lf 14027432081)) (lf 8523767899)) (node (node (lf 1946361877) (lf 8043618172535514284062) (lf 1946361877) (lf 1946361877)) (node (lf 4228341787) (lf 135250735710230) (lf 4228341787) (lf 4228341787)) (node (lf 5973286937) (lf 1107975676205760532) (lf 5973286937) (lf 5973286937)) (lf 3227941)) (node (node (lf 86441664369572614550798358) (lf 9371909855430677545006) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1450145) (lf 1157560358258262098) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 945864778902454294) (lf 778329) (lf 778329)) (lf 3162467))) (node (node (node (lf 22541666230281) (lf 7600842263873569800208) (lf 22541666230281) (lf 22541666230281)) (node (lf 129204361715851) (lf 9372081032898448162936) (lf 129204361715851) (lf 129204361715851)) (node (lf 121509793849541) (lf 693631310174011404) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727597867093) (lf 9076743951245441122378) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43433863667727) (lf 7822131141761518780444) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879653521) (lf 1098966829294845966) (lf 11879653521) (lf 11879653521)) (node (lf 119861130453186) (lf 6272631653468280750094) (lf 119861130453186) (lf 119861130453186)) (lf 140754603131102)) (node (node (lf 47832447049751) (lf 8855419026968287068190) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 882795697723179044) (lf 8389107741) (lf 8389107741)) (node (lf 6107521051) (lf 945863679390810132) (lf 6107521051) (lf 6107521051)) (lf 3326251)) (node (node (lf 1319065) (lf 9371864823832450269238) (lf 1319065) (lf 1319065)) (node (lf 954875284611965122) (lf 7453124191697502322696) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 2105561) (lf 6272640667264605274138) (lf 2105561) (lf 2105561)) (lf 3482023))) (node (node (node (lf 6198790635083801870468) (lf 7822338300747308433424) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103915460059301) (lf 882794046778015752) (lf 103915460059301) (lf 103915460059301)) (node (lf 43435743043599) (lf 9076491715581447454732) (lf 43435743043599) (lf 43435743043599)) (lf 69827109511223)) (node (node (lf 113810124955783) (lf 8043618171436002656284) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443154597) (lf 141300398063636) (lf 16443154597) (lf 16443154597)) (node (lf 9003002018649834406084) (lf 7748524301755060109326) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3285391)) (node (node (lf 3959676955) (lf 9371729710346070769708) (lf 3959676955) (lf 3959676955)) (node (lf 8523341879) (lf 1157540564095877158) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 882790193923571734) (lf 8389369941) (lf 8389369941)) (lf 3227973)) (node (node (lf 30239724216359) (lf 9298122885732774887482) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 765686706262425608) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175128777) (lf 7453376403172240179226) (lf 16175128777) (lf 16175128777)) (lf 3187075))) (node (node (node (lf 7453250302387237781643) (lf 7526983234382605828120) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154468903) (lf 1157515273583230988) (lf 3154468903) (lf 3154468903)) (node (lf 999912930287337614) (lf 9002920912068589207564) (lf 999912930287337614) (lf 999912930287337614)) (lf 2039929)) (node (node (lf 82209907429036952849055752) (lf 9371702681051725103134) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825639449) (lf 90170758299670) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 135247849242644) (lf 135804250415303) (lf 135804250415303)) (lf 3326223)) (node (node (lf 15944730714125) (lf 8043618181331607306286) (lf 15944730714125) (lf 15944730714125)) (node (lf 499769) (lf 1157536168062566468) (lf 499769) (lf 499769)) (node (lf 6376087639) (lf 909818389160312854) (lf 6376087639) (lf 6376087639)) (lf 3244363)) (node (node (lf 1384489) (lf 9371873843126332932172) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 7453250292487068925960) (lf 14027399365) (lf 14027399365)) (node (lf 16175161549) (lf 9076707902657212792870) (lf 16175161549) (lf 16175161549)) (lf 1144046259834699888)))) (node (node (node (node (lf 11074117765) (lf 6420178585559972954128) (lf 11074117765) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 9372081013107238862932) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634004080183119200394) (lf 9076437672385918910476) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 201219084238894) (lf 7748542345840383574084) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 112711552835717) (lf 7822338305145354944536) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703087) (lf 1157515273717448718) (lf 7583703087) (lf 7583703087)) (node (lf 8855378520966094717072) (lf 891790796242731022) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1702429936701030490)) (node (node (lf 46731190542357) (lf 8043681222930297585694) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399583387) (lf 1157518573057687578) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885015) (lf 909818389160312852) (lf 16711885015) (lf 16711885015)) (lf 3211559)) (node (node (lf 122606218076303) (lf 9150666020136072118318) (lf 122606218076303) (lf 122606218076303)) (node (lf 1614019) (lf 630578716099051528) (lf 1614019) (lf 1614019)) (node (lf 729169) (lf 1098989367538040854) (lf 729169) (lf 729169)) (lf 3309923))) (node (node (node (lf 1188989886728962057) (lf 7822230214356251344912) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1053944578930204810) (lf 1157502079175065608) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 13758980237) (lf 882782497342144524) (lf 13758980237) (lf 13758980237)) (lf 13724918087124272185396)) (node (node (lf 96216999387275) (lf 7379454319987958022172) (lf 96216999387275) (lf 96216999387275)) (node (lf 12483739828) (lf 10804707348) (lf 12483739828) (lf 12483739828)) (node (lf 46734814781461) (lf 6272640660667535507470) (lf 46734814781461) (lf 46734814781461)) (lf 2105473)) (node (node (lf 84628054252200188107210760) (lf 9372026940224896368670) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 1157536165915082788) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 945864778902454292) (lf 122610245066955) (lf 122610245066955)) (lf 3391797)) (node (node (lf 160531650773029) (lf 9371900852629469298742) (lf 160531650773029) (lf 160531650773029)) (node (lf 1630279) (lf 693629111150739464) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 9076545766473557393434) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3211639))) (node (node (node (lf 7379454317793767399558) (lf 9371900831738748370960) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611234445) (lf 1157536164036034568) (lf 11611234445) (lf 11611234445)) (node (lf 6375989263) (lf 9076545758776975998988) (lf 6375989263) (lf 6375989263)) (lf 13798732086666477846582)) (node (node (lf 7600770206283894702214) (lf 7822338307344378200092) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 65424633159703) (lf 141300800765972) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 9076707889463073259534) (lf 1761367) (lf 1761367)) (lf 3449251)) (node (node (lf 102815008792731) (lf 8855364991469339918380) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 1157532867782803498) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 1098962979258581014) (lf 8389369885) (lf 8389369885)) (lf 3211591)) (node (node (lf 161631833538599) (lf 9298140900131284402234) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535120453701) (lf 1098953083653898248) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503794345) (lf 9002956948562189631514) (lf 15503794345) (lf 15503794345)) (lf 3277179))) (node (node (node (lf 42334217707533) (lf 7379454317788934766616) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524510375) (lf 1157518572118163468) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436465169) (lf 9076897039547911536652) (lf 5436465169) (lf 5436465169)) (lf 13872528070710125068344)) (node (node (lf 97316510998665) (lf 8043555122140730982430) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639157) (lf 93461307203606) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 882790193923571732) (lf 135804653068487) (lf 135804653068487)) (lf 3522833)) (node (node (lf 85837127663781805736280084) (lf 7600959373956556062766) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564861) (lf 909835987185123398) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 882798990016725014) (lf 6375989279) (lf 6375989279)) (lf 3457357)) (node (node (lf 10920724719606218145800) (lf 9372081008709192351820) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399305) (lf 7305793433487435923464) (lf 14027399305) (lf 14027399305)) (node (lf 16980517069) (lf 7748515309948968140842) (lf 16980517069) (lf 16980517069)) (lf 6420151563962208682000)))) (node (node (node (node (lf 9597689991) (lf 8043492064049366286352) (lf 9597689991) (lf 9597689991)) (node (lf 163830319906859) (lf 9372062999808240975958) (lf 163830319906859) (lf 163830319906859)) (node (lf 44535388921925) (lf 747674506507747340) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974449) (lf 9076743947946906239044) (lf 1974449) (lf 1974449))) (node (node (lf 7527046280383705464964) (lf 9372026936926361485336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703081) (lf 1157518572252381198) (lf 7583703081) (lf 7583703081)) (node (lf 6107619411) (lf 1107963581577740302) (lf 6107619411) (lf 6107619411)) (lf 8389566525)) (node (node (lf 3691192343) (lf 8043699237328807100446) (lf 3691192343) (lf 3691192343)) (node (lf 855787295844155546) (lf 1157536165243994138) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564368537) (lf 882798990016725012) (lf 14564368537) (lf 14564368537)) (lf 3326247)) (node (node (lf 999903581619609742) (lf 9372080992216517935150) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1613893) (lf 7453115184498247565320) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 1108019656671526934) (lf 1827025) (lf 1827025)) (lf 3260783))) (node (node (node (lf 92918464454789) (lf 9371765723749927010320) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538124898341) (lf 141296371138568) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832738501) (lf 1098955282677153804) (lf 14832738501) (lf 14832738501)) (lf 139104664330421)) (node (node (lf 113809185431687) (lf 9297933718055750565916) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482805) (lf 90170758299668) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 7453250295785603809294) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1056881)) (node (node (lf 972878685320454280) (lf 9371729708147047514152) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12684992669) (lf 765703206922960934) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253867210) (lf 1098989367538040852) (lf 999920078253867210) (lf 999920078253867210)) (lf 3408193)) (node (node (lf 95119098552453) (lf 9372080996614564446262) (lf 95119098552453) (lf 95119098552453)) (node (lf 179225630408775) (lf 891787497707831304) (lf 179225630408775) (lf 179225630408775)) (node (lf 1925315) (lf 7748398207562563272730) (lf 1925315) (lf 1925315)) (lf 3309943))) (node (node (node (lf 11476770955) (lf 9372080975723843518480) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 725157614727577612) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 9076563773175485513740) (lf 113813078204559) (lf 113813078204559)) (lf 140204444672183)) (node (node (lf 7600842271574514024582) (lf 8855419025868775440412) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16577405111) (lf 141301337702420) (lf 16577405111) (lf 16577405111)) (node (lf 47834326425623) (lf 90162369576980) (lf 47834326425623) (lf 47834326425623)) (lf 3383707)) (node (node (lf 120409073901723) (lf 9372080991117006307372) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 1157536166317735978) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 882795691481792534) (lf 14832853149) (lf 14832853149)) (lf 3342663)) (node (node (lf 100617059360903) (lf 9372062984415078187066) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101460473106039078920) (lf 7231817306008113594376) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 136355549855944) (lf 7453232293481722200100) (lf 136355549855944) (lf 136355549855944)) (lf 3416479))) (node (node (node (lf 112709673787531) (lf 9371729699350954491928) (lf 112709673787531) (lf 112709673787531)) (node (lf 96218744414351) (lf 1157533965281181708) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436416017) (lf 765690004797292558) (lf 5436416017) (lf 5436416017)) (lf 16712114393)) (node (node (lf 7674638256168252850312) (lf 9371729702649489375262) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 108862456250390) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270019068102) (lf 1098962979258581012) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3375389)) (node (node (lf 121506572230797) (lf 9371864819434403758126) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105535) (lf 1157559257941311558) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 1098971775351734294) (lf 17114587355) (lf 17114587355)) (lf 3424597)) (node (node (lf 11342766245) (lf 9298122896727891165262) (lf 11342766245) (lf 11342766245)) (node (lf 50033081294923) (lf 7748524298456525225992) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573144268) (lf 7748524317148222898218) (lf 138554573144268) (lf 138554573144268)) (lf 7600743184681767469072))))) (node (node (node (node (node (lf 1138823) (lf 5829873768000938803216) (lf 1138823) (lf 1138823)) (node (lf 11342766217) (lf 9150666037728258162766) (lf 11342766217) (lf 11342766217)) (node (lf 120410416455883) (lf 9076897037348888281096) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523751503) (lf 9002956957358282653738) (lf 8523751503) (lf 8523751503))) (node (node (lf 95117487743109) (lf 9371765728147973521432) (lf 95117487743109) (lf 95117487743109)) (node (lf 792729753094504590) (lf 1157559254048997388) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14027448465) (lf 1098956382188765198) (lf 14027448465) (lf 14027448465)) (lf 8523849819)) (node (node (lf 221207) (lf 7896026205547059920926) (lf 221207) (lf 221207)) (node (lf 1531963) (lf 141301337702422) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 891802890870751252) (lf 8120901717) (lf 8120901717)) (lf 3359007)) (node (node (lf 1302559) (lf 9371873826633658515502) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 1107996569813041226) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 1098986069003108374) (lf 17114587343) (lf 17114587343)) (lf 3473761))) (node (node (node (lf 13356032135) (lf 7822194185559232315408) (lf 13356032135) (lf 13356032135)) (node (lf 129205167038635) (lf 9372081016405773746266) (lf 129205167038635) (lf 129205167038635)) (node (lf 12249052440094493409292) (lf 945832893064839180) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7986896979) (lf 9076743949046417866822) (lf 7986896979) (lf 7986896979))) (node (node (lf 25840603766799) (lf 7379409283991684235292) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686383) (lf 1157536164438687758) (lf 16174686383) (lf 16174686383)) (node (lf 981902380739748034) (lf 7305604285601620901902) (lf 981902380739748034) (lf 981902380739748034)) (lf 2089087)) (node (node (lf 3691241495) (lf 8043735266125826129950) (lf 3691241495) (lf 3691241495)) (node (lf 8389107765) (lf 1157516374705487908) (lf 8389107765) (lf 8389107765)) (node (lf 6107586635) (lf 1107978974740693012) (lf 6107586635) (lf 6107586635)) (lf 3195179)) (node (node (lf 270353) (lf 9372026952319524274228) (lf 270353) (lf 270353)) (node (lf 117111747322053) (lf 6272532570977943535624) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105565) (lf 7748371185964799000602) (lf 2105565) (lf 2105565)) (lf 3408241))) (node (node (node (lf 110511187435657) (lf 9298059812248247402512) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292645) (lf 765700456466169864) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 7305604284502109274124) (lf 1695823) (lf 1695823)) (lf 138554908508340)) (node (node (lf 113810124955787) (lf 7822230220953321111580) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443187381) (lf 93469293232148) (lf 16443187381) (lf 16443187381)) (node (lf 134704470319301) (lf 7748515294555805351950) (lf 134704470319301) (lf 134704470319301)) (lf 3187075)) (node (node (lf 50029859676187) (lf 9372080988917983051816) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 1157533967026012198) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 738675003700232214) (lf 6241869901) (lf 6241869901)) (lf 3547567)) (node (node (lf 98967322140804) (lf 9298086856935755857978) (lf 98967322140804) (lf 98967322140804)) (node (lf 118210990497927) (lf 693629111150755848) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 7748515301152875118618) (lf 16577781959) (lf 16577781959)) (lf 3473785))) (node (node (node (lf 11476885643) (lf 9371648634557661675544) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 725164211797442572) (lf 1433647) (lf 1433647)) (node (lf 936862535504150670) (lf 7748524300655548481548) (lf 936862535504150670) (lf 936862535504150670)) (lf 1144050661371592886)) (node (node (lf 82208726765350394861289480) (lf 9372062967922403770396) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135802505322663) (lf 141303753916436) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 111055640641556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211535)) (node (node (lf 981886983818403978) (lf 9150404811357684154414) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 516157) (lf 1157560355573907498) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 765703198936973334) (lf 14832738461) (lf 14832738461)) (lf 3539273)) (node (node (lf 1035923583082487942) (lf 9372081006510169096264) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399367) (lf 6272640657369000624136) (lf 14027399367) (lf 14027399367)) (node (lf 1925323) (lf 7231889380094826070054) (lf 1925323) (lf 1925323)) (lf 1144021519950659638)))) (node (node (node (node (lf 9463472261) (lf 7822122127965194256400) (lf 9463472261) (lf 9463472261)) (node (lf 11342749833) (lf 9372081009808703979598) (lf 11342749833) (lf 11342749833)) (node (lf 129206375243915) (lf 7453124193896525578252) (lf 129206375243915) (lf 129206375243915)) (node (lf 201219084517454) (lf 7748524331441874059332) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 112711552868493) (lf 7896107267041817853976) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719405) (lf 141296773808142) (lf 3288719405) (lf 3288719405)) (node (lf 16174948553) (lf 747675606019391502) (lf 16174948553) (lf 16174948553)) (lf 8523767867)) (node (node (lf 5704458261) (lf 9371783745845017919518) (lf 5704458261) (lf 5704458261)) (node (lf 3959775259) (lf 141303753916438) (lf 3959775259) (lf 3959775259)) (node (lf 8120901657) (lf 765703198936973332) (lf 8120901657) (lf 8120901657)) (lf 3309861)) (node (node (lf 86441664369572614550798350) (lf 8855419035764380090414) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105521) (lf 1157560360539963508) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 1098987168514752534) (lf 778321) (lf 778321)) (lf 3195235))) (node (node (node (lf 40133852274697) (lf 8855220860888101011472) (lf 40133852274697) (lf 40133852274697)) (node (lf 837765199746654346) (lf 88520082333708) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13758980293) (lf 738667307118805004) (lf 13758980293) (lf 13758980293)) (node (lf 68727597867061) (lf 9076897073632771997770) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1216014783430656015) (lf 8043492070646436053020) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16174686377) (lf 1157559254183215118) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 7231862345302922264590) (lf 1744981) (lf 1744981)) (lf 140754603131070)) (node (node (lf 1253401) (lf 9150566932148176764958) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 1157532867380150308) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439179) (lf 1098986069003108372) (lf 121510733439179) (lf 121510733439179)) (lf 3391789)) (node (node (lf 1319057) (lf 7896134305132256542774) (lf 1319057) (lf 1319057)) (node (lf 918844288368394372) (lf 7748272096877392019464) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1777825) (lf 7231871359099246788634) (lf 1777825) (lf 1777825)) (lf 3506545))) (node (node (node (lf 7379382255801213173892) (lf 9371864802941729341456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 1157532865501102088) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214671) (lf 6272631652368769122316) (lf 5302214671) (lf 5302214671)) (lf 66528440148023)) (node (node (lf 113811198697607) (lf 9297996768450533867548) (lf 113811198697607) (lf 113811198697607)) (node (lf 134702859460773) (lf 108862456250388) (lf 134702859460773) (lf 134702859460773)) (node (lf 990910679573217476) (lf 9076689875064563744782) (lf 990910679573217476) (lf 990910679573217476)) (lf 3318163)) (node (node (lf 6107160603) (lf 9371765739143089799212) (lf 6107160603) (lf 6107160603)) (node (lf 4228243487) (lf 1157559255793827878) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 891797393312530454) (lf 6241820701) (lf 6241820701)) (lf 3293509)) (node (node (lf 1324087980348211239) (lf 9371909862027747311674) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8486466154191170060422) (lf 891787497707847688) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175128745) (lf 7748524308352129875994) (lf 16175128745) (lf 16175128745)) (lf 3195259))) (node (node (node (lf 1155085) (lf 7895918115857467949080) (lf 1155085) (lf 1155085)) (node (lf 3154468879) (lf 747686058225090572) (lf 3154468879) (lf 3154468879)) (node (lf 5436465229) (lf 9076707888363561631756) (lf 5436465229) (lf 5436465229)) (lf 13872528070710259515448)) (node (node (lf 79724190736521) (lf 6862963501421172195358) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639541) (lf 141298250317846) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631495) (lf 738675003700232212) (lf 122609976631495) (lf 122609976631495)) (lf 3440913)) (node (node (lf 51129237020685) (lf 8855274920576303972398) (lf 51129237020685) (lf 51129237020685)) (node (lf 499761) (lf 1157540566109143108) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 945847186716147734) (lf 6376087631) (lf 6376087631)) (lf 3293515)) (node (node (lf 26940786663461) (lf 9371927886321861476428) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 7748398197666958622728) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175161517) (lf 9076897053841562697766) (lf 16175161517) (lf 16175161517)) (lf 1144052856904466556)))) (node (node (node (node (lf 13221601413) (lf 6862900443329807499280) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 9298140915524447191126) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 76967290503180) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974385) (lf 9002920942854914785348) (lf 1974385) (lf 1974385))) (node (node (lf 112711552966797) (lf 9371864807339775852568) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288702993) (lf 747686058359308302) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 909805195020648462) (lf 1728595) (lf 1728595)) (lf 1702429936701030458)) (node (node (lf 46732801155093) (lf 9150485867354883948574) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325099) (lf 882794047985975322) (lf 12819325099) (lf 12819325099)) (node (lf 14564384921) (lf 945847186716147732) (lf 14564384921) (lf 14564384921)) (lf 3227943)) (node (node (lf 999887088878043278) (lf 9298239972726016966702) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1630403) (lf 5682227753418909384712) (lf 1630403) (lf 1630403)) (node (lf 106390194915959185433296928) (lf 1107996566926999574) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 9371756716550672252944) (lf 92918464454791) (lf 92918464454791)) (node (lf 1053944579064422538) (lf 725157614459142152) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14027432133) (lf 891789696731103244) (lf 14027432133) (lf 14027432133)) (lf 139104933028053)) (node (node (lf 113809185431691) (lf 6862963500321660567580) (lf 113809185431691) (lf 113809185431691)) (node (lf 1491124) (lf 17247158292) (lf 1491124) (lf 1491124)) (node (lf 64327135158293) (lf 7453232281387094294542) (lf 64327135158293) (lf 64327135158293)) (lf 1056895)) (node (node (lf 84628054252200188107194376) (lf 9372062969021915398174) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058221) (lf 1157540563961659428) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 1098987168514752532) (lf 122610245066907) (lf 122610245066907)) (lf 3359031)) (node (node (lf 160532187643941) (lf 9371927874227233570870) (lf 160532187643941) (lf 160532187643941)) (node (lf 47834058006599) (lf 738665108095533064) (lf 47834058006599) (lf 47834058006599)) (node (lf 2900082) (lf 7231889373497756303386) (lf 2900082) (lf 2900082)) (lf 3228023))) (node (node (node (lf 7379454317793767399556) (lf 9371909838938003128336) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390243469) (lf 1157540562082611208) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300615) (lf 7231889365801174908940) (lf 114912858300615) (lf 114912858300615)) (lf 13798705064518622036022)) (node (node (lf 7600842263877932630150) (lf 8043699236229295472668) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437260579666835849238) (lf 115454224113684) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65426915254295) (lf 9076743918260092289038) (lf 65426915254295) (lf 65426915254295)) (lf 3482023)) (node (node (lf 120407194837147) (lf 9371873825534146887724) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 891806195512819754) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 1107970178647539734) (lf 14832853205) (lf 14832853205)) (lf 3227975)) (node (node (lf 100617059377319) (lf 9371927876426256826426) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964805) (lf 1107960283042856968) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081577) (lf 9076743924857162055706) (lf 16712081577) (lf 16712081577)) (lf 3309947))) (node (node (node (lf 42334217805837) (lf 7527046284777389129752) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510351) (lf 882794047046451212) (lf 97318524510351) (lf 97318524510351)) (node (lf 7583965261) (lf 78066802130958) (lf 7583965261) (lf 7583965261)) (lf 16712130805)) (node (node (lf 114908697043081) (lf 9371720695450234617886) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639145) (lf 93469293232150) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 891797393312530452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408153)) (node (node (lf 85837127663781805736280076) (lf 8855337970971087274030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564857) (lf 1157536168196784198) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 891806189405683734) (lf 8523603999) (lf 8523603999)) (lf 3490125)) (node (node (lf 97318121824421) (lf 8043744299713359953998) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270217) (lf 7453367386077380771848) (lf 14564270217) (lf 14564270217)) (node (lf 16980517037) (lf 9002893906963499352106) (lf 16980517037) (lf 16980517037)) (lf 6862873421732043227152)))) (node (node (node (node (lf 11208302727) (lf 9371657637358869921808) (lf 11208302727) (lf 11208302727)) (node (lf 163831125213227) (lf 9372081014206750490710) (lf 163831125213227) (lf 163831125213227)) (node (lf 51132458688581) (lf 765688905285664780) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986913395) (lf 9076897070334237114436) (lf 7986913395) (lf 7986913395))) (node (node (lf 7527046286980976582794) (lf 9372080980121890029592) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703057) (lf 882794047180668942) (lf 7583703057) (lf 7583703057)) (node (lf 7718232147) (lf 6051225688587089690638) (lf 7718232147) (lf 7718232147)) (lf 14020102025498824769596)) (node (node (lf 5838675991) (lf 7896134291938117009438) (lf 5838675991) (lf 5838675991)) (node (lf 4094124077) (lf 945840589646340122) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 891806189405683732) (lf 16711885001) (lf 16711885001)) (lf 3424553)) (node (node (lf 1318945) (lf 9371765743541136310324) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 7748263089678137262088) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 6125057707475405668378) (lf 2105567) (lf 2105567)) (lf 3285391))) (node (node (node (lf 110510650499205) (lf 7822320286348798918672) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741897609229) (lf 88519813021704) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 1107962482066112524) (lf 121509793800333) (lf 121509793800333)) (lf 138555110105300)) (node (node (lf 96217938927759) (lf 9371720694350722990108) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987297813) (lf 141298250317844) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 7748398200965493506062) (lf 119311307530437) (lf 119311307530437)) (lf 2105599)) (node (node (lf 972878685320454280) (lf 7822230227550390878248) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091053) (lf 1157518573862993958) (lf 16980091053) (lf 16980091053)) (node (lf 999920078253867162) (lf 1107996566926999572) (lf 999920078253867162) (lf 999920078253867162)) (lf 3440961)) (node (node (lf 99517145063557) (lf 8043699252721969889338) (lf 99517145063557) (lf 99517145063557)) (node (lf 179226167279687) (lf 909801896485748744) (lf 179226167279687) (lf 179226167279687)) (node (lf 15705358530) (lf 9002776804577094483994) (lf 15705358530) (lf 15705358530)) (lf 3375481))) (node (node (node (lf 13624254603) (lf 6346382606463792283672) (lf 13624254603) (lf 13624254603)) (node (lf 12684992677) (lf 88520081440780) (lf 12684992677) (lf 12684992677)) (node (lf 122609439694991) (lf 7305793435686459179020) (lf 122609439694991) (lf 122609439694991)) (lf 136905775308983)) (node (node (lf 1187857) (lf 9150566931048665137180) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 141303619682324) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 91262015422484) (lf 65426781003799) (lf 65426781003799)) (lf 3178761)) (node (node (lf 120409073868939) (lf 7600869301964008489006) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325175) (lf 945849391041364010) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 891802890870751254) (lf 14832804045) (lf 14832804045)) (lf 3408201)) (node (node (lf 127005875364007) (lf 9372080998813587701818) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 7305604282303086018568) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355549855912) (lf 7231889378995314442276) (lf 136355549855912) (lf 136355549855912)) (lf 3473789))) (node (node (node (lf 95118293049483) (lf 7379508360984463310872) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015105904783) (lf 909815644810723340) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583965201) (lf 882783596853755918) (lf 7583965201) (lf 7583965201)) (lf 16712114361)) (node (node (lf 7674638256168252833928) (lf 8043591150937750011934) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 141300532297750) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568621101254) (lf 1107970178647539732) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3391773)) (node (node (lf 121508719730843) (lf 7896134300734210031662) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548473) (lf 1107994370789785670) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 1107978974740693014) (lf 14967070879) (lf 14967070879)) (lf 3424599)) (node (node (lf 97318121824393) (lf 9371909873022863589454) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486237360290627659) (lf 7748542312855034740744) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 138554573144236) (lf 9076689890457726533674) (lf 138554573144236) (lf 138554573144236)) (lf 7822104113566684741648))))))
set_option maxRecDepth 524288 in
private def p32731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1afc36189bb1356142c36289b908f61b0402285fd0bfe26f435a838f06fa18bc19382ef0cea17742e287c10f862d3c36986d50fb61ea434f86190aaa09a414f88cb12d220f404b8285051602ec7a3490b808a1afc3f385d50b7d1cc62e585be86df06144654245874e18fa022c731048a1b0c36085e91e9e18fc31585b90d7e179c36285ad0b4e177c2ee8045099e1104302890b13590116037862b0d7e1f9c1c2837d098e0aec18e805b06de00ec022800c86df050435f86c313761b044de86b50b6216b41c8838b027e0fe444381a505e6143c33a87c10f861b4c36a86ff0fb61ea41b7815911961f7e2aa832d02ed0dbe35f86c513721b044de87e70d6a26dc256854907861a7c4d9836f08e61862398c5e91e8a091635f86c313761b044de87310fbe18ac3168245136a179c2dc86c50d861b042d885df0bba06ec79686048fbf1f7c74c82448fbf3a647a647318d7e1b0c4dd86c1137a267c320862f1e9a091603786bf0d8626ec36289b90d8226f435a85ad0b4e3d3c0d88261129e181414c832b048a110439884d30dae26d43ef862d0a9a1a7a7a7c38b070a39c2485c6bf0d8a26e423b86c1137a154403786c313761ad42d38391070a3d64465808b030220f40d3829f057605640aa8f4b136e242c44385710a1e165c3c386d70de203a40528f4e9eb3154435a838506fa068c196869f0fc21b64382817702820c7415d4f5787423d562db87491ea71f343c64f458d7e1b0c4dd86c1137a1b142d885a7071e0e1413285ff0c0a16e42f385dd088a0e9c31f89b50c5a3d127a8c6c50d8216c42d380190bfe18142f384449e9f1afc36289b90b62167c1c7837d051211a44b4860b13653d3656f86bf070a169c1c8818511963d2c08688869e9716b41c8838b02753d1e35f87e70b4e0e441c583851e96019c0068adf030a232c7a382d11e913d2e5918a870d7e169c1c283910306232c0b68ade9e930c6c15a4f478d7e16b41c8838b1d5a00444da813f022a221a7a2cb63150e1afc1c783851672099411f894e9e8718942db4f4180c205a279fc05b00193cf601987130dbf1f3436f4ed58e3a3b541df4f3b871e0df4013802505053ce6030800c919f0afc0dc419b8d8a1b042f485fc82b70d5c0ad819a917b0aa40dd8214916f22dc191831f117922de45b832b119d3cde1cb83d09e6312247984f358b3e11aa799c37d0b3e066a798c3a707f13cbe28c84d09e470e54241857b1e563c8c2da84070a320eca53cca7714f20e4a796c3a70abe1112795c5570ab20eca55fcabf157a0e4a794c40708c91cf639e83729e47120c79185b49e4f08542e281ea9e4b0e541d84f099e121992791c3e108c93c861cb83c500191e2e02d80988db71b6c3c54f1f8daa1f0a78acf1502e11cbe3ee872e8e67154412284270e661dde3c487769e3b1cc43d687de94db0b8415d4a6b85520cdc0dd8a6d14d60e4a78dc2a9066e06ec1324f19835a3c2c2d683929e2f17142df4139835a04e278ac70506e61b643a14ac195822b0c1c94b3d967a2cfc1c94f13804e0032788cac715920e4a787c4011e1b3a4c10f4f0b835a04f2373c6e70fa21daa784c5bb0b92171c783c02900191f5e3c087d69d7316dc75c81d09e0b02c4781c7570dd31ee43744f01873217ac20c43cb872e0f2a77fc7dd0dfd3bf61b987ab0f5a1d0277dc7b90fa53be61ca83e307953bde02e824f01313bd636286c10d7e283c3048a089de709b41398a9c9de318842db4ed18b620e441c7808f01f5397e76883bc8eb71e043ad46cb8d96397a777c26704413bb613582209dd7399c5914ee982062b9a773c01d01a93b960e881b71dc73aa43894eb180b23ac2770c6c50d820ffc20d85fc8da31b443964edf880a3b7674982209db73a0c1de4ed98da21c7276bc71d07823b56368875c9da71b1436185dd0bbe0f4c0f683bd03a23b463ad87810e353b3e0098e6a9d2f3a5c2db4ecd8f721db2388c6d10e213ade36286c11d6d3b2e1cc801708620eca764c2650bfd3b1e0dc8ec59d521c92760c6c50d823b023bdc7810ef51de63cf87789d871b1436186c10d7e28a43178a2a9d8309442ff4ebf87c6177275ec26d04393aee2db8eb98e2a1f443c74eb7885e17f275ac27303a93ace2258b809d63005c0064eaf822e2b7a756c5ad0b4e00642694eab898e18fa754c7cd0e113a9e3e686e49d4b3a3c2014ea39c961db2750c0ef003a3a7e02c80d69d3b19444cd4e9b8c9e283274cc6c30d820b343204e978f2a3a5674884049d271cac748c7810edd3a3e3b785b70d9e1e52746c26d1cea38fa745c0591d1300940064e8788961014742c3c11d0739843b54e8188060e9473fc7691cfb1f343a44e7b8d861afc27986629cf307b40e84e778d921c5416981d49ceb1c9c364871503a139ce16a81d29ce30b4415b4e6f801e16f4736c0591cd700740064e6980b20032733c61f0b6d39962db83c11cc71e3c730c7d10ea9397e394821e9c9b16dc72682209cbb1ee43944e5b8d9639663c885b692bf1b0c360895f130618bc4c24e578d921c540ea4e55940a18245004e5389f2198a728ce3f1c9f16dc726c7291c971ee43c84e499c7e391e0ea8e458e4e390e3e887149c8309b457c4e3f84da088271ec26d03a938ee11c85fe9c73112c2024e378d861b0435f86670566190271ac2e50b921992719c26d1699) (ReplayFast.packedGroup 6 0xaf43204f5f80be00324a7c1b3129e0e8a7aec0ff10b13d6e36186c10d7e28b43278a1e9ea30a2c2358f509eb302ec05e8f51933a182c5074f4f85d20ada7a6c38f07160e141be801f1e313d1e179883c9e8b1b1436185e49dc71b1436185b10b5a0e3c1c5821507f217142ee4eaf8c5e3aba761c62f064e0b043eec6750e6a1f743e04ea387e60eba731c94f036d2d3e36286c30b8a081c2ef4b2780c639aa4f9c03d007e17924f8c00f0019268e73185b691db16c41c8838f009203fa46cc6c50d8617140fe85de912f16dc7518400909f3a6413247e98fd2236436086c50c0a1b0c40f81bb0bfa16e42ef47e991b2225c36086c50c0a1afc3f486c313e627d42d88391071e268c4dd862f150e207c12885fd038e179c47689f103f603fc52c884f01c22abc52dc061143b008c00649f196c61afc1c7837d050a2d3c136897c903f1b04362881f0c0927be1d089c1929e06d24ddc6c30d82190249bc6ff0fba1bda46cc6c30d7e27cc36089f511b218bc49b89a291b31b04362860504aa01bc35f89f10d6a16c42cf838f06fa17f42f389bb11b2022c42781a7053e11fc30c87af0db21bcc07480a5051211a44be80ab13d926ee35f86c113ea1ad42d3859f070a0df40d18555065a1a7c3f086d90e0a05dc0a0831d0a8227040a589ee927b1b5c3d549378d820e2c362860504c20e1447bc62b05a123b635f86c113ea169c2cf838506fa0c742a089c10d1627ba44bc6c10d8a181436186bf13e627d435a85ad07220e2c1c288ed01222364007813f11ee225c4d1850f05e620f43158901802a0b4247bc6c30d7e27cc17786c113ea18bc35a85ad07220e2c476809111b204fc41e850f112d23b636186bf13e61b044fa86b50b5a169c1c8838b070a207c00881c1134604fc0c2862f05de225c46c850f1079207e1c78385033609923f5c6c50d862ce410785e4853317042e28a5b148a0b5452040bf808a048423882eb0d8a1b0c36086bf0d6a169c1c88385017e18ac3f58939126a24dc41e867511621f0c0c286d50f52186414c829f11ee022c40f47eb817e18ac022812108e20f4c09287eb05d61b1436185ad0b3e0e441be819d033201844d98e9905760c6c0ae890111da12b427f8025001a24f452d82d5148a172c2ee493d8d8a1b0c1c78385001e09942ee89298d8a1b042dc85fe92031b0c35f882091db1b0c35f86b50b5a169c2cf84cf09f60e7450e869d8cea0f743e387ad0ec502fe022812108e204942cf839106fa02fc476869d033923b61e986c50d861b0435f838b070a24e449b89290c5a045c52c89010bca083c168469d86fa167c1c8819900c2011409287eb0d861afc1c58385056e0b4434e800d003a008c52282d514b620862e086648fd71afc2d6859f072e0e6c27c87ea8d3b00540e08f5088e31b1435f859f07220df423d847d08e224d442c8a0b0182067205fc5ad0b4e134c1ca82eb0d8a1afc2d8859f07220e3c1be869d017e067449a8299053a0a7c47b88ed103e03f407d807b001e1d8601b800c817f16b42d384d3072a1b1435f85b107220e3c05f8935052a0a7c47e881f017602d40068eb1002603fa05fc5ad0b4e134c1ce86c50d861afc1ee87630dae1f1c3b08a29052a0a7c4cd80bf10b51d862d685a706fa167c1c8819900c2134c1ca86c50d7e1ad41c583850cea19cc324876114363b0c27f89a7004a0b44756800c8ec31b0435f829505320a7414f87610c5e217405f899c8ec31afc1c583850ec202fc41b882b0d9a20823b0c6bf07160e144b0894d0d9a24f234ec39d0b3e0e441be87610d3a06723b0c6c50d7e1ad449a83dd0c321d843e287a88d3b0e7417586c50d861b0435f86b507ba1d843b186d50dae1ea43e38619145628a44dd869d0ce926ee05282eb034a1b1435f86b50dde1cfc075837310b20d2405f8998937306c416849b78d8a1b0c0dd85e4936b083c0e249b38d861b0431f49ad874e134a4d5c0690019267e1df8941874609a673e8752812f0a7c23f80ec808b011435f86c313761b1436085ad0b4e17f413480970a0e142c4da89ab074e133a465c52d1705221e14f847f0c310dc6193869e812f09a436286c1008a17f42ff86bf0b4e0e441c2899f06e2232c04b818486e31afc36189bb0d8a26e436089bd0d6a16b41c8838b0aaa0cb434f883d0fb60dc417882f30da6250444387a7027e1864025847b1355267e35f86c313761b044de85ad0b4e18ac31684d1136920f619685550cea1a7c3f3c7c106df1f743ed42698d8a1b0402285fd0bfe1afc36189bb137226f435a85a707220e14134894105e20a743f3899f0cea1f043e186d30daa1f6c3d486190b2611fc34f883d065a023c1b7499f8d7e1b0c4dd85ad07220e2c287813b110d1f9e13480450d8a1b042fe86bf0d8626ec4de85ad0b4e18ac31689b509a60e9c2f2474f9c9e087a367c5b107220e3c04780fe8d931b241d246c78d8e1c240dc46c98ea21c440dc42698d8a1b0402285fd083617fc11c86bf0fce1b0c0f682690c7e19042df84af098e0af40dd82bb060e17142e086cf0d911c4e77181d28d932c9c3648b3a8d9f06cc384870f0d8e1b3c389874f074a074c5a1494f8e1e242e3c0874e84d31afc48586c50d8201142ff838b070a09a44cf86cd83760b42364c1d30c4a1c5438c86c90d9a1f3c3dd86990cb2149426a84ac84d3)) (q (ReplayFast.packedGroup 6 0xe441c2800d00b6060441e88e4851f06947b340e78d861b0475540cb8d7e1b0c3628a291e96227400a8017019618ac179850f0d6a039c33a87c30daa1cfc3df86dd0e6e26ec0c889350176072c147804502420d2c16b40cb8d821afc3628a2b0d8628a42d685a707160e140654191832202e435f86c50fda003400b80151e9622743608a2b0d8628a42d685a707160e1406589bb0c561afc36186c514523d2c44e82f30a1e1ad42cf839106fa039c33a87c10f861b4c36a86ff0e7e0a3c15d81990d7e1b147a5889d034a01bc3608a2b028205543ef88e4851f02ec35f86c30d8a28a47a5889d05e606943608a2b0d6a0acc0eb89db13320c8c1a2837305260a3c42c808712b5039e00b800f0d8a1b0c2d885ad01cd0b0e5b88b7c853723942aa81131eea24dc0994191872201647b140bb81721b1435f87ed032202ec00641918d8a1b0c2d885ad071e0e2c00a800f002e0854073cf4507f2033e2e185de8197134c1688a131d5e269a05dc6c10d7e1b1451585a70b3e0e141be805d00b6017c18e854113b61a2c51140b98d7e1b143f68007019600dc0128023017602f44cc8a0b01722bfc5798e4108962c0c2f58233011e105205cc6bf0d8a032c7a5889d006e02e449a80bd141615d405d8999069e009401180a50d8628a4179850f034a01bc3608a2b0d6a169c1c883851f12048432480450ce61efc3e086dd0da61c1c37f818f028206044728555028a3dd44ed81130566269a01bc6c30d8a16c41c8838f01fa00e401b85e481971afc362838f06fa216414d80cb00560074010801f0076279423e80cf05162662067c6bf0d8a167c1be8391033a24d43618a291e962274179850f034a01bc35a8293014e03b454786ef1f121b5432487c30ce5032e35f86c510b23d2c44e871f0196279401780cf1472294436286bf0b62167c23584531415033e36286c3004629047c485c10bb9032e14d82c30d7e1b1442c86c314523d2c44e82f30a1e06943608a2b0d6a169c1c8838b070a1e1c0528023019e282c23a81911332032c49a857501ce0dac14b895b117a269c31781130cea23943df81810dba05047b640e78d7e1b0c3628a291e962274179850f034a01bc35a838b06fa03a437786f10daa0d2c07341918d7e1b0c3628a291e962274179850f034a01bc35a838b06fa0a4c07486ef0de21b541a480e78f860114339864905d1033e3c38023014a0a6c35f86c51e96227442c871f05861b0c51482f30a1e069403786c114561ad42d680cd019e24d44cc834f05261bc407480e70b1e11e409887e903223cc43838a130dba18b43df86748de31afc36186c514520bcc28781a50d8228ac35a838b0dde1bc436a86d70f861d0433a83730c5e0cac4d388bd12b51e1e35f86c51e96227442c871f0b5a16c41fc8f831e6a0a6c35f86c510b21b0c5148f4b113a143c0d2806f0d8228ac35a8a0b1e4226640558293154603a4228844b0de22a9c36b84310f0e1fa42a885969e430e3c1be87dd83b20a2a38fc00700021b1435f86c30b3e0e441be8025033a24d42e18f850bba286c7908123141602a4547429b8d7e1b1442c800700023d2c44e81a500de2514016829b0fba3d1438f86d50dde03b40738475014a282c7908f828e3f0a6c01686bf0d861b1451482f30a1e069435a86f90e3e1f0c09a8f8b03ea19cc0e586491f113e2e00380010d8a1afc2cf839106fa3c840128a0b1472067405489348fbb1afc3628859128a0a6c7a5889d005a1b0c51482f30a1e069403786b5003a008400f87dd01da1bbc36a86f90f863e2c09a47dd8d7e1b142d8859f08ea11ac50542c38d7e1b1442c800700021b0c5148f4b113a0bcc28781a50d6a0b0c3ee847908ea11f43f48a0b13ca3c847c78945005a04dc51e86fb003e3e327c7c0010d8a1afc0038f210d8228ac3618a290b5a00ec7988a130c5a18fc56f42c38d7e1b0c3628a291e962274179850f034a1ad4149829b052e26644a2895b03b20b0c09b8a3d0df600847c6c6d9156e1f247c5cf890c9219ca3eec6bf0d8a216400380010d8628a47a5889d05e6143c03786c1145616b42d3838f07163e2c015802f005a27944a28f8f042a0b0c04e87dd0c5618b44d68a128fbb3a6456f42c380560e2c1c786bf0d8a00b44a28f8f042a06c43618a2905e6143c3608a2b0d6a3e3445e89a70c5e1f741614f8f8d8a1afc2cf839106fa008c0ec8a8b033a266405389349f1b1b0435f86c51456169c1c8838b070a0cb4193832311ca269c4ed8181117a055401181d9126a2a2c05389989f17069409b80ed0df21f143774f898d8a1afc2d6859f07160df427f82e9143604940224f878a5a288a7c2c6c50d7e16c41c8838f079200841e38a0b01fa279442c802f015228e27c1c6bf0d8a16c41c7839101fa21642d6859f08ea11f423c8a0b13ca1fa4232843107f13e060a3854114453dfe2d683910716003c09f4f7d89ba286a7bdc7890df53de614a86189eef2d1c1368b5896872d541368b4296e329641ec8b70943b019450e4f75865a05e2237c6c50d7e11dc2378a0a86e318bc1b84f738b2e03a43c38f718dae1bc27b7c5ad0b3e0e441c5837d1e1600740ce4f6d8e0e063a3d2c7a50fc71f8c3834f6b80d600327b4c5c109fd3d9e09b893702f11ed63e887b49ecb1b0c35f85c70cc93d8e02d8f3280f701ec0064f61836e) (ReplayFast.packedGroup 6 0x68c0598177017602e43f685b107220e3c1d389e5053602fc42c82b301f6276c00e800d00a6018403180b503762c544cc821912b502ce35f86c500560d245098f4b113a1b045158555065a11d43618a290a1e0bcc0ba8113134e02ec2d685a70dfe1b4c3af834f0c561344269839d01661fa41d389e5017e0acc4ed868b1446129450d812308e20f72059c6c10d7e1b14515855500560d245098f4b113a1b0c514850f0b5a169c1a7862b09a6004c1ce87030dae1dd437f86d30f0603340d180b90fda1ad42d8859f07220e3c20d83af07ca141c039885901f600e4231800d141611bc05985970aea24d2283c5b10b3e109c231846e869f1c1436c87e10d7e1b141a74175834605d223ac6c50d7e16b42cf839107160df40a08199126a051c51186dd08e90d2606686bf0d8a169c2cf839106fa0d240a081991f0224d21a4c6bf0d861b1451486c114560cb42aa85ad07220e2c28340cd8d821afc3628a2b065a15543618a290b5a0e441c586f102820d2401580cd1426141e23a850703460bcc08a8175826e24dc0ba40cd86921bc436286bf019a288c29d8069017616b42d384cf0d8a1afc3f685ad0b3e0e441c5837d0026003400e8021033a13e449a8a1b024611d21a4c6c50d7e0d242b68a1286931afc36186c514520e3c1be838507163c6444e82f30a1e1b0451586b50c5a0d2436987c10ce915b635f86c5071e0df41c2838b01763c6444e85b1072202e407f88590de20334511853b00d21fb42d6859f0ada00342b8858f005a251438f85d509f21c1c50d81231269163e35f86c50b620e3c1c880b901fe21642d68a351f1601cc79887e88ae31afc362838f06fa0e141c58f19113a16c41c880b901fe21642d6859f13ca00bc38f8a5709f23df4528456d8d7e1b141c7837d070a0e2c05d8f19113a16c41c880b901fe216437880cd144614ec0b589e5005e042452b42c18e920e920b5c5ad0b4e0ea426740cd8de201a436086bf0d8a28ac196816b0fda1b0c51486b50b5a167c1c8838f07160e141be85250dee16342c7856f0ae215b450589351436067405280c101a2033422e8859133213e427f82930c92059c00684ab0daa3c6444e82f30b8219cc33287c105661b4c4d387350c5e044c16046d583461afc36186c514521ad42d685a707220e2c015801301d604ec26986ef113a18ac36a82f30f8619c237bc5250de201a40b581670a4a1bc4034814101721b1435f87ed0d8216b42d38391071e0e2c1c2831b02761bdc44e81151426179c20b842f09a63a6476447078b3e0df41c8819d0d8a1b0c35f85ad1ede0094011889d09f2198c7c446f781721b1435f85ad07220e2c09d8a61113a1afc36186c514520bcc28786c114560cb42aa81a301721ad42d88391071e05d437f86d30dee1e0c09b8597005603947ae46f18d7e1b142d68391071611d405d86bf0d8a0df42cf83910332046c49a46dd8d7e1b141be859f01760e440cc89350b4e048c50d84a50a7d109625284ce88470e141c7826501971b14360860481771b0435f86c514560cb42aa86c314521ad41c5838501761b4c3ed80cb06e21a7c47b89a6819702ec36987db0ee61b0435f86c514560cb42aa80b90fda1b0c51486b50b6216b42d3859f07220e3c0658011084a1a7c315862d14261b743f485fd0bce134c1ce83e508c6282c2378423084e0ff40398a2310b2150407d80391e711b7636286bf0d8228ac3618a29065a02ec36987db0aaa1ad434f862d142618ac21285ad0b4e26b223ac13b113910967a2820f01950d2e032800c85371b1435f80df00e2256c00881bb1e96015a065c0bb0da61afc36284250c560a6c1a586bf0d8a02ec36983490196284a14dc6c50d7e0d2450985b1071e0e4405c80ff10b21dcc3608a2b0aaa16b42d3829b09a60e741d387e900e611e421344258d8a1afc05d86d30fb60d3e3608a2b065a155435a869e85371afc3628391071616b409f889d0226269c2d8838f017203fc42c89e51e8a0a6c0dd807112b50d2e4f286bf0d8a16c41c78391017203fc42c85ad071604fc51e802f11390d2635f86c50fb61b04515832d0aaa1b0c51486b50c5a1a7a14dc6bf0d8a16c41c78391017203fc42c85ad071628d4017813f1139032e35f86c50b620e3c1c880b901fe216405d86d30ee61bfc3608a2b065a15540d185a70b3e032c1ce83a70fd201cc23c8177084a05041fd85411f0d032e35f86c50b620e3c1c880b901fe216405d86d30fb61b0451585550d8628a435a85ad07f2170c2ef8a6500e2256c0dd8371134d02ee36086bf0d8a28ac19681a301721b0c51486b50b6216b42d38391071e1bdc3e080bb134e3d2c44e850f05e604d4099802b022a03fc5098859005a00bc4a289e5032206c40dd895b00e20a6c06584d285370a5c1ce83a70fd211e439941918d6a0e2c1c282d1019718ac33a40bb8d7e1b0c3628a290dee02ec7a5889c81770bbc0d1850f022604ca05cc6c10d7e1b1451586c3145201bc7a5889d034a143c17980bb134e064414d85a707220e140c086bf0d8a032c05c87ed1e7d064636286bf1e9622740c889350176269c06580b90fda169c1c88385001a016402d8349030223921a4c1131576062454542d78d861afc71a40bb81760e2c1c288d905a218ac06580b90d7e1b0c3628a291e962274179850f0d8228ac3f686b50b4e))) (q (q (ReplayFast.packedGroup 6 0x1ebc443409782d6010c0208b4f00561b0435f86c3145a1fbc01c838f06fa01bc04b889f008e012c42e8947034e0a7c23f82f101da1bcc006878900ba0164390828303ea3bcc4ce409780de05ac015862b0d821afc3618a2d00721ad40d282f30a1e19d43e187c50dde04bc04b885c825f1b0435f86c3145a143c179816b0056069431586b50cea1f243c486fb026a010c1f586c5072216b42cf837d01de01240ce85df1272170409184ff143d010e020816b169e1b0435f86c300721b142d8859f071e0df42ee85c300863d2c02780ef1ea1010e36086bf0c5a05ac36286c30bca083c36086bf13ce0104015862b145a1fbc01c86b5072216c42d3838f025e0bcc027858f01f60e74006806300ca1114211404182d618ac36086bf0d8628b401c86c50d6a010c4f385e50a16010401e889f10ba0bcc1a240438d821afc31586c3145a00e435a8043007e227c42e82f30a1e0d1633a87c30f8a0c7e3d4888682d71b342d885ad069e05ac1fc83a9136505ae1a786cd0d821afc3618a2d0c560e441c585ad027e227c17986b50a1e19d43e187c50e7e1e140d28039071e02cc06780151376085416b863f02d611cc09289bd0566075c4ef899d052a0d141b98321063e23a4048895c88e700e436086bf0d6a0f0c2528a0f144e11cc2b785970a96151c474809313e90d3e36686c10d7e1b0c516862b07220e2c2d6813f113e0bcc35a850f0cea1f0c3e28785034a1fbc01c85a7070a1b5405983e3069e0f0c50784730c7e133c2528a27001a15bc02d85970302152c474434f8daa02cc35f86c10fde16c42cf834f001a017c02c84688dab1b3436086bf0d8628b43158391071616b409f889f05e61ad428786750f861f143d480390d8a16c42cf837d07f2039c27c863f074e27d423b86d3024a26f417485c50bbe075c7bc899c8da71b0c35f85c10cc51b36361838b0d8a0e3c2f285dd0b8a3a6410a469d89fe0492338c60b133918b61c885ad071604ec44f42458d861b0412245d585e20bcc4a3804b113d163e23d850b0d3915d679f81808ae3199c092440f824a26f2113c5c10b7d02e62d8859f08d102ce05c80b3072e032c20786c30d82089c31f4475872e004c1f283ae881f16c42d384450bce103a092c6c10d7e3d6c0928a1e817302cc1cb838f070a02e423a82648adb1e2438243d19eae2dba1a7c3970b860f42067c6c50d86033a05cc0b901660e5c1a78475801a07044dd4125824a2c3a1a7c397103e17cc398839707160df418d85bf0576171c17442278756003205cc37d070a02e418e83970b8611d411385be82a30d3c47188d102a222c21a7c34f121e051c4eb40b9817214a62f48507872e170c2df40b981720e141c78e9904ca169c36286c10b3e1504302840b081d02e62d383850722060c35f859f06fa3a64294850713ae02e44684507870a3a642d38391030602cc1cb86bf0b6215b4471834f08463ccc283800d13660eac222456d8d821afc0a5868b11d114a61c2838f04ca1b0435f8a69162a2c4411f856c8a0f0e5c22e85e7083102e60a38199121d02ce1c783850172018c42780b288e3182c4e440c98b4e167c2a040b38172019403185a7070a0e440598183000618ac1cb86c50d861b0435f85b10b3e0df420785b90c7e18142228f2d0a820c7407383cd016e032405f84710ae2141c5408a7514d22a1410c852913ad141e36186c10d7e1ad42d683910716141c09f807110b6217442488050a163d1a2b8c6c10d7e15b64ae89590d162542283c5ad07220e2c09d804e881f1b1436085fe817302cc36286c10172141c065840f0bfd141e03684758d8a1b042f485fe88e300e436086bf0d6a204445b847f053e11c43ed86d30f4e1862238c6c10d7e23a435a85a70b3e1a7c2a4854111c511be178829b9dfa186205cc5b10b3e02e4035846905350d3e0a5814512650a6e1cb86c50d86170c2ef83cd07c60a6a1a4c3970e610a6e2d885a7088a207c0dd89ba82eb2c4c59f80e5861e087a05fc6c10d7e26744c9868b12e502ce05f80b2819b03344088077105503360398075117d02fe03480670b62018436286c113663cb405f80b90bfd02fe1cb85b10b3e16e423483cc81730e3c1c2884e80731b1435f85a707220e1405c8039030a239205dc0611d1100e605c86bf0d8a16c41c8838f07160e141be80bb007203fc78c8859113a02fc3f48073146a04c453040bf8d7e1b0c3628a29071e0df41c2838b00723c6444e85b1072202e407f8859019a1b0451580bf01ca18b43178a13134e3cb44f28f45005e28d403886cd12b5039605f86bf0d8a0e3c1be8385071602ec01c8f19113a29640988ade817f16c405c80cd0b4e111435f86c30d8a28a41c7837d070a0e2c05d80391e322274179850f072203fc42c86c114560cb42aa81a30d6a16b42cf862b01ce1a7c3ed86d30f061f04338864909f6286c26f84e3150a295c072859680731b0435f86c514561b0c51486b51e96227428782f3007218ac41e40b39d32207a01cc1a30d821afc3628a2b0aaa0cb40158349142611d40598177019a02e43f685b10b5a169c2cf8391071e134c00980bf0fd20ebc03983e510b203ec01c8463001a282c0308b1d08962c6a05fc6c10d7e1b145158555065a00ac1a48a1308ea3d2c44e86c31452143c17981750b5a169c08989a707160e14269801305a2) (ReplayFast.packedGroup 6 0x3afa092c9c10745010601b8125155e0104207412f84ca11143024125808e0e442d6838b025e0fac09e86c10d7e227c35f86c10b620e3c1c88047025e0fac07e885d0b3e0e2c1be819d1272029c054899d141e0f0c50f86d30246049452089bd005a0ba40eb894682d700dc36086bf072216b42d3838b070a0b4409f840f09a626a444f8adf022e2852097c6c3008e1b140974041808e1b0435f86c30d8a0e442d8838f0082217407e83eb025f170c2ee4041808e01041f586c10d7e0104015803908fe011c1da86c3145a1ad44f3850b07b604bc3b2407f8b8e39ea020c047008200dc36086bf0fde16b42d3859f00fe01bc00a80cb13ce05ac56f83e309a62b3450a84b315ba0034255816f80b6017c2a0416b8d821afc03780cb13ce0e441c585ad027e227c0238041006e169c0c588e9022a28541f184d281971afc3608391071616b409f889f006e1b0c5168039005e0a3c52c8423147901fe35f86c107220e2c2d6813f113e06c402380370b4e0e140c2816f11d204540898a151352134c03f807112ba06ec067407f873a1b0435f86c3145a00e41c5837d146a0a3c01689e7128e0e9c53580ca808f0e3c1be86bf0d8216c42cf846b02d60a2402380410fde1b140068225045a17fa025c5ad0b620fe436286c31dc61792023c07f0d7e1b042d8838f0722011c07e885d0b5a169c1c58385027e061444f88e903ea0064025816f94c228f40708a8a810310c402f809a80ff1b0435f807f11d201bc2d8838f0722011c07e885d0d8628b401c85ad071604fc44f808103ea0e7414789e7058600b44a3816f15160d3c56842c3808e28e41a78a50851f143c23f829f034e00bc07683dd0dea1d1c3b341f58d7e1b041c8838b0b5a04fc44f80370b62169c1fc84d313ce285401781151479020601b86c10d7e16c42d68017002a0fe420782c313cd01fe02086c10d7e1fbc03f800d012602440ee895c80ff1b04362807f010218120c5c6c10d7e1fbc1c885a7070a15d20b7c0370d821afc1c5838511d204540898a1513520e9c16881bb0145012e01b86c10d7e0e442d3838b070a061416888e9022626a2023c6c10d7e1b0c516818b0baa062c23983f3008e1afc360802b03ea1ec43a387230f561eb43e386c3145a1ad40b789470096083c44f850f081e19d20fac0390d6a18620b7c1f5039605ba0eec6c10d8a08e43024047805600dc36086bf0d8628b401c83910b6216b42d3838f0b2a164c23f847710ba27d407d8049008e023c046806f128e227c4ae88e905e20ca4147811503b911ce01c86c10d7e0a7414f8947009221721a7c6c10d7e16c42cf8453069d108e01b86c10d7e16b42d3839d097607720b7c5b10b3e0e3c1be816e881f00dc36086bf0d8628b42d685a707160e1416884d3068b26a43188a1483171afc3608f4b113e279c01586c50d861794107818b0d821afc3618a2d05e600dc01c86b50b5a169c1c5838505a226a41a2858f15be0e7408b81dc83171afc3608f4b113e167c1be8391033a24e44f3802b006e1fac577818b15290d1636086bf0b3e0df41c8819d12720afc55b8a8b0317062c1a2434f88d6283a1a2c1a10d821afc3618a2d0a1600e423d80370d6a16b42d3859f05e6048c50f84ff0c9219cc3e187c70f921f143d687890f0a1d8c37d859707ba04dc25c839d03bb134c50a40418b3e0df4020801f004216c41c7816f88d60a2c0b540418d821afc02089e7072216c42d6859f071e0e2c1be80fd10ba05bc013813d033a227c49c802f1472029c145899c82df16c41c780410d8a1b0c2cf837d0bca11ac3ee816b8d821afc5078671007101060b586c10d7e010450741358f5e010e3c486f28083000400386c10d7e00e436185ad0b3e0e3c1be860b133a0a2c7a681dd003e009c44f89bd1e121a7201bc6c10d7e1b0c51680390d6a18ac0208f4b113e0694179850f0cea1f0c3e286ef008601bc09a803710ba0a7c23f80ed005e00b44f3894702d6283c790867082d716c42cf83c508d504d6021806f0d821afc3618a2d0c5601047a5889f05e61ad428786750f861f1437781a50072029404b8f5910b9025e14f847f01d1010e36086bf0d8628b431580411e96227c17986b50a1e19d43e187c50dde069401c83910b5a169c1c58385030a23a4021885d053e11fc04b8135014a009401180e901d601c4039802f005a25744fa89e7128e22f47988642826b1afc3608041008621747a5889f026a05ac0708a8b02622a3a0b5ca610262299209ac6bf0d820104021885d012e00e423f83850b4e0e440c288e90d8628b43158f4b113e0bcc35a850f0cea1f243c486fb0f861f143c281a50b3e0df451c8a35147a04d40b78597033a062c49c409780720a7c35a86c10d7e1b0c516862b00823d2c44f82f30a1e19d43e187c508fe1bbc0d283910b62167c1c7837d0056008400f801d01d60674235828b1272283c056899c80870e442d8838f01fe007407d40418c561b0435f86c3145a1b1435a85ad0b3e0e2c1be816b169e010c1f580970082227c179850f0cea1f0c3e287a9068a23b42ef85c109fe0ba4207434580721b0435f86b5110e2172020c6c10d7e0e142d38391012e061447481a302d6010c020802b0d861fbc2d8838f008e217431f800d068a01c4039895d13ea3cb4035884e868b00e423f829f0d6a03b4379812f8f12)) (q (ReplayFast.packedGroup 6 0x17f4222841b0472015c1be847b04ce0a1410e85c90e561ca43c087b90ede1e44201852d065111ee030859f070a08a41be831d07221b1436085b90bfa106c11c8057000e11cc3b787690f021f3439586e5043e066406d80df00f20c3c534447387f6169c2cf854108061004207c40f084718343058038881f1b1405f86070d2225ba1eec26d02e90ea61d484010896170c55143a98452015c3b6876f0f721e043c8872b043a3bcc54c85c91d322acc7338aae86532c942938e671642039c591422980d6169c033859f0a820e440318f33070a01740c1838f0b6203ec35f837d08d20ca458e8aa7075208a414583db82a217243548b8887531b1435f83a907b62d2c139882f105a181c41843db8d7e172c2e48b771712114c354885287531b1435f83a9015202ac47d860711f90ca603585a700ce167c2a080630652113c35f838f06fa2a44225852d1546172c2e3828b15661aa401c860b13250ca6035859f00c616c4234806b0b4e019c2cf854106510ea61a780a71186051c4c0434f8d8a1afc49289230c1223e2194c05d00d6019c2dc86c30d7e0e2c1c283290a5a149c590834f01ce2c8c1d48037141a18bc4d28ec105a10ea636086910d0e3bd44e3822913090d3e2968a690d8216c42d38445163210843f4868713d50ca636286c10d7e28045018a050c121a244c082291385015e2dc86c50d82015c2fe842f08362d741948a9d089e10043b687b90f223bc45b180e7068b2d840828ac886530e3c1c2838b06fa018458a81031e210c7e4ba89e30c122782161c4090bf9015e5aa86bf0b62167c1c7838b070a0df42e185c50b820a145ac8b3d16ce0b0c53a831f16ba019454e846b1de6114c02b431f8d8a16c42d3859f07f6112c2108463088a27a43f4860912f50b0e35f85b10b3e017c02c8b5d08d22a74779844f00af1aa44c3405580ae000402a4299855603ea14ac61308020a4e74887a0845b259c74e898a83bb12047944185891215642da4179892203ea0b5c63d0ac21a9209fc1ab030904f60098ea280830be402040eb8a26160424185b48197032c418829510b1032e14f8293133102360d1832900e205e2025c6b90a9a18cc34f404780be104a020c517027500de35f86c10c5a011c02080cb003a012c031822d006e1b0435f87ef15be0034008840e808f08b401b86c10d7e0e442d685a7070a134c0468185008d032e35f86c10b620e3c1c8808d01fe21740d3822d0d8628b435a85ad071604f444f82f30a1e032c3e287c30df219d407589e7005e293c211813681d716b42d8822d0d861b141fc85c30bbe1afc36085b107220234116838b0b5a04f444f83f9008200943618a2d0d6a143c17980cb0f8a1f0c33a804b00c61fbc09f80eb001904fe01285b1071e0e4407f80630b4e0e2c10a827d01ae1174222819a81d700dc36086bf0d8628b40df8ead0689032e35f86c10b620e3c1c8808d01fe217401c86b5063d012e11680410d8a1b0c36086bf0b6216b41c7838b06fa012c00e802500460fe44f38285133a17745a18f770b820f6417482991379012e02580eb00820164161408d81d6010402c86c10d7e1fbc73586c10d7e00dc2d6822d0b4e134c50a80eb008201643f783910b620e2c09f889f011a23a408a800d159a28f401283f915a20f644f3408d806e1afc36085ad045a169c2698a150d8628b41a78631135205ac075804100b201bc3f785b1001a00941fc89e7136e032c4ae885d011a07721a7c6bf0d820e441c585ad027e227c01b8a5915be04c458540eb845a003c00a816a809708b401b86c10d7e0e3c1c2804b01d60044132840f12ba2ce4543823f16c503ae2d385b1045a03ac222804100ca012c00e82c38d821afc3f7800c81d71b0402586c5071e0e1430282650bfa16e410786c30d8a177a025c6bf0d82012c4fa85b1071e0e4407f885d034e08b402080a500721b1435a838506fa181444382650bfa1ebc46c85e70f120a14379899d012e2d0c2108b5d04da2d2a025c5b1071e0e4407f822d00821b0436285a7070a0df422280650bce012c012845d01ae0a1446c8ec8809700e435f86c10b620e3c1c880ff10ba11fc14f81a7045a010405286b50b5a0df41fc804b13ce221c46c87af050a1e244ce86f316863ddc1ec80ea845b010405286c10d7e00e436286c30d6a0e442d885ad0b4e0e3c1c5838503160b0c116805900c2018c0c188e903460ea407f885d053e11fc44387af0f121bcc075809700e627d41a7813f113e00bc08a89e71e6228521d4c3f30bca177410785b91d910d3e02082c3045a0164530803715be1b0435f85a700c20e141c8818311d2018c0c586c3145a16c42d6838f071603fc09f8a3d10ba227c016802f00e601c44a389e713ea25747988f1b06890b0e01b86c10d7e1b0c51683910b6216b42d3838f07160e1400980170032061407f82d1027e23a442e89a9113e044c56f8a3d0c6200bc50a83a913cd08b636086bf0fde003435f86c107220e2c02085ad003a04f444f802303161b14361837d045a0b4c17485c10bbe177436981ed07a61354161834f051e2bcc0988a44869f2bfc0988a5085872b0c568828f9daa074a116c6bf0d820e441c580410b5a007409e889f03161b0c4de8571044b1b0c35f85ad0b3e208427f41f584fa08da023ca15022a23a2020c0470082062e36286c30b86) (q (ReplayFast.packedGroup 6 0xe92367c5a70b3e150420380570b7208cc02b85bb0b721b14361841501ae27cc36747318a5a1012394c5c10e511cb672a89808e532a8c35f85b10b3e0e3c1be8ab30de21ca455584db051611ac3548175084626322b7c6c10d7e15bc4e547298de22acc31280b900ae16ec2dc838f06fa12b4292828b046e1aa418387238d32396c3e947218c5216da383c7b90f3618522c9c5750b262e022bac5750e0d1c7e50689830c12281a0bac6c50d7e05d44bf4705935e1bd632689fa8b272de426f8afe8aeb136c2728b06818f042c5c640b9871e0df40638593153a02e42e582850aea1bd205cc5c10b8a2d9c354862516b21afc1c7838b070a0df41428b3d0de21c7c16980b916c2136c38240b9870a0df437780b88e3f011416a8af88b2717142c94707971a137458747058072263432c860b0f7a1bfe3ad83c08de316b42cf84fe8b27170c2c945758b8e015c2dd85b908ba00942ba84188b2717042c9463195e613745a6459386fa0e2c174838f06fa0a1437880c70b5a167c27f8593045a2c3c31886ef8b7614ec25645938b3e16b427f85bb0d7e164c7bb842304da1aa457986ef09ca27fc20384ad021238ca37dc62917191be6136854c8def1c543e887271c76087237ac0570722167c1be845d004a066406e46f18b8a1bc2379c72d0d321cec3ec46f18b820df41c280b9863a0e2c05c46ef8b721b1436085fc8dcb25cc303896e8dbb1e4c2db46d985aa2bfa318c109171904b675d81d2818f031c54e85c50b82015c2dd85b90d8a1b042d885a7071e0e1409680250bfa17fc0068095088a0064132412d96ce0e3c1be838b070a2cf45ae85b10b5a167c5ac846308962be427f82e905aa13944d740c78b721b14360812d0db2172c2e480c71712189435485ff047218c436e81df0b6e1e443dc872904360c1c15d46dd97122ddc35f85ad0b3e2c0c27f84e5131918c65c48b770d7e16b42cf8423160613fc31846d98b822d2c136838f06fa0a145c485c30daf16b42cf838b06fa13fc174822c825b170409646d592de1a244cb46cd8d821afc34ec987130a1a243438ede825b1714096467384421ca43dc87911e8519c63548614845b1b0c35f822c82eb27fc30489f8825b05d436186bf0b6216b42cf838f07160df414285c308c613fc1748671025a08b611686730c9a192c4b246738d7e1b0c11680450c9e2632096c38b06fa0ba42cf85ad09fe1b0435f8eb3161e258c4c3898512fe1a1c09683291302057447c46718b3e16b427f86bf0b263ddc13684230d522bcc318c4e513fd18b63b586150bab1f443cc459384da2d422c7ced703a915d602b80dd02ba0ca22b8c5bb0b5a167c27f84ac81cf2e3c5c680e716e515be50b86891431153675d81d48a8f1e5c2db44b98f1e16da239c6910d1600da194c38b06fa02e2161c015038905d62d3859f071e0e141be831d0a8205d41948b5d162a14b423985cb0b8e0a141618b6688e72d7436086bf0b62167c5ac8463089611c60628a050d12280a194c5a70b3e15041c2837d063a0ca41c7837d0b8a170414282c317110ca61c2837d063a16e436286c1071e17f42ff841b0472087439587810ede100420184730a5a0a1422585cb16350b0e35480be8453106c20141758b4e167c2a0838506fa0c742dc817516ba2c5429684231dc21db43dc8791045207844e142298b62167c23185c71e862d9a0f0c4230d7e3bd43448a0482eb099c1c2837d063a015c2dd85b90d8a1b041c782290bfa17fc20d823908e61db43b787b90f021e44395821f04da05d42e483291d32099404a800d03c20aea114c5a70b3e150458e830f04da108c5a580c70189056e2dd8017075d031636086bf1386272434389c681730ba415d40578b721b1436085ff0452015c23882c300d2031413780a501720e3c1c885b100b603ec1be82890b721b1436086bf0b4e167c11c821d0bfa1ca422287b90f2212e42e08b890d52261c41880bf0152056c47e44b980d2169c2cf853d01ce3bc45c2447b8c0e20bc05488fa881f252c30389488587031405285b90d8a1b0420782c30171103e23d838504520df418e80c5014a0e3c14486c1097202fc207850b930a1a244b5440f817e1b142078607131d12e611480c504de015a23dc5b90d8a1b042d3859f0a8210342fe4471925208a406280570b721b1436082390bfa106c23883dd87ba1002238c44f01890f763b787810e560f6e137821c830709bc11040c78b62167c2e58462818b0f7403280590b62169c114838500c203141ed8b1d0722060c06386bf0b3e0df418e854102a2118c35485c717110f7606283db0b721b1436082c3154d0f6e22385b90d8a1b042d8859f07f602e403084630b9617fc11480570b721b1436082390bfa106c200876f0f021cac1ee821c86530c3c7758b24818b0ca423d806500c22c742d38385072201640c1822900ae1afc2cf838f06fa0c742a08471050a03141ed4471963a0c3c2d3859f0a821b0423886a9171217245a5826d12da1a1c4b844718d7e00e423880be88f70ca4553806915220e4479985a7070a017c0c182290b721b1436086bf06fa17f4206831d02a21aa42e08ab2865316e436286c1065217fa1d4c1fb03890ca62dc86c50d820ca404185fc865308e411485b90d8a1b041c7838504ca17f420d83a900c20fec2d885a70d8a1b042dc838f0452) (ReplayFast.packedGroup 6 0x7d603181f48eab019c18d82368ccf3a3c20285250eaa12b61cd84ac869b0d3436186bf0ccd1a6634c87d70edd1e1e2f4825504691d9655984e5151d1d7e3b1844b154d1d5626a8e648e8f3a0c20247398bd61bc237ac27d004607aa378c5ad0b3e13dc2d884630b26169c2cf853d0d7e1bc42b7844b06362e2439486a914311bb618d853e8dd71d4c160c7cd058111c64a083bc818b031423984708dcb17a42df46d780721b1436086d688e31b0435f84708daf27143448a0883c311cc0f046b580ae16fa337c00f1e7d194602b86c30d7e16b42cf8e528c6312cc1d1457185a613542c7434f81621cec37643298f021baa16cc4e5078102e65b3826f0a15015e2e285c301720d3c2cf85b1014a11ac19480570b7616e433786c10b721b142ff8385069e0df418e82b905b218c40dd8764869f015c05c80a506fa0e3c14585b9046616ec2cf85b108d60d3c3b184151da215c411b831b0f110d3e2b880b9014a0df41c7828b0b3e16c423582d903da1b0435f8987130a0d3c2e08b510d0a3ae21a7c571017202941be838f05160d3a2b8c423017215c42e0827316a115c61be838b0c920ba42b8464b924a029c429457180ae02e4052837d071e0a2c2dc82330b76167c2d8846b0b4e08dc18d86490ae2150420a8ed107223ccc2d684ff069a1b0c35f875f0dea27fa2b8c57106510d3636186bf069a3a6c022434d8c9619444d842d98b8a170c16c83290172029402b85bb0b7216c42cf846b069a19be3ba86318b3e16c405c80a508d60e3c1be82830f0e1d8c2e0834f0a172e243668b66869f167c2d880b9014a11ac1c5837d0c920ba436b434d81720b643c3859f0b620294235838f06fa0a0c36086bf070a0c7428580b9069e0e141be831d069a0c3c2298b1a869f114c5ac434d8f0e0e3c1be80a505061b1435f86e485e30e442d8838f01fa003c07d42d98b8a02e4052838f06fa0a2c2e1863105b217045a842d98b7202e41a7863100ae08dc05286c50d861afc35a83910b62167c18d8f3308d617042f28b81164a0f4c22983bd130e260c49d88f90c9e1d541a682f103120b643e887390f1e1d1c77887cb0cdd1e261c880b9014a3ccc36286bf08a611ec58d8aff031223f2318c5c30c611dd629d84188daf258c36186bf130e19344c146318c62192436b46318b860d3e2cf85b10172029423580570b7208dc1c8831b1e661dd43188b13069e0624579477584e602e23b9c79f0f751c8e3cf87d48e430e2c1be82e88e3b075438e873b0f4619c2194c5c306511c56010800c865317141944705803e003237bc831015223f2333c70513fd0ca62d6859f09f20ca2318c453168d0ca605c83290dee1e1c052837d071e0a2c2cf85b108d61b0c35f866705a61e2431881d50e3a1c5439d87d10f2e1c9c391877308a61c845bc47738d821afc285c50b130d1c8e05c859f0b62029423586bf0d86199c1838e3705661c8c4af84531dda2d62391ceed16c518c63188b468def167c2d684f90172167c2d880a508d6015c2d385b906fa0e3c1458237063614fc78087630dee1c8c3b98273168d1dce13986308e471ca44c046f78b3e16c4052846b0ec605d2194c0b9014a16c42cf838f06fa0ca45c08b51171a1bdc141846b08a61b0405c8b6704d6261435f89870c521a247278eec8def0ca45c080b9014a015c2dc85b10b4e167c1c7837d08d60a2c11b831b0a7e3c0439143298b5a167c27b80b9014a16e436286c1071e0df419482830f0e08b416987910ee61dd437b8eb48f23167c2d880b9014a11ac3c4c6c50d7e25fc4c4860713191e1e139826f167d1dd65a384db16991dce5b084db16b11db61e087679cc21c9a3b2c5b90d8a1b041c7838504ca10d42fe43298b5a167c27b80b9014a015c2dc838f06fa0a2c11b831b06511d8e227845316ed0ca62cf85a70a7e02941be838f05160e2c174832904e608b236cc6d9168d1d7e41c80a7120d02e62e280b88e9306e4384c5b71ea61c220cdc19b0a7d02e62e180b88e531ca44658b208e5314ac2938b1c8653167c2d684fb0d7e2c4c5a88af306522d32063c6c50d8200e4510868913a102e605c87290b82031a39fc3c10c261cd61e887568e5b00640e2431f8d8a1afc18f46f18d821afc4fe89ff0d0e27da327ce5f03a915be36086bf0ade11cc4e78687139915d6383875687a31ee43cd43298d5214ac26f8a1883370c6c19440c78de216b42cf819b09ee015c2dc86c30d821afc2d38237060e0c6c29f80c717022de458d86a90c4a14ac50c8a250d32193c3e980450f720acc3c886411de22df2063c19b00ae16e411b831b0b3e169c29f82330aea031c02b85bb0b72167c2d3853f082e106c780844704723b0475b86250d8a1b0c396810b166e0f441e985b70bca1e340f687cd0e1206d2396cb2109b639922bac5ad0b3e13dc2d8838b06fa118c39182e90aea08b421181748e471b1435f8b89171a112c293872c818f031c592419b83361bc6194822312511b3e31286a90e45066e2dd86f1095a015c2dc838b06fa08dc18d819b0e6a0ba457f8b81168e0b5435480448337015c2dd800d0d9e066a39ac5bb0de212b42d3859f00ae16e411b831b0a820c1c119852509521b1436185ad07160df400e82e9056e22f42f283d31e62105422383bd0eaa1f443e787350e6f189435486988e6b3ba459247339eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x261c1c2837d0d121a1c4b58981063a057c006495588461b1436186bf132a181c4cd494d8d861b047b0412f8d8a1b042d885a7071e0e14097440f92aa103c4a6495588461b1435f89550c12255a504c5e700be10d420a49798bce0e6435a4977803e079a18fc6c50d7e0c7c21189770c0e25e237dc6fb0bce066c02b86c50d861b042d885ad071e0e142ee85ff0bfa177c1fc8435041e0992503c23f0f1909a613483bc940b179c20a4a038aae1502500c019075d27fe2dc83e9079e14542ee49fd804e07aa4fdc5190a220f2a4fcc1011ad127de1e985e093eb0ae415b89f3860e0b4c72449eb81ba035415280fe93d30c1c78749e789b60f024f2cd69020234424f1c4db10412786225840092cb12bc4b249c384d6270a4efc4af0951276e61081011869274622383c0939f36bc4e6c1071ad1272e1cd8f3e93930e6c79c49c7866e0a841c949c5859a07224e1ce590972397472189c1843a08e44dece79038926de00285be936739642db8ecd0eb6256a38cc7730e3126a62e289a8936308e410f49af89b60efa4d6c485079926a60fe81e6934f0b3415b49a5802a39a24cec20f07d6178242cc8590ee1266636887a28f7b3a443de498d8b860f324c5c44b1313101429284ad12ff1354410482f87e620ba4bdcd0502023572051c0a30006027a4bacca5020e324a4b9c1011a5d25be17d868292cf10144b2c5250955257e26284aa92bb0f4c0f689ee92b711343ca46cb8d961c323cac7950779256672c85b71d9a242c20189518a4a12ac25783a492970f8c1d74949820234023ccc3d30f31251e647810118f525166b581011a25250626a84a89273135447d493586061a0a494c5130951249600b83ae9247130c2554907898e12a247dc5250959126e72c85b71d9a242c24d48f78212351a476ce7d074123a62db844d0dfd2396225889691c71d6c1df48d18a2a13ea465c109192922fe0848d80917b08040f348b782c606ac0be85b491631a0c2f2489f820a2eea44ec3290e55221e34185de90bb009c3f648598da20872429c3df0799213e2e183e30799212672c8e5d1d7920f60f981b49073268c410482f80263c92415c481075d1fb62e187ec9043112c1e043b988960ee23c9ce591cba087c1838792903f0b540ea47ef84d607523f6c3e3079d1fae4d183be8fbf005c79283af0a22157c2da47dd8bc2177418187db8a2a1a0a3eccec504391f5e1ca85be8fab39fc20047d39cb209ac72e821c8fa307cc75c47cd860e0b4c15d449b874a126c20147cb84d608723e4c44d1d0a10022b4c3d3077d0d062b48341027d1f16183821e8f8707dc0f3443f887e0eca3e0c35d03391efe07080788f770f641df47998f320f323c2c21f03720c1c3c247b983da079a3d9c1eb03d2099c0f687b1843a3b140da47ad80b6005c3d5c3950019195e25c87b50cad1ea60848d488f3f0c1c110479b80320eca3ccc44708011e5e00c81c88f2b10041e9841b075d0f961f28021009d1e4e15c82bd0e911e4617a82e88f0b0af415c460d857a06e2237c44d07810a7614e846e8347068c78a447b8c1a11ea3c0c6b91d851dd635c883c8e77015c769467580d21dd21b8c6bb06e118660cd8f76834f1aec33a4177834605da0b8c1a302e105ce0d1817281db069c07640e9834e03a20d2c6bd0c3104de0d2813682670694099469f8d721a7a371c73b0dc51b863c086e08eff1f143bf477d8f8a1df23c1c7cd0f6516de3ca85b68b2f1e142cb47438f06165a1b9c74306e51d063a0837287631b0c36280570bb906861ca8eb0831b06840c6418f8342063a0eec57b03b905ae360816a853306bc14c4179835e05e2040c01701010c9e00c83b0808f0e64023404b864e012a04bc1a7012d1e1e35e88868edf0e54795474585fa22f239cc0151ded03fe0d780fe81fb06bc07e4181835606021d7c395075d03ee0d780fa882b0e6420a419d835206720ccc1a903310ece1ca83b289530e6c25444a78736129a1d6c39507590f3e1cb83ce879b0e5c1e644ab873612aa208c399082110661cc8418827706b409d44138732104a20bc399082d1bee2f38eb68d071b0c34141978352065a359c6bf0d651ac635f86b08d5f1afc35746ad8d7e1ab2352c6c10d491bc602e8786827b0e5409e4041835a0102376c06b1e011b6e0cd8b588db30dcc2cb86db0e8919460128f3688db0164077809c88cf16dc725879a851b11b42ce8466850f0a1c1bc828c8b2717ac2df419b8bd2066a27bc4af07450e461cd85be83130624490422d91b2015c36286c30bbe2d3c771419b83360e6c35a41f5869a108c116419b8ca216c42cf819b09ee0e6403585eb03ea11ac37d41f580ae0e442d8838f03e9066e0cd8b810d522e041c5837d05d21b6402244f783362e0435485ad0b3e13dc5bc86bf0b4e2ddc29e85270b2628620cdc0570d861afc2d6859f1ca61ce432886ed0b3e16c40cd846b0de20e6403586fb882a015c36286c30b6216b421785dd169e0fe2376c19b06fa0e3c145859f0b6211ac2d386f1073201ac20c86ed046d066e02b83910b620e3c03186f10732066c0fac27d004607d411981e70ede081c00680d3010e03fa0cdc6f10732018c2cf85a70df6066c20c46fb888e1bec2c98e648df7189437d476f8722167c1be876e8f1f2e2426d8b828f1b1c240da47898f1a16da3b7c31b0331) (ReplayFast.packedGroup 6 0x11a40ce8039056627f4022804900962a6455982d5151d01261cb85b1071e03ec07e82f100b61c5201cc59f06fa067402b85b1071e0e2c15b82d305d2009c0f383cd1e6e135401c804b009203f2025c6bf00961bdc4c3404b8d7e108c3254039956618943b1403786fa0e14048831d0066015c36186bf0b6216b42cf838f071602fc1598037004a00840138469033a3c2c07e82e9081e198c4c388fd10fa20c41e380a9063e00bc51c40378b4e167c29e803700721cec01983970d8a1b0c36086bf0b5a02cc0528061001a04d403784cf0c86021c04480930196012c0d287870b2a215441b885b10220464177878080971ebc3d3804306de025c42a804b106d021e037803700721b1436086bf0c0a1fa4043855108ee032c0d287af00861ddc04b84270c32215209ac6c50d8216c42d38445025e078430240b3806e1cec01980570d7e16c42d685a70b3e11a438f8f3709f60b9420780cf132625844c38445016618bc3f483fd170902fe2cf80570d861afc2d6866509f60df41c28091063a0adc36180570d7e199401989fd0e760e5c36286c10b62169c05f8025019e01840068445025e070430240cf872e0e3c1c5805b001a00540078215019d02fe2d3859f0a7a1afc2d88469081e07d44c98b890a4e2e32048c2bb068a1cec019839700ae1b1436085b10b5a169c2cf84cd0e42009c0f380bf0a7a13ec79b8469026a018415c800d02ce02440ab41358b4e167c29e85ad09f615bc35f872913ae0c3c5928b2109be2baa05fc72100ae00cc01381e7068a1cec1cb86c50d8216c42cf837d0572055c09a80c9033202fc21180c508d20164069800d0323021c0448604826b1cec02b8033004e079c0ab86c50d82272c09a80918122024c30241358e76015c019802703ce055c02d859f06fa059c0b081350339055e36286c10b62169c2228f1b0c0904d62d3859f0a82050402b8033004e079c01c873b0d861b0435f838b070a02944e481bf025e01bc7bf82d10c7e129479b87650182055c184819110ae1e1c09a8096861300dc01c86c30d7e2774473885b06121dd20c8c03700721afc281819106da0bcc43388050eeb15540bb8787127a1c0a0c8c38b070a0b44315803700721afc3ba819110221f1c49e87868ecb01840b0808501a51c8639084cd868a00cc2d3859f00fe0b9429e80bf084609b47198b4b0c521bea1a2c033099a01fc1a244cd85762d9c312873b16aa015c36286c30d8213345b1863f095e16dc48583a307a61772266c2d316ce189439d8b5d00ae1b1436185dd07a625543b28b610a4e13323b2c765095125565aa84af0ecf3d541d1476589aa1d8e3698658899b18ac5aa86bf0b5a169c2cf853d16c213342598a108d9b1824366475f9d2a1caa39dc18b00651c7e4aa86c50d861afc38f46fb8b6e3a442a386d10d8a1b0444b8405083611cc4d886048da71dcc36e46cd8d12264230cc619171612d456f4619896612ec56e440f871e0e2c1c2837d1de6186459e41e1837a033a05cc6a915cd00ee38981b480671b1402b86c30bba0f4c37d85b10b3e118c0cd86c1071e0e1401d80b9006623641328605081e106c0f083a7889605d20f0c6db166208fc53e41759db61002019c6c500ae1b0c2ee86fb017205d41f9803b0bbe07b41e985b10b3e118c0cd86d3074e1b34019826d077a292c3a9875d0dbe3b6401a81d3023a2be2019c38f07160e141be8b3d14e229141de87530eae1b7c72e8ecd0066100420280750a4a078410f46cd874e1b1402b86c30bba0f4c2ef81ed007602e437d817507e61b4c0cd85b10b3e118c1c7838b070a0df439d86cd16790e9e36280570d8617741e985df03da00ec05c86fb02ea0fcc36985b10b3e118c1d346d38846112c36d8b4714a229f40e8871b0e2e1b847488e5d00660874110807508e6100a30cc26f04da2a621d3c6db0c321b320bac6c30d8a015c2ef85dd033616c42d683f9041e04ba05cc03b0d861b1402b85df0bba1bec2d8859f08c6066c05c83a7041e3a840ba8ef30da61b6c55187630d9905d636280570d8617742ef80b9074e16c42cf86fb08c63a8401d819b071e0e2c1c2837d168e2cf4225817515310e9e36286c10b6216b41c7838b07f2085422082610c0902e601d86c30d8a015c2ef85b10b3e1bec231822d0882005c1d9878f01721b6c551876302eb09bc36640b98b62167c231819b00ae1b0c35f85ad08960e9c3d681db0cca13fc0ba834d01721d921d3c59f070a0df4501831d018900ee36186c500ae177c0f685dd07a616c42cf86fb08c6066c1c7838516ee2d741d3803b04ca1d7c211826f04da2a9c5a58ea100463a7c52a80df00660ef4371875c8ebf0e140cd86fb074e0e3c01d826504722d745bb86c30d8a015c2ee83d30b62167c23186d3169608b43c7875f077a1d9c10e478f80460682369c6c30d8a015c2ef838f0716072c39d82151d421d7a01dc6fb074e2cd40cd8b5d16ee1b0c36280570bbe17742d8859f08c61b042d686050bfe16f4207823f1502110411683f916963a84007803b04da1d7c4ab440f8d8a1afc20743a783362d745bb86c30d8a015c2ef81ed0bba0f4c36085b10b5a23641078b4b07f209b40e8871b0e2e1d6c72e83bf09aa282c30283a70da612a43c74a0b847208724cdc019056607224cac26d0c423ae24b5c1fb12ed255e36089850d7e)) (q (ReplayFast.packedGroup 6 0x20c6127801503160bf40e44811895a12ac28884fe8dab009c36a4801802207ec40048058abe16d2400c1c5066e071a3f4c1fd0b8a071400081e88fbf009c79b424d8bd209341c08375046208d40018063038a07f414547c780d610523d9c48108d11ebe2c386b28f4f0f641d0479d8b9627f23c6c57b0b0212b2198c237066208ca3c1c20712ed061628981848f03113c20247778ee61e720acc5590889027e12a86f1013e0ccc0ac81808eeb01ac2f585cb004e07640f3823306a61d1617b87208e7708dc39082328e5f0d742c2819c8dcf113c20286e701611ca61ab819c83eb17ac0fa472185520cc41c9471f89760e8a38ac1fd0df717142f146db80461b6a37bcaed147e1bae0d781ad003e004437546f3835206ac18d81608dd707ec02646db84fa034a36bc1af035206b444d8801015221ba2b2c5ff0c020cec2b286a48dab172c1e646d38a221b362c085b48d8b0d5c2bf815d0331198616682b48cbf0cf40c045238cbe25ba05cc5110171090e2aa8eff0e5e05dc187824286d3160c1af86610d610d9e2178a04860b148c1828f0a82e30ac407f413386d20d9c0b8893702651b0e439893f022a22ca360c5bb0bbd1afe22089248d6b0174119835504691a1e2b184aa8ca715642af84aa8c97028404d82ab01f9190e10282df03d100ce01989c68c3300cc3ef460d806622da0c2c033030903ae01980ea8c1300cc79145b5806616d21c9c0330725181e12582328b6300cc11981e703d6092c17b83928b5b106c223841487630ec449845a783760ada233c4670c29167e36581b88adf398c1d14551888e0ef2285c8d7123a05144df414b914223d40a588ee89bf02a405380ca899b03bc02744778a4e3a92239c4471d2d11b600789ca884f0c3c110432386461b62211c3d30779103e7218eb487fb18942db43b193aa051447043a980ce05a21c7c52d061e3b7a1c5c18101450e16007846c86fb3a44387436f9d5206da1b6c709036d0d362108896868b19c43128466863f009c0f443098c4a1b4c04b42f18472183216bcf1d04850b0e75d8eb4848b1bac1e0422d803a2722114c0690a76105a112c221113a02c210dc687121d07d6035823483c3022407f41d980d608da0d2c05f086210520cdc44d02e9064601383ce8317093c16141578e4e04d62ea86128193007c064412f803a0682064c01103f6014a05fc011075102e625284fa812f1aa432940578f061e22019c03307a60ec2019c0bf012e1b1402b86c30bbe07b44bc818b033600cc35f838f06fa0a1446c81d70cca02e45c48b85166a187c2a3871115aa031615f81b681731b0c02b86bf0d8a025c2ef8033071e062c0cd837d050a075c332839d018a032405c844b0db5032636180570d7e1b1404b85df00660e3c0c5819b06fa0a140eb8665073a03144bc85b10b3e118c112834d0df62d9a05fc0970316066c36280570d8617741f985df00660e3c1be80c913761d1478d81d903420a22059c23f119d025e0978033071e0df404b822d0509025e09a841b0d861b1402b85df006604bc04b81d712f21afc0598b6d16aa19940d280bf017102ce36186c500ae177c019809703ae23640f689790d7e19940ab83a10e9a1d444858e5d1d9a1c444a681910166024c5b1419197122e1430f85b682af25e45958b351676189405c41358d861b1402b85df006604bc04b81d711b23cec0f686c10d7e181411c866502ae04d40c88b6703c22caa0c8c97903222e2459a81e18c3e1e320c8c03304ce08743928ea9036a064459d41a592f22db45aa8b730323187c05c4157825e00cc36086c50c0a08e436180570bbe025c0eb88d91e7607b44dd863f057a12bc15d8307025e00cc133805702ae2d543d98b2e82af253c1d18b2b0e9a397410d413580ae2d8c3d98b38825f25e436286c10b62169c2f485ff0bfa046612a844481cf11a41e640cf85a60af415b40cb90b21002064c6c50d8209143024097812e00ca063c02113e1031631080bf8c4a18a407340b98b6e151c74886d1016700cc13386c50d820874110823908e608a43024097871e0df414240938c4216da048c23f0439021e3798220806f09bc3384033806e179c01983970d6901fe13981d08097188c25984a2806f00cc1cb80370bd21ad2024c5e904aa0174119403984da074201bc0330d8a1b042d885a70b3e0df401b86a9010e00e4012802708d201240ce840f0096181c23d899715661a1c03f853d131d012e36085a70b3e142c4c2807f0d0e14f44c04039810e00e4048840f05ae012a048c033006e16c42cf8087007211a404880490d521b1436085a70126181c4cb8687131e14f40ae807f08f62aca049c0330b62167c043803908d200dc354873b072e255c28581351eca0b9406740918d52169c2cf80910126181c062850b00fe14f2049c6c50d821b52048c4230c121b5a043c0370d8a1b041c2837d063a032404384730d0e27643048970810f1b0406386090d9a25b2022c1c1057100e639d8033072e015c36186bf00c2003401c80d700960114331404b806e1aa45878101017100e62d8838f010d00de39d80330b620e3c1c2837d01220c7401b8039004a27240258087810e04bc00880fe810f1b14360819080970df41c28091063a00cc01b8039004a018406980d702ba12b4022c3c3076100e603f837d070a0c7402b85b10b3e) (q (ReplayFast.packedGroup 6 0x218611c8ebc908f06bc0d5882900e622ea344c1a903560594344484589e612b2421c9990c2921063548658907f179c02f8435082d1dfe26384aa8d1716842d984688d132ba40808ab88cbb16841bd86b28cb719dc2ee450d8cee177a1eec44f07b9086e35980ed81da1a2c344893281db086c48640439ef6010c28680ec88fb16841bd865b0d6104de2d0837b0cba1ac2076c02f08fa04dc0b680ec8b2f053445744e78b2e1dfc273483391be05144974555828a15544984819835206ac0d68871028a2192405c1a903561a4434483b08abb15740c0465f8aba197a3fcc31305711f8e11f81b48fc309bc30947c78b0a06623bec5eb0f8d0aae15580fe8e8b132426585b48e8710bc20b4703879e120c79b4701882e120420c46fd8d4a0cd4369c2c905711aae1c0837902ba0c7231ec31b03e918ce16686468b2b14ec256459184fe09dc1c9443f802e10fa2c6c63f0602191a2b7c2b905ea0aea2b6c4310825153e1a981c90e8a071a2a5c44b10423a0c39844bd8902194c25686d3095512c625f8f24864f0e541934425801e39b21b5c3670af6105a1b4c5c10fad0cb62e183e30bc10c96133867084570b340e341a3835e06a41c6837b01b203540118284831f06bc0d48ee682ef06bc0d48173804a117406a414783e627ba099c3d90059044651f81f315d9043e33b864081c72d5c1ec8a46811b3c34201402d8b5e06bc0d481ab0b5206b44b08957002a003c016880b0ff220640468115022620fc41984d30c7618f43158845108e0bcc287832d0aaa038c2128843028e05dc3808f1f034d038e0d781a9103206b43fc81ab101621040918aed147e2bec4b681ed03e61bec578408d956a00b40d781a9103206b408d87f8805b255c007801512c20004001838907060e341bd810f147628c45658abf022200b40b9808d0b22152c2a7856f024a0bb4192829701c6050c08d81330345038e0d4891512221094489811f15690236001800112ae0054007810f022205cc51d802d07060e241c6837b157e25840c780e303522b2c2d785a90a12143c2b781251222245c192808d09a618dc2b6862b12321f8434f418f821e08ac0884173947600b41c481a903560e3445388b5042a05cc0eb88c902422ad20b9c1ab0352229c0d780d3031e2302071c957001e043c51d8111005a0e2400a838d0002000c0d781a9045623ac10a836b03ae034c54480e3156a28c40d4819f023e041c489817305ca3bfc1b48ae30e861aac48d436b8352240c08e8ab48457046c55a4111835206ac0d6886110d6050c088418f814e2a22088c1ad035621840878961000606a455c8163031e153c088418f835a06a4435888d084a223c0948ab48223255c00a8389070616a40d681110c560b44352887f0c662242088c10f035a06ac43081730e063dc4380877d0dfa1f8c0888497157206a44358003097a16342ca822b031e0dac074422b835206ac0b1853b15a605841838525035a21ac05380a91dbe1bcc5634111800606ac0d48957021e2ae40b08163035a21ac43089610b5e16840d785a9099e22342a781730a7a044411580a701522b1c43c888b0446101c051422b821e06b40d5886112c2255c2d785a9099e22342a781731dfe2b6456584b1000606a455c8161060e058c292886b1462003c51d819f0c52044405380e3010e15dc3a141118352000c08781ad10d600042d081af06f62a2406a822b0d6625e2087c957021e0442115c1ad035221ac1bd86fd0fc6063c2bb87af112504460d681a910d606ac4308003022205844448145045504460008015001e0014088422b82022ba2088c1ad03562184088830707120e340d6887f056604045768a3f10ea07b410a8f27036e1714133870d0b7e3974115822115ed21d60d6887503e622cc57849938b5e16842e485cb09fd26460808afa821f255c0078961021e29340988afa821f0434087498f8cee178a087c0030002255c00a800f021e00b40d481ab114e046c51f410f931e0e240d5838d12da22d410a899103ae0adc15e810f0add26460d581a9114e06bc06988c1014e28dc0988a8c931f290c0988aec822f39f475483a3022e06da4c0c1af035a07b40168055146525e61a8889292e3040452f496d822a044c2b744258b5e16a42124961802e255e52f810114c5255617e82f503d1036e00a82610391036606c800701b5253e1898392929b058449fc55d027d24f61f580210799014e026805309220a6249bcb4905aa2c02492c2b7121f0cbc15d46c185ea071a280c2a3054e1b0227ec5010b3613f22c5c58b0339056e218815a91fb16e447ac1eb03d20adc15d835505460bf4165839291df146428883ce91cf16642d2846884bb097c12c839284af095c12e839282d70cec0b548e180ca117420a48d98b8a178246bc487116f15ec23548b38b8a07a244ec015086a098404e489b83f6004400f85c51352071c05f817983d20d6c17a80328193007c00880c905fe071a064c04d02f2032243ec001037e079a439c2330006071242bc5eb06b60d4c0ec483180320ecc20b8a010a3215ec2ab84830b69093e2f587c70dda0f3479b81858af206120c5c015049e062c4188857039121be033823490cf099c1194857865e215a42dc4210fab1f541d248598bd607d4119835510af0a8c1c945678ace04fa42ac563027d20de0e482fd0389) (ReplayFast.packedGroup 6 0x322276c5c309d90dae2f3836a899b007426643e580260f92507c067141d1b062e186c09457003c077801d00a1237646e85e294530e64012834a86c30d84145418781621494183818702d1289e1cc8f6a944b0e5c745487d838621f40e24a218b4a0fe2468c5c506e61b041f582070b0223442f1488f8b8a081c4474a1f841e00440e34a1d80c608d250dc005001205e233ac06508ba009433a49fd87322872328c45d0ca127de4fe8e611c860ef44fb81d0943319b42f148b383fa22ca35cc5110cd11ade35b86b90d2d285e0f685e0942b179c11341798b8a05e2509c6770c7d28462e082ec8d2b1aa434a4a0f8bd2094c18a8234941b3ad465140fd890e0ab407e4a0b8b061ab23d7c6770f5d021e3548086940b0b3406d49f783da27da4eec6470c821f144ee49fd8c2e184a207c40f0e9527d676c8eb493e307f40e247af8b8e1eba4eec51b099d2586314896093b3160c35949d78cee23843208561099d27561f4867d0bb919d61e686751e6d274e25c8e4304da207a4e3c6dd13831dcc10d48018dd620024dfc41b0825238633b86448ceb05dc22e867511c126ee133830703b126c613689c0933b19dc33149998a5a100a4b5c6251c592006400896b03f602fc0f481c705420d6c4aa839282f326a40fe81c702f207124cbc95500651ebe33486630f5e3cda4bcc6251b3525b63128dd692c31894704415784da055c71f44f787a613da4aec073118d110e21d8442929f2ee41c28c1c927b13cc79b446188c2116c2da479992163a443cc83a09267113c74b4931889e0a52497c0ef01351ebe1af87ae89db0fa427683ce925b0d5c0cc4747889a1d1c23745518aa23a82495c5890331249e19e823484d30f64134492184de114c39f409981de02623d3c2bd036d09a613487a6923b0f641de491b809e2574026471f87b21c7a09cc139009914861ec8470827304e409d852100a1246628884ce922f16642d184f8922b106c3994443888616d2489c57b140524466418101192d243626a83b081ef03dc23449099902040464a4903835606bc04c48ff895612b428884d291d710542bd853e91bf0b940f248dd83da06da466c83111933214460c101193122ee64388b58202326a457c4470761229e2d584fe86c70d8c33248a586a60d543ce48a3866606023dcc71104ce1ee40db489d87a61d9a44dc3350d491b362968ea48833106438086cc912716642cd84d2912316942d584d2911f007c0f4488d82023202445ccbd089632ea236c01f08d92226352860490ff0d840ce4879854a03f243ac4a9095a155c269486789d20fa40c84859951a21060808a8890670d8c35942638512079a12dc26304b60e4a418c105021231da40cc2e5056d202e1878e3e8fbf0f641d147c7919633323e2c5570abe105a3bacaad09762a2225ec4bd082d1d9611c88668e87042464e4741888e0dca39ec57909fd12f625e84188de7146c25446db82123242360c02107d60f3a35ec31b05711aee651810719211a263e282b88ceb061420c465b820e3262321c447141118de2cd853e8c1b0b7415b45b18bd216c22cbc26d13e9164e1a9894e8b1700043b2457380b6183214ec6bb053903260fd80c88adb01ac42c409f80ba027a0c5c355031515564188414812f189404b429789020a5a2a9c2f70d810dae217836a8a8b1dd43ce44cd801e1332118c5e90461150e2e0865a8a1b170428645238bce1d0a258c3f1096105ce03281728a1f017c2b6450b80be227217cc2f9027502e62bc80b88a131704321450580c61b6a1d4c31b075111fe2e1899c88fb0e6c33a42eb8bd60baa23cc35901d111561ae87c682ef01940bb43b18b961f7a1b9c5c312790d961b2858a8323172c0c843218dd6226a186c0670de50bce28a852282e3124c0b841d98bd60762176c3990b250bae0358416853f255415b429789060eba121c3110b21086e3128840833f15142cc854282a713941df414b8c2a0f4438b41498ab61a920a2c2a10505050e00a8261038904de2dc8429075e120c20a40e98afa1aca021c6890086054c021868902921a24074804281db072c0d481ab071a0dec05282730516228a074c1a90356053c45240438356010c46686890352165a021c689028603a4076830d008503b60d781a90d12050c0a2881d03561af435c8875126217d42fb891d014601cc51740e98b420dec35981af03521a240a18145103a0a7c43a81ab052e052c2fb80ed0761010e0d486890286051440c81ab070616a402185050a12143c4958927106611f40a8880b0c6e1a92021c1a90d12050c0a288190356010c17582f305da242441988ff026e054440583830b5218e43524043835e06a43448143028a20741908819033e06ac39e83730086090c074821b0db215542a9850b0bea21e443a421b8d12050c0a281a9122a02940d48689028605142d081ab0b660dec22a892108d60f0c49585730d660542074c19f02860c8439e82430e823dc40d781a90d12051440e85a103560dec074807100e6052c28585fb04360ec2121c1af03521a240a18145103a0c840d5847908fe142c43a85f50bf20ec40a580710485050e34481a90286243243cc29f08fe0a6a43ac1a9035623740a2892c90671a2441989d287631a240d481ab076108c61288230906706a40d5883290e311ac208486b80be105a432c23f0e91)))) (q (q (ReplayFast.packedGroup 6 0x2af40808aec824b04940da87750e1e113c74a4407800a16fc2fe85c30b9a00b41ec8b7b16fe187c4e341bb871a0e0c3ec82648367290c5298a47036606ec0dc870f0e1a3a4472e8aa9080906ee52382bd05720c1c10f872b1d22101429287d8836706bc0d48447089e035451b419b9cba1a220bac991159502562d085a90a821f62041c38d0706099411c841b023202540418441165a2dac5a98175149a06ec5a081f3036628940cd41b396d6101c18380430572149415e840306fa06ca203cb6916a62dac2258f0e837704641c6838304ca110411c841b0be6020c5a98b6b035206ac1a48afb13de2da40838a9f162e11344f4816082eb2dac5a98175003a066e1ee8a9e82eb06bc0d6804f07a60fac5b4819b02ea2a7c223818e823306ec08c806b035206ac20381630811101e0dd81190bd6101c0a3847d081324ec55a81071571070622983c0837b040c55a411983760e742d985a9023106ee1ce81a903560e0c2d985a906f6051422281bb080e102426741bb83760e0c1c681450bf617cc2d485b3073a111413281bd081a000c0e0839d07060dec4ee847d063a01120dec1450b5216cc1ce8445073217cc2df863307060e340a2839d04ca06f433085f90ba51bbe31088488ba716bc1c485b30ba518ce0dd85a90b660e740a28445081b0e641c1837b001a1fdc206831d0085133e0218163063906ee0a285a90b660e742228383071a17cc2fd85f90cc2133c1cc82650c6606ec1ce85a90b6611141cc863303fa16fc1c4837b0b823d3a319c5af071216cc2df85d38b8617041fc88b0899f0e341c18265073a1bbc2d785a90376174c26786328ba70e442e986408ddf000411546618b5216cc1ce8145088a0e0c1c68265132600440d781ad0cc2083c02646618dd617cc0108147072217040a385af0b420e241c1837b09fe0ba4377831d0cc1264e0a285a90b660e74222838d070609941cc85f30b5e134c4c98ac3028d2b6618e82b8958700842d785a10b7e3da443a499380220e64006840d0956051a1a5c399069505161308144927704040818ae88fb3010c2d785a103520e0c2d9837b0fb1051e49d8147156924ee0a381051609051e084810115b105160418095028a106c21a85f9028d05161ce8239083616cc2d483fb088a098412a85f3012a020c0a28aef132624ec4f7c5a1035e06a42d9802308c603524c9caef132616ec004891b07f616842d9838d06f6118c0d1828903ce07b40da89ef0e1e1c340718e911cba100c554c21f0a4a0c1c021499395de0fec2d085b30b7e118c0d1899315862aa40848af395ee0f745464ac3895a12a429284af1d012aa65af83dd15511f662b9831c828b16a42d9839d07f61114041809504aa098420d83fb0b4206bc0d485b3071a0dec142814501a603640128462828b0fec11c8389071a24ec0a282150fb124ee59483dd15251f662d085b307f611a41c6837b050a0e241c187d9148e2cf454d844f04e607cc49d47d987ba28dc54b826d0fb220f20a2c2390b4216cc1bd891b004200740a284650f931f2455083dd16ad1f261c481a907060e341bd81ad01962cf454d8af7089e09cc3e4887b024623e2065c3dd152e09b422580ca828f08e42d081a90b660dec0d68b3316b6051c580891b003e008400e8b4916ea0514552846504d6114c43d811b11f1246e0d781ad1235051e599814715862bbe1cb8f129587294c1ce85af0b660fe45ba83d913de07b446c414794a62ccc1c4838d042a2d240a383d307b22b0c5ba434b803a0d2a575c35906392b9e2af84d095bf0b1415b4add8b0213ea56ac3d30bc52b462e48668959b0b34322435d88423a021abc35706b92b2618c806114a92b1628b813a9587170c2f0490f85ca243c40c4abb8a7612aa46fc5c911bd2ade25684ab0a22160427f4ab389fe21d2557c1e9054607aa3dbcefb0f6d2ab617f82b68a2f145c28e84a895570ab407f4aa78a2215842da4aa386761a924d5c9ab1b9a14ac71049ab8a4e14b46e747f7873226aa3fac7f50fe608643fb4a9d8b7217f23f3c35305d1069e3f381a684670a9411942b189260ac2104c247041207122a7c2cd0a9d2a662b184d0952b0ce409f4a9182ca2a3e19c885495172b140808af491eb16ec00488f4937b00044de47c384f21f0a543c3ed0bc12a160f98ee481f303e410883f500a92a06540852b0a5a3852540cdc70a4e371253ec5eb00d60c5c13d823694eb0b840f144198f8a10622acc559080e1502538c06b0bd608ca535c2c50c1929a62ac854094cb0b340e1487d84ea21f2530c2e50b9219aa3c8c2bb0f220ae252cc76b14af1754338492780ce249c0b046378aae18dc26844fd89fa13ec28983cc94ab05841aec35d057521f60fb887c9257034c49580d6949f17a411b41818ac6060243ec247149e16e443e4a518636019c11742b1856203ea527c24704ea21ca36fc001059a0adc2a7c54f0571045e36f81f3022e00d2525c4a900020612522c35b054e0e4a520c1fd0bde070a51ec5ef0fd128e604d8487017a192a51ac6010bfa0cfc2b086a4897b16e425e44198a221062518c5570a2215e42da4185830a3c92517c421080528b617a82fb0c8106161d98185095515f62be84ac900b3c941d78511100926b61f389ad0bb91d960f9883d0eca07423d3c1f30f4d200600f880093ab170c4ea40c9870e) (ReplayFast.packedGroup 6 0x2cc57d81af0356298c02c8ab507762bb415f80ed02ee2bf4458809b1187046448148b194c62bec0078133147d0eee0d781ab002a1ce40a240ed960202cc57d862b156a12ec2d785a909a606bc0d580ed0fb200bc29283bb014503b606d8aed00b206bc0d4850504aa2bc4481800f01da28fa43dc1a9035621ea41ac53b03c902ce458840914c620d458282b9060e2ad41868af701662bb400c81c9005e1b2e29d80690a4502ce059823f0d9522c655a81af0356020400b893b11570c34017878a9103231c086888090f701840b048418a7601a40b14835820a2ad2416c1af035606b441a880f02261ffa412c081005d208e12881c49013171c37247c984e60d123d7ca5f01c22a223afc1f3036d1b5e76a81d48d8706bc0d5800f013507960d481ab03c91ac611f8f0e8bf317e477646898a4a100c202844701590ee63b587711c86049636880cb8fde1f3477640a99e4a0ecc292841b08061dac73083d301520ee453d40a987a606bc0d683b90152032c0928acf00e204343fe43bb88363a02099c5af0b660ed40994145835e06ac4818145013504ce1fc813287730eec1dc8aa48cc316842d48067144e15021ddc12507750ffe226846f1d060ffa326c42f075d0eae1d584aa8ba717143eb40ed871206ac1c681ad039607cc10a86c281532d142d081af035616cc1c6837b154211ac145827301da202405488c28b4f0f8c792428f80d20582091c1ed01c70f4c14740ad835e06a407181230b4e01dc40980ad1045169e0d781a9035620240568806824706a40d58075015201cc45040e3812a01cc0714095835e06ac41280771019020e1c48383071a0dec5198a7b07b229e2017c5a7005e048c04185a10b660e341bd8463012a0a240fe88de812b00bc0d781a90046025406a45a7805e009c09185c901060b942d381e8824700bc0d781a90356048c01181bb00c2034c06a816102c6099c22383070a4a174c3268edf02022bda326c1a90356048c0dd806102c614940b08307005e008c0d780d304ce2d6c5c380878c4a021a131c5a1035206ac2d481bb0a7a07960308162824700bc09185cb004e0e341bd81e504c517ce08085d387120e0c1c6837b15a63b7c78841e5805e07f404141db84de0d12098c7270baa00de22780368247051c2ed80830b5e00bc2d084ff095a07940ed85250262174c27281228ba72a345808b0d1612113430f8e96826316bc2d084ff095a14940988a8d0e8e2c02098c0830b5e00bc2d084ff0b66119437581a910821b5c098844d0236247a098ca5302622b4a115caf31601076e1cd802f010608ac16682b9056e076c2e9800c83cb0e341bd8001051226a20d9c1fd0b8a0792091c10115c5025603081ba805f02540d98239035e06a42d085b308c60e341bd828501b217cc092847b0bb609bc0038003035e06a40d6821d10f620b447c87271cc20ef41e083d3005e048c0278a3e88f711ec57b46338f9617e672287ee8be706bc0d485a10b66118c1c6837b050a036442c45db959e040457e45d382be06ea267c101159d108e0d481ab02c1038e0d481ab1186029c45540958366020c11c85a1071206bc0d583830b660e341bd8463050a068c130809516b62cf454d8a7301c609cc461882d00e6133a04ac08304c216842d981b308c6068c1c6837b050a08e42e980cb071a0dec14281af0356038c04a8a9714ba09b44618073105902561c6837b050a06bc0d581ad012a0874461887b105a1c9c0398e611c8629bc53d81d1084626022e9c5a10b66118c0d481ad16ea2d24552845304e621ec47c811b1601032e06583dd1541133e1c6837b050a16842d984630f922d6a0ddc5a1070616a41bd81ba88f70404563440d82022b4a0ddc31d0a82010a0d9c1bb0366018420441b3836621620ddc1b303760e341bd8285035e06a406988588377009442c41b38366171c2d085b3014a11a404181a9035616a41bd86b3028e13cc1e58f370cd6198c2568007000215040b082b30bb6071a0d9c3970366170c2f785be83670dec2d086b1012a16cc0528469071a0a1404185af071206a40d682e9037621ec47c898712c60484586864d1306269c341409587120e0c1c6837b0365020e0d781ab07060e341328083000a005c04a41bb87120dec17481af0352113c23d8b87126e25a20d9c26f04e62cf2092c45301c62dd2002c083071a0e0c13281af0356001404ac09b00b60252071c44b089e2a82002c005005b2b4c0808b00800b00141c6838304ca003c00181bb0a4a08e40ba8001036601bc2d081a9035616cc2d48125005a170c2df85f10bde02540b0830701c610342348f370a7a135429284a509e618fc33684cf043e1c9c39587b51d22101404b844f1561133e1848b64881b06bc0d480d501a6111c1e18267080a1ebc76f876b14ae2d92071c5c30b4206bc0d485b3079a1784223846903da1014069876904ce3aa476f81b5165100b600080030b5e16840d781a90b660fe4231802d01aa0f640718aa104de113c203c75f04390496002838d0706099400781bb0b5e16841c485b30b520b4409285c10b7e17bc29e887509e620641fc82150bc104961c4838d07060994168800f000606ec292823902ea00040d9808300de16bc2d081af035216cc2d486830a7a052443a84d5056e0b4c20385b90bde17742ef83d307f20f0c0f680d5024a)) (q (ReplayFast.packedGroup 6 0x1c44694095842e06ec0178005035e06a422386b10d1621ec03080d30002040404a82b303922af2051c10d0106001410b802f02022b4c0d481ab084202b2041c0a701ce028c52e8111023a29ec10b81af035206ec53f806103ca27bc2928a6f02da099c06c80d3088e007420280831db505b653d80051dbe08842238727031e3984721808303aa04ac1df411d842e06bc0d48177004a06ec53f806103ca03540698525088e099c76f40a3842e06bc0d580a3021a00ba073c0a701ce1b440c140e7821a039a088c0050212041c541811314cd039e3b880a5042e06bc0d5802f0376028c53f878114fe1d442d081af035206ac2d981ad0a4a149c0b18a830006001c25584af07460f4c0278083019b170c07340a7800a16842d48307008603340b78971060e010c05382b9019a000c00386610812044c43d852508f604440ba802f005a108408e8a93059a1dd4740411d835206ac056c11d015a047400281ab035a046c26f807110c5047600281af035206b440d811b0ff504461838043014e033400185a10b5205bc00386610812044c43d847b005e0ae41c6837b023a29dc54f8b6b047e044415e86c70ed104762d085a902de0af44ab81130a4a001411f81b90e1e3a44517840c81db3b1c3e540e582020012066c307035206ac0b08408814f010c2d081a9035616a429f828f0a79025600281a9035a0254482811b1105025600281a9035a049c08e886c80f3179c301400581da02545848005021a01e420d81af03562bdc01780a314c6033411f80a715d9033604a8b0900f2106c002810d005e2c040d781ab0146298c2d085a9019a000c1d984c7160a14f42938846819b043403c841b000a00bc58081af0356028c53181bb019a2a3457b81a9071a0dec07281630e563a44088c2890d1100160868b0100f2106c0d781ab15f6108453180a304c20012066c10d072a05b406681af035214142f482510cba2bc41ca810d160201e420d85a1071216cc1c6813d0b7e089c08882150b862c3457e846308961aa44a140cd80f2106c0d781ab0146298c2f4865d019a1aa41138b0c82db02545848079083616840d781a90b6606ec1318061098e241c1d983ad000203541e1846281cb06a40d5821f01ca0c1c0b08ae880f301e4580810d821a1022055c00f11861b0a03cc3fb022a00bc57b8095161206a40d581bb00f21f645318163000606f408a83fb037601e40f2822a80f304541fd81bb15ee00bc2d081af035206ac2d481ad0a4a100c3b487711d4e1b44193816110f6000c003816f151a298c0b6823f043a1efc03c8a3f09be02ac48d88f111e62bec1f281dc82db02540b68b08864f025458481bb005e2bdc0d781a9060e057c10f822104ce09bc54680d30002240c53181bd847e05b64e28aec822b0c3420440ed861a06f457440a78032271204ac389035e06ac1c1862b014e025453180ed0e720b42076c09514c618ac053811501da051602d8408822b0e241c1890081db06bc0d581451206209457d40b3860e167a04ac095151a16842d980ed15da1024030830d028e20d405980191392009423181a28167102404a8a8d028e20d455a862b0b5e16a426980b281db029c3158389070626e2056c8a900e223c204ac409028e0254089844f1601025605680ed0c5616a42d784d1014a1884204811502262c0444b85a10b6611a404a40ed814e18ac1c4838305a203b42048115861a00bc086c113028d03b605681af035606b455a80ed101a1ff408a885081db02b40768ab5035e06b4193816d021a1ffa193c0ad035e06ac407816d956a12dc25d8b0515f612a41e1832681db02b405281af03560ee4076880f156a12dc25d8b0515f612ac0ee879a81db02b40d781ad02da1fcc076882682db16cc05285a108ca02b40d781a9035601dc55a816d15d2044c0348b0502c612dc0ee884c877302b40d781ab035a20343fe885101db045455a40ad81c228fc05280a70c5616bc2d08389035e0e0c2d985a9071a0dec0d682d10dd62bc407684d309a20f9457e8409061a044c57b802f05062c0423283b9089a02b42004113835206ac42040ed81c228fc3158389014e0e0c1688ab5035e06b407683e50f362bf420d8113096e2c1425584a90a4a13541ff88b91601044e57e8ab5014a16840d585b3035a22e45808465089a236c086889881db2ad445c80b395f612ec03781ab0b6616a40d68b01088a108446a810d1129029e31585af035206ac2d4838d06f602cc45880ed151a044c1dd8a63110206c446381c904a2134c416807301c222b437b80a705062312416c5af0b522ad4269882c918f16bc2d48011156a134c51f80e11059220657683bb14c6044c45880b30c5616bc0d585a9156a134c15f895d10590eee0598113118e22c457d862b0b5e06ac2d481ad00be2ad426983bb1101231e20d8afb035e06ac580842114c6028c06d800584aa0012089c8b1016618ac2d781ab0b6616a40d688c7156a134c089844501b6220657682bf1101231e31585af0b5202cc26988b9956a24ec55d814681db22c4059862b0b5e16cc2d480ed00de2ad426988b9022611142048835028d044e0d581ad134223540898894917318ac0598afb116203b455a85af0b52134c41681ab07060dec210807300ea2c0446388b9057e2bb41288105160a20d456c48b181662bec25d8ab481db) (q (ReplayFast.packedGroup 6 0x17e615c82b7060e0b4c2fc46f7886a01e2375c2e515a105be054816f0dbf082c0e246c785d207dc05446c38c52189471846b98c4218a470d46b19a6604046c546a58e6a0f0234fccf50202353234ec1071b051a2e0838d7a8d1304240828cda8cc3041c0858d8c8cbb040c68e46418216040c0838ce88c6b353c317c10119ed186616d8ade8c1318b43c04051840e0142303c0010be7171c27985db895a12a479b87030af6155c47780aa8b6b13cc43a455f8bd2181a28fc51f0d0511d600986c1105e11d41b985110abe160414b80aa86f70f8c2e184f3079e0f2c00085a706f612b22b0c67711c2158432041a983523c5a07dc3530392071c17b811c816b146c35c407d8b822672028c5c512ee007c1ca83f3002604f4028848d0e0a02d403e80fa8a3b2b1428e82f9155916ce220813c8b430ae42d082ba8b6314ec2188429085a01a425f80ab0b5e16142ca45af82d2058c19985668b5b030c43c45a9907e28242bd8435002e193414b83b30a321dbc05545a185ea07640fa88570065164e2e5831e8b23270c64c403583220f4c01a447b8c02180c351847a8927124c24686048ae71c4c0db456d884225622aac1630e52059a2a7c3bf0b6d151622686668a7f113c1a243bf8eb6242c1df84d513be0e8a29ec75b12160ef42d683a08a0b09bc72644df9cc2208202bc0570c69133e6cb84f31b1506ee25681bb095512f615c856f006511ee15782f7015103ee15280fa88ef15ec23444658826000c1d943038b4e3afc196800106061f6c3f644618a2602aa002c005134d110e33e80aa870b05840b280690a7901de2468076867b003c02c8385067a026a211c4f1095910662a4869e881b0cbc1aa80a8881318a423b43ff8c52149c74b43e5897e02aa1ddc5b90fb9031e2de80c68773112c1368ede8727189c4d189ae835f131c0d7438d83e62eca1c4c3e701550dc628c892885df33740848d0a834f0bbc1b8862f034d0e0e2e583b10e0615ec055437b8af6155c25f818f015603944154327847e06e218ac57f0b0a12b2186c31b05750ace18a89268493092413a822e8407113c52c840483ff07fc10180a885570fb41d7428f8b020ebc24081e484c712a448984ac84bb131c0c2407b80420e5c0078073041e01ec12d40eb875e10e4075425b87d6008402842578c5225b20c2c1850951093e76b81d084870aec15b88a5065e02a2002c0050a9d08ce00286de8457001447a4185800a061210ec005132d0796002880483bb001455341bd800a29120ddc005083106be0028a4a835b001425e41ab800a28c20d4c0051435068e002844282f300140bc418f800a11820c5c00504b505de002874482eb0014121416f800a095a0b6c0050b25057e002825c828f00142c84145800a23f2099c0050e750486002856c823b00143904119800a062a08ac005049d044e0028544822300142aa410d800a16c2019c005006503ae002861881cf001407540e5800a1822055c0050b6902a60028392811f12cc74040838852020c001841481070f7c21483ae810310bc1f183ac80ef023c155407180ca0daa021c061032a27aa017c0fb053208ca016c537095900160d581af005a10240028017010222aa002c409005e01840338069000600b400285af0b4216cc0808147158e2b4c5448071098e241c25584d50a4a057c02182bb08ca13fc17280a880e300140808409005e0184544806915a6019c56385a1070616cc2d4838d06f61a94359828908d201dc137869c805f051c0d481ab0812058418d81630a4a02ac1da8307000a0404017841b0b4216cc0898ad3158e100c3b886d10442118c0d1826f151100be08a810d005e00140d781ad0202297c041811b00e103362e18ef88157043400280cd099e010e08a81ad005a06bc1f28409000a16bc2d0838903520e0c2d9838d06f600bc0728ac7147602ac021857314be1ebc40e88291006048411f883b13362afa055c02d01ca06b40d783e514762b1c0178409071a0dec07387af0222000c0af811905060aec17280aa823300140d781a9035a1fd408d8817102a08644094111805a00bc0738a5f15a610242d085b308460c1c088802708d2213a088ca89158e0e241c1838d06f60a0c56086891d263bb2073c02d0b4216a400b816f120503362048005035e06a4030887b060e176c01280d501a6111c13381150be502e6217836700060eba056c013069502ae016885d0172169a053c007009d028e2258730812b10bc2f385fc80ef113c56940759d222782039c011136900b60868005081a10240398525005a106c20184090b5216cc016844500b604540d481ab02c20c1c0d7817502321e2c000807500de106c2d0838907060e341bd87690ee239f436883a107a603947888a3b044204cc1338acf01a6033203ac5b30b5200b42228175028a02aa039c02d0b5e16840d485b30b5215cc222407180e201d403980770fe501d60d781ab035a01c442f80750fe1020e04a808280e306ac0d68863035e06b443b80710ff502560d781a9035602544548071103502560d781a9035601dc03a8806805b1024016830d08f500b60168174810706bc0d481ab11e222840398812805b029c041810d014600b410b81bb005e10840738401015a1dc404a86d11ddd039e0d781a9088e21640f280d90a4a099c76e8a2e815b06bc0d5884b12a6) (ReplayFast.packedGroup 6 0x115c39d8a62810713bc274842d010616e420883df1506214a208c4ef09d210b439d891b08c9020e041891b0821255600b895495130f9c032891b0156194c20943ef802a2552188c5a105fa0c4418b811d024103ce2ad863e809f004c00e83ef01e6013a541c001075d29fe21f80aa87170e04154838a887f130c21f488787be3c941d680010902214a3fac3e3075510b621687f485f30be4556813a8fbb170c30d87dc82e303fc5558171070e221a0d5c5e7010210bc04181ab0a46104400183c30c9929ee2bc8581082129e61e986be8f2f106c204466b84a21e5a26fc4df13c10d961b2866a948b172c254838309591c0e2e18703148a0f3a53bc5c9108a13cc1c184a8824b3b6409241ad80d214ec0d64a73820a33b2537c109020a338a533c1011a2d298e255891b8a6a246a219c433085602aa530c1031b8d297e3208cfa94bb040443d47198202366a32cc2d5103e1c6432c4a598216306252bc10519fd29566988a538206372a527c10902163532526cd85020e371a525c1071b35291e4818d7a8dbf1b7c0544a4587d202aa415c26d1c8e3af20fcc35b06a6293a0fbc1f703f202a219ec0ef067901c6032842f1056148c1d9876f00e21342364c2cd159a269c15c88e10cfe1f9a0cdc3a50d921d3415e819a8eeb001c3ba4a439e4a2b9c1d7427f862e02a213bc4db08dd00ce13b827f0066103450e492d862a24b251fc10b0d1124de17e89369477041c61f4a39988a041c61a4a378c42189463a4a3384ea28c618880a89437041c6194383804e0e0a500c109186927ce0848b94869f04a41a749ef89aa27ae16988e293d31e242a38ea91db2204a17ac2b905761e4417a837505a1277629a852f07ca12a24eac2d511c5271e00f884c938b129423c8a60937330740808c30936b0c44031855f015126be03581ba934319ec168499f8a7a16da4cec6210f11266e15e836c932f12bc4cf4993895a26462e080e893071394471498189aa238a4bbc4ab05722a3c0b3476d88a61db40c14971920e1dfc26a85250e8d25b615d82b90e5e2a424b4c9f30571024613380908f0b08fc3c24963801e25524aec03f092203fa17ec2f705fa0ada4acc6250a8d255e2dc82050cf619a42c185e309f3144c27c492986f224a203bc07701b107fe0ff89768fdf3aec3f7495587323d7a14fc44f04de3b7a121c027155e0a7c121495388a60b624a1c2db015124f622582d88e031c0420b8433015524ee3e2851908bf117c0554937842202a2498c4c109d6129a495c30f105124a6156892a924f10d4050491f8202360248dc52f015503a633b807d0cd20d7c07449178c421b32489c273126124160808d229207041c6de49018b8e009c40c877585ca1dd247ec1f30ae523e6167820d041602a21c1c55711de0e0a18fc1fd063d03ee07d82b891eb19dc2e0850d0bc6123c1fc46c785ee1b1a304c44f0c11010e2ce804291e7001c51c48c7918e1e5a1c1c027070523c618c8a548f870d540af476187321d820f0c48903c1092602e82488af7008c3e145598af61562104c01104111b4e18886d290030044400489b8ab6226a3c1c5c50f05238e31289c691b719dc31f833b11c1160e33485830cc90b3e16786a3021d23562208261118e036a469c2750abd209e4138546918f1cb400c83b3140205ac2ec8604918b3cf40e8428f8b860a3a461c7fd035519ae3358665122e1ff42c288b98a2a02aa152c287054a1ad4145443b88760272458c26d049d22b62428468915712142f048a983e6203611f880c914b36e426d8dbc914331dc0818c8a9133337c1c6c38d19b922561aa80329107168c2d584448fcb09cc3f248818206353243dc1031aa521e60838dd690ef345c6918d35077234ea436c45303b5218e2298e6490bf171c27983ca90b3238c1fe48578e8a214629b80aa909b206417285c90ee9212e2e0866a908f15e427f85a30a812106033831b0eaa12f411a42e785ce0b7c054483b858e0b2c0544835801e2892416c0250b8e24f234ac6250d2920ae217864d0a320eca414c18304de295c39348278da20f6a412cd490206337a3b0c05f002a050c3b0850a903b113c64741198de20464024408f8842023a306c2c70c19206e1cd8d6f102f041466f481586361682409c1d3019e06da3e5c26b1cea1f2a407c0270b96079a406c0391c8a3af2181c5c307c617744ea86790a360c0a352c6a50ce101fe229807f04e61c5c1e88612851f0f8c14748078d1a1852402c6910c2912de001825c896b12dc6758d87096a366225bc4b719d212ec6c244b7896e12cc67140a78006029a401c1530eb60ff23ffc26d04e632420f0c03f03c11ff62ce85ab09f11fee07383ae89bf137c3b540eb802e03aa3fac429015515fe00080030af615fc06e42af8cee16e42a185e3055e08523f9c6290f111fc615b87758eea0aea3ecc6a917e511f62f3847c8f7f14d43d7c5e70375020e22b808280e301c4032817708b20d9a3cdc5e717d91e2e334866506b227623bacaaf03d625542064751870e1f6c2dc83bb055e178a3a2c4ad09561cee277865f898602aa07dc0fb056d026e04d865f01391ce626380170309169e00c85a68e6b120c24880d48e630b54096428f879e0a3c1e64729879e2b741e647218b12034443f4713891607921d5c4c7075a0eac79247058a6e108a2d6c4870b59)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aa43eb810508122ed420d813c8faf189c55e43f386f23c9a0a5caa50296073a1d5c1ed143108f626383ab120e0eb42bc8a6882972aa4312823d02960fcc3cf45ed8c2e17721f9c7d70c4a0e5437287f50ab2216400983f3027a12c42f685e1126a177242cc30b17b5156667b8db917be374415f85b310ca311a0a5c23d15520e542df85591b9e1fd45f083f3027a052c2f68a168feb189455e414b8dca36f4354826d0072112c0a545598c4a131c3bf8907105e15e426a85410ca60eb41e98abd10b22f7a11ec62508ea156418183e117c207cc11e43e18fae0f8c2f6861b07c22a441d6455988ea0cb455e8be0865b0f8c0d784c70fea213c2ac83ac86070cb475f830312692ae61ca86e481670b4c0594a0d94ae375a4e0cec51d791de625584a90d23149426a8e86894704046aa41cf9552073c6d18daf0946372c3f98ea90d222f7447b87591b851a4631286908947073c6e58daf1552368c6e384a31b8636bc3bc8dc68f5324f46a647798736372c37284cd861636da251cd4d05aa128c29289810959128e6a682d50c4a2aa427a8bdd08e60dca0e7c1cf14ae073c3d481cf099a2aa41cfc49704ae041467b86dd0ef2149c26d839309460e7c20447ef86a60c741bf82e8899b13343f781ce9087210c1e649ad88421e623f7caa9092e095c3f748f786e6210e22383fe8fdf04143f98ea907fe111c1b98bb50d232ae427a44cd91ee073e0e784f8852709b42258467099a1a3c349861505261012266c44b04da0ee4110868d1085119e1368e4d1d2e1a4423341cf899a36cc14e81ce818f017406346738956211c25444cd839e2aa4266829d04ae19cc3cfcdcf0972398449e8d528ce7256476c8d5305aa207c27a826717c201241b98447069a3122266cda7053b0e6c372423d8972390c7398d52839f2aa414e81cf1b6636b455484cd0c4a0b4c47184d50952098c257889d0795073e16986731b4e36f40e7871d1b9d073e16982570fde32a42db8b1f004a1e6420e84b90f6a175472186a904da212432a86111c9a08f40e7467385a619cc3cf86250df11e7e4ac8ed90c4a0b4c1cd8d4b0ada39cc6218a0d03e610945ed46738ce6368238ec26d08961c72339c62513a6351a14ec29d06c513366d883fd0eb60e6c312886d089632841a6891d188210945ec42e7924a0b9a1b1c3631a910a7614e8449856e0aec19782e7863a0ddc168429d95520a7417343cf9b722834621844b1cde24745ed42e78f3e112417382570df236f2173c4490c4a0aec183839b0ada12e42a38e430da238fc17383cf14190c2e136830a88930adc15d82bd060e256438886d1036e07341108db90617112c1a2429d95521e7c33984cd163e095c6de84b90d5209b41a288491c8617543da86110caa39340e78449047b08f4185829c899b0adc1638ac50c4a0aec18384b90a8e15b472186d11c7e0b9c6218a0d07d61332339c2d505760c1c6a5826d0ce51e7e6d08d4704da207c38b82bb1cba1e7a46dc2d51a8d20ce6538bdf084a311a3fecd55020233f23cec1091a9d0f3e2128c42831f00940c783ce8eb3136c2c1c627107102ce15b82bb057a02ca284c4ad09aa137a27ccd57020233fa27ac1f302590d8e0808cf085cf2f6c6d08dad056e0af447e41e58b9219943348583106607ac3fe84f903c905de33b85c9004e21741b189ad0a1213d410082e702ee236a221c9c10eb10d8e013884f10ba16041f185cb065a178c242844302ee10f41d642e78b920b9c05483630f3926d60db82bd11c12436407859304ce0b4c1a288e3088e24324d0c83b057123e6335882304a217642b2447f8b820e5433b8227055e178c1bb82f70b061acc33242378b821e2c33b89a0806700cc11b42b182ea0c5c4da40b788a609cc127407b8022083c1b9807b08fe096c05b82b0859f0b3c47c80a90c3a1432276c4ed13ad2af60f984b90f12390c7548abb83a62ae6067875e8f8707f430c82cd0466299415c87c313511c7e7aa871e956b09b472b4895895a0aec23c884a8fcf0adc3f382b88fd3004400241b3836622543f44ab1857619941ac86b2955b284c55684aa831f063c1e64a039126280a3dcc3450f72151a557c4c70efe241c3238579155b156c2a04aa99aa2040467c45759042112c2ba4a15873228524e2c4ad138a12a2553c10119dd2a9667781011a8d2a86054820105d124662528918953f19e41fb85dc917315e445c4a978a4e0ee2230c57908c12876225834c831f13a40c7482b847e20aa2c3c5870d591f2e651844d1b75197e1288a1c88af08fc3e540578966015a1c2c65f12950346034836706d603441c243df89923b2a19fc3df08ae2a5c1d7409b80be026a05cc485091e02e2073c4c7120e039c1d640a1802e028204ac5e7012a148c19f86008ff7017c2618a9f0ff6298c04d8491075d1fee26187fa953f14ec3fdc4ad0ff6143a51ac3ed0759117e2f38a3488b3116422f433f867e052254dca9b04e609bc6f44a9b996e09b465e4a978002000c20a85b9079913462cc859b09a1248e29789229527130c48d80ab14f612b2548c4c30e76215c13183ca87c312fc1f083ac87cb12b4254853707c91236009822c807b0ab42468089007a03fa546c35703312a0e169888e94c712fc48d47ab8d52335a32fc0010fd9119600987aa83cb00040f244118a22197a041c08309d2) (ReplayFast.packedGroup 6 0x8fc4e081b8892308fc01d439f88963a5a1b1c42112a228ba0cdc23f0842066a185c525060e0a7a079c0350b8a17042e180f3061636d46d888d115510c2e01a85c101e62aa450685c10b86236c185825709210c2e2e185c11ba6373c1cf83631b8503ce01a85c30b82171455480f31b6a36c42c183fc81e716cc01a830b09f22aa42e185c101e6140c39f8aa90b82170c27c80f30a06256c55445038b76374c4fb8abd17be004c5938ca704e6140a27cc5c10ce213e239fcdd90e3b188433346918896216a338caa912b6170c2e085bb1ba6370c312856d1cb22af441983d1089e174613986708067018c1588033057116ce01a85c30b822b0455445838eb624f46a44559920e1a443bf411787b2247408b8752899b1d6c748898886c7073c3eb8bde86170d8c55480350b8617042e2830b1b6a23446d8430b806a17041b18a0d155200d42e18363099a15641858aa88ab336f44528582899b2aa401a85b90b8a17042e183630ab213346dc85c31b9e189c3eb884917be08fc2d98c468ab3367c6d08dab1b4e369426d844b04da137c410873f08361d5c30b86011cba21821b1c0350b8617042e28aa906c636d46e082931ba50d8e01a85c506c62aa401a84cd0b8a17042e1871d1552170c2ac40f3898e08f43bf890707da174407984608ab3256c3128db9105e1fd42ac482f898e0974417801717be22a462344cd955200d42e185c10b8a133412b88ef0b6e1d6c4c188dd113a278c52b49839ba60e7c6e748db9b56369c3ac8da4899b17142e085c30e3a236c6d78dcb099a370a46dc5c10b8a236c4c18db5052637024c1c8db12b7189433348db8b8617042e285bb1b62374c6dc862512b215b455e812510651c766cf8da11b56369446d871c91df372c6e187591b8d23766da88d18eb236ca45ec10118f12176092854690b7216c25787788f97108455847b9847e21223cec82b047e02ca29fc3d912cd140e29f8ca689bb1374431449189723984225882105b2136c6a9432d8d0625bc18082b684fb1d6c036ce9112b500d601a8ab900d9079633b81e480db01b413e823785ca08da13ec27d065a295c55487590f390cb627c827d00da0cb45528aa914d212440118502892318943f882d309221ff237acbb502022f1a248c4910202260c67b44919a9e336c144c2bf05110cb613e80350922131c339427d89f2189451f803500da09f4554802710ba0f8c42787dd088e0cb41d6841b112d0cb601383e310ba23bc39d872884fb0cb4248410d8bd2008c13e80630dea0cc40fc810c8d13008c13c88bc806b1a2401a47a9889e0ffa14ac6210a8900d601a829500da1e7e172890f0576286418b867b0dc302a4519820111bd0a5601a806d05ca206448782bb15d60c7433283770cee0b420d3c939080900d65548035034e375c12b879e834f00d455481a71b96370c31284b91cc21ea2144c44b0f71090e01182d30fe1069e01a8aa500da069c1cd806d0dca2aa46e98673095e112c23883d307b22f94103888f0f06236417082670c2e187414a8289084228ac62641a7853a2aa40d380230486140e31283fd09721d6c2ea8037158624f465342439b72352c1fe87cb0eb60b620d3c7f105a61894354895911c612e436e871109aa1ed439184a9095a195425785250cda140c39987670d2a107c1e981a711b900d60368ac71bae354c4688be104860b4c56781ed07fa238c37084d5023e00d2567c90d1bad2b2e2a38e4d0e220c1c0db82b5857a0ad2563c4f900da26064c08242958700dc645498185a626045224ac19b4a36ac3128d47157f268c49e46998d32101255ac0ab07ce063a558c4e509bd140600585010abd2ab622583fe8ccf112c3334967877a11c43ab84af1d9a259a036c06d06c511960d784b708c9285e3108abc905b0094147406d947e01b20a5c47507c611fa036c14b00da2a945548a17105a2ae444e482d905a2aa2548c6211aa929a667981011a9520b655c882c94331e2c15d4a1788ea0f8c1bd8be108fe217c55e482d905a040450b4237856e0aec4928236942f33dc50c8cf2905b353c50c8d4a80db28fc036474b8a4e16dc485877b0c623a5c1db804a80db01b40a58dc71b460a746db826d155228646e184f3126a1b046e48bdd0c421f421e7c6210ff907360e681b680db01b414e849080db052c416874b00da2aa444e8aa9073616fc1e78a1713ee2866136885908961c9c3b584050442149418384ad0ae20aea4fbc6211ba10f3e1cd84b91cb22af42b689e91c8639741e780cb10b220ca1e7ce431cc236e41e7844b039a0e2a036c14b105a1d2c0a58aa900da22766de82931b9d01b633b839b0b7e03a427884eb15622ab416e82e3098a01b405583f50c36150a074c0e909591d2e44e89f7142e1d2c42fc6211ba91d2e27988950952098c16984af10be0f4c1d18ab50e95285e3108dbe93ef24d4248c4911aa5227655489f709e612a413184af113a217a4fbcdbd157a119c3a08be0926b13cc0748844905b369c6d08aa9105a0a4c6d2482d89e612b444a826301d20b4c4168da9193e1884161485984da112c1c54491820233ea0c0c18109550e2e2ea89f680db0e6c157837111ea0fe410a859d0906122424882a303320e2c06c801b00da3c1a0a5c14b06c51e5e0808d488297052c27c440987a6210a0e7c7970279052e0e7814b154a)) (q (ReplayFast.packedGroup 6 0xe5c0fe8867004e0c7c0f381790c0e1f0c30c85bf040a177c52082c9037923b61bd88e78c0e170c00284769187108447648ad8842266203dc3970042004403d800c87c3170c1f04687897e2a4a2ccc5990d0d027600b809c90bf170449a479f8b8a1e7a17bc2f71541015e31180568ff7005c3fd47dd87ce1f72429c42f08bd0256217809485bf0b7c4ab4841854624a20eec59903b920a62f4803282ef18a442f414b82ee052a40ec5c1153d0c0e2e18302901309ec519473b897e1cea380c5e70e011dde00088f28eeb18a44bc40e5802e03923a6c5c10539197e2f4865e8e27155c48c4079885e01e231cc5c90ee90e0e2e583828bbb17ac4d744a5872e2022214c4a511850c7e2e2831e867f10a419f45af910e176c28cc4e91569129e2e181af10a5125624a8001115a213a24ac3e30e26252a21dcd5b0202340a1e4cc910543040463e4297861a21041ad8754814f0a841bd80a7052e0fec1e480f3020e323c6b983cd8a5a189449943c986f60f0c0fcc31b00ce0c340fc879085430fec2e182a1078b24d423b43898f820582150c0a7052e0fec2e182a101e60e6c1c486e519690e2629687811d22041c1e442a1854212b41c48525088e101474883c507930ff46b943c582020ff468d42a185420c341e1cd670202343a150c4d505a60a8447183798202346a150c8e31ae50a5e1fd82a101e6291426a85c3004e1fc4169810714ee0e6c47186e51afd066e4718c9c814f2c0c05380e992923562066c44f0eee1f3441440a787f6170c58180a701e603a425484ad04c612bc29280cd079627341e983a30e9a3b34083881d080903a62798107094d029e2e18b030336029c2ed86c1078a0004256853707f611a43d985ab090a0a5c43a80e90bba178433f83790429029e581819b07860f2427984ef07f6170c23488e70f66121c24283cd073617742f0867f06f2085433780a705760adc18c883a814f1cbc0b680a686f30de415482e90c0a18e415b43cd9606066c1fd84ef08d20f0c27987dc855b0ba4738419b871213cc274819b07c6213c1e681af0fb9066e1c484f309de13a41b985c30336221c055861b07ce17744c685e10cfe001c000821506f20aa4156819d0f22125421d8307083616bc292808d047e26e21c4c5c3095212b41e585190a6e14c41c4419b89d213bc279819b131a001c34387dd0155066e27784e907a60f9c055853102fa12ac25789e50746066c73e899d18a522261c082a911112c0e15083fb160603ca0eec55b03ba12aa581ca770b96009c52284d50fe20b4c187852d053e238c562cc9d02023222150c2a115891dde10d8777006d2b162e580270fe2291453b82d309aa238c42bcd650e8b0404686459384de080a053c2b9152a2b140538160879b215c29887448543172c01387f105c20b6c522872f09de13a453b8593079a0f9c05585310ca612ac0ee856302ca0c4c0b68aa103ce06f415086048b27172c01387f105c20b6c522872f09de13a453b83fb078611a4242859312de236455082cb0ff1164e22384850bca07b455083130ff20af419c81b702ca1c3c2928e94840b1a0c4b782050b25129e64781db1ae50dbe1b78768805b00b40558531094e158c2aa48878a62257a343c5310d0e1552429c7ed109e131c277888708d1076e22781da82fb016c2cc817d0a62155222dc45b10a52c062128bbc81c70b4c0714aff98ae10945f5409d88820272573cae71781013e02780aa95fb30dc2128bce95f701844f14af99cb21e2472e8ea90f092bde0828ce495eb1e642db4ab58b8613bc55a424f84da112c1274af3978204045e94af1820a04245d9458f889609b42c7449d89723a5c730849d07812bbe5748c2695db2b646914aeb820a2b4a574c10118752b9e69a8835184d2b8e0848c1695bf34b456ec1011b092b660808d7a95a704246704ad18212360a567c01d02712b1e6c981011a752b0e0828ac18212339a558c1091b152a96395870f0f09133622584cd0fc529a65f68a578fae25463ad890b12a21eea3ebc1f30fad073616982bb056e0c1c15e81cd1c99270661b8965833625944e04a0d84da160a4fbc1071871278e1ca8ece825f34ac612812f177d277e0838d96938328bc3b487711d521b443c2498f979a1094619464b8d7e11043254989974211d4640464b87da192a4c1c94d02d1101e11f840684ef09dc31389a28ae317042b84967889e10024a8c4d513be1f7a49dc3d911df112c4b348dd8206041c63b45b58206320a23bc4f3108a16d425485ab08ee27ea46dc10702063392468c10319cd2296081810719c519960818664913b041c6bc4665820e339a2b8c67700fa15c4332486b9d2a032a07bc1ed01ed053e13580cb06523a44058814f08090e2e2e0898e84b7114c139838a81ef003c1b986c104b6160407b4861820e364a42dc26b0a051f4e11f87d29093135437f48338e3600e237fc4530dfe032a281c503150914f61ec853c905f09b437c87cd1c99032e38d872b0195026e41f8435013502760c5809c8fc71cac38d826d1c7e1f340ea47d78e1e1c6c55d473f84ce035a059c0b30c650696183876c82b7040c670413784da3ae2072c13702b6005c21881a501ca21aa09bc05f02b63b2c0d281371275160e2c18a848ce3309c3f18d228b6709b43e845978042258a2c1c2bd0b2d140e15e85f889f3) (ReplayFast.packedGroup 6 0x1006079810712910ab62f8802d004a170c2ed8519078e100410285af0a6205fc412832d05ea12ac18c84af055a0bf456a8766880317c44f2417f80c214c4189817f02cd0c262e180250fe20b6c17b80a904f2203a0bcc17905e905b60b689a0819f009413c8841101d030e4a68d74812f00b441a809709de1b041b984d5088e033c18484670186358461784210d5209b4316840088cf357418fc625040d0c266ef8c4f1bc2356c21082d508021ef410d40cf8d8200b41b9844709aa20d4067862509de1ee44e984671871081e354826d0cb1033e27780cf040e0c24312856c806b041c01a430993aa35e2103c9d51865033e4ea8d74818718944e94097805a20d42e184ef0d820dcc1f584d5088e01041038309012e37a46ee8625019d025e2e1842108021dac2ea87b5012e1aa406143099bce376c30380cf91c6033c4324207863e3964354830907a2030e307866d0bd901061f583730d82170c01680250fe2081c3c180410185116e11f86250f250eae2a38ed905aa39cc1d58656806b16bc01a418f805a00942e1845b07c61fb439d83ad087a063a277c02d004a0f1c2e1845d0ca226342778a888b0f282c2c38f368b5f00b401285ae8bf7179c33a445b804a116a1f0c4210d99030e0618054805b1ffc016433f861e3942181c6010bfa097c0a4402d8bf60c0c016408382062aa2016c5c3072e1b9419f8083005a19944738d7907c2365a332c083005a0cfc47381010f9234fa253c1011a550dee3328aa8867f0cfc041802d06f623b46f6437b805a29dc267433f805a17c41e24093867e3582041c0930106024c181c37b06050cfe0808d0881070cfc04189dd09590c0e25383029017041c553409381261ffe2f385068fdf23ec6ab47419b821abe0818d268d3b041c6e0457d941615f435645c78a7601a40dd44f38b42177418385250d9d133e0638d96878b13cc6b64093805a024c6588d61099e37743e483c51bc9133e01685cb004e213452287f113de3792049c02d099e1a740498cd5196e17cc0108bad157a188442f8cd281271a742678093005a171c6cb8d6d0be609cc0108bd1150a216c15e86bd1af1171e34e802d018e0f162e383c48d3b133c016869d192e32dc16a862511c62af426a86c117591a76016869d1ada09cc31287408d3b00b43e484f382023452267c027109a00b42f88d97004e213401680c7820234fa049c02d01e6024c0838d60812703cc01686af0fde031c6628cd50b8e13cc4e6885f1216024c66940c781e61a7406385c713bd031e07983b5020e365c26780c71ad91fbe01685b50d5e00b431281071ada09cc3a0cabd068a1d045e846af805a0ed452285f1020e133a2fdc02d122117c62e589808a3f044c08a8267088e0d121f3c5e70b7d0b9e28f85de83f30aec397816482f31fbc17382b6814f12b450184a8805b00b41fd88ed07ce029c01681f907f631dc0bc85f1192505e664e86a9039605e464d89a7059a281415c8c0b06a6108435782e9070e0bf4516828b14ca09442fd87ff12f905e625d895907fa3b64368890b074a1084605811904c232443ff89bd101605e4645486b820e22f20fcc02d07f623b41f380a703f200b22f8c01904ba0c0a0fcc1cb03f2269c16682b906a617c20fcc1cb108a23740808c791912274c0fc8c7c908b18943108cd88fbb1c6c39589b082b7056c6a54703820635521f3c02d07f623b41f345f185d20bf45168a650be2141a207c5e9081d195608084f7820e33fa242c88119c511de3818d8888d3188470f440f84a221ca1ddc019138503de00c894c805b00b442285c707f60dec23b84f31321031e44a826305a6103c27b402d87ce029c1fd85c3018e32cc64686a90c4a0b5425c810711c604b43da803509aa07b432a85db0cda00b2063c3e7158a0fec07b84a70b860e5c2df83e7014e0eec6498625157a15b45d18c0b06e6031c223846719210eee2e183e7072e1b9405383fb0c4a170c55e89e903da21ac360837307d613bc455846885e31af41788a5081ef0fec2e180a707ce072c07b8cb3191a18944e98107195a07e401a40f787f60c0c1f380a70776336466486210ada2af44f48c1501ee2ec21ddc3fb0b860f9c05383970c4a2af43ee8ba30d820dcc1f585bf09de11a424283ba8fbb029c1f38625157a0fec2e183970dca1f74435c9d3174d14a64ab8d7e87cf029c1f38529152621ac6bf4a9390d6255a519c5c30dc9273613184f69233246407949af820e359248cc10711f50f9e1f380a687c304944ac430387c20c0a3e4c2d50f911f76360837309de1f74234486b84d6113c233886b100e1a4c3688eec8f9318941614703820234c2274c62512310fa631286211c150f9e22787c8878f168c2cd84e90e0500b600385e307ce0fa41e3802c9333041c079497982022f12403c44f0ee21e8c403878092af0404693494d820234724a4c10319b9036e0a180db059207da49ac87d0da602a2494c31b00ce0ea4369894c923318846ce48fb820633b2479c68f0c291b9e13786e686f30de46b944f7895213dc1e548678bd20a5a412c6210c4a37ba303c6251bd50c7e3128c548407108457a4179802a272a053c3fb014e23b405385c302f20e5c1014205904a04040838cf08407080c0808c8f1ae61b940668d66840731ec68d86e51a1e0336066826f09aa23ec10141798b86))) (q (q (ReplayFast.packedGroup 6 0x2060d5852307060202200c625073d0e2629b83888127024c1fd840110ce0c923dbc621073d024e049832505de1d343db46638a36198a3dbc80b0f6d20a62ee85350a5e10cc2bd88288f6f0bbc19285a1060e1774292853b0f6e13cc4d747b79a8e36ac6cf84e505aa1cdc3db821a908318841ee480b85de202c1924825861a2662405c39b0b8a1b923fdc3d9074f10841d344398a5a0e7a050c8a3014103ae00b8185097e03ac256853714fe104621c82aa81d713c420880ea8fc314dc23147cd81ce0dd228cc5e90a31195e035852306d610bc2978433097e195a3e5c2d3061917b61ec899e854b17ac41f8255086a0124152809e8ae307542b885ed0e2d120e24180548887139416a844305b11ef627289d48d8317042f0437586ce0dac04ac095017211aa198c5eb00d60dd41c0828b0661142630d80aa899f189421dc4e510c50c96192843a87bb0f642a74325864a0f7417784cf0a121b0407487b5877224e437f450988961424137897b0f7a271c17282bb060e1db411281290f691ef606688568a1332bc6468509138e24ec5d245099966189455f44cd92720ee2192c3dd05de133c3de839b084a0c9426687cb020203a42848c1a8f9735646178509877210842928508899b0c942668dda864b0e6c212897b0f5a0c940808d0d0f96306a192c44b185e359421089e10ed6175419287828f7b25ec3da810112762eda3dac93b17911a6635486250a5a1a621eec3dd01251ebe27286a487bb0bbc1e383dc8f5b008c4264793874a0f0420d844708251d464e8841288fb14ec25584ad0a2213fc2c0847c8e8b0ce40b0473f89aa265a39dc83b056d1c1e1cc83e68d97268c48e457f800600042bf8a8d01b910461f68410899f133c21d46c1852632aa267c4cf08020bbc36086cb0ef2156439f8525095a135439d870700c2016c183896c8e7f03a41dcc44b080a1dac72183b90f9a38f239dc779076a13542148707060e0ae42b7897702ce05ec168470790421d5c72e822104da03a22c2c42909fe16140b146cb85de1b042ac87071032243c2e482e50d951c1e42b86c112b60bba366c84d1032243c2e482e5035e1b2e50c830105a11b062678092830f397476681868b1f139416a858e8d330c3c34c46a780b6061a316c1050c591a06293829e8c0f170430346759e0602ba332c45304de1a9232cc0e7085e148c04a80b91236298c32bc3f1075917b63538706867f188419f44cf8bda0bbe26782ee8c5b042466e44cf820a133a303c2bb0bfb19dc3c542078c4a139410345f388a624aa2e8c4530ba117b636583dc8bb7114c4f345af88a61f82073c42f096e248c07345198a321bc22bdc2c70d021304322452b886a09543014519886a20fc12a85079136180a073c0e706cd13f6314882e89df357c0808d06875714ec25584ad0a2201a426185b10755133e0808d62893710c43fd8eca87bb202c1ee44338bce019422c843308290f764a48d46878f01a429d87ae875711642094379821603ca147c003000e0a3a196c7ad184d061e3c0844f04de061c0c143099cb212e472e8e4313610bd6210849a831f108411f83dc82e308fc41340358a8e281c36881ed0069025e030802d1e6e0354048c19509f901ee29586ce806b0244407402d805a00942f9818f006901065d98abd19b900d61cb85c30dca13bc04b84cf006a00b401280970b86176c0208397134a14642d283c70a0e15ec2f6817108ee14a403d8ced187e36740bcc621084212ec399407b805a00942e185db0a3204046158d450caa108431080610a62393c2558977095e0c1c316403580f6025c02080351afe35945068bd6806b025c3a2809700f60104277803512ae25e40f98101132a351201ac5c3006901ee04b8379005a009404b85c309de176c28c87f105c20c240bf8918808300b401285c30bb6146427783c7012e01ec1f5804102f216bc1d589df01e505e6196817905ea05fc18c89370bc50eae01680250b86176c04b84ef106a01ec28c85a503ba0dcc22385af12be131432380f30a4a0af420286af0ed23aa40838d65064e30fa1bdc10101ef18846a240978bfa072c07b802d004a0e5c04b89a50b860f1c2ed85bf0a3217b4196837b00c214c40bf84ab12ee12bc18c83ab07a618943b343ab8ea2178c17e80a886f700b401285c30bb60e5c26a84ef134a0dec1d586251cb21e247668e7d0c0e0d8c0818c2c8c0f336c4568c168757040431283ab020e1e241e988c3183117f61cb8a3301ee00b40128397012e26942e183c709de01ec2ed85bf0a3216942bd85ed02e20f1430380610a6220942558977095e0c1c2fe8c311ace108432b45fd805a17f42108101004a343c32bce4f0c5b1f5411084470e7d181e0168025072e170c1e385bf0af608122fec101183917b626286c881ef0e5c2e186e5012e00b40128397134a170c2ed851909aa0f1c2f6848500c227242d78531065a25dc18380f71aea1aa41368e8d044207b439385df0baa0c7e30b861081ef0c7c07b4485890a04040838cf48be30e1c14245ed805a009404b85c3078e141c4f2857b8c3207f44d4857b0f861a0c2ef828101520b2452044a7894e360a233c61905c224d204bc3971466025a156c5b9052d025e04b82ad005a00942e185db09aa189447187cd1ca1025e2e182ad012e10ec01680250bb613543fa89d51799) (ReplayFast.packedGroup 6 0xf9c464834f03ca0b94229826f0726364c42682bb071e001c000830701e6061c0c1875700da1caa1c9c26f08a60bb615d830705d9079617283b51c022134000839303ca381a1c9c62113650d3e1a7839310da366a1c9c26f07261a221edc62105bd0e4e22987ae869f38244b0843b1af50bb63b6812904490b7e13784530a8e0d3c431427780b600dc2f482970bd20bb41b480f3020e1dd42db8e910146364a02dc05b006e271c16f82770aee0b7c13b81090eb2325a16fc9c704ee004c16f862708390b7e4d985b70eb604241ed4277938e004c00f87f7021219341e9810b0726355a02dc277006e135c17285930c5a1b6c15b82bb124a0af41da82e503ca0c1c1b482df02160424079831900b602a410088df04ce08843928ea9037208fc5568c388c5b0b9415d82b7076a0da416f8629057a151c2db87110eb606dc0f688df081a0a9c46c83d308a60ef22c9c5c90c59135e01b83e709ae164a2bbcaad19a9135e04084d686a309bc49080af016218543c3857706a206363d2818c87cf0e542e283e68c5b0e541f34277806e0ed413b82e506d20b7c15d8925062e1b8213bc03705da09dc2c9c743083b042420e8d9684ef00dc176827709af041426b4277806e0bb4084862704ee16dc3ad83da812f04245d140818c4e136c4314037806e1f1c01b83271202020404b4327998e06260848c92826304046424051820e373a01bc5930ca206243168e0f1c4237f4028822b04de0e3c07980371c4e0b94426881903ca001c15e805b030e319c3868326806f04c401b823f0f421e8c3218c668cbb0aec1838ab10a4e042414f8d768313164c328828d0b8a18b4710822b05e2389c1728d8d06ca0c34079819f13560622178c62512b20d1474b871104ce0bc44d54651942a164c176862d1bfa389c325c26f0c4a209c1a2823f088e2824633462d8b261172176c5c505d917663d48d8a8b27009c42687ff012e18b42ec8e151c3a37d40988593006e08fc54087a10f46318c321c3291d221b4435345d98ffe025c2ec462d8bb2385470e8625121a151c227893303da1c441a28a81036a099c305c23914a1176e10e83788bb304243d48d82843b17a401385cb0636019c5078755046a234c13d821d01520b6c7a4458b9e92075c52845878c860d12040c28f010113ee45f8e0e89c719746db44d799061d6464441878dd2061a250c6170a851276048849c883b0244226849c87b7176c6cb43b193460e420a6c26f08a61db41e0814d1e090e46229891c81cb16e4072434d98060f6470d433d975a2e8c49e8bb0826304c41ed432d8b96009c28f405b802e016c35f84410c960fc454c83b2847717141c8422b889e333210cc621067907a6256873f095505ce0328658821b05cc6cc40c58c2e1782052c84d1b35024624f84a11d0d021e0818dd4808727ac0f4403f8212360c3ac8d88806300c401ac5c5021900c601180c50b96010c426803f0b0e02446858d231a8634ec01880f3033e021a018c03f1a76008c4268d430c4a2b5c56d85cb076a0294674803503d2151c48683fd0dba2b9c19682d30dc61c440f687731a5a086c0da811f0f32138c26b823b0062107c20e8f728123010c56c80c5007e010c06780910323040c07940878a5a0c3c3548699010e111c30582670daa288c2ec880e8123008c42684fb0046213404887190b961aa42a3890d03d21b7438881ed05a61c8c0da88e3047213541d88191088e176444b83450836086434b869b0c09024601f8023109a38b42a3890d0e2207b40db82bd056e1fe417082f68087031401f8379018a18b40828ad3007e2b0408485270c52008c1cb8f39109a172c676890d0d9e0ffc01a81e903ae0c1c2238c170b1602441d8403f807e010a062c0c50456213a19ec2bf10c908ae22e80c58f5a0314328822b01e61a2c32880c5045603cc4308a4b0513112c34c41ff821233b2062c651004608ac062884d0e520a2403089e300461dd46cd8d8508960d3444b83451876106c133842501de0cf42dd80d3032607fa394cd931c5a19c627281159506238a062c22b0ca20bbc0118ac7109a031408a82898e5216dc3ad8101127a350a08ac0230eea045428981ea818b031431286890ee903163c7839500461714289885b0512112c06281ed03ce099c08083451a850a266cd8ce905123662115c023109a1944082810919da1d6467341eb90b619c4115404d81de003c02641e983d607a413381ed1595215e0838dd28cc319846e74135826a12e23f6c85702121fb242dc5c50b7e19c40a2485799ca04146c6484f9b1a1fb60808d348e53189434446c38c4a3012344c1011a8519c617082db02d9045608a8d848ca327f42f385c5136d031632880c502e519466bd8a071875160631086c28a27171434442e785ce178227dc1010ee913263128c72892b1fe4054445d82122bda22ac91f1a51078626483ac818b151c38880c50ce105ce0808d40822b2f4c6cc871f19d1044e016847c819f024c177802d09dd025e01385cb07c6174c3f6884f0e52160424a89fe810b009c2e581130bd629f431e811504ea08743908f490566250a021c027109a172c514865108ba019436a87f10a26115427d80cf02e615e40f08412807f009c4268061072e3ce42e5865108ba1b5404b8513007e13ec29c8195008602140b1480b803e258a1c1c3070e6d)) (q (ReplayFast.packedGroup 6 0x8ea05cc41b095e1df425488a708d50206186811b0e8d01b675489a1037209d4305405b855a2ae202bc4cf007d010e01680e70bce1f3421780030766117c05c8686807f00dc0408057019a01b4021839d007e0fec227826f071e03cc0b8805a819b020402b8043007e0fec01b810701e60e740168131103217241728639057601441838525053e049a040c057010200dc016879f1b21020602b803f07f600dc4cc802d0265015e01f803700ae0204066411b8a4a12b439783a8808700dc021811b02ce1b3402d4167805a360208dc043007e00dc02b80cd805a03346bb4057806e046c01f83fb079a03ca021c03f07f600dc0408043020e03cc02b8167005a384c0b8c8190b920b9431c82bb061601420b3c0370d9a04c60168130808700b40218133861a0b94098c1011a71020601f80370102046c066802d024f040468f411b80ce0c6c18686bd0b3215bc17080b10712059a058c339015202961248a94810300fc021c3fb133100fe01b802d007e362c0218a1500b700b46c84043805a13cc6bb8625031100fe01b802d007e010c11b8e22808700fc01b83c70085014625684ab0a22166440c82e5143218ec2694043805a285442b403f808600dc028802d007e0f1c13781070c4a0d1457c84471412311a01fc02d09e6192401f86250a7601a42558ab7095e24542094043806e00b402180811b16360401b802d00b63642040c043006e00b46c58037005a13cc0368d81006e00b424d8c370c4a05c2036c02d1aed010e01b802d008601b470686cd1c4501b601b8081020e01b2040c1ad0a7612ac0408819121e0b9450c8301010b18ec16840818a7612ac034802d1c262adc2d8841280db00b46e18dd300b7206431c865880af00b46f886cd1bfd010e01b804300a300b40808d3280870f1c279802d007e041c6e1849b0c4a05c4623403f805a041c6dc403780a200dc64c803700a204c201bc05b0086014401f803700ae0b946c9864101e6206418689c70c7235ec5e981870eae0e4202bc05100b6015c6cd405b807e0144021805700b6041c079868905ca0c342e48a19076a0d944e3806d0726063202dce2d05ca0e4c4128e0080af010c028805700b621b46bd405b808600dc01f805100ae364c22686490eea0d1450e8267009230ea02bc4cf0087014401f80430162015c7138d8d1c420b94115828d020e373c18689c714320aec6fe8305060e09bc112811b024e221202bc027109a01440218d9b004e010c0288084808701440218d8d007e01440218d9300ae076c6bd40578b960e5c372404380a200fc02180570456076c1788dfc80af010c0ed8051007e041c079821d1209010e028803f1c4219244b5890d0a8e07b43888107036a06dc0798239057a162c0218e0080a320c40288aad00a200dc01f8057138e04245e886290761015e0288057007e365c31484dc80a300fc028821700b60b9442680270cb9016e02b810914e5015e040803f00a2042402185d880a3042401f80510f5235e2028c03f0bb2176c01fc05100ae00fc11b8cd6807f015c0288c9900a2015c01f8ccd006e139440188e307b20b4c4478bae80a3015c028805b014a21b41a78d9a815f18846cc40a5814a014402b8d9b04ee35ea052c05b00a2015c01b84530c9235ec3ba834500d617ac2f682670f062f4a02dc05100ae016c6c68057004e029202dc05700b6015c02880af00ae35ea057c32d1b19014602b803700a2133c057845304de1a2417282ec815f133c05781330b920b9413b89c714322fbc1d8818d8c4219dc7034133902a3822057c87904ee240a028c05700a202bc50a8e26815f009c042c84d0d110146028805b8c96010e13780270b96189402d804280a302bc30f80511bfa29f42f585470e22041c6e781e50eaa18f429c827510fe08e4159834880a3172c0288085120902be05785b90bd637f4703890d004e291c3f882e105b608040b640af826602bc0284133807e0a5c6fe405180a2009c083851f1b7902c62e585c91c4d02be2e5805080f7271c6764057806e01ec1f380af016217241728a1905ca19b415b82bd00ae042433b8c9a816301ec01b83e7015e042464e86290972398426d87bb03362a0c5d140af815e0b9415d8307026502be099810902161dd413784530b6e218c09a832909b202bc0588787068e06321f3c83100f600dc1f38277138e114c0848bcd0c521b2a1f3c07b0212042c08283e712c2218c26d8d2687cf114c20e825707cd10762f5875504ce0d1467643e790c6136c67f4349815206e416d82bd1e9107962f5875507521c8437641338eda127c282407b80f6213401388cb05ca0aec18382b7109a009c00385c914320c0409981091aee09bc3148e4c826729f42f5813280f720c4084803f1b2200fc314810900f606261378827047e161c61b407b807e04246bb85eb052e16846a7830700f5016e26a88af068900fe2f38348806f016c56f805b031200dc0f2805b05ca293c18682bb060e2b4408486811ae900de01b805b007e079602d803703ca331c1a78e1d0c4a218c2728d8483cb016c0c481e5069f1724383427785ca17240358a7d0bd6286415b82bb060204ce404813311bd079601b805b020a34c4229810b09b61a9467a866504ce347418d81d8823f1884601406d85ca23a426a812b023e04a4375830510d1016e02d803704ee) (q (ReplayFast.packedGroup 6 0x2fb2185cd1f060b04046bb4029805200b405e41a38b7217820b7c2e304ed00a6014820f0285044e01688da8053005407d82c9058a05bc00a839b11aa0014014822705c60aec18c8113014e19e4278814304c2068c2eb860501621bf2178c62117850bb60808103152106063108bd4811715740c04029802a235400281cb011600a4159408b802a2354002808b05670b7c0168847014d022e02c835711e20c6415982bb05a60d6c04542df8956224c070408b802a001446a82c3053e16ac00a802d025a07b40e2808b08c6036216cc7130cc6134a161c02d15650b064b98d86805300b401489ca85670d5c18c85371e810aae3128c06853f0a7c07b42a1908a1ed402b429f820213a213bc319057509d6016845484d30064099424993863212088c5e7085e0442122c01904b908de29d81e88457267425d82c0844b18846fb421d9af2151464842018c420c220f2c3171461077638b8e5d1c7d066e2408462817b066c1f78a09017a142a03ac42100ea1f720edcaff197107062258df2835b199c5f641ab8cce37ca03dc45300f5069670089c319a1066e504850b11ae20fa0c6c15f0dbd062626a87ea830f188470141718c4231a20b6c2d3143104ae09582c282d300a4513414d8c5205320b3c5c110b105863108c70829b1884715414184e63032099c7dd08961d6c7488794826310dc15541298a4e38e208dc02d19c9044e2dc878a80af189402b40f78c4a03da070c02d1021033602c892e819300b455b404d803a0132063c5e70a5502c62d281dc814b032401b4031806200da042c6290e9502060d5842f070901ee48e80e10ce901b62118554807f024c2774037819e08dc01b806d00f600fc04080b1078e02940638c9712ca24ec0428c0a818f031c05240b1810200dc01f807b00da0f1c05880c7019a33544b2893b182a11b45d840cd89ca18942db87890a8e0f7441c875b1d521b4419e878508da303a063ccc512b63322040c03f006e01b40638c9101023272063c037005a00fc03d806d078e0e6c06380cd0226330415686e4822713941fe86250eb60f7408a833c819b00dc01f806d005a333c65d8081861a27bc04040c79986331466483fd08961d6c16c8c9280db00fc01b806d019a031a07cc625199d0336066806d00f600fc01b802d1926325464e862515f20f74605880b1745033601b803f00da0334063c0f3014a32740638c96819b32442798c9c81730b6c39d408588da2e8a03dc03f00f6327401b803f00f6021405c895b192d02e603d803f006e02960168c94810b029403dc085007e00dc03d80b10172199c2ac8844817333543128af9100629e460740b1806e00fc016888c810b021401f80b10172324401f8037005a016c64a8c9d01e6031e3128438817300fc64b40b1810a029601f803702262282042c03f054217a42e9407b806e044c036c03f10d5015e3108e2e80a318941bd403f80a200dc0368057007e03e40a0807b010a1354256852504de029414f86670d1e1822052c86d1b2d021622981c10eae1ba41e8835080f700b40634051806e01b402b803f00a201ec172830d010a35e203dc057007e00dc036805100f613542568525010235e42008d7e810312b429b84a90aae0c6c18686bd00ce020417087c1107602940b0408186360c3435e80670ade1f043a282d080f707043ad8e61023612e4040812680a3171c29d85eb095a135402881c10eb6046a036c03700f602c426a82e50576206415e85c9121e00fc50c830100da0d54404831c80f700dc02b803f019a02e401b8057007e04a40988453029a135425484af08e20f642f9807a825304a4098c86d1aad04a602185f31b1102e601b803f00ae02e4066c0f3019a040c3128cec824f18946cb40cd8a8a234205cc057006e02e426a84ad0a4a056c2d083070d9e1fba05cc037007e015c06681c10ea61d6c73e80b902370ff46bf40b988a602e41fe8d5700f72f5c081807a8173177429a802d0fbe02e413440cd80ae00fc01b81c10eae1d6c77d80cd02360ff46fc411b8bba16846c4852507050336021803680af00fc01b8057019a03e617280b1057613540d240cd80ae00fc06681310236049c01b84d5095a14c429b8525095212bc01f84e508a60e4c099847105c20b6c260816d07b21474055812901f23002098c0cd00ae00fc01b813109aa12b429284e508a609bc0b38e19053e10143048ecd0d1e39620b3c4d5120e04ce2728133025304a4373413387b638ba098c057007e049e229826f03821db43ab83d10c2a1a3c431411b9332033602b803f006e00b406380cd09ca1952066c45304de07043b682df0eae0f4447940c780d214ec256881109aa0c540d2816880af08dc02b40b185ca271415d4085903217241728a190602243c042877880db237c0f681b70e1639840e04051903218e42e4853b0b32108c028855509362a5202bc03f006e015c066811b018e01b470284530d2214fc62e846d17e501b618d830d0d7a019c2b782e10b3202c435e82bd061a0b84040831b08a6218c1e086210ea601b471740c7818e38146fc897107d2199a063c31b061a1af4033856f05c2166406380b189aa12b429b87c101620582063c081018d046e4cc80cd80ae00fc01b802d019a171c034853b0bd612b42558ab709aa12bc2098453083616c41228df8819b00dc02b869d0bd6) (ReplayFast.packedGroup 6 0x2b7a039c029017601cc00a80751c2a38840a68e2b1a7612ec38f876717fe0f4c1078a2b034901d6014807505263892100c029015d01d600a820080e700a4563802900e60a4c69a4073805202ec13e801100e6386c712807518e109f605d802904fa386c7128c71069a0e9a13ec02904fa0ba4310822b0e3e0b62174c02915b90b662108c6684fb2fe40bc8b9e817709f405d8aea84fb02ec119419d8b860b6205dc19d017609f216cc019105a0f8c2d3894b148613443d989fa817704143148019072a28fc08480bb138631da0cec19d08ba09f600c800504f90a160818dce84fb0674014827d00320e541428d350776321405d8a5e850b09f401481011b1a21ec00c8395005202ec2c8427d805209a605782478c423502119c02915d905de081817683bb109464c40af820202ba0cec19d03ba2b4c08281dd80522bb40cec19d04d22b04082819d84d205760148ac682670424675411382063122046c27d0195015e42a8567076500a601481130412015c18d89290ade0d5c18a80a9048e29440a3819c80af044c1e3813300ae00b41858285059a17e408982b906320c1c1048029110e04fc0028003134e08cc01681cb03ba0ba43638a2d05f615ec5328acd047217dc2c284ad0a4a14dc0ae80ab08aa023466587350bc902360468421037d077608982cd05720c6418389a705a629ac0af8a6503da07740e94285805a0504016802904ea188435885b71d22242c0168363037f308c0808c3683571acc16c41419a6e04046c7405780ae04ce00c8113041200a40c2885501f60b14261818d02620c641f2802d085225dc03081f880af044c1e3805680f7185c0d54057826600a402b82850652030c08982090052221c09f8005000623c44d382d30fd2072c17482f7037e28b433f8a650bee17941e98141197a31645f68a9b00f5050622583a70282193a194c02d1c1637dc7018c5b084215f43bc844b09be1aa4448889309aa118c43a888313d90a1602b8133022629ac0b782cf043b35f40808d2480af0d2402b41bf859a0ae418c80050006269c1198209005a1b1c17486c914ca0e1c516867f0af617dc14285850bca12b44ae815d01a5015e0df8029026608741948057105d0ca63338691146d08761498e16841704046ca41bf822605bc53582cf037e044a099c113078e04ca0d5c26d0c2504ce3158113005206fc0998011043a0fa410585b703561d6c48583dd065210845f6421d8c4220ba099c1130c5606fc104802901f60b140c683570632260c030813307d20cb4080821c826703ec16281130412063418c802906ae260c31581bf00c204ca0dfc209005a29ac0b785c1031a02a40af8011037e18742ef86c10cf20fe42d284890dfa1812105c20b18ad0a861698e3c8417307c38f8b9884130b243fc41bf837e082c24a413385420c22089c133005a18d4089813384120d941048019030a00141bd834f041200640028aa90e3a00640998dbe869f082400c8185000a0d3c1bdc0190736179c429864d0b9a16fa1a7c209069e0d9600c80fb000a0e6c12885e90dca208c2e78564869f082400c8005069e0d9408181331a490d960818d3c869f040c1a3833f1a410d1e29687b6841308241a7834706ca2aa42ee85250b420c1c0168a110d9e374a1b2c209005a0d3c6e18029188e108467b834704563744166831f85721b4c18b831f01520bf41c1431f848e082c5324209868e08241a7834706f60c7c55485a10bba0c445088307070614943678dd8863f0dec1a3831f00520d3c1c283650e361d6c748838f07122e5a1c7c44b12390e165f187fb18950dee1a3831f069e0dec55485a10bba28442928621060e17ac03585ed0d9e2f921bdc62b07f6029c26a862110710c7e1a78347063e3724166836505721c6c38b83070eb63a4477d898b1552177450885250e6e372a18fc62b0e3a2aa42d085dd062217ac50886d3060e14940a4831f1b950d3e1a78112854f0a9c206434f868e0d3c104c7e904110d3e1a3834f020622941bd83850b42177418885eb14220e0c292830711360c7c6a24385870a0d9438d8e91020e339c1c4c42113c10e165e187fb1a790dee0148c29172600141b280030e363a44051837b0bd614f21c1c25114c90dee0148c6d173a0b341b282b90e361c5c183875b1df61eec26a84ad1326149439b8c6e86cb269c16981d303aa07b4133840e869f0d1c1a7862b041300b450f820905920b1405483170576168417180a7108e0b7a1aac421122d0d3e0148347069e0d5408186211cb20f7477d8bbf0b42177450883070a4a1cdc5e243558c560fec05384d502060d5449d8b92869f0d1c1a7862b020634ac2d085dd062217ac50886d3060e14940a48d31063f1cdc35487cf04a2103c2ea85ff04ce0c7a1a7c3fb0c56029c26a854a868f056c1a387e9069e1ff41a3807380e608e437743558842137a1a7c347069e1fa41a8c103020e33aa1a7c34700e608e418786210e9d0d1e1a3834f005a18d21a7c34702250d2613689a7059a25a21a3c347069e0d440e58355069233f21aac1cb0692128a1a8c8410de90d3e34f8347839622941a38103020e33ac1a4c9a7059a0ae41a9831d06fe0cd408782e8868f1884083810307ba2eca19ec62118b50ce6083862e865b3484692829518f9056e0ad8101020e33ca194c3a5074212bc4a083d91042))))) (q (q (q (ReplayFast.packedGroup 6 0x28ac13383d30aa101061498e14807300ec020805100e600e42d48395084a11743148af103e604140ff84db0e62093c6734039872a10942d487ed15e607cc13680390e361c5c7488e5d07a202742258221100a101204ecd93040e38b2039c073013a1fb431487b9015a01940828b93185607cc26d8367088e22c206ccc6711522ff204ec0ad01b101ce039809d15f604143148af914b10276039809d15c618a401481cb02122264503409d820a01ce06c8afb042e072c0398d3b19f614b4187887680e701c457c811280e3040c12b405180760442020c03b008203f4028807107be3b2c26584590a1e10a44c84071834202b421880e5002e0e5476585bf00e201cc2b187770a1d014605680d9015a00a40e58109020a305c44c880c80830e5401d80410222014402c8425013a1fb4084810519ce04a40b3876a813b183435f83d315e607cc1368e8d118a0c1c06f82bb05c60272028c7ed00a203640848ac3020a09b42258527080e305a06ccaf303e60364080880d187503664068c2680a32bec0254041807603640888395084a00a40288105021218a4020411180520bba06cc0d9009728fc02540d995f603f40288105021218a40cb405195e609a455e403b80a200ec06c811108fa121208cc065086614bc380411182fa0e6c08884250232384c3fa8bf482330e6c088842502fa046413682070d52360c266857482332fec70c81f302ed04460be89db08b611da06cc0e7042e241c3bf873908ca211c2bc84b7098e00a40e5873d0b560dc428a857b08c6078431f85f506821794478821515560a8c3c886ab01b1014601d805102a220ba028c051007603f401480ad042e0eac22482d309361be40c08a3703e61242028c03b073601440be8119084a054408887b918bd04660be811902a209b43e8815c82a3189423440518076014401480f3042e112416981510df1065e57c8c1682a3040c07b412f8c421894714405181fa01440a88afb00de0e6c0978afd05262f42097c101178a04bc2c78bbc83031884155415181fa2bec028818109d22ecc0a8821917a906060c081010f722e4a028c05109d22af2028c0511579060608082f08077285401d417d8052085c0a64179820230b207ec029007d00ee01d80fd0736085c014814d084a09d4088c79d0526318207ec0fd00760444253827502ef0ee449c824e81c7135407140fd80760e6c10b8029029a05dc2128275058203f431087b881fb03f43338c6082ef00ec0148217029a05dc08ccbf502322af20bbca0d02bb0a4c5fb414d864a378a01dc03b08ca050e3bf8907098e00a40e5847f14260fb43508460809f0b4c303403b8076005c009826d005200fc027823f09f23af415e87271cee0ada027c029007e20bc136813302022e5461e82bf150900ee01d802901d603cc0838103067e33aa01dc03b005208b4079803f030a013c2788423112a1494169882b020e30dc1dc8c388077061425f84c3005200fc09880ab09e20f94079889505a605343dc823f007607cc0a1414d829a041c0a8c5b3172905365068143820e060209dc107182d04ce3108c2882430bc4080818082331884708411183da04361c5837111e903f63108c64809f147426184bf009d02f6226875d0ee2069c23740bb8c76179204cc17d11fd021e02c8098802b1d8400a4085858a154c15b407b9a4204046bc404b94ba297a014c029059a0c7c0254029809609442f4802914e207d4369807b03860834090407b858a0a9c2b24029809609442f48085023200a4043807b02162aa40828cfd1832149c047407b80f62aa46248cfb02f23752043c0870176012c12885e9010a28fa05dc029009609442f4808501762934014804b04a217a4042819f02320064463866b0e5a06741b4883711f2106c21e82c90aca07b45218a95031a185c2cd83170d5a065c0a887ab122601fc71040bb8bd209445548ca91b8e231c335841b0aca185c48940878096094432f82b1058a08340e14085863621ba03dc1031a7635041aa8c2680eb16ac09d4015802a02f428581431412289407e404b80ea041403a804b15a501d6119804b89fa012a039c40b0ede01c61d78f2f0765012e1a4804b0ffe012c0388029002201cc123834b10ba3212039c20100220d2c014885d118101c6038804b00e600a403d807519f6021418780651c9a09ac642407580520a1401480870e3e01d203dc02902ee091a039c029009601c403480850176179c0398e250456396420d83d1082a105c223807b060501ce014804b00e201a403980bb942a1602042c247178234d42f385ec80e7179c2f68af280e3012c014807100e6020469640738052020456e4071809600a40398d2d022201a403840738052012c0398a6100e3179c00c842f026201c41d984d10c6e21c203ac10317c101ce014804b00d2044456e404b80962bac119804b869201cc561807500e6021408281330c4616dc3bd84b30a4e0ffc025844709aa1d9c1e985c30795021603980bb14dd01d60398075002a18a4184407580e602ec03a8ac1020a01ca03aca6f020a01d4614862905e901d6259852706ba0214611407380e601d4014810d048e00544e18a251909043603a801504020c2203ac0750052043203ac15d005201cc2e18075029a309c123820300020094124414d805202bc25d873308422ba203ac0290176) (ReplayFast.packedGroup 6 0xa402780210cde03cc036810706e6111c0a78d9280db00b432d404f805a09b402785f9057a2a14036404f8b062eba023c0390ffe01e4028808b007200b4023802115de170c016823f154a26b40598cd0808f00b4136804f03e62a1402382bd0bf23042027c04f173e063c5ff4079811600e403c808d0c522af41cb842515e1023601c8079011620d4506806c80f313f4028803900f2170c2fd407980720094045802d15de2a942e189ad158d014601c805100f229bc1cb8029011a0084337895506f102363148109020a04dc014838c80f300e40458051011a01e423a8a00811b18a457c407980f218a42d94079805a026457c89f280a300e4045802d072e014401080790cde11d46e3830f04da0dcc1f58e4d088e1ae404e84a102ad01e6016847518c609b43dc86b9013a011c0f683eb0715014601c808b005a0244136805100f22fe42818cc680f30f8c35f4051805a014404681f300f1024601c802d15be00e4012808b0342023604685b303e600b4014880d02c2052c08f408d805a2e7c5e0808d04321ee40f683e318060e2c361408d901a2e7a03ccc6308ae331a028c02d00522fe403c805102961b0a036c02d15e501a65808c80807300e44174047847e1ec201cc0470fda011c01c808b00d20f1c056406980d201b4048810119020234699409180d201b464a8d8b011b09ac092880680db0e6c212806d020228345e7406d941a2ef2034c091011a06fc11f80690166044a034c53b08fa01a4255897700da0c4c42a408d812202340df8aa512160304056c33919ca040c6a740918122040461189651a6502464e08d8a811700a40674079975e1f4c5cf40478076011c048404f8c522eba023c039007602bc056808b01da01e4023871b019618a4312804f19ad011e02f80df0c521d6c03c804702421dd40808c8512a6350a090c079073209b433b85c114320b4c2b88453190a04040ee40479216011c36140ed807202bc01d80ed0159044617f89d681db022c1cc842501da1c3c38d809903e62aea076c08b0732109402f80ec808f18340148399039609b433b82270b82286415782d307a615c436b83a1088e135420d8991008d03b604c80df8bce14f204cc62915e5022e04c8a5702220f1c50a81130bf20af416580ed011608e4312805f01be003c493411390d62282088c399084a0f1c52b8a150c4a037e5f2810317890266089871b073a037c088853b0131037e0148399042e1094090844905a6074c0f980de824314ec0f483d90241044e09181118052085c22482d304da075438b8e5d084e0f3a06fc2ed05e102b601c803b015e02b4088879d01be1e74089871b019618940278c148227048c50a8113183230242f98c2a8247242c3ad80690a7612b425584d5095e1e4a08fc6290991044608887e2809f013c71e4111815a242c08880c10f3a044c09d8c188227040c0bc41118f3a037e06f8629184d037e080810518750306032888708fa14ec2558931095e11644df83a4815b0e7406080ad00f21d6c088879d01bd04460348110815b1c3c39580cb0f0a02b206fc2ed0265030603c80df00ca00a41ce82170226047c38d883303da03041508448818301941ce853b046e12ac47f83d30a3a194c2b18055082603040b1411f8eb6044417641138f3a04ca088c53b095a23fc26a86530ea1037e09081f310661d6c48587bb0fbe12640f988330eb61eec26a890b0fbe12bc254804b03e620cc3ad87bb09aa165413440af85262b0c01d80af0121036630185b90bc502be149803b0072036456380af14ae037a07ec5c10cee264c50c84d509e213ac16980ab0c36150c091850c81bf037c072c0e50c4a34fa072c101024d037e1cd80df177e264c21284d50dfe320a06fc39b01be10940808c971092264a06fc10117a1036605780d90f3a189463740d981b2037c61240d981b2037e2e0867702da20aa06cc101187102be05781010c423652057c6211a7902b63108c12812312e47218e3d0f123aa40e6407980f218a41234079820a02ba028c629023d00ee0148092807300e401d805100f2217401d80510122285404ec6290c4a3872048c5e70b8e28543128a5480f30c9c2f385c712e9014601d80290072033c0288079012216a4217813d01b2041461188a91779024601480cf024a17e43d182bd0bce10bc07682390c02185c2d740798bce17e449182170052039c2e38aa308920b4c319823900f1014602180510052033c57c8abd0b5210bc09e8b9080a318a43128a1519ad00ee01d84a7052613ec1498274807700e401d87ed1212217401480cf0bf20af40288739011b18840a0405184d62a14076823f173611940b8403b807200ec028885d119901463148091002e014404e8101011a364a04ec08d1a7502463148029019e01442fc82bd01da08fc1498c6a80a318a4464403b807620ba020c437146900ee02887390c42010401d87b50415014601480cf0c4a188402887b50bf209ac15e8a85012211940a18c00812313e46364051808211940a1855919a9010645a803b9a7a1ed46434039807600e4020805080e717042fe404189f6010456f8399015a1094314809c80830104568804101be02440398307152d037e54b830705760b4c084882b186901ce15d82d300e60272056c62902122be461a409d957a227a039c4b9025a398472181ed03aa)) (q (ReplayFast.packedGroup 6 0x4e01a8029019e00f402680130e9a03dc00180f8809b00f401a802d073604cc0158b27027a106c026874d02710136026809e827303dc72c8ecd07a204e44c488e5190504e64b38d3f0ba234ca099c03d006a00a406781330e9a03da099c035005a39641e88139026601d455e8bc5177a17445d04133806a17ac55e8133174104e603180f98972390c36e87730f123aa401680350bd21d343b28bc5177a03e45d941378bd21d92099c03d005a2ef45e18295177d017655e803480170174005411b823618a4674412788f20d644ec84ac80a716742d582c2806b00d40298126806b00d40934129805a2512093c86704090206175806b0bd6141c11a404d8a6a1e343764033902a01ac2f58081085e148c02685a50aae1a8403c858d0065049601684ec80ef01dc3be404382e6010a028c02d00a1005e00b841082470024090411f868a26ec36741138896184a07cc2d509ca086a07ac16b029212aa073ce311c3a301438f8d4281af008c01b405b8c0617fc245815880af00a416840418082346c0168d1300320b241628cdf09ca016c1ab80bf11aa0f1402b8e870a4a081418c8164808329ac020816f0409010600c804080b7006407d80418592063201ec4c70956010415e852509520914016811301ea0dc428a83ad0c7e106c073811f0bea00fc02d85e503da00f405b836f080502de1e280391bf500f602084c709561ce4165893f096e03d41b884a90a2a18fc08f88f110760eb42fa85e5054615e401680e70b56118c0d7825d007a035c03681ed022613544b880b7078903d608980f9098e03d42554041898e12ac25486470c8a02c402088b88227091426384ab095206bc016884d006e144c0f580e7108d03e6122846508fe19dc08940f5805a1cf425440ef81de1ccc6f340ef81de1ccc0a640ef8e662af45f5407780ee29c2076c537032a3d02066cd19020235c205fc5e7085e08a410240878c4a0f7203ec6770b8219a41af807c80130024212400b801e0034004c0090736012a004c39b017e0024005881b073602fc533400b873602fc0054009807200242de8297072e0e6404380cd089e114c6fd40cd80720e5c1cc888a810f16f414b803900120e6c1cb8399010e32f465d849d197d021e00480ed072e0e6414687e4801300241c380ef001e0844567400b8212206a004c00901da002c07780d30326003c06682b90ade02a40bd8337010d033600480ed001603bc0698ea10b120e5c1cc800f02aa066c06640ed8b7a0a5c1cd80bf01da17c407685bd052e0e6c05f800f01ea0a0c054831302f612f404340f58012003c15180f5027103b61ad8276817f16ec4008030816718344d382e3059d01b61cd806d0b8202cc45d86e501d902ce03680b3128e00b401c80bf1976188450a8667197902fe3a6806c8167032c01b406d816602fc422806d0242251c016803901f2199c65d40f981660fec0368121128e00a41cd86e5055a03e2059c06d0242251c01c802d016632ec66087bd192102ce0368121128e02fc0598519005a335466587bd192d02ce0368121128e00a401c839b016632f437282ad0b6a03ca059c0bf00da04844a380390bce171c35d839b0bce16fc2d085dd0166226c30d842b153904861908036822302a4516873a817f03b4088806d0bd204842d083110662013c05983f50c3610ac2f286010cfe088c05f412181da0a74156806d0fd203e6079802d02063204644895b190501b607c806d128d047e073823c8227131c483877f07da18fc058846081f300b401b8619022217140fe81a905ce031438a8371091e0fe451e872d05c2057a062c7db0de61a0a036c02d005200e4067806d108a03e40628abd174d03e601480cf157a2eaa062c06d108a00a40678abd176213cc3338bac80db00a4067802d01da03e455e8e590b6e2eac5d88ecd07a21aa40368ba913d2153c0f683d309e600b45d58bad0146112c079860f055a0312036c02d1756039c0368bac81f300b40768029019e03e408981f314ae047c3128cc8823f241c07384d5023e0af42b981b705a61c2c1868e610ad208f208fc6bd155d044e3128bb0822300dc0768467134d03b606f894700720f2206fc7c3006d032e30c82e5103206cc15d40538c32014c43e81e4818f071c0e4825f03ed014e43e8053046103061df87d6817f01ac0ec855f04fd02ce03580af837600bc02ac91b06220dc428b8054814b10bc25f83ac813f004c258842d0279027612583611305026604c82b104a6051c0ec409994e205d40fa405384f609340544011814a00440fd801f00a602fa03ac39b044d014e09c805300ea0a6204bc61902be02fa01ac035006d025603080d68123042440b408d9a2e022e0808d6e80f3105c45b8414809b23ac20b40498bd2089c33b85010b8226dc378825500921ad41458087066602a4109838b009a0fdc088406d8eb625fc483405180d60d9c1b580e70cae0252027c049018e10d441f8a090ab6027c15280ef0b59011e34786930c1100e60458051007201e4023862910ba013c314806d0b66165c04b406d8c5204243dc8c0a809f18a442e83970052013c03680210cde0de2036c62902122af45d1404f8c5201b4027808d11ee303a046c10905ea325a036c6291579013e5d682f51721011e4178079011600e4023806d0b2e013a036c04700f2022c01c802d072e) (q (ReplayFast.packedGroup 6 0x1e3c1fd8099056604a406b80a7007e04a404c808f006e1e3c02982df0a6214dc0558371018a1bea01fc12901ae00dc0168099025e023c01f878f00b207b417e809500e2075c492409580a60b7c29b83fb005a118c06e86c513360ae2047c129005a02b404783fb0002035c04a80a785b617143f84095811e0fec000803701ae018404c805b07021fe4165892502fe0c4c19b833b018a25dc0768525014e02540ef81d70bc60b9c1b88508812b0254249878301fd029e016812f08e5016e003805b0151027e18a86c501c1016e0008513006d00060008007863229b2000c0010f86082430c809902be07dc0e1872d01ea0b7c029853100b611142dc86050fe206f40f340018412186400380010046166409f88f1013b057c0fb81c48133213406580d6811f00b40108081878e1ac203fc5e7035101f657d8190807700ec68040778006000406e407184f20a04054406b805a34ca034c5350231019e00583dd1799018e0058d6680bb002c1f086250d5d0156016867d0c7612a4255853709fd014661880091795013e005802d078a02dc01c8a691bc101360168847019100d618a819880670dfc1978335021e1f9a017c9f50179004e4c28685130d002e0058012804b1c3c38d88128027004c01a80290206038a010c02d0159002e01a8029019e002c0128a150bd60e640198021105217742d085c70a4a24b402780510472088c01784470afe0132028c035009e29c4040826708360142027c6210c4a013a017c02f023e013a028c54d00a2220416a8a5280a31ccc25c84bb1c86013c40f8702809f040c6ec404d964e01da019c02501320dfc01a800b142a072c027806b00a2148c1b5842f006624fc2c08081047200bc02683ad07e210cc2998103020a3752026c06b0a4617ac3e28637063603443aa402f8e12233a012ca1500ba00bc02a8025001601c4017805d009a015601a81cb009e00a401e8063006a072c027806b0bd601a4057404d806a0174012800b1cb2040c082866107a232a42e88a151bad00be03380350396013c03585eb00d200bc03e86ed00aa013203ec05d00d60094033806908d61efc02540698b5610ac3be831105f2121c2414067806a01ac02e83750396013c0148063803605a202ec02d009b012c012c03503960cc4027806b0bd618f418d809d0ea9002e012800b15862054009804a8093170416e867b1431009600580131a76008640a804a8017004c01a8029019e01240128d430c4a002c69a844b088633a2005c5c3009a34b402e8bc10042002c034404d806a11d455e8bc0804b009401a80490052033c0268aad0c520fec0318d29039e2ef2031c7891d5200d401481f309ea06dc16982bd1e920de2012c0350052033c02483b50a4e00d43148e591d9a1e04026802518fe2af44c44025806a18a402683fb0052009408580f3055a210c47b83e3157a2eea026c0350c52396476685270f0228bc0268c891856002455e8bc4809b39647668527145e3bec3ac8737060e01343788c2311ee2e4a026c0351cb23bec39b83070f123aa427a875f05a60ad2024c04d155a01342258035002600a406785c100c635040338d2d011e2f0402483d30716150c0f6861700fa01fc385870f1d5232142ea8e910f1200243078c270d1a28ba024c013006a00a4067804d089617040318d4100ce34b40478bc103960e9c0248c2680fb00d401480cf0b82004c0da81b704720af408789d711c220741fb8511016a17d41c5807d0bd211ea047c1f3123a14843a984af1d5226d2033c5c11571018e01a83470c4233ec25c806700c634b412d8c8513c62f043e584f480c700d431084b91cc220e4225891d143a2f046138009190a04ac674404d806a004c01480cf009a18840318d350b822af45e084750042002c69680698406309a031c0350052033c02686211cb23b34293878100c6320403481cf157a2ef2034c5271a52023c50b8c2300122ef2031c5c1006a00a406786210f1239f447b8063142e2eec5d08631004a1022031c0350052033c31088f70b8212e472187891d520a3c1f18843004a04dc5d0404d809a004c2528d34809b149c01a86291cb23b343c084b91c861fcc7548029019e01340e780691a6e32045de806303e620f427a81d104720b4c1338073045d01a62e083e30296210c01288ba809b149c01a86291cb23b343c087f31d5200a4067804d1a5231fc69788f7004a2eec3d38124809b149c01a86291cb23b343c084b91c861fcc7548029019e28bc2528c811846018c00481371779004e026802d00261d3469c4013809a0304009874d1a7d004e2f48035005201a402680c10026125c14b80f30146152c083876911de1de426a8e7d07ae0f5425780a7095a0e942628541083e15ac03a8ae515c2139a034c04d00261d34698404d81820134009802d0c4a01a404f8d2880d31894016839b006a03dc699856d184601a43e48ce481ef189401a87bd19ce00d472c8ecd0052028c071c86701e5030627985dd0a7617ac1cd822709ee33b204fc6671a55013601a8029019e0134310805c809b013401a8029157a033a026c035005200ac009802d039618940268d37023634e4306810d042a0a8c154810714a233da026c625006a00a406781f30056004c0e5804d1a5e34c430680750cee264c2e082af01c62862026c0350052033c1ec80c10069) (ReplayFast.packedGroup 6 0x4844c785bf0bce28746bc401f802604543128021002e004c007800b11c6218c169806d057600241838c510d9e149425584ad095e1444399841b08420f142f38024802f004c00b800f0042002c1cd8de7013237e435485c50f0635d42df826709ca179c2ba8df2802701240178099003e18ac00980170042002c1cd8df90b8a35d42df84e50bce20e46f94049803e18ac0098021001600bc04c84b91cc20f745f9839b0b8a019c2df893d0f3500be00f862b0026005c00780210016379c1ee8be6803f003c00583c3005e035c00f80330092005c010800b1aea021c5e640498042139447182d3028a08ea019c00b013214a200fc0210016005c00f402f802e008400587c3003f37dc00983dd17e1004604b801103f6007c1408a74803b17140fe81a913e217bc1734017807a004c02180210016199c03d40138016188410e400f80260b4c005801d001e005c19e800b07d2170402480ad005200840e5802f0d221de40368225098612fc0ad848d0e0a02ac30d8437150e222410a4017801e0074005803d002e013c019805e809f0084005862518ba1a446fc40338c4a0f1c041402594f6046200bc021132603f405884c51425003e00e80290042002c19282d3039600b4007800900b2005c02482e300ea062c012862117e200f44c980fd055e13ac5104025805200840058325002e07cc47e8025057a1d6c15c8033015a013c02a8225088203ac050405592a20082027c0210b4610fc4bf8874806700842b080fc802f008400583e900ae00f452b8078801f0074014802100160c94169806d001e00bc1f48057007a295c00b400f80da0074169800f005f008400582731d6a114c76c8571017a02b2007c00f00da0084005805d005e017a00ec2d30972390c039801d00de0b4c010854d009e00a40058325025a07c40f682911cb23bec7668abd03962a2c016839b00122bfc524854f07ae0f54138803317da20e405184d517b612a425684af0a4a14c429b80ef083e01545f984e10d9e0c8c34a4055805a0b8c2e0810d035500ce005800900de00841cd8a1517e61ef44c7401d85a600842a6804f025a07b41338029001601f4047805500d60f4c00e80f3020e199c6bc401d803a072c0168061006616ac2cd846301ba0d5c04d84eb013e1e4204dc357095212b428d86c50bc617043c8406b804212e4730800b0a9e07041de4055804200a40058325157a01aa019c1cb00aa186c019887505e6178c2e082c30a6e0b7a019c061110e02ac18a853701da058c019813e80ab179436082fb12de01543f3408f878e002c0ad407d8972390c039ceb500d9013e010802900160c94021827300da008455e800b00d6013c3338d2080d7008400581ac809f00a403e40179d6a114c13987170ae20f442e88df8802700a4010800b009e004c01e843f0d7e11241e980eb002e0fa40c483e48027013c009806f004200a4005839b064a01cc55e8e5909720f4403581db0ba2096c2e08df880d7008472c83d10052002c1928abd056e249407a82bb024e0af44f4874903da08e403586f70c2e023c0048bed1072112c26a860f10961f62047c0210396002c03685451536114c09a4073857601cc014802100160c9418382b7057a27a43a48abd03de023c5f98009001e01b402e85451c09023e72c8efb0c5601bc35486cf0d2e0cac16b84188027013c15d800b0026089403980798c4a37e2009c0290016249415b801307d2012416840138576049c014802100160c940e5802d00e6295c02b8009001e01b402e8287051a017c15b802104e6114c3bc816b0025017e3128e0480bb00b42f3805f086a28241e38079090e026a02bc62517e5013e15d8307056e0af449280210052002c545832500ae013c18e834300ba029c4f487490a9e39640f781f107ae0f541e88efb011e09040578083142a227407940af8d6e0a6c35b86a90e6e1a5c307854908a21b62047c0210016316450a808e814f002c05380ad830e28541f440a7857601cc312808380161d0202ec04f0052002c02b82bb07f603cc040808300e6017450d40838042002c348833c809f00a4010800b00ae249415b8083009e0b4402483e90ada023e62e87bd1865013e15d8319124a0adc02b83c7009e24dc0108073110e1cec30e808f07a60dc41fa885103d1023e02a85e481070aec18c8925056e015c1e3804f126e00840058307010601cc39d8e050c3a1894367854f0a4a0f4c05d84aa8107002c1e38d2105760c6449282b700ae013c49b8029004203d416881871c060e1c180854f045609941e9841b01b1013e01481cb009e00a4010800b064a020c5cc8c1f0896045a041c691004101ae014802100160c9415e87490a9e08e41e981a30ac9015e014800b00ae112401e84e280af0f1c49282b7001601ac01e805700920fa403d80818cce0082035c00b01850086010802d001600e468f802d0016008401c8304804300b40108081004204a4047808300d5023e2f3823a807f00dc3c7809900160acc22482df05b60b84297818b0dee2a8c44d82b8804304a4047809907f600843e180db11aa001c159402187f604a40478099006e035c01f8021012b001c04a8313013e029c13c80b900e1029e02c802d01a6037407887e10191025600385131341014e06b803700160adc49282bb058e01c418e83f303c500fe094808f006e)))) (q (q (ReplayFast.packedGroup 5 0xedc4718c008023000c04c80010f86002c06f80090736008c02c800d001e00841fd8005006600fc02982e1006a062c03b80d504ce09e4038808913421a8c18382210c0a1c9c30b85d50225001600180990002037c01180948007000c036800f007200541e2802104de02f43688183008e1512001c00f007200541e28001007a001407480030042112c3bc84af13ca259449d87d50836253c0808050800b0004166800314ca0bf405987e68007003c01c8015078a0004010800b047200441308005134e097c12c804500060c1c1a9821f02be044418e872b0c1a0d04748809f02c6149471c40118472003c01c8015078a000401e8021001603a410289e5089614fc33388ef0c4a0f4c00882bd05721fe41838319043e1b4400980bd070e1834036826500122fa2009c7e7023a0e2a008c59f0d26112c0dc837d080900060008099001e00e400883c5019a188404040118002026400a4001853e0004015801b002200840058325003a004c01287890a8e3aa4368801f0102318200fc785001d006e012800f003a00e4688800f007227e2000c01d0056003c01c80130076007c1cd8001006e006c52d403f809a098a01dc01d00260aca019c37706fe0c742b7402f8ff2016a00ec02f003a00dc28985c501ae1fc416d82e1015200ac010800b064a004c0078033057a0ae43fc830701e600ec15f874f020e08fc60b403b805e007400980370a26171406b87f105b60b840548033057a1fe41a880f2806700bc00e85c501ae1fc416d802b018a008400583250026003c43285c506da39640f683d10bbe079c30b8267026a184422586a918dd007600c8619003900be0078039005e006407d80410066040c3cb4033805600bc00c80fb030a2a3c0428019030a130c25f80fb059204c40c680ab07ca0c64564853703f100be0078039005626e4007803900422be401d81011ab100ae009800f007200ac46a801f0f1e00da015c0250026020425340138056010c1e380251472010c1e3800f0072004c4e7402b804a00bc01585e7035200da017c00f0bce0094005802d00ca06ec0348371014a00ac03f8af9029900ae1e3800f007202fc4e74025802e00941ce800f004200bc0158af901260004159402f80420f7400b80250b8a0e74091802f17a20e7c29282de805f003c0108081180221b435484e500da090c3b1402b80420f7400b8025010230e45ce867118dd00960078039003f02041e24017801e00e41cd85e7078e16fc2e28204802b0f1c00780390409004e1e38015007d003e009800b001e0f0a009c0330026008400f84e5001e018a009c021003e13943128017002600ac005839b0b8a) (ReplayFast.packedGroup 3 0x24000886700950026575800115d9001e04880010119001600087ec800700043e18030800300840078001000602643e18093002e0024002896501ca2be2002c0010006008404c87c3000a005c00380f3001e002c00080030f86001400b800713ee03ca005c2891475002600080030f86005c00380f3007a2292003c0030002001c00483870171002600b80050006000402d82cb005d001600b80210022000c04c80010f86002c06f80090736008c02c800d007a003c0168005006600fc3398053095e0b4c1708035031601dc06a826704f201c404489a10d460c1c30282210c2e1c9c39585d51216129c30983a30fbe)) (q (ReplayFast.packedGroup 2 0x5400583d90b6e1d9c3ad84b50212054c07340158002000c04c8580801f033c0068027001d004e537800115bd004630c80c705920272007c7c3013218640fe89a90b8a22cc17382e1037a057c16481c2801b033c00680cf00520242006c0010052345c00080290115002601c8008801700045788af28013) (q (ReplayFast.packedGroup 1 0xa40028091000200a40468005800200c40028019000200c4025827700210016000803100320b840084003819e0034009800f0002001419080990006) (ReplayFast.packedGroup 0 0x12001c00180010061000e0d88003019e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32731 : (runProg 6 (evenMask 217) (s32731,get4 s32731 0) p32731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h61 h74 h75 h89 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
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
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u52 := (R u116 Z2628 116)
  have u53 := (R u61 (R u55 (R u49 Z2692 49) 55) 61)
  have u54 := (R u118 Z2734 118)
  have u125 := (R u61 Z3105 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s32731 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1022 116),Z5828,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6861,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7660,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z282,Z4984,Z282,Z282⟩,⟨Z1191,Z6072,Z1191,Z1191⟩,⟨(R u112 Z2058 112),(R Z7044 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3094⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5246,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1452 96),(R Z6262 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2241 u75 75),(R Z7202 u74 74),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3454⟩,⟨⟨(R Z720 u74 74),Z5561,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1649 96),Z6596,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),(R Z7353 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4798,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5864,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1931,(R Z6907 u74 74),Z1931,Z1931⟩,⟨(R u61 (R u49 Z2898 49) 61),Z7769,(R u61 (R u49 Z2898 49) 61),(R u61 (R u49 Z2898 49) 61)⟩⟩,⟨⟨Z298,Z5058,Z298,Z298⟩,⟨(R u96 Z1229 96),Z6134,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u9 Z2102 9),Z7069,(R u9 Z2102 9),(R u9 Z2102 9)⟩,(R u118 Z3201 118)⟩,⟨⟨Z518,Z5287,Z518,Z518⟩,⟨(R u32 Z1522 32),Z6324,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),(R Z7230 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3514⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5618,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6731 u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z7399,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3824⟩⟩,⟨⟨⟨Z181,Z4862,Z181,Z181⟩,⟨Z1112,(R Z5968 u75 75),Z1112,Z1112⟩,⟨(R u118 Z1969 118),Z6933,(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R (R Z2994 u114 114) u121 121)⟩,⟨⟨Z335,Z5105,Z335,Z335⟩,⟨(R Z1330 u25 25),(R Z6182 u74 74),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2165,Z7116,Z2165,Z2165⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z618,Z5362,Z618,Z618⟩,⟨(R u96 Z1561 96),Z6410,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2345 u125 125),(R Z7275 u74 74),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3617⟩,⟨⟨Z926,Z5724,Z926,Z926⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6757 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7432,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4911,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u118 Z1140 118),(R Z6036 u74 74),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2021,Z6993,Z2021,Z2021⟩,Z3044⟩,⟨⟨Z354,Z5185,Z354,Z354⟩,⟨(R u89 Z1397 89),(R Z6225 u74 74),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2206,(R (R Z7176 u74 74) u75 75),Z2206,Z2206⟩,Z3357⟩,⟨⟨(R Z665 u73 73),Z5520,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1606 96),Z6468,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),(R Z7312 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3654⟩,⟨⟨Z982,Z5764,Z982,Z982⟩,⟨Z1846,Z6786,Z1846,Z1846⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7504,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,Z5833,Z1027,Z1027⟩,⟨Z1901,(R Z6884 u74 74),Z1901,Z1901⟩,⟨(R u55 Z2796 55),Z7671,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z286,Z5002,Z286,Z286⟩,⟨(R Z1198 u119 119),(R Z6102 u74 74),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u112 Z2067 112),(R Z7051 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u61 Z3109 61)⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5253,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u61 Z1475 61),(R Z6282 u75 75),(R u61 Z1475 61),(R u61 Z1475 61)⟩,⟨(R u48 Z2255 48),(R Z7207 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3488⟩,⟨⟨Z735,Z5573,Z735,Z735⟩,⟨(R u96 Z1653 96),Z6624,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),(R Z7360 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3763⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4808,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1082,Z5870,Z1082,Z1082⟩,⟨Z1951,(R Z6914 u74 74),Z1951,Z1951⟩,⟨(R u61 (R u49 Z2910 49) 61),Z7794,(R u61 (R u49 Z2910 49) 61),(R u61 (R u49 Z2910 49) 61)⟩⟩,⟨⟨Z309,Z5064,Z309,Z309⟩,⟨(R u96 Z1238 96),Z6142,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7075,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,(R u61 (R u55 Z3222 55) 61)⟩,⟨⟨(R u9 Z525 9),Z5297,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1533 32),Z6354,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2313,(R Z7248 u74 74),Z2313,Z2313⟩,Z3521⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5652,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1753,Z6738,Z1753,Z1753⟩,⟨(R u112 Z2480 112),Z7408,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3828⟩⟩,⟨⟨⟨Z186,Z4867,Z186,Z186⟩,⟨Z1124,Z5983,Z1124,Z1124⟩,⟨(R u55 Z1980 55),Z6939,(R u55 Z1980 55),(R u55 Z1980 55)⟩,Z2999⟩,⟨⟨Z342,Z5128,Z342,Z342⟩,⟨(R u89 Z1338 89),(R Z6188 u74 74),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2176,Z7135,Z2176,Z2176⟩,Z3320⟩,⟨⟨(R u9 Z625 9),Z5423,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1577 32),Z6418,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),(R Z7294 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3632⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5731,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1809,(R Z6765 u75 75),Z1809,Z1809⟩,⟨(R u113 Z2616 113),Z7450,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4925,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u55 Z1155 55),Z6044,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R Z2027 u119 119),Z7006,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R Z3049 u121 121)⟩,⟨⟨Z377,Z5192,Z377,Z377⟩,⟨(R Z1411 u75 75),(R Z6234 u75 75),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2217,(R (R Z7181 u74 74) u75 75),Z2217,Z2217⟩,Z3385⟩,⟨⟨(R Z670 u73 73),Z5531,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1628 32),Z6534,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),(R Z7322 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3661⟩,⟨⟨(R Z986 u81 81),Z5792,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u116 Z1852 116),Z6816,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7570,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1034 116),Z5846,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1918,Z6894,Z1918,Z1918⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z7738,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z290,Z5019,Z290,Z290⟩,⟨(R u32 Z1206 32),Z6112,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2074 112),(R Z7056 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u61 Z3121 61)⟩,⟨⟨(R u9 Z465 9),Z5270,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u89 Z1497 89),Z6296,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2269 112),(R Z7217 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3496⟩,⟨⟨Z749,Z5579,Z749,Z749⟩,⟨(R u96 Z1657 96),Z6713,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),(R Z7368 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3769⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4825,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1090 u81 81),(R Z5887 u74 74),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1957,(R Z6919 u75 75),Z1957,Z1957⟩,⟨Z2962,Z7830,Z2962,Z2962⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5072,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z6162,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2138,Z7087,Z2138,Z2138⟩,(R Z3260 u125 125)⟩,⟨⟨Z567,Z5305,Z567,Z567⟩,⟨(R u96 Z1547 96),Z6368,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2328,(R Z7255 u74 74),Z2328,Z2328⟩,Z3531⟩,⟨⟨Z883,Z5684,Z883,Z883⟩,⟨(R Z1762 u114 114),Z6746,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2484 112),Z7414,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3832⟩⟩,⟨⟨⟨Z190,Z4876,Z190,Z190⟩,⟨(R u118 Z1128 118),Z5996,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u55 Z1994 55),Z6959,(R u55 Z1994 55),(R u55 Z1994 55)⟩,Z3018⟩,⟨⟨Z346,Z5147,Z346,Z346⟩,⟨(R Z1359 u74 74),(R Z6200 u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2185 u74 74),Z7145,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3328⟩,⟨⟨Z634,Z5463,Z634,Z634⟩,⟨(R u32 Z1582 32),Z6444,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),(R Z7299 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3641⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5743,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1817,(R Z6771 u75 75),Z1817,Z1817⟩,⟨(R u116 Z2662 116),Z7458,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3868⟩⟩,⟨⟨⟨Z261,Z4932,Z261,Z261⟩,⟨(R u55 Z1166 55),Z6052,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R u48 Z2035 48),Z7019,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3075⟩,⟨⟨Z383,Z5213,Z383,Z383⟩,⟨(R u32 Z1431 32),(R Z6242 u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,(R Z7189 u74 74),Z2227,Z2227⟩,Z3395⟩,⟨⟨Z692,Z5540,Z692,Z692⟩,⟨(R u32 Z1636 32),Z6560,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),(R Z7329 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3670⟩,⟨⟨Z991,Z5813,Z991,Z991⟩,⟨(R u116 Z1858 116),Z6826,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u118 Z2769 118),Z7643,(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z5856,Z1044,Z1044⟩,⟨Z1923,(R Z6902 u74 74),Z1923,Z1923⟩,⟨(R (R Z2866 u52 52) u54 54),Z7746,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z294,Z5029,Z294,Z294⟩,⟨(R u32 Z1216 32),Z6120,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2086,(R Z7061 u75 75),Z2086,Z2086⟩,(R u61 (R Z3131 u53 53) 61)⟩,⟨⟨Z478,Z5275,Z478,Z478⟩,⟨(R u89 Z1504 89),Z6312,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2279 112),(R Z7224 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3503⟩,⟨⟨(R Z773 u75 75),Z5583,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6719,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2472 112),(R Z7380 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3820⟩⟩,⟨⟨⟨Z174,Z4843,Z174,Z174⟩,⟨Z1095,Z5960,Z1095,Z1095⟩,⟨Z1963,(R Z6924 u75 75),Z1963,Z1963⟩,Z2985⟩,⟨⟨Z331,Z5095,Z331,Z331⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6174 u74 74),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2155,Z7108,Z2155,Z2155⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5312,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1557 96),Z6392,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2336,(R Z7263 u74 74),Z2336,Z2336⟩,Z3579⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5704,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6751 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2511 113),Z7425,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4900,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u118 Z1134 118),Z6020,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2007,Z6974,Z2007,Z2007⟩,(R Z3025 u51 51)⟩,⟨⟨Z350,Z5164,Z350,Z350⟩,⟨(R Z1383 u25 25),(R Z6206 u74 74),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2200,Z7170,Z2200,Z2200⟩,Z3337⟩,⟨⟨Z654,Z5502,Z654,Z654⟩,⟨(R u96 Z1602 96),Z6460,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),(R Z7307 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3647⟩,⟨⟨Z968,Z5748,Z968,Z968⟩,⟨Z1822,Z6780,Z1822,Z1822⟩,⟨(R u116 Z2673 116),Z7486,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3872⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4969,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1180,Z6064,Z1180,Z1180⟩,⟨(R u48 Z2045 48),(R Z7038 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u116 Z3086 116)⟩,⟨⟨Z398,Z5227,Z398,Z398⟩,⟨(R u96 Z1445 96),(R Z6248 u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2237 u75 75),(R Z7194 u74 74),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3434⟩,⟨⟨Z697,Z5550,Z697,Z697⟩,⟨(R u96 Z1645 96),Z6576,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),(R Z7335 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3703⟩,⟨⟨Z1017,Z5824,Z1017,Z1017⟩,⟨Z1866,Z6841,Z1866,Z1866⟩,⟨(R u118 Z2776 118),Z7650,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4746,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5830,Z1023,Z1023⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6866,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7664,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z283,Z4993,Z283,Z283⟩,⟨Z1195,Z6074,Z1195,Z1195⟩,⟨(R u112 Z2061 112),(R Z7045 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3101⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5248,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1457 96),(R Z6264 u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),(R Z7203 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3455⟩,⟨⟨Z721,Z5563,Z721,Z721⟩,⟨(R u96 Z1650 96),Z6604,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),(R Z7354 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1070,Z5865,Z1070,Z1070⟩,⟨(R Z1945 u54 54),(R Z6908 u74 74),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u49 Z2901 49),Z7774,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z299,Z5059,Z299,Z299⟩,⟨(R u96 Z1232 96),Z6136,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2104 u33 33),Z7070,(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R u118 Z3202 118)⟩,⟨⟨Z519,Z5288,Z519,Z519⟩,⟨(R u32 Z1523 32),Z6340,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),(R Z7231 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3515⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5624,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6732 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z7401,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3825⟩⟩,⟨⟨⟨Z182,Z4863,Z182,Z182⟩,⟨(R Z1119 u54 54),Z5974,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 Z1970 118),Z6934,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R Z2995 u121 121)⟩,⟨⟨Z336,Z5107,Z336,Z336⟩,⟨Z1333,(R Z6184 u74 74),Z1333,Z1333⟩,⟨Z2167,Z7128,Z2167,Z2167⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u9 Z619 9),Z5396,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1572,Z6412,Z1572,Z1572⟩,⟨(R Z2346 u125 125),(R Z7276 u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3618⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5727,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1796,(R Z6761 u74 74),Z1796,Z1796⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7444,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4912,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u118 Z1141 118),(R Z6038 u75 75),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z2024 u119 119),Z6994,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R Z3046 u121 121)⟩,⟨⟨Z360,Z5186,Z360,Z360⟩,⟨(R u89 Z1399 89),(R Z6226 u74 74),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2208,(R (R Z7178 u74 74) u75 75),Z2208,Z2208⟩,Z3359⟩,⟨⟨(R Z666 u73 73),Z5524,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1607 96),Z6484,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),(R Z7313 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3656⟩,⟨⟨(R Z983 u81 81),Z5767,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u116 Z1847 116),Z6790,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7522,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1028 116),Z5834,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1905,(R Z6885 u75 75),Z1905,Z1905⟩,⟨(R u55 Z2797 55),Z7685,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z287,Z5013,Z287,Z287⟩,⟨(R Z1199 u119 119),(R Z6104 u74 74),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2070 112),(R Z7053 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u61 Z3115 61)⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5257,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u61 Z1481 61),(R Z6284 u75 75),(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨(R u48 Z2259 48),(R Z7208 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3489⟩,⟨⟨Z742,Z5574,Z742,Z742⟩,⟨(R u96 Z1654 96),Z6644,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),(R Z7362 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3764⟩⟩,⟨⟨⟨Z141,Z4812,Z141,Z141⟩,⟨Z1083,Z5871,Z1083,Z1083⟩,⟨(R u118 Z1953 118),(R Z6915 u74 74),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2946,Z7800,Z2946,Z2946⟩⟩,⟨⟨Z310,Z5065,Z310,Z310⟩,⟨(R u96 Z1241 96),Z6144,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7082,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,(R u61 Z3223 61)⟩,⟨⟨(R u9 Z528 9),Z5298,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1534 32),Z6356,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u61 Z2314 61),(R Z7249 u74 74),(R u61 Z2314 61),(R u61 Z2314 61)⟩,Z3524⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5671,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1756,Z6739,Z1756,Z1756⟩,⟨(R u112 Z2481 112),Z7409,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3829⟩⟩,⟨⟨⟨Z187,Z4868,Z187,Z187⟩,⟨(R u118 Z1125 118),Z5984,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u55 Z1989 55),Z6943,(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z3005⟩,⟨⟨Z343,Z5137,Z343,Z343⟩,⟨(R u89 Z1340 89),(R Z6194 u74 74),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2179,Z7137,Z2179,Z2179⟩,Z3322⟩,⟨⟨Z628,Z5427,Z628,Z628⟩,⟨(R u32 Z1578 32),Z6420,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),(R Z7295 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3633⟩,⟨⟨Z936,Z5738,Z936,Z936⟩,⟨Z1812,(R Z6766 u75 75),Z1812,Z1812⟩,⟨(R u113 Z2617 113),Z7451,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4927,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1160,Z6046,Z1160,Z1160⟩,⟨(R Z2028 u119 119),Z7009,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z3051 u121 121)⟩,⟨⟨Z378,Z5198,Z378,Z378⟩,⟨(R u32 Z1419 32),(R Z6236 u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2218,(R (R Z7185 u74 74) u75 75),Z2218,Z2218⟩,Z3388⟩,⟨⟨Z671,Z5534,Z671,Z671⟩,⟨(R u32 Z1629 32),Z6538,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2401,(R Z7323 u75 75),Z2401,Z2401⟩,Z3663⟩,⟨⟨(R Z988 u81 81),Z5794,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u116 Z1854 116),Z6819,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2726 113),Z7595,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4769,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1035 116),Z5849,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1919,Z6898,Z1919,Z1919⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z7739,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z291,Z5020,Z291,Z291⟩,⟨(R u32 Z1209 32),Z6114,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),(R Z7058 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u61 Z3124 61)⟩,⟨⟨Z471,Z5271,Z471,Z471⟩,⟨(R u89 Z1498 89),Z6300,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2273 112),(R Z7218 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3498⟩,⟨⟨Z764,Z5580,Z764,Z764⟩,⟨(R u96 Z1658 96),(R Z6714 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),(R Z7370 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4828,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1091 u81 81),Z5954,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u118 Z1958 118),(R Z6920 u75 75),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z2965⟩,⟨⟨Z328,Z5075,Z328,Z328⟩,⟨(R u89 Z1281 89),Z6164,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2144,Z7093,Z2144,Z2144⟩,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨Z588,Z5306,Z588,Z588⟩,⟨(R u96 Z1548 96),Z6370,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2330,(R Z7257 u74 74),Z2330,Z2330⟩,Z3533⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5686,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R Z1763 u114 114),(R (R Z6748 u74 74) u75 75),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2485 112),Z7416,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3842⟩⟩,⟨⟨⟨Z191,Z4882,Z191,Z191⟩,⟨(R u118 Z1130 118),Z5998,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u55 Z1996 55),Z6968,(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R Z3020 u51 51)⟩,⟨⟨Z347,Z5157,Z347,Z347⟩,⟨Z1360,(R Z6202 u74 74),Z1360,Z1360⟩,⟨(R Z2188 u74 74),Z7149,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3331⟩,⟨⟨(R u9 Z637 9),Z5473,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1599 96),Z6454,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),(R Z7300 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3642⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5744,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1818,(R Z6772 u75 75),Z1818,Z1818⟩,⟨(R u116 Z2663 116),Z7459,(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3869⟩⟩,⟨⟨⟨Z262,Z4939,Z262,Z262⟩,⟨(R u55 Z1167 55),Z6054,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2038 48),Z7020,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3077 u52 52)⟩,⟨⟨Z386,Z5214,Z386,Z386⟩,⟨(R u32 Z1432 32),(R Z6244 u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,(R Z7190 u74 74),Z2229,Z2229⟩,Z3397⟩,⟨⟨Z693,Z5541,Z693,Z693⟩,⟨(R u32 Z1642 32),Z6564,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),(R Z7330 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3672⟩,⟨⟨Z992,Z5815,Z992,Z992⟩,⟨(R u116 Z1860 116),Z6827,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u118 Z2770 118),Z7644,(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z4736⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4775,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5859,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1924,(R Z6903 u74 74),Z1924,Z1924⟩,⟨(R u118 (R u116 Z2878 116) 118),Z7751,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z295,Z5030,Z295,Z295⟩,⟨(R u32 Z1218 32),Z6122,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u9 Z2090 9),(R Z7065 u75 75),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3158⟩,⟨⟨(R u9 Z513 9),Z5276,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u89 Z1509 89),Z6316,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2280 112),(R Z7225 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3505⟩,⟨⟨Z774,Z5585,Z774,Z774⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6722,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2473 112),(R Z7381 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3821⟩⟩,⟨⟨⟨Z177,Z4844,Z177,Z177⟩,⟨Z1096,(R Z5962 u74 74),Z1096,Z1096⟩,⟨(R u118 Z1966 118),(R Z6925 u75 75),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z2988⟩,⟨⟨Z332,Z5097,Z332,Z332⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z6176 u74 74),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2156,Z7109,Z2156,Z2156⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5332,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1558 96),Z6396,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2339,(R Z7265 u74 74),Z2339,Z2339⟩,Z3613⟩,⟨⟨Z920,Z5706,Z920,Z920⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6754 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2513 113),Z7426,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4902,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u118 Z1137 118),Z6024,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2010,Z6979,Z2010,Z2010⟩,Z3031⟩,⟨⟨Z351,Z5165,Z351,Z351⟩,⟨(R u89 Z1388 89),(R Z6207 u74 74),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2203,(R (R Z7173 u74 74) u75 75),Z2203,Z2203⟩,Z3339⟩,⟨⟨Z658,Z5505,Z658,Z658⟩,⟨(R u96 Z1603 96),Z6462,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),(R Z7308 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3649⟩,⟨⟨Z970,Z5749,Z970,Z970⟩,⟨(R Z1843 u52 52),Z6781,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2674 116),Z7491,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3874⟩⟩,⟨⟨⟨Z276,Z4971,Z276,Z276⟩,⟨Z1185,Z6066,Z1185,Z1185⟩,⟨(R u48 Z2047 48),(R Z7040 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u116 Z3087 116)⟩,⟨⟨Z403,Z5231,Z403,Z403⟩,⟨(R u96 Z1446 96),(R Z6254 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2238 u75 75),(R Z7195 u74 74),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3437⟩,⟨⟨Z705,Z5551,Z705,Z705⟩,⟨(R u96 Z1646 96),Z6590,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),(R Z7336 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3704⟩,⟨⟨Z1018,Z5825,Z1018,Z1018⟩,⟨Z1871,Z6846,Z1871,Z1871⟩,⟨(R u118 Z2780 118),Z7652,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1024 116),Z5831,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6867,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7665,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z284,Z4994,Z284,Z284⟩,⟨(R Z1196 u119 119),Z6076,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u112 Z2064 112),(R Z7046 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u61 Z3106 61)⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5249,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1458 96),(R Z6266 u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R Z7205 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3456⟩,⟨⟨(R Z723 u74 74),Z5564,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1651 96),Z6620,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),(R Z7355 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4805,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1071,Z5867,Z1071,Z1071⟩,⟨Z1946,(R Z6909 u74 74),Z1946,Z1946⟩,⟨(R u61 (R u49 Z2904 49) 61),Z7779,(R u61 (R u49 Z2904 49) 61),(R u61 (R u49 Z2904 49) 61)⟩⟩,⟨⟨Z300,Z5062,Z300,Z300⟩,⟨(R u96 Z1235 96),Z6138,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,Z7072,Z2110,Z2110⟩,(R Z3207 u125 125)⟩,⟨⟨Z522,Z5291,Z522,Z522⟩,⟨(R u32 Z1531 32),Z6344,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,(R Z7235 u74 74),Z2295,Z2295⟩,Z3517⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5631,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6734,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z7402,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3826⟩⟩,⟨⟨⟨Z183,Z4865,Z183,Z183⟩,⟨(R Z1121 u54 54),Z5980,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1972,Z6936,Z1972,Z1972⟩,(R (R Z2996 u114 114) u121 121)⟩,⟨⟨Z340,Z5108,Z340,Z340⟩,⟨(R u89 Z1335 89),(R Z6185 u74 74),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2168,Z7129,Z2168,Z2168⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z621,Z5414,Z621,Z621⟩,⟨(R u32 Z1574 32),Z6414,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2347 u125 125),(R Z7290 u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3619⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5728,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1798,(R Z6762 u74 74),Z1798,Z1798⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7445,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4916,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,(R Z6040 u75 75),Z1142,Z1142⟩,⟨Z2025,Z6998,Z2025,Z2025⟩,(R Z3047 u121 121)⟩,⟨⟨Z366,Z5189,Z366,Z366⟩,⟨(R u89 Z1401 89),(R Z6227 u74 74),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2209,(R (R Z7179 u74 74) u75 75),Z2209,Z2209⟩,Z3372⟩,⟨⟨(R Z667 u73 73),Z5526,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1608 96),Z6486,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),(R Z7318 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3658⟩,⟨⟨(R Z984 u81 81),Z5785,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1848,Z6791,Z1848,Z1848⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7544,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4760,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u116 Z1030 116),Z5836,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1906,Z6889,Z1906,Z1906⟩,⟨(R u55 Z2807 55),Z7733,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z288,Z5014,Z288,Z288⟩,⟨(R Z1200 u119 119),(R Z6106 u75 75),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u112 Z2071 112),(R Z7054 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u61 Z3117 61)⟩,⟨⟨(R u9 Z460 9),Z5263,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u61 Z1482 61),(R Z6286 u75 75),(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨(R u48 Z2260 48),(R Z7213 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3491⟩,⟨⟨Z747,Z5576,Z747,Z747⟩,⟨(R u96 Z1655 96),Z6648,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),(R Z7363 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3765⟩⟩,⟨⟨⟨Z158,Z4818,Z158,Z158⟩,⟨Z1084,Z5872,Z1084,Z1084⟩,⟨Z1955,(R Z6917 u75 75),Z1955,Z1955⟩,⟨Z2958,Z7801,Z2958,Z2958⟩⟩,⟨⟨Z320,Z5066,Z320,Z320⟩,⟨(R u96 Z1244 96),Z6158,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7083,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R (R Z3258 u119 119) u125 125)⟩,⟨⟨Z531,Z5303,Z531,Z531⟩,⟨(R u32 Z1535 32),Z6362,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u61 Z2315 61),(R Z7250 u74 74),(R u61 Z2315 61),(R u61 Z2315 61)⟩,Z3525⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5679,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1759 u114 114),Z6740,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2482 112),Z7411,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3830⟩⟩,⟨⟨⟨Z188,Z4869,Z188,Z188⟩,⟨Z1126,Z5990,Z1126,Z1126⟩,⟨Z1990,Z6944,Z1990,Z1990⟩,Z3006⟩,⟨⟨Z344,Z5143,Z344,Z344⟩,⟨(R u89 Z1342 89),(R Z6196 u74 74),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2183,Z7138,Z2183,Z2183⟩,Z3324⟩,⟨⟨(R u9 Z630 9),Z5430,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1579 32),Z6424,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R Z7297 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3635⟩,⟨⟨Z941,Z5741,Z941,Z941⟩,⟨Z1814,(R Z6767 u75 75),Z1814,Z1814⟩,⟨(R u116 Z2660 116),Z7453,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3866⟩⟩,⟨⟨⟨Z244,Z4928,Z244,Z244⟩,⟨(R u55 Z1161 55),Z6048,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨(R Z2029 u119 119),Z7013,(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3052⟩,⟨⟨Z379,Z5207,Z379,Z379⟩,⟨(R u32 Z1425 32),(R Z6238 u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2223,(R (R Z7186 u74 74) u75 75),Z2223,Z2223⟩,Z3390⟩,⟨⟨Z676,Z5537,Z676,Z676⟩,⟨(R u32 Z1632 32),Z6540,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2402 48),(R Z7324 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3665⟩,⟨⟨Z989,Z5795,Z989,Z989⟩,⟨(R u116 Z1856 116),Z6821,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u118 Z2763 118),Z7610,(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4770,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1036,Z5852,Z1036,Z1036⟩,⟨Z1920,Z6899,Z1920,Z1920⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z7741,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z292,Z5022,Z292,Z292⟩,⟨(R u32 Z1210 32),Z6116,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2079,(R Z7059 u75 75),Z2079,Z2079⟩,(R u61 (R Z3126 u53 53) 61)⟩,⟨⟨Z472,Z5272,Z472,Z472⟩,⟨Z1500,Z6304,Z1500,Z1500⟩,⟨(R u112 Z2274 112),(R Z7219 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3500⟩,⟨⟨Z765,Z5581,Z765,Z765⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6715 u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2465 48),(R Z7374 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4831,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1093 u81 81),Z5956,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u118 Z1960 118),(R Z6922 u75 75),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R Z2970 u50 50)⟩,⟨⟨Z329,Z5078,Z329,Z329⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R (R Z6170 u74 74) u75 75),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2145,Z7095,Z2145,Z2145⟩,Z3264⟩,⟨⟨Z590,Z5309,Z590,Z590⟩,⟨(R u96 Z1549 96),Z6372,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2332,(R Z7258 u74 74),Z2332,Z2332⟩,Z3564⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5692,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1765,(R Z6749 u74 74),Z1765,Z1765⟩,⟨(R u112 Z2487 112),Z7421,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3852⟩⟩,⟨⟨⟨Z192,Z4888,Z192,Z192⟩,⟨(R u118 Z1131 118),Z6000,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u55 Z1997 55),Z6969,(R u55 Z1997 55),(R u55 Z1997 55)⟩,(R Z3021 u51 51)⟩,⟨⟨Z348,Z5158,Z348,Z348⟩,⟨Z1380,(R Z6204 u74 74),Z1380,Z1380⟩,⟨Z2189,Z7150,Z2189,Z2189⟩,Z3333⟩,⟨⟨Z647,Z5484,Z647,Z647⟩,⟨(R u96 Z1600 96),Z6456,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),(R Z7304 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3644⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5745,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1819,(R Z6776 u75 75),Z1819,Z1819⟩,⟨(R u116 Z2664 116),Z7471,(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3870⟩⟩,⟨⟨⟨Z263,Z4942,Z263,Z263⟩,⟨Z1175,Z6056,Z1175,Z1175⟩,⟨(R u48 Z2039 48),Z7034,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3078 u52 52)⟩,⟨⟨Z391,Z5217,Z391,Z391⟩,⟨(R u96 Z1440 96),(R Z6245 u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,(R Z7192 u74 74),Z2232,Z2232⟩,Z3399⟩,⟨⟨Z694,Z5543,Z694,Z694⟩,⟨(R u96 Z1643 96),Z6570,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),(R Z7333 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3675⟩,⟨⟨(R Z1014 u52 52),Z5816,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1863 116),Z6839,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u118 Z2774 118),Z7645,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4779,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5861,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1925,(R Z6904 u74 74),Z1925,Z1925⟩,⟨(R u118 (R u116 Z2879 116) 118),Z7752,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z296,Z5053,Z296,Z296⟩,⟨(R u32 Z1219 32),Z6124,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u9 Z2096 9),(R Z7066 u75 75),(R u9 Z2096 9),(R u9 Z2096 9)⟩,(R u61 Z3165 61)⟩,⟨⟨(R u9 Z515 9),Z5280,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R Z1516 u125 125),Z6320,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u112 Z2281 112),(R Z7228 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3506⟩,⟨⟨(R Z775 u75 75),Z5586,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1712,Z6723,Z1712,Z1712⟩,⟨(R u112 Z2474 112),(R Z7395 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3822⟩⟩,⟨⟨⟨Z179,Z4848,Z179,Z179⟩,⟨Z1100,(R Z5964 u74 74),Z1100,Z1100⟩,⟨(R u118 Z1967 118),(R Z6929 u75 75),(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z2991⟩,⟨⟨Z333,Z5100,Z333,Z333⟩,⟨Z1307,(R Z6178 u74 74),Z1307,Z1307⟩,⟨Z2159,Z7110,Z2159,Z2159⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z616 u75 75),Z5339,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1559 96),Z6402,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2342 u125 125),(R Z7269 u74 74),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3615⟩,⟨⟨Z921,Z5707,Z921,Z921⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6755 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2516 113),Z7427,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4903,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1138,Z6030,Z1138,Z1138⟩,⟨Z2016,Z6980,Z2016,Z2016⟩,Z3032⟩,⟨⟨Z352,Z5183,Z352,Z352⟩,⟨(R u89 Z1390 89),(R Z6208 u74 74),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2204,(R (R Z7174 u74 74) u75 75),Z2204,Z2204⟩,Z3341⟩,⟨⟨Z660,Z5508,Z660,Z660⟩,⟨(R u96 Z1604 96),Z6464,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),(R Z7310 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3651⟩,⟨⟨Z979,Z5751,Z979,Z979⟩,⟨(R Z1844 u52 52),Z6783,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7493,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3875⟩⟩,⟨⟨⟨Z277,Z4978,Z277,Z277⟩,⟨Z1186,Z6068,Z1186,Z1186⟩,⟨(R u48 Z2048 48),(R Z7041 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u116 Z3092 116)⟩,⟨⟨Z404,Z5234,Z404,Z404⟩,⟨(R u96 Z1450 96),(R Z6258 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2239 u75 75),(R Z7199 u74 74),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3451⟩,⟨⟨Z706,Z5558,Z706,Z706⟩,⟨(R u96 Z1647 96),Z6592,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),(R Z7340 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3710⟩,⟨⟨(R u116 Z1019 116),Z5826,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1873,Z6849,Z1873,Z1873⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7653,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z4743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4751,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1025 116),Z5832,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1899,Z6881,Z1899,Z1899⟩,⟨(R u55 Z2795 55),Z7670,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z285,Z5001,Z285,Z285⟩,⟨(R Z1197 u119 119),Z6092,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u112 Z2065 112),(R Z7050 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u61 Z3108 61)⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5252,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1466,(R Z6268 u75 75),Z1466,Z1466⟩,⟨(R u48 Z2254 48),(R Z7206 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3460⟩,⟨⟨Z724,Z5565,Z724,Z724⟩,⟨(R u96 Z1652 96),Z6622,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),(R Z7359 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4806,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1077,Z5868,Z1077,Z1077⟩,⟨(R Z1950 u54 54),(R Z6910 u74 74),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u49 Z2907 49),Z7780,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z308,Z5063,Z308,Z308⟩,⟨(R u96 Z1236 96),Z6140,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2130 u121 121),Z7073,(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3211⟩,⟨⟨(R u9 Z524 9),Z5293,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1532 32),Z6352,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u61 Z2312 61),(R Z7236 u74 74),(R u61 Z2312 61),(R u61 Z2312 61)⟩,Z3519⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5649,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1749,Z6736,Z1749,Z1749⟩,⟨(R u112 Z2479 112),Z7404,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3827⟩⟩,⟨⟨⟨Z185,Z4866,Z185,Z185⟩,⟨Z1122,Z5982,Z1122,Z1122⟩,⟨Z1977,Z6937,Z1977,Z1977⟩,(R (R Z2997 u114 114) u121 121)⟩,⟨⟨Z341,Z5120,Z341,Z341⟩,⟨(R u89 Z1337 89),(R Z6186 u74 74),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2170,Z7130,Z2170,Z2170⟩,Z3318⟩,⟨⟨Z622,Z5417,Z622,Z622⟩,⟨(R u32 Z1575 32),Z6416,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R Z7293 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3620⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5730,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1800,(R Z6764 u75 75),Z1800,Z1800⟩,⟨(R u113 Z2615 113),Z7446,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4920,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1148,Z6042,Z1148,Z1148⟩,⟨(R Z2026 u119 119),Z7002,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R Z3048 u121 121)⟩,⟨⟨Z374,Z5191,Z374,Z374⟩,⟨Z1404,(R Z6228 u74 74),Z1404,Z1404⟩,⟨Z2212,(R (R Z7180 u74 74) u75 75),Z2212,Z2212⟩,Z3384⟩,⟨⟨(R Z669 u73 73),Z5529,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1627 32),Z6488,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2389 112),(R Z7320 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3660⟩,⟨⟨(R Z985 u81 81),Z5788,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u116 Z1850 116),Z6806,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7568,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1031 116),Z5837,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1907,Z6893,Z1907,Z1907⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z7734,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨Z289,Z5015,Z289,Z289⟩,⟨(R u32 Z1203 32),(R Z6108 u75 75),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2073 112),(R Z7055 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u61 Z3118 61)⟩,⟨⟨(R u9 Z463 9),Z5267,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u61 Z1486 61),(R Z6288 u75 75),(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u48 Z2261 48),(R Z7215 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3495⟩,⟨⟨Z748,Z5577,Z748,Z748⟩,⟨(R u96 Z1656 96),Z6704,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),(R Z7367 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3767⟩⟩,⟨⟨⟨Z159,Z4822,Z159,Z159⟩,⟨(R Z1089 u81 81),Z5879,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u118 Z1956 118),(R Z6918 u75 75),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2959,Z7815,Z2959,Z2959⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5068,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),Z6160,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,Z7085,Z2136,Z2136⟩,(R (R Z3259 u119 119) u125 125)⟩,⟨⟨Z565,Z5304,Z565,Z565⟩,⟨(R u96 Z1546 96),Z6364,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2326,(R Z7254 u74 74),Z2326,Z2326⟩,Z3528⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5681,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1761 u114 114),Z6741,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2483 112),Z7413,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3831⟩⟩,⟨⟨⟨Z189,Z4875,Z189,Z189⟩,⟨Z1127,Z5992,Z1127,Z1127⟩,⟨(R u55 Z1993 55),Z6947,(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z3009⟩,⟨⟨Z345,Z5146,Z345,Z345⟩,⟨Z1351,(R Z6198 u74 74),Z1351,Z1351⟩,⟨(R Z2184 u74 74),Z7143,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3326⟩,⟨⟨(R u9 Z631 9),Z5453,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1580 32),Z6440,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R Z7298 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3639⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5742,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1815,(R Z6770 u75 75),Z1815,Z1815⟩,⟨(R u116 Z2661 116),Z7454,(R u116 Z2661 116),(R u116 Z2661 116)⟩,Z3867⟩⟩,⟨⟨⟨Z247,Z4931,Z247,Z247⟩,⟨(R u55 Z1164 55),Z6050,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R u48 Z2032 48),Z7014,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3074 u52 52)⟩,⟨⟨Z380,Z5211,Z380,Z380⟩,⟨(R u32 Z1426 32),(R Z6240 u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2226,(R Z7188 u74 74),Z2226,Z2226⟩,Z3394⟩,⟨⟨Z689,Z5538,Z689,Z689⟩,⟨(R u32 Z1633 32),Z6544,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),(R Z7325 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3668⟩,⟨⟨Z990,Z5810,Z990,Z990⟩,⟨Z1857,Z6822,Z1857,Z1857⟩,⟨(R u118 Z2764 118),Z7630,(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,Z5855,Z1042,Z1042⟩,⟨Z1922,(R (R Z6901 u74 74) u75 75),Z1922,Z1922⟩,⟨Z2840,Z7745,Z2840,Z2840⟩⟩,⟨⟨Z293,Z5028,Z293,Z293⟩,⟨(R u32 Z1215 32),Z6118,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,(R Z7060 u75 75),Z2083,Z2083⟩,(R u61 (R Z3127 u53 53) 61)⟩,⟨⟨Z475,Z5274,Z475,Z475⟩,⟨(R u89 Z1503 89),Z6310,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2275 112),(R Z7220 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3501⟩,⟨⟨(R Z772 u75 75),Z5582,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6716,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2471 48),(R Z7375 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3774⟩⟩,⟨⟨⟨Z173,Z4837,Z173,Z173⟩,⟨(R Z1094 u81 81),Z5958,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u118 Z1962 118),(R Z6923 u75 75),(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z2984⟩,⟨⟨Z330,Z5091,Z330,Z330⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R Z6172 u74 74) u75 75),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2146,Z7099,Z2146,Z2146⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z591,Z5311,Z591,Z591⟩,⟨(R u96 Z1556 96),Z6376,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2334,(R Z7262 u74 74),Z2334,Z2334⟩,Z3572⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5701,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1770,(R Z6750 u74 74),Z1770,Z1770⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z7424,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3853⟩⟩,⟨⟨⟨Z193,Z4893,Z193,Z193⟩,⟨Z1133,Z6004,Z1133,Z1133⟩,⟨Z2004,Z6972,Z2004,Z2004⟩,(R Z3023 u51 51)⟩,⟨⟨Z349,Z5160,Z349,Z349⟩,⟨(R Z1381 u25 25),(R Z6205 u74 74),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2199,Z7156,Z2199,Z2199⟩,Z3335⟩,⟨⟨Z648,Z5487,Z648,Z648⟩,⟨(R u96 Z1601 96),Z6458,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),(R Z7305 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3645⟩,⟨⟨Z967,Z5746,Z967,Z967⟩,⟨Z1820,(R Z6777 u75 75),Z1820,Z1820⟩,⟨(R u116 Z2672 116),Z7472,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3871⟩⟩,⟨⟨⟨Z267,Z4957,Z267,Z267⟩,⟨Z1177,Z6062,Z1177,Z1177⟩,⟨(R u48 Z2044 48),(R (R Z7037 u74 74) u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u116 Z3080 116)⟩,⟨⟨Z392,Z5221,Z392,Z392⟩,⟨(R u96 Z1444 96),(R Z6246 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,(R Z7193 u74 74),Z2236,Z2236⟩,Z3433⟩,⟨⟨Z695,Z5547,Z695,Z695⟩,⟨(R u96 Z1644 96),Z6572,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),(R Z7334 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3677⟩,⟨⟨Z1016,Z5823,Z1016,Z1016⟩,⟨(R u116 Z1864 116),Z6840,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u118 Z2775 118),Z7649,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z4740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4783,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5862,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1929,(R Z6905 u74 74),Z1929,Z1929⟩,⟨(R u49 Z2895 49),Z7766,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z297,Z5056,Z297,Z297⟩,⟨(R u32 Z1221 32),Z6130,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u9 Z2099 9),Z7068,(R u9 Z2099 9),(R u9 Z2099 9)⟩,(R Z3184 u54 54)⟩,⟨⟨(R u9 Z516 9),Z5286,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u32 Z1521 32),Z6321,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),(R Z7229 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3510⟩,⟨⟨Z777,Z5597,Z777,Z777⟩,⟨Z1723,Z6724,Z1723,Z1723⟩,⟨(R u112 Z2475 112),Z7398,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3823⟩⟩,⟨⟨⟨Z180,Z4861,Z180,Z180⟩,⟨Z1101,(R Z5966 u75 75),Z1101,Z1101⟩,⟨Z1968,(R Z6930 u75 75),Z1968,Z1968⟩,(R (R Z2993 u114 114) u121 121)⟩,⟨⟨Z334,Z5101,Z334,Z334⟩,⟨Z1327,(R Z6180 u74 74),Z1327,Z1327⟩,⟨Z2164,Z7111,Z2164,Z2164⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z617 u74 74),Z5345,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1560 96),Z6404,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2344 u125 125),(R Z7270 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3616⟩,⟨⟨Z923,Z5720,Z923,Z923⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6756 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z7431,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4906,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u118 Z1139 118),(R Z6034 u74 74),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2018,Z6992,Z2018,Z2018⟩,Z3035⟩,⟨⟨Z353,Z5184,Z353,Z353⟩,⟨Z1395,(R Z6224 u74 74),Z1395,Z1395⟩,⟨Z2205,(R (R Z7175 u74 74) u75 75),Z2205,Z2205⟩,Z3351⟩,⟨⟨Z664,Z5513,Z664,Z664⟩,⟨(R u96 Z1605 96),Z6466,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),(R Z7311 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3653⟩,⟨⟨Z980,Z5752,Z980,Z980⟩,⟨Z1845,Z6784,Z1845,Z1845⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7502,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3877⟩⟩,⟨⟨⟨Z281,Z4981,Z281,Z281⟩,⟨Z1188,Z6070,Z1188,Z1188⟩,⟨(R u48 Z2050 48),(R Z7043 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u116 Z3093 116)⟩,⟨⟨Z405,Z5242,Z405,Z405⟩,⟨(R u96 Z1451 96),(R Z6260 u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2240 u75 75),(R Z7200 u74 74),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3452⟩,⟨⟨Z707,Z5560,Z707,Z707⟩,⟨(R u96 Z1648 96),Z6594,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),(R Z7341 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3719⟩,⟨⟨Z1021,Z5827,Z1021,Z1021⟩,⟨(R (R Z1893 u5 5) u33 33),Z6856,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7658,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z4744⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32731 ok32731)
