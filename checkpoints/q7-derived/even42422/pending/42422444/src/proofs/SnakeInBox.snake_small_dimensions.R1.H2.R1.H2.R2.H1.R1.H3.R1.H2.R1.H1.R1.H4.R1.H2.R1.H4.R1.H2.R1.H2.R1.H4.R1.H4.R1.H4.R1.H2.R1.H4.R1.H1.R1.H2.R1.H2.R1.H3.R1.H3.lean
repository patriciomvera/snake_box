import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s26615 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 8043537100045640073232) (lf 2113540) (lf 2113540)) (node (lf 1319069) (lf 9371873831031705026614) (lf 1319069) (lf 1319069)) (node (lf 117661570228358) (lf 639585915219591176) (lf 117661570228358) (lf 117661570228358)) (node (lf 139104933028021) (lf 1098960780236013590) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9887797121270329483268) (lf 7822176175558769311768) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318390243469) (lf 141296371875848) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948557) (lf 693631310173995020) (lf 16174948557) (lf 16174948557)) (node (lf 3482023) (lf 91267652730918) (lf 3482023) (lf 3482023))) (node (node (lf 7674638256168252833928) (lf 9372062965723380514840) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639143) (lf 10804871188) (lf 12416639143) (lf 12416639143)) (node (lf 67626206978123) (lf 1098956382188765198) (lf 67626206978123) (lf 67626206978123)) (lf 3326251)) (node (node (lf 102815008792731) (lf 9150422816960100646942) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 91262283989025) (lf 4228341815) (lf 4228341815)) (node (lf 778273) (lf 90164919828500) (lf 778273) (lf 778273)) (lf 3457393))) (node (node (node (lf 11208351879) (lf 7527172381168909221904) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 9150566947541339553850) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 74774978134024) (lf 14027399305) (lf 14027399305)) (node (lf 1693423836756377656) (lf 747682208726433818) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 918828892453707914) (lf 7379481339386699038744) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318524477583) (lf 88520081621004) (lf 97318524477583) (lf 97318524477583)) (node (lf 119861130453138) (lf 675616918106980364) (lf 119861130453138) (lf 119861130453138)) (node (lf 3408145) (lf 108856617779242) (lf 3408145) (lf 3408145))) (node (node (lf 10182981059645553156100) (lf 6420241642551826022428) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3825639449) (lf 82466190925846) (lf 3825639449) (lf 3825639449)) (node (lf 122060556427474) (lf 738668409180684302) (lf 122060556427474) (lf 122060556427474)) (lf 3506497)) (node (node (lf 8043618172539944263818) (lf 7379517376979811090472) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819226783) (lf 108862456250410) (lf 12819226783) (lf 12819226783)) (node (lf 1777873) (lf 108856617779220) (lf 1777873) (lf 1777873)) (lf 3391869))) (node (node (node (lf 9740205152083120300036) (lf 7526974227183351070744) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 22542605918217) (lf 9372026969911710318676) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 738665113061720072) (lf 1695823) (lf 1695823)) (node (lf 14020102025499227422780) (lf 9002956948562189631514) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 96216999387271) (lf 6863008534118911098904) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702701) (lf 725162012908371982) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 747674508923813900) (lf 48934106488855) (lf 48934106488855)) (node (lf 3490073) (lf 108859033731142) (lf 3490073) (lf 3490073))) (node (node (lf 118209782210711) (lf 9150422815860589019164) (lf 118209782210711) (lf 118209782210711)) (node (lf 67624059232299) (lf 88521021145114) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832853205) (lf 7748524301755060109326) (lf 14832853205) (lf 14832853205)) (lf 3342667)) (node (node (lf 121506572230797) (lf 7600977387255553949740) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548473) (lf 108856617779233) (lf 1548473) (lf 1548473)) (node (lf 136355549610152) (lf 7305604289999667413014) (lf 136355549610152) (lf 136355549610152)) (lf 6641512492847125954576))) (node (node (node (lf 900812294652502150) (lf 7600770210677578252312) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879653541) (lf 725157614459142152) (lf 11879653541) (lf 11879653541)) (node (lf 122059751022734) (lf 9002902895471056437256) (lf 122059751022734) (lf 122059751022734)) (node (lf 2105597) (lf 891802891139465252) (lf 2105597) (lf 2105597))) (node (node (lf 7600842271574514024582) (lf 9150485864056349065240) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482805) (lf 78072707817486) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1098955282677579788) (lf 1777753) (lf 1777753)) (node (lf 3309861) (lf 1098993765987549266) (lf 3309861) (lf 3309861))) (node (node (lf 828750302635278472) (lf 6641584558137745408030) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094074909) (lf 90162772344865) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 82466190835732) (lf 6376054815) (lf 6376054815)) (lf 3490139)) (node (node (lf 87421577519247) (lf 8855364992568851546158) (lf 87421577519247) (lf 87421577519247)) (node (lf 1736908) (lf 8188182561) (lf 1736908) (lf 1736908)) (node (lf 1648379043718479918) (lf 9002758787979561713686) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 8043483056850111528976)))) (node (node (node (node (lf 9799024774) (lf 8043555114444149587984) (lf 9799024774) (lf 9799024774)) (node (lf 29140078370853) (lf 9371927874227233570870) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399367) (lf 7748272096877392019464) (lf 14027399367) (lf 14027399367)) (node (lf 138555110105268) (lf 738675004102967322) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 95117487743115) (lf 9150341748868272947224) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611185293) (lf 725157614727577612) (lf 11611185293) (lf 11611185293)) (node (lf 16174948497) (lf 891789696731086860) (lf 16174948497) (lf 16174948497)) (node (lf 3178761) (lf 9002902911963730853926) (lf 3178761) (lf 3178761))) (node (node (lf 1269907) (lf 6420178592157042720796) (lf 1269907) (lf 1269907)) (node (lf 12819292327) (lf 10805133332) (lf 12819292327) (lf 12819292327)) (node (lf 52232909905947) (lf 675618014397382670) (lf 52232909905947) (lf 52232909905947)) (lf 3506477)) (node (node (lf 102814874558603) (lf 8043699237328807100446) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309023) (lf 891803996489564198) (lf 4228309023) (lf 4228309023)) (node (lf 729121) (lf 90168141053972) (lf 729121) (lf 729121)) (lf 3375481))) (node (node (node (lf 13356032135) (lf 8043744265628499492880) (lf 13356032135) (lf 13356032135)) (node (lf 161631833489447) (lf 9372026963314640552008) (lf 161631833489447) (lf 161631833489447)) (node (lf 181425459019851) (lf 675614718278418440) (lf 181425459019851) (lf 181425459019851)) (node (lf 16712114393) (lf 84669777657882) (lf 16712114393) (lf 16712114393))) (node (node (lf 43432789811215) (lf 7895990173451506008088) (lf 43432789811215) (lf 43432789811215)) (node (lf 104465417232526) (lf 88520081883148) (lf 104465417232526) (lf 104465417232526)) (node (lf 64327135158293) (lf 7748326142271943819276) (lf 64327135158293) (lf 64327135158293)) (node (lf 3522833) (lf 108859839004714) (lf 3522833) (lf 3522833))) (node (node (lf 47832447049751) (lf 8043555121041219354652) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639513) (lf 891801246972297238) (lf 8120639513) (lf 8120639513)) (node (lf 122060489244826) (lf 747675606287958030) (lf 122060489244826) (lf 122060489244826)) (lf 3211591)) (node (node (lf 15944730714125) (lf 7896107275837910876200) (lf 15944730714125) (lf 15944730714125)) (node (lf 516145) (lf 17247584298) (lf 516145) (lf 516145)) (node (lf 1712289) (lf 115454224449556) (lf 1712289) (lf 1712289)) (lf 3506557))) (node (node (node (lf 92918464454791) (lf 8855139800492854706200) (lf 92918464454791) (lf 92918464454791)) (node (lf 10920724719606218145800) (lf 9372026973210245202010) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 52232104534087) (lf 747672309900558344) (lf 52232104534087) (lf 52232104534087)) (node (lf 69827243663455) (lf 747687700915863588) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 113811198713999) (lf 7822239225953552613400) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686313) (lf 738668406630522894) (lf 11879686313) (lf 11879686313)) (node (lf 14564384979) (lf 747674512145039372) (lf 14564384979) (lf 14564384979)) (node (lf 3277083) (lf 9002956972751445442630) (lf 3277083) (lf 3277083))) (node (node (lf 7896026202252887867526) (lf 7600977378459460927516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 67623924883483) (lf 88521021407258) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832804045) (lf 78072708153358) (lf 14832804045) (lf 14832804045)) (lf 3359055)) (node (node (lf 8117414157133615939724) (lf 8855419034664868462636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515697) (lf 945864784204152902) (lf 1515697) (lf 1515697)) (node (lf 2072781) (lf 9002704744784033169430) (lf 2072781) (lf 2072781)) (lf 7895891089861657165840))) (node (node (node (lf 10403045515) (lf 8855148807692109463576) (lf 10403045515) (lf 10403045515)) (node (lf 32438747504683) (lf 725162012505718792) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965263) (lf 9002956938666584981512) (lf 7583965263) (lf 7583965263)) (node (lf 3195139) (lf 945846087204814884) (lf 3195139) (lf 3195139))) (node (node (lf 26939175854089) (lf 7896134288639582126104) (lf 26939175854089) (lf 26939175854089)) (node (lf 11363464596172608667668) (lf 141296774627342) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8120901717) (lf 945832895749701644) (lf 8120901717) (lf 8120901717)) (lf 3260711)) (node (node (lf 972878685320454280) (lf 8043537107742221467678) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107741) (lf 891802896977936420) (lf 8389107741) (lf 8389107741)) (node (lf 14967070935) (lf 738675003700232212) (lf 14967070935) (lf 14967070935)) (lf 3440993)) (node (node (lf 105014031999119) (lf 9371927869829187059758) (lf 105014031999119) (lf 105014031999119)) (node (lf 1468220762757857351) (lf 5239505895649074839560) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 13577380161132323012656) (lf 82470754402326) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 6420178585559972954128)))) (node (node (node (node (lf 1409392645) (lf 7600842263873569800208) (lf 1409392645) (lf 1409392645)) (node (lf 3020201989) (lf 8043681238323460374586) (lf 3020201989) (lf 3020201989)) (node (lf 14027399367) (lf 738665108095533064) (lf 14027399367) (lf 14027399367)) (node (lf 16711868599) (lf 738675008666370074) (lf 16711868599) (lf 16711868599))) (node (node (lf 112711552835723) (lf 7379472332187444281368) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637770743847) (lf 725162012774154252) (lf 34637770743847) (lf 34637770743847)) (node (lf 185823505580115) (lf 76974001389580) (lf 185823505580115) (lf 185823505580115)) (node (lf 3178765) (lf 1098969576328740902) (lf 3178765) (lf 3178765))) (node (node (lf 29139004497941) (lf 7600770212876601507868) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499303) (lf 10805428244) (lf 1499303) (lf 1499303)) (node (lf 50033349713947) (lf 6051225688587089690638) (lf 50033349713947) (lf 50033349713947)) (lf 3424567)) (node (node (lf 120407194820755) (lf 8855419026968287068190) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341855) (lf 141298384846886) (lf 8523341855) (lf 8523341855)) (node (lf 1827033) (lf 945847186716147732) (lf 1827033) (lf 1827033)) (lf 3473785))) (node (node (node (lf 22541129293829) (lf 9372080975723843518480) (lf 22541129293829) (lf 22541129293829)) (node (lf 100616656707719) (lf 9372026965513663807564) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249052440094493458444) (lf 693629114372014088) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69827243499579) (lf 7748524308352129875994) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1216014782356914191) (lf 9371729699350954491928) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 3288719401) (lf 88520082178060) (lf 3288719401) (lf 3288719401)) (node (lf 134704738771155) (lf 738667307521572876) (lf 134704738771155) (lf 134704738771155)) (node (lf 3277077) (lf 8187887658) (lf 3277077) (lf 3277077))) (node (node (lf 1252047979033067543) (lf 7527055294175667142684) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622839) (lf 945844442500841494) (lf 16711622839) (lf 16711622839)) (node (lf 8389369947) (lf 747675610851360782) (lf 8389369947) (lf 8389369947)) (lf 3342663)) (node (node (lf 51131384569883) (lf 9372080988917983051816) (lf 51131384569883) (lf 51131384569883)) (node (lf 466977) (lf 10805428266) (lf 466977) (lf 466977)) (node (lf 16712081609) (lf 115456103563284) (lf 16712081609) (lf 16712081609)) (lf 3408255))) (node (node (node (lf 110512261111943) (lf 6198817661073102192664) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 9372081032898448162936) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556239) (lf 891787497708011528) (lf 61028197556239) (lf 61028197556239)) (node (lf 14093889002892771967038) (lf 747687705479266340) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 96217938911367) (lf 9297978751853001097240) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174686353) (lf 88520215838734) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631447) (lf 76973196263436) (lf 122609976631447) (lf 122609976631447)) (node (lf 3391773) (lf 1098987168917782598) (lf 3391773) (lf 3391773))) (node (node (lf 31337759301653) (lf 8043744272225569259548) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325083) (lf 88521021702170) (lf 12819325083) (lf 12819325083)) (node (lf 14832738461) (lf 9002956941965119864846) (lf 14832738461) (lf 14832738461)) (lf 3277139)) (node (node (lf 52228882915351) (lf 9372080991117006307372) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105521) (lf 115454224449569) (lf 2105521) (lf 2105521)) (node (lf 16980517037) (lf 738672807227195414) (lf 16980517037) (lf 16980517037)) (lf 9371630615761105649680))) (node (node (node (lf 42332338626565) (lf 6346436649659320827928) (lf 42332338626565) (lf 42332338626565)) (node (lf 163831125229611) (lf 74769609531400) (lf 163831125229611) (lf 163831125229611)) (node (lf 5436448785) (lf 639588114242846732) (lf 5436448785) (lf 5436448785)) (node (lf 3260675) (lf 945846089889234980) (lf 3260675) (lf 3260675))) (node (node (lf 82209907429036952849072136) (lf 9371873814539030609944) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 84671052595220) (lf 12685058213) (lf 12685058213)) (node (lf 14564384969) (lf 693632409685622798) (lf 14564384969) (lf 14564384969)) (lf 3424553)) (node (node (lf 50031738724379) (lf 7600833264370896437278) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091067) (lf 141298250629156) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 84667361607700) (lf 14967038159) (lf 14967038159)) (lf 3539297)) (node (node (lf 8191210140627843104910) (lf 8043618184630142189620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118211393167559) (lf 6051162634893771505672) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727597867093) (lf 7748524306153106620438) (lf 68727597867093) (lf 68727597867093)) (lf 7526983229984559317008)))) (node (node (node (node (lf 10134560903) (lf 9371765723749927010320) (lf 10134560903) (lf 10134560903)) (node (lf 98967590600869) (lf 9298086856935755857978) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027399305) (lf 74771756908552) (lf 14027399305) (lf 14027399305)) (node (lf 16644751542) (lf 747682205505208346) (lf 16644751542) (lf 16644751542))) (node (node (lf 112711552966797) (lf 8043555118842196099096) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049810447) (lf 1157515273583230988) (lf 61026049810447) (lf 61026049810447)) (node (lf 119861130461395) (lf 675616914885754892) (lf 119861130461395) (lf 119861130461395)) (node (lf 3211535) (lf 945847189400862758) (lf 3211535) (lf 3211535))) (node (node (lf 10182836931263069331460) (lf 9150296715071022415900) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1515577) (lf 725164212468531222) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 693632416128122894) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3375425)) (node (node (lf 120409073868939) (lf 9372026940224896368670) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325179) (lf 1157559255793827878) (lf 17114325179) (lf 17114325179)) (node (lf 1810649) (lf 108856349114388) (lf 1810649) (lf 1810649)) (lf 3277179))) (node (node (node (lf 40133852274697) (lf 6420169582758764707864) (lf 40133852274697) (lf 40133852274697)) (node (lf 95668787273862) (lf 9371927887421373104206) (lf 95668787273862) (lf 95668787273862)) (node (lf 14027432077) (lf 738665108498317320) (lf 14027432077) (lf 14027432077)) (node (lf 68727732084797) (lf 945840589646675994) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 87420906365067) (lf 7527082313574408159256) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583703085) (lf 88520082276364) (lf 7583703085) (lf 7583703085)) (node (lf 16443482325) (lf 738667312084975628) (lf 16443482325) (lf 16443482325)) (node (lf 3277079) (lf 134148204118058) (lf 3277079) (lf 3277079))) (node (node (lf 100615985504407) (lf 9371765730346996776988) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416524441) (lf 88520753365014) (lf 12416524441) (lf 12416524441)) (node (lf 6241820701) (lf 78070291972110) (lf 6241820701) (lf 6241820701)) (lf 3195211)) (node (node (lf 85837127663781805736280084) (lf 9371729710346070769708) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 141303619682346) (lf 1564857) (lf 1564857)) (node (lf 16644964552) (lf 134148606820372) (lf 16644964552) (lf 16644964552)) (lf 5829855753602429288464))) (node (node (node (lf 110512261243017) (lf 6715326495137909162008) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335497) (lf 10805583914) (lf 101716168335497) (lf 101716168335497)) (node (lf 122609439662223) (lf 74774978314248) (lf 122609439662223) (lf 122609439662223)) (node (lf 1056893) (lf 90164919877668) (lf 1056893) (lf 1056893))) (node (node (lf 7600770206283894702214) (lf 7896044216647034552344) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12483739828) (lf 78070291898382) (lf 12483739828) (lf 12483739828)) (node (lf 14967038151) (lf 7748524300655548481548) (lf 14967038151) (lf 14967038151)) (node (lf 3359007) (lf 8188182602) (lf 3359007) (lf 3359007))) (node (node (lf 84628054252200188107210772) (lf 9371927859933582409756) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124077) (lf 88521021800474) (lf 4094124077) (lf 4094124077)) (node (lf 6376087631) (lf 1098956382592204814) (lf 6376087631) (lf 6376087631)) (lf 3424597)) (node (node (lf 52228882882575) (lf 9297996778346138517550) (lf 52228882882575) (lf 52228882882575)) (node (lf 14228750536) (lf 134148203823137) (lf 14228750536) (lf 14228750536)) (node (lf 69826572574799) (lf 7305658333195195957270) (lf 69826572574799) (lf 69826572574799)) (lf 6862891436130552741904))) (node (node (node (lf 42333143932933) (lf 6862945483724127797272) (lf 42333143932933) (lf 42333143932933)) (node (lf 33538124898317) (lf 88519813447688) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448521) (lf 639588120282644492) (lf 14027448521) (lf 14027448521)) (node (lf 3326211) (lf 91264431505446) (lf 3326211) (lf 3326211))) (node (node (lf 114908697059465) (lf 9298140881439586730008) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 141298250317844) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 891790796242714638) (lf 16711885001) (lf 16711885001)) (lf 3195179)) (node (node (lf 1270064576834273307) (lf 9371765731446508404766) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12684992669) (lf 141298250924068) (lf 12684992669) (lf 12684992669)) (node (lf 14966972575) (lf 84670582833172) (lf 14966972575) (lf 14966972575)) (lf 3342703)) (node (node (lf 270365) (lf 9372026952319524274228) (lf 270365) (lf 270365)) (node (lf 117661570236615) (lf 630578719588712456) (lf 117661570236615) (lf 117661570236615)) (node (lf 8389566517) (lf 1098960780235718678) (lf 8389566517) (lf 8389566517)) (lf 8043492064049366286352))))) (node (node (node (node (node (lf 1138823) (lf 6420241635954756255760) (lf 1138823) (lf 1138823)) (node (lf 1319065) (lf 9371900852629469298742) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 6051171642093026263048) (lf 1646665) (lf 1646665)) (node (lf 136905641074869) (lf 82471560265750) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9887797121271134789636) (lf 7895963151853741735960) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11879686309) (lf 1157559253780561928) (lf 11879686309) (lf 11879686309)) (node (lf 14027432081) (lf 738667307118788620) (lf 14027432081) (lf 14027432081)) (node (lf 3514795) (lf 891803990651093030) (lf 3514795) (lf 3514795))) (node (node (lf 10403111059) (lf 9372080980121890029592) (lf 10403111059) (lf 10403111059)) (node (lf 12416639127) (lf 17247322132) (lf 12416639127) (lf 12416639127)) (node (lf 51133398212635) (lf 78073513017358) (lf 51133398212635) (lf 51133398212635)) (lf 3391789)) (node (node (lf 120407194837147) (lf 9297996769550045495326) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 91270269976614) (lf 4228341791) (lf 4228341791)) (node (lf 761937) (lf 945846087204503572) (lf 761937) (lf 761937)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 7600977371862391160848) (lf 13355835527) (lf 13355835527)) (node (lf 30239724216359) (lf 9298140900131284402234) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 6051207670890045292552) (lf 50033081294923) (lf 50033081294923)) (node (lf 13872528070710125068344) (lf 891797393312661530) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 918828892453732493) (lf 7527055291976643887128) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 855780697969049742) (lf 141296639754252) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 6051225687487578062860) (lf 1744981) (lf 1744981)) (node (lf 3440913) (lf 945864778902454314) (lf 3440913) (lf 3440913))) (node (node (lf 1237015) (lf 6862963500321660567580) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 88520752709654) (lf 8120639541) (lf 8120639541)) (node (lf 999920078253867162) (lf 7748371179367729233934) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522881)) (node (node (lf 8043618171440365453450) (lf 9371765736944066543656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325167) (lf 141300532297770) (lf 17114325167) (lf 17114325167)) (node (lf 2105561) (lf 945864778902454292) (lf 2105561) (lf 2105561)) (lf 3416479))) (node (node (node (lf 9740205152083657170948) (lf 7600761203478323494936) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26940786663433) (lf 9372081013107238862932) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523139655) (lf 738665113867026440) (lf 44535523139655) (lf 44535523139655)) (node (lf 14020102025498824769596) (lf 1098962979259269146) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 113809185431687) (lf 7379517368183718068248) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702697) (lf 1157507577135939598) (lf 11879702697) (lf 11879702697)) (node (lf 52232641470487) (lf 7748380185467472363532) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162395) (lf 1098987168514785350) (lf 3162395) (lf 3162395))) (node (node (lf 6715326495144419672198) (lf 9297996768450533867548) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 67624059232283) (lf 141297579278362) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853197) (lf 9002902898769591320590) (lf 14832853197) (lf 14832853197)) (lf 3391821)) (node (node (lf 846764701413228684) (lf 8855364991469339918380) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548465) (lf 108862456283206) (lf 1548465) (lf 1548465)) (node (lf 2072817) (lf 693636810953408534) (lf 2072817) (lf 2072817)) (lf 6862873421732043227152))) (node (node (node (lf 900812294652559497) (lf 7822131139562495524888) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 101716168319113) (lf 1157503178686709768) (lf 101716168319113) (lf 101716168319113)) (node (lf 999913480378695822) (lf 891787501197901832) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2105593) (lf 7748524313849688014884) (lf 2105593) (lf 2105593))) (node (node (lf 1187857) (lf 9298059816646293913624) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 88520216395790) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973401685) (lf 76974001831948) (lf 5973401685) (lf 5973401685)) (node (lf 3162407) (lf 134148606820462) (lf 3162407) (lf 3162407))) (node (node (lf 972865490711134344) (lf 6715371534432717832222) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107765) (lf 90170758348836) (lf 8389107765) (lf 8389107765)) (node (lf 8523604047) (lf 82468338319380) (lf 8523604047) (lf 8523604047)) (lf 3318163)) (node (node (lf 122606218076311) (lf 9298086850338686091310) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630279) (lf 10805526638) (lf 1630279) (lf 1630279)) (node (lf 1648386740299874350) (lf 747680009703178262) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 9371648630159615164432)))) (node (node (node (node (lf 872488965) (lf 9371720687753653223440) (lf 872488965) (lf 872488965)) (node (lf 24741763391493) (lf 9372026953419035902006) (lf 24741763391493) (lf 24741763391493)) (node (lf 14564270279) (lf 639585921259388936) (lf 14564270279) (lf 14564270279)) (node (lf 136355885252788) (lf 7305649328194964455450) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 112709673787531) (lf 9297915701458217795608) (lf 112709673787531) (lf 112709673787531)) (node (lf 846773498580074636) (lf 88520081440780) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 76970780164108) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 891803993872318502) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 6862900449926877265948) (lf 14161240211) (lf 14161240211)) (node (lf 12819292311) (lf 8657649684) (lf 12819292311) (lf 12819292311)) (node (lf 52232909840411) (lf 7748308128972945932302) (lf 52232909840411) (lf 52232909840411)) (lf 3457327)) (node (node (lf 120407060603019) (lf 8855364983772758523934) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341879) (lf 1157533967026012198) (lf 8523341879) (lf 8523341879)) (node (lf 663585) (lf 91262283989012) (lf 663585) (lf 663585)) (lf 3408249))) (node (node (node (lf 7305658333200028598407) (lf 9298140877041540218896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 161631833538599) (lf 9372081006510169096264) (lf 161631833538599) (lf 161631833538599)) (node (lf 1679437) (lf 6051225685288554807304) (lf 1679437) (lf 1679437)) (node (lf 69827377979483) (lf 1098962979258712090) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 43433863553039) (lf 8043564126041450856472) (lf 43433863553039) (lf 43433863553039)) (node (lf 855780697969049742) (lf 141296640016396) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12544200349672429731860) (lf 9002704739286475030540) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3178773) (lf 115454224449578) (lf 3178773) (lf 3178773))) (node (node (lf 1252030385236410391) (lf 9297933718055750565916) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639157) (lf 1157533965952270358) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 7305658328797149446158) (lf 1810525) (lf 1810525)) (lf 3227975)) (node (node (lf 33537051025429) (lf 9150485872852442087464) (lf 33537051025429) (lf 33537051025429)) (node (lf 516129) (lf 115454224187425) (lf 516129) (lf 516129)) (node (lf 9445732885817342951584) (lf 7382581268) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539325))) (node (node (node (lf 110510650499207) (lf 9150287705672744402968) (lf 110510650499207) (lf 110510650499207)) (node (lf 10920724719606218129416) (lf 9372081016405773746266) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 61028197556295) (lf 7748380183268449107976) (lf 61028197556295) (lf 61028197556295)) (node (lf 69827243663423) (lf 7305658340891777351716) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 96217938911371) (lf 7896026202248525037592) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879686289) (lf 738678859104550926) (lf 11879686289) (lf 11879686289)) (node (lf 14564384967) (lf 891789696731267084) (lf 14564384967) (lf 14564384967)) (node (lf 3293467) (lf 945864781586907206) (lf 3293467) (lf 3293467))) (node (node (lf 7896026205551489900678) (lf 8043699236229295472668) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11585104751533025091626) (lf 141297579540506) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16980353237) (lf 1098956382189207566) (lf 16980353237) (lf 16980353237)) (lf 3440975)) (node (node (lf 990895282853224588) (lf 9298140892434703007788) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515681) (lf 108862456578118) (lf 1515681) (lf 1515681)) (node (lf 2072749) (lf 6125057705276382412822) (lf 2072749) (lf 2072749)) (lf 8043465042451602014224))) (node (node (node (lf 84671925944459) (lf 9150296712871999160344) (lf 84671925944459) (lf 84671925944459)) (node (lf 1342104577880981547) (lf 738678858701897736) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5436465169) (lf 1098953083654619144) (lf 5436465169) (lf 5436465169)) (node (lf 3219847) (lf 90167336058916) (lf 3219847) (lf 3219847))) (node (node (lf 44531361898505) (lf 8043708241229526974488) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593222676) (lf 88520752545812) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901705) (lf 1098955282677874700) (lf 8120901705) (lf 8120901705)) (lf 3309863)) (node (node (lf 1269787) (lf 6420241643651337650206) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 891802894830452772) (lf 12685107381) (lf 12685107381)) (node (lf 14967070927) (lf 747682203089190932) (lf 14967070927) (lf 14967070927)) (lf 3473761)) (node (node (lf 7010483411371519295630) (lf 9372026949020989390894) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 179225630408775) (lf 630578715964833800) (lf 179225630408775) (lf 179225630408775)) (node (lf 1657395039200477232) (lf 1098960780235456534) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 6641539514444890226704)))) (node (node (node (node (lf 2483134469) (lf 8855220860888101011472) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418941878276) (lf 8043699252721969889338) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14564270279) (lf 747672307484491784) (lf 14564270279) (lf 14564270279)) (node (lf 17114521783) (lf 738675009471676442) (lf 17114521783) (lf 17114521783))) (node (node (lf 95118293082253) (lf 7527046284777389129752) (lf 95118293082253) (lf 95118293082253)) (node (lf 25841409253391) (lf 1157507577001721868) (lf 25841409253391) (lf 25841409253391)) (node (lf 185823505596499) (lf 5682272791614206427148) (lf 185823505596499) (lf 185823505596499)) (node (lf 3244301) (lf 91267652993062) (lf 3244301) (lf 3244301))) (node (node (lf 46731190542357) (lf 7895918118056491204636) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499287) (lf 17247879188) (lf 1499287) (lf 1499287)) (node (lf 67626072694811) (lf 693632412906897422) (lf 67626072694811) (lf 67626072694811)) (lf 3359035)) (node (node (lf 102815008776331) (lf 9150566932148176764958) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325111) (lf 945847192018108454) (lf 12819325111) (lf 12819325111)) (node (lf 1827025) (lf 91266847391764) (lf 1827025) (lf 1827025)) (lf 3506553))) (node (node (node (lf 40133315338245) (lf 5829873772398985314328) (lf 40133315338245) (lf 40133315338245)) (node (lf 100617059360903) (lf 9372062994310682837068) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249052440094493458444) (lf 693629116787933192) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1702429936701104218) (lf 891797395997245466) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1216014783430656015) (lf 6715425574329711493144) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3288719377) (lf 141296640311308) (lf 3288719377) (lf 3288719377)) (node (lf 14832804051) (lf 7305649320498383061004) (lf 14832804051) (lf 14832804051)) (node (lf 3162391) (lf 115456103563306) (lf 3162391) (lf 3162391))) (node (node (lf 87421443301523) (lf 7600842270470639566876) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622761) (lf 88520753266710) (lf 12416622761) (lf 12416622761)) (node (lf 6241869853) (lf 9002758783581515202574) (lf 6241869853) (lf 6241869853)) (lf 3424585)) (node (node (lf 51129237020685) (lf 7527055302971760164908) (lf 51129237020685) (lf 51129237020685)) (node (lf 401441) (lf 17247879210) (lf 401441) (lf 401441)) (node (lf 16712081577) (lf 115456908869652) (lf 16712081577) (lf 16712081577)) (lf 3473791))) (node (node (node (lf 92919001391241) (lf 6346391613663047041048) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342766245) (lf 88519813898248) (lf 11342766245) (lf 11342766245)) (node (lf 61028197523471) (lf 74771757088776) (lf 61028197523471) (lf 61028197523471)) (node (lf 140754602934462) (lf 9002758795676143108132) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 113810124955783) (lf 9371765728147973521432) (lf 113810124955783) (lf 113810124955783)) (node (lf 12550856885) (lf 891790796242821134) (lf 12550856885) (lf 12550856885)) (node (lf 14430134471) (lf 1098955282677317644) (lf 14430134471) (lf 14430134471)) (node (lf 3440925) (lf 115456103563338) (lf 3440925) (lf 3440925))) (node (node (lf 48929945346069) (lf 8855419025868775440412) (lf 48929945346069) (lf 48929945346069)) (node (lf 104466222637210) (lf 141297579835418) (lf 104466222637210) (lf 104466222637210)) (node (lf 16980353181) (lf 945833995261329422) (lf 16980353181) (lf 16980353181)) (lf 3293523)) (node (node (lf 52228882915343) (lf 9371765740242601426990) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105505) (lf 7382581281) (lf 2105505) (lf 2105505)) (node (lf 16174915757) (lf 738672809643114518) (lf 16174915757) (lf 16174915757)) (lf 5829873768000938803216))) (node (node (node (lf 24740957921293) (lf 6420223625954293252120) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 88519813185544) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 6051171644292049518604) (lf 5436416017) (lf 5436416017)) (node (lf 3285391) (lf 1098968476817408036) (lf 3285391) (lf 3285391))) (node (node (lf 82209907429036952849055752) (lf 7896161310237346398232) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16443220149) (lf 141297579147284) (lf 16443220149) (lf 16443220149)) (node (lf 14564384921) (lf 738668406630416398) (lf 14564384921) (lf 14564384921)) (lf 3457321)) (node (node (lf 50031738740763) (lf 8043555122140730982430) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 945846087204503585) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 945840589646282772) (lf 17114587351) (lf 17114587351)) (lf 3457381)) (node (node (lf 8191210140627843072142) (lf 9371864822732938641460) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 113812943986823) (lf 6124949611188743929864) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727597867061) (lf 891795197779296278) (lf 68727597867061) (lf 68727597867061)) (lf 7600770206279531741200)))) (node (node (node (node (lf 11208302727) (lf 8043618164838932889616) (lf 11208302727) (lf 11208302727)) (node (lf 11544101029) (lf 9371873833230728282170) (lf 11544101029) (lf 11544101029)) (node (lf 1777865) (lf 945830694041583624) (lf 1777865) (lf 1777865)) (node (lf 139654621479094) (lf 7748380193164053757978) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 774704907479523466) (lf 6641611576436974796824) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 34637770711055) (lf 747686058225090572) (lf 34637770711055) (lf 34637770711055)) (node (lf 981902380739747986) (lf 7748308127873434304524) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 3244303) (lf 1098969576329035814) (lf 3244303) (lf 3244303))) (node (node (lf 10182981046451145187332) (lf 9297870667660967264284) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 3825655861) (lf 738678859641421846) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608357357895706) (lf 6125057700878335901710) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3408193)) (node (node (lf 6862900449933387776138) (lf 9372080983420424912926) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292335) (lf 91270270631974) (lf 12819292335) (lf 12819292335)) (node (lf 1810641) (lf 4966400020) (lf 1810641) (lf 1810641)) (lf 3309947))) (node (node (node (lf 40134926082057) (lf 6641530511643681980440) (lf 40134926082057) (lf 40134926082057)) (node (lf 100066833784966) (lf 9298239990318203011150) (lf 100066833784966) (lf 100066833784966)) (node (lf 1810637) (lf 7305649318299359805448) (lf 1810637) (lf 1810637)) (node (lf 14020102025499227619420) (lf 84669777920026) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 96216999387275) (lf 7600869289869380583448) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288670225) (lf 141296640409612) (lf 3288670225) (lf 3288670225)) (node (lf 1098999269854716114) (lf 738667312890281996) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3326231) (lf 8188182570) (lf 3326231) (lf 3326231))) (node (node (lf 118208171548823) (lf 7527109337371195686940) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622825) (lf 747686059164614682) (lf 16711622825) (lf 16711622825)) (node (lf 8389369933) (lf 945833992576647182) (lf 8389369933) (lf 8389369933)) (lf 3244363)) (node (node (lf 85837127663781805736280076) (lf 9371765739143089799212) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 8187625505) (lf 1564849) (lf 1564849)) (node (lf 16644964520) (lf 6051225692985136201750) (lf 16644964520) (lf 16644964520)) (lf 6198790635077291409424))) (node (node (node (lf 756688309946753158) (lf 6862900447727854010392) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12416524455) (lf 108862456733766) (lf 12416524455) (lf 12416524455)) (node (lf 122059751022790) (lf 891787497976676360) (lf 122059751022790) (lf 122059751022790)) (node (lf 1056889) (lf 945846087204552740) (lf 1056889) (lf 1056889))) (node (node (lf 7600842263877932630150) (lf 8043618169236979400728) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12215287954) (lf 88520216100878) (lf 12215287954) (lf 12215287954)) (node (lf 14967038103) (lf 891789699415851020) (lf 14967038103) (lf 14967038103)) (node (lf 3408159) (lf 134148606820426) (lf 3408159) (lf 3408159))) (node (node (lf 84628054252200188107210760) (lf 9372026939125384740892) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 141297579933722) (lf 4094124061) (lf 4094124061)) (node (lf 8523604059) (lf 693636807732150292) (lf 8523604059) (lf 8523604059)) (lf 3424599)) (node (node (lf 86441664369572614550798358) (lf 9371783754641110941742) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14228750536) (lf 134151224066122) (lf 14228750536) (lf 14228750536)) (node (lf 69826572574767) (lf 747680006481952790) (lf 69826572574767) (lf 69826572574767)) (lf 7379400270195359711248))) (node (node (node (lf 42334217805837) (lf 7379454317788934766616) (lf 42334217805837) (lf 42334217805837)) (node (lf 90671650296583557193433100) (lf 141296371580936) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16174948559) (lf 9002650696090946486284) (lf 16174948559) (lf 16174948559)) (node (lf 3350935) (lf 945847186716180518) (lf 3350935) (lf 3350935))) (node (node (lf 97316510998665) (lf 9371927857734559154200) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772698647) (lf 91270269943828) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564270233) (lf 78070291791886) (lf 14564270233) (lf 14564270233)) (lf 3244331)) (node (node (lf 1270064576834289691) (lf 7527109338470707314718) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091053) (lf 1157559255659610148) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 747687700647411732) (lf 17114587295) (lf 17114587295)) (lf 3375473)) (node (node (lf 270361) (lf 9372080995515052818484) (lf 270361) (lf 270361)) (node (lf 963883583378350214) (lf 7748263089678137262088) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 68727329169461) (lf 82471559970838) (lf 68727329169461) (lf 68727329169461)) (lf 9297870661063897497616))))) (node (node (node (node (node (lf 1204359) (lf 7379472327789397770256) (lf 1204359) (lf 1204359)) (node (lf 1319057) (lf 8043744286519220420662) (lf 1319057) (lf 1319057)) (node (lf 12101460473106039095304) (lf 6124958618387998687240) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 139104664330421) (lf 1098960780638715926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 81000834017453136398098436) (lf 8043537104443686584344) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915460010125) (lf 88519813840904) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948553) (lf 747674506507747340) (lf 16174948553) (lf 16174948553)) (node (lf 3547567) (lf 7748524314949199642662) (lf 3547567) (lf 3547567))) (node (node (lf 1237139) (lf 6198817663272125448220) (lf 1237139) (lf 1237139)) (node (lf 1515703) (lf 108862456250388) (lf 1515703) (lf 1515703)) (node (lf 67626206978075) (lf 6051207674188580175886) (lf 67626206978075) (lf 67626206978075)) (lf 3440941)) (node (node (lf 102814874558611) (lf 9371783745845017919518) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341883) (lf 141298384584742) (lf 8523341883) (lf 8523341883)) (node (lf 1056861) (lf 90167335747604) (lf 1056861) (lf 1056861)) (lf 3506545))) (node (node (node (lf 11208417415) (lf 9371864802941729341456) (lf 11208417415) (lf 11208417415)) (node (lf 1324087980348211239) (lf 9371927876426256826426) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 181424653697099) (lf 6124994647185017716744) (lf 181424653697099) (lf 181424653697099)) (node (lf 2040053) (lf 84667361738778) (lf 2040053) (lf 2040053))) (node (node (lf 1171471) (lf 7600842268271616311320) (lf 1171471) (lf 1171471)) (node (lf 104465417232550) (lf 891801246301208588) (lf 104465417232550) (lf 104465417232550)) (node (lf 48933972369429) (lf 693631311247785996) (lf 48933972369429) (lf 48933972369429)) (node (lf 3457297) (lf 108859033698346) (lf 3457297) (lf 3457297))) (node (node (lf 30238650343447) (lf 7379472334386467536924) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 141297310842902) (lf 3825541145) (lf 3825541145)) (node (lf 122060556427418) (lf 738668411596603406) (lf 122060556427418) (lf 122060556427418)) (lf 3547567)) (node (node (lf 8043618172539877081226) (lf 8043618178033072422952) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325151) (lf 4966400033) (lf 17114325151) (lf 17114325151)) (node (lf 1777825) (lf 108859033698324) (lf 1777825) (lf 1777825)) (lf 3441021))) (node (node (node (lf 9740205152083657228297) (lf 7895909108658213191704) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 31338833174537) (lf 9372026971011221946454) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028331806795) (lf 747672307753074696) (lf 61028331806795) (lf 61028331806795)) (node (lf 1153060609204125884) (lf 84670583521306) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 96217938927759) (lf 7527091320773662916632) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702673) (lf 725164211931660302) (lf 11879702673) (lf 11879702673)) (node (lf 47834326425623) (lf 747674511339733004) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195163) (lf 108859839037510) (lf 3195163) (lf 3195163))) (node (node (lf 7895918115861830975622) (lf 9371783744745506291740) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 67624193450027) (lf 891797393312587802) (lf 67624193450027) (lf 67624193450027)) (node (lf 16980353243) (lf 891790799732785166) (lf 16980353243) (lf 16980353243)) (lf 3457357)) (node (node (lf 990879889489084556) (lf 9371873825534146887724) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1548449) (lf 141300532330566) (lf 1548449) (lf 1548449)) (node (lf 1974477) (lf 7748326147769501958166) (lf 1974477) (lf 1974477)) (lf 7526956208386795044880))) (node (node (node (lf 9597722763) (lf 7895918115857467949080) (lf 9597722763) (lf 9597722763)) (node (lf 11342749833) (lf 88519813005320) (lf 11342749833) (lf 11342749833)) (node (lf 122059683840142) (lf 1098953083654324232) (lf 122059683840142) (lf 122059683840142)) (node (lf 2105585) (lf 891802893555384356) (lf 2105585) (lf 2105585))) (node (node (lf 9346855575561) (lf 9371846792941266337816) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299797) (lf 141296774529038) (lf 64325524299797) (lf 64325524299797)) (node (lf 5973401673) (lf 945832894944395276) (lf 5973401673) (lf 5973401673)) (lf 3211559)) (node (node (lf 972878685320454294) (lf 6862945487022662680606) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094009373) (lf 141298250367012) (lf 4094009373) (lf 4094009373)) (node (lf 6375989279) (lf 82470754238484) (lf 6375989279) (lf 6375989279)) (lf 3375457)) (node (node (lf 122606218076303) (lf 9371873826633658515502) (lf 122606218076303) (lf 122606218076303)) (node (lf 47834058006599) (lf 17247977582) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974385) (lf 82468338483222) (lf 1974385) (lf 1974385)) (lf 6198817656675055681552)))) (node (node (node (node (lf 1409359877) (lf 7379481334988652527632) (lf 1409359877) (lf 1409359877)) (node (lf 3020234789) (lf 9372062982216054931510) (lf 3020234789) (lf 3020234789)) (node (lf 1646791) (lf 9002650693891923230728) (lf 1646791) (lf 1646791)) (node (lf 1135043461982617780) (lf 738675006250450970) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 95118293049483) (lf 9371702677753190219800) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433647) (lf 76974471151628) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 945832893064839180) (lf 50033618231379) (lf 50033618231379)) (node (lf 3293449) (lf 945847186716442662) (lf 3293449) (lf 3293449))) (node (node (lf 1728659) (lf 7379409283991684235292) (lf 1728659) (lf 1728659)) (node (lf 1564855) (lf 17247584276) (lf 1564855) (lf 1564855)) (node (lf 67626341195803) (lf 9002686725987477143566) (lf 67626341195803) (lf 67626341195803)) (lf 3391797)) (node (node (lf 120409073885339) (lf 9371873817837565493278) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 91264431472673) (lf 4228243487) (lf 4228243487)) (node (lf 106390194915959185433296928) (lf 891803990382395412) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424633))) (node (node (node (lf 1122313) (lf 9371927853336512643088) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 9371873843126332932172) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458688525) (lf 6125012661583527231496) (lf 51132458688525) (lf 51132458688525)) (node (lf 69827377979451) (lf 84670582964250) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 43433863667727) (lf 9150368770466037219352) (lf 43433863667727) (lf 43433863667727)) (node (lf 104465350049934) (lf 945844441829752844) (lf 104465350049934) (lf 104465350049934)) (node (lf 12544308438262711230484) (lf 693631316616495116) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 3195157) (lf 7382581290) (lf 3195157) (lf 3195157))) (node (node (lf 1252047977422454807) (lf 9371720694350722990108) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639145) (lf 82468338409494) (lf 12416639145) (lf 12416639145)) (node (lf 6241869909) (lf 747675608435441678) (lf 6241869909) (lf 6241869909)) (lf 3260743)) (node (node (lf 51129237069845) (lf 9298059825442386935848) (lf 51129237069845) (lf 51129237069845)) (node (lf 499769) (lf 115459526115370) (lf 499769) (lf 499769)) (node (lf 958501) (lf 134148203823124) (lf 958501) (lf 958501)) (lf 3359103))) (node (node (node (lf 92919001325703) (lf 9297861658262689251352) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121824421) (lf 9372063014101892137072) (lf 97318121824421) (lf 97318121824421)) (node (lf 43435743043599) (lf 9002758780282980319240) (lf 43435743043599) (lf 43435743043599)) (node (lf 14093889002893577273406) (lf 747687703063347236) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 113810124955787) (lf 8043600154838469885976) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879653521) (lf 747686058359308302) (lf 11879653521) (lf 11879653521)) (node (lf 14564384919) (lf 76970780344332) (lf 14564384919) (lf 14564384919)) (node (lf 3326235) (lf 1098987168515080262) (lf 3326235) (lf 3326235))) (node (node (lf 7896026205551422750854) (lf 9371864809538799108124) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11585104751533025091610) (lf 945844442769276954) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832803997) (lf 78073513459726) (lf 14832803997) (lf 14832803997)) (lf 3195219)) (node (node (lf 1302559) (lf 9371927868729675431980) (lf 1302559) (lf 1302559)) (node (lf 2105529) (lf 141300532625478) (lf 2105529) (lf 2105529)) (node (lf 1679533) (lf 738672805079711766) (lf 1679533) (lf 1679533)) (lf 8855121781696298680336))) (node (node (node (lf 1155085) (lf 9297870665461944008728) (lf 1155085) (lf 1155085)) (node (lf 163830319906859) (lf 747686057956655112) (lf 163830319906859) (lf 163830319906859)) (node (lf 5436448841) (lf 74774978871304) (lf 5436448841) (lf 5436448841)) (node (lf 3227907) (lf 90168141365284) (lf 3227907) (lf 3227907))) (node (node (lf 82208726765350394861289480) (lf 9150512885654113337368) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416622757) (lf 141297310679060) (lf 12416622757) (lf 12416622757)) (node (lf 8120901657) (lf 1098955283080577036) (lf 8120901657) (lf 8120901657)) (lf 3326247)) (node (node (lf 32437673631771) (lf 6862963501421172195358) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 1157533966891794468) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 84665214124052) (lf 17114587355) (lf 17114587355)) (lf 3490145)) (node (node (lf 8191075032088930599054) (lf 9372080992216517935150) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 179226167279687) (lf 5534653800828964536328) (lf 179226167279687) (lf 179226167279687)) (node (lf 2007157) (lf 82471559708694) (lf 2007157) (lf 2007157)) (lf 6862900443329807499280)))) (node (node (node (node (lf 2483200005) (lf 8043591143241168617488) (lf 2483200005) (lf 2483200005)) (node (lf 99517413531813) (lf 9371864826031473524794) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512009) (lf 74769609424904) (lf 13490512009) (lf 13490512009)) (node (lf 17047683286) (lf 747682203357724698) (lf 17047683286) (lf 17047683286))) (node (node (lf 112710479126669) (lf 7600833261072361553944) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049810471) (lf 725164211797442572) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410953392339) (lf 6124994649384040972300) (lf 120410953392339) (lf 120410953392339)) (node (lf 3293453) (lf 945847188595556390) (lf 3293453) (lf 3293453))) (node (node (lf 29139004465157) (lf 8043492070646436053020) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819292327) (lf 141303619682324) (lf 12819292327) (lf 12819292327)) (node (lf 67626072629275) (lf 7748326143371455447054) (lf 67626072629275) (lf 67626072629275)) (lf 3522875)) (node (node (lf 120407194820747) (lf 9298140884738121613342) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325103) (lf 91270270533670) (lf 12819325103) (lf 12819325103)) (node (lf 2105567) (lf 1098969576328445972) (lf 2105567) (lf 2105567)) (lf 3187075))) (node (node (node (lf 40134925950981) (lf 6198808653873847435288) (lf 40134925950981) (lf 40134925950981)) (node (lf 819750800968704134) (lf 9372081008709192351820) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1495245659191222284) (lf 693629117593239560) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1702428837122097210) (lf 9002902905366661087258) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 9961593105864873607183) (lf 6862999526919656341528) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 7583703087) (lf 1098966829160628236) (lf 7583703087) (lf 7583703087)) (node (lf 16443416787) (lf 738667309669056524) (lf 16443416787) (lf 16443416787)) (node (lf 3211543) (lf 1098993765584617514) (lf 3211543) (lf 3211543))) (node (node (lf 100615582834835) (lf 8043564128240474112028) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 141297311399958) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 747675611656667150) (lf 6241820749) (lf 6241820749)) (lf 3490121)) (node (node (lf 85835946946058649289785356) (lf 7600842279266732589100) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788214909369626001440) (lf 134148203560993) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16174882985) (lf 134148204118036) (lf 16174882985) (lf 16174882985)) (lf 3539327))) (node (node (node (lf 110511187435657) (lf 6420178589958019465240) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121824393) (lf 88520082333708) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644900102929432590) (lf 945830694041763848) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2105473) (lf 747687706284572708) (lf 2105473) (lf 2105473))) (node (node (lf 113811198697607) (lf 7379535382582227583000) (lf 113811198697607) (lf 113811198697607)) (node (lf 12282405011) (lf 891801246435426318) (lf 12282405011) (lf 12282405011)) (node (lf 118211661586583) (lf 76974001569804) (lf 118211661586583) (lf 118211661586583)) (node (lf 3473693) (lf 115456908869706) (lf 3473693) (lf 3473693))) (node (node (lf 31337759285257) (lf 9150566931048665137180) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 1098966830100152346) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1098956382189502478) (lf 1826911) (lf 1826911)) (lf 3342675)) (node (node (lf 52231030431771) (lf 7600896323561772761134) (lf 52231030431771) (lf 52231030431771)) (node (lf 9445588753034933305504) (lf 10805428298) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980222125) (lf 738672810448420886) (lf 16980222125) (lf 16980222125)) (lf 6198808649475800924176))) (node (node (node (lf 42333143965709) (lf 6641584554839210524696) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131661) (lf 141296371318792) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965201) (lf 639588115719241740) (lf 7583965201) (lf 7583965201)) (node (lf 3293443) (lf 90168141660196) (lf 3293443) (lf 3293443))) (node (node (lf 79724190736521) (lf 8043744270026546003992) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443154597) (lf 90170758299668) (lf 16443154597) (lf 16443154597)) (node (lf 14564368585) (lf 747675606019375118) (lf 14564368585) (lf 14564368585)) (lf 3506473)) (node (node (lf 1270046982769180699) (lf 7379481342685233922078) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685058205) (lf 90167335747617) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 84669777526804) (lf 14967038111) (lf 14967038111)) (lf 3211631)) (node (node (lf 1318945) (lf 8043744285419708792884) (lf 1318945) (lf 1318945)) (node (lf 118210990497927) (lf 630578717441228808) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528305913909) (lf 945838390623420438) (lf 66528305913909) (lf 66528305913909)) (lf 7822131135164449013776)))) (node (node (node (node (lf 13355786375) (lf 9297996761853464100880) (lf 13355786375) (lf 13355786375)) (node (lf 12080971941) (lf 8043735281518988918842) (lf 12080971941) (lf 12080971941)) (node (lf 14564270217) (lf 74774172827656) (lf 14564270217) (lf 14564270217)) (node (lf 17047404726) (lf 747682207921127450) (lf 17047404726) (lf 17047404726))) (node (node (lf 918820095555379338) (lf 6715398552731947221016) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 61026049777679) (lf 1157516373094875148) (lf 61026049777679) (lf 61026049777679)) (node (lf 117661972979858) (lf 675616917301673996) (lf 117661972979858) (lf 117661972979858)) (node (lf 3260687) (lf 91267653287974) (lf 3260687) (lf 3260687))) (node (node (lf 10182981059645553180693) (lf 9371657643955939688476) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 3825655833) (lf 747686058896179222) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439131) (lf 738668407033200654) (lf 121510733439131) (lf 121510733439131)) (lf 3440961)) (node (node (lf 8043492070650799079562) (lf 7600842277067709333544) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292319) (lf 141298385240102) (lf 12819292319) (lf 12819292319)) (node (lf 2105565) (lf 115454224187412) (lf 2105565) (lf 2105565)) (lf 3342715))) (node (node (node (lf 9740061028098951421956) (lf 6862891440528599253016) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 100067236438150) (lf 9372026966613175435342) (lf 100067236438150) (lf 100067236438150)) (node (lf 14832738445) (lf 738665110645800968) (lf 14832738445) (lf 14832738445)) (node (lf 14020102025499227619388) (lf 1098962979258974234) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 113809185431691) (lf 7896017195049270280216) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703081) (lf 88520215658510) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 747674506776330252) (lf 1761367) (lf 1761367)) (node (lf 3408153) (lf 134148606820394) (lf 3408153) (lf 3408153))) (node (node (lf 118209782161559) (lf 8043618171436002656284) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 1157516374034399258) (lf 16711622809) (lf 16711622809)) (node (lf 6241755165) (lf 78072707891214) (lf 6241755165) (lf 6241755165)) (lf 3260747)) (node (node (lf 85837127663781805736230924) (lf 8043618180232095678508) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 10805526570) (lf 1564833) (lf 1564833)) (node (lf 16107765928) (lf 6125012669280108625942) (lf 16107765928) (lf 16107765928)) (lf 6346364587667236257808))) (node (node (node (lf 900803498022609030) (lf 7379409281792660979736) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11342766217) (lf 725156514947497992) (lf 11342766217) (lf 11342766217)) (node (lf 999913480378695822) (lf 7748524298456525225992) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1056881) (lf 90167335796772) (lf 1056881) (lf 1056881))) (node (node (lf 7600842271574581174410) (lf 7600959361861928157208) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12483723410) (lf 141296774234126) (lf 12483723410) (lf 12483723410)) (node (lf 14430036119) (lf 891789700221157388) (lf 14430036119) (lf 14430036119)) (node (lf 3440927) (lf 1098993765584846930) (lf 3440927) (lf 3440927))) (node (node (lf 84628054252200188107194376) (lf 9372080982320913285148) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 747687700647411745) (lf 8389107771) (lf 8389107771)) (node (lf 6376087583) (lf 738672804676943892) (lf 6376087583) (lf 6376087583)) (lf 3359067)) (node (node (lf 86441664369572614550798350) (lf 9371864819434403758126) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1671368) (lf 115456908869665) (lf 1671368) (lf 1671368)) (node (lf 62129856700463) (lf 7748380190965030502422) (lf 62129856700463) (lf 62129856700463)) (lf 7600761199080276983824))) (node (node (node (lf 9887652997286160605188) (lf 7527028270378879615000) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11068316686594672508940) (lf 945844441561317384) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027448465) (lf 639588121087950860) (lf 14027448465) (lf 14027448465)) (node (lf 3416479) (lf 91266847424550) (lf 3416479) (lf 3416479))) (node (node (lf 7674638256168252850316) (lf 9298239960631389061144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638307581975) (lf 141298384551956) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711884953) (lf 945833992576466958) (lf 16711884953) (lf 16711884953)) (lf 3260715)) (node (node (lf 87421711769747) (lf 8043618172535514284062) (lf 87421711769747) (lf 87421711769747)) (node (lf 16980091037) (lf 90170759004196) (lf 16980091037) (lf 16980091037)) (node (lf 778329) (lf 90162772344852) (lf 778329) (lf 778329)) (lf 3408241)) (node (node (lf 270353) (lf 8043618185729653817398) (lf 270353) (lf 270353)) (node (lf 113263121064070) (lf 630578722004631560) (lf 113263121064070) (lf 113263121064070)) (node (lf 7852433461) (lf 945838392502534166) (lf 7852433461) (lf 7852433461)) (lf 6346436645261274316816))))) (node (node (node (node (node (lf 1204363) (lf 7600833256674315042832) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 9298140897932261146678) (lf 1351717) (lf 1351717)) (node (lf 1477229061658451976) (lf 7305550239107557474312) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 138555110105300) (lf 6125057707475405668378) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 86321394720907) (lf 8855193843688383250456) (lf 86321394720907) (lf 86321394720907)) (node (lf 12684992677) (lf 639588115115261964) (lf 12684992677) (lf 12684992677)) (node (lf 14027399313) (lf 76968632680460) (lf 14027399313) (lf 14027399313)) (node (lf 3383707) (lf 891803993067012134) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 6346391615862070296604) (lf 14161207443) (lf 14161207443)) (node (lf 12416639143) (lf 141300532297748) (lf 12416639143) (lf 12416639143)) (node (lf 52232909905995) (lf 6124994650483552600078) (lf 52232909905995) (lf 52232909905995)) (lf 3457325)) (node (node (lf 120407060603027) (lf 7600977379558972555294) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309039) (lf 891803990382395425) (lf 4228309039) (lf 4228309039)) (node (lf 761889) (lf 1098968476816801812) (lf 761889) (lf 761889)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 8043735258429244735504) (lf 13355901063) (lf 13355901063)) (node (lf 161631296618535) (lf 9372026955618059157562) (lf 161631296618535) (lf 161631296618535)) (node (lf 181425459003467) (lf 7305586267904576503816) (lf 181425459003467) (lf 181425459003467)) (node (lf 2039993) (lf 945840589646413850) (lf 2039993) (lf 2039993))) (node (node (lf 25840603766799) (lf 7822203197156533583896) (lf 25840603766799) (lf 25840603766799)) (node (lf 96768768655502) (lf 1157533965281181708) (lf 96768768655502) (lf 96768768655502)) (node (lf 51132995624981) (lf 693631313395269644) (lf 51132995624981) (lf 51132995624981)) (node (lf 3490065) (lf 1098987168514752554) (lf 3490065) (lf 3490065))) (node (node (lf 47830836387863) (lf 7600833263271384809500) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639529) (lf 891795194289332246) (lf 8120639529) (lf 8120639529)) (node (lf 120960977617050) (lf 738668412401909774) (lf 120960977617050) (lf 120960977617050)) (lf 3162439)) (node (node (lf 1286173) (lf 7822320299542938452008) (lf 1286173) (lf 1286173)) (node (lf 9371806279240076607646) (lf 10805133354) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2105553) (lf 108859839004692) (lf 2105553) (lf 2105553)) (lf 3473789))) (node (node (node (lf 84122371432583) (lf 8043483061248158040088) (lf 84122371432583) (lf 84122371432583)) (node (lf 89462576903014139050622984) (lf 9298239996915272777818) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 44535523139599) (lf 7305658325498614562824) (lf 44535523139599) (lf 44535523139599)) (node (lf 2089087) (lf 1098962979661971482) (lf 2089087) (lf 2089087))) (node (node (lf 113810124972175) (lf 7600878297068635340824) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686383) (lf 1157509776159227918) (lf 16174686383) (lf 16174686383)) (node (lf 12617996333166656897046) (lf 9002758782482003574796) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3244315) (lf 945864780781600838) (lf 3244315) (lf 3244315))) (node (node (lf 7896026205551489900690) (lf 7527172387765978988572) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 67624193450011) (lf 1157533966220705818) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853149) (lf 945833992576909326) (lf 14832853149) (lf 14832853149)) (lf 3490125)) (node (node (lf 990895282853224602) (lf 8043744281021662281772) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105533) (lf 945864778902454305) (lf 2105533) (lf 2105533)) (node (lf 1974445) (lf 693636813369327638) (lf 1974445) (lf 1974445)) (lf 7600743184681767469072))) (node (node (node (lf 10403029131) (lf 8043492068447412797464) (lf 10403029131) (lf 10403029131)) (node (lf 6789194545579406164104) (lf 141296371138568) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465229) (lf 945830695921139720) (lf 5436465229) (lf 5436465229)) (node (lf 3162371) (lf 891802894360690724) (lf 3162371) (lf 3162371))) (node (node (lf 26939175854093) (lf 7822347312344609701912) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987297813) (lf 1157559254183215118) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901719) (lf 9002956940865608237068) (lf 8120901719) (lf 8120901719)) (lf 3227943)) (node (node (lf 7969822190145161576584) (lf 7379454321087469649950) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107757) (lf 891802890870751265) (lf 8389107757) (lf 8389107757)) (node (lf 8523603999) (lf 82471559544852) (lf 8523603999) (lf 8523603999)) (lf 3408225)) (node (node (lf 122608365592731) (lf 9298140893534214635566) (lf 122608365592731) (lf 122608365592731)) (node (lf 1468220762757857351) (lf 134151224115316) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 13577380161132323012656) (lf 945838390623158294) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 6346391609265000529936)))) (node (node (node (node (lf 2483101701) (lf 7527055287578597376016) (lf 2483101701) (lf 2483101701)) (node (lf 2751766533) (lf 9372080996614564446262) (lf 2751766533) (lf 2751766533)) (node (lf 13490512009) (lf 675614712372822024) (lf 13490512009) (lf 13490512009)) (node (lf 17114800311) (lf 7748371185964799000602) (lf 17114800311) (lf 17114800311))) (node (node (lf 112710479093899) (lf 6420241640352802766872) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941189349415) (lf 141296639574028) (lf 26941189349415) (lf 26941189349415)) (node (lf 185823237144659) (lf 76973196083212) (lf 185823237144659) (lf 185823237144659)) (node (lf 3326217) (lf 91266847686694) (lf 3326217) (lf 3326217))) (node (node (lf 15944596496389) (lf 7526983236581629083676) (lf 15944596496389) (lf 15944596496389)) (node (lf 12282290327) (lf 115459526115348) (lf 12282290327) (lf 12282290327)) (node (lf 67626072694859) (lf 675618017618608142) (lf 67626072694859) (lf 67626072694859)) (lf 3424565)) (node (node (lf 102815008776339) (lf 8043744273325080887326) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341871) (lf 91270270238758) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 91264431472660) (lf 1827037) (lf 1827037)) (lf 3449251))) (node (node (node (lf 13745036271621) (lf 9372026932528314974224) (lf 13745036271621) (lf 13745036271621)) (node (lf 96218610196615) (lf 9371927886321861476428) (lf 96218610196615) (lf 96218610196615)) (node (lf 1495245659191222346) (lf 7305604282303086018568) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 68727731871803) (lf 891797393581326362) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1215997190170869775) (lf 9297942723055982067736) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3288719405) (lf 76973196189708) (lf 3288719405) (lf 3288719405)) (node (lf 14564368595) (lf 6125057699778824273932) (lf 14564368595) (lf 14564368595)) (node (lf 3227925) (lf 134148203823146) (lf 3227925) (lf 3227925))) (node (node (lf 10256777044239291973655) (lf 6862972507520915324956) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12416639129) (lf 88520752971798) (lf 12416639129) (lf 12416639129)) (node (lf 6241869901) (lf 7748380186566983991310) (lf 6241869901) (lf 6241869901)) (lf 3293511)) (node (node (lf 51129237069837) (lf 9372026945722454507560) (lf 51129237069837) (lf 51129237069837)) (node (lf 499745) (lf 115457378631722) (lf 499745) (lf 499745)) (node (lf 23891705892) (lf 8187887636) (lf 23891705892) (lf 23891705892)) (lf 3383707))) (node (node (node (lf 110511187370119) (lf 9371648634557661675544) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335525) (lf 9372081028500401651824) (lf 101716168335525) (lf 101716168335525)) (node (lf 61029271330891) (lf 747672313121783816) (lf 61029271330891) (lf 61029271330891)) (node (lf 115457138711704186097745982) (lf 7748380198661611896868) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 113811198697611) (lf 9150404799263056248856) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686377) (lf 78068144414734) (lf 16174686377) (lf 16174686377)) (node (lf 14967038163) (lf 945832893065019404) (lf 14967038163) (lf 14967038163)) (node (lf 3375389) (lf 108859839332422) (lf 3375389) (lf 3375389))) (node (node (lf 13745439023113) (lf 8043735265026314502172) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107355) (lf 1157540563290570778) (lf 12685107355) (lf 12685107355)) (node (lf 16980353229) (lf 945833994456023054) (lf 16980353229) (lf 16980353229)) (lf 3227987)) (node (node (lf 17044242358287) (lf 9372026947921477763116) (lf 17044242358287) (lf 17044242358287)) (node (lf 1450145) (lf 141300532723782) (lf 1450145) (lf 1450145)) (node (lf 16980517069) (lf 7305649325995941199894) (lf 16980517069) (lf 16980517069)) (lf 9297843639466133225488))) (node (node (node (lf 24740152582149) (lf 9371657641756916432920) (lf 24740152582149) (lf 24740152582149)) (node (lf 163831125213227) (lf 1157516372826439688) (lf 163831125213227) (lf 163831125213227)) (node (lf 7583965261) (lf 1098953084057321480) (lf 7583965261) (lf 7583965261)) (node (lf 3252619) (lf 945846089083928612) (lf 3252619) (lf 3252619))) (node (node (lf 82209907429036952849072140) (lf 9298086838244058185752) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443187381) (lf 88521021014036) (lf 16443187381) (lf 16443187381)) (node (lf 14564384981) (lf 675618010907705358) (lf 14564384981) (lf 14564384981)) (lf 3408169)) (node (node (lf 50029859676187) (lf 7527046288075924013086) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 90170758610980) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 891797393312530452) (lf 14967070879) (lf 14967070879)) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 9371765743541136310324) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 179226167328839) (lf 5682227753418909384712) (lf 179226167328839) (lf 179226167328839)) (node (lf 8389599349) (lf 891795194558070806) (lf 8389599349) (lf 8389599349)) (lf 7379409277394614468624)))) (node (node (node (node (lf 9597689991) (lf 8043600150440423374864) (lf 9597689991) (lf 9597689991)) (node (lf 98967590600869) (lf 8043708259921224646714) (lf 98967590600869) (lf 98967590600869)) (node (lf 1712329) (lf 891787497707831304) (lf 1712329) (lf 1712329)) (node (lf 17047683254) (lf 7305658335394219212826) (lf 17047683254) (lf 17047683254))) (node (node (lf 112711552868493) (lf 7895981166252251250712) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770743823) (lf 738678858970333196) (lf 34637770743823) (lf 34637770743823)) (node (lf 118211795902611) (lf 675616912738271244) (lf 118211795902611) (lf 118211795902611)) (node (lf 3326221) (lf 9002956955159259398182) (lf 3326221) (lf 3326221))) (node (node (lf 46731190509573) (lf 8855148809891132719132) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282290327) (lf 10805526548) (lf 12282290327) (lf 12282290327)) (node (lf 104576584825608357357961290) (lf 693632415322816526) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3350935)) (node (node (lf 120409073901723) (lf 9371927861033094037534) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 141298385141798) (lf 12819325087) (lf 12819325087)) (node (lf 1826977) (lf 91267652698132) (lf 1826977) (lf 1826977)) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 6346382606463792283672) (lf 22541666230281) (lf 22541666230281)) (node (lf 100067236446375) (lf 9298140911126400680014) (lf 100067236446375) (lf 100067236446375)) (node (lf 1712333) (lf 6125057697579801018376) (lf 1712333) (lf 1712333)) (node (lf 1702429936633724986) (lf 891797396802551834) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1216014783430770703) (lf 7379508360984463310872) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3288702993) (lf 1157559254048997388) (lf 3288702993) (lf 3288702993)) (node (lf 16443449557) (lf 7748371178268217606156) (lf 16443449557) (lf 16443449557)) (node (lf 3227927) (lf 115456908869674) (lf 3227927) (lf 3227927))) (node (node (lf 118207768879251) (lf 8043591149838238384156) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622837) (lf 1098966829831716886) (lf 16711622837) (lf 16711622837)) (node (lf 8389369941) (lf 891790796242894862) (lf 8389369941) (lf 8389369941)) (lf 3539273)) (node (node (lf 85837127537679366701088780) (lf 8855220876281263800364) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564861) (lf 134151224066090) (lf 1564861) (lf 1564861)) (node (lf 16711753897) (lf 8188182548) (lf 16711753897) (lf 16711753897)) (lf 5756068777307456864272))) (node (node (node (lf 110512261177481) (lf 6641539518842936737816) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879653543) (lf 88521021857818) (lf 11879653543) (lf 11879653543)) (node (lf 114912858267791) (lf 1098953083654062088) (lf 114912858267791) (lf 114912858267791)) (node (lf 1056895) (lf 891802890870800420) (lf 1056895) (lf 1056895))) (node (node (lf 6420178585566483398790) (lf 7600896311467144855576) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550856851) (lf 1157533965415399438) (lf 12550856851) (lf 12550856851)) (node (lf 14430134423) (lf 891789696999931916) (lf 14430134423) (lf 14430134423)) (node (lf 3490077) (lf 134148204118090) (lf 3490077) (lf 3490077))) (node (node (lf 48929945329673) (lf 9298140883638609985564) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124085) (lf 1157559254988521498) (lf 4094124085) (lf 4094124085)) (node (lf 6376087639) (lf 78073513754638) (lf 6376087639) (lf 6376087639)) (lf 3391829)) (node (node (lf 34636696838159) (lf 8043618181331607306286) (lf 34636696838159) (lf 34636696838159)) (node (lf 14295867593) (lf 17247879242) (lf 14295867593) (lf 14295867593)) (node (lf 138554572898476) (lf 747680004334469142) (lf 138554572898476) (lf 138554572898476)) (lf 6420169578360718196752))) (node (node (node (lf 42334217707533) (lf 6715371531134182948888) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 1157533965012746248) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448525) (lf 7748272099076415275020) (lf 14027448525) (lf 14027448525)) (node (lf 3318163) (lf 891803990382428198) (lf 3318163) (lf 3318163))) (node (node (lf 97316511015049) (lf 9150548914451132366872) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098981675520925860) (lf 90168610816020) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564368537) (lf 78068144308238) (lf 14564368537) (lf 14564368537)) (lf 3522857)) (node (node (lf 1270064574955225115) (lf 7600842271570151194654) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16980091061) (lf 90168611422244) (lf 16980091061) (lf 16980091061)) (node (lf 17114587343) (lf 1098962979258581012) (lf 17114587343) (lf 17114587343)) (lf 3285391)) (node (node (lf 270367) (lf 9371927873127721943092) (lf 270367) (lf 270367)) (node (lf 118211393151111) (lf 7305541231908302716936) (lf 118211393151111) (lf 118211393151111)) (node (lf 8389566549) (lf 82470754664470) (lf 8389566549) (lf 8389566549)) (lf 7895918111459421437968)))) (node (node (node (node (lf 10134610055) (lf 9371783738148436525072) (lf 10134610055) (lf 10134610055)) (node (lf 12081004709) (lf 8855419042361449857082) (lf 12081004709) (lf 12081004709)) (node (lf 1646729) (lf 1098953083653881864) (lf 1646729) (lf 1646729)) (node (lf 13872528070710125068344) (lf 9002758790178584969242) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 918828891648401546) (lf 6862972505321892069400) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 91277957943850287122137102) (lf 76968632786956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119860996235410) (lf 9002686724887965515788) (lf 119860996235410) (lf 119860996235410)) (node (lf 3293455) (lf 1098969576731738150) (lf 3293455) (lf 3293455))) (node (node (lf 10182981059645284720644) (lf 7379454319987958022172) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8120639543) (lf 1157516373765963798) (lf 8120639543) (lf 8120639543)) (node (lf 122610245066907) (lf 7305649321597894688782) (lf 122610245066907) (lf 122610245066907)) (lf 3473729)) (node (node (lf 8043618172539944263826) (lf 7379508369780556333096) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325175) (lf 108856349114401) (lf 17114325175) (lf 17114325175)) (node (lf 1810593) (lf 8187625492) (lf 1810593) (lf 1810593)) (lf 3375485))) (node (node (node (lf 9740205143287027277828) (lf 7379400274593406222360) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1384489) (lf 9372081009808703979598) (lf 1384489) (lf 1384489)) (node (lf 1679501) (lf 7748371176069194350600) (lf 1679501) (lf 1679501)) (node (lf 114852675792889672658288700) (lf 945840591525789722) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87420906365063) (lf 8043591147639215128600) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583703057) (lf 141296773791758) (lf 7583703057) (lf 7583703057)) (node (lf 48934106587159) (lf 7305658327697637818380) (lf 48934106587159) (lf 48934106587159)) (node (lf 3424537) (lf 945864778902487110) (lf 3424537) (lf 3424537))) (node (node (lf 100615985488019) (lf 8855274910680699322396) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 84665214181402) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 891790796511559694) (lf 8389369885) (lf 8389369885)) (lf 3293515)) (node (node (lf 103914386186381) (lf 7527172396562072010796) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105535) (lf 17247977514) (lf 2105535) (lf 2105535)) (node (lf 16644636840) (lf 693636808805924886) (lf 16644636840) (lf 16644636840)) (lf 6420151563962208682000))) (node (node (node (lf 900812294115631238) (lf 7526983234382605828120) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 97318121808009) (lf 1157502079175065608) (lf 97318121808009) (lf 97318121808009)) (node (lf 114363102445710) (lf 891787500392595464) (lf 114363102445710) (lf 114363102445710)) (node (lf 2105599) (lf 90168141103140) (lf 2105599) (lf 2105599))) (node (node (lf 7600842271574581174406) (lf 8043681219631762702360) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12483739794) (lf 945844441963970574) (lf 12483739794) (lf 12483739794)) (node (lf 8191327264458147414166) (lf 945832893065281548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3490079) (lf 115456909099090) (lf 3490079) (lf 3490079))) (node (node (lf 119307280507017) (lf 6420223629252828135454) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 747687708901818404) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 747680004065902612) (lf 8523604055) (lf 8523604055)) (lf 3391835)) (node (node (lf 86441664369572614550765582) (lf 8043708253324154880046) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1736904) (lf 141303619682414) (lf 1736904) (lf 1736904)) (node (lf 69826438094895) (lf 747680008897871894) (lf 69826438094895) (lf 69826438094895)) (lf 7895909104260166680592))) (node (node (node (lf 9887797112474236461060) (lf 7600815246673852039192) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11068316686594672459788) (lf 88519813742600) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432137) (lf 675616911396077580) (lf 14027432137) (lf 14027432137)) (node (lf 3449251) (lf 1098969576328478758) (lf 3449251) (lf 3449251))) (node (node (lf 7674638256168252850312) (lf 9372026936926361485336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1396149973103861798) (lf 2818842644) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 1794139) (lf 78072707710990) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 87421711769739) (lf 8855274911780210950174) (lf 87421711769739) (lf 87421711769739)) (node (lf 1564735) (lf 141298251022372) (lf 1564735) (lf 1564735)) (node (lf 778321) (lf 891802890870751252) (lf 778321) (lf 778321)) (lf 3441009)) (node (node (lf 1319071) (lf 9371864823832450269238) (lf 1319071) (lf 1319071)) (node (lf 117661167575174) (lf 630578722809937928) (lf 117661167575174) (lf 117661167575174)) (node (lf 139104933028053) (lf 945838393307840534) (lf 139104933028053) (lf 139104933028053)) (lf 6420223621556246741008))))))
set_option maxRecDepth 524288 in
private def p26615 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x85454cca99152e0f527c4c2c906e608541454f8782463dda5bfc3611f0d2df65be8b7f07a93dc61018f810b460f525b2c3391359258e0b580a503fe07ac0b58b6502e23dc24b0c35b06320cd419c832f12c2258c7c3c3811f073d441744f7f86e60b241ea4f77840605827b8c3bd014a07b41d085910ade15e47c088ab015623aa795c1ff03d52d961de80a503da0e5c1d085910af23e0457dc8d70156227a4d6c96712eb13ec0b1495f92ca0ce442d46fd889a0faa34cc6d7076a1a0c390467395f62bf41ea463391163e144d6451797062e141ea430192ea3e1442a426b85f6069c0e7802f01c60c04135800701360274139828908560014006800f1afa35ec6c084270e721cfc33586770d6a1bfc095826d05f20a3411e45099e561ad2140c6c90eee1bf2135c30105f6069c0e7802f014a3dfc135828102d6048c017803101c6003c31982f902561ad433586c50df21ce40bd833f05ba145c195827306e609b47248b6316ca0c240f5850907a918ce07182df067e05ec36486730dfa1cf428b833f001a003c1398f8684d73dfc18082fb034e073c01780a504d60a06055863284d7048c01780e3001a09ac17c812b0d6a19ac36286f90e7205ec19f82dd06560bc428b8273050209b47b88d8a84d705ac01880e3001a0b7c16d833f1eda0bb40bd86c90ce61bf439e826b0a2f028c215842684d70dac19f827305020854135895f072a2c0a284c2c10592257a180c1a701c600340b8850901560c04003810d01360274139842b1b5e14445858d9c86033dfc2888509015605c427f82fb034e073c0b580a50d32000c18080ab051a00bc071800d001e35f428b82f902561ad433586f90e723dda28bc23d1af50c060e781a705f605c428480ab1efe00bc071851705f204ac35a866b0df21ce41804f7784de1094139842b01450c0618080a308561092180c00d04e60a14140826f1b160c047b8c30916072c0458183d48a2f02940b581cf034e0bec27f81710a1202ac7bf85110d32000c091802f0062038c006802d0a2e028c215828d084a1ce433586b5025a12f4250823d1b211a66071800d001e026c04e827308561a646be8b0b884a3c34137469981c60274215809b024600bc018800d005a145c17c812b1eee1ad228bc2df05b63db47c145098a6605c40d380e3001a3dc40028007021a026c13985090a2236ca284c1cf005e03ac0fe800d1b522c2c6cd850904d61be433586990d6a02dc0968441097a145c2008da09ee33dfc288817109fe073c017800d1b3e09c437c866b0d6a04b425e8f709f0f09ac6be4f85840613ec0b34f8385da36cc10a849f094221442778f818406059a7bfc00d1b5d3dc62508db29edb07fc1cb81ea9ecb1a643cb87389e9f00ac0044f2f884e1e6639d874e8d730d2c3954651898a3cbc1f6463388523d8439c833f0cd60b7c35a82f9025516161b48f6485f70bec2c2855f801a002c643434b8f0e1a6a17dc02f039e161407481fd0d720a7414d80ab1eda3dc41a5800d00163d84214835b0e721cf433586730d6a1e64096812b05f63d3c7b286870c661eb432b855f0ca10d2e01781fd069610a27bec4c3097e16321a5c00d00161ce439e866b0ce61ad4364834a9ee314547b84f7b87d63de63948f778cd61ce42124f7589a612827b8c00d1b3d3db60068d9a869705ec095835b06963d3c3d787128dd304346c146b98062073c7b68031005e073c2c281a701c6003400784411b36113411386e90ce61ae409684bd1ee6000c21f80a308023dc27b9c43f01393dc61448e569edf189430c4f6d816e3dae34d866f0dce089a7b4c6570ac619427b3c6570ca13d3e36787191e9d3d9632c853f076a06f438d8f638f461b427abc3b50f021e0c38f4f4f9e9e3d5a7b0c17b0d9219cc39e84289ebf1e8c3be4f5d887e028a28bc4c50982145c2c6875d0f5e1d927adc40d07f13d6635c86730dd208a27abc2fb05fa0ed23a4c77b0f5e1d227aacf0d084d16162c280311dfb0a4c77e826c8b0b03a40fe800d0016003c1b28585037a3d4e36a86810e0e09fa7a6cefd1e9116160e7802f00620a4c7a682fb05fa0d94007800b03fa03a42c283b50e3619f4381827e9ea31c34387867d0cfe1c6c36983b51e9f16140de4f4d844a04ac3748f4b8eee1ae251dc6650cc2197c51f85db14751cbe3b1872e9e930a4c1384f4780223c9c0008f190d8d19ee33d87009e8b1bfc33ac0010cee19d27a1c4291e1a09c27a0c67b0dd93cfe37683ef1e7b19ec3984f3b8f2e1a6279cc6650cc616e42dd8403047e0fac1138f378e5e1d8c3754f358e7210a2799cf2d07dd3cc61f78f2f89263cb63948f2b8f2e1d3239dc7870e753ca60d4801101051aae3ca86aa9e4f06a40bc47538ec61d4a792c7770ea13c8e20685b89e430a541364f1f853a08aa090c1a900220482348c7950d213c762138f1b80021cec78cc7870cd93c5e02580fe9e2b03d400b8f1380ca036a784c0651e113c46331866105ea1822787cf0b08513c3637f8f0b8ec61cfa784c02300113c1e2258f0588523c0e1f78ef30e713c06139826c9dff199433185b89dfb1be433586e5044d3bee00f80089df3019477bc01700113bd603280089de71e5c3944ef18f0e1bea777c22b1ddb1be4775c7970dc92cd622583ee964b2cd414a8b249dd30a541384ee7852a08aa772c44b0851) (q (ReplayFast.packedGroup 6 0x11e422e85b707e2186a7e3c1fd1ea223747c98afb12ca195c1ad81b50da219f438d83b5063e3f162db88ed015622b25bfc371074a0e841ce83970a5a00cc01780e903fa0294006800b001e180c7dc857916fd3ee67dc88e49f8713e430d4fc1881611727dfc3f300113d4e2db861a96ff11e4206845c8c0707f47a88afb12ca2bdc18d8b7e86e314b40ff8123006600bc01880eb03fa038c052800d1e5607cc2c785950ade15d42bc857b06e205f40bf818105ba0dd41ea860310f62234442888310fe195c25580ab110221cc1608fad0395180e1ba83d5058623742db861486e3048c05281ff03e615ec2ba856f0b2a163c2aa852d03d600bc01880eb03fa003400583711ea620d444688851106195c29984ab036e220436786d10d0e19f43ae87670b1a3df42738519111218c4315860310f2222c1b586449ea7003c005800d01d200bc09181eb0a5a0dc407180a51e5607fc0f985951efe3ed42bc81fd1f7e0b0c4b28fb306ca3d4c0da4fbf87aa0034005800f1f7b0bc46414fb580ce026a7d9c88f015622521b8c123014a07fc0f9857b0aea15bc2aa852d03d600bc01880eb03fa0034005800f06e224047d98875106a2224442888306c23ed27d9c123014a3cac0848fb29203195c32d89009f6b14cc0da84e70d311dc634287709f67003c005800d01c602940918f2b03fe07cc2ca8fb30ade3ed27ddc253054522e645f88bb084622e21b8c123014a07fc0f9857b0aea15bc2ca858f0aaa07f47dd8875106a2234442888306c206d432b85330d9e1b4425586870cfa22043ae87671efa1464318862b10f2222c1b885ff8bfe19127ddc0a503fe07cc2b785951e56038c7d981091f693ee632b8fb7918622dc4b088d49f6b068c0338f8d19060b2414383d49f6707fc0c98fb105920db41ea4fb181363e32296c1ff02460294016852d077207cc2c881629f5f18845b2c67f0f191b160db86998b1a1b443d187668a5b07fc0b044ab8a5a12aa135c699036907ae0918033005e00c407480eb03fa0294006800f02d6073c13581eb07720f041e58f2b16ca20cc4288333065a0cec42b885910d6196c4b081750d8a19ac35a812d038e14ae29585470a9a219c43184ab8aae12aa7d6c3d7013d25861c089609f0f08bc1514b658796048c0168b649b0f196c2c2c2eb0b0a1c320f5c26b039e05ac017802d1f0e07ac41982011b0e0edc0e38fab8a9a3ea62a883e09f4f08042a88099039112ae271848d0b1a12ac3abc7670f461d5a3b6c6830eda16327d2c39510b60dfc1cd83a310b221bc7d1c65712c1361e0e7802f005a003c00580eb01d200c40b5826b1f0e07ac419820110a2361c1ba81c70a9a15442a98f8b10be21b442983670e113e761f9802a8e0b1984331886d10d614dc1b385f109d212b413f87590f1e1c127c5cf8b01320f826c3c02d001e002c00681fd01d603a4018802f006605ac0e7826b1f0e07ac42e88511066215c7ce8fa506aa0de41be885310da1c2442f83d710c617ec10f8fa31b0d3e9610081c707aa15442a982c910be21b442983630e113e8e2db860c8e8f138427c84f510d6218c19185f50a6e1b1a384c53b04fe10d4384876f0e8d3e861da8f670e331c647cfc7af0f593e76006800f0caa197c330866310de21b443583630be60c8c175870d0cfa1c6c1da8385071605d409586c51f371e5c35a4f998caa197c330866310de21b4435838f1f2f0d8c19189638be6258a0f5c02d005e05ac1358f87024602940ff81eb03da0e841db858f0af2071c4b248dd914202ac46e4f959ce21444736496186ae0c6c1da896105d13e4e45880ab11e13d4644e80ab118d3d3e129840d1e9d2bde44d80ab1175259641c80ab1085258e17583b512c31c343d1871a8d8f196c25687570b0b19f417dc78b0c3d09ae0e7816b024600bc01880e903fa0294006800b001e09ac18c83b907823cac17d885106660cb442b885916fe0d4c4af42fb87820ee419c896106a62592135c2fb039e048c0178031001a002c007802d12c63e1c428826b1f250eb60bd83098e9e09ee3c386c684d700b4017812312c6073c019800f001600340fe80eb006209ac7c3885d10a20bec0748f9506fe0edc1dd8f5104f6099c57b82f70b6e17b4184886b10b20c7c1d6858510c61814436427b81c607f40e7812312c63e1c428885d034e0854051885307ae0d944318539037a1b4436a867d0d021df4383827b0692216c1cc839510de0c0432b82990b6a17a44344f51801e002c00681fd01d200bc0188851006621741df83b706fe215c1b085b710d60c8c2c28f5105d621b42f685f50c8a152c43143ad89d214e425687570eb219f433f878b0da6188c1d681bc9f2b00b40178963006221440d380e3001a003c7cb8f991f360dac7ca4f9990a20bc47cc4f97805e00cc42e803110a200340078f97081a35fc6c08d7d0a2a11341a48f609f2b3e546be4f9b95ea2be41ea82c91eb93e5e10f82c9050a3e5a7ccc16b06a63e5c42d824d0692362a7cbc16b16060d4c7cac34910b509ae17d81cf02d6048c019802f00620294006800b001e00b41358f9507723cac7cb88511906093c6424f978796048c5b24f9584d60bec0e78123005e00c4006800b001e00b44b18f7710a23e4e64182531909058609181609f2316dc4354f8f90da17cc4354f8d843e320a7c5c2c906e6) (ReplayFast.packedGroup 6 0x223443c86cf0c621a1c3d6864c834307b40f58033005e03a40fe80a5001a002c00783a1044a068442e80a703ae22843728a8f0e320edc300470f854608b47db46e582120b0c033800903360e547c341a1844a07b405281a1077a0efc372866b06a2067a372c00b001a07b411281a10dca0e840918033005e00b417483a3072a0e6c0cf828519163f0c017800d00160efc1de8417081a16ac64485690a3e113446e8c8c8dfb1ca41f646e580ce0d44369c109033506d62b585aa834306d411283a103da048c019802f01c60034005800f005a06841268fb5151e2a2c17486d305860f52369c1b5001e002c00680e3044a09347da8fbc8d6b13d425d42e985d20e9a126c2c90d6906860da822503da00c407180a5001a002c00781a1079e0f441648fb5190609343358c85033e0cfc64382931e99068635a8fb5151e2a2c1ea836b0cd6067e0d08007033d1ad610a837306e119de2ca859707a9180e2b58479077e0ef42a1889c836b089408481b486ff10ac139800d067e0db45818b0b16122c341ea42e9815602a418041b5874208940f681eb005e03a40fe800d0016003c0da82e9051a0e540cf819b09fe019c7c68c87191609cc13686ff0cee1cfc301842885d30efc1de80a505d2019c5468b7f06a219ac0cf42e9814a06740cd839906fe11e4174437f96fe195c7c941b5874208940f681eb024600bc07481fd01c60294006800b001e00b40da828d05860dfc0338a8f151a3e345458c870546322c13983d5045a0db4136819f0dfe13fc33b873f085202a442c885b12c2215a1bfc2c303363ec41b68f4f06e106d6052837f00ce2a3c7c68a8b05920f541b6819f036a19ae2b588e5050b15042a183e0836b2a3c54583d506aa07f44b28af7036a1b4c33f870f05090dfe071819b1f620db4164837105122a3c54583d486e32be457a83d4866f11fc174cfbf0ad61172142cafb05d108961d081ed03d600cc01780e903fa038c006800b001e0dfc003822510ba029c45083710586001c19b82850a5b0e8c1ca839b1f7108961bf800703d6038c006800b001e08941b8cd6906e232021d3c861014e2292112c52d077e0ef41bf8007074207b40f58033005e00c407480e3014a0034005800f066e09cc6b48c8115e202746b6842b087a35c435a8b7f0882239421285770e720e9c129866b05f235ac372829304491ad601780e903fa0034007828d04da1bfc33b873f084a180e0548fa510ad0a165778d6915e60a14640437f874207b40f58033005e03a40fe800d0016003c296837f076e0efc301885d014e2284300c3a3072a0e6c3008fb88c0707ac006800b1902038c301800f1ad208547ae46038c0611e4052840d08bd0e9e220800d074e0cfc206826f1ade1c0479e83ea8c0700b40f5800d001e35a40058c81043e048c052860307c202447a74603801e002c00680e9005e0e84296860303d635a46b6821f04e62bc401984f507ae35c45bf828d072a0e6c13686f90df619ac33786b50e521d3c7a888b908121bf46b748b983d6003457883bf077a00bc07481fd001e16ac7a984bd0ad204b409888b90152258446b4f518736128c00681eb03da00bc07481fd001e150425988b91ae63e94054848f194704a44634b7f86fe07f44b28af706c206d4368867d0e360ed457dc3231f89180e1d1839f0732180a38cc2c3055114b61d081ed03d600cc017803101c60034005800f005a14b438c844115de35a45798c811efe028c6b6842b1ae2109439c866b0dca0bc41ea824d1ad62406149822691cb11e444ecfc10b55222e42c80a711391c662968123014a2bbc6b48af31efe35b444582c3049a35ac149871891170f547dd836b1115237626288e891173ecc57d82690e330c0405488a48a5b2bbc6b48af31902087c1648285850a0f521d0c123005a3dda1b8c21501350cde04d821f194507b60f58123005e00c407480eb03fa0294006800b001e07fc29681ed06320ee479581f30aaa15bc2ba85790af60dc40c0817d02fe0e84446888510f2195c1c28631066e0cac43a83570e2719342ffc71907690cde446865710ee258443a83370c350e861e483b9014a0ccc196833b12020e847c38008874307f457b8f5112c22bea1b8c123014a07fc1dc81f30af615d42b7858f0aaa0f341e081fd06e220d444688851106195c29984ab036e220436786d10d0e19f43ae87670b1a3df42738519111218ac2ff888a86e3048c05281ff077207cc2bd8575065a0cec30d41ed8a5a07fc0918033005e00c4052802d06e20e741d0871311ba21ec43980ab10fe15e40f6817d02fe3efc0048237005523763898371073a0e5c0ff8123014a23742bc81ed02fa0b7a3bdc7ad0d0e1dec2f448df9f7e117246ec02f0a5a0dc41d0839d074a00cc46e88c38b6e185a389c371074a0e841ce8397077e0dfc29681ff03d600cc017803101d207f4006800b118621ec41a888d10f221dc439865706b602ac0da887f0d9e1b442bc84790d0e19f4389871b076a0c7c444834d09f218c431685ab110a151444548c386e20e941ce8397077e0edc1bf852d03d600cc01780e903fa0294006800b16fe180446185791f91230e1d283a1073a0e5c1bf8fc68c0320fc47288d51186195c1ad81b50d9e1b44343867d0e261c6c1da831f11c20d34318862d11be238c30085450c893f0e2788fc29f93))) (q (q (ReplayFast.packedGroup 6 0x72c2b88067110604a443b839b07aa0b047d64217824621d410b86550cc2198c3198f971111085e43d84790c02085c174859108c10ba64408479036a0ba444284ab1105085e43d84f5042d0ba623c82010ae23ea42d5421790f611e410081230a9a16ac2b88883025221dc1cd82e907aa0b0410b854d040235a41eb81cb05d7019c04f42e990f60d541bc837d10e218cc38483d710f909360d081ed03d600cc01780e903fa038c052800d0016003c016816105d2217405381d711420bac126831a871708040e3424d877e2a3c579824d00ce10fc04f431b86ea0b0c10083d5072a0e6c18d437f88ee0f7218dc3df06ea08042a681c705fb042416f42eb8586080445b852d05d60f5432a86610cc6238c7cb88e085d714b4161836f06fa238c32c870e85d300b4007800b001a03ac074802f006607b40d08161040207ac09182eb06ea0bf41bf85910b32168c27884f909ea0ba416183d507460e6c30d42e9814e048c0fe80a505d222a445688a70252196c44584ab115614ac18d437f815207640fe80e3014a0dfc1c586550cc2198c2718603060223b447788e709d21382301c3370cc61cfa271c3bf151e2bcc12680671f590e2e161837504020f541d1839b11850dfe0ec80a7024607f405282e9060222a4094888b06fe229c271838b0caa198433188af115a13862f885370b1a1d5c256438b88f206d445584ab0cb616dc45642fd814a0bf419b838b10c20c042db873f05860dd410083d50746186a1c5c33710b2138432a865f0cca21bc4348563071617643bd8f6689c30cdc161837504020f541d188c285fb07f405282e905fa16442cc84f109f213d4432886b10c6196c25584e110cd0c6e18d818b036d1386270852b86ea08040c381c689c311e40db818b11bd0bf623c830110ca0bf42db886b0cb60dfc43184ab10ce06d41df87051f16214a1bfc375040215340e381cb00ce0b5418dcfbf001208c401542fd860216dc39f83010a5506d610081b485d700b4007800d01d603a4017803303da06840b081fd014a0bf40eb81d901521adc38684e10b4613c427c84f50d8a1c4c19b82c304020bac46588f711e60c6c32d85f512c2361c46c835506fd0bae16182010252233c464865b06460bac2fa84ab07aa1b1c46685350c062312389c8e9066e328a386c2c30e321c4c23c85b706020cdc100870d119623dc32d896111b20dbc1ca873f07a91c3609488cf05d61c3439fc65f0c351c3610083d507460e5446988c10bfe23340dac54703690bae191865b06aa0df41da88d10e3617cc33e870d05d51c4e1618201066e231c18d873f0b6e23b432d896111ae0dbc1ea86610e2623ba39fc3a3072a23c47d188d68e3322ec18086c5917a04a4459833787360cda35bc0a70402048c05282e911361adc2c885990b46239235bc479014e07640eb81fd014a16dc456865b06460c04454812911161b1435b8661115e1c4e1b189628d6f080435b85aa8d8b151c2a688ab0956229a35bc4e70646196c2b58577115622c42ff889f0a720b24447835f076a3ebc38e45ff8646196c362430188f215c41f8845c85fb00b4007800d01d603a4017803303da06840b081fd014a215c17e828d05863e9419b88591f22068410081ed005e03a40fe800d001e196c19189610602216c05b836f0d360f5433786610d6e21b409683630be6139c6c34337858608b415143018646196c100896110b60dbc1ea865f0cc21994437886d10d20e2c1b185d90bfe3da217ec8570402048c0fe80a505d20c0417e84e10b3213c427c84f50e8e2194435886310da196c19185f509560df43638867038e14d40c3818b066e217a17ec8571f3211e4100826b10ca1c4c2db886b0cb60bf2389c26b0a5721942db886b0cb614ac372c479040216ac2bb861a8da73e9c42f42fd85fa14ac2d542fd8646196c2aa856b0aee219c437838f05fa14e442d86c586ae18c4389453984020dbc1c983d485fb0e3c191865b05920b3c429886906be176c7d0426b88f208042b88fab0b5505861008160836f127429141a183da07ac019802f006203a40fe800d0016068418c81b705fa21ec4b3891f066a0cf40eb899f04d626aa17ec31906660ce419d88b710ba20fc17e88e0836f06841e483b903da00bc01880a5005a06dc29c8851014e0aa443946018cb6197444485b1110d14e61e583a1824625d20dbc1a107920ee418c81ed03d600bc07480a5001a002c0078333065a0ce419d81b7074214e4641824f054514e607180671ee50e860fe888b0742029c1c3883310ae09ac43543a190aa20e444d88ad05fb075c135c3610cb609aa112c0ab015221520dbc339065a0ccc1e483b9063207f40528d69049e35ac6b682a30526222c41c889b05fa0d847c141a183da07ac0918033005e00c407581fd001a002c01681a1036e21ec4b3891f1f02076427084f709fa269c4d585390cb61b120dbc1a103da07ac091802f006207f407180a5001a002c007802d1f0a214441a80a703ae0764054887310fe06dc1128a8f19062a2c10e821b0cd60dcc160819f06ff0e541ea4225801e002c006802d02463e14428883510fe06dc23c8067013a08941de83bf072a0e6c0cf88770ad6150c09485ab09e2220a112cfb50582019c04e837f0da506de5778d6915e62bc410e821b0cd60b041b9888507aa14cc1d18395036e) (ReplayFast.packedGroup 6 0x169c1e983d107ee00741fa8a3d01fe28a441780390152298a09bc3a10ef6182432f8663026e04d430d46098ef6048c03686650cbe198c33083d30012019403386e50062256c4cc877d10321e541aa813d148a1584412816d144e0b4c304485985322e5a412c6610cbe199452783690a7e07e41e383bf03761b3c34386d903b60e0c1a98a268f2b198432f8665149e0da429f81f90b3a16541c4882503761b3c34386d903b615743ca48258cbe19942ce85950f59206632f866507a600c44cc859d0b2a2d5c3d6c16f0f2b1494524477d8cbe19943308a4f0cc629342d1859d0b2a17b42f88a4109761df429284a08efb197c33283d3006226642d38595092a1354524845d02de28f45638b4b089a2d1a372c59d07a60f1c372477b87a60f342d181648ecb07e40b7855d0d331a640dd47578f261d463b786c08e8f2e2c5d18295179906f61b481bc8e7f199432f846f08ce28f227cc5f309f11c6633186610c0d1c4e38687648e1f1b640ee470d8f5e1b62382c25104391c0e2c6862316ca1da237dc9ed0bba28fa37bc6650cc61702376c41f07b90ae6332866304ba16ea13fc2b906ce09fc2f58f5f0e051b9603381c68dc70ed438e867f0f1a188a17dc65505f51b4e2d383d307a2015c08046898cca198c12985ba8cdf1b4c34486610cca175c331866f042a16ea369c6890cc2197c3318a33146a27cc36385f30cde08741298bdf1772197c1e883bf054a2e6414a89dc8cdf1984332866f0bad1b1e33186610c111b1636887a30d791a26331865f1466198451a86c50be61a244f946c58cc219942eb806d0cbe28c432a85a70b2a0f441df86c5129a024c41281fd057e11d42f587850d061a9c07780a5055211844ee80ab14591b1632f8661146a19542ce8595078e0efc0fc853f06d2190c3d486830dae06ec0b583530a4a28540b88a2e8d6f1a043c046898cc219942eb8289079a0f1c342c5ed05ed19be1e883c7051518ce33286630b7601642dc460388063bfa300c6850ded17fe2d183d3079a05941d085e7820a00222c1c21505ed024604880088aef0afc23a80f28a5b0afc23a85ea89f30d8c32144e186d214fc255c6230c861e2c1afc7a30f410d561af83550cc213842f6865f0cca10fc2eb84ab13fd0d7e1af83558cbe198c5068661141e17bc27c83550a573c4458a44f9840e197c3328a0b0cc2283c32a806d051226ec15c836704fe1c0c383867d0d021df43d386430b0617aa1aac4f90cbe198c3328a0b0cc2283c32a859d07a60f1c0e589390a7e0da432187a10cfa1df41aa86071dfe0f5c2eb89ff042a11bc4d182bd857a17aa1aac65f078e16741e9835489f3197c3318a0d0cc2283c2ce83d3078e27bc30485f309f22c541aacab703960d5449c810903522d5a27cc6650cc21384271c289087e175a270c3cd078e0efc17b82db05b204241a944ab8cbe1994505846f0cc2283c29d806d0cc6283432a859d07a60f1c2708939012602340e38819021207f415f82df001206340c083a1141225e4469855d09da16343b586810d4a1e0407785e7014a12aa270c53b0caa0da432187a70d021d1421a435f8cbe198c5068661141e19941e883c70516175c2dc83d70c0e280c2f8835e8957197c3328a0b0b4e16541e883bf055211844e985dd14010d5632f83c70b3a0f4c0e58939156e2c540d48b5706aa2c5432f83c70b3a0f4c0e5893906be2adc5dc80110b4e0f44000866d0cde0b7c37d833f04de09cc039821b1032012408043a18b460f4c1e68165003205a21aac65f0b3a0f4c1e381cb12720d54004435f97722adc32f83d1078e0e845bd4355956e197c2d383d307a20f1c1af806901fa0d5411d881904a201cc14589ba87430a2c13b89ba86bf2e6432f83d1077e01a45dc8ae705460a4c4e9435595ce197c2d383d307a22a0c07f80e510310cee5e7844b17c90c6603481a48603124c174c0010ea21ddc338426b9de21d3a126c14f0002010c0f58666842f01040f6c6e303d71e5434441d78dda3cf41f641b7821606d603480088343143c2484189872e064c0f8416185920854133412982520d741ac892a8253248c1b3894281d7196c27385570b1900c61df859503e100be019802f006203a407581fd014a0034007802d03da06841008161079a06dc0f5885110f6029c0eb81d9015221cc43f860102520ba42c8859911c904a623c83cd0402048c2a684f50b5606d42bb8571110a2234441812910ee0cc4195888910ea17fc43c8355030a06220f5c0a5042e07aa0c4c54d049906160c48185001109361e0838a842f0f241dc82a883d70cb40db80a5044a222c1d381eb014e04a44508301115107ae0db8225074e0cb4445833b06660f341e0831903fa217442b886b0cb625844af81eb10c613a42fa8d8706be214c10b84f110ca12ac36388670a6a0634369421788f209ac0da88650956219a0f5c225074e0cb419d83cd0a9a13d413586e4836f08040918339065e07ac0db89a1025226a4279816283d70ce41008123135906de10083a082c306840f681eb006600bc01880e901d607f407180a5001a002c007802d049a0584428887b014e075c054887310fe085c0db8a8f15f20c6e144821a836f048c300831b11020ba42c8859909e2220c09484ab10ee221429581b7031600241aac2331f390c6e1ba84790402153427a85ab038e)) (q (ReplayFast.packedGroup 6 0x10d217dc6650cbe039c33e87a10cc2293c1b4853f0caa190a075c65f0cca0f4c1e685a302d223fc08889f90b4e0f440288101105e28a437b80eb042a01cc4e7413b8cbe19943d08661149e0da429f8663149a19542f8864281d7197c33285a707a20f4c0288101105e168c1e68a5f007205a447f40e98cbe19942d383d107a60144080882f01ce19f43a186d10cc2293c1b4853f03f216742ca83d70cde01d423881bb086205ac55d852507ed039e330865f0cca293c1b481f900a2198c52685a707a60f4435e878b01ce27e407488ff09da0ca40ad8159005a044c0808a41105e00dc01c89af145203ac1038215139e01cc15b83d70cde11c438440eb8caa0f341e3831e81d3168c1e983cd02ca014432f86630cca169c1e983d101d220bc080805300aa1702074c65f0cc6199452680e9148a039c4fc82fb02760c9c07589ae8277197c33280e713f203a4522871b03f2198432f8665149e0da432a82fb076a1d9c075813a863f0c7c17b413b87420f4c1e685a302d2038c02f813b0bfd0c7e2f6861e8277197c3318665149a139c3308a4f0a7e07e432a85a70b2a04ec4cc8561071a16344f5846b147a033c207845c8277199432f859507a604e41aa8381070e289c4f580cb031103ae1e983cd0b4605a401683a10cbe198c3328a4d09ce1d9c3508661149e14fc0fc865500b228a4239858d01d603c42b08a49014a26640998031032a0022074c65f0cca1c6c3308a4f06d207e43318a4d0caa04ec09e899906aa0c7c1c483b50cbe199407389f90cc6168c1e983cd02d203a417d882f00a6170217dc0510cca197c15d82b7135e3e244e740e98cca197c02a8059105e0aec4d740e78e361b6c35e86610cbe1994527836903f201443318a4d0caa169c1e983d10646161447f82fb0afa139c2758a4514521dec09d813d13320d541c483b503be029407e882f01d2199432f85a3079a0ea415d80e7135e077c02c899902763e02074c65f0cca198c52682fb09d628a42738a450afa1af42c288ff06461c6c36d8661149e0da40fc80510caa2a4c09d813d13320d541c483b503be0aec07489af00b2297a17dc65f0cca198c52683230cc2293c2f982fa8cff19543114585864607e4276811102b1014602886630cbe0c4430b452b8f061bca1fac6630cbe185a1b3c6630cc212d4303422f820604de033800881db1e3c35f40d58b2a0f4c1df8105021207ba069c71d0769014606980510bce1994330865f07a60f441df806500ce03b4151803113d62664053882f011602242eb40d38cbe199409b88ff01a603540768051001219845278663149a16741e983c7045e27e42f98367162a044408481c712b50d9e09b80d30cbe199447f80d501da014400486c7045f199432f859507a60efc16a810906aa07bc092899881db198432f8665149e16742ca83c7077e019403383530a4a2ba4513862f1491035606980510cbe199409b88ff0b2a0f4c1df80a503e6266409281cf06aa03b400480671686035459e40ed8cca197c2ce83d3078e0b5408489f9038e2bcc088895a81ab199432f83d1077e029414982a313d5034e06983bf07a20a92069cb1f0cbe199459289ea80a3197c332805101a2007c01080c113d6034c5928b1e81a7197c3328051026e23fc06880bf1332030c51e8565018227ac1c680a50cc6293419484ed03f601b43308a4f0caa16741e983c7024a0d5431087890f161a1c33e86d90da207740b581c712b614fc0b681bd144e044416989f881a3198c33285a707a60f4407f804b00921702028c6650cc614ac06880510b71034677f852b045e197c332882f0cc6293409b88ff065213b40fd8661149e19542ce83d3079a0f1c1fa80a50042034c51e846b01da27ac06889990aca03541d482b7139e05844fc85f30222188c4ad8789038e1a1c0b5870e81ab197c3318665149a04dc47f832909da07ec036865501a903b632f86630cca293409b88ff065213b40fd806d0caa0acc06ac58501dd034e1fa8021014a14ac32f8665026e23fc417822f0cc6293419484ed03f601b43308a4f0caa034c06a899913d60e34159836701de03b42bf8471029e19bc0ef83d70db2290434385f10f12188a1b3c65f0cc61994526832909da07ec3308a4f0caa0f3435186a50cfe1a043c6871f0c460ed42f9836713f205844e743f58cbe199409b88ff105e0fd42d3859508ba14ac32f8665105e28f430489eb01562b9456b868388962b72304c3d1077e3e1a1fac0050006199432f86630b2a0f4c1df8027004607cc4cc83f50b7229147df8127147a02a456145859f5e1a8a295c6650cc616ea117c65f0cca20bc295822f08d611cc51e8a29000600147df85a70b2a116a295c65f0cc61994526813711fe0ca427681fb0caa0adc4e7858502ba1b0434187930c4108be32f8665105e000c3318a4d026e23fc19484ed00da198452783d1079a18240168039006e28a44d7822f04ce161404f852b0be20f5c5204585805a0f341e8865f0cca00dc4d7822f04ce081c3318a4d065213b43308a4f0caa1b940b089f90be61612117c6650cbe16541e983bf004200941178abf03e627ac05389988dcb198432f8665149e16741e983cd078e0da41b1835d12b627e451381c702c20604010822f13322afc05389ea8c1307ec0ae80f30d7e1e3c35143f78a2a29221fac6650cbe) (ReplayFast.packedGroup 6 0x34623182ab01a1030e0618efe81a3198432f8a3f00a227b42ee81d88187169c2ca80c30cbe1984074883107a20efc51f80d10366009415581d98cc2197c51f89ed01562b920d9c6610cbe28fc06880e910620f4c2ca83bf03e6266c0548ae482c31e140adc76f0d4d03a61e985a707a23c5a068c6610cbe014433183d1077e17744f682ab0466185a060c6610cbe198c52880510caa17b407483a1120607ec19484ed0c461e343c786a30efe056c03680c101a220c415f84750bd203cc01c8037145626c40b08a3f0c1207620b0c5a70b2a030e1f984628183056c03686610cbe198c52885ed01d20e8448183290caa13b4311878d0f1e1dfc35181fb00a2029407788310182030c4f68a3f056a11a42ee85e881df0afc23a80ee82b7198432f866314a217b407483a112060ca432a84ed0c461e343c786a303f601441e9859d079a0f1c0e5895d06ce20c415f847507ee056c052802101de03c40398075007200dc4e88a35145626c40b083d70c19056e028865f0cc203a41b38831057e19543318a510bda0e84481832909da188c3c6878f0efe11d42f485a70b2a0f441df815b0366009c012846305561bea0ecc5dd13d906ce0d980e5157e053c56141b3951e053c549415b8cbe1984074836710620fdc0288475078e16741e981cb12ba198c52885ed0742240c194865509da188c3c9876f0d821e343c7876903f616541df8a6314be299c0ad81b3024616340f981d913350fde02882bf0caa198432f866314a217b407483a112060ca427686230f1a1e3c23a86a303f60f4c2d3859507a20efc016801d0036006400b80f103e6118c155899b147e02b44f6436787a6169c1e88101002e03f2074c5ed0cc2197c3318a510cca195477f836701d2240c19484ed0c461e343c7877f07ee1b4c2dd43f780a2198432f86550a5a20c2074c63301d10d9e07486610cbe0d9c319890286cf01b4074802d0bda198432f866314a2014432a81fb065213b4311878d0f1e1a8c1b3857710610d9e33180e91dfe199402b85ba81d3198432f866314a20f4c1e685a302d2240c27683290bda195431187930ede1b040fd84eb0246056c77f878d0f1e1da43c587a30e86169c2ce83d1078e0d9c1fb83d7146a10c40e5810112ba20c42c2803713f626c47c480e88863014423786610cbe19541e9859d0b2a0f1c036822f038e257429e858d0862148c52585070a162d3a1fbc6610cbe19542f683d3079a168c0b489030cc62944275812307ee16741e38a4307c2044c4ae81c70396023c25544eb870e0d9c2d1859509d3137c273c6630cbe185226ac4d5028912ae0848008886b103c1ee43f783f60ca427681590eae188a1d4c53f06d2190c0dc87a9071b1dbc36b431f863e25644a2817312390e1e33286631e450c7e18f898502de28921c0c17316b50d567ab85ea864f118417d431f82e205b44cb42fb881a0ff209dc34904dd03ae07587e300f6202a075c07500ee24b2073c40d07bd0146332865f0b3a0f4c1e3805101ce072c4ad40e780a2197c33285a707a60f441e683c7077e039c09180eb02023dc441788ff027619bc03a8a5f029e2a3a09dc65f0cc6199452683d1077e0f1c1e680e7024603ac7b888ff0b4e0f4c0288101105e1984527813b05f617c42f98a4113f20f5c51486f70072297c0398583139d0bee32f86630cca29341e883bf078e0f34073812301d63dc447f832909da1984527865509c104ee32f86630cca29341e883bf078e0f34073812301d63dc447f832909da198452783690a7e19542f684aa81d7198432f8665149e198c5268655027623fc276832901d617b427040eb83f2198432f8665149e14fc1b4802d01d6290417d831f037601442d385a30b3a16541e983d109760434193866f07ba01d4207882f01fa012c22d8009147a01a45a58b4708962d4a193c65f0cca00b4075832714810c7e32f8665005a03ac520831f0cde0c9e1eb860314510c7e330865f0cca293c29f802d01d6290409d88ff0cc6293427685a30b3a0c7c2f684bb021a1b5434087450da219f43b381f900a219542d3859507a60f4421583dd081e0c9c03a882f01fa012c22d8009147a1cfc05c858d0aca2662193c5a70b2a10d422d873e863f1b4433e878b0cbe199409d88ff0cc6293427683290cfd0bee07381230cca197c2ce859507a60efc17d40eb81ce048c32f86650b3a16541e983bf01d60bee0b581ef0f5a2662075c65f0cc619945268661149e039c09183690a7e168c1e983cd01d613a40fc83290226057436281b88277039c091877a81d7059447f40e98cca19842eb40e78cc2197c3328a4f06d214fc3318a4d0caa0f341e380e70cfa1e8407484f90c861a144fc40e981ce19f43d087430cc2197c3328a4f06d214fc0288663149a19542d385a30b3a16541e983d101d203ac32185ed0be2290409d866f0976103c22d8a3d0e7e10bc21a842300ea2924417852501fa012c0db41bd821a002209dc6650cbe19845278663149a0da4073867d0f4214fc32a86430be229041eb80eb81d2099437b40e981ce19f436886610cbe1994527853f03f201443318a4d0b4e0f4c1e88101105e0bec2f989f901d606f403989cf042a1bdc32f866501ce19f409d80e9148103ae332865f027629042d383d107a60144080882f0e861984527853f01d60f5c337807508e2)))) (q (q (ReplayFast.packedGroup 6 0x128c1f687599e5a123a3abc14f001a04c47a585648e8b19a43a084248e870034334443d887a0f8239fc00d0ce9020607280808e6b14441fe83ff088212f4399c4290f321972394c5111e5e1972392c0e5001619b434980808e4709cc10f46bd80d21af2390c4250e3f100c21583dc8bcf179c24b471d881e007402e465d8a22124a32bc44d07dd138632c84e0875314cc3b243a783f20ea213fc65904fd089611283a688df041423741d78cb2075a310c65b0c4106ee0fc81ba837307e40dc464d8cae1932327c6570c9d187e32d861e8c7b196431e40f383fa03ca2f5c65d0bd505760fd815c82b307ec0ac463f8cb218fa321c6590c8518ee32c863a8c83196432047158e4a1c5238dc76f0ec11c5e3b787348dbf1dbc36f46698e2e19a2366c7170d991aee38b86ba8d2f1c5c34b468f8e2e1a3a365c7630d951a563b186948d1b1d8c34645af8f0616ba389c7830e891c2e3c1870a8e0f1e0c38347118f1e1d6a387c78f0eb11c263c787328e031e3c38846fd8f461d7a37dc7a30e851bde3d7875c8d931ddc36446b18eee1ac2349c7870d251a2e3cb868a8b5f1dcc2d7458d8ed61632379c7690b1919e63b3858c876b1c841da46678e3e0ed2000c667000119a633c8000892f19a400041db83ee076a0eec1f703b9077e0fb81de87e719841f943f5840a125a1b1c20507e9034610180d081d30d8c07440ef83fa03ba296c65d0a5906260ff81888203081408040ff840a03fa07ec20501f9071610081c4838708040e141c9840207220f9c1ff03e507be0ff81ee82d3080c0b441638406058a0b2c20302c907c60ff81f08ca7197c32946458cc21912231c20508c5071e10181c68de30de47d346e58f1e1bc236cc3b50b1a1dc439146d7876a1c9439146d580ca03d404f43198206078418c46d1884e1244363c42b09460f82362c0f501b11b0621484658f32124a22fc29d053239da156c4650b26117a153c2a707760ab235fc40307d91af60818efa8d0711d42c6876b0f061e0429646718d021a0a2b2c67100010f4e1e980c10cc2197c2b244eb818213aa354c0e501651a9e28984908d4b0be425e85768d3f1d8c34f46a38a26124a336c66d00011a06342868117991a863508293053a2eca350c85917091a6e1f786879de61be2342c45108a62f12340c44d17ad19fe08585208cfb143c337cf1b0851195628a84288bff007c2ff46338cea1baa311c00104e23bc43364609898a17c2301c72f07dd17fe08181e1029917d638086370e2e1e722f8c3ef0bd3000439487970cd1179e3cb86fc8b83198432f89e513c61616316862b1e85160e3cb87748aef3cfc11540c18c6218bc060456587a628e43168a3689d7014432f8a3b0c5a28e21e9c6610cbe285c50d862b14310e064db85d9136900c61e880a5077e0aa42ce8595078e0d4c29283810062275450b82990a1500c62ce85950a4a0f4c052803108a2142c4be80ad13ad0e062ce85950a4a0f4c05280310cc2197c283829908a213ac4f289e313be18b41c0456185f208aa29bc9bd0c5a272a291cf5504dd01462ef85dd00a1142e5a9851517c9141e5a9834917c913e64078823015a1fc2275c6650cbe26344c585db12ed139e0e780b70957000478c869a857b197415e41cb8b4a16641ba81ca892f0b2c07e446f86160b7c1cb814288c7122416880fe886311fc2a185aa87ef19742f443f5890e03f21f9c6050a961912155c201039508ce0a6814700320cd40b441d9821a12820ebc3690c81071e09e832f01a1059e278857108f216aa078c58d0e26077a074c6590a6e17ec32140d189e60592061c0190bcd030606180a50cc2197c02886650cc619541e985a70b4616741e883cd078e03440328069039225740fc80e9020220c415f84750a5a1e143b786a701e203bc03a8a35018205a44818039022628ac1eb8a4281d3107c2dc40c1818603440328a8f01822c54330865f0b3a01a41e383d3039225743318a510b4e168c1e883cd020205a45338831120600dc01c807500e626c45158a3513a20f5c7c480e881a30344004865f0cc20f4c1e680c3003e168c00b8167120600841c386650cc60fd417c85bb0b72139c11f8403097a071c0eb81b3163e053c53741d79656053c53b41c795fa2c1c0d9c1d7045103460d980c10cc2197c3318a5107a6168c1e68eff162a107c0b4890301a2290c2fa89fb05aa041406a8a0f15da04944cd41b3800a198432f83d30b4616741e683c71dfe107c0b4890301a2290c089895d038e072a068c0c10b46167425d849709cd030e1c386610cbe0f4c2d385a307a20f340ec80ff1062030c0b48903036608cc34480d083672a3c53380e5157d030e330865f018601b42d383d107a6076407f88310cc6294402885a3079a05a448183f314560fdc01b89b1055606ca1fbc1d90cbe19842d383d107a603fc41880c30b4601443318a5100da0f340b4890307e628ac3328a67055616ea1f9c4ed08ea0afc0fe803901e6101c35487250e6d030e06181c683672afc58381b31625071e1e9859d078e071c1d0c06709550d9e085813685570304330865f079a0f1c4ae81130222290c4fd83d705ee085405142338182198432f83d30b3a0f341e381cb05ee257408889fa83b3107c77f41b38cc2197c2d3859508a6118c51f40d18b4e16541e883bf01a103a64fd85f51485) (q (ReplayFast.packedGroup 6 0x15c41ef84ef0b5522c62b488b08f1b143c3c648c38aa20aaa460c54d0555098e131821c8d9b1b343a048bd89ba052245dc2530435124e2878492917311dc23048b7814e00f2459c01b04b208d2021c14f00851b0628786c0916313c4218487588a210a23c1c32d0f0521961ce81410aea07ca402c4291eca02da3c1c2c906da0f523bdc2050406006c3bd45a783fe080c2d3477b84a2016a3b7c4c51e611d1e10281ff040623a43e480a910c91aee35d8730845f0064117471985ea0b62373c10709ae12722f9c13902c90c8e19185f30c3d036e06f80db0aea05041ce806903dd13f627e833d02d11b4e369807500f62012369c92500ee1f6a30dc4fd09e6186a0a5c4fd02c9051e0a3800502951a8621f83dc8d33028404e82cb01fd096e12d8307047500c601888748d1f00c43b741c180620702218c0310861059e01881668cd700c43354539806214e22d5c0310b550f5601883d48b8317044ca468982de250a343c9d913b618ac4eb46858f2e3d2c0954681897a124a338c94b131205b45094665920e25cc0b8896c8cc702a405383868cc303d402e465f869209c22fac40307d51706511816d12ad16ee28a83491e85169e18781428b471444248459d805208ea2cac0250471142e00b81b68a0f006c00444eb8f0602da274c62b1309138e20183d3889a3dea1e8c02907fd0f1e0fc836500f61a621dfc251043500c6331865f0cca16ec01883d1077e0a941168616870f1dec2124381839e02da19dc5f504e10ae600e83fe84630d7c33c41618a5a058407740519e1e1bfa018c387006101064eb862d13cd00c601886630cca16ec2dc8051083e01045598a8100162e5c11f865f01820be430b40d58a1e1192060c633045101460208bcd00622e5c0288ae50cc619942dd85a70b2a116c78a84e280a31a04342403180822f5c5d986630cca16ec2dc85a70b2a116c2ce83d1078e0efc3448b7900621a04572802100a22acc369828b04ee036c034850b0a0e14941a989bc80a30104018868115ca169c2ca845b01a900c6020868916f20ae45eb86630cca16ec2dc85a70b2a116c1e883c700a20a2c21f83e101aa03fc06083d300610306331865f0461014633286610bae0f5c38c85ad17bd010633286630b72100c2d3859508b619841e883c70ce213a402086890516175c1c0842b00a2112c7bd405197462db413b8aa68083199433185b909d2107c33885bb047e100c2d3859508b60144060833b00820a541f58a7515461cc41e6c00b0cd101061e883cd078e0efc28b8a9d14de002c1f587270e5607ac778873b00821094214807709fe09bc2758b9c8677030433286630b72100c2dd823f0ce213a420f80510b4e165422d83d1079a0f1c1df8f390a2e17045ce40c18cca198c2dc84030b7608fc33884e9083e01442d3859508b6168a028c05108962e8c5c58a77154e002c11386eb0dce1a347858ef1008209b41388077084e030419d46858d423ce22d1cba30e8e17045e744e98cc619942dd85b909d2107c271c6650cc20f441e684e304cd13a633886630cca16ec2d3859508b60f4415c843f07c2035407f84e917462b5c5e7868505321702274c5a70b2a116c331865f089600c41e982318462185a1e9c4e9026d00c62ca83c7077e22741a983d3177e00c457444e98b4616742ca83c7000e02741c58103021613a2338c6630cca16ec11f85b90806169c2ca845b07a20f1c5e28ba911622dc4459828b0ce2014414c829515ba2e4478a80211e2629ec071800f00820fac34787308ce30f1c45883d111660a2c1398ba9178a198c33285b90806169c2ca845b116e2e4406a867107d60386343826c81ab00840328ef501aa038245bc6630cca16ec1e883cd04423ce41338f150ce122ce4588b71175219942d3859508b619842eb838104ee10fc55543818cca197c1c048b19752198c33285bb047e19843448265172229ec14a82270dd61b9c7788f010bae10fc55588af801619d2456c2d3043d229e77882708703229c1c089b8914f0144332865f1386176c4e2489f803608e244ec5410a49226e014823c911f0a9c1548029058608ea446c059067205a2445c4f509de0fe2444c5e907d5221e20185bc910b112c2124883889617c234bc6970e8122060a184f302d121fe7a2826e810706a4041887d8d2619b23afc2730ebd1c8e391826e90f700447a248778aca1b240bb487586e60b041ea4873969e2d341ea474988aa1d241fb4871885610d2437cf4504d921ae19a886989ee059242ec2f5043921665b2861e8d7f1ca432e842b0e9a0f7477986be905f11ec1fe482584a608e240cc2f505b5203e24183f48ef71dec3a0480b821a0b7a3f1c41f07bd1ebe08682dc8e43113439083ea8f5b05cc05b47a3881a0f723d0c4b507c11e7624b868b007d1e5e00685648f2b112c21287391de62cd23c7c40307b11e3621487898f3212423c3c4a30f0107060ce8201038216aa399c5110e651e0e34f86fe8f030ba4247477d80521dc23bdc67b04d9102620483fc8eef0a6413643e788960f9a232c465084d1b7e36f83b48eeb07340704773852608aa3b8c40d07fd1dbe1ef83dd09de15242d5476b8806128c1ef4769867e3d223b3c33f05f20b7a3b2c0110ce91d8e149826c8ec31d4c78586d18a221b423afc23f04351d762268f0308491d6e1ee83e10806) (ReplayFast.packedGroup 6 0x14ec4a986710b66174c10d431d878a167c32280410b2e07fc10083bd063a256c0b8817312360d7429886410f3e3e7c329831f0ab60e14326431d856616b41e2859f0c8a01041e583cf077a1a242f78941063a2df41a085b30b62086c2e983dc86830f142cf8645177a0d042eb827305122c5c137887b15710d065de8be304020f3c1de85cd087e086c55c825317360a9414a8b17035224ba18ec0410b2e07fc10083bd12560bfe329831e85672f9c1e2859f0c8a01042cb820503fe08041de8bdb176e194c28a8349063e24f440d8a2306d214fc32187a70d6e14b450f85c70b8a14dc05180731569077e288830083bb04840e9c6ab000106be0ff82011289044e262873281d70814100880900ea24a2020c1ff0402067c5a081af03fe08040cf8b590b2e0f142cf83bd0ca6044c075864500820774343863103a507765a88597079608140ff83c50b520f3c1de8299052a2b1459d80dd00422d2422d80d70a1e001c7ba887283a71a1c31789ec808307fc100819f16aa07fc100819f16a201044f48997052a0bfc1888b3a808307fc100819f16a2074c14c804083a707fc100819f16a219243258a5703ea080c0e9868712fa236c51182b3052a18e40ef8b3b062227f20e9c1ff0402067c5a8862d13ce09a42ed85370b8e291a0d7c1ff0402067c5ac83c50b3e0f3c1de81d101d619140ee81d30c6206ba0e9c1ff0402067c0e98a4b0ea20f3c1de82a483a707fc1e783bd0c5e074c17f831105490bfe10188fb03fe08040cf82df141204140928b1883bb07fc100819f16b207441e783bd03ba28943a882a483bb07fc100819f16b20f3c1de81dd0eb20a920eec3cf077a06be0d780a5055107462cb83bd0ca506be0ff8201033e2d641e2859f079e0ef41018647022603ac32281af068a18b447c89950ace077436e8701054a08841888a07063a0bfa0d7c1ff0402067c5aa897d127a288c1c885670a7e18e40ee86db1ec606ec0398075137a173450940eb835e044c0ff8201033e03ac40f85c50b8e0fcc4de40eb835e044c0ff8201033e2d641a081ff0402067c075862d079e0ef45a881d10c4a185c1888b3b054a0a542e189e681d717b40ff8201033e295c1e283cf040623ec4ac80eb149614fc1d3864302221ea44fb838d05ea06ec036807305162732075c1ff0402067c10285c90b9628bc05180eb1529074640f862d03fe08040cf8b5103a21a0413485db1392172c52341d183fe08040cf8b49040a109c214842b0bb2291c4a985cb00ea0742340c1ff0402067c1e583c5079e0ef439e87411e4a19ec1368827054a0c44405861d0d0221ca413c27303fe08040cf820513ce24d42e4807303a1207e0ff8201033e289450f8b4916a2176c2ec8f42835f07fc100819f16b220741e583c5079e0ef40d7481d821a205625a849e8eb307fc100819f0ea30f2c1e283cf077a2d2428788730e230c4440543f384e6081410080a3152a01dc039893a82270f140ff8201033e2d6410281130e220f2c1e783bd0ea206be439850f1691044e0ff8201033e2d6410283c504061f843e5881b105a18b441581af07e6044c41341af840608143e582010fc207fc0cf81af10291d4608687af07e6127a388c7110c5e18ac40f4711903a18c441846f384ca086a274c6250b710e263ac83ee83ab114414c838683a7074c317862d132d074e274897c8227044c57741d181462a520d7c11115dd056e01180d682b30d7c32040ef83a211d415f86d9076a06b40d7815b0ea203bc0e7815883a30afc0ea81d303a20ed40ad8751129903ce0ff897d04020e441c4831f0c1e27f2069c325057600dc1da80d302b603ca0aec5ed0c3d03ce0d480f281a700dc15d80d302b9131e3798711098d256e0ff820102e605c4317891a928307fc100898102de2502344c1ff04021a224aac1ff0402080c41e816f10b5253607781a902b125164aa816d1325250e0b6853f132924e60ff82010406219c0b6884683bf049418e86df03bd24b60ff82010c6218b42e0492b83fe080431586898d12260a39ac40d0e690f9e22583df07c2100c2158f7907cd0d3e084834f05b924360fc81fd03ee1f4c02a890c924b09ec0bb4923866a13dc0b4491f8306240e2a381c891ff05042ba81ee91ef026446144b98596040225bc4b7097216aa017c4510852231439c802f1e7602ca402c451053a2012275c4eb04e10eb6351851307590ae620782b8918b114433745438a860f7c23f88c491e7042416e832b05bd1e0e1c9821f0f060872478c4af07bd23be18282ef05b123b620685bc8e1b094c11d46cf840a07fc1e783bd01ba036401082a489ab100c02e41b983fe080c08384d481db06e40ed870d0d9d034e07680d291d30814101823f006e018c52e48e788820362472c68b092d032623e80c891c70ccc195823a81bf0a2410f40dd81ba000c06f431980d2078418c810311c3066c2a382aa882b105400e83fc91bf11342f848dd8656087229ac4710a6a1bca469c57b03e5234600c814c919f043446882df1eda0e5c0f884d1119d2346086839d10ca07c4467c56f0941233611e823b05b60b7c1ca82c306660bcc1ea4283850e0a0c1ea48cb86ee0fca464c35f0ddd231e262848e877f053c08c425184a2006c412821d077e08ec1cd832b0061032616280c901f923162b485ab09e213bc1ef416782ce))) (q (q (ReplayFast.packedGroup 6 0x199e1a486428ccb145421342d5800a094c11d82d5043919860a585be8cb7238c018464b8212389a324c3790385191622884e68c873d14774463d820a357231dc10d1bf918e60868df48c5b04340848d148c3f0dbc0e145f984e616ca273c29909cd116622c84570b5517ce26c8459080117be0848e228bb71bac11445358cea14d22e8c29910dd173e1cd82a28997132c1ff45cd821a36a2248c4a90921172e34b84268b93113433745c7872e07ba2e1c44d1e09170608681091c7116ce21586d48b63143c6ea45a7898a19722bfc1f903f604622bec741110915de0828de68acf15440e2455b820a31fa29fc4ed1e5a231a29ec05b06c6018229dc71b0f5114de25488c68a6b1bfc3b14531847e016a296c4c50bcd14ae39384ec84fb03d4002827c8a5314441a1427d8cc209f402f4527898a0fba286c29510dd14162628f33118d13b626283ec89c33ddc0b284fb00bd137604d809f0aa20e2a256c56b1139118e2eb8463013d11f61008205013511e61b5880a88eb0c4411b44738746185a238c39307a910ce1c9839511350fce1b7838a878f006c11d43a7865e05921d2c3a30ca50e16086838487231444213438586220b6a1c1c25d00c10576187815c86c3043416d435f86923ba21aec5111e390d6e3a0842686b313741abc02707fd0d562628780868b069c13980a086870ba424842b58a7a0f1a0e0c067038106c623b81b081a70ad40694341865a2372040c00b01010cf620d88f086530cbc2f94325820a169a0ebc53f03ad03ce01280f281df041407740418732010218fc39d11fd0c761bc88f68373009c0dc42ff874a234a128c77b04a10afe086849c82970cf40a542b389f6223213fc2f50e320cfc391427d86720592118c47d01f907461b582f6836311e41ee41af896a0f7a0b9c4070e2e1bd20b6c453053a15da0aec10505b504a6294858f0a4d03ce18b823c81df0c4c16d40d38bba0fda020c56d0ca500de020820503fe07d41008203006e17b4079812901a6196c0ae816d12fa236c40d81d109da0c7c2b380ef06ca0d840d881ab06d226f44f88a230c0a175450e8a130a6a1c3c25640ef825207fc0b6897d0402010401b81d1063e0e4407980d30406236c19484ed040a206c32d85ed03ea03bc4de82b70dc503be094816d03ea01040ff897d040a206c0ae820311b603cc069865b0652080401b81d1063e0e4427680ef143e159c2f685d10ba60d04509853f0c8611c4118416d82ba03cc09480d3006e17b4020893909da0ca40b684e1068105b6020812903ea03cc069815d06b624e4194820503fe05b43fc820103a20c7c1c28173035e196c2e785d1131219940518075056e2ae433383490e0e09f20b9c65b057e11d41aa415d81e604a4069865b006e17b4020820503fe07d41008203127a1f84423891509da0ca40e8831f0ace05741ac835d06ae24a44ab89370baa18144a5894f10b214d20aec17303fe08040948915008200dc0e8831f0ace24f41c180f301a6080c423832909da08143f0865b0bda07d413f82b7057e057449481af0682174c31e894b06be11c429d867884ff196c0fa86e282e707fc1008041006e04a40e8831f127a24541c180f301a6080c423832909da196c2f681f5068624b4371815d840208143f0893d00820adc15f89290ba206ba094c0410b2e07fc10083bd0252057431882fe82bb0104094817103fe080c1008173106603cc48c832909da196c10287d3006e17b42cb81f5077a057448784710a5e187c3c9876d0ab60bfa0aec1ff040608044198919065213b42f6861f040208140ff87d30f161e441af86b70566246c2e7852d122d04a607980370bda0104102820112aa2504276832904fe1f64094815d1276187c3c5879106be1adc296893f0b9e1a24159c5310c7505760ff82011216157410287d912aa0ca4276865b03ea11c42978702825307fc100827f1216157410287d9008225540798941065213b432d80370bda07d42828129127611c43814129808214140ff820104fe242c2ae82050fb22554079894109da196c01b85ed03ea05743c5879306be1db423a893f0b9e174c34481290c850576020895501e6250419484ed02ba00da13fc04112aa03cc4a0832909da196c10281ff03ea05bc29987ed04fe1a2415985150a1a0c744bd85cf0d0625fa18ec47100ea19e437d8432856707fc10287ed006e17b402082010c3e1e4435b852d12fe173c2e880a312f6199403b8ab884ff01044aa80f312820ca427680370bda13820d7c1ff0402254c0b6899081e7189401bc3cb078a167c1e783bd0c8a0acc2d6831d068217bc2fc80d3006e2df407982f713e103ce020834916c5034e02081af144100de15983c50b3e191418e83410bf219642d68041040a07fc0fa82010406074418f80d3127a236c40d80f313e20da401b89a50b6e099413f8a1100722a1201bc2bb006e0c94333852b049509fe102881b040224f41a085b70b6608545088a1f0a6e11cc039827e81a707fc1008041078a167c32281d1063e24b41e2859f0c8a0c741a086590082165c0ff8201077a194c069831e868301040ff82010b81034e1c28041127208140ff81f506ba0d040b6894303ae1fe43cf87a71f3e1adc326852d0afa15fc4c880d30b6625a21a0c041040a07fc10087e1122a159c32687b10f660d7c35b86410a5a) (ReplayFast.packedGroup 6 0x9a430f885a819f011c0328393019d126e2a683da819f011c03281fd03ee033c2b387f0819f07dc0fe8047028201f403281c306de1fb413487e9019e1fcc0e381c50fee15342a387f50c0e1fe4246842317a10506023806503fa07dc0a086490fcd05060a0804700ca07ec0fb8853072701542b383dc813f0cbc1c5808d8b320fca023c393011a027c04a808700aa011c19783db09ee0fce3618164813f070c0e283c30b3603f2046c39303fa07dc04681c7038607143fb836f06fa15342a387ed0ff61fd430387f9091a18bc5ee408d83fa07dc04f87f1011e154404687e707260cbc03e84dd07e60edc1e187ed04d21fa419b82a30036182c283409f83fa07dc04687e7072610ac04f800709f61fb416987eb038e0fcc3fb854d0a8e1fd424d87f9118e12343f2821904122dca463c42b00b20f6a27dc08d0856027c00181fd03ee1f9c1c9807d04d21fa419b805f09f607dc0fe87e704d21fa41cd832f02ca231c1e18915861e0a8a463c42b03ea0b1c463838a811b0e4c1978379038602341c5859902ca0064361439383f607f40fb87b907260de404989150b3607221c9c1fd03ee07ec3dc807d10a60e4c42d826910aa0e6c494c2c505510e4e0fb81fb10a607f43dc807d07260dbc16b82d310ae070c04380fb0012141c02482a310a2086442a892584122b241498b5c922b024c1fa48ff812a24a2463c5530bad22362c781c483070e740c1856f0a9607ba443c05b065a05d23dac64d0e2b1c543da42638656098a244c51102ed0b4624482d08e0b0cbc1ef805500b2013c27086c3826a0022305c13509c1181e0e3832f038a16642a38165026a126a1bbc60b06ee181a359c2f5122915d60e9888c8a9704fc004407d80fa0b261898b2082eb0de41ea82c902e913b6492874e890b153425d440f85960b3410c41758596016a03ec07d17560be457f88870d663d2c355872d02ea103c4464175910e3d2c39686b30d5607ec0fc801516c205d4170811d081f128c1ef8403081e13b45cf418d918e1dac27641758e0a08745c0823f1eb2221a0a0c379011a070a097c1fb03ee3e3c42b40c386ea0aaa03ec0c305c22bfc08681fb03f207dc17c81750d5a3e6c0c6807d093a127c25e81c70a3a04bc3618b21028220ca03ecaff05f2030c17081750d5a3e6c0c68575153e0044357869303f207d40fe854b0a3e1474465807d00fe09cc21584af0bae0f7424285aa8aeb07ec0fb85748d8707ec0fb8375055615d6117812b1641152e0c68aff01860b840ba86ad1f360b4c0fd81f705f2076425e812f164208bc0a0831f833e064e1ba88c0831b2bfc06182e102ea1abc13d81fb03f207dc59f817709fe076424f831f038e20cc1ba892a82eb04340fd81f903ea047425188fe818707e40fb87af067e030c59f81750d861aac0c683f30a8e064a0c6caff018604340c6831f119e127477c84a3153e0044446418d95fe04340fd81f903fa07dc41987d3038e014c24e84a3111a005410e8b6081871ebc08681fb03f207f40fb8bbb018606340cc819710661f4c0238008831b07ec0fc81f503fa07dc0ec849f0c26071c27787b7106618ac43285750a9603e42d540c395fe1ebc1a780c3164207ec0fe81f705f206340c081d9093e12f40e384a30a9a04bc3dc82ab0d66024c1b386ab0092223410c801516c1064e2a6849e818700640fd81f903ee030c0c28193033220cc0e381d88c5707ec0fc8847109a18ac42749538022125a238c32b08e1253e14a8226929b0c5c012823a929704343ab879705f21ac416d894585c2047a4a1c4170b7925064a08e131c1e143c70649419f2a14542898e68927f3a7470e85151d1d1c8e3918e991c36145474647238e46144c2878e188e471c8c710449f821a127a49ec2ed060a0d8249dc2f504311b9e08686e709ae0c4c07788d191a2248c0a349398622187249bc303066a050a49ac109020a07ba497c39d05bd24b60108234925715341c549298aa20722168c2d101f9246e00282f505b624563c182dc9217001447fc82f09390b1e1cd82c707a9047e0a7800d023d23ee25a849c9163150427785690b5520be1ef83e11162127a2dcc14911a213dc2bc85aa8823104441785b88d530d2c3544043801a010a1c1c01b0705150e2a183e08be7008c2f940d388d2034a192c025064923e607a801700bd23de05b84ff067e07340d248f1852a355246ec6b10235236e129831a878f09741e3481f84ca08723d4c7a9103d234e0828dd0903f3bcc77583eb103e089a44ec1091c5d22360fc81fb0235221e0fb81fb025521ee287844b0edd21ce20184ec8b4f0ba42d348598c4a181a418c265063520b62898ec490571444214482785ea087a284c7430ea9123e284848e903f08fc443481b8526353a3ecc2e90d4d0e4621583908f5317942f0430986123c9a3c8c6330ee51e2e0a781308f1316d42eb417b839e05ea1c8c5110f120e42175c29904e1038e071827305d51db678d86548eb3144433747518a1e2312391c5111d251c6e2b986528e33042470d470f820a3582383c10919e11c0e17c81468827104c31485b88e0304146ed46fb820a357a371c1051b991b7614c865e8db70a64311469782123862344c1051acd19e614a86750dd61bfc33c46878c4a182a341c1051ac509fe17c827e8d030a5433cc26d0ebe089a338c6250c29)) (q (ReplayFast.packedGroup 6 0x21141ce81fd0f6e006409f8009009a20dc165808901fa08c41b185930906210c1fd883f03e221041f281951782108c423404d803207ec0fc804703ee20cc09f807d009200240fe87b7009a015c2438835009e0b4407e8849058a20e4134883d031215ec2bc82d3109e210c41d840f0bb208245ba404f83f207ec0fe80470f6e013402b801903ee20cc09f807d009200241ce80fb045e022c0f888410ade15e4423884308462b6402789151071013e14682930b2a2e32026c01903f607e402381f7106604fc03e804910ca211400481fd0f6e20fc03082cd066e20e4134883d0312164c2b7857901fa211c42183fb01160f944208423178101260fc81fb008e07f43db81f71066005c05c854b008e07e40fd81f7106607f43db80c5107202e400b807d009220dc134883d05ae0022024c1f903f607f402387b701ea01241e0809e809307e40fd804703ee20cc1ce81fd0f6e03dc0fa83d506e620ec1b6883d06f6213405c80170b12161c1d783ab0b02002402481ef0322211c31786410f3e1e947cf8b650c9a0c8c427860f109501260fc81fb03ee20cc0fe87b7018e210c06288390ade15ec427862b0bbe2f82023c047073a0124026813f02fa024a026c049008e0e740fa804f06560dd41ea804d01ee033c0bf80090032023a067c1f10b1e0722026c04d008e01241ba891f03f607f43e5807d05a60e740fa832b07aa0ebc1d58581019e0b0c02d8019002e023a067c7c302821efc0ba8019002e07cc17f8f2b0af21f440b587c70c62177c32787150699013e026804700fa161c1d983b1075e07ec0fe802d025e033c0278221030e0dbc1be81810386062c3e087bd0f8605043dd87cf019608240c182470f961bbc31781588317062c0c041c38302061c1b7804f019e04bc026804700fa07ec0fe822d030a05020c0c18706de0f0c09780cf009a0124023839d00fa07ec0fe8181066e050407e8593001205fc0f84181809a012429e404f8092011c027818105b9013e02780cf025e0134023807d03f607f41b7818b0282032c004418b819e0614023404f825e0134024807d03f607f40c383c306de0df42e7804f0281061e02380cf0092070c0bf8008830306040e1418581720022067c047073a033a0a0c7bf0f7a09a43e1412f809a0124023839d03ea0de404f8175019f006400b82dd03023caa04fc3c904c60a2a026c049008e033c026809f03020b72067c1cb0651027e0238049073a04e4049c88d03dd023e0f9858f018501260238049009a04e41ce808f1df207ca047c0470092021e09c8591074d013609c839d02fa0ca42c881ee80930124023839d009a03d4032805b001204fc0be81ef0af23c54161822d05490136023804d010e0124047817d0011023e1ce854b1e5501360248047073a01f40fd81f503fa221c02d87bd065a0cdc3df82690f86060416b853903e20024167856f0af2023c3e687cb0f8e1f142ee842317a50126023839d075e0eac2c081fb03fa006400b81f305fe3cac2c8856f02d606041d3804901f61f2c3e187d10c621ed41a64049808e00641ce80171e5607cc2c883a7037e06040b585790ade219417f801b00fa161c1d5858103f607f42e7867706560cb402487cb0f8e1f0c3e887bf0c62177c134864f0f7a1ec404c86fd0f8a108c28d4049803a07ec04980950096086404f80491146229445488ab009a228204fc1fb1132225444b88931122013621183e5178101260fd826911aa21e445a88d911ae0824067404780fa07ec0fa81fd03ee011c02687b9025e06fc04980f501f6214c04f801b0b9e2154134885b08e201240fb81fb10ae214c42882191249027e04f812f808e03a41ba834e81d30aac461854d07c1033e1f28b66809f03f416884830bad01360278055009a03a41ba80cf018503a6023834f009e015402682ab019f230c24d404f809a071c197804703fa07dc01687f7009e033c3f480e907860de41b7837d06ea1fb43fd812f09ee05940fb81fd0fd61f9c1cd858707660ec41d781410d7a1fe419b82a30c5e1f941108209048e2324320412f83ee07f43f587fb02d6161c1d787f50bf605043fc862f025e14ec31f41418316061c004412f8b0e1604317848d0a3103a61cd81f50556230c16383d50aa60b042eb40cf809e0134023807d03fa07dc074812f0fde0164067412f85561534461878e81d30de41b787e704d21fb2067c1f703fa071c3fb832f02d6161c1d78581030a13843f6813504d200243f3818b06f21fe4155854d0aa61fd43fd848d0c5e146437b879f0c81013e1978019009e059427b83de809b027c00c804f009a198204fc3a1008d023625183da808f07f40fb8047002e033c074812f011a03d43f38379013d02360238017019e04bc197808d038904be07481fb03fa07dc3dc885301261922074c04704e603a41ba838b0386154436a40e9819e011c00b81fb03fa07dc07480f50f720024197813510d21c12074c1c50b3203a419780cf008e005c1f940e9808e01f40fd81fd03ee1ee442b80f70c3e216c13488550736032409781c50a9a1544431885f03ee07ec1be886d01d21e9c38981c503ee07ec430858b0b0e151c4338423085d04be0fb81fb10c207f43dc81f511fe240c0e483d510be219c2a685530662108c306812f17b1033e023807d03f607f40fb80650282033c3dc80bb10aa) (ReplayFast.packedGroup 6 0xa645ca4039800608140ff820304da229440889770df23bcc1f583ef080600e4093805d14d1061e1e783bd054a08041018bcb08be2c1449988a5021e17420c2c185178605045e54185889a114c5ea4183879e0ef415285970b52116c0ff820104062e9c5d88ba116462c042268159126622944bb810f0303049c2f8416d83fe080c0a1814505f212f40c08bb102da2e820c0c76302ff3bb43b9417d840a07fc2cb85a908b60f3c1de82a501ba2b34571817d15a105d6189814282e707fc1018ef31dd60fbc11584bd0e0503460ff82011266029c48840cd81ae04f413985970796081410083c50b520f3c1de820308b60a943678289019a2e9c5d8851717422b445508141053a24cc40880e500ea29cc06884d507a5033609e82890b2e16a406b845b0d9e0f3c1de82a504e608141008173019a05d45e58b9515c62ac4226829302fd05d606683cf077a0a941028201028205d45668a89052a05fe4998075102105d61e783bd054a0814100820302b209b449988a510221be403a8ef31dd62a6c55282270bea23a20b9c5970b52116c0b98bd4819b033456a81d5179503461e783bd054a165c2d4845b079608141e28203174e2ec428b8ba115a20504068829d07a600644528811007229ca0b9c20104062f0c5c78adb08a60a7429a8933114a043c58440d781ae056e2cb83c50b3e0ef40ba40d781ae056c06b8b9501ae09cc102820317622c4429a800d0e3a29fa0adc20503fe0f3c1de82a515c601a40ad40d78b2e0f142cf83bd01ae05cc034817586a6149401b417384e605cc0ba817e81af09cc0b98175079e0ef4152820503fe035c0bfcad1159a05f655e829504da1be477586ff040a080c39f894f0a6229820bac01d004629845688acd157a003428641738b2e16a40528461027a07fc100859f077a194c0b9810d09a60fe4200861d0c2a0764001852503360b4c2db821c82e70ef42cb81ff04020f142cf8521006e0d4c084819d0006165c2d480a5064d05661e583c5079e0ef40ac413d840a08041e283cf051604f409fc09d00ce04fa0acc299053a145a0a5c41f0d410506225845115a90146028826c827f165c2cf852501ed04f61e783c5087e0a2a09cc4c5060104be132806281ef00dc2d2859703fe0f142d483bd01ed03ee7a2813a81ef0d4c08481c081b7165c10281ff0b520084069c45b01b103460688bcb15aa07545d040d1879607fc1e283cf077a080c0668bb10a2e2b445918451053a1d74452812712ed03360668ae3159a033e14a844b070d033622681d5070e0a4c5ca40cb804e22f2064c39906a503162a484ba817b093c176821c817304341cb892e80fb01f40b2409f8d760fb2049c31108f20e12047c311011308ec161823c810f0cd41b0407d89e613dc24e40599a5a34c42258d2a80af019c292404d87360e5416f404b809238bc4168ebe8093011c76585151c61011e288850f1c6d00b60fe81f9008e01240258017005a0e7409c804d00ae01f402c80090fb6032c066806901b61f7404481ef0fbe0f942b78bc1168a07643f08511178d01f60168049065e04e4025804d00ae005c2704057802e0612027c29f0e161ecc7b3404d873a021c49a402d8096012402381f903fa07dc01687d3121a014c02a80f501ee01340648911009e08840fc81f7120a162c2c483b3076216fc12486110dea244c38b83e50809013e1cd82a4809b07dc0fc8047005a01240258017121a07f43e9858b0b120ec40268911017a002420381350e2e1e4c02b404d811e1d2c02381f903ee242402481fd0fa6014c482804b121a029403e858b0b120ecc1d88581005a013c39b860104920a540268454811f07dc0fc8047005a01240258017121a162c2c48709011e013c488408f83f207dc0fe87d3017a002409a8b6503f207dc2c483b100af18840a58918809f1014026c32f07ca244c09e80d080970124023807d0b160ecc0fc81fd03ee00b4025804d0fa6243402982d1120a245c0278911046203241658909120e015c372877f0bd5015e1d983b10492092c1498277150d013e0fe81f703f21f4c2c58589009e24741cf805701a624a448440578f0a1c5c20283e50c26244a027c58b0b120ecc2ec83f7009e1e12025c0490096015c1ce81390af207ca02bc1f9008e07dc02481fd0fa6014c07d890d00fa00b402b82210b9e2424149829515c1015e0fc81f7120a162c2c483b3076205cc124404f8e2e101a025c04f03f207dc02380490096071c489404f897a0224024804700fa07e40fe81f7009a1f4c486891100a603ec1f28ad3009e24242e7807d009207f402381f703f21f4c029804f05f202bc34e8f4b061e07ec0fb812b164d013e1468293113e2e1a026c04900970e7409c808703e50126023807d03f607e40fe81f710661edc1ce804910ca211402681f305fe3cac2c9856f0af2211c421804f00ae20dc04b884108462cb40258bc101130074200404b83f607e40fe87b707ca131441f8bd100960d9a02bc1fb008e07e40fb883300920e740268f2b00fa219442282ff03e6164c2bc804f00ce07f43db80fb1086015c154883880af07ec0fc81fd0f6e07dc4198269107a063c0048507003a012c41f83e515a60a4c5c3404f83f207ec421884f03fa1edc16880fd07ea212416688370bb22abc13b821b16e90136023804903f207ec0fb883310ca))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc77e429b8492098c145c07504d301ec3de4263840a08041018249106e01dc3db424f80f605e209fc205040204fa125c643052a125c19f8eeb048f158416f422d848e08b2124c201040621041028203112601cc3e24247840a07fc1008247121e01cc3f84247840a07fc100807b00ee1f4a118c20503fe19a43118741051a10a422080dc845b08140ff820112de241c03a87e6841302b431141df840a080441189c100e625220edc20503fe080c05680ab0f71071e0e788768313165c0ff82010b3e00dc33f819a81ef1aa433640eb802a0c02068c08101a22cdc07b842b040a0804591803901462a440c4808101a22cdc07b842b00722cbc102820101462a4459c85970b3e0f8425a8b310a42143c07541b989461e3a07bc08101ee2cba0c1c27704d903de01c80811646034459b818301ee2a440c48183006e020419f8b391646034459b85230a1e2074598418382b602042cb81ff0402167c27f8521084e042c3a0867b0372066c02b8a910102060c57541b98102034459b815b00722c8c19f819904de11f4548818984ee209c58d40d1840a080404080d1152200e47ae40d181022cbc0688b1903120b840e384ff0a222cc424f84a30371071e06885ed079606241e282f701022cbc17081c9042a071a0e4c0390435071e0408aeb0de629a43a1874103720716363842681a317b41e58189078a0bdc0408aeb01a22b0401c81911646086c0108953047e2c74775894f1665062e43e807e81a303440408b2f08a22cca068c0d10316071401c88ba838b02045758011163a2ccc14e84ab016506b6039893281a302040728a69014a06242f685a50b2e0f2c10283c50b52167c1e783bd04060bdc3bd8b1d035a12ec38e8b29164600e41518b2f08ba075422680d1084906e60408aeb002206e20d6c08101ca06b20dac1ff040206d20dcc1dd1631062604081890072087a0dac069033506b63f18a68835700e47da4191821206d20c5c081031316b458d417f835a06ac36c41759516039455e416f8482085c11441598d1a176a0a2c4a30685032e3198226810308b408281ff04060c94065800302860be40408065028a2e9c5b78b8f16122b6c00a8790828b081410080390102028c21580cb00ca16a42cb81c90b4a07fc08281c10406000c0a284bd064a08b41e583c5079e0ef40ac8b5f167619cc566801511be2e240dc872917250566116815902de2d8c00a8b0082df08b40658105039200dc0ff82030006050c040806502b205bc0b9c2f9067e05fa0b7cacb002a2af20acc205040200e404080a30856032c03285a90b2e07242d281ff020a070401b82030006050c17c8145097a0c94116833f02b206e40e3818b02de05cc565819114c105be46f8ad082b305645a081df175905660bf8ac50e522b7a040c0cb020a07fc101800302860be41928081045a0f2c1e283cf077a2a6c5508a99151600540ac87911511056604080cb064a2a6c08281c903fe080c0018a8b02ea2a940dc83bd078a0f3c1e5822d153200545548145097a05640b74175877a0f141e783cb010208b454c801503fe080c082800302860be40a284bd0316064452e40cb864a020401c8105039200dc19f8203062605d4065801f08fa2a245528a9b155205cc550416f952a077c5564081820a020400f817482b307fc100815882ab0cfc076c01301d9020611681c9006e0cfc0c4808114c22b2c568800b01db09dc43f4081831208b401c81c902460f2c10281ff03ea08041e283cf077a080c19282a304ce020452c851714e62d8c12080e510021f543dd87e50ffe1ff4299836502de1574157829b01da076c0aa86de81030f3c11683cb03120c9413383bd054608c401c81c9006e0cfc102820301022d7c5358173052603945b487ff0f7e00ec206880c810308140ff820104ee09bc37f8695010229b4149880312d6248403a8662810309dc2cb820503fe16a410180e5041202043f387bd0ffa02b4215813d0076117420681c4846308b401c8205079e0ef45d38adb16de0c941518b8f052608240c48a78838f2e840e38ad4845b00e408281c9006e07fc1008203043e0b4c0a18003033a056a0b9c44d05263d240b986f884333d1432f420981ca09dc40141f1840a07fc10080d109f207c44d98073126107c605380ab130d07262cb859f039214820f7c4ff084e10a422080d083ab1ce43a08eeb0cf61dcc7a481cb85f20cfc40541c983fe1b9a0e3cb8902ff05fc7a441c5840a08043698947104201cc4df41c394ca002c54541b39ed602ca0cac00f03230904060418f881a0d620c4c0190311062e102820300b6017411f8403036506261028203083e01720c3c00d002229720bac1ff040605d20c1c0110cd1034610281ff01a2060c0c3807b0fce02b44014187840a07fc10087d7015a1f4a0c1c1ff040201dc0548075120d034609e807501a104f61028201100e01ec3ee4039830600e409e85970b520f3c1de845b030e0aa41298474830f00e410281ff00420364034815a830700e4014813d02fb0c44386416d8b2e07fc100859f02b61484084815980d20672070ca79029e2c2206bc253046d033621585228073033406b8273000605f400381ff040600e40a2816d097a2e3c5c18b951712195c0ac80e0807308140ff85970b52116c1e783bd054a0374001817d030a060c0c380390526) (q (ReplayFast.packedGroup 6 0x56c01b80690cd21d0433a86ff00ae00e403b842b040a07fc1008203084e109427f819f067e09bc138827904ee09d40518acb043e0724170823f00e6298438e814115c501ce09784970d161594358807701a2053c16580730079028e2ac80d1040a07fc0fa82010406111c2268297015a02ac0ed87d302a2053c0a985330db2296c38e8a5280f7015c0ad803700d210ac0978b09157a19a43a082c3084900de0ad8037067e062201bc057025e00dc33487410856028c27f8427025e0f8c5d38623174e165c2d4845b0d9e2f5414c8ada806f056c0ff8201006e13fc1554077955201dc55680570856056c097807b00d22a2433481810e820cac552407b80ee2ab40b680d100ee2ab402b842b02b604bc0ff8201098a19a446f87411512109c27f80d9033901de02b842b02b604bc0ff820102162aa403b819d09fe3c7203bc15b1552015c215812f000601a454486690e82109c21284ff0882113424f8aa507ae0ff202bc0d300ae2a2406d86ed14c1015e03d80d300ee02dc5528aa114aa056c09780d10b2e08140ff82010b52080c22e8aa91516113402b86750cd213fc37f8741033e109419f862304de029c3e387dd0222054c1b2846d075102de03d8077154a2a8452a80d302b605ac09780d10b2e08140ff81f5040216a4101803908ba2aa4545844d130e25c402b87f3122219b415b83650a5e0d2c0dd80b710c20e3414b8151076901de03d80d300ed044609780d1024e19a439883e880ef165c2d4803908ba061403b407b82b604bc0ff820107c600dc27f819f067e0444092818100f6188c09e407b87c600dc01c822d025e034433487410cea1bfc14680a7015a07c40ba812700f604f65d3850f177901ee0ff820102b60f8c01b84ff033e0cfc10182050e3a034413780e1040a0804212807b027a1f7a0c0c3e302db00dc554850f1571049608883e3006e13fc0ff820102b6067c19f8203040a1c7409780d1024a2ab45508a5d02162a2c0ce814f0f2e000c24b86231e961a2c14682931536226c11c82f9047e22dc095412582220f8c01b84ff007207fc100815b033e0cfc10182050e3a034c09785970b5208b4092816d14e60824230807682db0f8c01b84ff007204440ff820102b6067c19f812f01a203940ba814f160205b43114175840a080c124826904c505b61f1803709fe044401c828d03e2076409ec3f107b904961f1803709fe07fc100815b033e0cfc10182050e3a04bc0688bad14fa03944728623051a0a4c5c98029047208fc01e814f161d044610182050e3a034c5448a6101b70344102820300722af40a7829a81a7056c03480d3014503660ad8069040a07fc00280d9088204bc30480d081a713fc08880d3002e0cfc097820503fe04f422080dd051a036c55482311541036e088833f00720814101822d0536034401b812f0cea1bac0ad806907c6036c0708125045608c45c1413d807208141018057045a0a6c09780370302034203bc20103be04f403b8075124d034e0ad84ff006e01a41f18597040a07fc2d480d28223056c03481888147056c0ff8201055500de01b8111178603440ba84c3097e04bc334874102da296c0ad816b040a080410182c7007210a421580a308ce2a9413182b500ea1ef20bac12f006e04442b286b10cd21d040b684bd040a08041018bc917862c14213842b057e00e425180a302360a2c552416d82b6081410081ab006e044455280d1006e049c088812f00722f0c116866908560d6a02bc12f1e36015a088c4bd0b2e16a43b883291eb502a625e8f5a8103008c3b8405788522aa201bc12f015200dc5e18ad50cd21d040c28428806f080c102871d02b6020408580d10b4a165c1e581ff078a16a41e783bd007204445808a6500ae00dc0e08a8b02ea1fe440487cb024a09dc40b88ad06e1015e040811116122af401c815b079e0ef402b8a8b02da06640c387110545061e0978f1b03dd05b601c805715162c240ad85970b52062419f816d00520c9a0b6cabd16020f2c1e283cf077a0a8c33981ef1e1a3d2202bc5970b3e015a088c0390406081438e815b0102042c06885970b3e044456d80e102da061c554805780ae11f20c3c203040a1c7453c80d101c2039426987c882db056c2d28597040a07fc10085a90406070442387cb113201cc554411181a204bc33487410222053c0408039025e081433487410402109c214842b0882028c26982050402080c42287c9112e1d1c0398a888223080c102871d14c210a42288a7e8153056c040810b036a0cfc09780a9178608c45d040a98102008c0c3408182da02042cb859f0a42044410282030f9607fc43385970b5202a423088ea822304bc1808ade8103165c2cf85210406081404085a50222137c38e81ff02b60424100819d00060344070832305f504462cb859f0a42080c47a80d103fe263c0928a05040225441028829006e056c2d285970b520b5c16981c113ea00e408889c700e62a2a198c50f06010cae22684248653008c2304325898a220a191c441025e19ba17fc35d0d8e14a2168c44b0ca90b2e09783bf01a10b1e2138bc285872c242288b108387073c14c8976830f134c3b8412f825e04fe21f813e825f04bc0c3801100262bd20c3c12f152e0054545412f825e061c0e1412f840a080c20f812e8583053c3cb86b102310aae084819c853f) (ReplayFast.packedGroup 6 0xee779803b07d904c620186a080773bac7cd8131007608a215ac5ad1d4d0ac62d68e90854b108405b426787860a92112c2770265088e00b806083af19641b481d70f4e1eac35b86d7057a0ac415d881280630e5401840ad844a1f1c3dc80ad0f7d085608683130146135c0fec0410c3902c61c28311016107ee28888c483db0c5418380aa83c70bbc17980aa83a711443d688748393144c18486a6835b04ec1a481c883171bb43f1841f0de6207c132809700c721ac031416f801a0b0209fc265083e01da099c94f1dda3c82029c40d00a504b60038188823b042401b40ff89e211fc26788590a9e02da063c107004a0c3c05882da8187164c2d084de816b189427485bf059e099a058c0891015026630c861707321c6a044c089047a238c1004095896602da042c0151829014e1ff81ad07f900b60298b9f005a03445d5405380a61f8c0298aff010a00440a58a9e810b2bfc251857480a729c40fd81f900a6128c57f800d056901ee28f820480a700b45d580531642041c03d8a9f07be0f845d2840308560f4c15c8ace80f707ec0fe800b00f6100c3ce407b87b210ac0fc81fd0016062a029c1fb03ee0f7c20183e1174a10ac029809f0259014e0168bab097a126457f84ff001a3c72016c1fb00a62c8401681f7016a2e7c0968f9b0e9a3d2c396818c80a702d45cf802d00a61cb45d28657159e1af415b8b3e80a71b245d2802d016a2e7c03d8b3f0d7a2b3c226805280f707e40fb848880a707f40fb80b10d720fba016c0b5173e12f42628b21005a0c5c0298b610b5a3dbc5da4053805a02d45cf84c516420116012817c805b00b45b080b5173e131459081fb03f22bfc00a81ed03a60462016c045016a2e7c2628b21097a07ec0fc81fd07be0f74251807b00322bfc379831d010a087401683e50fb6014c41f402d805a0c7400c854903f607e40fe81f7012a1edc3e987dd026611dc09f4095805a0c740fd81f900a6025c24181471086031c1fa408584e610ac0fd81f903fa0b8410a811d00be1abc04b8693153e0044042407b808a0f7c1ee8549016a2e7c2628b21097a07ec0fe8a7102de01ec10d821f05c2248c0a3809906ea2bfc061838b044610e404a81e307ca17fc22e87c6813307ec0fc81fd0f6e20fc24182cd07ca03fc063884280f729c41ef83dd0a9202d45cf84c5164212f40fd81f903fa07dc03d80990f6e1f4c3ed83e50fba06c42bc84f7016d0266139842b0de202642ff8a9f0e4a2b3a0b7c0b5173e131416440459702100c02282f9005a05bc5384045883e01120f6c2e101dd05be0fe816f16c207b411f82c283db07ec0fe81ed045105be007816e808b100c5c0804514e208fc1208b6105870874170822315fd0ae600f8ef4844707ec0fe800d0afe00fc34586ac808b02d45cf840303f629c40fe804503d61c9c1f584c51642088c00f8acf089a2e92111c4bd016a2e7c2628b21025704140a484fd0c3102d6206818f164202d41e884bd05720f7a05acb8101ce0a0c538818f1642128c15c84bd07fe0fe40118441159e2bfc0fd81f903fa07dc006811b0d5a1a2c79d8f9b007a02d4111812a8573128c0fd81f7091e04b20f6c1ed00890ade0fc81f70a2213b432e42b583a6046a0b9c2db02e60b72155c8810bfd0a8e130821a8543114c273429b8e5e09767858720811709740454297839a12f40a6428b8732194a141c2b90fc610d420a84ef0a9215c40d880b681a3103426983ff07f2001407380d109410776251839081fb00440ee40a79de621ca045c89f0036107c3f186ed014e017c24185070176022c07e4235854208d213cc07d09ee0e9c0434275843e086c170823f023e1dac0214269834a06741b788c284c71a7c0594209833a08240d14259804e0ff2124c00b0ac908e60828197119e1b9a119c4690e9108c61db83c3055103f616280fc806f00dc40c422d8c5202da104c39703e501ee241807a840b133c25042038af222e2100c36b072a02aa0adc0290472167410e821b0736056a0ffc4af016d07d622582951e85054625a81508367114c14e81b283e316b469941ef882e02da0efc43f07c1076e13b801310dd072637f86cb02f104f671e8e410a1e391a068c56b0a8212bc09e80b701a20dfa0e3c0110352071a0cbc6e709ae028c0cb81d883830d2419d41bb84aa096405541b5882e0f720d6c57107ba11dc06d41ab801e19a20ccc49d095a12820c4c4b502cd061e1ee843901b5061614984ea82cf059c24e418187c20f7c21584e282eb3cfc1134037806e1aca0b6c0371235059e01b882e82b700dc32d4151806e242a0a0c037116104fe01b85b8827b00dc22c4135806e12da097c0370505049e01b8542824b00dc3c14111806e2332070c03702cd00c601b803081b700dc34740d9806e10c2069c0370465034601b866a816f00dc2d540ab806e0f52053c3c7070604d4197886881470c4c16f407b812e12e203bc21b07ba01ce2e985bc80af232c3c44039889a222201bc13f02b600dc034803900ee04bc0688205040601ec02b8ba715b601cc5e1871d14f2038407287bd092e09dc3458b6f007a08fc0e4407382b600dc034807b00ae2b6c5d385a900ee04bc2cb8201079e0ef41f1866d08ba0d2c1548bd5030a0a642e881ad0165015e039815b006e01a4568812f0cd21d0402b842b084a11445d84073825e))) (q (q (ReplayFast.packedGroup 6 0xec670982151c1e0ebc705887b1c210ebe01482b703d508561888214875703cc01743838a1e0e0a046c42b01190ea60108ef4874f1c7c328439f85ce0b3a160c4bd09fe1282130ce351dca390a017c03b005e0e7c70382c104c238721cfc02f1c0e0e7c70d43a5802a19d21cfc08705810c9622583ea84c3381c1118d6b04c2385c00a83251b790ca616182f682eb16642c88525065101f603b8656805f01f40ba802e873b21ec619402f805e0e9c2d68d77073a390a017c48b00762504704802f1c1638441c9c44b060e3cd2017c18f050636ec6158e111c120a540178d11066f008c0294175807601f4312822304c20cdc1c9839f074a05d46ba8e45002a143c09c4175898a0a54225837b041e05d21d2ce33073a35ba1cfce2d1c4621ec714433780760cdc70543939ab60e4c00a8496873b00541bd438b80460bea030c41f00c1088e141840d016901f61cf83a50716094c01d810d015a085417c830500fa04341ce8015074e19d437586ff04aa08ac1148295047e090468b8c33083e088a1d3c5ad1c550e2e1cf803b071638c46b98015074d026604c82de874f38fc7138307092d0e2e08684b5102a23ec2b4838a874b0a0c20680d1016a094a1cfce0f0076382408680d11c160c547084215821a0d8410a880a873b04346b78d75062a35b21c9cdc11b8e0c1c6df4391897a124a1c7c46f06a50dee24b850d1dd608344a742e985d20682123c33f048d0cde7098e11063621ec6dd43318cd215f2196c07708510c6e051831301310c5614a830708961be439c842904e213fc19f81d90d4a0b7a183c29508960b32056c4d701590b362c187a8858316b470f42bf88561bb212bc7e306f61bb2129c5ad1c8108de24f82bf046b13fc25e8f06840312f4198407789fe01da0adc40311f101de25e81d8807701dc11a825300ee00ec1838315046a04bc10d403b80ee08d4129803b00ee08d40ad8e2f0436253411b82731b860a3405d8ef104da38920adc23500ee094c0ad40f3929a03cc07780a304ae080211ace0d046a01dc11686250076122c18880c2857b131416040c38c2e186415d83a501e6030c19b80da845b1894014877d045a104412d84d904ae07b409a82bc858310fc3ad422d80520bec3be8571081a23b42df847b045a04d4152c43b07b107b60f680ab08e6226a0f5c3110599057e170868680ef057c03b40738dda107c0394077986201dc6b8800d1c3238ec24b8eeb129e389203bc1eb047e086c1398d71001a00ec03b831b080610346538e251c5e22bc29686ff1b8609bc140c33f0145057e09f81ea80c301840af80c483d7383411a81eb083e1bb42e284e8816b189405a85bf07720cb415d86530c2d07ae1308dc31c3238346188241007635c42d68e3d0502100c20680431c5e07ac29542818c4a02d42df83c1065a0e344774261820a028c0778313042b0d6c1c68625022107f63c0876b0bcd044631382f68077044409f8e39007602b46e18c311ae2044471c803b057e128c09281af85c20b3a096c253017a0bd40b6893b0f5e0b0441241119c1a38e401d833d046a036614081af0f4219c42b680d881af07640fe880a815b08540ec403b80760c4401d8e3906c2202c05680bd0063035c01888ba815b38e401d8e0d046a04340a88110810f054409681bc807738641c88e39021a35c41c9812502ce0b842518087097a0a947178e39027e30c401d8dc309a20e7201dc11f00761ab2043c3911c720be42e0836106b6202c26b84c9099e370c04385c7071e189c17b8167012a06c420b83dd0902120c4a1826504c2080406e80ac873b0d9c04a43939c7a16b470643919c7212d41f080ff07bd0e3e086835b10160e3606486168717216424f85450a490a960688e38846b16b471e412586c204943d741bb883a0a9202dc0211dea08d40dd8507015624b419a805a80bb13dc27a805c834b23840d2418d84ee06321c1c44b0cdd0dfe6ce80151cb50df6073837b8856128c213879903410de613b8efc84cf0e54133835286ef11b4263437586ea0a7414c8e7886eb34b414a8d3886e7163c2c884ba83ff15240ff437183b20afc28f81fe86df06a40d6436d9d960d247184281896a1262030c01900c102562778094802f005c20c80f900b905ee05b84b3087902b66b88d131862053c05641658692197c140817a810f0e9c043816486d310dc20c83dc86cf10dc0da43659e8219ec12a43638022004c0058c1086b70b7c1b582da86b331fc0098d5c858b16b46e442a3854602aa0c6c2951dde3c82027c5df009d03161ef80c507b902ee395874f0319016e001806100b602ec162836284ab3d243b38772846b095411a434d893e042c3d7819303450cce229869b05d50c7e16f82dd10ca0c7a044c02101110b3616682da84030ccc1004097812e203a19dc32d06660d8219bc4f109bd033614980ca8137026c04e827301990cbe22882991e850ca625884c909310c9e0828dd286471a2c021431780221592184c2950b06178216bc51109210b3e3cb86b1023d0b3604482de859731dc13b8d2285930b7409282da809f0e3c02742c78816132a02bc057043d0b0e082893685830e540974235804208d20cbc105032d028e08280a2857b18941bb42bb8c3215cc30b4289887e0a2406f805784360f8402b83dc842f085c11342b7800a014a0a0c0c30281) (ReplayFast.packedGroup 6 0x3492012c0251cb2112c019810d0dc604240898e5a8067009472c8473004a30e401984711cb500ce0128e5900ba009472c8c39011239242258149005e0f5c28887590e723c1c77984bd07d612040198035036634720a4c0251cb20224724844b0d7a347414e8e5f059a143c79a408981e601766e6887b1cbd009602e810d00ba0f8c0128089005e05242258315030a02b46e5815d195e3be415688cf054e070c68d415d890e35ea02dc08702ba0c3c1ad82f707720f24459805b0551052623c80248113009402e8149046e12cc04484bd057d05262858d210116393414b87e3097a12cc044c36906e1009602e8089005e06fc2258315004a30dc6bd800d0cde145472a4025805e112c11b8235004a052425e81d909fe10a439c87411de63cec1f5866906c60ea4207829901660e040198c2282932cd4395834b0e7617a41b183a9081e0a640e98332804b0574012830f1246202c1ad8149067e0bdc25e833b166a1654395828d114d06fe61e821508ed022602e83ff011208dc11a80ad08c213fc0ec84bd037e09c40348067067e0c7a230c44b08521d040fa8c370e8635ea0fac44b08521ce477581f503963b9a0dfc23707c612f40a08271067e1ebc479834d034606fc17b4271846e128c59a872b1de209c414a8c371b96252c6bd40939196278a044c05d07fe08d41c28093062202221ffcc3d08ee061602e811181620e14049831102a20226088809880bb01742258089030a0ffc37484570022052c65b43ff820a11fa0c2c44b021200bc0c28c3f07261ba20c2c44b07ae1ce477985270c7a0ffc006875881130174044818508c200bc04584891c9d11861fb8d230036101472742478e621d04390401b803607aa0c2c44b0116061401783d70a221ce439e8ef30d92149c1238dcb01460cfc1978d1b057211820c2c18507ee120c1c484051a0910d6778873b086911fe22587e30dda128c215878d0f2a13146ea418580321af40c242bf857e1e520c2c31301460cfc23f81f5030a143c6934487889611b2044c05d0112121a244c295089616ec7384487987e112c6c18393801a115a044c05d0112074424183890b620e4a241c3891b95120600f83130146053419f81cd1ec111fe68d847d1ca90f56033843481130174079808907a911f6287832e87ab0e246ae40898896115c0068c2310f6310a02ece69011211e408281091b02234c01d83d51a42022c726841f0fc6017465a80110cce39b21eac45305320f5223cc08b1c9a36041258011029632d2044cc3d01123604469800d03f9022661e84791ba2022423b447b8a1214da044cd81098a00343ab860905f2114c16d82df0112348223ccc3d01e611de7268d8108eb00341254473883e1bb421583310d420ef2238ce59089635f400682c088db004422b446988960b0633782c10be1119e225845681ef002c07b4461995e3c9c6bd445d8022360222ac45518850e26262838888b30d2c79d872b0e721c8222bc7450e3e222222ac00d1b110c6e6c18e0f187e003410c41d1863603bc05186270c4a07420e4c349039102ee77880ba85df144c7a342c3860a0bba155c10901de0c4c00f81e105860aaa223c50f0389023625e84410cd21e043a0808d084910f60fc8ce688771034350443590ea114414c88f705d510c60d4816e885f1454210c3491e8d102e28a83491e4d0bbe17782da84bf09cc13a421b84be086a200c023080102a622080a8877f0efc006801117f910262058408883b0b7c432819e8833359c00a8dd4882b0bdc1dc83528823073c28a8804877f323c0058c1c876332140058c1286c70efc1b1800f0761103e2078c03002a3002207c00f001a33ca205c00d00222fb2204cc0f001631fa203cc4f0016332213ccc37001a35ea116c6eb0dfe1a02066c5350ebe0332111c4a3097a252a027c563009d07e6116822283ef043413c4141892a05020ebc1f903ad05fe0fc817e81e307dc078412b862604aa127c24f04dd101614d82548803115c20443ff820a308a02ec00500b900f60a7803c87fb333c77c8c5487f73aac0568de487f3003c17f4017802e02da1fbc0691ded09f63978f0b07ed017602e827c87ef112c442871f07d5044e089802e87eb041431c43f3802a003c60c41fd898a07f21f8c24b18cd0fbe2d68c1e87db16b4675415b847e056a1f4c4c50d7d0f9e31282f687cb004c00a8c8c826f1a8421f813687b700540098c70810b003c0424137882e1a6200ec01d026d0f5e225882a87a3100c05a424788960f4412343d587021ae4293420f8422083c77e43d39e1e09520eec6ed03ba1f8a1e8cf0b10550f3e28885c88797114c14e82cc878b0074004429788a6180c12a418588a60ccc14b81848787000c02943c1997200446c243bf86c62fc40068c82877b32c40088d7c876f32cc0088d7e84ab1bac37f825480bb03d402e42478dfe1bac14a82471dd10ed612083788767004c00a8c86876300545f543ab8a6a0834066439d8b5a3b32162c5ad1db909862d68ec884a7041c15c423591f608d440a413d8c4a030a017c3b307620eac0178253058a022c188848b0076030c312813d185e0e7461a413d8916003c33487410b5a00ec09e8260858b0c4424580c30c4a0b12129c3b3076200bc10a83110186189412943b3875e00ba1d8c3ab005e00ec1d88dba8713112c1c484a307cd)) (q (ReplayFast.packedGroup 6 0x84188823d051a197c37f8f0b03de0b441d28db083ab1454332842b03a907be1d28da883833b2c6d98ed51dbe0054233407180e20adc0bf41b3803639d2038c17f021207bc017821500960084038822307f20c4411e828d0366197c0e086ff0c8e1d4c1c88938844701c40f783110b5a04f4768421583de39840bf810900963b146d0802f1d42027c0e78cd683df07bc10a807102fe0424082802f01aa0bfc00a800f0116303a10ac1ef02fe042401d851300e2001c01082151b361a0c1a484c502720eb43b7801307e6073422086c5191508560f7817f021200ec2898071002a04e40f7817f021200ec2898071020a379404f8c99039f073c35041ef80e205fc0f78109020a00bc17f801508320e246db41ef820a39b46d781ef1bf508062d9842683df00540fe41e5802a04e20f1c013002a32220eac007069204ec1a2817883a7004c00a8c8e839f008418880c30b6e08ea0e5c013002a32420e1c6a704d604ea0d9c08b18a1061e0128e62830b07942904071804a01c20bfc02103d505960a78684818f16b46dc40b385ce047a04fc27706dd01c60e58e64803b027c3c5401b803a034401280b31a3e043472b801b1c960a9c1b2817303aa1de406880251a3e0a647338e61055a114443a85e309fe1614038401b818e0074086801a818f007406880250166395c7338d7f018e059472540c781a2009468f8c3b1cae39840688025039e13fc06381d9093e088c6e740b3803a0344012810d1cae02cc72581651df20edc1254165803a0434068802502fd02ce04a801c8153143c33780a906010076059801d1cb639c40e983af1c9e0a54141831a803b02cc72d8d8303a604240e18e4f049600440068cb7003a30fa059c1d303de085405981651cbe34747248e091cb210440c78dcc82cb02cc0f7821503a6061c0b2802f128206141a4832f03c633ca0c2c283036505960e981ef042a02cc0c382951cda06146798d690a2605940c78d5c830b39b40e981ef042a02cc0c2818683c734442898200830f39547038d1b0a260a640b2818f1b9502ce10a81ef03a608ac0598e5f1a3a143c228866f0506061a059c10903a602cc2878235045e078c679422f83a602cc11a850f021208bc00881e3081e0074639422f83a602cc11782358a1e346c1418279118902ce0848d890166004422a801d197502ce6938451016621c43a2422b84563962117c109049508ae08481ef03a639346c0824b08ea004461e801d196908560e98215045606d4017422b842a07bc72c81d31cda36047268185805e0614333421583a6064601181908387074c01481c283df0ebc0e9417f82fe092a0e9c0251cc6399c0e581d303de382c0ee850f1afe2dac5b3817f0cde14a4222844f094e12a425285af0b1908061a4835f0dfe1b2c3a981790d4e045c33341ef804a35fc7258e570212143c23a8c3b07ee347c0f1c45107a5074e0128e60839700947318e671cc2143c0e58d1f011605fc46241cf90ea1d0433d832f0dba0cfc705831105f9072e7318e61011605fc0e582ff1c15072e01081c3821207aa0dfc6b507c106d601187348367115469381fb1cd9061e6be800d1871038e10080808167349c6218451053219d424b80f70e8a1bfc79d8cbb08561ddc07180b2830b0a0c0068c3c82ff35fc0068c3a82f73c6c1684033877200ca037c10b02ce12bc03784a10a3e05ec0aec439036901be267806f030d00ce1e483030065054e0728262826304c41f5414980223622093c00b0cdd048622e8cb48163112c3ac40938f1a128c0c0407d88961cca02dc36507a61cc403e4041839a239a01ac3070e7100ce0f182da804b00cc0868033004a397473583e3006a016c6e98041005e022c72880931df20ab469288cf054e11340e7829312ed024e65c83c11b0a05242218449024e0a4414780010d5606247398b7516ee06a40b384a30242046c170832105ca054c3d786d9067e140c7a340418a16349404580411ca1016e01980251cba00d402d8e6b1ca2024c01780b107823be42028d24816319a43a086ed0856199473a40938a163494020c25503aa1cbc39040358066009472e8e6b1882024c01780ad0082394401a8dd3016213fc334866f024e1d042248443051e0a44213842b1b0a021c73980010d562ddc0a783e10946252c08f811b09820b8c0bf41498cd21d0432a8e748127009462080931ba636140068033004a39ac058851d0a3e13fc3348741084e10ac01983dd067a07ba093c4971dd6188c0e5822a8083374c05883e30622202c02089390282049a058c49f03b2128c25e894b1b09025601080b0812702b401940718126127a037c417012900ce0128e6b1cde00cc084832707d2384202ec00d05fd00ce0128e6f1cba39ac0198e6f00de0174737406f87ee3494226806f1ba613143608e7480df3494226822f197203cc728829308b202cc0a4806f00e20e1a0a4cd250227113422b4033804a39747358c410066384408983e91ba5044e28880f30146394419f808919720ae4692844d07a50226288800b049222bc1ae86c90dfe093a019c025188239ac019808881ab131428783a701a902266e98035098a19a43aa84931ce900ce0128c411cd600cc15c8d25089a0e4c6c24033804a310465c800b004a39ac73a850f006619ba02ec1dd1c2100d60068d8480670094735844d0d7a) (ReplayFast.packedGroup 6 0x159479281cd05fe38aa093cca517ea04662af82fe81e3315475a8d9d199e2ebc75b82e31c4e06a418b85150e861ac43648467024e17247a38741023205dc2248443068e19940c28157085a03c2070c05700d605ac070819b1b3e143c06a8d6104fa33dc0c085c306e612f418980a3051618720cdc0e100d6068c75e8cd3037a024c233819a834701ac07081a30022119c2b28f25053a3aea0d1ccd5012631d435e8153992e21ec66840e180ae01ac17184671d6501ae09f805700d6068c0a9803b03e603846d78c190692002c3218daa81c3038433c82bf1db1054e0d1806b045a322c60c823d1ac61af40a9422d80d608b433c80e180220382116c1a300d60efc0fe80cd051d068e0358057020336a466f8ed30eca08b2035c24f04ce01ac0d1810105ce35d2080c24f0022159479281cd05ce04020e6c2d7053a39120d1c06b04ce093c02b8db100ae093c00883e30cda09ec0e6840b1c7d0616008856518ce1ac40a78119035238fa035c24f04ce08c40c2819b00d60a8a0cdc0110aca3c940cd81fd1c021af46aa419b8a6e0a7414b4185849e015c6d8824f00ae3b7402b824f0462353c133801112a61a2c02b824f0d7a37f403485650d62015c127810918ce053c13a811904e6069c43f833f034606140cd4267849e015c1338ce505ce32ac1698c8085cf0efc17f42d397de051c6564267849e015c1188ce505a6099c6488c7101aa1af463f42d399da31ec06a86bd193d099e1338c7d17fe1af423d8ca084cf12a406a850f05d210240f686bd17d107ce66f8ce319c22fe4645851303d9051e28781ec8283131406a86bf195902e614285208157042416f81a3033e0c3403481f280d7035411e8c2080af0494176806b03320a240868167118212cc02b836906e2051c055814080af01ac0cc8289021a059c460812505da015a055c3510155015e259892300ae096c1b3835102820dc202bc12505da04340b384b3028e0dc421b8057017204ba0a3c6bd024a0bb40868167095e12cc24a84d1083a02dc1a88437025e015a05cc0b90616051a0a0c10d01a205041a68069083906f6008800b183d0666178834e820338ac1278e4281c300345fc406b8512088409f812505da0bc40868167095e12cc068836704b602dc1dd80b902020384035880b07360c2c06e82e680d7043406882d304ce037403581bd0056134446840e182ce12cc07081988437112c1968b34815702ac097821a8233046c2fe811885cf00ac03581bc85cb0d4416f42e39b3a004466742d999b200446d142cd9b320044665406384ca1bcc40f841f0dda1f8c04b8062858f36840088cd6854735946d586bd05450afe1a482ee856b309c61786bd180d0aa6006800b191907367658edf049e3b520b2c1cd02c9054e1518dab191633ec14a822d08a6054a151c24f046233fa150c5151e8d0a7e7508ead079634e214ec50f092109f613e8d6081ef114407b42979aae1af4701428f9bee1af46a4427d8d7a35b2115c22b1a1509e61a485150a45098e14988f084570874115821e84c30394149822d08a2098a12ec295103508c61238f410cf608c4480425b825e0a8a12bc5f300460b1c20080b6830b0a140c2424f84fa08b2124c50f1dc908f600581fc80c3099403042318ebe1d8a115c273053d04861158120807b003401e41d383a60f02111c3b30779061e0f183b6827b01c47274003840e000a038c071018502ce09e80b3030d084600d8e5083df042401741ed8e861d5424841eb8a1e095a09ec1b3044605fc088c50f06fa1e8a079c44d0072237c334866f0aae13943a0850106ee0caa02dc44d021a016a061c003075e05fa059c0d102fd023e25180b28007000c08681108007030c001808b039e103c00783f30422091c049867b18da1ddc62c4003811e030c0018d4f08ce351a001c3e3062207b4001813d0589000e18880f308a60a6411881ef1bea37fc0f582df0b76000c19f802f04d60bac395825d0dfd08c6150802f02120b7c19f86da83db0c441f185ad027a3ad2047c0c307c603cc188808f027a16b4127408f862203cc1f1808f000a0b7c19f81ed027a16b40fe8e051bf211f470041ed86220f8c079813d03da16b46f58ebd10f63aba0f6cead04923aea061c0c3075e003c00a808b182d030e0f683af062216b406186251a8507b60f68231062204f4130423183da03cc188828f078e023c002829701320b7c7608ea50c4a0cfc17f802f026e03b466d408f8622023c12d823d04620aa41d1839504f2185a14bc00505be0cfc3a886db1d410a3e7548ecf1d8a37cc14c8669092e191433a81db0e823cec71b86ff19ba04241ea41ed80520c4412d808f1136223c118843303da09e61f382d8812711340494149829232ea138c4c50d4509ae1a58434849f07f46864249889a19f2057c453089a3b5a03fc4ff00021a4424b8f3b01ca03dc0578423039a01fc0d3819e8477143c0e2c6690eaa1d040e281a0846f00540078c16826f019c350843f026e106c24283e0846b145404f422f801e3082115c013002a322a111c01b1cd50856009800f17f507be1fa84670c75073e00a800f1835070615a8e5682ff009400d8e6480e305fc15b8070830f006c737407182fe0424038802f030e3adc7518eb31d560dfc0bd418780e2061c0bf8109005e07040f78da30096027c0e78cd883df)))) (q (q (ReplayFast.packedGroup 6 0x3e402a80da80c300fc0308187013a02fc1fb824b19b63b046d28ecf046a38ca05fc03f030e02ae1258c5f1d82369405d8ece813b00fc0c3824b1d8d018601f809d07ee018405586690eaa092c05f803b1bee09c476c40bf83fa371c6b28e03046a3272055c121002a02ac06a835880c30f94336827b0496018471f8db119ca102c76f409d817e00fc1b1809d0182092c6fb40c1807e0d8c12586751852380c64e86e104820ba413b84a302be084a04ec03f06c6088404e40bf807e0d8c1f882410496339405cc0ed0ece0302050c3f7055502761e8852c8093005c0738ef9019a02e4024824b0cd23b1c6d28ecd1d9e3b043aa829c80930ae477a8065007e10fc02483e1050a1534050809d04e602fc0ce802f049621fc2d6834901b23b82073c03f01d2033407380ef014603c61b5841481cf00fc078818701cd03c601f80e70242004c00a81d3191a0e241ac40e9807e0fdc1b180d7019a039e12582c5073a03662d68e011dc6035476b40d781de028c00f81e106d60ca2066c03f02fd005e00b8151096a1e841ef81b702ea03fc06c4017802e01940868ef7017204341258065021a3bdc350840304a600fc0bf85ad18d638046da8241049902e601f817f001e00541f74017817200fc285802f02fe04340568167002e133c10280d709fe0be407380e9031a00fc0bf82770b5a0332074c0e7021a092c01f83ed02fd039e01f8187024207d40e940b9821a059c25784b3007e0d8c0bf8367016e133c1b8802f017209dc2d6824b019b03ec77140b984960fb2055c1cb0291005e0fb84b3095e005a04bc44b052a02ac37c873904da17e4212408388960f5c39c873d1de63c941f5876b0b45017e00880828033107c13286f30dda006404b805e81573bac77983eb02b6089a048c18b0de61bb400c8107012101ae176834105b50186755824b1da5015e0d8845a803b0be4262801c809306fc1ee40478a2600ea01fc05700d600fc023803700923a8c75085ef05fe0a241664049856e00da023c03f008e015c03580c51d41011e0738047007e01ac024813f18a101266cc8ea9028e3a9a023c03f00ae01ac0628ea2807f01ac02b803f008e00dc08e82f5043e09cc02482b700763684762804b01f6070c08b81ac809321741328037056e0bd410f827310ba08fc08e8289009204cc6d2404980ae012403080b918c5018605d8c2f06de2fda023c05701560184055818f008e02ac01f806b18b63b0c6d0800d00ae07b402586bd019a34fa023c0ab00ae0184023407f8e9e1cf43684047815600fc035818f008e305c03f8289191101fe00582ff1ade1af467c82611b49011e144812301d2318c66e8ed1001a07b433a80470dfe1af46a282930ed201fa074c0bb17ee3184008829d019a1d3c15a827b081502ae05580e780ae031619b840d01ce1e8c06283731172222a055c28900d600fc0558da11d8a3b0c1638def095219a43aa86a7027e227462d81af059102ae09f806b007e02ac05c8c89001619e46d240b98176003433c8ece81572fdc6308c63182e004425482e8807f01ac01f8289027e00dc082811d00ae0adc6d18df105b231741b680e0807f0a2402b8101027e00fc03580570156063c6d140ab80d6015c01f80ab031e336405c8d410d7a38c4024836d1e8d02e602b8cd904c23b1a055c057031e317201fc06b027e015c078803f1b463234055833719f902ae02b82611b6100fe02b80f1007e02e4055403f8552164c2aa859106e603140b183e1080600fc0738df0807f10ac0a7873f0f2e03843a180cd092e19e43a286ff0d621d04345842704ea010c01f82730972174c18e85d504860914235826d04660a34148884911fa18bc0eb40ab80ae02ac6f88c9b1bfe03a42178dc481d3015c084819104560bc407483c3041102ae02b82a90f2e038406684970cf21ac419f868b04ea0a1c07480ab06da0cdc6a740f180ae2fec60d80110cf2319a070c797092e21fc358868b04bd01ae144806a817700343a182e90e82111a03cc2e1059101ae02b806b006e05b442e811d020a08fc03c80bb01c23ac46cd8ccd0076379428980110271038602b806b006e05b408e885d047e01e405d810501c203c40088d9f01aa1c3a078c05700d600dc0b6811d10ba08fc03c80bb020a0bfc0fe8dbe81c3054c66a40bb800e36746678eb705c63aac713857703520c5c0658515038e1db4364828d1a7611043ba817680f301ac17a821f04e6047442e823f006e01e401d80f101c236bc05d868281c301ac01b810505ea087c1398079023a00ec42e823f01e203846718c99017702ec09d40f180ae337c0708da880f301ac17a821f04e6047402b8129006e0414078810f022a01e46bc83e90d1101e606a850f00f2356a08acc9101aa156a087c0f105ea087c139885d047e00dc082811d01c205046498ca102761d8437f40f185ea087c139811d00ae03c46468db31ae6145403cc27901f601e40d640f185ea087c139885d047e047402b80e119d232a428a827901f606b4215810f022a0f7415988be81c300444a986751dd61bfc13f822880d7015c03580e11d563ac46cd8ccd1d5e004425480f10fb200ea078c06b01c203c409f8c5281e301ac0708d9b199a015c75580111d5e0f8c24b847b1bca1af414f40e1827e015c03580e101e2049c0ab8d6d023230520abc01108ce) (q (ReplayFast.packedGroup 6 0x25e01d8096813b034401d80c4812f3a446c78e8d002212a409f8c4908f60d0c6ed8723020601cc035819904b500ee73c803b1c9a00dc749809706921a5a04bc09f013a3124660800b1b1e00dc07087008077027c660827701421bfc137826d1b1e0cfc04f809d1892025c749834900761a5c03482dd05be0bcc17c8319034a05946ed40a1813e330404e88af1891027e350809f081a3a0a04fc09f1d1a077c25186a108060a2429f81d11bb5027e25a81de813b39e40a5809d027e393204ec2831d0602747468cc1002603b419f80a303fa376a04ec087056101166c7810d19820cf40b3812500d6128c259819306ce0b84178825b01fa02dc01d851f06a20112039c30d00e5026e22f8e86812f0dd4747408f811e3a0c2288e86811f114c2268e8e811b0094725404583ce067a018c0bd05aa0c4416d803105bd000669a8d2d000234bc0888cf5008a30140068d2d000234bc69583831a61011669a80011a5e07ac6964035806a02340224035806a019603280c2806b00d4000408d811a000406880071a6e043469e88fb102a12f427f8f071a71023609680c2808b023401f8d3304a23034022800d1a010116046803f1a6605f40148d43008a34340fe80651aa102360468d430166340400a8d4b08ce3552046cd4b0166340400a8d5901a202a46a8407382120b92000c10d19ea01cc60282391a0e003400086ab1a520234059818902ce023c699408d801a000435580e102ce0cfc25189450f5d01ce0398075827e02ca039c18903e1019605e8311070a00c4405404182d20cd419c821c807b0da40b381ff07b9008e01f81f90082031c141840d0082019403982410d42025c76d8ced079a125c2b287410d161ac40468e05029e00f40728d590046095c17d82a50882128c21280750235023676d840d01a23b841ab808d04b1025e2d6804080e7010414185ad18dd019600a822e80c3309435e8c2c80b700546cb40579d221d4474f404d81ea019428a834900c1001e003843b00ae012c0038283007e0d8c02d824100e601341d5837b18f101ce02d82410b5a008c04b822501020bec20084bd0ae201cc6da8ed71dc6143c0754097804600fc1b1808105f610042b8807306f633aa02dc03f06c6016c1d5837b1815016e2d6803f06c6008c04082fb080215c402d8073881a04d41ec82a50b8a104c05b405b98ca038c6374057800e012c02b843b000d015e141805701a208542d6803f00b609040fc8c6880b7034412e80ca80af008c2d680d100ae08fc120820d11da319c79082fb0bca1be4220830880af015c11280d1007e10f202bc0d1042a3394026c2b70171012e01f80b2808300fc0d94017897a0152003c03f000e02cc00b810d00ae0104025804d1a7e36847628293002a0862026c03f009a02ca02bc109020a043401f80b300b6015c6a68d471a1233ec02381e480b700fc059805b0536113437586ff08ae2404105876280b70414084810d007e02cc039805b002a33f468180d519dd016e33a866d0dfe09ec39d809700b634642d38d0e812f354c0ea862c80e70414086803f01660f6c039870719fa169c6774073807e02cc1ed866d0e76119c086807300b6355a039cd5318ee08d43164017807e001c059801700e6025c04d809d1b41026e01f80b3012e026c01f80b3013e368c107843f02960bfc1f08c171ade090403381371dfa09cc0b9860508c5027e01f80b3013b00541d5409b83c60eaa04bcd3f1a8233e46a280bb03d6301a039c03f016601cc12a820f0ce901ce0c48d43006b00fc2d680b2802f001c00b803f016600d402b803f0166340c00a837b1aad00d601f80b3006a015e10783aa806b00fc01a8cfd19f603540e88cee806b00d401f80b3002a015c12586690e82352402dc44705d1015e036803f016608846a386a10296100c6048d4f054e0ab412e8241042e112c0b0899d0b6a278201ac03f01660f6c01a824b1a9100d601f80b307b608ec01f80b318ee0b2c6a78225019e090421586ed1811005e01f80b3006a005c0c483650e6216b435080af0be9005e0c4803f016616b400b801506f6355201ac03f0166088401a805b0b5a0a9c156818905263384057827706f20ed44da823f00e6319201ac03f016616b40c4803f016631ec13181da802f36b402d8d00800f033401a8017000e0104025804d1b423b1400a86671d81013617f8015046e07ac6d3404b82120132020c10900963afc6d18e311d96005404f86690cea19b466c87410dfe09ec0ea40078212041401f8097005e015c00381fd06f637da003c109000a001c00a83f302421a0c6d780f5098a011c1a48f3100820eb202bc03f03de0bfc08281dd00ad025e084803f005e026c04b86690cea19b41bd87410dfe09ec6d88edf085e07546724097812e0f9204dc5cd1da63b5400a8666812f073c00a80971b61018604d81a702f206b436482730e7a080202ac01f06b60b7c0a685ff03d20d4a026c03f005d011e2878046809303bc05180d701e100d600b8049019a013415c8ef900aa1a842018035046e02aa01ac0570a5a01846b28d631ace00d41244061849637dc70180bb1851015e007801507e6303c06a8c2080ab073c350840307e2090412584971b620c8c6fe404d8586018407783130146007c05082f301920d4c026846f072e186c069816909b6015402b80dc80ab) (ReplayFast.packedGroup 6 0xfc46d800e809b00fc0188e768097009402e404385f205640214031804a00c4038403d804a367201ac03f0445000e0018000804b021c012800700ca005c2d6803500ca00940038289042100d601a8065004a001c046403580ca0094003803b007a00d40258cc4806b00d4012800700ca00340268e1d127e10846c9404d80ca0094003803b007a012e0258054806b24f4039812f015e087a012c065006a00946c58e490512049465e805b05c2128c25984af009a311416780fd1bae385403b80b0809b009401a813f1c9100d6043803d006a02142d68eb900aa3aba01ac025011602ea012c06305f200fc01e80250b5a028402680871d7a3ae404f814b0dd63abc1118f1f02f600d404c8e2a814300fc01e81950049027e785872f007e00f401285ad1d72086c757406380fe0d840438063016d00f6043803d007e034400381c0807b019404f80d11b1a02b46ec8289197e04fc01e8125188e385c1708430813f122c05d80b8811b0344046404189e6010203bc4d10a3e0762031c3050c4e025202ac44b0cde01dc2f84011848e004433440198032018a002c00500a901ae002806a813b00140d24099800a0fda04bc00507f9025600280988113001415c407f800a0d6a03ec005059101e6002826880bf001416e405b800a059a029c0050285009e00282de801b0024043801700be04fc0138de30012313c6cb800d00f1009e002803b00120344745805b00020ae42038026801301f472a805300123a2a029c07d1caa00ec09f8e9900b6014c0008de301121af420382ff1c4101f674c803b011e3a2c02d8001011233246cb807f1d0209dc03e407f9d3200ec0478e8b00b600040448cc900a6378c627807f0d7a3882047c06700dd0166047805880cb02540324045807e0112044c0051e120ae474580531bc501fe74081ab0e8220ac220838b1d16014c04482811bc501f600283f70dda3884391842b0b963ca202dcd97089a016c2368cc880b7113402d845680f300ec0688e8b00f2112c74e402781a2009a02dc28900b6395203cc00500a63a64160803a80a7014c15e8cc880a7014c03c8e5480a708f40294079847a313c26280130f0e1f8a013ce8b0076119c74e4009878600140688e9900120f1401b8027189e005c6f18d970f2e12a43588079023d00de002803680bf16b472a405d80e2392a029c13f189d01360438c56809704fc0084005821a001405f80530096041408482b7009a375c70a8e77098a00ec03e8e7c809b012c01d8109056e012c0268e1700a604146de80d51c41013615b8053009601346c6803b1d16003c65f840b04f61b2403f404d8096013401d804b0df6014c262807d1b250136029804b020a017c04b8c950076378c02e8831009a372c00a83cf1a0d017602e8c24812f017c02581050076378c6ef82d10d9a102a02fc053098a012c01d851108ca1974215874d014e0f72029c04b017a014c08687191b22017c09e8015012d017e050823f021a1c646c881051bba0304625809d001a087c06f849704e6330c345805f0352010c21581b9013d030613280a1821a3644050813d002a1c6404bc6690cea19b43a086ff04f63a6401d834903aa025a050c10d0e3204146ee821d013a0282029c10d00a502fe0be8070817b04340258e7b00a70b54038404b821a001401f80070096192c75b837f1d563acc0bd80531d45012e01f8109005e0014029804b000e088408282ff1bca07f4055404b8096001c00a8d9b0096001c00a8d9f03d60212007ce8b017e02f41448e4b001e3a1401d81df09460ba205fc2890176392a05ec14b188d02ee043806e80f701bc725403d8216059c6c684a3007a311c0cb8dd9010e005c1cf82cf1c960b84092403d821601ec25981bb007902e609e80d11c95004600883b0816f00fc17b40af821a059c25984af127a02bc186880b0732187426780b186ce02da057c2f104b50046006801117e502ae01d80071d41028609f8c4a813f053c46e8796813b0b846c882cf094605bc6c8800d092e1a2c2b286b10cda1cec13a83e104e610ac01d8e7b084e05c443f4033820a00ca04bc071027a03b4661408d802e16b4046409180760444740406f8b5a005a033c20703f1005e74d803b002e394c04b8c4d001e0244744806700de3a5c0fd81b50001024600b8e530122003c626809780de3a5c03381dd00750246033806f1d2e02c401d406f802e394c0378cc7002603447448467007501be0688e89002e394c01d844b02963134007845680cf387c0338de10122077c35084a308061034744853f00de3a5a048ccc7002e394c74f801300ce378470f810901223a5c04b8e89015200ea04bc3890075024600b8e530026034474484690075019e70f80171ca639fc04880010532063c744803b00ce331c0c1867b048d019e0008e8908a639fc081806704d61cac0984091802e035a02bc29901ed005e74f80570002005c74b80d11d1200ec2258091189a0e4c6ca40919cfe00ec0688e890a16387c16883490a2a1cf43648d951e4e013466340179b2a00ec74f80570002024474480d5089637843608313020a005a048c2830322313402e8e1e80af015c74b803b01a23a242298d9508ae00340088c4d0122331a02bc13f189a015c0068d9480770114726803b0561011604e80450512025c660409d813a3a0a022c2890089))) (q (q (ReplayFast.packedGroup 5 0x3c6c584a9008a006c01f844b010614140098e148037001400d4015800a397401f8e7c800b009410380710006009c01a8005003a008c054801507861e041a184bd09fe011c3d18f5b0102080c03c401d804a081c0388003000a07440078027006a0074015801506aa3792015c025040e01c40018005004e00d406a804a803b0014007801d1d620e2475d4005805a009462a8005007a16b40158eb4805b009410380710006009c01a82830dda3aac007842b06623aca002c025040e00f40168d3b1bce3adc0138ccf0146012419f80050132389c15083fa800b0c4c00284cd006603bc17980a3003e0aac0b4838e805b009410380710006009c6f38eb7175e00d4016818f001e03cc755402b804a081c03880030482189405a840300860252013c6a1004e16b40ef84a30d42100c0158089007201b40ae802e8073009475a853f1bd500be25181350c4a0aec17c802f0a7e37b46f28de903423cb4192402f804a081c0388003012e3aac7598241064a3cdc114402b804a077c25186a1080600e4017841f07c6081c03883a1009a00aa01cc41f010900be103802f007214a41a180471d6100e60128d3b00723aaa025c3831bd1007610381d11bd9005601284a3040e01c46cd84a91d5e1f8c62981d103f2189405a8de5001e0254201801c80271af46eb400380a2005402585ad002e00ec047800f0026081c31281fd000600bc02a80a3062601fc1c640559bae325411a800c8007004c02880150076023c007800d012607ac00182ab0706377a028c03b011e003c0098d930712357c026c20703a1012e01d808f001e004c103804b1b260e240e88d5e8097004c00a803b011e003c35081df0806128c01c853f001a000c0d080890e9a377c7798324802700ec0128e9500261a84201843f1b2200543348731064a1e8c0074027881a003a009c025198601bc0098067001d004e012801308ce3a52007c025009a01c402e8e770096003c02a805102aa009a028c02500ba01340388e770096016c742800d001e015428782770006016404d8050804f0094031804d00e2017473b804b00b63634006800f00aa08d4017802705f2017c179806901320c6404e8c4702ca3762031c025009a01c403d805d80ba01340038e5680bb001c75080251d523a8c287800f00aa004c0e2400f804a003c751805b1d52143c02e8d99002a05140ef400f800e003a02ec04d0165003e012804d00e2003a02dc025009a01c40554055804a332c0268071000e32fa026c055007e01340188cbe809b00940268031007e363409f8c4700fa0b847428037002e12a41678dd9014601ac178825b00120d440e48e1680ab) (ReplayFast.packedGroup 3 0x4ac03e82ed05e2028c189804104b60e5c029400d816600fc0188011002e01d40008013001e002c022800d01aa01840a38d5e802300dc059400181660a24059803f00620004009800f008a00640084013804a002c0598031008a00fc088800880170094059803f0062002c1448cc28017009400280b3007e00c474a813f1896002c022805700020cdc233800e800f001c002c0250026005462a80051cb600fc73d817d00520084144800f1a76333c755800b022500560128013000a396c01f82511cf5004e0188005002602940598019007e311401d8289197a02440058113001d004e00a801b007e00dc0008017066e)) (q (ReplayFast.packedGroup 1 0x2cc018803f0022005c0068009000a002c0598031008a1d843cd86ff0a2200fc09d83490cbe18dc31a82af009e17dc3c6400d80ea0004059800d003e) (ReplayFast.packedGroup 0 0x70062000c0128001014a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26615 : (runProg 6 (evenMask 217) (s26615,get4 s26615 0) p26615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h66 h74 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u121 := (R u123 (R u113 (R u89 Z2934 89) 113) 123)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u117 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u121 121)
  have u119 := (R u118 (R u117 (R u113 Z2708 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2712 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2713 113) 117) 118)
  have u85 := (R u118 (R u117 (R u113 Z2714 113) 117) 118)
  have good : Claims4 f s26615 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4794,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5686,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6731 u74 74),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z2985,(R Z7392 u119 119),Z2985,Z2985⟩⟩,⟨⟨(R Z270 u5 5),Z4945,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1133,(R Z6016 u119 119),Z1133,Z1133⟩,⟨(R u112 Z2070 112),(R Z6902 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3335,(R (R Z7577 u85 85) u125 125),Z3335,Z3335⟩⟩,⟨⟨Z405,Z5055,Z405,Z405⟩,⟨(R u89 Z1388 89),(R (R Z6186 u74 74) u85 85),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2303,(R Z7050 u74 74),Z2303,Z2303⟩,Z3525⟩,⟨⟨Z647,Z5265,Z647,Z647⟩,⟨(R u32 Z1573 32),(R Z6401 u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2460 48),(R (R Z7207 u74 74) u101 101),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,Z5744,Z936,Z936⟩,⟨(R u116 Z1863 116),(R (R Z6763 u74 74) u125 125),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z3077 u52 52) u59 59),(R Z7422 u125 125),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨(R Z298 u66 66),Z4969,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1180,(R Z6054 u85 85),Z1180,Z1180⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6931 u125 125),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3393,(R (R Z7652 u85 85) u101 101),Z3393,Z3393⟩⟩,⟨⟨(R Z484 u9 9),Z5088,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1425 32),(R Z6245 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2342 u101 101) u125 125),(R Z7087 u101 101),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z3618⟩,⟨⟨Z668,Z5353,Z668,Z668⟩,⟨(R u96 Z1606 96),(R Z6458 u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2481 112),(R (R Z7257 u74 74) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3874⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4912,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z992,Z5849,Z992,Z992⟩,⟨Z1977,(R Z6802 u119 119),Z1977,Z1977⟩,⟨(R Z3182 u54 54),Z7471,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z332,Z4991,Z332,Z332⟩,⟨(R u96 Z1229 96),Z6106,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2198,(R Z6963 u101 101),Z2198,Z2198⟩,⟨Z3437,(R (R Z7772 u101 101) u119 119),Z3437,Z3437⟩⟩,⟨⟨Z557,Z5145,Z557,Z557⟩,⟨Z1475,(R Z6302 u85 85),Z1475,Z1475⟩,⟨(R u112 Z2375 112),Z7138,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3670⟩,⟨⟨Z706,Z5473,Z706,Z706⟩,⟨(R u96 Z1648 96),(R Z6569 u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7298,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z4738⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4929,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u116 Z1028 116),Z5958,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z2027 u101 101) u119 119),Z6853,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7531 u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z352,Z5018,Z352,Z352⟩,⟨Z1307,(R Z6153 u119 119),Z1307,Z1307⟩,⟨Z2242,(R Z7013 u101 101),Z2242,Z2242⟩,⟨Z3495,(R Z7831 u125 125),Z3495,Z3495⟩⟩,⟨⟨(R Z612 u74 74),Z5195,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1531 32),(R Z6353 u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2408 48),(R (R Z7176 u74 74) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3739⟩,⟨⟨Z761,Z5562,Z761,Z761⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z6697 u119 119) u125 125),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7329,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4808,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z894,Z5701,Z894,Z894⟩,⟨(R u98 Z1845 98),Z6741,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7399 u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z276,Z4949,Z276,Z276⟩,⟨(R u118 Z1140 118),Z6030,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2076 112),(R Z6908 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3351,Z7602,Z3351,Z3351⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5059,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1397 89),(R (R Z6202 u74 74) u101 101),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2308,(R Z7060 u101 101),Z2308,Z2308⟩,Z3533⟩,⟨⟨Z652,Z5280,Z652,Z652⟩,⟨(R u32 Z1578 32),Z6414,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2467 48),(R (R Z7214 u74 74) u125 125),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4889,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5785,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6775 u119 119),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z3092 116),(R (R Z7430 u85 85) u119 119),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z309,Z4973,Z309,Z309⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z6070 u101 101),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2146,Z6939,Z2146,Z2146⟩,⟨Z3399,(R (R Z7659 u85 85) u125 125),Z3399,Z3399⟩⟩,⟨⟨Z531,Z5097,Z531,Z531⟩,⟨(R u32 Z1432 32),Z6258,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2347 u101 101) u125 125),(R Z7095 u85 85),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,Z3644⟩,⟨⟨Z676,Z5376,Z676,Z676⟩,⟨(R u32 Z1629 32),(R (R Z6464 u85 85) u101 101),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2485 112),(R (R Z7265 u74 74) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3878⟩⟩,⟨⟨⟨Z173,Z4917,Z173,Z173⟩,⟨(R Z1014 u52 52),Z5865,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1988,(R Z6810 u101 101),Z1988,Z1988⟩,⟨Z3225,(R Z7489 u85 85),Z3225,Z3225⟩⟩,⟨⟨Z336,Z4995,Z336,Z336⟩,⟨(R u96 Z1238 96),Z6113,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u123 Z2218 123),(R Z6970 u125 125),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3446,Z7779,Z3446,Z3446⟩⟩,⟨⟨Z562,Z5157,Z562,Z562⟩,⟨Z1486,(R Z6318 u101 101),Z1486,Z1486⟩,⟨(R u112 Z2385 112),(R (R Z7148 u101 101) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3680⟩,⟨⟨Z721,Z5499,Z721,Z721⟩,⟨(R u96 Z1652 96),Z6574,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u118 (R u117 Z2768 117) 118),Z7304,(R u118 (R u117 Z2768 117) 118),(R u118 (R u117 Z2768 117) 118)⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4933,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1044,Z5966,Z1044,Z1044⟩,⟨(R u48 Z2038 48),Z6866,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3319,(R Z7539 u101 101),Z3319,Z3319⟩⟩,⟨⟨Z359,Z5030,Z359,Z359⟩,⟨(R Z1328 u25 25),(R Z6168 u125 125),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u48 Z2254 48),(R Z7021 u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3503⟩,⟨⟨(R Z617 u74 74),Z5203,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1535 32),Z6366,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2428 112),(R Z7188 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3760⟩,⟨⟨Z767,Z5580,Z767,Z767⟩,⟨(R (R Z1787 u3 3) u33 33),Z6713,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R Z2865 u52 52),(R (R Z7339 u85 85) u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u50 Z902 50),Z5712,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u116 Z1850 116),(R Z6750 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u123 Z3035 123),(R Z7407 u119 119),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z283,Z4956,Z283,Z283⟩,⟨Z1159,Z6038,Z1159,Z1159⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6916 u74 74) u125 125),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3372,(R Z7609 u101 101),Z3372,Z3372⟩⟩,⟨⟨Z471,Z5065,Z471,Z471⟩,⟨(R u123 (R u89 Z1401 89) 123),(R (R Z6218 u74 74) u119 119),(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2313,Z7068,Z2313,Z2313⟩,Z3575⟩,⟨⟨Z657,Z5303,Z657,Z657⟩,⟨(R u32 Z1582 32),(R Z6420 u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2473 112),(R Z7220 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3862⟩⟩,⟨⟨⟨Z153,Z4903,Z153,Z153⟩,⟨Z970,Z5813,Z970,Z970⟩,⟨(R Z1946 u34 34),(R Z6785 u101 101),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z3121,Z7454,Z3121,Z3121⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4978,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1206 32),(R Z6086 u119 119),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2165,(R Z6947 u85 85),Z2165,Z2165⟩,⟨Z3417,(R (R (R Z7666 u85 85) u101 101) u125 125),Z3417,Z3417⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5106,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z6266,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2351 48),(R Z7103 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3651⟩,⟨⟨Z681,Z5417,Z681,Z681⟩,⟨(R u32 Z1637 32),(R (R Z6478 u85 85) u119 119),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u116 Z2671 116),(R (R Z7274 u74 74) u119 119),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3882⟩⟩,⟨⟨⟨Z177,Z4921,Z177,Z177⟩,⟨Z1018,Z5872,Z1018,Z1018⟩,⟨Z1993,(R Z6820 u85 85),Z1993,Z1993⟩,⟨(R Z3236 u59 59),(R Z7497 u119 119),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z343,Z5000,Z343,Z343⟩,⟨(R u96 Z1247 96),(R Z6122 u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2228,(R (R Z6978 u85 85) u119 119),Z2228,Z2228⟩,⟨Z3452,(R Z7795 u125 125),Z3452,Z3452⟩⟩,⟨⟨Z568,Z5178,Z568,Z568⟩,⟨(R u89 Z1504 89),(R Z6334 u119 119),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2389 112),Z7155,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3703⟩,⟨⟨Z737,Z5508,Z737,Z737⟩,⟨(R u96 Z1656 96),(R Z6601 u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u118 Z2775 118),(R Z7312 u101 101),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z4750⟩⟩,⟨⟨⟨Z260,Z4937,Z260,Z260⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z5981 u85 85),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2045 48),(R Z6884 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3323,(R Z7551 u125 125),Z3323,Z3323⟩⟩,⟨⟨Z378,Z5035,Z378,Z378⟩,⟨(R u89 Z1338 89),(R Z6175 u74 74),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2273 112),(R Z7038 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3510⟩,⟨⟨Z628,Z5214,Z628,Z628⟩,⟨(R u96 Z1549 96),(R Z6372 u101 101),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2432 112),(R (R Z7194 u74 74) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3764⟩,⟨⟨Z774,Z5603,Z774,Z774⟩,⟨Z1796,Z6717,Z1796,Z1796⟩,⟨Z2958,Z7363,Z2958,Z2958⟩,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z5730,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u98 Z1857 98),(R (R Z6756 u74 74) u101 101),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),(R Z7415 u101 101),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z293,Z4961,Z293,Z293⟩,⟨Z1164,Z6048,Z1164,Z1164⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6924 u101 101),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3384,(R Z7617 u125 125),Z3384,Z3384⟩⟩,⟨⟨(R Z480 u9 9),Z5070,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1413,Z6234,Z1413,Z1413⟩,⟨Z2318,(R Z7081 u125 125),Z2318,Z2318⟩,Z3614⟩,⟨⟨Z664,Z5309,Z664,Z664⟩,⟨(R u96 Z1602 96),Z6440,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2477 112),(R (R Z7229 u74 74) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3870⟩⟩,⟨⟨⟨Z159,Z4907,Z159,Z159⟩,⟨(R (R Z985 u81 81) u115 115),Z5831,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u98 Z1963 98),(R Z6794 u85 85),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3165,(R Z7461 u101 101),Z3165,Z3165⟩⟩,⟨⟨Z328,Z4982,Z328,Z328⟩,⟨(R u32 Z1216 32),(R Z6098 u125 125),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u98 Z2179 98),(R Z6955 u119 119),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3427,(R (R Z7682 u85 85) u119 119),Z3427,Z3427⟩⟩,⟨⟨Z544,Z5137,Z544,Z544⟩,⟨(R u96 Z1456 96),(R Z6290 u125 125),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2361 48),(R (R Z7110 u85 85) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3663⟩,⟨⟨Z694,Z5430,Z694,Z694⟩,⟨(R u96 Z1644 96),(R Z6484 u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7291 u74 74) u125 125),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z4734⟩⟩,⟨⟨⟨Z187,Z4925,Z187,Z187⟩,⟨Z1023,(R Z5907 u85 85),Z1023,Z1023⟩,⟨Z2021,(R (R Z6828 u85 85) u125 125),Z2021,Z2021⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7504 u85 85) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z348,Z5006,Z348,Z348⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z6137 u101 101),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u123 Z2232 123),Z7002,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3460,(R (R (R Z7814 u101 101) u119 119) u125 125),Z3460,Z3460⟩⟩,⟨⟨Z588,Z5186,Z588,Z588⟩,⟨(R u32 Z1521 32),(R Z6346 u125 125),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2403 48),(R Z7171 u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3710⟩,⟨⟨Z742,Z5540,Z742,Z742⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6617 u101 101),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2795,Z7323,Z2795,Z2795⟩,Z4757⟩⟩,⟨⟨⟨Z265,Z4941,Z265,Z265⟩,⟨Z1103,(R Z5998 u101 101),Z1103,Z1103⟩,⟨(R u112 Z2061 112),(R Z6897 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3327,(R (R Z7570 u85 85) u101 101),Z3327,Z3327⟩⟩,⟨⟨Z386,Z5049,Z386,Z386⟩,⟨Z1360,(R Z6180 u74 74),Z1360,Z1360⟩,⟨(R u112 Z2285 112),(R Z7044 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3519⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5257,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),(R Z6388 u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2436 112),(R (R Z7201 u74 74) u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3825⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5649,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6723 u101 101),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u50 Z2964 50),(R Z7374 u101 101),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5692,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,Z6734,Z1818,Z1818⟩,⟨Z2988,(R (R Z7394 u119 119) u125 125),Z2988,Z2988⟩⟩,⟨⟨(R Z272 u5 5),Z4946,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u118 Z1134 118),Z6020,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2071 112),(R Z6903 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3337,(R Z7597 u101 101),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z443 65),Z5056,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u89 Z1389 89),(R (R Z6188 u74 74) u85 85),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2304,(R (R Z7052 u74 74) u125 125),Z2304,Z2304⟩,Z3528⟩,⟨⟨Z648,Z5266,Z648,Z648⟩,⟨(R u32 Z1575 32),(R Z6402 u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2462 48),(R Z7208 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z941,Z5745,Z941,Z941⟩,⟨Z1873,Z6765,Z1873,Z1873⟩,⟨(R Z3078 u52 52),(R Z7425 u85 85),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z299 u66 66),Z4970,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1195 u85 85),(R Z6056 u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2136,Z6932,Z2136,Z2136⟩,⟨Z3394,(R Z7653 u85 85),Z3394,Z3394⟩⟩,⟨⟨Z512,Z5091,Z512,Z512⟩,⟨(R u32 Z1426 32),(R Z6246 u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2343 u101 101),Z7088,(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3619⟩,⟨⟨Z669,Z5362,Z669,Z669⟩,⟨(R u96 Z1607 96),(R Z6460 u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2482 112),(R Z7258 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3875⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4913,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z995,Z5852,Z995,Z995⟩,⟨Z1978,(R Z6805 u125 125),Z1978,Z1978⟩,⟨(R Z3184 u54 54),(R Z7483 u119 119),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z333,Z4992,Z333,Z333⟩,⟨(R u96 Z1232 96),Z6108,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2202,Z6964,Z2202,Z2202⟩,⟨Z3441,(R Z7773 u101 101),Z3441,Z3441⟩⟩,⟨⟨Z559,Z5146,Z559,Z559⟩,⟨Z1476,(R Z6304 u85 85),Z1476,Z1476⟩,⟨(R u112 Z2376 112),Z7142,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3672⟩,⟨⟨(R Z718 u74 74),Z5484,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1649 96),(R Z6570 u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u118 (R u117 Z2762 117) 118),(R Z7299 u101 101),(R u118 (R u117 Z2762 117) 118),(R u118 (R u117 Z2762 117) 118)⟩,Z4740⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4930,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1029,Z5960,Z1029,Z1029⟩,⟨(R Z2028 u119 119),(R Z6855 u125 125),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7532,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z353,Z5019,Z353,Z353⟩,⟨Z1323,(R Z6154 u119 119),Z1323,Z1323⟩,⟨(R u48 Z2243 48),(R (R Z7015 u101 101) u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3498,(R (R Z7850 u119 119) u125 125),Z3498,Z3498⟩⟩,⟨⟨(R Z613 u74 74),Z5196,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1532 32),(R Z6354 u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2409 48),(R (R Z7180 u74 74) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3756⟩,⟨⟨Z763,Z5564,Z763,Z763⟩,⟨Z1765,(R (R Z6698 u119 119) u125 125),Z1765,Z1765⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7331 u125 125),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4812,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,Z5704,Z895,Z895⟩,⟨(R u98 Z1846 98),(R Z6744 u119 119),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7402,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z277,Z4950,Z277,Z277⟩,⟨(R Z1142 u85 85),(R Z6034 u74 74),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2083,(R (R Z6909 u74 74) u101 101),Z2083,Z2083⟩,⟨Z3352,(R Z7604 u125 125),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z450 65),Z5062,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u89 Z1398 89),(R (R Z6203 u74 74) u101 101),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2310,Z7061,Z2310,Z2310⟩,Z3540⟩,⟨⟨Z653,Z5288,Z653,Z653⟩,⟨(R u32 Z1579 32),Z6416,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2469 48),(R (R Z7215 u74 74) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3859⟩⟩,⟨⟨⟨Z139,Z4896,Z139,Z139⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5788,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1924,Z6779,Z1924,Z1924⟩,⟨Z3108,(R Z7431 u85 85),Z3108,Z3108⟩⟩,⟨⟨Z310,Z4974,Z310,Z310⟩,⟨(R Z1199 u119 119),(R Z6072 u101 101),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2158 u34 34),Z6943,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3412,(R (R Z7660 u85 85) u101 101),Z3412,Z3412⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5100,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z6260,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2348,Z7098,Z2348,Z2348⟩,Z3645⟩,⟨⟨Z677,Z5379,Z677,Z677⟩,⟨(R u32 Z1630 32),(R Z6465 u85 85),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2487 112),(R (R (R Z7268 u74 74) u101 101) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3879⟩⟩,⟨⟨⟨Z174,Z4918,Z174,Z174⟩,⟨(R Z1015 u52 52),Z5868,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1989,Z6811,Z1989,Z1989⟩,⟨Z3226,Z7492,Z3226,Z3226⟩⟩,⟨⟨Z340,Z4996,Z340,Z340⟩,⟨(R u96 Z1241 96),Z6114,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u123 Z2223 123),(R Z6973 u85 85),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3447,(R Z7781 u125 125),Z3447,Z3447⟩⟩,⟨⟨Z563,Z5160,Z563,Z563⟩,⟨(R Z1488 u25 25),(R Z6320 u101 101),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2386 112),(R Z7149 u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3683⟩,⟨⟨(R Z723 u74 74),Z5501,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1653 96),(R Z6586 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u118 (R u117 Z2769 117) 118),Z7307,(R u118 (R u117 Z2769 117) 118),(R u118 (R u117 Z2769 117) 118)⟩,Z4746⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4934,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5974,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u48 Z2039 48),(R Z6878 u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3320,(R (R Z7542 u101 101) u119 119),Z3320,Z3320⟩⟩,⟨⟨Z360,Z5031,Z360,Z360⟩,⟨Z1333,(R Z6170 u74 74),Z1333,Z1333⟩,⟨(R u48 Z2259 48),(R Z7031 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3505⟩,⟨⟨Z618,Z5208,Z618,Z618⟩,⟨(R u96 Z1546 96),Z6367,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2429 112),(R Z7189 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3761⟩,⟨⟨Z771,Z5583,Z771,Z771⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6714 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7340 u85 85),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4822,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z904 u17 17),Z5720,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u116 Z1852 116),(R Z6751 u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u123 Z3044 123),(R Z7410 u125 125),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z287,Z4957,Z287,Z287⟩,⟨Z1160,Z6040,Z1160,Z1160⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6917,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3375,(R (R Z7611 u101 101) u125 125),Z3375,Z3375⟩⟩,⟨⟨Z472,Z5067,Z472,Z472⟩,⟨(R u123 (R u89 Z1402 89) 123),(R (R Z6220 u74 74) u119 119),(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2314,(R Z7074 u101 101),Z2314,Z2314⟩,Z3589⟩,⟨⟨Z658,Z5304,Z658,Z658⟩,⟨(R u96 Z1599 96),Z6422,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2474 112),(R (R Z7223 u74 74) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3863⟩⟩,⟨⟨⟨Z154,Z4904,Z154,Z154⟩,⟨Z979,Z5815,Z979,Z979⟩,⟨(R Z1948 u54 54),(R Z6789 u119 119),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7457 u119 119),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4979,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),(R Z6088 u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u98 Z2167 98),Z6950,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3422,(R (R Z7669 u85 85) u119 119),Z3422,Z3422⟩⟩,⟨⟨Z539,Z5107,Z539,Z539⟩,⟨(R u96 Z1450 96),(R Z6278 u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2352 48),Z7104,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3654⟩,⟨⟨Z689,Z5422,Z689,Z689⟩,⟨(R u32 Z1639 32),(R (R Z6480 u85 85) u119 119),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u116 Z2672 116),(R (R Z7277 u74 74) u125 125),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3884⟩⟩,⟨⟨⟨Z184,Z4922,Z184,Z184⟩,⟨(R u116 Z1019 116),Z5875,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1996,(R (R Z6821 u85 85) u101 101),Z1996,Z1996⟩,⟨(R (R Z3261 u119 119) u125 125),Z7498,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z344,Z5001,Z344,Z344⟩,⟨(R u89 Z1281 89),Z6133,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u123 Z2229 123),(R Z6979 u85 85),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3454,(R (R Z7799 u101 101) u119 119),Z3454,Z3454⟩⟩,⟨⟨Z569,Z5183,Z569,Z569⟩,⟨(R (R Z1516 u85 85) u125 125),(R Z6336 u119 119),(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u112 Z2390 112),(R Z7157 u125 125),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3704⟩,⟨⟨Z739,Z5531,Z739,Z739⟩,⟨(R u96 Z1657 96),(R (R Z6613 u101 101) u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 Z2776 118),(R Z7316 u119 119),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4751⟩⟩,⟨⟨⟨Z261,Z4938,Z261,Z261⟩,⟨Z1095,(R Z5982 u85 85),Z1095,Z1095⟩,⟨(R u48 Z2048 48),Z6887,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3324,(R Z7561 u119 119),Z3324,Z3324⟩⟩,⟨⟨Z379,Z5036,Z379,Z379⟩,⟨(R u89 Z1340 89),(R Z6176 u74 74),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2275 112),(R Z7039 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3512⟩,⟨⟨Z634,Z5217,Z634,Z634⟩,⟨(R u96 Z1556 96),Z6373,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2433 112),(R Z7195 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3780⟩,⟨⟨Z775,Z5624,Z775,Z775⟩,⟨Z1798,Z6718,Z1798,Z1798⟩,⟨Z2959,(R Z7369 u125 125),Z2959,Z2959⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5731,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u116 (R u98 Z1858 98) 116),(R Z6757 u74 74),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u123 (R Z3050 u115 115) 123),Z7416,(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨(R Z294 u66 66),Z4966,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1165,Z6050,Z1165,Z1165⟩,⟨(R Z2131 u97 97),Z6925,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3385,(R Z7627 u119 119),Z3385,Z3385⟩⟩,⟨⟨(R Z481 u9 9),Z5071,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1414 32),Z6238,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2319,Z7082,Z2319,Z2319⟩,Z3615⟩,⟨⟨Z665,Z5312,Z665,Z665⟩,⟨(R u96 Z1603 96),(R Z6446 u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7230 u74 74) u85 85) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3871⟩⟩,⟨⟨⟨Z161,Z4908,Z161,Z161⟩,⟨(R (R Z986 u81 81) u115 115),Z5833,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6797,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R Z3179 u54 54),(R (R Z7464 u101 101) u119 119),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z329,Z4983,Z329,Z329⟩,⟨(R u32 Z1218 32),(R Z6100 u125 125),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2185 u74 74),(R Z6958 u125 125),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3430,(R (R (R Z7684 u85 85) u119 119) u125 125),Z3430,Z3430⟩⟩,⟨⟨Z545,Z5139,Z545,Z545⟩,⟨(R u96 Z1457 96),Z6298,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2362 48),(R Z7111 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3665⟩,⟨⟨Z695,Z5453,Z695,Z695⟩,⟨(R u96 Z1645 96),(R (R Z6489 u85 85) u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7293,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z4735⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4926,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u116 Z1024 116),Z5919,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z2024 u101 101) u119 119),(R Z6848 u101 101),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7505 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z349,Z5007,Z349,Z349⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),(R Z6138 u101 101),(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R u123 Z2234 123),(R Z7005 u119 119),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3462,(R (R Z7816 u101 101) u125 125),Z3462,Z3462⟩⟩,⟨⟨Z590,Z5189,Z590,Z590⟩,⟨(R u32 Z1522 32),(R Z6348 u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2404 48),(R Z7173 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3719⟩,⟨⟨Z747,Z5541,Z747,Z747⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z6618 u101 101),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2796,(R Z7324 u101 101),Z2796,Z2796⟩,Z4758⟩⟩,⟨⟨⟨Z267,Z4942,Z267,Z267⟩,⟨Z1116,(R Z6000 u101 101),Z1116,Z1116⟩,⟨(R u112 Z2064 112),Z6898,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3328,(R Z7571 u85 85),Z3328,Z3328⟩⟩,⟨⟨Z391,Z5050,Z391,Z391⟩,⟨Z1368,(R Z6182 u74 74),Z1368,Z1368⟩,⟨(R u112 Z2286 112),(R (R Z7045 u74 74) u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3521⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5259,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z6392,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2437 112),(R Z7202 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3826⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5652,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1813 u97 97),Z6724,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2965,(R (R Z7376 u101 101) u125 125),Z2965,Z2965⟩,Z4782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4803,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5693,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1843 u52 52),Z6735,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2991,(R Z7396 u125 125),Z2991,Z2991⟩⟩,⟨⟨Z273,Z4947,Z273,Z273⟩,⟨Z1138,(R Z6026 u125 125),Z1138,Z1138⟩,⟨(R u112 Z2073 112),(R Z6904 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3339,Z7598,Z3339,Z3339⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5057,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u123 (R u89 Z1390 89) 123),(R Z6198 u74 74),(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨Z2305,Z7054,Z2305,Z2305⟩,Z3530⟩,⟨⟨Z650,Z5267,Z650,Z650⟩,⟨(R u32 Z1576 32),(R Z6404 u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2463 48),(R (R Z7211 u74 74) u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z5746,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6766,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u123 (R u116 Z3080 116) 123),(R (R Z7426 u85 85) u101 101),(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩,⟨⟨Z300,Z4971,Z300,Z300⟩,⟨(R (R Z1196 u85 85) u119 119),Z6066,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2140,(R Z6934 u85 85),Z2140,Z2140⟩,⟨Z3395,(R (R Z7656 u85 85) u119 119),Z3395,Z3395⟩⟩,⟨⟨Z518,Z5092,Z518,Z518⟩,⟨(R u32 Z1430 32),(R Z6248 u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z7091 u119 119),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,Z3620⟩,⟨⟨Z670,Z5368,Z670,Z670⟩,⟨(R u96 Z1608 96),(R (R Z6461 u85 85) u101 101),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2483 112),(R (R Z7261 u74 74) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3876⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4915,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z997,Z5859,Z997,Z997⟩,⟨Z1980,(R Z6806 u85 85),Z1980,Z1980⟩,⟨(R Z3207 u125 125),(R (R Z7485 u119 119) u125 125),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z334,Z4993,Z334,Z334⟩,⟨(R u96 Z1235 96),Z6110,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2204,(R Z6967 u119 119),Z2204,Z2204⟩,⟨Z3443,(R (R Z7775 u101 101) u125 125),Z3443,Z3443⟩⟩,⟨⟨Z560,Z5147,Z560,Z560⟩,⟨Z1481,Z6313,Z1481,Z1481⟩,⟨(R u112 Z2377 112),(R Z7144 u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3675⟩,⟨⟨(R Z719 u74 74),Z5487,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1650 96),(R Z6572 u101 101),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u118 (R u117 Z2763 117) 118),Z7300,(R u118 (R u117 Z2763 117) 118),(R u118 (R u117 Z2763 117) 118)⟩,Z4742⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4931,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u116 Z1031 116),(R Z5962 u74 74),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z2029 u101 101) u119 119),(R Z6860 u101 101),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7535 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z354,Z5020,Z354,Z354⟩,⟨Z1326,(R Z6156 u119 119),Z1326,Z1326⟩,⟨(R u48 Z2247 48),(R Z7018 u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3500⟩,⟨⟨(R Z614 u74 74),Z5197,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1533 32),(R Z6356 u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2410 48),(R (R Z7184 u74 74) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3758⟩,⟨⟨Z765,Z5565,Z765,Z765⟩,⟨Z1770,(R (R Z6700 u119 119) u125 125),Z1770,Z1770⟩,⟨Z2840,(R (R Z7335 u85 85) u101 101),Z2840,Z2840⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4816,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u50 Z896 50),Z5706,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6745,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R Z2998 u114 114),(R Z7403 u101 101),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z281,Z4951,Z281,Z281⟩,⟨Z1148,(R Z6035 u74 74),Z1148,Z1148⟩,⟨Z2084,(R Z6910 u74 74),Z2084,Z2084⟩,⟨Z3357,(R Z7605 u101 101),Z3357,Z3357⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5063,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u123 (R u89 Z1399 89) 123),(R (R Z6204 u74 74) u101 101),(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2311,Z7065,Z2311,Z2311⟩,Z3564⟩,⟨⟨Z654,Z5291,Z654,Z654⟩,⟨(R u32 Z1580 32),(R Z6417 u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2471 48),(R Z7218 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3860⟩⟩,⟨⟨⟨Z141,Z4897,Z141,Z141⟩,⟨Z967,Z5795,Z967,Z967⟩,⟨Z1933,Z6780,Z1933,Z1933⟩,⟨Z3109,(R (R Z7433 u85 85) u125 125),Z3109,Z3109⟩⟩,⟨⟨Z320,Z4976,Z320,Z320⟩,⟨(R (R Z1200 u85 85) u119 119),Z6074,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R Z2162 u34 34),(R Z6945 u125 125),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3413,(R (R (R Z7663 u85 85) u101 101) u119 119),Z3413,Z3413⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5101,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),(R Z6261 u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2349 48),(R Z7099 u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3647⟩,⟨⟨Z678,Z5380,Z678,Z678⟩,⟨(R u32 Z1632 32),(R Z6466 u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7269 u74 74) u101 101),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3880⟩⟩,⟨⟨⟨Z175,Z4919,Z175,Z175⟩,⟨Z1016,Z5870,Z1016,Z1016⟩,⟨Z1990,Z6815,Z1990,Z1990⟩,⟨(R Z3234 u59 59),(R Z7493 u101 101),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z341,Z4997,Z341,Z341⟩,⟨(R u96 Z1244 96),Z6118,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u123 Z2225 123),(R (R Z6974 u85 85) u101 101),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3449,(R Z7791 u119 119),Z3449,Z3449⟩⟩,⟨⟨Z564,Z5164,Z564,Z564⟩,⟨(R Z1489 u25 25),Z6322,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2387 112),(R (R Z7151 u101 101) u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3699⟩,⟨⟨Z724,Z5502,Z724,Z724⟩,⟨(R u96 Z1654 96),(R Z6588 u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u118 (R u117 Z2770 117) 118),(R Z7308 u85 85),(R u118 (R u117 Z2770 117) 118),(R u118 (R u117 Z2770 117) 118)⟩,Z4747⟩⟩,⟨⟨⟨Z247,Z4935,Z247,Z247⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5978,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2041 48),(R (R Z6880 u119 119) u125 125),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3321,(R (R Z7545 u101 101) u125 125),Z3321,Z3321⟩⟩,⟨⟨Z374,Z5033,Z374,Z374⟩,⟨(R u89 Z1335 89),(R Z6172 u74 74),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2261 48),(R Z7035 u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3506⟩,⟨⟨Z621,Z5211,Z621,Z621⟩,⟨(R u96 Z1547 96),Z6368,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2430 112),(R (R Z7190 u74 74) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3762⟩,⟨⟨Z772,Z5586,Z772,Z772⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6715,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2946,(R (R Z7342 u85 85) u125 125),Z2946,Z2946⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4833,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z920,Z5724,Z920,Z920⟩,⟨(R u116 Z1854 116),(R (R Z6752 u74 74) u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),(R Z7411 u85 85),(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z288,Z4958,Z288,Z288⟩,⟨Z1161,Z6042,Z1161,Z1161⟩,⟨Z2110,Z6919,Z2110,Z2110⟩,⟨Z3378,(R Z7614 u119 119),Z3378,Z3378⟩⟩,⟨⟨Z476,Z5068,Z476,Z476⟩,⟨(R u123 Z1404 123),(R Z6224 u74 74),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2315,Z7075,Z2315,Z2315⟩,Z3596⟩,⟨⟨Z659,Z5305,Z659,Z659⟩,⟨(R u96 Z1600 96),(R Z6434 u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2475 112),(R Z7224 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3866⟩⟩,⟨⟨⟨Z157,Z4905,Z157,Z157⟩,⟨(R Z983 u81 81),Z5816,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z6792 u125 125),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7458,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z325 u3 3),Z4980,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u32 Z1210 32),Z6090,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u98 Z2170 98),(R Z6951 u101 101),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3424,(R Z7670 u85 85),Z3424,Z3424⟩⟩,⟨⟨Z541,Z5110,Z541,Z541⟩,⟨(R u96 Z1451 96),(R Z6280 u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2359 48),(R Z7106 u125 125),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3658⟩,⟨⟨Z692,Z5423,Z692,Z692⟩,⟨(R u32 Z1642 32),(R Z6481 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 Z2673 116),(R (R Z7287 u74 74) u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3886⟩⟩,⟨⟨⟨Z185,Z4923,Z185,Z185⟩,⟨Z1021,Z5879,Z1021,Z1021⟩,⟨Z2002,(R Z6822 u85 85),Z2002,Z2002⟩,⟨Z3264,(R Z7500 u125 125),Z3264,Z3264⟩⟩,⟨⟨Z345,Z5002,Z345,Z345⟩,⟨(R u89 Z1283 89),Z6134,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2230,(R (R Z6981 u85 85) u125 125),Z2230,Z2230⟩,⟨Z3455,(R (R Z7802 u101 101) u125 125),Z3455,Z3455⟩⟩,⟨⟨Z579,Z5184,Z579,Z579⟩,⟨Z1519,Z6338,Z1519,Z1519⟩,⟨Z2401,(R Z7167 u119 119),Z2401,Z2401⟩,Z3706⟩,⟨⟨Z740,Z5534,Z740,Z740⟩,⟨(R u96 Z1658 96),(R (R Z6614 u101 101) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 Z2780 118),(R Z7319 u125 125),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4752⟩⟩,⟨⟨⟨Z262,Z4939,Z262,Z262⟩,⟨Z1098,(R Z5984 u85 85),Z1098,Z1098⟩,⟨(R u48 Z2050 48),(R Z6889 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3325,(R (R Z7563 u119 119) u125 125),Z3325,Z3325⟩⟩,⟨⟨Z380,Z5042,Z380,Z380⟩,⟨(R u89 Z1342 89),(R Z6178 u74 74),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2279 112),(R Z7040 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3514⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5225,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),(R Z6385 u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2434 112),(R (R Z7198 u74 74) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3820⟩,⟨⟨Z777,Z5638,Z777,Z777⟩,⟨Z1800,(R Z6719 u85 85),Z1800,Z1800⟩,⟨Z2962,(R Z7370 u101 101),Z2962,Z2962⟩,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4857,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5733,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1859 98),(R (R Z6760 u74 74) u119 119),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),(R Z7419 u119 119),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z295 u66 66),Z4967,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1167,Z6052,Z1167,Z1167⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6928 u119 119),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3386,(R (R Z7629 u119 119) u125 125),Z3386,Z3386⟩⟩,⟨⟨(R Z482 u9 9),Z5072,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u32 Z1419 32),Z6242,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2328,(R Z7083 u85 85),Z2328,Z2328⟩,Z3616⟩,⟨⟨Z666,Z5332,Z666,Z666⟩,⟨(R u96 Z1604 96),(R Z6448 u125 125),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2479 112),(R (R Z7231 u74 74) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3872⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4910,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R Z988 u81 81) u115 115),Z5834,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u98 Z1968 98),(R Z6798 u101 101),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z3180 u54 54),(R Z7465 u101 101),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z330,Z4985,Z330,Z330⟩,⟨(R u32 Z1219 32),(R Z6102 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2189,(R Z6959 u85 85),Z2189,Z2189⟩,⟨Z3433,(R (R Z7686 u85 85) u125 125),Z3433,Z3433⟩⟩,⟨⟨Z548,Z5143,Z548,Z548⟩,⟨(R u96 Z1458 96),Z6300,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2363 48),(R (R Z7114 u85 85) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3666⟩,⟨⟨Z697,Z5459,Z697,Z697⟩,⟨(R u96 Z1646 96),(R (R Z6490 u85 85) u125 125),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7294,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z4736⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4927,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u116 Z1025 116),Z5954,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z2025 u101 101),Z6849,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7508 u85 85) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z350,Z5013,Z350,Z350⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),(R Z6140 u101 101),(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R u123 Z2235 123),(R Z7008 u125 125),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3463,(R Z7827 u119 119),Z3463,Z3463⟩⟩,⟨⟨Z591,Z5192,Z591,Z591⟩,⟨(R u32 Z1523 32),Z6349,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2405 48),(R Z7174 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3733⟩,⟨⟨Z748,Z5558,Z748,Z748⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z6649 u125 125),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨Z2797,Z7325,Z2797,Z2797⟩,Z4760⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4943,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1119 u54 54),Z6002,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u112 Z2065 112),(R Z6900 u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3331,(R (R Z7574 u85 85) u119 119),Z3331,Z3331⟩⟩,⟨⟨Z403,Z5052,Z403,Z403⟩,⟨Z1377,(R Z6184 u74 74),Z1377,Z1377⟩,⟨(R u112 Z2287 112),(R Z7046 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3522⟩,⟨⟨Z645,Z5263,Z645,Z645⟩,⟨(R u96 Z1561 96),(R Z6398 u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2457 48),(R (R Z7203 u74 74) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3827⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5658,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6727 u119 119),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u50 Z2966 50),(R Z7379 u119 119),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4805,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z5700,Z883,Z883⟩,⟨(R (R Z1844 u34 34) u52 52),Z6739,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7398,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z275,Z4948,Z275,Z275⟩,⟨(R u118 Z1139 118),Z6029,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2074 112),(R (R Z6905 u74 74) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3341,(R Z7601 u119 119),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z447 65),Z5058,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u123 Z1395 123),(R Z6200 u74 74),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2306,Z7055,Z2306,Z2306⟩,Z3531⟩,⟨⟨Z651,Z5277,Z651,Z651⟩,⟨(R u32 Z1577 32),Z6413,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2464 48),(R Z7212 u74 74),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4884,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5749,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6770,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u123 (R u116 Z3087 116) 123),(R Z7427 u85 85),(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨Z308,Z4972,Z308,Z308⟩,⟨(R (R Z1197 u85 85) u119 119),Z6068,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2143,(R Z6938 u101 101),Z2143,Z2143⟩,⟨Z3397,(R Z7657 u85 85),Z3397,Z3397⟩⟩,⟨⟨Z519,Z5094,Z519,Z519⟩,⟨(R u32 Z1431 32),Z6257,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2346 u101 101) u125 125),(R Z7094 u125 125),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,Z3642⟩,⟨⟨Z671,Z5375,Z671,Z671⟩,⟨Z1624,(R (R Z6462 u85 85) u101 101),Z1624,Z1624⟩,⟨(R u112 Z2484 112),(R (R Z7264 u74 74) u125 125),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3877⟩⟩,⟨⟨⟨Z172,Z4916,Z172,Z172⟩,⟨Z1010,Z5864,Z1010,Z1010⟩,⟨Z1981,Z6809,Z1981,Z1981⟩,⟨Z3211,(R Z7487 u125 125),Z3211,Z3211⟩⟩,⟨⟨Z335,Z4994,Z335,Z335⟩,⟨(R u96 Z1236 96),Z6112,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2212 u59 59),Z6968,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3445,(R Z7778 u119 119),Z3445,Z3445⟩⟩,⟨⟨Z561,Z5148,Z561,Z561⟩,⟨Z1482,Z6316,Z1482,Z1482⟩,⟨(R u112 Z2378 112),(R Z7145 u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3677⟩,⟨⟨(R Z720 u74 74),Z5494,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1651 96),Z6573,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u118 (R u117 Z2764 117) 118),(R Z7303 u119 119),(R u118 (R u117 Z2764 117) 118),(R u118 (R u117 Z2764 117) 118)⟩,Z4743⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4932,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1036,(R Z5964 u74 74),Z1036,Z1036⟩,⟨(R u48 Z2032 48),(R Z6865 u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3317,(R Z7538 u125 125),Z3317,Z3317⟩⟩,⟨⟨Z356,Z5029,Z356,Z356⟩,⟨Z1327,Z6160,Z1327,Z1327⟩,⟨(R u48 Z2248 48),Z7019,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3501⟩,⟨⟨Z616,Z5198,Z616,Z616⟩,⟨(R u32 Z1534 32),Z6365,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2411 48),(R (R Z7187 u74 74) u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3759⟩,⟨⟨Z766,Z5579,Z766,Z766⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6706 u125 125),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R Z2864 u54 54),(R Z7336 u85 85),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4817,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u50 Z899 50),Z5707,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u98 Z1848 98),(R Z6748 u74 74),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u123 Z3032 123),Z7404,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z282,Z4952,Z282,Z282⟩,⟨Z1149,(R Z6036 u74 74),Z1149,Z1149⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6913 u74 74) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3359,(R (R Z7608 u101 101) u119 119),Z3359,Z3359⟩⟩,⟨⟨Z470,Z5064,Z470,Z470⟩,⟨(R u89 Z1400 89),(R Z6206 u74 74),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2312,(R Z7067 u125 125),Z2312,Z2312⟩,Z3566⟩,⟨⟨Z656,Z5298,Z656,Z656⟩,⟨(R u32 Z1581 32),(R Z6418 u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2472 112),(R (R Z7219 u74 74) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3861⟩⟩,⟨⟨⟨Z152,Z4900,Z152,Z152⟩,⟨Z968,Z5810,Z968,Z968⟩,⟨(R (R Z1945 u34 34) u54 54),Z6784,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨Z3115,(R Z7453 u101 101),Z3115,Z3115⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4977,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1203 32),(R Z6085 u119 119),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u98 Z2164 98),Z6946,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3415,(R (R Z7664 u85 85) u101 101),Z3415,Z3415⟩⟩,⟨⟨(R Z535 u9 9),Z5104,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1445 96),(R Z6262 u101 101),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2350 48),Z7100,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3649⟩,⟨⟨Z680,Z5414,Z680,Z680⟩,⟨(R u32 Z1634 32),(R Z6467 u85 85),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R Z7271 u74 74) u101 101) u125 125),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54)⟩,Z3881⟩⟩,⟨⟨⟨Z176,Z4920,Z176,Z176⟩,⟨Z1017,Z5871,Z1017,Z1017⟩,⟨Z1991,(R Z6817 u125 125),Z1991,Z1991⟩,⟨Z3235,Z7494,Z3235,Z3235⟩⟩,⟨⟨Z342,Z4999,Z342,Z342⟩,⟨(R u96 Z1245 96),(R Z6121 u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u123 Z2227 123),(R Z6975 u85 85),(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3451,(R (R Z7793 u119 119) u125 125),Z3451,Z3451⟩⟩,⟨⟨Z567,Z5173,Z567,Z567⟩,⟨(R u89 Z1498 89),Z6324,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2388 112),(R Z7154 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3701⟩,⟨⟨Z735,Z5505,Z735,Z735⟩,⟨(R u96 Z1655 96),(R Z6600 u125 125),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u118 Z2774 118),Z7311,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z4749⟩⟩,⟨⟨⟨Z259,Z4936,Z259,Z259⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5980,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2044 48),(R Z6882 u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3322,(R Z7548 u119 119),Z3322,Z3322⟩⟩,⟨⟨Z377,Z5034,Z377,Z377⟩,⟨(R u89 Z1337 89),(R Z6174 u74 74),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2269 112),(R Z7037 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3509⟩,⟨⟨Z622,Z5213,Z622,Z622⟩,⟨(R u96 Z1548 96),(R Z6370 u101 101),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2431 112),(R Z7193 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3763⟩,⟨⟨Z773,Z5597,Z773,Z773⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6716,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u50 Z2957 50),(R Z7362 u101 101),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4844,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z930 u66 66) u81 81),Z5727,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z6755 u74 74),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),Z7414,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z289,Z4960,Z289,Z289⟩,⟨Z1162,Z6046,Z1162,Z1162⟩,⟨Z2113,(R Z6920 u85 85),Z2113,Z2113⟩,⟨Z3380,Z7615,Z3380,Z3380⟩⟩,⟨⟨Z477,Z5069,Z477,Z477⟩,⟨(R u123 Z1406 123),(R (R Z6230 u74 74) u125 125),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2316,(R Z7078 u119 119),Z2316,Z2316⟩,Z3613⟩,⟨⟨Z660,Z5306,Z660,Z660⟩,⟨(R u96 Z1601 96),(R Z6436 u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2476 112),(R (R Z7226 u74 74) u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3868⟩⟩,⟨⟨⟨Z158,Z4906,Z158,Z158⟩,⟨(R (R Z984 u81 81) u115 115),Z5830,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6793,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7460 u125 125),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4981,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1215 32),Z6092,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u98 Z2176 98),Z6952,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3425,(R (R Z7672 u85 85) u125 125),Z3425,Z3425⟩⟩,⟨⟨Z542,Z5122,Z542,Z542⟩,⟨(R u96 Z1452 96),Z6282,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2360 48),(R Z7109 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3660⟩,⟨⟨Z693,Z5427,Z693,Z693⟩,⟨(R u96 Z1643 96),(R Z6482 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2674 116),(R (R (R Z7289 u74 74) u119 119) u125 125),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4733⟩⟩,⟨⟨⟨Z186,Z4924,Z186,Z186⟩,⟨(R u116 Z1022 116),Z5895,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2010,(R Z6826 u85 85),Z2010,Z2010⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7503 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z347,Z5004,Z347,Z347⟩,⟨(R u89 Z1292 89),Z6136,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u123 Z2231 123),(R Z7001 u101 101),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3456,(R (R Z7812 u101 101) u119 119),Z3456,Z3456⟩⟩,⟨⟨Z580,Z5185,Z580,Z580⟩,⟨(R u32 Z1520 32),Z6340,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2402 48),(R (R Z7169 u119 119) u125 125),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3708⟩,⟨⟨Z741,Z5537,Z741,Z741⟩,⟨(R u98 Z1749 98),(R (R Z6616 u101 101) u119 119),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7320 u85 85),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z4754⟩⟩,⟨⟨⟨Z263,Z4940,Z263,Z263⟩,⟨Z1101,Z5996,Z1101,Z1101⟩,⟨(R u112 Z2058 112),Z6894,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3326,(R Z7569 u85 85),Z3326,Z3326⟩⟩,⟨⟨Z385,Z5044,Z385,Z385⟩,⟨(R Z1359 u74 74),(R Z6179 u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2281 112),(R (R Z7041 u74 74) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3515⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5227,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),(R Z6387 u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2435 112),(R Z7199 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3823⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5646,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1809,Z6722,Z1809,Z1809⟩,⟨(R u50 Z2963 50),(R (R Z7373 u101 101) u119 119),(R u50 Z2963 50),(R u50 Z2963 50)⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4858,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5743,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z6761 u74 74),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R Z3075 u59 59),Z7420,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨(R Z296 u66 66),Z4968,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1173,(R Z6053 u85 85),Z1173,Z1173⟩,⟨(R (R Z2134 u97 97) u121 121),Z6929,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3388,(R Z7631 u125 125),Z3388,Z3388⟩⟩,⟨⟨(R Z483 u9 9),Z5078,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1420 32),Z6244,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2334,Z7086,Z2334,Z2334⟩,Z3617⟩,⟨⟨Z667,Z5342,Z667,Z667⟩,⟨(R u96 Z1605 96),(R Z6457 u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z7237 u74 74) u85 85) u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3873⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4911,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z989,Z5837,Z989,Z989⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6799,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z3181,(R Z7470 u119 119),Z3181,Z3181⟩⟩,⟨⟨Z331,Z4986,Z331,Z331⟩,⟨(R u32 Z1221 32),(R Z6104 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2193,Z6962,Z2193,Z2193⟩,⟨Z3434,(R Z7769 u101 101),Z3434,Z3434⟩⟩,⟨⟨Z550,Z5144,Z550,Z550⟩,⟨Z1466,(R Z6301 u85 85),Z1466,Z1466⟩,⟨(R u48 Z2364 48),(R Z7137 u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3668⟩,⟨⟨Z705,Z5464,Z705,Z705⟩,⟨(R u96 Z1647 96),(R (R Z6492 u85 85) u125 125),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7295 u85 85),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z4737⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4928,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1027,Z5956,Z1027,Z1027⟩,⟨(R (R Z2026 u101 101) u119 119),(R Z6852 u119 119),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7511 u85 85) u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z351,Z5016,Z351,Z351⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z6142,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨Z2237,(R Z7009 u101 101),Z2237,Z2237⟩,⟨Z3465,(R (R Z7829 u119 119) u125 125),Z3465,Z3465⟩⟩,⟨⟨Z600,Z5194,Z600,Z600⟩,⟨(R u32 Z1530 32),Z6350,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2407 48),(R Z7175 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3735⟩,⟨⟨Z749,Z5561,Z749,Z749⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z6692 u119 119),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨Z2807,(R Z7328 u119 119),Z2807,Z2807⟩,Z4762⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4944,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1121 u54 54),(R Z6014 u119 119),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u112 Z2067 112),(R Z6901 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3333,(R Z7575 u85 85),Z3333,Z3333⟩⟩,⟨⟨Z404,Z5053,Z404,Z404⟩,⟨(R (R Z1382 u25 25) u59 59),(R (R Z6185 u74 74) u85 85),(R (R Z1382 u25 25) u59 59),(R (R Z1382 u25 25) u59 59)⟩,⟨Z2295,(R (R Z7049 u74 74) u119 119),Z2295,Z2295⟩,Z3524⟩,⟨⟨Z646,Z5264,Z646,Z646⟩,⟨Z1572,(R Z6400 u125 125),Z1572,Z1572⟩,⟨(R u48 Z2458 48),(R Z7206 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3828⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5679,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6730 u125 125),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z2984,(R Z7382 u125 125),Z2984,Z2984⟩,Z4785⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26615 ok26615)
