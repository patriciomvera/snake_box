import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s23634 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371720694350722990108) (lf 57349) (lf 57349)) (node (lf 8781505959783715618958) (lf 1157515273717448718) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973385241) (lf 9224263832052555104278) (lf 5973385241) (lf 5973385241)) (lf 1056895)) (node (node (lf 43432789811215) (lf 9371783745845017919518) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639157) (lf 1157536166049300518) (lf 12416639157) (lf 12416639157)) (node (lf 17114587343) (lf 945846088949710884) (lf 17114587343) (lf 17114587343)) (lf 3195179)) (node (node (lf 1269787) (lf 8855274920576303972398) (lf 1269787) (lf 1269787)) (node (lf 2105529) (lf 639585921125171208) (lf 2105529) (lf 2105529)) (node (lf 69826572574767) (lf 9224444009022999085138) (lf 69826572574767) (lf 69826572574767)) (lf 3408241)) (node (node (lf 12080971941) (lf 9298122896727891165262) (lf 12080971941) (lf 12080971941)) (node (lf 131405532717199) (lf 1098955282677858316) (lf 131405532717199) (lf 131405532717199)) (lf 1684415537855774774) (lf 8043555114444149587984))) (node (node (node (lf 4765048839) (lf 8043618171436002656284) (lf 4765048839) (lf 4765048839)) (node (lf 11879653521) (lf 1157560353694859278) (lf 11879653521) (lf 11879653521)) (node (lf 67626072694859) (lf 8781388854094412939290) (lf 67626072694859) (lf 67626072694859)) (lf 3326211)) (node (node (lf 44531361882121) (lf 9371927861033094037534) (lf 44531361882121) (lf 44531361882121)) (node (lf 1126004373065261210) (lf 1157559257941311558) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1777825) (lf 8781541983078813581350) (lf 1777825) (lf 1777825)) (lf 3506497)) (node (node (lf 981886983952629915) (lf 9298239972726016966702) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1468220762757849094) (lf 9224110701968642834440) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 140203773452463) (lf 3539321)) (node (node (lf 89462576903014139050622984) (lf 9372081016405773746266) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 16174948559) (lf 7748371179367729233934) (lf 16174948559) (lf 16174948559)) (lf 13872528070710259286072) (lf 9371873810140984098832))) (node (node (node (lf 110512261177481) (lf 6862945487022662680606) (lf 110512261177481) (lf 110512261177481)) (node (lf 1548469) (lf 1157516374034399258) (lf 1548469) (lf 1548469)) (node (lf 6241869909) (lf 945840591391571994) (lf 6241869909) (lf 6241869909)) (lf 3408145)) (node (node (lf 14295670937) (lf 8855220876281263800364) (lf 14295670937) (lf 14295670937)) (node (lf 12684992669) (lf 141301337915474) (lf 12684992669) (lf 12684992669)) (node (lf 16040911047) (lf 9002920943954426413126) (lf 16040911047) (lf 16040911047)) (lf 3342667)) (node (node (lf 52228882915343) (lf 9372026953419035902006) (lf 52228882915343) (lf 52228882915343)) (node (lf 50033081294923) (lf 9224443968341068857352) (lf 50033081294923) (lf 50033081294923)) (lf 16846348531) (lf 3441023)) (node (node (lf 163831125229612) (lf 747686057956655112) (lf 163831125229612) (lf 163831125229612)) (node (lf 133055538430163) (lf 9002920913168100835342) (lf 133055538430163) (lf 133055538430163)) (lf 140204578791611) (lf 7527046284777389129752))) (node (node (node (lf 42333143965709) (lf 9371729702649489375262) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107859607) (lf 1157516374705487908) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353181) (lf 9002758795676143108132) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 84023517546408279781031942) (lf 9371873825534146887724) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114325175) (lf 1157562559160598638) (lf 17114325175) (lf 17114325175)) (node (lf 16846282987) (lf 945866979670638666) (lf 16846282987) (lf 16846282987)) (lf 3318163)) (node (node (lf 270367) (lf 9298140900131284402234) (lf 270367) (lf 270367)) (node (lf 12249124504285802504204) (lf 9002749775282748817420) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 139104664576181) (lf 9371648630159615164432)) (node (node (lf 846773498580074636) (lf 747686058225090572) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 47834326425623) (lf 9002704744784033169430) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792886373586534460) (lf 7526983236581629083676)))) (node (node (node (node (lf 872488965) (lf 8043564128240474112028) (lf 872488965) (lf 872488965)) (node (lf 3288703017) (lf 1157533965415399438) (lf 3288703017) (lf 3288703017)) (node (lf 14564384981) (lf 9224317875248083648534) (lf 14564384981) (lf 14564384981)) (lf 2105599)) (node (node (lf 9961593105863934074886) (lf 8855355976573503766558) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12416622745) (lf 1157555957258895398) (lf 12416622745) (lf 12416622745)) (node (lf 1056857) (lf 9224317882944665042980) (lf 1056857) (lf 1056857)) (lf 3326251)) (node (node (lf 32437673615379) (lf 9371864819434403758126) (lf 32437673615379) (lf 32437673615379)) (node (lf 9445588753034933305504) (lf 7305586267904576503816) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1648379043718479918) (lf 1099009158747635820) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3506545)) (node (node (lf 1324087980348211239) (lf 9298239990318203011150) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8781650092566125297806) (lf 6051207674188580175886) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140204310421719) (lf 6862972500923845558288))) (node (node (node (lf 22541129293829) (lf 9371783744745506291740) (lf 22541129293829) (lf 22541129293829)) (node (lf 16308953269) (lf 1157536164975558678) (lf 16308953269) (lf 16308953269)) (node (lf 104576584825608357357961242) (lf 747682207786909722) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3482023)) (node (node (lf 82209907429036952849055752) (lf 9298275992726942973982) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107771) (lf 1157562556476244038) (lf 8389107771) (lf 8389107771)) (node (lf 1925351) (lf 945847188461338662) (lf 1925351) (lf 1925351)) (lf 3211591)) (node (node (lf 10478020867438799962124) (lf 9372080992216517935150) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 126458200129735) (lf 8781397851398063046664) (lf 126458200129735) (lf 126458200129735)) (lf 9372026984762366017710) (lf 3277179)) (node (node (lf 92919941079177) (lf 88520216551438) (lf 92919941079177) (lf 92919941079177)) (node (lf 16174948497) (lf 9076536752677232869390) (lf 16174948497) (lf 16174948497)) (lf 9445854497302812229816) (lf 5829873772398985314328))) (node (node (node (lf 109962438246537) (lf 7527046288075924013086) (lf 109962438246537) (lf 109962438246537)) (node (lf 2007221) (lf 1157536165243994138) (lf 2007221) (lf 2007221)) (node (lf 8389369941) (lf 1098962979259252762) (lf 8389369941) (lf 8389369941)) (lf 3522833)) (node (node (lf 14228553880) (lf 7527109346167288709164) (lf 14228553880) (lf 14228553880)) (node (lf 4228341791) (lf 1157559258746617938) (lf 4228341791) (lf 4228341791)) (node (lf 15503777959) (lf 9002956972751445442630) (lf 15503777959) (lf 15503777959)) (lf 3195219)) (node (node (lf 52231030431767) (lf 8043699252721969889338) (lf 52231030431767) (lf 52231030431767)) (node (lf 129206509478091) (lf 8781289767206029213708) (lf 129206509478091) (lf 129206509478091)) (lf 2056435) (lf 5756068777307456864272)) (node (node (lf 1417261) (lf 945844441561317384) (lf 1417261) (lf 1417261)) (node (lf 12544308438262711230546) (lf 9002956941965119864846) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9372081034555501002938) (lf 9371864807339775852568))) (node (node (node (lf 11611021453) (lf 8043600158137004769310) (lf 11611021453) (lf 11611021453)) (node (lf 16577388711) (lf 1157536165915082788) (lf 16577388711) (lf 16577388711)) (node (lf 6376087583) (lf 7748524313849688014884) (lf 6376087583) (lf 6376087583)) (lf 3359007)) (node (node (lf 118209782210711) (lf 9298140892434703007788) (lf 118209782210711) (lf 118209782210711)) (node (lf 516145) (lf 1157562559697469558) (lf 516145) (lf 516145)) (node (lf 8389533805) (lf 1098989367538319434) (lf 8389533805) (lf 8389533805)) (lf 3473761)) (node (node (lf 1319071) (lf 9372080998813587701818) (lf 1319071) (lf 1319071)) (node (lf 1695823) (lf 8781397853597086302220) (lf 1695823) (lf 1695823)) (lf 139104664330421) (lf 7600770206279531741200)) (node (node (lf 7449468943) (lf 909815644810723340) (lf 7449468943) (lf 7449468943)) (node (lf 122609976631447) (lf 7748371183765775745046) (lf 122609976631447) (lf 122609976631447)) (lf 2089087) (lf 8043492070646436053020)))) (node (node (node (node (lf 1543577607) (lf 6863008536317934354460) (lf 1543577607) (lf 1543577607)) (node (lf 7583703081) (lf 1157540562485264398) (lf 7583703081) (lf 7583703081)) (node (lf 16711884953) (lf 1125982378402873366) (lf 16711884953) (lf 16711884953)) (lf 3195139)) (node (node (lf 13892837519) (lf 9150512888952648220702) (lf 13892837519) (lf 13892837519)) (node (lf 8254906427) (lf 1125991177113255974) (lf 8254906427) (lf 8254906427)) (node (lf 1827033) (lf 1125990074984267812) (lf 1827033) (lf 1827033)) (lf 3424565)) (node (node (lf 10404224882845128286226) (lf 9298086850338686091310) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1736904) (lf 6125057697579801018376) (lf 1736904) (lf 1736904)) (node (lf 132507192090799) (lf 1126035154961088620) (lf 132507192090799) (lf 132507192090799)) (lf 3277175)) (node (node (lf 100617059377319) (lf 9372026969911710318676) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465169) (lf 6051225688587089690638) (lf 5436465169) (lf 5436465169)) (lf 9372063017957968363734) (lf 9371729694952907980816))) (node (node (node (lf 22541666230281) (lf 8855364982673246896156) (lf 22541666230281) (lf 22541666230281)) (node (lf 16241868980) (lf 141297311383574) (lf 16241868980) (lf 16241868980)) (node (lf 138003407855819) (lf 7453376403172240179226) (lf 138003407855819) (lf 138003407855819)) (lf 3178761)) (node (node (lf 7674638256168252850316) (lf 8043618178033072422952) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107757) (lf 1071967772794011722) (lf 8389107757) (lf 8389107757)) (node (lf 958573) (lf 1107976775717978150) (lf 958573) (lf 958573)) (lf 3342663)) (node (node (lf 10537361549) (lf 9371909858729212428340) (lf 10537361549) (lf 10537361549)) (node (lf 1646791) (lf 891787500258377736) (lf 1646791) (lf 1646791)) (lf 1974385) (lf 3391869)) (node (node (lf 11342766217) (lf 725156514947497992) (lf 11342766217) (lf 11342766217)) (node (lf 1522266157846528083) (lf 747675610717143054) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 68727731871803) (lf 8043483061248158040088))) (node (node (node (lf 1269901) (lf 9297933719155262193694) (lf 1269901) (lf 1269901)) (node (lf 1499191) (lf 1071945232335880218) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 9076870025646728658970) (lf 14832853197) (lf 14832853197)) (lf 3424537)) (node (node (lf 17044108140563) (lf 9371783753541599313964) (lf 17044108140563) (lf 17044108140563)) (node (lf 8523341871) (lf 141303216980076) (lf 8523341871) (lf 8523341871)) (node (lf 16712081577) (lf 1098987168515063878) (lf 16712081577) (lf 16712081577)) (lf 3342675)) (node (node (lf 86441664369572614550765582) (lf 7896134307331279798330) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 129207314800843) (lf 6051225687487578062860) (lf 129207314800843) (lf 129207314800843)) (lf 68727597867093) (lf 7895891089861657165840)) (node (node (lf 90673421238059478307602444) (lf 1125988426656464904) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16443416787) (lf 1125977980356362254) (lf 16443416787) (lf 16443416787)) (lf 2072701) (lf 9372080980121890029592))) (node (node (node (lf 13758734477) (lf 7527109338470707314718) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651826838) (lf 1071946878649925665) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6375989279) (lf 9076689887159191650340) (lf 6375989279) (lf 6375989279)) (lf 3211559)) (node (node (lf 963870386419859607) (lf 7600878309163263246382) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564857) (lf 630578721870413832) (lf 1564857) (lf 1564857)) (node (lf 68727060930605) (lf 9076897073632771997770) (lf 68727060930605) (lf 68727060930605)) (lf 3178861)) (node (node (lf 1351717) (lf 9298086866831360507980) (lf 1351717) (lf 1351717)) (node (lf 61028197556239) (lf 7748524300655548481548) (lf 61028197556239) (lf 61028197556239)) (lf 1135041812513849524) (lf 9297870661063897497616)) (node (node (lf 131403519221927) (lf 1157555955514064908) (lf 131403519221927) (lf 131403519221927)) (node (lf 8191327264458147414166) (lf 9224110709665224228886) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 115457138711704186634616894) (lf 9371657643955939688476)))) (node (node (node (node (lf 2617368583) (lf 7527109337371195686940) (lf 2617368583) (lf 2617368583)) (node (lf 11879702673) (lf 1157555955648282638) (lf 11879702673) (lf 11879702673)) (node (lf 52232909905995) (lf 7305649328194964455450) (lf 52232909905995) (lf 52232909905995)) (lf 3260675)) (node (node (lf 26939175854093) (lf 8043744273325080887326) (lf 26939175854093) (lf 26939175854093)) (node (lf 16845873339) (lf 945864784204152902) (lf 16845873339) (lf 16845873339)) (node (lf 2105565) (lf 9076897052742051069988) (lf 2105565) (lf 2105565)) (lf 3375425)) (node (node (lf 12550643867) (lf 8855419035764380090414) (lf 12550643867) (lf 12550643867)) (node (lf 47834057990151) (lf 738665112927502344) (lf 47834057990151) (lf 47834057990151)) (lf 132507191861423) (lf 3424633)) (node (node (lf 126456052383911) (lf 9372062999808240975958) (lf 126456052383911) (lf 126456052383911)) (node (lf 5436416017) (lf 9002704740385986658318) (lf 5436416017) (lf 5436416017)) (lf 2039929) (lf 7600977371862391160848))) (node (node (node (lf 79791760605864921497911300) (lf 9298140883638609985564) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416622757) (lf 1125988427595989014) (lf 12416622757) (lf 12416622757)) (node (lf 9224371956933029675162) (lf 9002902905366661087258) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211535)) (node (node (lf 5570224147) (lf 6862972516317008347180) (lf 5570224147) (lf 5570224147)) (node (lf 12685107357) (lf 1107996569813041226) (lf 12685107357) (lf 12685107357)) (node (lf 2023655) (lf 9224471006431507546150) (lf 2023655) (lf 2023655)) (lf 3195211)) (node (node (lf 17044242358287) (lf 9371846809433940754486) (lf 17044242358287) (lf 17044242358287)) (node (lf 1777865) (lf 945830695786921992) (lf 1777865) (lf 1777865)) (lf 16577896691) (lf 3506557)) (node (node (lf 11342749833) (lf 725164211529007112) (lf 11342749833) (lf 11342749833)) (node (lf 1522266157846519826) (lf 891790798793261070) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 140204713140459) (lf 8043492068447412797464))) (node (node (node (lf 1663131) (lf 7600842271570151194654) (lf 1663131) (lf 1663131)) (node (lf 11437512784544570728470) (lf 1107974029354909722) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16980353237) (lf 7453232293481722200100) (lf 16980353237) (lf 16980353237)) (lf 3244315)) (node (node (lf 47832447000599) (lf 9371864818334892130348) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325087) (lf 141304022384748) (lf 12819325087) (lf 12819325087)) (node (lf 136355549855912) (lf 9076870049835984470086) (lf 136355549855912) (lf 136355549855912)) (lf 3359063)) (node (node (lf 8191210140627843104918) (lf 8043735281518988918842) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1679437) (lf 7453223273088327909388) (lf 1679437) (lf 1679437)) (lf 8389566549) (lf 6862891436130552741904)) (node (node (lf 103365905588388) (lf 725164211797442572) (lf 103365905588388) (lf 103365905588388)) (node (lf 2007253) (lf 9224470993237368012814) (lf 2007253) (lf 2007253)) (lf 68727329366077) (lf 6641539521041959993372))) (node (node (node (lf 918828892453732493) (lf 8043618172535514284062) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639541) (lf 1125990077601628196) (lf 8120639541) (lf 8120639541)) (node (lf 14967070879) (lf 8781559996377811468324) (lf 14967070879) (lf 14967070879)) (lf 3408169)) (node (node (lf 84628054252200188107210760) (lf 9371765740242601426990) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548465) (lf 6051171642093026263048) (lf 1548465) (lf 1548465)) (node (lf 68726792233005) (lf 1108000964973789266) (lf 68726792233005) (lf 68726792233005)) (lf 3285391)) (node (node (lf 3020201989) (lf 9372026965513663807564) (lf 3020201989) (lf 3020201989)) (node (lf 131405666967751) (lf 909804097791148044) (lf 131405666967751) (lf 131405666967751)) (lf 69827109511223) (lf 6862963493724590800912)) (node (node (lf 855780697969049742) (lf 1157562552583929868) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 9076798001593970114710) (lf 891795196839772182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099733975230) (lf 6862963500321660567580))))) (node (node (node (node (node (lf 155653) (lf 6862972507520915324956) (lf 155653) (lf 155653)) (node (lf 1071961176664227982) (lf 747686058359308302) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120901705) (lf 909809595349286934) (lf 8120901705) (lf 8120901705)) (lf 1056893)) (node (node (lf 43433863553039) (lf 8043681222930297585694) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639145) (lf 945847192018108454) (lf 12416639145) (lf 12416639145)) (node (lf 778329) (lf 8781596025174830497828) (lf 778329) (lf 778329)) (lf 3244331)) (node (node (lf 32437673631771) (lf 9297996778346138517550) (lf 32437673631771) (lf 32437673631771)) (node (lf 1450145) (lf 8781289765007005958152) (lf 1450145) (lf 1450145)) (node (lf 62129856700463) (lf 9076897078030818508882) (lf 62129856700463) (lf 62129856700463)) (lf 3441009)) (node (node (lf 12081004709) (lf 9371909873022863589454) (lf 12081004709) (lf 12081004709)) (node (lf 8781650092566125297862) (lf 9003083041655174840332) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140204444672215) (lf 9297933711458680799248))) (node (node (node (lf 1122313) (lf 8855274910680699322396) (lf 1122313) (lf 1122313)) (node (lf 16174686377) (lf 1125988427059118094) (lf 16174686377) (lf 16174686377)) (node (lf 50033349713947) (lf 9002749782979330211866) (lf 50033349713947) (lf 50033349713947)) (lf 3350935)) (node (node (lf 44533509398537) (lf 9150666011339979096094) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094124085) (lf 1107994370789785670) (lf 4094124085) (lf 4094124085)) (node (lf 2105553) (lf 9002902911963730853926) (lf 2105553) (lf 2105553)) (lf 3522881)) (node (node (lf 1286173) (lf 9372026949020989390894) (lf 1286173) (lf 1286173)) (node (lf 118211393167559) (lf 7305658325498614562824) (lf 118211393167559) (lf 118211393167559)) (lf 131407143362735) (lf 3187075)) (node (node (lf 10920724719606218145800) (lf 9372063014101892137072) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027432137) (lf 738668411462385678) (lf 14027432137) (lf 14027432137)) (lf 13872528070710125068344) (lf 8043744265628499492880))) (node (node (node (lf 110512261243017) (lf 8043537107742221467678) (lf 110512261243017) (lf 110512261243017)) (node (lf 16443220149) (lf 891801247240732698) (lf 16443220149) (lf 16443220149)) (node (lf 6241869901) (lf 8781596019677272358938) (lf 6241869901) (lf 6241869901)) (lf 3440913)) (node (node (lf 14295670941) (lf 9297942734051098345516) (lf 14295670941) (lf 14295670941)) (node (lf 16980091053) (lf 1071972170840522834) (lf 16980091053) (lf 16980091053)) (node (lf 16040911015) (lf 9224281872839343685702) (lf 16040911015) (lf 16040911015)) (lf 3391821)) (node (node (lf 52231030431771) (lf 9372062982216054931510) (lf 52231030431771) (lf 52231030431771)) (node (lf 181424653697099) (lf 6051171644292049518604) (lf 181424653697099) (lf 181424653697099)) (lf 16577880275) (lf 3473791)) (node (node (lf 19998818348) (lf 1157516372826439688) (lf 19998818348) (lf 19998818348)) (node (lf 133055538446547) (lf 9076707889463073259534) (lf 133055538446547) (lf 133055538446547)) (lf 138004481663163) (lf 7600842268271616311320))) (node (node (node (lf 42334217707533) (lf 6862999530218191224862) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819292327) (lf 891802896977936420) (lf 12819292327) (lf 12819292327)) (node (lf 6376087639) (lf 9076545771971115532324) (lf 6376087639) (lf 6376087639)) (lf 3440925)) (node (node (lf 100615985504407) (lf 8043744281021662281772) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325167) (lf 1157560360539963508) (lf 17114325167) (lf 17114325167)) (node (lf 16040943819) (lf 8781596046065551425610) (lf 16040943819) (lf 16040943819)) (lf 3375457)) (node (node (lf 270365) (lf 9371927876426256826426) (lf 270365) (lf 270365)) (node (lf 14027432139) (lf 9076536751577721241612) (lf 14027432139) (lf 14027432139)) (lf 139104933028053) (lf 6346391609265000529936)) (node (node (lf 1433647) (lf 1157516373094875148) (lf 1433647) (lf 1433647)) (node (lf 65426781003799) (lf 6125057705276382412822) (lf 65426781003799) (lf 65426781003799)) (lf 1153060609606975676) (lf 7600770212876601507868)))) (node (node (node (node (lf 2483101701) (lf 8855220867485170778140) (lf 2483101701) (lf 2483101701)) (node (lf 3288702993) (lf 909815644944941070) (lf 3288702993) (lf 3288702993)) (node (lf 14564384969) (lf 1071939182069121046) (lf 14564384969) (lf 14564384969)) (lf 2105597)) (node (node (lf 9961593105864873598982) (lf 9371864810638310735902) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16711622837) (lf 1157559255793827878) (lf 16711622837) (lf 16711622837)) (node (lf 729121) (lf 1071946878650515492) (lf 729121) (lf 729121)) (lf 3506477)) (node (node (lf 50029859659795) (lf 8043708253324154880046) (lf 50029859659795) (lf 50029859659795)) (node (lf 14295867593) (lf 675614718144200712) (lf 14295867593) (lf 14295867593)) (node (lf 13503584177088541343790) (lf 1108016358136594540) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3539313)) (node (node (lf 1324083581899038726) (lf 9372026966613175435342) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 8781650092566125265038) (lf 7748308128972945932302) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 135805995245751) (lf 7527055287578597376016))) (node (node (node (lf 40133315338245) (lf 8043681221830785957916) (lf 40133315338245) (lf 40133315338245)) (node (lf 12483739828) (lf 945844442500841494) (lf 12483739828) (lf 12483739828)) (node (lf 104576584825608357357895706) (lf 8781397861293667696666) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3514795)) (node (node (lf 97316511015049) (lf 9372080983420424912926) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094074909) (lf 945866983227408458) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 8781596026274342125606) (lf 1990887) (lf 1990887)) (lf 3227975)) (node (node (lf 10478164998020239958042) (lf 9371765743541136310324) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 126458200178887) (lf 9002758780282980319240) (lf 126458200178887) (lf 126458200178887)) (lf 9372026984762365821102) (lf 3309947)) (node (node (lf 11342766245) (lf 88521021857818) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 9224110705267177717774) (lf 1728595) (lf 1728595)) (lf 2056315) (lf 6346382606463792283672))) (node (node (node (lf 109962438312073) (lf 7895981169550786134046) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416622757) (lf 945844442769276954) (lf 12416622757) (lf 12416622757)) (node (lf 6241820701) (lf 1107970178648211482) (lf 6241820701) (lf 6241820701)) (lf 3211543)) (node (node (lf 14228553884) (lf 7600896322462261133356) (lf 14228553884) (lf 14228553884)) (node (lf 8523341883) (lf 1108000967859552338) (lf 8523341883) (lf 8523341883)) (node (lf 16175128777) (lf 9076743949046417866822) (lf 16175128777) (lf 16175128777)) (lf 3227987)) (node (node (lf 52231030431759) (lf 8855355991966666555450) (lf 52231030431759) (lf 52231030431759)) (node (lf 13893214411) (lf 9076437672385918910476) (lf 13893214411) (lf 13893214411)) (lf 1990867) (lf 6346364587667236257808)) (node (node (lf 3020201997) (lf 141296371859464) (lf 3020201997) (lf 3020201997)) (node (lf 1531287651155116117) (lf 1071934784022609934) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 9372081034554964132026) (lf 7896134288639582126104))) (node (node (node (lf 13758505101) (lf 9297978755151535980574) (lf 13758505101) (lf 13758505101)) (node (lf 16577388695) (lf 945846092506480676) (lf 16577388695) (lf 16577388695)) (node (lf 8523604055) (lf 891802893421166628) (lf 8523604055) (lf 8523604055)) (lf 3408159)) (node (node (lf 100066162573463) (lf 9371927868729675431980) (lf 100066162573463) (lf 100066162573463)) (node (lf 466993) (lf 5239505895649074839560) (lf 466993) (lf 466993)) (node (lf 7584194637) (lf 1107996566927278154) (lf 7584194637) (lf 7584194637)) (lf 3490145)) (node (node (lf 1319069) (lf 9372026963314640552008) (lf 1319069) (lf 1319069)) (node (lf 44535523139655) (lf 9002758782482003574796) (lf 44535523139655) (lf 44535523139655)) (lf 1135043461982863572) (lf 7895918111459421437968)) (node (node (lf 61026049777679) (lf 1157536164304470028) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116164807) (lf 738672809508896790) (lf 135804116164807) (lf 135804116164807)) (lf 69827243729007) (lf 8855148809891132719132)))) (node (node (node (node (lf 2617319431) (lf 8043600157037493141532) (lf 2617319431) (lf 2617319431)) (node (lf 7583703057) (lf 88520216379406) (lf 7583703057) (lf 7583703057)) (node (lf 1794139) (lf 9003083047152732979222) (lf 1794139) (lf 1794139)) (lf 3219847)) (node (node (lf 13892968591) (lf 9298086841542593069086) (lf 13892968591) (lf 13892968591)) (node (lf 8254873627) (lf 1157562554328760358) (lf 8254873627) (lf 8254873627)) (node (lf 1827025) (lf 9003083054849314373668) (lf 1827025) (lf 1827025)) (lf 3359031)) (node (node (lf 10404368998033204142098) (lf 9371873826633658515502) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1736908) (lf 7305649318299359805448) (lf 1736908) (lf 1736908)) (node (lf 140203907735783) (lf 9224480056511715786868) (lf 140203907735783) (lf 140203907735783)) (lf 3309943)) (node (node (lf 100067236446375) (lf 9372081013107238862932) (lf 100067236446375) (lf 100067236446375)) (node (lf 7583965261) (lf 7748326143371455447054) (lf 7583965261) (lf 7583965261)) (lf 9372063017957968363702) (lf 9371765723749927010320))) (node (node (node (lf 40133852274697) (lf 8043744272225569259548) (lf 40133852274697) (lf 40133852274697)) (node (lf 16241868982) (lf 1098966829831716886) (lf 16241868982) (lf 16241868982)) (node (lf 138003407855771) (lf 7748524308352129875994) (lf 138003407855771) (lf 138003407855771)) (lf 3211529)) (node (node (lf 7674638256168252850312) (lf 9371864816135868874792) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107741) (lf 1157555959674814538) (lf 8389107741) (lf 8389107741)) (node (lf 892965) (lf 1125991174495895590) (lf 892965) (lf 892965)) (lf 3375433)) (node (node (lf 12684861581) (lf 9372026952319524274228) (lf 12684861581) (lf 12684861581)) (node (lf 13490512009) (lf 9002902895471056437256) (lf 13490512009) (lf 13490512009)) (lf 13577380161132323012656) (lf 3416479)) (node (node (lf 97318121808009) (lf 1157502079175065608) (lf 97318121808009) (lf 97318121808009)) (node (lf 12470404365078758055954) (lf 8781397854696597929998) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 69827243499579) (lf 6862900447727854010392))) (node (node (node (lf 1663117) (lf 9371720695450234617886) (lf 1663117) (lf 1663117)) (node (lf 65424767508503) (lf 1157555956453589018) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980353243) (lf 9076897047244492931098) (lf 16980353243) (lf 16980353243)) (lf 3473689)) (node (node (lf 17044108140551) (lf 7600977387255553949740) (lf 17044108140551) (lf 17044108140551)) (node (lf 8523341855) (lf 141303619682412) (lf 8523341855) (lf 8523341855)) (node (lf 16174882985) (lf 1107994367904022598) (lf 16174882985) (lf 16174882985)) (lf 3391829)) (node (node (lf 105014031999119) (lf 8043708259921224646714) (lf 105014031999119) (lf 105014031999119)) (node (lf 14698537163) (lf 7748326142271943819276) (lf 14698537163) (lf 14698537163)) (lf 68727597867061) (lf 5829873768000938803216)) (node (node (lf 97318390243469) (lf 725157614727577612) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 9003083042754686468110) (lf 1745107) (lf 1745107)) (lf 68727732084845) (lf 6198817663272125448220))) (node (node (node (lf 95118293082253) (lf 7600896314765679738910) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655833) (lf 1071946882073083940) (lf 3825655833) (lf 3825655833)) (node (lf 8523603999) (lf 9224263839749136498724) (lf 8523603999) (lf 8523603999)) (lf 3227943)) (node (node (lf 117659959279767) (lf 7896026214343152943150) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564849) (lf 8781280757807751200776) (lf 1564849) (lf 1564849)) (node (lf 62129722466349) (lf 9224471026222716846154) (lf 62129722466349) (lf 62129722466349)) (lf 3244397)) (node (node (lf 29140078370853) (lf 8855419052257054507084) (lf 29140078370853) (lf 29140078370853)) (node (lf 61028197523471) (lf 891789699281633292) (lf 61028197523471) (lf 61028197523471)) (lf 1135043461982617780) (lf 9371657637358869921808)) (node (node (lf 131404458746023) (lf 1157559254048997388) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076798002144061571222) (lf 9002758787979561713686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 115457138711704186097745982) (lf 6862945485923151052828)))) (node (node (node (node (lf 4764852231) (lf 7600896313666168111132) (lf 4764852231) (lf 4764852231)) (node (lf 11879686313) (lf 1098966829294845966) (lf 11879686313) (lf 11879686313)) (node (lf 52232909905947) (lf 7453223280784909303834) (lf 52232909905947) (lf 52232909905947)) (lf 3285391)) (node (node (lf 44531361898509) (lf 8855419026968287068190) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819325083) (lf 141300532609094) (lf 12819325083) (lf 12819325083)) (node (lf 1810593) (lf 9224471005331995918372) (lf 1810593) (lf 1810593)) (lf 3408193)) (node (node (lf 14698127515) (lf 9298140893534214635566) (lf 14698127515) (lf 14698127515)) (node (lf 1468220762757857351) (lf 8781388844198808289288) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 140203773485263) (lf 3449251)) (node (node (lf 126456052433063) (lf 9372081014206750490710) (lf 126456052433063) (lf 126456052433063)) (node (lf 7583965201) (lf 6125057700878335901710) (lf 7583965201) (lf 7583965201)) (lf 66528440393817) (lf 7896125277042280857616))) (node (node (node (lf 79791760605869319544422404) (lf 9371927859933582409756) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1515701) (lf 738678859909857306) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029609626) (lf 9224263834251578359834) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244303)) (node (node (lf 5570256915) (lf 7527055302971760164908) (lf 5570256915) (lf 5570256915)) (node (lf 16980091067) (lf 1157560357721391178) (lf 16980091067) (lf 16980091067)) (node (lf 1892551) (lf 7748542346939895201862) (lf 1892551) (lf 1892551)) (lf 3244363)) (node (node (lf 34636696870935) (lf 9371864823832450269238) (lf 34636696870935) (lf 34636696870935)) (node (lf 1646729) (lf 8781596009781667708936) (lf 1646729) (lf 1646729)) (lf 16846332147) (lf 3539325)) (node (node (lf 11879653513) (lf 1157509775756574728) (lf 11879653513) (lf 11879653513)) (node (lf 120410953392339) (lf 8781541969884674048014) (lf 120410953392339) (lf 120410953392339)) (lf 140204713140443) (lf 8855148807692109463576))) (node (node (node (lf 111061010333836) (lf 8043564129339985739806) (lf 111061010333836) (lf 111061010333836)) (node (lf 12416639143) (lf 1125988427864424474) (lf 12416639143) (lf 12416639143)) (node (lf 14832803997) (lf 7748380198661611896868) (lf 14832803997) (lf 14832803997)) (lf 3277083)) (node (node (lf 47830836371463) (lf 8043708252224643252268) (lf 47830836371463) (lf 47830836371463)) (node (lf 17114325179) (lf 1099009161767583854) (lf 17114325179) (lf 17114325179)) (node (lf 131956832010408) (lf 9224444002425929318470) (lf 131956832010408) (lf 131956832010408)) (lf 3424599)) (node (node (lf 8191210140627843104910) (lf 8043744288718243676218) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 59928820162635) (lf 7748371178268217606156) (lf 59928820162635) (lf 59928820162635)) (lf 8389566517) (lf 7600761199080276983824)) (node (node (lf 96768634421388) (lf 1157509776025010188) (lf 96768634421388) (lf 96768634421388)) (node (lf 1761367) (lf 6051225692985136201750) (lf 1761367) (lf 1761367)) (lf 68727329235005) (lf 6715326497336932417564))) (node (node (node (lf 1171471) (lf 8855274911780210950174) (lf 1171471) (lf 1171471)) (node (lf 3825541145) (lf 1157562554194542628) (lf 3825541145) (lf 3825541145)) (node (lf 14967038159) (lf 9002920925262728740900) (lf 14967038159) (lf 14967038159)) (lf 3424553)) (node (node (lf 10330573028833030774792) (lf 7527109347266800336942) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548449) (lf 7305550239107557474312) (lf 1548449) (lf 1548449)) (node (lf 13429788193594314162220) (lf 1126015363751706706) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3309935)) (node (node (lf 10773132750418941878276) (lf 9372062994310682837068) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 114912858267791) (lf 9002920912068589207564) (lf 114912858267791) (lf 114912858267791)) (lf 66528440148023) (lf 7527046280379342618640)) (node (node (lf 1071961176731410598) (lf 725164211931660302) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120901719) (lf 8781541974282720559126) (lf 8120901719) (lf 8120901719)) (lf 9445881521099197104318) (lf 7600833263271384809500))))) (node (node (node (node (node (lf 155655) (lf 7527055294175667142684) (lf 155655) (lf 155655)) (node (lf 3288719405) (lf 1157516373229092878) (lf 3288719405) (lf 3288719405)) (node (lf 5973286937) (lf 945838392368316438) (lf 5973286937) (lf 5973286937)) (lf 1056889)) (node (node (lf 43433863667727) (lf 7600977379558972555294) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622839) (lf 141298385125414) (lf 16711622839) (lf 16711622839)) (node (lf 778321) (lf 9002956954059747770404) (lf 778321) (lf 778321)) (lf 3260715)) (node (node (lf 50029859676187) (lf 9371783754641110941742) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105521) (lf 9002650693891923230728) (lf 2105521) (lf 2105521)) (node (lf 69826438094895) (lf 9224471030620763357266) (lf 69826438094895) (lf 69826438094895)) (lf 3457393)) (node (node (lf 1368103) (lf 9371927887421373104206) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 9076870017950147264524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204444672183) (lf 9371720687753653223440))) (node (node (node (lf 13745036271623) (lf 9150422815860589019164) (lf 13745036271623) (lf 13745036271623)) (node (lf 16174686353) (lf 1157562552718147598) (lf 16174686353) (lf 16174686353)) (node (lf 67626072694811) (lf 9076536759274302636058) (lf 67626072694811) (lf 67626072694811)) (lf 3416479)) (node (node (lf 82209907429036952849072140) (lf 9298239963929923944478) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124077) (lf 1157560357452955718) (lf 4094124077) (lf 4094124077)) (node (lf 1712289) (lf 909818391442309158) (lf 1712289) (lf 1712289)) (lf 3547567)) (node (node (lf 33537051025421) (lf 9298276001523035996206) (lf 33537051025421) (lf 33537051025421)) (node (lf 117661570236615) (lf 7748380183268449107976) (lf 117661570236615) (lf 117661570236615)) (lf 140203773255855) (lf 3219847)) (node (node (lf 10920724719606218129416) (lf 9372081028500401651824) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027432081) (lf 8781388847497343172622) (lf 14027432081) (lf 14027432081)) (lf 16712130805) (lf 9372026932528314974224))) (node (node (node (lf 92369178460297) (lf 6420241643651337650206) (lf 92369178460297) (lf 92369178460297)) (node (lf 1482917) (lf 1157533966220705818) (lf 1482917) (lf 1482917)) (node (lf 8389369947) (lf 9002956948562189631514) (lf 8389369947) (lf 8389369947)) (lf 3457297)) (node (node (lf 12080873624) (lf 9371729710346070769708) (lf 12080873624) (lf 12080873624)) (node (lf 4228341815) (lf 1157555960211685458) (lf 4228341815) (lf 4228341815)) (node (lf 16577781959) (lf 945864780647383110) (lf 16577781959) (lf 16577781959)) (lf 3490125)) (node (node (lf 34636696838159) (lf 9372080996614564446262) (lf 34636696838159) (lf 34636696838159)) (node (lf 181425459003467) (lf 7748272099076415275020) (lf 181425459003467) (lf 181425459003467)) (lf 2023667) (lf 3506559)) (node (node (lf 19998916652) (lf 891801246032773128) (lf 19998916652) (lf 19998916652)) (node (lf 1744981) (lf 945833994321805326) (lf 1744981) (lf 1744981)) (lf 9372081034555501134042) (lf 9371765728147973521432))) (node (node (node (lf 42334217805837) (lf 8043591150937750011934) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819292311) (lf 1157533966891794468) (lf 12819292311) (lf 12819292311)) (node (lf 6376087631) (lf 9224119724561060380708) (lf 6376087631) (lf 6376087631)) (lf 3473693)) (node (node (lf 118208171548823) (lf 9298122878036193493036) (lf 118208171548823) (lf 118208171548823)) (node (lf 516157) (lf 1157562559563251828) (lf 516157) (lf 516157)) (node (lf 16846250187) (lf 9002956974950468698186) (lf 16846250187) (lf 16846250187)) (lf 3408225)) (node (node (lf 270361) (lf 9298239979323086733370) (lf 270361) (lf 270361)) (node (lf 13758980237) (lf 9224110704167666089996) (lf 13758980237) (lf 13758980237)) (lf 139104933028021) (lf 6862900443329807499280)) (node (node (lf 3154436111) (lf 891801246301208588) (lf 3154436111) (lf 3154436111)) (node (lf 65426780905495) (lf 7305649325995941199894) (lf 65426780905495) (lf 65426780905495)) (lf 1153060609606779068) (lf 7822131141761518780444)))) (node (node (node (node (lf 2483134469) (lf 9371729701549977747484) (lf 2483134469) (lf 2483134469)) (node (lf 7583703085) (lf 1157536164438687758) (lf 7583703085) (lf 7583703085)) (node (lf 16711885013) (lf 1098960780235997206) (lf 16711885013) (lf 16711885013)) (lf 2105593)) (node (node (lf 11745239183) (lf 8043708244528061857822) (lf 11745239183) (lf 11745239183)) (node (lf 1531963) (lf 1107976778603741222) (lf 1531963) (lf 1531963)) (node (lf 106390194915959185433296928) (lf 1098968476817391652) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359023)) (node (node (lf 50031738740763) (lf 8855364992568851546158) (lf 50031738740763) (lf 50031738740763)) (node (lf 14228750536) (lf 8781325793804024987656) (lf 14228750536) (lf 14228750536)) (node (lf 1648386740299874350) (lf 1108019656671527020) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3211639)) (node (node (lf 1324087979945549830) (lf 9372062995410194464846) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 8781650092016033906830) (lf 675618016679084046) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140204310323415) (lf 7600842263873569800208))) (node (node (node (lf 22541666164741) (lf 7600977378459460927516) (lf 22541666164741) (lf 22541666164741)) (node (lf 133053390700724) (lf 1157540563022135318) (lf 133053390700724) (lf 133053390700724)) (node (lf 138003542139091) (lf 9002758790178584969242) (lf 138003542139091) (lf 138003542139091)) (lf 3547567)) (node (node (lf 6493974569610265067656) (lf 7600842277067709333544) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8389107765) (lf 1157540566511796298) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 9002956955159259398182) (lf 1990891) (lf 1990891)) (lf 3260743)) (node (node (lf 85837127663781805736280076) (lf 8043618184630142189620) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646665) (lf 9076545756577952743432) (lf 1646665) (lf 1646665)) (lf 9372026984762097385646) (lf 3342715)) (node (node (lf 11879653543) (lf 17247862817) (lf 11879653543) (lf 11879653543)) (node (lf 50033618231379) (lf 7305658328797149446158) (lf 50033618231379) (lf 50033618231379)) (lf 69827377979483) (lf 6862891440528599253016))) (node (node (node (lf 900812294652559497) (lf 8043555122140730982430) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702591025317) (lf 88521021685786) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369933) (lf 1125984577426128922) (lf 8389369933) (lf 8389369933)) (lf 3277079)) (node (node (lf 116560313417880) (lf 8043618180232095678508) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228309023) (lf 1157560358258262098) (lf 4228309023) (lf 4228309023)) (node (lf 16711999689) (lf 9224317901636362715206) (lf 16711999689) (lf 16711999689)) (lf 3277139)) (node (node (lf 86441664369572614550798358) (lf 9298077849736501100602) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 129207314784459) (lf 6051207673089068548108) (lf 129207314784459) (lf 129207314784459)) (lf 2007157) (lf 6715299469142098378768)) (node (node (lf 7315234853) (lf 1071945231127920648) (lf 7315234853) (lf 7315234853)) (node (lf 14564368595) (lf 1098956382189486094) (lf 14564368595) (lf 14564368595)) (lf 9298289549712696230074) (lf 8043744270026546003992))) (node (node (node (lf 11611119757) (lf 9371765731446508404766) (lf 11611119757) (lf 11611119757)) (node (lf 105015642742935) (lf 1157540563961659428) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376054815) (lf 8781541981979301953572) (lf 6376054815) (lf 6376054815)) (lf 3490079)) (node (node (lf 117658348617879) (lf 9372026947921477763116) (lf 117658348617879) (lf 117658348617879)) (node (lf 96718788214909369626001440) (lf 5534653800828964536328) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 7584194605) (lf 1126010965705195594) (lf 7584194605) (lf 7584194605)) (lf 3514795)) (node (node (lf 1319065) (lf 8043708269816829296716) (lf 1319065) (lf 1319065)) (node (lf 61028197556295) (lf 9076545758776975998988) (lf 61028197556295) (lf 61028197556295)) (lf 1135043461982863540) (lf 8043492064049366286352)) (node (node (lf 91277957943850287122137102) (lf 945844441829752844) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211661586583) (lf 8781388851895389683734) (lf 118211661586583) (lf 118211661586583)) (lf 69826975227999) (lf 9150296715071022415900)))) (node (node (node (node (lf 4764803079) (lf 9371765730346996776988) (lf 4764803079) (lf 4764803079)) (node (lf 11879702701) (lf 141296774512654) (lf 11879702701) (lf 11879702701)) (node (lf 51133398278219) (lf 9076870023447705403414) (lf 51133398278219) (lf 51133398278219)) (lf 3227907)) (node (node (lf 927837191354318991) (lf 9371873817837565493278) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11585104751533025091610) (lf 909835987185123398) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 2105567) (lf 9076870031144286797860) (lf 2105567) (lf 2105567)) (lf 3391803)) (node (node (lf 10404369013426366930962) (lf 9150548926545760272430) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1630279) (lf 7453223270889304653832) (lf 1630279) (lf 1630279)) (lf 140203907735759) (lf 3375481)) (node (node (lf 1035927981531660455) (lf 9298239994716249522262) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5436448785) (lf 693632415188598798) (lf 5436448785) (lf 5436448785)) (lf 9150697582724241866934) (lf 7527109330774125920272))) (node (node (node (lf 40134926082057) (lf 8855419025868775440412) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482805) (lf 1157559254720086038) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675210) (lf 891797395863027738) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227913)) (node (node (lf 7674638256168252833928) (lf 9371909852132142661672) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107381) (lf 1098989370558283850) (lf 12685107381) (lf 12685107381)) (node (lf 958501) (lf 9003083055948826001446) (lf 958501) (lf 958501)) (lf 3457353)) (node (node (lf 8117414157133615939724) (lf 9372080995515052818484) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13490512009) (lf 909801898767892488) (lf 13490512009) (lf 13490512009)) (lf 13577380161132188794928) (lf 3441021)) (node (node (lf 11879653541) (lf 725157614459142152) (lf 11879653541) (lf 11879653541)) (node (lf 1522263958689046546) (lf 9002758783581515202574) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 1702428837122097210) (lf 7600770210677578252312))) (node (node (node (lf 1269903) (lf 6715398556030482104350) (lf 1269903) (lf 1269903)) (node (lf 65424633159703) (lf 1098966830100152346) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853149) (lf 9224470999834437779482) (lf 14832853149) (lf 14832853149)) (lf 3490073)) (node (node (lf 30238650343447) (lf 8043699245025388494892) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325111) (lf 141303753916524) (lf 12819325111) (lf 12819325111)) (node (lf 16711753897) (lf 1126008766681940038) (lf 16711753897) (lf 16711753897)) (lf 3424597)) (node (node (lf 122608365592719) (lf 8855364999165921312826) (lf 122608365592719) (lf 122608365592719)) (node (lf 15772278987) (lf 6125057699778824273932) (lf 15772278987) (lf 15772278987)) (lf 8121131093) (lf 6346382602065745772560)) (node (node (lf 103915460010125) (lf 1157503178955145228) (lf 103915460010125) (lf 103915460010125)) (node (lf 1777877) (lf 9076870019049658892302) (lf 1777877) (lf 1777877)) (lf 68727732019261) (lf 6346391615862070296604))) (node (node (node (lf 112711552868493) (lf 7822257243650597011486) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639543) (lf 1157555957124677668) (lf 8120639543) (lf 8120639543)) (node (lf 14967070935) (lf 7748542328248197529636) (lf 14967070935) (lf 14967070935)) (lf 3309863)) (node (node (lf 1253401) (lf 8855256906177794457646) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 9002641686692668473352) (lf 1564833) (lf 1564833)) (node (lf 8389500973) (lf 1071972167417954386) (lf 8389500973) (lf 8389500973)) (lf 3211631)) (node (node (lf 3020234789) (lf 9298140910026889052236) (lf 3020234789) (lf 3020234789)) (node (lf 100949364644900102929465358) (lf 9002902897670079692812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2023543) (lf 6715371526736136437776)) (node (node (lf 131403384938639) (lf 1107974028415385612) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076770979996205891734) (lf 7453376400973216923670) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204578889967) (lf 8043537106642709839900)))) (node (node (node (node (lf 2617434119) (lf 7822257242551085383708) (lf 2617434119) (lf 2617434119)) (node (lf 11879686289) (lf 1157559254183215118) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 7748371185964799000602) (lf 52232909840411) (lf 52232909840411)) (lf 3293443)) (node (node (lf 26939175854089) (lf 9150566932148176764958) (lf 26939175854089) (lf 26939175854089)) (node (lf 16845889723) (lf 1071965573770756166) (lf 16845889723) (lf 16845889723)) (node (lf 1777873) (lf 9224480012531250675748) (lf 1777873) (lf 1777873)) (lf 3440961)) (node (node (lf 12550660251) (lf 9371927869829187059758) (lf 12550660251) (lf 12550660251)) (node (lf 1468216364308684806) (lf 9002749773083725561864) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 140203773485231) (lf 3473785)) (node (node (lf 1384489) (lf 9298239996915272777818) (lf 1384489) (lf 1384489)) (node (lf 14027448525) (lf 7305649321597894688782) (lf 14027448525) (lf 14027448525)) (lf 66528440393785) (lf 9371864802941729341456))) (node (node (node (lf 92919001391241) (lf 9372026939125384740892) (lf 92919001391241) (lf 92919001391241)) (node (lf 16443187381) (lf 1157515274522755098) (lf 16443187381) (lf 16443187381)) (node (lf 9224362949183415074970) (lf 909811794372542490) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293455)) (node (node (lf 12147990681) (lf 7600842279266732589100) (lf 12147990681) (lf 12147990681)) (node (lf 12685058221) (lf 1157562556744679498) (lf 12685058221) (lf 12685058221)) (node (lf 1892519) (lf 909835983628353606) (lf 1892519) (lf 1892519)) (lf 3260747)) (node (node (lf 52228882915351) (lf 9371900852629469298742) (lf 52228882915351) (lf 52228882915351)) (node (lf 14564270217) (lf 9002956938666584981512) (lf 14564270217) (lf 14564270217)) (lf 16443662547) (lf 3359103)) (node (node (lf 6789194545579406164104) (lf 738678858701897736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1089990970954121427) (lf 9002902898769591320590) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 139105067163867) (lf 9297870665461944008728))) (node (node (node (lf 1155085) (lf 8855220868584682405918) (lf 1155085) (lf 1155085)) (node (lf 12416639127) (lf 1157562553523453978) (lf 12416639127) (lf 12416639127)) (node (lf 16980353229) (lf 747687705345048612) (lf 16980353229) (lf 16980353229)) (lf 3293467)) (node (node (lf 47832447049751) (lf 8855364991469339918380) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292335) (lf 1157559260625666158) (lf 12819292335) (lf 12819292335)) (node (lf 136354878521512) (lf 9076897071433748742214) (lf 136354878521512) (lf 136354878521512)) (lf 3539287)) (node (node (lf 8191210140627843072142) (lf 8855419042361449857082) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 59928551710733) (lf 738667311950757900) (lf 59928551710733) (lf 59928551710733)) (lf 68727329169461) (lf 7895909104260166680592)) (node (node (lf 103365905588364) (lf 738678858970333196) (lf 103365905588364) (lf 103365905588364)) (node (lf 48934106587207) (lf 693636813235109910) (lf 48934106587207) (lf 48934106587207)) (lf 114852675792889672658288700) (lf 6862900449926877265948))) (node (node (node (lf 17043571204103) (lf 9150422816960100646942) (lf 17043571204103) (lf 17043571204103)) (node (lf 8120639529) (lf 1157533967026012198) (lf 8120639529) (lf 8120639529)) (node (lf 17114587351) (lf 9076707901557701165092) (lf 17114587351) (lf 17114587351)) (lf 3457321)) (node (node (lf 10268893321) (lf 7600896323561772761134) (lf 10268893321) (lf 10268893321)) (node (lf 2105533) (lf 7453124191697502322696) (lf 2105533) (lf 2105533)) (node (lf 1957999) (lf 9003083080138081812562) (lf 1957999) (lf 1957999)) (lf 3342703)) (node (node (lf 99517413531813) (lf 9372081008709192351820) (lf 99517413531813) (lf 99517413531813)) (node (lf 131405532717255) (lf 945832894810177548) (lf 131405532717255) (lf 131405532717255)) (lf 69826975031351) (lf 7600833256674315042832)) (node (node (lf 1071953480082833550) (lf 1157509776159227918) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5973401625) (lf 9002902903167637831702) (lf 5973401625) (lf 5973401625)) (lf 9445881518900173848766) (lf 7895981168451274506268))))) (node (node (node (node (node (lf 141838207991812) (lf 7600842270470639566876) (lf 141838207991812) (lf 141838207991812)) (node (lf 3288719377) (lf 891801246435426318) (lf 3288719377) (lf 3288719377)) (node (lf 8120901657) (lf 9002956946363166375958) (lf 8120901657) (lf 8120901657)) (lf 1056881)) (node (node (lf 9961593097067841052678) (lf 7896125284738862252062) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12416622761) (lf 1071947981584711718) (lf 12416622761) (lf 12416622761)) (node (lf 761945) (lf 9076743930354720194596) (lf 761945) (lf 761945)) (lf 3309867)) (node (node (lf 50031738724379) (lf 9298077843139431333934) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105505) (lf 6051207670890045292552) (lf 2105505) (lf 2105505)) (node (lf 1648386740367253550) (lf 9224480037820018114642) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3482023)) (node (node (lf 10846928735012546469894) (lf 9150666037728258162766) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8781587041621250719886) (lf 9224443970540092112908) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 136905775308983) (lf 6715398548333900709904))) (node (node (node (lf 13745036271621) (lf 9297996768450533867548) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550856885) (lf 1157515274254319638) (lf 12550856885) (lf 12550856885)) (node (lf 67626072629275) (lf 9224110711864247484442) (lf 67626072629275) (lf 67626072629275)) (lf 3449251)) (node (node (lf 82209907429036952849072136) (lf 9372026940224896368670) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124061) (lf 1126008769299300422) (lf 4094124061) (lf 4094124061)) (node (lf 9445732885817342951584) (lf 9002920926362240368678) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162439)) (node (node (lf 51129237069837) (lf 9372062977818008420398) (lf 51129237069837) (lf 51129237069837)) (node (lf 126457663258823) (lf 747672312182259720) (lf 126457663258823) (lf 126457663258823)) (lf 9372026984762366017742) (lf 3244411)) (node (node (lf 101716168335525) (lf 9372081032898448162936) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399313) (lf 9002749776382260445198) (lf 14027399313) (lf 14027399313)) (lf 16712114393) (lf 9372080975723843518480))) (node (node (node (lf 109961364504713) (lf 6862963501421172195358) (lf 109961364504713) (lf 109961364504713)) (node (lf 16443154597) (lf 909815645750247450) (lf 16443154597) (lf 16443154597)) (node (lf 6241869853) (lf 9076743924857162055706) (lf 6241869853) (lf 6241869853)) (lf 3490065)) (node (node (lf 14228357272) (lf 9371765739143089799212) (lf 14228357272) (lf 14228357272)) (node (lf 4228341807) (lf 1098993768604794962) (lf 4228341807) (lf 4228341807)) (node (lf 16577781927) (lf 8781596043866528170054) (lf 16577781927) (lf 16577781927)) (lf 3539279)) (node (node (lf 52228882882575) (lf 8043681238323460374586) (lf 52228882882575) (lf 52228882882575)) (node (lf 181425459019851) (lf 639588120148426764) (lf 181425459019851) (lf 181425459019851)) (lf 16846315731) (lf 3539327)) (node (node (lf 19998916654) (lf 909815644542287880) (lf 19998916654) (lf 19998916654)) (node (lf 1531274456747122770) (lf 8781596013080202592270) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 9372081034555501134010) (lf 8043618169236979400728))) (node (node (node (lf 9887797121270329483268) (lf 6863008537417445982238) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12282290327) (lf 909817295487451172) (lf 12282290327) (lf 12282290327)) (node (lf 8523604059) (lf 7453376408669798318116) (lf 8523604059) (lf 8523604059)) (lf 3490077)) (node (node (lf 118209782161559) (lf 8855419034664868462636) (lf 118209782161559) (lf 118209782161559)) (node (lf 516153) (lf 1126035157578367094) (lf 516153) (lf 516153)) (node (lf 137454927306954) (lf 1071967769371443274) (lf 137454927306954) (lf 137454927306954)) (lf 3440993)) (node (node (lf 270353) (lf 9372026955618059157562) (lf 270353) (lf 270353)) (node (lf 990906280989769868) (lf 747674511205515276) (lf 990906280989769868) (lf 990906280989769868)) (lf 136905641074869) (lf 7526983229984559317008)) (node (node (lf 7449468967) (lf 1157533965281181708) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 7453223278585886048278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153060609204125884) (lf 7895918118056491204636)))) (node (node (node (node (lf 1006706695) (lf 8043591149838238384156) (lf 1006706695) (lf 1006706695)) (node (lf 3288670225) (lf 945844441963970574) (lf 3288670225) (lf 3288670225)) (node (lf 14564368537) (lf 1107967979624955926) (lf 14564368537) (lf 14564368537)) (lf 2105585)) (node (node (lf 11745353871) (lf 8855364983772758523934) (lf 11745353871) (lf 11745353871)) (node (lf 8254890043) (lf 1157560355305472038) (lf 8254890043) (lf 8254890043)) (node (lf 1827037) (lf 1107975676206350372) (lf 1827037) (lf 1827037)) (lf 3391797)) (node (node (lf 50031738707987) (lf 9150512897748741242926) (lf 50031738707987) (lf 50031738707987)) (node (lf 1671368) (lf 6051225685288554807304) (lf 1671368) (lf 1671368)) (node (lf 140203907735787) (lf 1126034055449444460) (lf 140203907735787) (lf 140203907735787)) (lf 3252619)) (node (node (lf 1324087980348203014) (lf 9372081009808703979598) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 7583965263) (lf 9076473702282449567758) (lf 7583965263) (lf 7583965263)) (lf 140204310323383) (lf 8855220860888101011472))) (node (node (node (lf 40134925950981) (lf 8043708243428550230044) (lf 40134925950981) (lf 40134925950981)) (node (lf 16241836212) (lf 88520753250326) (lf 16241836212) (lf 16241836212)) (node (lf 138003676356819) (lf 9076545766473557393434) (lf 138003676356819) (lf 138003676356819)) (lf 3383707)) (node (node (lf 7674566190327676371080) (lf 9371765736944066543656) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094009373) (lf 141300801044554) (lf 4094009373) (lf 4094009373)) (node (lf 16242262246) (lf 1098969576329019430) (lf 16242262246) (lf 16242262246)) (lf 3293511)) (node (node (lf 10478164998020239958028) (lf 9371864822732938641460) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1477229061658451976) (lf 9224119709167897591816) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 9372022478413690945710) (lf 3375485)) (node (node (lf 12416524455) (lf 137449759055994) (lf 12416524455) (lf 12416524455)) (node (lf 50033618214931) (lf 7453232281387094294542) (lf 50033618214931) (lf 50033618214931)) (lf 69827377979451) (lf 7526974227183351070744))) (node (node (node (lf 1171597) (lf 8855211861385427648542) (lf 1171597) (lf 1171597)) (node (lf 16443154597) (lf 141297579819034) (lf 16443154597) (lf 16443154597)) (node (lf 8389369885) (lf 9003083049351756234778) (lf 8389369885) (lf 8389369885)) (lf 3408153)) (node (node (lf 1237015) (lf 9297996777246626889772) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 1157562557281550418) (lf 4228243487) (lf 4228243487)) (node (lf 16712081609) (lf 1071965570348187718) (lf 16712081609) (lf 16712081609)) (lf 3293523)) (node (node (lf 86441664369572614550798350) (lf 9371864826031473524794) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14698520779) (lf 9002686724887965515788) (lf 14698520779) (lf 14698520779)) (lf 8389599349) (lf 7526956208386795044880)) (node (node (lf 7315234829) (lf 1157559253780561928) (lf 7315234829) (lf 7315234829)) (node (lf 14832804051) (lf 1107963581578444814) (lf 14832804051) (lf 14832804051)) (lf 9372076526007534436538) (lf 9372026936926361485336))) (node (node (node (lf 13758603405) (lf 7379535385880762466334) (lf 13758603405) (lf 13758603405)) (node (lf 135801968320663) (lf 141298250907684) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604047) (lf 9002902910864219226148) (lf 8523604047) (lf 8523604047)) (lf 3309861)) (node (node (lf 117659959230615) (lf 9372080991117006307372) (lf 117659959230615) (lf 117659959230615)) (node (lf 1564861) (lf 7748263089678137262088) (lf 1564861) (lf 1564861)) (node (lf 68727060930637) (lf 9003083075740035301450) (lf 68727060930637) (lf 68727060930637)) (lf 3539297)) (node (node (lf 1319057) (lf 8855365009061525962828) (lf 1319057) (lf 1319057)) (node (lf 43435743043599) (lf 7453376395475658784780) (lf 43435743043599) (lf 43435743043599)) (lf 1117027414004367540) (lf 8855148803294062952464)) (node (node (lf 97318524477583) (lf 141296640294924) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798002144061571270) (lf 9076536757075279380502) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 115457138711704186634747966) (lf 9297870667660967264284)))) (node (node (node (node (lf 1543626759) (lf 7379535384781250838556) (lf 1543626759) (lf 1543626759)) (node (lf 11879702697) (lf 1071945231530573838) (lf 11879702697) (lf 11879702697)) (node (lf 67626206978075) (lf 6125057707475405668378) (lf 67626206978075) (lf 67626206978075)) (lf 3252619)) (node (node (lf 9346855575561) (lf 8043735266125826129950) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107355) (lf 1157536168196784198) (lf 12685107355) (lf 12685107355)) (node (lf 1826977) (lf 9224443983734231646244) (lf 1826977) (lf 1826977)) (lf 3350935)) (node (node (lf 10404369013426501148690) (lf 9371909855430677545006) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 47834058006599) (lf 7748371176069194350600) (lf 47834058006599) (lf 47834058006599)) (lf 140203907735727) (lf 3408249)) (node (node (lf 126455515512999) (lf 9372026971011221946454) (lf 126455515512999) (lf 126455515512999)) (node (lf 7583965257) (lf 8781343811501069385742) (lf 7583965257) (lf 7583965257)) (lf 9372058511608756486326) (lf 8043618164838932889616))) (node (node (node (lf 79791760533807327459983364) (lf 9150566931048665137180) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11363716799950966136868) (lf 1157560354231730198) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8191345281055680184474) (lf 8781541976481743814682) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3178765)) (node (node (lf 1812127763) (lf 9372026945722454507560) (lf 1812127763) (lf 1812127763)) (node (lf 12685107373) (lf 1157559258209747018) (lf 12685107373) (lf 12685107373)) (node (lf 1958119) (lf 9076897053841562697766) (lf 1958119) (lf 1958119)) (lf 3162443)) (node (node (lf 1302559) (lf 8043618185729653817398) (lf 1302559) (lf 1302559)) (node (lf 1712329) (lf 9002920909869565952008) (lf 1712329) (lf 1712329)) (lf 1153054011731607728) (lf 3473789)) (node (node (lf 12416524453) (lf 725162012505718792) (lf 12416524453) (lf 12416524453)) (node (lf 1522266157712302098) (lf 7748524301755060109326) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 1702429936633724986) (lf 7895918115857467949080))) (node (node (node (lf 1663119) (lf 6862972508620426952734) (lf 1663119) (lf 1663119)) (node (lf 11437260579666835849238) (lf 1157559254988521498) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14832804045) (lf 7305658340891777351716) (lf 14832804045) (lf 14832804045)) (lf 3522841)) (node (node (lf 47830836387863) (lf 8855355984270085161004) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325103) (lf 137449758998636) (lf 12819325103) (lf 12819325103)) (node (lf 136355549855944) (lf 9003083073541012045894) (lf 136355549855944) (lf 136355549855944)) (lf 3473749)) (node (node (lf 7010483411371519295630) (lf 9371873833230728282170) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 15772377291) (lf 7305649320498383061004) (lf 15772377291) (lf 15772377291)) (lf 66528305913909) (lf 6420169578360718196752)) (node (node (lf 846773498580074636) (lf 1157507577001721868) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1810645) (lf 9076897040647423164430) (lf 1810645) (lf 1810645)) (lf 68727329366109) (lf 6420178592157042720796))) (node (node (node (lf 112711552966797) (lf 7896044219945569435678) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639449) (lf 1157560355171254308) (lf 3825639449) (lf 3825639449)) (node (lf 17114587355) (lf 909817291930681380) (lf 17114587355) (lf 17114587355)) (lf 3326247)) (node (node (lf 10330573028833030774806) (lf 9150404811357684154414) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 2105535) (lf 9076428662987640897544) (lf 2105535) (lf 2105535)) (node (lf 7315497005) (lf 1098993765584830546) (lf 7315497005) (lf 7315497005)) (lf 3244399)) (node (node (lf 2751766533) (lf 9371927886321861476428) (lf 2751766533) (lf 2751766533)) (node (lf 100949364644900102929432590) (lf 9224263826554996965388) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69827109511255) (lf 6420241635954756255760)) (node (node (lf 131404458745999) (lf 1125988426924900364) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076798002144061472918) (lf 7748524306153106620438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140203773386943) (lf 6420241642551826022428)))) (node (node (node (node (lf 4764917767) (lf 7896044218846057807900) (lf 4764917767) (lf 4764917767)) (node (lf 16174686381) (lf 1107974028549603342) (lf 16174686381) (lf 16174686381)) (node (lf 67626341195803) (lf 738675008532152346) (lf 67626341195803) (lf 67626341195803)) (lf 3318163)) (node (node (lf 44531361898505) (lf 9298140884738121613342) (lf 44531361898505) (lf 44531361898505)) (node (lf 16845856923) (lf 1157555959406379078) (lf 16845856923) (lf 16845856923)) (node (lf 2105561) (lf 891803992932794406) (lf 2105561) (lf 2105561)) (lf 3473729)) (node (node (lf 14698373275) (lf 9150666020136072118318) (lf 14698373275) (lf 14698373275)) (node (lf 1468220762355195910) (lf 9076536749378697986056) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 140203773452495) (lf 3506553)) (node (node (lf 22542605918217) (lf 9372026973210245202010) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448521) (lf 7453223274187839537166) (lf 14027448521) (lf 14027448521)) (lf 113643749955258445950812216) (lf 8855364976076177129488))) (node (node (node (lf 110511187435657) (lf 9372080982320913285148) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685058213) (lf 747686059164614682) (lf 12685058213) (lf 12685058213)) (node (lf 9224371956382669815962) (lf 9002920919765170602010) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375377)) (node (node (lf 14295474329) (lf 8043564137036567134252) (lf 14295474329) (lf 14295474329)) (node (lf 16980091061) (lf 115459526328402) (lf 16980091061) (lf 16980091061)) (node (lf 16577847527) (lf 8781560015069509140550) (lf 16577847527) (lf 16577847527)) (lf 3293515)) (node (node (lf 34636696870927) (lf 9371909859828724056118) (lf 34636696870927) (lf 34636696870927)) (node (lf 1663051) (lf 1098953083654602760) (lf 1663051) (lf 1663051)) (lf 2007283) (lf 3383707)) (node (node (lf 3959808045) (lf 1157515273314795528) (lf 3959808045) (lf 3959808045)) (node (lf 133055269994707) (lf 909805197302775822) (lf 133055269994707) (lf 133055269994707)) (lf 139105067163835) (lf 6715371531134182948888))) (node (node (node (lf 24740957921293) (lf 9297942726354516951070) (lf 24740957921293) (lf 24740957921293)) (node (lf 16577405111) (lf 747687708901818404) (lf 16577405111) (lf 16577405111)) (node (lf 14832738461) (lf 8781397866791225835556) (lf 14832738461) (lf 14832738461)) (lf 3375389)) (node (node (lf 84023517546404981246148614) (lf 9298086849239174463532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819292319) (lf 1157560360137310318) (lf 12819292319) (lf 12819292319)) (node (lf 136355549610152) (lf 9224471024023693590598) (lf 136355549610152) (lf 136355549610152)) (lf 3359067)) (node (node (lf 1318945) (lf 9150566947541339553850) (lf 1318945) (lf 1318945)) (node (lf 12249052440094493458444) (lf 8781388846397831544844) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 139104664576213) (lf 8043483056850111528976)) (node (node (lf 103365704188044) (lf 1157515273583230988) (lf 103365704188044) (lf 103365704188044)) (node (lf 65426781003847) (lf 8781343815899115896854) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792889672121417788) (lf 7379409283991684235292))) (node (node (node (lf 25840603766799) (lf 9297996769550045495326) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639513) (lf 909818394999078950) (lf 8120639513) (lf 8120639513)) (node (lf 14967038111) (lf 9224281854147646013476) (lf 14967038111) (lf 14967038111)) (lf 3506473)) (node (node (lf 7969822190145161576584) (lf 8043618181331607306286) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515681) (lf 7748272096877392019464) (lf 1515681) (lf 1515681)) (node (lf 69826572574799) (lf 9076870056433054236754) (lf 69826572574799) (lf 69826572574799)) (lf 3375473)) (node (node (lf 11544101029) (lf 8043744299713359953998) (lf 11544101029) (lf 11544101029)) (node (lf 113813078204559) (lf 9002956940865608237068) (lf 113813078204559) (lf 113813078204559)) (lf 1684412239320891446) (lf 7895981161854204739600)) (node (node (lf 1071961176731410574) (lf 738678859104550926) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120901717) (lf 9076689879462610255894) (lf 8120901717) (lf 8120901717)) (lf 2105473) (lf 8043555121041219354652))))))
set_option maxRecDepth 524288 in
private def p23634 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c40f049cf8c1218344a1893d07fe182c4a285510c1e25046ff84ef127613c446385ff060a0bf42d187190c4e190c19d8df3139e1e4c10985730ad637f42558df103c137f602e80750f26059c6fe4e0387fe168a700c6090c1e25043058945061624ec2778dff8676272a6fec39b015137ee109839b0a6937e6159844f0b46178438b8df78e661cc26fac0c10f8937ce2518307060a01d405a46578c5a195a6f8c17d09b137be08385b114b914b64f781cb14dd14ae29684a90a5537b62a4829f046537ae56881e7150937a6554836d15c1354629f8d509bcf0ee4366c0070d9a1be430c4dd18c1e183430484bf1ba2149a6b9cd350d951c8e0288a4e8c631c8c31846778cee35cc18f4de588420eda22aca9b06de285208dc455023604d208ec2d9023a056a6f1c21b02fa06f26e5c4950c12372a6f0c2f7092a056a6e1c48d1b861b9a6efc48d0be21cf4371468f8d1e08da6eec549045d376e29d84ae9bb309140c04dd78d520c7a6eac495092e0c226e9c69b05d9374625685909b9f09140654dcd80b20e141c484c1065136fe6df82ec9b970e141c584e30a5137260d682709b8f15141184dc58c5a1bba6e1c5a11b83189c38c46eb837a1b1625e819a8d1718ac375848c83a30ac422684f903a20d8434586ed0d8936fe34c873d8e7e1cf2325c7250c9536f6644842318fd196608b86cb0e1e19626ddc3ff079536e609180c49b6f0a741318db58a9208ca53dc17d03ad29e653c8a7b061136ce0b680ff093e0c226d8c17d03b136be2a084ae834f069c0c0440f818a103c0654c91993612c46484dad98f636ae2588c769b530a341228230881f103c07f4da7848a031247cc34311f207126d2c4e1098612ba6d1c263061103fe0b680fe82af05a416c81568d071a0c3384da18aaa1b2a6cfc6e10e55367668e86b89b371aec1dc4d99898212ba6cbc08b0ce63656387863a9b2712fc25746138d52184c35c83429b2313842574d8f8e6619826c6c6070a66362e17687050e0e1a7a6c4c3d30781186e00181170cb6186c35e83468e4f1b2c38787269b0f151425746d98e7e1b62378c7230de1361647c83449b0735343404d81849e060a326c6f90c9935fe307860b0c12263c28089889213183c30586091252248c2778908924b1094492432b865613842a48d7f095d1abe37086ae9aff12dc1954d7d83ca071a311c6230d1135ee343861f800e187630f861c9af30d1c47c81c69ab7356c18e4d778c4619da6bac677064235ce31186b08c731c9431c4d718042183c30684d709b20cb40ce831d03161abc37086749adf12dc26b4d239a460c726a5c31d0d52184c35c83469a8b0ee4695c6bb064134a625b84ae9a4b1384550c60f0c1212dc293492587be0c8468b86bb8d521a0e39286c88aab1c3c35d432b8c16182419585550a9217122aac5550656185e2a484ae8aab34ac25585551a9634922acc36506251556195860b0c1212ac2e3860d1a9234a414684130aaa295c68c86830c2e1b2c5508d168aab0a3420984b1030a0bdc18281fb0c1a182c5278d450176079c34186170d960edc2aa855912492a8625c8ae307be12ec55046cf8dc21b3a6b6c6f90d9935ae19884d69ad300840c64d6783ce070a6b2c4b115a9358e00c81eb031d34ae195860b0c12151c2188d2b0b8d2b7e56f836d1549355625d83828c6f1c8c31b4d3d8c1a182c69e4d53868a351e00386bb0c2b1c3c30a4d2b851a104c6958d4707a60c4a6a6cd1d0315351e5598359068a1afc30f868715a2351c6a88d569a5712bc14684131a5534be2be89269a5734ac6a884bb1a5e34646a6868706da353a6a8c60d0c16091c2b64d4f91ea0d1a695cd4d1a321a1c30f86bf03ce0bf418281d9030a0bdc0fd8345068e0db446184bb1535230e307860b1aa2230a47cc68711eb1b8435f432b8c16182425684e51a5617246a78499092a10dc209818505ee0c140fd84ad0952183c3068d5315a2079c19583470d72184c3388d5504650cae0c2860f0c120c0417b836906da2a6c6ac832b15aa0fb4518827104aa23d427f88f89ac30db46afc3471abb0c846adcd370d71354e6a78499092a10dc0c282f7060a07ec256860d0c16354c2588d3d15b93566306860907d616426abc4b115b9354e20984ad0466079c6a986130ce212a4307860d1aab094469c81889aa71a0435c81c3068a3546307860b09e613e44904d4f8932125421b84ad1a9b2abc306860b09622adc69ec3d10ad5230e46184ef118134ae0c284e5095a183430585c31a562abc2588ab70ada091c6a14d2b895a0a34254860d1a7a183c6a68d291a7234aa699c4b115c534a66948adc9a57061417b830503f6079c68c86810d0e184c30f86710d7e062c00e80211a9e34cc6978d2b146a12c45184d2f9a5e2a826a7c60f0c12246448e84ff068d35362568d4b8c1a182c6a4c2490ad9351e68c81c5039a29d26a2cd1915a1350e254860f1a8318341828d3f8602135c26c833b037934f6306860b149e12c452b856d048e12cc51e4d3b8d0e071a69cc19d09b134de39286a89a6b1c3c3414d3388463492698c0211a4134be2588a9a9a5b073c1ae88d49a5712b41f683c29a5312c45684d2789e613e44ce4d25959212c45604d23865a135a690c18f1a3f1a0468ec7250ce1346e1b683209a33079c0e34d1781760ee268ac021031d) (ReplayFast.packedGroup 6 0x125417e82f7009e01440298a0506560a8421d8a2512ce16c44cf492f8c1e182418282f700f607940fc89229257183c30484a31b9614aa46cc4b709b11cbe0b280fb01521c66328871b0c851a4e4c880c3126519e6213899e8343030c33088af1079052e304860f09460c1418380b30f4a12541c88395131605141b28384817f052c3078609009e014402980bf107a19043ce81a08c83182c304860f134a18344d185510aa62644060893284af07a454442098e7e1a4a0d0c60b0c12183c4d282b3089e0c1c6f088a7019e18344d185ff0932125452b8a1d020a04fc4cf843b0b560cac2ee8a8b0e5e099c31781410d2609d412b414b860a0c0417e82f7029636ca05fc60b0c12183c4d2860d017e268a0a5c3070c16182430789a50c1a268c24a82f7009e0574453814b107a02fe05f871900de01b44c8814511da15440b9c4f915a5052e0b0804f0046017430586090c1e269430689a30bfe0c1417b844f056622bc33086250cf21a6c32088ed029622dc13e820905da0b3c16682c9124605044b381f9030a089c0d081731265052e304860d0c1e268c021803d12d61e94105814a8c83182c304860f134a113c0b0805d115e19843128641009e008c18282fd05ee01a403887a5028a0e540548207041e248c45b81f9035207620a5c60f0c12182c4d2844f073217fc20181630dca123423689970d361904159849f060202a405280230066052c3e782ed01fe09d407381408cab1bb432a48c794fa079c54f48b38c1e182426181f50a5122be159812e91172054371486d8ca21c6c37346298c52191237fc6ff102b1cfc334470d8e4a1c323e4c0511bc11f1607e80ee8c9306e40c043978c1e182c30483970c9226923cec60d0c161f123c9c0b50f491c66306860b017e02f42b947038c1a182c30489a70af6266a35ac48d0b463704373464989e623ba1cbc60f0c120e5a2edc60f0c1a137a1cbc4ef09f223b2156c3d906250516307860912f2182c4be84e9028a083619d830e828f183c30684bd036213620a2c793072e0c1c0a3814504ce08340298051009e1ad41568de115b203ac2a480bd045d05163c9804f0289051e4e5839714de182418283010c910516307860912f2128c182830701661e7410985ff073614d438286290dd21a7c38186270e3228544d6860d12f6182c4be849506020bf417b8a311b6605743e4888b080e09fc0a381450b4612342ed82ec8f8b14fc6a44649837a2a140cf88b28c5b18b43244793860a0e5c304860b12fa183c4bc82fd03c22364278852c8d6b128c1838305127a01e2347c5ff0e2e168a020c4a3060e0c1402080b4872f18241cb8245125d1136307860d097a06ac26c43978c1a18244bd860b12fa154c1cb8d5115a50e5e304860b12fa183c274897886c31984399864e856318a438242ad8b561824305897d0932125417e82f7054210ec4a785b112ed083618282fd03b1052609181c909e2017c03c89ee8283183c306860b0c1217fc4a2894112860d8449c8397080605043e2816504fe0ab4463820d09e214d438186270ca203ec0a4805d0c1205043e283611272128c1838305004600cc05a879282931824307894106c224e41cb860d1286182c4a282ad118e13c42ff820d0a6a1c1431486e90d3e1c0c31386510e02189433082b115a6154c49581410f8a09fc0b2844d0806030c07b814910290ab6304860d12860d843058945060a0bf4156855312560764307860d02fa137a156c6090c1a250c0a087c504fe0ac4307894106c224e420183970c1625142ff8ad30b4613bc38e893b0c521ad4197860902821f141b08939004600cc6f9879282831134304860d12860d8449c84030c1625142ff830505fa22bc43680c1017e24ac40a82ad04f2168c0a0871703c218940b8868e90db1134304860d1286182c4368944915f0ac422686090c1e250430689430c16251446384f115a621b62a980c112550ac622686090c1e2504306836112720e5c30589450bfe153426b84ab0ada21b4463820d09e20ac429a87010c4a1cc42f0844f01862052436c60d0c16183c1b084d7095615b425e84df0a9a1134304830506020bf46f1817d004607846fa805d0c12183c4a0860d12860d8449c8403072e17fc13f85a30e32189c0a081650c8620540398793042602a20a0c05d0c12183c4a0860d12860d8449c84030c1625142ff8df9028213bc3c98075127511361b083108727140c56843618946273c01186090c1e2504436893b0726182c4a284ef089a17fc1838305115e01741b086c30c4a1c0429a82130f2624f602780b2915f1824436893b139e008c2518307060a02d46fe879290db22bc4368ad306161824306860b093e12542b585390a7a2b54560833115360fbc1ef893e90db182430689430c1625142a8830b127905063058609128a0acc227860f12820e6c10981670c1a250c2ff83070b461c5c38c86250c4e198432186e7025a02942468101028201ec6f0886c915f18243058945115e18344a185ff061624f42a883ff0892168c38b86250da60f2a6fec6090c1e2504305894509de0c1417e89ef00c607744634149819e182c30489450bfe125418382f7089e0acc246812d05da0524080815910d9273e6ff88af1c02273a457c6090c1e2504305894509de24ec27888c70c1a250c18282fd04fa09e4457892b02fa)) (q (ReplayFast.packedGroup 6 0x184031880081330cc4188403f8666011a011c79d05fa02fc24c83070c12183c011883d007e04d40738ad2807f18243078023107a182c4d2860d134615442a98692804702fc30586090c1e269430689a309460c1c182830105fa0bdc01f80cf004602d46d987a50f9e02640a28061136600c445b879d13e6154c499809f072e27ba04fc30505fa29ea04cc4a3017e026424c8366804718243078023025e264404f87cf0c16269422782b302b218344d18407046d0396524835d13b5027e0ac80990c16182430789a50566113c0b180bf0c1a268c2ff84a309320c1417e8641018224cc09586630cce189c31586910e72027c2f0817103c203920acc099007e033c30786090932125418382f7020205644538105133e0f4c21b412f813200fc067860b0c12183c4d282b3089e18344d185ff0932125418382f70aa20ffc097810102b2229c082899f087610dc2d583ab0bba1cd43138172825f1824306860f13460ffc30589a50aa20acc2278163025604bc331423782c609fc07d83610255026602c80988297020450a40a182c610ac36f862f0cbe04aa04cc03f019e02fc3078609092a0c1c17b8159114e02644cf810508d2276c0a587cf0c12183430789a304fe101c30589a50566113c0b180bf0bfe128c183830502561984312864f0dca03ec246802301421e4a0a5c6090c1e0bdc24a803f019e0c1c0ac88a7020a08da04cc6090c1e052c04c87cf046f19043ce8a568133052c304860f05ee125401f80cf060e0564453860b134a18344d1849f0932035c06a89970282026411b8991077610e41f984e50b16171a11bc60d0c160f1411b40998c12183c30689a30296182c4d2809b0132264411bc55114ae09242b941738daa0f220a5c6090c1e0bdc24a803f019e0c1c0ac88a705fa040c4b381731322052c2d582a082e7182430782f7092a00fc067830702b2229c0818967013602643e781390c82015c3ce8a1c8133182430782f7092a00fc067830702b2229c24f80d701aa265c0a083bb01320fca0a5c60b0c12183c4d282b3089e18344d185ff0aa20ffc2ee8735025f189c36a83ca81ff0bf418281d7028a0e5c296409b85fa0bdc27282a0813312e42c584ae807f00fc3128661013603fc304860f017e0bf4182809903c2073c47640ff8c12183c05f82fd060a02640f0852d11d9027603289ee8133026401f86250da6182c304860f134a113c30689a301fe0c2c04e899081ff051407f803f0c4a198404d40ff817e183c304830505fa01940ee88ec81cf128c24c830505fa01640ee80e586ce0e5c0a24099813206e42ed409f8aa609e411b4099807e1894330860b0c12183c4d2844f02c602fc30689a309460c1c18280b50f4a03942a98933115e017c476817d0bb61824307803f0c4a027c04c899081cb183c304803f0c4a027c4c887310cc2182c4d282b3089e17fc2ee85ab0c12183c30589a50566113c0b18499092a04ac08083d907a610e45648425133d027e304860f0da6182c4d2844f0c1a268c04ec5511b75026e304860f0c1626941598043889e010a04cc44d0c12183c2518305060e02fc05a87a5007e189436186610c162694159844f02c6126424a830b028a01841ca812d13c60d7c080832b067e27e421d86788087058c097403f8c12183c0b1860d1346193c01f87cf080e09fc07b403f8c12183c0218933007e19041248a34807f02fc304860d0c1e128c183830501321e9405a803d007e137a04cc6090c1a183c4d18099132e0fec372866b0c1626942278163017e17fc04e82e704ea050407180fd114e11b42468151013e026c4d9409d8e2e18243078043126618344d18099132e0fec04e869b0c16269415981630bfe0bb4320859f0af6050407188a70592089c4b3409d85d61824306860f134617fc32085a281331824307804312661c5c30689a30bfe039c0a082750c820304701899080871a6c335864f0c16182430789a50566058c05f860d134617fc2518307060a154c13c814b0f9e05cc24183fb0806265c4b5809901ca039c4538141059a0bb40a8807b01621e94021809c81331e7451a40438c1e182424f830105d2083c04c88b702a2010c45380e501fd0276304860f0c1a268c0b9840312d60fec4cb84830c9e052c3e782790d3619ac30589a50566058c05f85ff13ae039407388a702820b341768151041e027445b8043136505ce304860f0c1a268c13c860b134a154c347414b84f2058c20380f6817f182c304860f134a18344d1805d017e1f3c0b2840704fe248c497860b0c12183c4d2860d1346052c499855300da01bc47681450f3a05ca491c60f0c1202fc3e787c9114e035c4cb80cf0c16269430689a3029624cc2a98923093e125422483f30a9636e441e806d00de23b469e8173028911263068609098e09a40d0c5450b25052e306860f124612f426b81470662182430784a3060a0c1c124804f01661e9402984490f92229c30689a3017e1f3c203816500ba182c4d285ff092a052c1c2898b08e202042468a1d0dca154431281a1132119f6383867c8893182c304860f134a113c224883d01862642328c71b0ca124be41e844f115e0d8407b469d8d3a0bb23e4c307009e1f22491c60f0c120c1c18282f7009e014449c81f91bc2248c453807f0f4a01ac0348145072e24bc54249398c16182430789a50932) (q (ReplayFast.packedGroup 6 0x154524849905fa0c1c02781350c12125418282f7054210ec55e839303f6023c349439394922af41498499092a10ec30583930bd62aec2638a8103ce0e5e47f85ad12050e4e3048023025e140c4ab41a9949212ac307860905fa0bdc26184c10a562a0454b81e3065600841508abd0526071c34081738e4a08cc3388251031d027e04e84ab0952183c3058609060e128c24c830505fa0bdc32281ff1432283402980590162275409a8173142a073c04f81a90b8a0d3c05f864f11ad06a64fe860905fa0bdc51282a1052622e446885051195027e3078609013e230c282850111b905ce17e805302e5027625584a90c1e182c30484a309320cfc3988661009e01541b384b70cd20cac2e385c5051a104c04e8145068a1afc3708687038a071c07f85050a0225ba07fc9f1039e2b4204ec49905fa0c1c09a830505ee1c1404e81e303f635e4264836d13ce0d7454d409d8c1e1c1419f839301fe02746bc88c309fe27bc032880a813b183c28285011afe20c427c809c81ff128c24c8367060e0c1413a839701fe02d454281a902fd0e4e30781c50d0e1b8435f8347072613fc28288c08e0b27c41ae8ad087271824011839707262312334c4b709320bf4183804f00aa04d4251833f06ce125418282f7054210ec3c9879f0dae19a438280e68cd3182c251833f09320d9c0a286690cf11e7e0a2860f12e625244b684ff0da91e4e19f8499092a10ec17e8307026a183c304868f01ca0a4c213895312ba20844b188cd09fe01944f8478b919216cc46a4761867e126424a843b09460d9c4fc8a5d15b234b40e788c9021a212239ac95d104225840a4879681cb039452746d3919a16bc474468f93f20d7456c46618e620cfc18282f70c8e07fc50c866100a21b4c3988305067e191c17b81ff1432198402889fd0932125417e868e8cc3285419f84a3093219841b389d503ce073c1ae88ba8e6308dc02780510e621b4e19586d28e6308dc027805113fa12dc19f8499092a0bf417b868f854210ec512868f0526109c4a947079b0a0712382c4bd03f5039e07387038a0a140c01140e78c1e04bc27f8901101616cc07346d794a6109c57046d594a60a4c57046d3897a2812361c4bd15011a6e3c58799010a1d9a330c4a309320d9c24a89d5141a281450a84c309920d741c48a1914120db4330469386be131c2f58aba8d230204041885a8d1f182418282f7143227f4512836d084e282426484c5040228842f580230a06247233cc9f9094612641b38ad906ba198233bc60f0c122254447850110b119a62d689708ccf12ac254860b0c12171c08f85c48cc725d44b984f111a919860a2860f0c1625bc327c4ff11a613c44b840698f92183c305890d111e262403f879f00d601a44b784f911b9191e25484a3092a191426083848c7702dc09c80170c2b022c00386150c7519163078609060a0bdc2958527098607e2320c16304f603ea31fc0330416017c397455f8abe12ba317c21d016118ae284834311ea1bea23bc4770bf9189e47b8d2f12291146132823305b203aa1d1c3a308a2129a299c6070a650a2e305828b0aca16a22abc21d03b9150e15985de89e7123c2498366878f1234445815084fb0ff406b80f6829709fc203848d10da03da01ec499007a015417e8307009e04d4251830500ae052c05a82758946126418282fd03ba0d9c05f414b86760d9c18740bd8cee0632059c4c5016500f601e80bd066200f2094c27d034902f6307860d0976135a059c5431ab100f6307860d029613cc25e803d017a135a01ec30505ee182430584a3060e00f405987a7092a0e2c0ff8626817b183c304860b09460c14183803d01661e9c0a5860d09e612f426c812900460e6c1098167134e17fc24f849505fa13f449585330322075c382894511de1c1c13a80ff0e3a194c36b830b13260ffc2d085a30aea1c0c2ab83f707de24d406783ab01ee0f1c3e8844b017a20fa279c6090c16128c1828307007a02cc3d3860f0c1a0c0431581bd11b1052e304860b09460c14183803d01661e9c17b844d0c5612dc0fc892a8253182c30481290f9222aa094c0530c1618240a5883f00ba008c2518305060e00f405987a70736084c3078499092a0e144c78081025228340808105020626844b4843b14120db419585c31432281426185268297182c30487c91156182430584a3060a0c1c01e80b30f4e008c24a805300da01bc1c288ef12fa263c279814a807b0cec304860b0c5e1f44306860f09be06c401e87a71ade18ae2518495060a0bdc315462f8c1a183c07a84df0362011c2518305060e02c4307860b0c12125417b806b00d2014c4be838503f20e5c494852b1bd518ae1c582010c4f182c304898f004624a4281860b0c12263c30789290a56020c50c46258dda191a2f0c213073602922edc3d90621162e29c82e5897212ba094c167010211c4052863f0c8a1cfc38386690cca053c17281288a6b183c30684bb1ad511b6199830e88071bb433343fb8a7212ba1afc35f107620a408687f086bf0d7c440810512c50f2e25d84ae879314fc1248230872b043452e40bf828a0e5c05f436184fa362c29a435f820e040c450423785fa05ce18281dc825f1824097880c82b30a4c0e2412f8c161824494891d1bde2412073c10714b902fe304830505fa27bc0ee809f813e1d840328784813f) (ReplayFast.packedGroup 6 0xee23c8cd97031d18f6370863c8f1f0f94190478b884a345a3c4c89500fe1e82388c6f90e211ca637c87288ec31e4404088608e0f2aa43838ae88e5b0bf417b832b05411c163968705153d1cd6307860b121a13c4488425783ca095a398c3211a6e1a02396c37106e62a5a383c3df159d1c161b78ab28def183c3058023133a16bc4ae46f58642142436186aa8c9f193c19046c38e1e1bda349cd47068d1a2627480228cf317ac2db4671884e0d1a334c4b115911876003861d0ce903fe01080fe8c9f1aac2f5870f0dee1432313c64f0c4d199e4c6890f0a02261a330c1cb0389193e1ef83e51459191e13380f28c8b0f8400f838a8c4f2b341f08a368af71abc19045798b6e1c9c1dc45778e06183c30489550a02255a281c6890b6e1a5c3964395831e0e4e128823287170c841a5c0070d521c9430843078e4a375a13ac6710e4a1a040e342378c1618244898911029316bc2d68d78828317ac286412f8c1a1824313812f0af215dc479412f8c12183431381410af6245a08dc7250de903fe6ba818e817f16cc2d8803c813b2b441b68a9a811f17ac07f406d85262af2034c4ab0952183c3058609060e128c24c8495060a0bf417b808f00f6140c0ff806d0b8e1714333811d00d2014c1a9834f016204d40ee80bf029201b4333832b0a061982034c06d0cce0cac03486c280db0c14047807b05ee140c0ff80690c1e128c24c806d00a201644f5809d156607a408d8367155e24240e78396823708dc03640ff8c1200f448e85b11209039e3068609007a153c493406d860a023c03d82f70a0607fc307860b060e128c24c849505fa0a84036839300a602c409a80e707160d2c1a984c9017e0e5408d81e90c9e023c2818495094601ec036839301ce0e2c2648053060a0bdc0ff834b06a60bf415083070162126409a80bf0236047c00c839503d20da4255823304a209d46b140e789320bf41838053026a01ec18284a301620bdc1508de103fe183c3058645069e03fc0f480e7025e0e5c3c6880711fa1cc402f89f881ff126417e8307026a294c36a80ff0ff2211c08288cc8c8b126417e8307026a01ec18284a301620bdc1508de103fe183c30580bf072a05260f483970c8a2434488878d0292201a322c4ff0f1e020442e4397918213fc45e439589320bf418381350daa27c407f88c90ff201843bc439380da0bf417b82a1060a023c03d850303fe01a4524809d15662af402d8aaf03d20e4c14988c300de23ea036c08f00f60c1417e806d0a460272036c64505fa0bdc1508307011e01ec6f083050a0607fc305849900da014c09a8647025e0e5c07386771222242c1ca88fc872f182c57086d5072d039e097860f01ce13fc48c46478a061a4c047406d85fa0bdc1508305011e01ec28181ff00d22acc02d806d0725191624c8495060a0bf421d852380a60772281c08f00f612ac254860f0c16182418384a309320c1417e82f70986191c322852300a601641a58353016204d42e281dd054202fc08d811f03ca140c327c9011006240c0a487888a07023c261807b0c8e014c30584a90c8a0d2c291805906a6182425585c5060a0bf40ee82f705420c1c25180b1093204d405f811b023e00640f28369046609440c782758cea1b8431e8089011609d408685b314b909d6307860b1232246c0a48808823f278c0e78a8482370c1c03d8de10236079445d88bf108a22e4461810d149d046e3058a930c9e2902034c08f00f6182c304830505ee0cfc281864703fe01a4028866702361c1c334811f01fe07a433c8913122216b4485411f8c121c14470411b811e01ec1828307094601a402880b10cce0bdc19f864703fe140c30582fd0236047c38382750cd21c1407f86790e6207a447e4731837e16bc488470589460cfc24c83670c1e234c46e88bd0a021c12334c06900a2128c19f849906ce0c14047807b05ee191c0ff83710cd21c1407f81e511751c1e034823780a208da349c1e903ca198625e8a8880d30c14047807b05ee0cfc32381ff0a0612ac254860b0c12016c330832b0b8e171414684130cd20d1c35f86e10d0e07140e381e915a213b4034466986e20dbc54484c9153d1986182807b05ee07fc19f8499092a0bf4150843b0cc219a447e895303d21b5a334c33f0932125421d830700f637841b886d710f2021447f4661867e126424a843b060e01ec6f0860b0c121b540f483710cee244c488890b072b16bc1ca408f811e140c330805500ae1a4c540832b0cd11a4e2518495098613241c146698cc2015c02784a309320bf402a808f0a06292418381350122182424a82f7054210ec55e835f096e2acc1c185eb098a2aea330c08f0a0612ac254860b0c120c1c2518499060a0bf417b8a0d00a601641a583530162275409a89fd0b8a077450a8a25054202fc0e7864f85261b4c2d688ce8a07128c24a833f096e35520d4c35d039e1c1a04fc33f09320bf4183813504ea128c1b3860f0c16125417b82a1087606a404f850301ca1e5440c894b02922532072c33f01ca109c34745038c1e182c39a409f8352128c19f849906ce182c0df809f120e16bc3b041a9867e126424a843b0c1606a4072868f084e1b4a0d4c33f0932125421d84a306ce1e2c3b0409f867e0394149868e813b128c24a86470711023e04e809f00aa015c0d4808f06561b0a047c0571566)))) (q (q (ReplayFast.packedGroup 6 0x13f4198890b064e0f6c1b486ed06861ae4386895103c6065c0cd81ad04a20e862bf859909ae0e8429b46f1865a0c321ffc6b90d6e1af4360870d0de235b431183b503860f140f1819b04a215fc2c085990a020ffc2b54929868e243e6d083b686d72524259836b039e243c436892916be014461049299292243c436850709660dac0e784b1097a13846ed8c2300a22d82487c4f706d522f62588ba686d7255c4a48507097a12cc1b5886d096225a446584fb12963082457c31f065a0c4227dc4bd126910662f4858086d70dac4ab89490a0e12f42598359041a12c44b484fb0d9234dc37284e108311b9625e861689f70d6410684bd0c7e185c2708c21163622f400a890f071510663768b1b065a105600a831e86d7255c4a48507097a12cc000892906b221b4258836b0d921b2c69b870d1a6a155437281c3038a0d140f1828d0826065c0cd81b104a222bc2bf8581063e16642f4832d09ae172429883ff8ba213ea1b5c86d0006000425e85ab076a0ee41e28419082a0c44196833b115e0c7c35586ad1a6a155438881c3038a0d0c0f182c706d20dac0cb819b09a609442bf85810c0a0ffc2f485f30a561d14538868a915f31b45898c1909c200244574929800218ac18786c9065a34dc18f892892d331b4637896789c2376a4abc9490a0e12f4198832706d225341a186b90d821c3431181c303c6066c1288197035a15fc2cc84d7074224d429b494d86621bb24a4c507097a12cc1ed83df121624a64948c6c927f12f40f888d1835a065a445c4231115200631e86868fa31b341da462b80061f441da4507927224fc2598949129a141c468886d0c561a1c47a8801068524ee02a8b9c8c5721b40f381c309da18ac400c36d06e22002468c1e706b213dc27581c30d021a1c08d86cf11a21422283c94d07be255c283868711ea0d0c1a28371084620064008b9c8a0f079c1ef8957038613b43158371173a24ec1a286b90d7a141c6b6800500260edc58983c512c70cec188495787be0d6418984b107b231ba4a6c1e7127a25344aac83d12a30d0c31586c109da253e31181c2907b0cc425d883c929b0d6427b84eb03861a04343811b0d9e14241a083b1078a0cc418645cb89760cc419345c98b9612b42e445079a3a046c0c7857d0a0d2526259894918da12c41ef8c93128221b461083df1196252e02a8ba4929312cc2588c93128b0cc42ed494383d2070a49fc9390966317c49f8c5706da0f7c2588c6112820d0c35c86bd1a6e35b41908909000a23b41da494186b20ab249fc4b314be298425d833112160c9c23d88f7073a0c3a1bdc37b11ed24f61ed890b8976242a18dc36d063524ee21188008cdb19b41764939896e24d627086169267108c31f86c90d9634dc2aa89150dde0d12497c6ed068524ae0f28019031d24a627084b11bb631ba491cd2103852456010831e921f0d041dc490b86620ca2484c32d06760c7c00a8b1091f712c463048f786220c3c2048457094d23ce07e804a91df0cb4476c3c506210e4e1468392845b0a3411648d98a9213846cc48d783ca070a468c34106260f141d847f98d9e23d421180bb0ff1233e0ce817e9197006c1b78d5d0685232616e8308849b0a6411841a7849a069a064c4110191230e14681c48e2f1c5c6fb85dc9183007c18f48bd81721e3c5f648b984921be245bc3df07c62f92457cddb00a22dd244ac423064e0ca41b483db11170d1c6d0863e90db108c31f8da1068920fe0fa8196907b0da4193483b84ce066a418c54904ce08ca3c7c2671bd91cfe15b81dc8e6703f406347258d161d1238dc2470df11c3e1b483428df3152414f82308de70d0c377c32d0ddb0d641874307860e05821b0c01b06c11ba61ae83428dcf07246c0463f8846345a1b0c36f06410846108836082cb0e6431f414b82ca052a370c01f0f1d1a5e02a8dcc8c831004320427d82ca09f22a1c6030a85058e0b188ae8b4718142d145a18c0a1682096c163025904ae0b1812a8be318042f845f38c0217ca2f7c6010bdd167e302859e8153059c05440a582ce029207dc16501f503de0b280f681f3059407c45dd8c0617722efc6030bbd19b6376866c800f1a5c003465d8dc2197236dc71b0db51a5639986948dbf1cfc36f465b8df2196a372c70f0de518ce3928632891b1bbc24646e38dd21232350c6e709191a7e372848c8c431b8c24642ed8d420bb2308c69f05d9001e310800682c31844003414d82c205320a7c161029d029e0b380a682a305840a844778c1211da317c16f0c5d17860b385e09053181c6fd480d80d224aa08ec1690239202e3818d7e816b05bc05a40af82de02ba056c16f015902c60b780b0826b05ac09a415d82d2057229bc60f0a6d179e30585e68bfb18242fe45a98c1a16a20adc16902b517ee30485fa8bf318242fc45e58c1617922f1c60b0bc519ee38d867a8d470bb42468dc50d451a6634c82ec8d4b0bb435286a29003015460c47f9868a0edc1ac87d1878a0c4a179c3df08420bcc002838d868e0e1e6d083b885e70f7c2108d5e84070e34249838683fb07f417982028d531c943548d228d1b1cfc34647cf86ca078205ec02101791f2653a84b315a11e9e55d83df15591afe00d8d5e8b6f16dc6cf86be8f4b182c304898112a216bc4c146198c32001a3d0c4b115151e7e0348d708f2b10941db4793884a) (q (ReplayFast.packedGroup 6 0x63c37982510b7a08ba10ac547095e0cfc2bf82150b860f041e88cb50356060411381988473069c2a38da9061908562a388c9042a0d641e68231047208cc1238cb517a62b7456d862f03de10ba1e6c36f0036232c1a183e50d7234dc18e832d06220f4465a8831182508562a38313061e20ec1e683cf066e32d456e8adb094e08fc11882390466098c0d5862f042a3752376c24f030213542b7457f8b96242c198847b06220c3c1e788c2842b08540bf442f847e368a20ac42f034d06d60e488ce8227186432d8112834f0c340da84151272069c65584b119fa25540ce81b90afe2cea0d3cac5158612f40d5862f03320b742588cfd034e06040bf86e7857a085418444538b9e171c229894a882b06d449c84148aff004c0c586731a6a1b9a20ac415061a24242bf84b111b206740c586750ce623d469a81c3039213dc0c183430b7a0dbc37648d9861a105448484b102fe06040e481c30d0234dc2de83df06c21bb22dec24719ad15fe00c80210b791056258830d121223241ef8415035632d42bf86e78dce070a2bfc6810d0e34dc3fc836111b1105648488c907be05fc0c081c9057a070c34086871a6e1c343fc8361082a085446c84bd089a066412882dd050215fc1848599094a14dc26c48d99766015461548c9953a2a7c65084bd035618bc0bf81810332085415e8281119118ae6bd81c2849b12c452a423f8a9208fc12641b591b224e418681e30c5e32ac0f28bc7096233f431581b4843f087c29b48d9861a078c31788d9127225b41ef8971082a1bb61ef830d0dda12c44998b97189e14ec0dac247030606040da871b809e08c414c81dc8ddb0c34258871b00aa2f4a20ac62f17660f7c3178055185618fc43686c906b21bb469b820d065a1054594497183ca0dbc465888b06ba30ac0288b6892db32840f285bd977616f41864955848e06022dec055186e1fe434384b10a9216f466b462f897a18ba2dec2470b79253e2ec84450d451bce00d86f2929b00740c6493b87be245246cc8d912130cfc2e5890b066211ec188830f08ae230e1ce8367009e0e22317c1ab032d16fe6df85f28b7b060c11881c911850e861e283b686f7091c117424b836e092c0c04379874a18ba033c1cf00cd0dae11885bf0ae10c36258837b06d612cc1bc85bd12a20db41b88c6f07a2299453183a112da0c32389c94f0d8116f61bc84b306d60dec0f181e703d224ec2588547121216f41b6870314c631bc4a683d10e2623d418645bd8a8e0d0c35c8d370e1a253425e8197033612bc0d8825107a6151c1e083bf0b7a0f6c68d857f002a16642b58b1c929b151c63784bd07a2066c25783c1077e09442de83db0afe16642b5490998ae31841b683d106860efc35c83db1a6e2424188493b89620d641ae893b009e20ec5b0493b90762e9a1d0cb9d009e2d5a1bdc37912760dec264837909fa078c0cb819b04a22534198890b0b9606b41ed836906861ae438683a086f712c41b584b306f225541bd496d8d82073c4a7437b92da31821b5c4b306f20dac1bd8c6906da12c4642895103c6079c62d84bd032e06c458b8015128325041a186b91a6e0c7419685da92a3254427584f70a12070c497c6230df90dee259837906d625c462d84c906620c9c1b4837b125e070c27b895086f7242c2648331064e11ec5358a6d03d20dec5d0497186f225560f3893b925e070c27b8954925f1a1c47a84bb125d1bae37581928b4f151c1e082610b9a173c1e783d10bce11f449d437986f212f4259897712e2151c25884af19260f442d383c092ef25c42a38da506f1141e00a850692eb078c0e34339816e001a186c54706720c324b9c5cd0b8e0b8423b496f8b9e171415d85e692970afc2f34285850a16a2497c331125e0c9a379c36f0de50de6259837912de12c44b88547085e31b464983d10782104c4a5834506b20c4a4a5c6b91a6e25cc1df45a787a229d453985470b7a15ac2d3894b066e176a4b9c3db06220cb448a497189660dac49c8c828de71bcc18e430d87820c342098359068925be2598c5f06d6316c217c4e10a8e34a219cc31307820ce421783a286f312cc1bc496b87a20c421bcc379096212ec4b58c9312db0f4404c496b8a8e36424b4c4b119090de61b58c83098229ac536833112160c9c23d837911ed255e196830e929710b421784a6925f0da449749498b9a179c49dc2ef0bf920ee1e883128c57151c29d8cfc84c3151c1e141af897a06bc13081988a0f003c5ce43ff86da184c68d436b8c5620ec4368507097a0dac25983ff06da232c1a186b91a6e346c4a8801503c6065c0d88b0f00aa2be21ffc62b107621b428384b306d6252460c84b118de14ec1ff80b90f1e2f921ffc94910da255c0e78c19097a0ffc49d8342907718ac28384b306d6252425e83df116e252c21183450d82188c4b481c703c620ea4b4c28d1061252e60c894b12a224ee1b8893a929707a449d462b92960d641ae850709660dac4a484bd12d21a1c38984f7038607140f181e9051a066c12885810a0a222c31580b912d518ae4ab862b12d725ac4188bda8c57007c370838b0d5a35b4315496b80a201545a149698d5e1b3c31f8313078a0ed40028d1b12af2d5c0288c1892970d741ac850709660dac4a483df116e2d5c028831318320f1421180bb076e1b2c4188d35051a13dc0e24949897a) (ReplayFast.packedGroup 6 0x15421d80410e5a183c036860b0c12027c1b4852b0dae2b4457086d5023d027e30780690c1a135c196809d013e015426c81b9008201b407280b313962a6c5278013084e352a072c06d0082024404e860f00d2183426b832d1552008418e86ab0aaa0d0c027868e816701b40208091013a027c02a860f00d2183426b832d0932125421d84d9037202cc355872d0c1603941498427023f258427486f681cb26ec5228013063902ce0368091013a01542aa8343068e013c072409d80820614036860f0c12128c24a830505ee0e140fc852b0139027e1828041030a01a4307860d1a7d0246048804100da128c24a83851a4a027604e8185060a0bdc0fc860f0c1602cc3cf890d12222a6c27881a0813b01b438d8705143102460208055065501062518495013a0e0c1c2804109c222cc08f40418c1e01a430684d709b2128c24a809d070a01b418282fd0082013c0ee80910126015404f411f80da2a1427e806909c212bc2a081a7151d0276036809d028e047c0278a7d150a0c1417b81f9140a20341b782570e69051e04e8a7d150a0bdc182806d028e07e4502880d06de095c1f64147813a01b4542814706ba013c4f14147813a29f4306860f00d2136403681470372270c00a84d7065a18240a481d103c614ac544820586da25b20e8c06d03861c4c343836d11ea2a241a28aa109c22a4c21380551481052653e82f7060a07e4502880d06de095c38941478c1e01a46a0409d8c1e1824226809d0a562a8427081e303ea01b40a4852d123e051c0e68a9b142a0dbc4c78722828f01b40a3898f00a228f20a4c2fd060a076403681d10c1e182c304871311ba238446f84ef029107460368147096611520a3ca6506de280204ec44d00da051c04e81d10966262a0e8c14700da25ec04e4147889a1f24036860f00d2183426b832d028e113417e830503b2125417b81d114de272c54d800b002a0c7435586b11a6a15540038347040a14b4028804f02b6293c0ff810b0ced074622681d10d560d6c2d3c4b314c90d6e22681470c1e01a430684d7065a0c7400a84b3137d074617e830503b2182c3048d350aaa0d0c1a3835d06b6104c0e8828d017e172448f82058b4e070a0e8c1c7038a081440581cd03a1171e1f28255017913b62b687a087db183c305891103431c4c277890c81671bb4493406d80da113453484b3155d01b629a806d03c602cc54080690c1e183424c8495060a0bdc54b81fb0042136426b879f033a0cb41b4818b154219d425684e10d5e24544a583db0f4e0f0c02a843a80db2a0455780690c1e182403681e7156614a425889931a8501b654080b300d2183c3068535152e008426c819d031619cc69a805514920cac03681c68083013c02040b38b8e2af45408a0d03ca0c1417b81f9155e01a4307860909461254059852915660e2446185d3156e04be29f84ae8167171c55e8a0d15020794557830505ee07e400c860f0c12139c406852b03422ab4059818f0ce634d46be81c30526073c524805113d502ce0598abb04a2095409783ed1451068655e8aaf00d2183c3068499092a0eac21a891909da09440d08abb0e8604ba48cc60f0c16008c49085ad123113b60c786731a6a13b40e145c7941a2a040f28aaf060a0bdc0fc860b0c12128c24a832b053e15246f685c704a2138455983891ac6230c3398d3509ea070a4c9cd51156d26464b081031071263e21382931af1198e307860b0cc5263613380ea8293052456c498b94d20db453249899a6e0c72461c03d0c1e182c4618910930f04c40654983804613bc01e498180d21834304826b0b25219e2f585789003200404540d990ee219c06c87b292fb16b44404831923e0a4c52781cd147915de2bb883092e30cb44b8497b889a25e62598a7492ef1764351497186de006c4b6cd5b0685252e034860d0c1216442c983db122a0c7c540801f04de28a227cc4f903850686034860d0c120682493c2571431247e182830105fa0bdc56c81cd14f114b629681cd039e277a489c5eb15b92426307860906860d141b480bf12ea14aa389c71306851e9e3d38a96920301a43078609060a0bdc0fd81f90702149a47ec13901152366034860f0c120df429345038a06071a467c44d03f523260f580190315231e47a83448f13128c182805101611d8630487890ec2244a3c4c6090e061e22462cdf70d3d199e6a786868b7716ec307860d0c12199a461c4ff124120c647e860f0c1220c4482483b959a17ac567483189fe24023a1c32309ad1c6e1b8836d14111bb60f481e7140908de463823715510e5e3078609072d170e15887428b7b34d40e345bb8e06183c3068609123e13fc49343978b4e0e5c46245a78e06183c30488dd0a022382175c5250bf9059e0b386e30d4218a432880a705d603ea025c0b1015e0884025445b88b60ae409a42c1858207721a5c34b063915fe19684da88a70db41a1442f83ce10561b68950879b0db41c5423f89020e0a11cc371042b07a44a841b78bba37dc6e941a7861a10540d38575042a12a425882390a8e06dc14682330462169c4b982470b76114a11cc4b1042a12f420a81a70a8e0c3465a83d10dda0c4210ac30d082a069c11c84b1042a06de2a3833f0afe0f34122823f0a8e060c0c082310df2086c38d81b70e5a0a7450b8308879b35f40f280190d021a1c69b8d1d11ea))) (q (ReplayFast.packedGroup 6 0x1772245c0d5136d120629f822e85030a1c140819888f30cd419341df8ed603543a841db83b60be40ef447580360dbc1c5445585020602226c213073614ca1fcc27f080e03e438c80a687eb0fe424883f48893102c1f743ed80fe0b3c0a842df84fe167a16cc019001e2c8a0adc54b05be08cc0ab82d902b60fa41f642df8a960b7c074815b07db11e41e143a381761e520eac4ad0952066c0cc822f04660b5c10b8287048600f20e9c1d303aa00f21cbc4c3107d0e3e2638dae84db09b40cd42dd87c20ed2011c19905ba0a04011438d8b92173c29d85e680d311d40344381884224a21bfc8c50bb907d626181f503350af60bf82bd03010d6e21083b885d7120417543558992066a1a8c42107190d361ef888a84c310c413043498362065a034c40b00d10cae1b8834682bb0a0c15b40e985be03a423f815c856f086c15b803c861305a40b6898c860b05ac0b68da6860305ac0b680c685fb05bc0b4816d0f961d4404087b685ef12fc2fa859085871524118428f89c212dc6ed41b7890e122424585af059606da13cc2790aa6167a13ac2c30bc9095e2888536846f14dc2f284cb09c204766ed85e681cf11fc08e40e58ac20afc25784e10bc902762a08d928047008c373408f804623da034c0230745010601184a6807b0c24011c0410046139403486168047039c020808f095a183c3048069004614a44808aa107022364072860b093e125418282fd089a07642a5853f0a8a0fbc04e803d141228745108a110ba60f7c472409d8082023c256860f0c1201a401185291202113404e8059106100f6047860f00d2183426b832d008212b430480230a52240422681e315420da446c81c30d0234dc11b803d14c908de25980e78082023c256860f0c1201a40118529120214fc13a8ad2813b010404784ad0c1e182403480230a52240422680e7011e12b4011804111b2169c0738041011e12b4307860900d2008c294890115420e0404e84b3089a280204ec08f095a183c3048069004614a40f18aa106d2183404e40e7811e12b4307860900d2008c29481e300822a841c0836911b2183454d8a15013b006c0e386a90d0100f600d831c8047023c29f8257007a008c04e84e915a502760728257007a0c1417b85d3046e02740734275889a12d453740e784ae039a11bc257007a03942e9808f0a8a2b5411b83ab00d2182424f849503c637ac0cd822904ce0fcc51883e30ab624c212bc08f0a8a095a04ec4b5013a07ea12bc0e5011e09d4568853f0962095a13ac0e5011e17ac13a853f15c509d607285eb1ac9095e4898ae2846f023c2a58275011e2b0412b823684eb00f4011827509d22b0213ac54b011d095e29c8668846f20ec56242119322227a0e0c105104d023e0208069011e026e27184ae811f023c5688041013607a402b8a14813707040478ad101ca0c1417b809b051a0a441478233042207ec2dd82570a9e1e74569421195a20394224826715aa17ac29a802314622b544d6860d0c1217fc24f849515360fdc1f287a51332245c1c78191042222d204dc04100d212bc0e0808f15a2039424a830505ee071c3408d1d046e112456a85eb04ea0c0450a81ff02ba15dc3b0878901350c0602b804084eb010403484af04ce08cc02c809a846f010403484af15a2183c306830505ee07ec54285770136015450a8d391191074648189050b5a23fa0e0c04100d20d54257408f811e010403484af09c625e4047804100d212bc2718d511aad02fe6f881d88123170c299408f80d212bc072808f012216b4344409189fa0104307860b060a0bdc04880bf03f6095c490834909d6241a05fc44901ca00f42f5844d046d0246072803d0bd6023c05f8413008201a4307860b093e12540f181e70a0207a4405896501221124510837f154a066c13383f7132a0f0c313409180d218343058609151e164c11384ec811f13f402080690c1e18343058609060a0bdc257809103a2164c224898104a207ec0478d510382095c1a8891b0a02267212bc80b1185070607285d30b5e28d4545801d03ce063c3398d3509ea0702047c4fd060a0bdc0e8844903f6183403486090b2609444c080e5095e024417e81d9011e0e5c0e68a2714c200740f3818f118616bc13a41d181ca01a425780910bd6074411bc4b314ed074607280910bd63544699409189fa0104304830505fa0bdc011803d012213c41a4834d130a23ac38181d9119e2472047c04106920d4404740e595b2039456c830506020bf417b84b31aa229e20d3c1cf0385068623982d31bbd052627f85010e25051e3ea884d020e211a0a2c08100fe1c4a095c04f06cd03962588ae48167100c095409f825a17843148664813b1134537409193060512047c60f0c16023c46a88e909de239a047c1c90c1e182c6938662808314d4020406d80a20a82020c09d012201040c2806d00d2183c30686090932125418282f709b2135c02a819d065a1cb421d808f03c607ec04f83690a4e12b40598021031619d433986af11ea34d448a83db1ba203941e1870681cb0394527811f8526071a072c1c309ee2422059c60b15362aa45228293084e25840e386f70d0e13bc463408f8932024424a809d00aa10ec020872d094601a40c2806d016613f41c184e7095e1514047823703ce1e7a047c4fd0e0637a40478ade816712640488495013a) (q (ReplayFast.packedGroup 6 0x26a4053421f8a6a09ec0b7816902061db4153815f0c020b2c0f640d982d202fc081816f0eda14d4051815f02d60bec24d80d9043e0b9c139827f04ee21a444e886509a2226c1cd841706be0a2c2ba8587113211ac2f887450d16153c158c5650bcd0a2e0b4816b0206105c1af816f0eda0e6c15384a102be0a2c142854f113e17242a68ae70bba1cdc39c82b10d1617b422644178942125c17a85850a220a1210fc0bf020605a4051816b043e0b1c16282cb10b621a41af819104ae226c1ba889f06ee147420b846f892e0bd42fc841f8a92173220bc5f507cf13a456b437786060bd40fd437585f6126c2f2827d83a2179a12bc4a50606145c29b421f817e040c06c816f02d21db4051815f02d60bec252849b0606087c103821310b6226c12b853709a613f428c8517110622341af838d073211bc2f285f30a9e1c9210fc0bf020603640b781690eda0a9c29a815f0d3a19441058883043e135444e42598bba227a10fc0bf020605a429a816f0eda057c06c82a70d3a1944105888309a6226c352873b0e420bec24d821f0bce15342d1421f817e0a9c08180a302d205ac17d83030a9e227c2a185dd0aa613c44328db1028d082e01980fa81b305a430386051136134444e40bf82d60bec24d816d01b220e42f380bf041315942b180cc83db00c4107849501f502fe0b580d9107214d441b827f080e05ac41b860509360bec2f285e70a7615340b487e9059205bc3af815f094a0c0c14785a30a6e1c8441a82130d4a0a9415187ff101e07442e784a9017d074624b82f50b72162c28840d982d205ac3f482c902de1d7c29a84a50ba20aa406c883704fe101c0e885c903da082c10382130ffe202441a8517043d07b62e885c9080e09fc301816b02de1d7c0b487e9092e057c17a86a50d320bb439086c70e161a3432a85a10aea17f427e84e10ab636342e688350a8e145428b882f012a2024238808106ee283c0f6827d12660dd20e8c16b02d2028c24b82f515ae07442fc835f02d205ac3f484730c0605bc3af815f041220d4109839b0d4a1a8c39085d70b4508260b4816b0fd211cc301816f0ebe057c25283030a6e13f42f987410e8a1d1c6e086a50b46081c2eb88090d1614641c8882e83a3180c0b5816f0ebe028c0b4815f094a15d42d087150e421cf4352820b040e084c3ff8809106a087c28b84fd0bde0d7a06cc5d10a6a03642e480a302d605bc3af816713a200cc018882b09aa1fd20b3c16f02da059c26a804482cf05bc0b6804681f3013401889d081b31744250849705fe0bd406c85fd0bf216a4270853b0b990366154860302d205ac3f482c902de1d7c29a80a302be1294181816d0aea16142c1881301e203541398a390bea14dc41a82130d32082412c40a3892e0bd42d581670bf207442c2858301460a4c0b4816d01e2126c17d85ab0bca21e44b0895b126e037451785d30b4a28ca051c5ab092e0bd42fc85750bf6126c17d85e502d2057c0b68417084a107c2b685770382180c05181050b22036443b83fd0d421b6c1f340a38c0605a40b680f102de057c0b587dd0eb2204440f80d504e60b341fe83e7145e1b7436c85d50cae1a6431080a301f115b60b4816b0b7507460b3849b05f616ac2f2816902d607442b685bb821a041c2d887ee8adb16ac24b82f50bf215d42fd816f02d6167c2b68591020a1d641cd83911046145440d456d8ada15da2d3c16f02d21d94109887a8b3f05a40b5887d020a20920e0c16902d607022c8c16f02d21d941cd839110f61454439457782d205ac0b687ad020a1eca2b6c41f082e15860af821083a316ac24b82f502ce17e42ba85fb09360bec2f2829303a1156e27e816f02d61d7c2268391106a1454417454f8206113c44f453582d205ac0b687b902061ec2108c60504fe101c6e141d189fa05bc0b4815f02d605b443c879712c220843e3895f0c06113c13f84070b421c7438f82b1089a257428a895308e20e44345416789360bec2d585e502de05a40b584a502da0d7c30082110a6a21e43cb896110421f1c239844f0ab6153c1058213041e081c369895d1162074410f84d109a614644af894712a6101c01983990102059a2a7c16b1042126c17d85ab0bca258422782b302d221e423982d302da1f1c0b787970c02057c2b086a50e4215b44ae854f12be133c4a38399080a1a8a2a7c49b05f616ac2f2896102da1f1c203854f0b4515b60af86a50e1605bc22687968ac305a443c847302da1f1c0b787970c02057c13d827f1162257c268895d0736135429989470e121014345455b89360bec2d585e502d205ac1af82110a6a20844b082b310f211cc169816f0f2e1804252830309fa14dc4ae850104260e6c0e8816d0f8e05bc3cb816910f2057c18182f503f607fc03d855b126e0644458803104f6029e05386290c21156e06a82730cda0542108c16902d616cc2d782108a6b05a40b585ad0383070443f452d948e27641ae8a4c8a57130c2a28d908a4f1514119431b86da0c44189832d06b2184c18d420185c6148410084c70bf914462fc828f0bf9087610e80b489ef008400344ed9002071a199c793084a1962194c333065113ae00783710d251366272896e82bb0b540c1815d0301132e1db87270b6913264ab831c894f0f8c43344a3896228ba24fc4b3157d12662d2856c892b194434e44918566) (ReplayFast.packedGroup 6 0x1d941cd839910f6133c43740bf814e05a40b580250fba111c0b787650aee057c345869f091a1ce433f8d8f0cae02fc43d84d1099e2104437827b041502fe053816902d600943ee844702de1d942bb80a309420bfc17d849b0a62084c05f854d0bce16a40e084b90a8613bc2788871028e035443a804310c609dc105830b10dd010e0b4816b0fba0acc06e805d0085037617d830303c205f418584da81ab05a40b7876502d61f7417d83030aba058c431805d03c205c40be8841006209ec0d240bf82d205ac3ee82fb093605b4248887f0412179a012c0a702d60bec24d816d004a179c05f82090b3d02fe0b580a7020a03542348169017e0d7c300849b05f600942f3854d0bca0e342bb827f080e12a42cc816f02d61d64411839b02be135c2d1871f0d16110c220881906162072012c16f02d6029c082875901aa208c1cd821302d202fc1af8601004a11a42bb80a302be07042e4844515ae03742cf827f080e1a8c34585d90e3e168a06ec16f02d61d640b389d1006600c440b84d50fe5024604885f281b30bec24d84e1071903560b4816b017e0d7c300802502de029c082875908d215dc05184a5060605b429b84fd024a17cc0e085c90e821d143a3844515ae370406a859f09a2133c07c87f281ab05bc0b5875902be09fc20385a30d1617641c886a51036081c28c8802817f00940b7816b014e04143ac84690146128417f816902be129418180bf104614dc12b85130a2a143c09288031036025407b81c1040e01fc1c88a131446180c2fa828f143e16a450d859f0b3616744bb40bf82d6029c08285770146128424b82ff02d20bd40b680d9017e167c20b81ed102203c406a8a390bea04a205fc4fd02de05ac08287590736084c30384690aee057c20380bf02d61114092882681b3029c082816b01b2200c012816f0eb211a42bb849705f6126c17a85fd0bf604ec2ba859f080e04f422288270bce16e42a680f705be16342c78715103e204440a80dd07d9036601280a708d204142bb849702d60bec24d830305ea03642fe85fb0aea04ec2cf8407027a111441385e70b72153407b82df0b1a08042c78715103e01ec408881501ba054209ec0a70aee05bc0b581050eb20e6c23485608277125c17a85fd02de05ac08287590736084c30384690aee05a40af82fb093605b420b81ed102203c440f80d504e628bc1fe85a50bce28cc4a781c081b305bc0b581050eb20e6c30384690aee057c27e851d0a42149440d808101ee03642cf841703da204440f80d507fa0f1a06cc40701b103de0b582fb093611142208827103a157c2f340d982de05ac3ac839b0426181c0af80bf8d161c24299402582de05ac05381050eb2042c2bb80a302d20ba4169813f02760b3c166835f1006204412b84171046167c1cd83f9004a00c4013861f0fe619d41ba8191030e0ddc548851d0bea11ba053c16902d6029c43c80f712ba02fc16982cf06be095c47f40bf82d6029c410816910f2129418180f712ba14dc09289910566113c27e816d0f8e02fc4af840704fe03640b787970146057c09e835f08e617cc3a287470d161a941c8820712a6146447f413d894a0c0c29b816f0f2e05a443c815f04ae145447f8953040e11c41c886a2824f1c5c2d1412585f6126c2f2811d851e179a07bc16d014e1f1c05f895f080e09fc06c816b104205bc3cb816910f2057c17d849b0606084c1cd811d132217942f3812701ee0aac1578125125a233439780311b6222c2093c16910f205ac16981d106bd03de09e839b04261a8c17681270c4a19542f0813901ed04f6109813c823b084c203827f0566047409ec143027a0bb432a80f6823b0acc227839b0426101c13f86a30276052a05fc0d9014e05b43e3816b104205bc3cb816910f2028c25082ff02be0bec24d821f017e09ec1398277116224dc49684d1082e25741af839b08e604742f385a909aa26442ba8947089e10140d0411d82da1f1c0b5882102d221e40af854d0ace15944ac8991089610041bf40d9814e05a443c80a302d60bec252849b0606181c3008603135e25741af89910b7214dc289811c817f029c12c821f017e05b43e3816b104205bc3cb816910f2028c0af82fb09360c0c1768dd30d3a189432a81031bee19ec4a3820f116200c4320895901b2179c4c884cf089e150c0d2895d02e20e6c27880a9119a01740f0420f814e096410f80bf041d09660b4887902d60b4c166835f082e24da10fc16b014e20840b4887905f6126c15582b3125a0ac44c8420f82da1f1c0b7879702be0bb408184d5128d040e32a8405041503662a685631322113c2ee40bf82de1e5c1078213116213444ae40a7814605bc0b4815f02d614d405f8103054e1db405384830912121c20083fd080a101c44b88991106227406c81ed06be087c12c86a5041e084c42184d3113509660b4827b09aa210a10fc4a105fe05a43a3873b0be215d42d4854d0ac609620f6c4a1092e0bfc17a8583025314442d440d982d205ac16282cb10d2105c1af40a782d202fc081816f0eda0a9c29a815f02d603644218031041e09ec10f835f014e226c303839b03da0b144348417113a1cbc13d820f006205a40b582fb0606017402f814701f6078432981710cfa04a20f6c27b03d9029e0b781690eda057c25283030a6e145412b888d012a216c1c88691058e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a604189fa814f126c17d85e509c2179c0b5816d014703942af80cc812305a40b587e90fba048401285d10b62296c021c4e1083d00960b7816902d6028c0538025021a041c3a980430fd6084c1cd80bf015213f406e835f0596024206ec0a909fa02fc0b580a7004a04340b78169020e1d4c02187eb0736181c0af82fb093603e425b844d0e121a2c22284410fde1f942f285e70b72157a054c49705ea037425480a901ee162c2fe40f78152153406e84a9017e05ac0538025021a05bc0b481070ea6010c3f5839b0426181c0b687a90146057c17d849b06be0e3416585e50fde111415485dd0e721cec25e84bb0d161a945488aa707fa101413d8273017902a606e80bf02d6029c012810d02de05a4083875300861fac1cd82130c0e05b43d480a309420bfc17d849b0bce02a43f7835f088a0aa416580f7080e12e42d487ec81bb02fc0b580a7004a04340b78169020e1d4c02187eb0736084c303816d0f52028c17d849b01ba179c3f78445055202a41af85c905962b5c27787e101ee100420287e506161f7a07bc16902da05ac3d484a102be1884351873d04e609fc2f887db0fda15d414240a982d6029c012810d02d2041c07b87d909360bec2f387ef0552111405f816f0ea6010c3f5839b0426181c0b687a90146125c0af84a506060bd42fe85fb01f215042e6869f0dc613946fb86290bbe13bc27887e1028e0d9c0ec805d02fa02a401887d281ef00940b480a7021a041c0b5849b05f6179c3f782a9088a02fc0b7875300861fac1cd82130c0e05b43d4849702be0bd413b80f70bfa15d407c86a10d46370416282790fb6105c3f640f982d605a40b687a907fa101c3f381ed0fd903de0538025021a05a40b5810709360bec2f387ef00861fac05185c907cd037605f816b014e0094086816f02d2041c3a980430fd60e6c109860702da1ea4051815f0a9a03743f784450552177439c868b08020ff420387e50fce1fb42b381ed0fb20d7c13b81b681bb153405f816b014e0094086816f02d2041c3a980430fd60e6c303816d0f52057c06e85650ad21fb43f2827f080e110435a40dd89360bec2f280bf02d6029c012810d02de05a4083875300861fac109860702da1ea4051815f094a0c0c17a87d9054609dc06e835f071a0b2c27282ed0d4a18943a385f30a021f5c0ff807b0bc201741b381dd0fc2018c0a340dd89360bec2f2853b0b7212ba05fc0a7004a04340b58169020e125c17a846308ce107420d84650fce0d7c3f180f902d6029c0128107021a05a423287e308ce0d7c17d849b0a3e02fc15482a30fde1f6407285e6817f0094053810d020e05a40b5846706be11943f185250fae0b1c27e816d0f52118c3f381ed0fda09fc0b7875300861fac052c39b0426057c6c64043814e0094083810d02d205ac25283030a6e010c233846506be14543f14043814e00940868107014a010c0b4816b094a0c0c29b81250fde0aa4222860302de1d4c0b687a90146128417f815f0d16123439c86570bba153405f87df006603743f684d10b5201344e885f50b9103760b4816d02d61ea413f80fa817f02940b4816b02de1d4c0b687a9099e134c3f687d304fe00c407d40a582d205b40b587a9080a101c3ef84cf0fd9010e0128169014e0434083816b094a0c0c29b81250fde0aa430184fd02de1d4c0b687a90146057c242839107321f8c3ef80d50a32133c1af87d70fda0b2c103827f0b7d009605380a302de05a40af816b05f6129424d83030aee00943ee876501ee02fc2cf827f008612141cd8391073221ec439886f0a6e035428c823709fa0d7c42b81c105a2081c15985be8087029c2bb80bf0b3e101c13f80f702d205ac01287dd088e05bc3b2815f00860d7c233848d0cae0294105810310de00c42698840814b029c2bb80bf0b3e101c0af816902d600943ee844701ee010c1af84670d161c2438f827f02de1d9443d85a3096220a2021c0a70aee02fc2cf816902d600943ee8447092e057c17a8043014a17f42ba8210814b03dc0538577017e167c203816902d600943ee844702be010c24686570c5a1a2c38f827f02de1d940948873024e095c09288570b46070410380830aa2082c052887501ba21ba093c169004a13f407b80a70aee02fc2cf840702d61f74223815f00861a2c3848126825313f407b80a70aee02fc2cf840702d205ac01287dd088e057c021868b0e120354093c87b0b4e14ca081c65701f503e62fe85fb0b1a162407c84e5095d03e624b84a507060fac5554043804a05a4053846510e6035423188770aee02fc2cf840704fe05bc3b2849705f6129424d82f5008617f42fd85750b12168438f810310de0c8c11f84e501e3162c2f385cc808700940b4887b014e15dc05f859f080e09fc0b587dd088e05bc3b280a309fa12dc092844d03821c2438082b3080637dc09385430aa2154c27784f110ea218c4388043028d035625283030a2a14da05fc0f702d20094053816b01aa03c405f846308ce21dc0f6835e81ef05a401280a302d60bec24d86010c0626bc1af827d10fd03c60b4802502d6029c2bb840107fa101443a887710de07b41af80dd099e169c0b4887b01aa05bc3b2830305ea1354420803104f602a432186250cf61c240d18533030a13f428081fb10ad03760b4816f0eca05ac3ee8061061621c206ac16902de) (q (ReplayFast.packedGroup 6 0x9ac11740a18a7e15ba049c3a1018d01f600b869280e312fc1fd404386060bd40fc84c303fd00960b4816b024200945268043039a0c1451d40438086017617d8303060a0762021c09300ba01c4012816902d6048402184a1092e05bc0b680790e961de43c0875506b20b24234807d088e0a9c09685ab0cbe205436f814f029a10ac21480a9019e035c1d58a510efe03642fa83f2812701c4012816902d60484526816f05f6129424d830313b207740e7809306ce14b43bd409382d205ac090802500e20c0c17d81dd149a27640e7816f0ef21e0403e85ab0eaa0a9c223804308d20cfc050407d82de0bec24d85e514b616c43c14071804a05a40b58121008629340b7816d00e2024c523805300ae028c4ec89fb1372073c03f807d0102011c0e1832d007e1a044c48a428147014c02b89d9012e27ea049c35902de05ac19f852d00f20724027830f13f601fc0e186810d0e34dc47a804f13f60cc43798a4280e305a40b58121004a29340218071039207340e78a3b13b2013c02989fb148e01fc03e808102fe0d0c35c8d1d035606740c58a3e80e300940b4816b0242010c252849b0126028c5238367028a01c2051c2fb0606148c0b4816b0242009452684b1096629546c08a3a813f06e40bf4093804a05a40b58121149a12c41568a5481230e1c1a240438122024c021849b05f609f2038c04f13f5010e03880a3054e024c048804302d205ac0908025149a125c17a80a514a217f42a085cd09ca291c053809f09de02a44fd804f02d20bec252849b06060d9c0ee884881530dc40f48712813f125c0b7816905f61294181889f0ee2214422381dd00ba027c03d83710712224a053c2a702de05a418182f509e206fc0e7889f0ee2217c223809f00f607fa052c09102d205ac0908025149a13842e6853b0499028e04880a309c2107c09280a380e205a443c844702de1d940498091008605ac0908025149a125c252849b05ea29442fe80a309ca16e4523887f056613bc278887111f20d9c1b8805d013d028e2a082fb093603c2049c091008601c4012816902d6048417d849b01b20e3452884e501462204280809310ad028e0b4816b02420094021809101b2294417d849b071a1394038816f06060bd415380a5088e028c3b980a703fe01ec04f805d00be077442940a782d20bec181886103ce06fc51f88530c5e0762051ca47149a028c528409394a213fc523816f02d20c0c17a81ff01261da402789d90a5a029a049c30305ea024c0ff40a780be0522052ca4d14a2291c0b488a10147140427f8950812300940b4816b0242125c17a8a5b014602442fd80a50b6216bc45040a592fa21e2048c16902d604840128a5b149a028c2e98a55092e0bd404880a710f2215c2d680a51101029e24b816905ea16c42d7885b114202962fc85210a3a0fea048c16902d604840128a5b149a028c2e98a55092e05bc17a80a70b6216bc3b688a1012217e4052888c814f05a40b58121004a296c52680a30ba6295424b816f05ea21e43b285ad0122220443985f9014b147c28d83fa814705a40b58121004a296c24d82fb0bca010c038849705ea227c43f85b3054e22ac2fd84fd01460a440b4816f014a1dc2051c16d02d21ef4139827f10d6105c454409183c605bc0b483690121010e012816902d604840b782fb094a126c18180430bca296c0518537014e227c43f87710b6622ac12b8515019a024442f40a7860612940b4849b05f6010c2f2802502d6048452d80a30a6e293424b82f50ba6295405488790b5a029c44040a9892e05a417a85b10b5e2284053c5f90a1e162a051c87b113616c4452404382d205ac0908025149a0bd402180bf0bd2028c0f18257111e14941758a51014e15042e8850b0b9a1bec37e84e511ea188c52384f90685028e05f804302d2028c42c80d510b9028e05f804300e200940b4816b05f6126c0b680a909c202cc066888f114a147c05185e6819b05a428a8125112502ce27085f502d205ac09089ab09420bfc0b7815f02da174422782b30b9a14ec2d480cd0a2a21cc3da876901662242066c2b3089e05bc0b4815f02da1eec43d876f114602ce163820704fe02cc17640a9817e010c0b4849705f6129418182f50a6e17f443d888f0a82029c2e885cd09ca02a41c440a782d212941818537014d02fe0218169092e0bec252849b060603641c6853709ca21ec447838901262174054c1bf009e07744274043804a05a40b5812105f6129424d830305ea010c05480d9071a14dc52884e51136229c2828a4710ba0d040ff812b111102a61b4816f02d2129418180a90a6e095c04a89fb017e1dc4041885e817f0bec24d811c815305a4053c2fb093609f44524091812a02a2021c02502d205ac0908497094a126c18182f50ba21724021853714a217f444d85410b9a1394523834106e2222409589fa808717440214071804a05a40b5812102de129418187dd0fd21d4c03887eb0a6e04943f785b114b6172412b8515017d01c60b4816b0fd21f740908025149a125c252849b05ea024405387ef0b6213bc2788a5b0fc21f542e485fd0a821734272807106cd029e0b4816b02420094526809114a20bec24d85e50bce07443f8838d0a0213fc2728951148d02460b5816f02d21d4c012812105f6126c04887ef0bca036405385210a3e02fe3eb80950fc6) (ReplayFast.packedGroup 6 0x5bc0b58078883b017c3d74417861205bc0b4816d0ece03443a74113802e04e4089440d83ce29421fdc025092e126c21c805908690f9e1e286f08613063c1848a33049204fa1eac30305ea138402781fe8087013c0214309831e128a013c027061207ac4e643bb817202dc525418f831e00940b4816d06a603aa0c7c41d00ae0eec0b4816d081a063a1a9c227027d063e0b4816d082e0fec0c7434f89c612fc6c3430982de05a41ea418f883a014c18182fb031e0c140eb418f86060bd418481f9083a063c50189e106a60d3a1abc75d0efe01943cd434f869e020a0c7c41f02da128424b816906060bd418481f9083a104c076805907de0d3c1ab835307ce283c4fd8d170d92347438685810bd2063c0f38a17098214ba0c7c16f02da063c0c48013033a01144da43e7810627b44ec892b0d06345a041c16f02d205ac1f3869b010622ec02f8804810701fc0418884883f0c2420e8acb151a287c49586750d9e104c02c8d1714b1107618484130942125c0b4849b02da01741dd8437086a37b402a805104a209ac07683ef07b6107418083c5083e0f14209842913da274c1d88683125510a6209842d08520ec2216ca0f07da072c215c30514d510a63658555107a0d1a20fc30305ea07e45418a0313c20ec43658555068a0d1c1b483e6883b2aac53f8a0b125619d436783b108370f1418043eb87d635f220bc25101d510361ed80ec877705a40b5816d077501e602e8078880f05ac0b683d3018d101625e84ae88071394172440182de05b419d804687fb12fc2c9850f09ad0fee0b4816d07f50f9e0b7816907ce0ff420080650ec602143bb440182de05a40b58757010a1d4a1fec16902d6018c04080610fa90f9e0a0806107cd05060b7816b0efa01943ad402d86e207a40a0402987c20f94565402782de05b40148775004e1efa014c16f02da00b4014874c87f709ac07543f987f22a541e18a9c87f30dbc1b98ab0806305a40b687c310b200c424543ed91ae0fae68f892a87cf05a40b5880700fe1f8a1e3c49705f6126c17a83c687ab23c43c3808110a90f1e150843b004900c60b7816d0f861e3401888ac87870db41b88a068387199c0e143bb81da0eec06343a985fe0c0c375439f85f60c0c3e74211816e08421cdc1e501c90e466bd8158871b2a0c561825914550e1e209828d004901b624b82fb09360bd42a4854b086a01b4012437f87aa0f5c020437b8a8a08ba16dc2db05410dde29f837a85b3109416c40c9881a0322050c3d901410ade0c082b703050526263814886eb131c134821685d3178c2f3842d08b20c7a10bc199042e066a161c2bb054108862fe847708fa03da095c545025502d611080b485330a6416142b385d230c41598cba85d30ba4666842718650ba621184211875089626f83a90449091e29f824705d10b0610d82c086cf0f8c1da40e991da04b2061c22701ee0c7c061812100aa03a21b2c0bb0c3d09b60f3818a84bf097c11d822e83e707cc136435f84de06621a0c53f04610cfe094826709560662199c333184e30742108c1a866736f4213842518e90ca645b83e118e10c7e2a583c08633151413484c70b2d0bde35c82ed82360502175c4610269089611280b085d3057411842e78a7a0f0216fc53d07a20efa034c311062601a41e042dd86ca0c3a16cc5d309950b460dc8dd8827702ec09d41bf803606fa153c4bb0651039e2d280e685230a440108d371a3a0c7415380e48413007c10442cf897236ba166c19d1ad1052e210836d0295088e26e82230a6d0826366820885970f7c43342c78a721262011c4bd00450b1629c85a50ad50ace2128cc28563108c1a342af8272040a155c5eb0a050aa60f1811e854f06742bf42a383d2047a148c5310a110a3e30e8d6285170a2c343413b8846243c09d428b8d9e0e8a142c1e9038d09fe37e850c84fb1084275427b83ce095a070c0170272038430c42798ba216d2108c0170272084430c40e18c9a03820d5c5390b4a15ba0bfc4e50c2d008e31781ab0302008c0bf427784aa063213ac2db0bf909ce1b8824c84b3346400e8d7a838300640e04257839a070a126c1e90c7508fe1b88cc68383187c0e04237839a087e00b821383d218aa108c65b022d083e00b800684170dbc35f420987c218fa103c3190c7d08060b18c0283e3073c0e241e1827207820b1c1630d7604b20f6c37303d618ea0f0c3e501c1074600f837303d204e427641c18d0e235a0dfc1e906e61bd20dbc01b0c3d069669583b483470f846cd816283430f7c18f419587c204720bec01f02f9041e2118106832309a42ca418787c2007c190417d87c234ac096416784d2066a0b2c42306721b441d9416387c223020afc3df0641054601e8dd509420fc20a7c1230229052e1f0801f1a8905261348194828f174c2da414584d637b208ec01f0239050e1b68bbe827f05b40b580c4827b0b8c2fd413b88460d12096c0b905b904ae134822e8253099c1174127882603da092c4231aa5047605b8306820f1b341db410381760cca07dc40502c903561ce80d481f30a0c22a409d89c2027207bc54b078503c600d82d881cf150417b40e58042062a06ec4bb08f1036622e827481ab0e7c18740cd86e607ac07f40bf887e123c21e40b3898607c40cd40a981fa1f1407380ea814f0f9418f40a5898e09bc0cd40a38a8a))) (q (ReplayFast.packedGroup 6 0x101c01c403f82de05b40898443088100e618a80250826017c02e838702d205ac0088121051a05b40b7803f0052009c24b84a51392025c20b842d0062071c1c481e303ca13045418197033a255c01c406d862a009402f80330086101c507405f80b20042021c16902d6004420981211416108414f8a2280530c240b7816d003e00a2019c055002100c60b5841d0282018c03087fa804b0094184893d006202e402140318062009c00380328087101c54c4033804a24f4368816b02da101c0498a98806300941ed890b006100a600b843f007e281a012c01100aa0c240b5816d080e00a45038a99002e031c1e28024805305bc0b6803f087e05ac0b680c7078a0f640128ac7096a10aa012c027061202e436683b2802301b40148011013a290c184801f004a12840c7849707ee009c13083bb1496059c30c832d1ada03a2014c02500ae00a2018c401008500a600884a1031e125c04e83f7004a00c40148033061202dc013820f0da2101c54c83e308360ed2019c3090272005c05b8053004e0f94088830701c2094c0b4816f0ed605b43db82fb060603ec0ee884a80530c240188139016e05bc0128053002212840c78497013a0fdc0138169154627d4088840700521dac030805f110e212c182839e80630c2405b8025002212840c78497013a0fdc0138a07143e007c1f281610c3234dc6b68261141e0ed41e2830907ca06f2012c011013a009c184802500f20d6402780d3016e00cc5038a0b143e284c00f83e50672047409286b1065a283c4b584b1006100ce18480d3016e02740088027041e1b040198ab91546029e1b783428067009c1848017013a034c05b81610c96083c36086b1092e12941c280110942063c1fb8033152a04941a28127153100ce1848017016e009c0b7816902da07841f280a703be11d417e832d0066011c4e340d3813a00441848a591486291c4fd83e511950096203802480630c241f28ab506c2286a012c031078a027400884a1031e125c1fb8027061205a424d816d077610dc0128aa31532290c54a83e302ca108c3e680d31131009600883090052007c24b849b086e009414683bb004e187c0b086190d0e34dc6b6813f076a0c2400f802702de05a41c5836906c2283c4ba8094827f0ed45554031802212840c78497013a0fdc018813f061205bc0b581d115462a645218a9513ca0f8c211886d0f46018441941d186120eec0088027003e00a40b08d37061206f600f88ae82cf009c184801f00520c1a09fc5470779027624b818f0942004420383f312150046203806d06120eec09f8a4b002202740b381d11485059e0138309003e0f841c58a5106e6015c4fd4011827e292c18483bb00da009c523809d14a20044521801f07c20f32008c13f00da125c24d8437013a009414683090776009c0b7816d007e26e4008841f03c6103451f826906a904fe18483bb00da009c0c784a1092e05bc24d816d027e059c21b8025013a0a341c68269037a0fc401f835503b227220b3c06d02ce0746262817e82cf04fc03684e5013a2b0c184802715320e3c54181ed00ae283a09fc54500da100c18483bb00da125c0b78169094a126c18182f5086e0094146809d02ce131c26281fb0706025409f8a0b1562074454a4167804a0a340138309031e128424b816f02da059c558825914fe09a40de83f1007e0d544e381d983c6004420f4167804a0a340138309092e05bc252816d084607641b48383071200fc6bc843b03c60074008816713810766012818f0942125c0b7816906060bd409f809503f606f42e583f0837b151418c81518b82101209fc309004a0a3401384230422063c17f82fb06060bd40ff8a1704b2280c134835502a20f0c50383e112fd01b617d82f5080e0fea021c309003e00444e24027837a04fc0128353088e0c140b7805300f206f41e3806d004e05b4180830b008e0ea402183d5095d06f60288446827f111c0298031892e126c2038436804f101c24b849b02d605bc2238053060601e41828051086e009417a81d900f607e40c784a105fe12940b6813f018e089c1858047037a11341c4844b03ca009c01883f9064f0c9c19284c507e51136223805300a224e41e341d9860a111c0b780530612063c250849705f6126c181816d089a27fc5058a130016101c4da8a0f007e281c1f883e103b201440e689fb086e108c471444d809e111a225c30902d229fc51f8a8706e204e40f48858888f0c14223800d001210044de4447860a27740058401136111161e28162887f10fc184444380ca1d2a220c16f02d605b408987ab00c61d22088c309002e186432d81108853019408a4173816e007412c81e702c20a340b94387888210a2089c16b02da1ebc0b7816d0f82017c3a74111827204441c38112888305bc0b4816b08821f8402f8766888305bc0b4816b00ca018c3a9443f8022005c4da443d87c2379a1fdc2a107f510ee0b78169000e107c36081e3068e0da404a443987c6379a214c16f02d205ac42487d500c21d8a20bc309002e05bc0b5816d010a020420f841701a210a43a5441d82de05ac3cc88d300be20b20e3c309002e05ac0b681c7083e13b434080d10c72022421c8063083910e60b5816d0f5601843e0442d8612005c0b7816b02da18d43198d951a6a058404381c5082e0344214c0650e91107e30f8d3a80f3) (q (ReplayFast.packedGroup 6 0xb566e4803c81930bc41ae82d506f61204064435d85e2371c1e480c886af0f7c1e287d08673072c19c422789662cc2094c129044e36d20afc01b02bd0d0e0e580b48577015c0f482ba81b303642f282bf030500fe204803e85eb086c39f427592de09d44a4414f829e032a164c1e305e90a9614980bb0685037600c81e5124624ac1f58791054a19d416488f5068e11a40a680dd0cd50d561f0820a86a712ac1a4cd770c460c8a1a1c4250af10aa621280bb05261e2c2bc86cb0bd234d4154852e856b12cc5be422f84660ad411741f98bf207e4297434186fa172a19cc1e71a62359a021c26700850ca60278118864f2d840e68b80864b07240ac42e987be0d8211ec23d04b90a6617482bf053104661248118864735f41c9892a861702e41a8430980360dcc398828485bf0dbc17941c785be08a41ed81c685f704dc075428785f608ba074c28701d101d603a8378815f0e94057430588160fc2181c1e51a9a0582180c37103d235e212ec2991bba096c01e423b843a00f411d825d1bb90bfe00a80211621030614980c085fb005c47e42238446135a095c12b04d20bee113823285f302e425342f7819e0ca20d1c0b90345049605d8124820f02ec083412d8a9204b208cc3d902310646263819084ef007413b424d88e609320aec54702b9028612480a085eb12f41a441f3898607ca0d5c5a50a7215ac15f81aa81df165423e859281cb07941b780e51b3a0d0a025c26701dd011e02b804700a6012a01acd37002a00d448a40df874e02ba01acd1d0c96037c01a894c85db12c463d42eb86ba10846a94295852a072c0e68b4685cf12cc5d842e186e60dbc673414382862f2a166c4b516090aee0f38bac856f067c153c1cb04a9032606485a8853b12d4678427588fa09d2026c33b12c619240dc804c848702ec21184ea847b08f4121803c852b2d0c0e78ba2850302e421c40c1850a07a41768680813b0564149809c809b030402640678dd200241ae80970d6e18dc03342558042095205ac1e511ae00646c14027804e02d41d3830e84bf0054004861e84ab09b468f8d66819b0f9412a80cc84b32de40e68b5884a711742f2424d85a617c2123c493093a0fc2118c3590991052e05c814a84530f441734227842e066c14080e8843b090414c403f879e00fa10cc2691bd9085611085c484230f4c04c41fb8a9601920f6c54700c903ae07e80ea83c31f1407e818f0186112418841df87be0ed20ecc24909010176122854500ba09146e341d584920d04117828d04a20faa0e9c24501450746122823100bb017411741c78826082a0decb1909622c720d8c36f0429065e1b9824c80d706c40354193826e0f6c079418f8a8a097c09584c704d20dd411980e90335037634a829481ab02e40b040b1854e258c23680dd0812115c23d80d5007d02361e28359027501ae25e81970676083402483a5011a01ac058416f83de064a040c90b0102172a0b6c13907c2040a08cc53f0ae20d0406582bb02320baa0b5c227045225ca0b4c30f06220e74031416784a20b320aec4310781050605d80090c3104fe05c8644825b0a742e782e10465049e17782f903fd02c610c80b080fb0dc403e41218966312208ec4b516f5045636783b0802300441bb41139a8e0d0a013c3a5004d044607d8c6b039e2d5a07dc1cd03962dca076cc5117be095461540e9856a0b5c01e40e1897a099c29f8043095d035e1b681e71af1034e05d8de6818f11fc1f740c388fe03ac1fa40a783960034315409d8d0e197408a4093987e31142108c5480cb0f4c0324091886637b406186f8811f0dc417b8346810703f40764081866211ec187839d008101fe29e83d100c901e620483ee80db00640f284ec80cb01941df406986260c441ac8970802300441234065802201a2031c01106fd018600882b680470044011405f8022074a02ec01102b9010e00881d480830044047403f8022010201ec011007900e62108090806337b42a4829f04a210642e7402984d6149a013c0750439009665984b1197100460128051002100960088027061205ac0b68055005200e406383c5000e1b44012812d004a00fc013801100aa00a401c8407000e1b040188359014e283a012c05d008600fc008840702d605a4012841302422a64210829f154d017601f8027002201540148039000e1b0401883590e1d010e018816d02d6031c1858407031e128424b8326807f009c0088055005200e402c8407000e1b440b6816b018e00c418583c50612125c2528aab025a0ed454a83db0d2e0c9201cc407061202e424f842a8067131c6c34031806600e401889d3080e281c01480270612063c2508497141e0fc405c83e1000e1b0402f816b00ba282c021803f068a018c03087fc806300e401383090062279420389ed01720f8402f847513d100c601c803300be063c2508497094a01741c283870062020401f840707e100fe1848387007e035c0b7816b06ad00e601980290022009c184816902d60c54012841302420a3402f806d007202e403c841f00be01741c3802700520c2405c80070d82187c34381e300fe0214041803f01ae05a40b58011062a00942098121051a07140e58065060a299a032c16f02d60d0c032875d06460c3a03cc16902d6004418a8025082604844f48421053e27da01cc039080e27b201cc06d0066) (ReplayFast.packedGroup 6 0x96209dc36d0561043600386c1056102660f6810d04ea043404c800b020204ec03782cc8277043401f813a8143152405082530bb613346ed40e786da039c0ad413b841a258c1ac83c502760cec2ed822c821f23d40ad410d82ee0262054c0a90051042e6a78228811b0834046896282130cd425d889481cf23d415840b1896632f40588b348133039c13a810d01ce026401f829900420dbc0f2810f0c72022c084810b1af1043e34086b9021e35f2086c099007e039c14c802106de07943498235021a107a14cc101096a01bc67240e781320a6401f80bb049a13dc36086d106420ac41b684b5096618fc5e68bcb07b6039a190c24d0042108c19e830389662f3a14cc2990131091e25a8cee83d70dcc0f5824681330264181430789660b3a182c4b519c90c0e040822085fb12cc60242cf896a33da15bc4e11a51043e0878346854f12cc25a8bcc84ff12cc083c4b519d1033608383c506260d640924099819a026415d424d89662efa04cc03f01620cc425d80990026225457e4099896602645df40cd80320d94066422d896a2f0204cc107078a0262082c019054d00fe082803e842b3214041c4b1190100fe01f822d0106016460e403f80ae014c02c822d007e13940828b531726072c0f2854907960b9430b8d291866311c6218339042a0dcc2be835304fd08b60298059045a093408c8120856b12cc5fc42a786e615ec114424d80b208b408c80f6808f0cec07e820d06c6011a11ac01903ca1852116c3ab0105064e45e8ba280db0dcc184819300d907060048b628107015c04141b783ce0c1420f408380a6020a066c5490451020e11a8021007e03345d08b5b0a92079449c822d19061abc31e837303820c84044808b17d20f6c04b813701062c5a066c235017600fc2728549019a0b946948ba9174a031c0ad40cd8a9216ac0db893909ca00fc2a4861705ca32541a980cc836f079405d802106e6056c357863d036e057c190831d0112022c1ee802b07320cbc359873d049a14341a486fc845b00fc11642998a9200841b28228846b00fc11a8119052b31bc130c4b118d508d625d817e845b1a1c0d38c80845319d43438322838307940ad83730c7a0bf20a7c0bb078a0eb40a7403f80a600fa0bdc4b319f105762598cf482b71a1c33a81e71a320e4c68a403f80ae00fa063c6af0d9e031a096c4b31a19041621885471b11033636886b10176031e18381de807f0414272854902f6033401f8d2905ca04b40638b44825b15242728431045204b2063caff056e2f1a01fc10502f603342a4820d12c6115c1b18295018e00fc5a240c7841a0d8c4b1845709ca0b946948021001a056c05b803f1716031c5e3415b8c3e1a1c6b38065178d03360bd8549020a07040f2822d019a067c1cd86731a6a095c0328b7c819b152427282e51a52185c5778af715e610c4114815d019a0f3c0ad8aec845b15241128065096a046459e4225833e0d0a10ac02106e61cc46b341c182f6152408284e5038202dc10689631a520b9422b8363007e12cc67a8b7d018e3012054c26b015107062a481c1001a08344b1845706c60ad401fc4310452098401f847d09b105ee2a481050042139411282150016067c1b2866f0cea1a1c6b4825105320e2415381cb02f608d411681c4854f34a45a442998176002c010819f06050856010829906ca08543438aeb039634a46b38b028533003408c84b515e908960828225053200342598b4685331394167802106ca1a1c11280bb0532072c6b384b312722f2a14ccb4b06ae258a112c21502ef05dc0bc80b4842b02ec0e0c0210381031e18a8339054e09440ce87c501d60894063412d853204b410a433d87be034a112c33d093a011c024841104490e261b2867504d904160bf84bb02090e1e0098afa820b04142728ddb070b12d42598cd0820b014c082800d0709041608284b7063d0e162598b72820b015c0824383896a2cca082c10509660e0c00c8bb887070d9433a868704da05d46b341c1838205d4181431f8966333a15dc4b3177104160bf84bb020909d62598bc4820b0414110c4b31989056e13083e9096e12e421884ab09ca09d2082c17f097605fc03f8105096e12d466b410588620c7c2728053025a015c080815b0956061427e81fd09760aec25c82210b9e116c0ed81110fee22fc082884486ff12d467e437d896a3322020c5390b4a01021bdc36d034a0f1418d437984ce0a1a0d1c6ef03450dde1f1835a86eb00245a841ef83de23421b5c0b9041d01f605c842100f90d9e120822a8503005c140436181722f72094c54904ce04a2162c5b7068d0b0e00f843c81930f64050824907920324161857084a70f64124836a814b02941b041ab855a0f640d5825305890d7e19d88f2860b0a341ca429183ce0db4123c11b052106460c8806f01ed088e1e280b906cd06b61ac820c832301bc090c121184504f61b682f2824312c460f40f7896a0482074c4b31881029620983db01ed028e263835f014a028c01481ad01d103be2d28539098e09a4070819101de091c18283fd0445010626385930b2a03bc09e80a5048e0c14020423d9b6e08f2095c54502550d76146802885e301bc178430791de24ea15cc7d111de0c1a037c24907920f6406582b900de0c4a178cc3f096230f2147c5930b820b6a09ac019051d01be22f806f0269)))) (q (q (ReplayFast.packedGroup 6 0x42a057c42301760054004814104be049432d868702b500d6211801507be0cf41058009174a013c5af4007803a2c6c0328c79015e2fb40038c5f01ce00d201cc3e1017210840d18038806b0f8405c801501aa13dc01a86d104a20d6c6f68c96800f2fb400380e7801201445af400787c202e400a80070da20d6c64b821902e502be028801d00ca31e40738c5f16360c545af805504062e940fe836f03ca02ba073c0550f1e028c5d280df992e0b7c64a40d7811a3082061c3e111160dbc0278ba481570024066401d83f60072015c07f1b59007606f802b003a044c0c8806b18b60084055407984ce063c07e81b70f8a030c03c406d8d621b04379401d86da01ac00e8191027602ec21186b90d7a34dc32d818700da15140738be304d600a414682fb022d01b61b6834d0846318c07380d70a920a0a00ec10f00aa0a940368145003a318a0a2c3df035a0ffa036c26b00520514146820901ae01b42108baa805700ac0a840ab83ce0db44c78c890a9202aa0a8c0df162e00541b689410429044e02a8ba103623202079c293058900be25e81288057037c0a8802b05fe0a1405c827680570bfc1b6802b032204ec211834d021a1ae46b08d371a3a0f6c18e80f3005e151401480e7051a0c045cd402f98c62c7c017826c81e7013c082826b005203cc14681370c3504160e08b1e80570bfc1b6805503d607c42a28029028a0a3401581130412035c21083af020a2eaa104cb9b04523192015c20901ae10845d5802b164108265cd8229041107c663181e7082a323a0f5c2ff07be346c3588d7703e20c346f6825103d631720f8c05104dd054606f836d03e20ac4087819108460d346b083db07c22fbc2a28269063208cc117815105b5043e02a810e84531084180410f86da043c5c481b117d507c61b680a303e208a40c8813b0176108c1a686bd175235b41d080688453028c1b6878f00a209bc58f8ba916c60054114426f86da04f41378bab16422d94002822983d209c404b808883e3028c1b6804f00aa064405d8423069a2c7c5b1801503e1037e03282b901be31ea015c37303ce00541a482290d6218f418e802b0111037e0328daa815f025c3c680af01be0c3a15cc3d900de09244c38118854b006c0108b9a803b08341ac801c854302340c8428584ee0f841bd427797c610bc5f542719b2a18e435586b90de5044e08986ef069509be1b683df027a0d3418d8191078a01540d2801b175507c60048692821f0f8408741ed83e200246bd40c1802a03020bfc00902930f7c15c40c984de0102060c00905710196060854500b203240bf8057098e09a42028233045e0194272828d03da0a8416d82d7063205241ed84d506220f141388c211906324c64b8c8b01760b62138c309032505fe060854500b2032413b80c10a8a019402c80c900ae014c0bf41eb83ce34520bfc215032612e40bf84b90a8a317408281eb07c21a045f5835d050905fe25881e918c22d840f58681034d03060fd805900de0b0402b84bd02fe030413b82bf07be0b0c5c88bab04e20a92060cc83183a321c5d080c119110b0602c806f03f60b0413b806f059a00fc12e42cd857e015c0c982c387be006c1b981e90c9e3242160cc8318b63074643803f1912030402b8ba0857f323c2588c98856b0b742ac832d08890ac600a801f160d0a6605b839081830dcc060428f87b21562141cc9d0526309213dcd7d1a3e0e6a13bcc8b0962324a138cbab0bd62ea212ec8fb18b906260f18188811f1084047425b8966329212cc427052606a211dcb1109662c9a11ac1e3131d08c61498c7e845b2ebc0098b9e84132cbc0058c64840b2d940048b2083770604160818282d7096c13181bb007a0afc0b540f981f209c20f6c4ad051d075629f81d48193028406441e185060b520e2c0b90585036622e80d8837736dc12e401382e2004a0dbc26703c1059605c816482fb07a40474179805a24bc4a14173992a0c34645410d817604320adc4290389047658b800916b5043e18d83c502f904261f182770d0618fa048c0b90411004e0488055002502c605c83e10571004e0f68012813312d45c14045896a2dd2009c013007e0244022854912720264058832906fd02c6010836d0157056c05586af046102ae087845281330ca4182404580260244040832906f900760108453040a0ffc35c832d07b6347404c4013807e0644048854900260034005801d065224e402280e7011a013c5794045801a013c08e401d801a00fc0c88091003a02040058329011a0e0a00ec081009e2dba009c549007e064404880ab056e108c2a480bb01620084009801d008a05cc08482b4808b011404082268163152405d8365096619d40db8329046902ae0bc8021002602c2022c54901fa114411d81bb015601120b9c1730b960da43498347002600743608b0b161a188c13d4173863e05cc15a41798a920adc05d8365096619d40db8ce682cf0f8423a413589662c0204cc8f302ce1f12048c091013206440bc8ded04a224e4028800d00022d240f3813482f302640c880911bda09440f28001026b05e44914091845a0244153809911720642048c54901320adc0c88091053e04d425983c9059d04d66f68251053e16ac1e4813504a712cc11ac4b51a1104d61b8813501720372116c03f049a02640c8803f1bda09441f681cb00a2) (q (ReplayFast.packedGroup 6 0xb2017c275005e0bf404c82190296064204cc09919c633d41868cfe8133006c1b9811f03d205ec37081910d56365469a808904ae01440924043805209d402c801f0052028c07480430036065c67a8d01039a0a62021c4b3060e0384602402d897a04bc1834029805200b400f80290136010c49c824d09660a9c5e880e1084207145c64043803e00a404d80a7015a130c29f84af0086037405782df02760262057c4c30a7e12bc02184b3008a300a053c4fb01ce09fc16f8090808324fc020803c81370d3c01982a70066026c05d80d28137006c0a480e6806714fc04d4029803e00a42a284c7062a0b940778045019100a600f8029006602b45ea8bc306da04fc5c784b501c22f5a019c0a7097a12cc0198143025204fc5c640a787be006c25982e102be04fc1c586ab0176365436180a704a6038460540a7803607a40df808901161434414847305a61bfc0a64029803e02bc18180290172029a014c4b3014e342c1f08028815f02bc07984b3054e03845c640f3803e0a9c15a8118815f007c05780b9017612cc06980e117ba014408c40d380b203da064c37901ad02be00d8148815b12cc675836f027e029e25980e701c2303a019c4b3054e03245df401f803e0204019407d87c60aba019c00b00d6089a00fc01f01020aea00fc08104420204019801e805b130c095401f810200b400f807c814b1094069407d80fa03841c2407d898612cc66a807d17f20dac36880b9197a0ddc669407d89c603ea020c29706cd00b600f8081014a00b46668cc7197602bc0f4898f032201f4665826900820df203ec179039601445b8402d831e020400f80a5014e12d4259802d19b232fc66b842101c20a045fd402d997a108403e832b0d72046c05680e1005a3372056c17d17fd029e05380e101e5029604080a500670e140778032814b02041108081003e12d425980a5199e12f4035811117f2099c07080530336085c66e8b3316ea049c0ff80ad03ae17ac0e5809705c61e12088c0b906d6087c36881110ab2088c66940a5814a038466f40fb825e0e12053ccdb198630040f48017017209cc0538c3b00a22dda052ccdb180202e411b8cd4803f152415b80a3097a01ac0408221025203ec5fa801f029e029207dc0b902a20c7c10f827301f601440c84151997e08dc65e414f843206420a5c15d023f02dc11b827319c1040e49283df06d20aa2042c01b07be043c49281030c46021408f404b86de006c0254145993a2fbc1f0835080970f7c02581a480cf2d6c0338c8082830f843c5411392820432006c00d0016043425981131669043e35886d1021d04ee05c8166819312cc18a8bc517962f4409e814b179e03245c6412d86de2502092cb7d012e2ce208bcd0f084233da086c4b50219044e1478af08137130c04d410f834223bc0ef410d89662cfa07fc14f0f1503d6633823918d50376261896681b72c640048b5c80d301a458a40af847e2eda00fcb0904862fea00ec081003e13ec00e401f803e03fc00e80dd047a0c1a052cbf517fe0c345fc401f803e007405280dd047a0e1200fc01d1272063c052801d015e036c00f80e7896a04b200fc4bd025212cc1ef84b504a6035c67480b9003e0dea06dc4e5031e152425e80dd02d60a1a057c0af0039029600e80db00ae063c63880a518cd036e00e8007098607d413181290a560e5c10e81e0815f037411e4035806a33e2054c3a31ae6056204cc4b31821007602a801d013201bc183409980aa007402b8191191231d41998293009e2d6c0d48c80803b020402a80570152064400e81f504ce01bc0278091070a09fc0738039096a2d3a048c4b50966343a022c01f016100760c7806f009e02bc0c7801d008a12d466e4045808a0a4c21280bb001a198434386850cba1b3c1b28729022e1e2c33c813701b60f6c3238bfa803b063c07a80e701322e1400e809115ed02660738035013103d6149829d084a02ec1658246815f02bc079c4b519bd02be07a80af096a344a057c3df069a023431f836d168235b45c38015028102a602a8057066604340548191031e013c14980af18ce2d5c0d48c6a815f07d413380f300d602ba079cb5900722d32057c2b1052603cc0578039160d03ce63e8b1500120cf2054c191031e001c6368c71052602a415580f317c904360378c9081cf0a4c006866101ce1a1a080c2f7061503fe0038c6881eb12d467940f383c6099c36240e791ea1b3c1b282070ce100d61b6803481230db4164898e803b108c05d8015001604340b080911bce0db418b8633003a305206fc29303d9037625e81ee81af12d42598c0c81872ea41868ba2811f07a404740a985260be2052c30d18d5028e27286e480d300245ac406580d62c5a025c3c500d100ee1a4810b0d62029201ac5eb084e03ca014c01b06e60e2a00ec3db04ce191c025815301ea00ec0ce833f02de066414484ab045e00f2003c1fb003a320c0328c79000e320c01480d7190500a602a8ba506de00a45f683e10616325c6f6825100d6317c0f280fe80532e94080802918be2e940f2801b06de09c40458137019e02a40758c9504a20bcc06e40298f1e028c06f4007803a019463c8b1b000e30840148bed006a030c5af40d588460d5201ac3e1002a0024092819502ca0d641f34029884600d464a8545014600a462f828d015e2d7c0278ba506de) (ReplayFast.packedGroup 6 0x20400c824b048a06040ce81830436074425684ab030a01745e28bb9177e2f3c09e83df05e62f2c4998369172a0074115825104ca02f402f81f9065a13cc187401999da2f4400c8cd48067005c02b8029002e02046408c6b18ee008402a804f0322023406d80cc805300cc01b8028807701741228043030100de01d803700ae00ec025803d007600dc1228dd90102060c0ce8061039201042588bbd04aa2f4c02e8bd709c612dc0818059173100de0408037007e092c02e824505a237640c1840f033a072409181bb00ee04c4187832d00b6019403485c70962340a034c4b1180d01966198bf7056602dc04e405b999a30242e38d06807f00dc040824b00ba09141688dd90306103c0ce8123037601dc098830f06260cb41e2805b048a060c0e4805d096200fc178842500c900fe210803f02c62f84032c0bb013900fe5fe8c390212337201bc037007e012c02a804f096231145bf825919c901860108386806f018401b808100ba09146ec8183033a019402a804f05ea06ec013822b1b9e031412883c501c612c4034806b05e233045bd8b370042037a035cde507021b241b48d1d03120252034c005017606346298c39012619d4033c3df022901961228dd9033a01741258065045600742588b99177a2f5c0268bc080cb09140c1825104ca019402f867503761b3c6e783c509622ef45eb8bc107be10841d8401d848a0a6c00e40659ad20e1c0c6406181020174020805500b712c466f8d1319e63154026c3df1265012e2588bc8808312c45ec40298052015c00b402980520ca400b4029810200a41768969002e013c02a8191011a02ec258802f18de01045b0404580aa0642020c0150081010e02981b3048a060c0dd82f503ba031411582ef01fa03e2019c07b0066005a020c00905d500fe2588d04807b083404f8075009900ee1ec85db12aa0ab412784d501b215ca00cc1e5003201b46bb8623031606d446b403783720d7a019c2450063060c0c081c9033a02d2017c10d037900ae153819280530244648401d8496018200dcc5b001b00740064017802e006c014807f174100a6006801700562e740038b9b005200fc11684e1003601c406140298036005c0158b9d000e00bc0148b9e805f006c2ed832d055a0d6400b8bab001a00ac5ce82a508420d1435c8d37034206ac5d4402b928a006e0c98017803600ac0068017128a315a015c1d50037020414a8017802e003400d802b03aa316a015c01b000e0034015803309c200bc01b8c6307be0ba410586ad0826108c3888031182d00de1e481d9053e09ac0c880d517c500ce015801b001a3194017836f05be108463183470d7a1ca41e48249051a09e4163402f8056006c003800d00523162016c4b7025d00a625b80288057075400d402989c604ba00dc01b003f24e4003401b800e006c25f800d003e00a42718d86805315140158c91096231dc0148c5c8057318464d8c7b00530dbc210810a803f005c10a401b801a097400b801f00a6085415f8029000e12dc271801b192212c40818059183d00a66468b6103ca069c34380c701760164611401f802e36b415f801f01060b7c648401f990a0b7c64d401780fe005c1088294802f001c00b84e30a9634a200bc00d003e005c015401f98b2071c12e401786de152c01d400d83f6063c01684c3001a005c5d08ba900522e7c0178bab01022e741ef82f306d200e45c48267050e12b4154801f032100be00680c28053005c016800d0066064a00bc02d09860034040801718d2321c0148c7506de13ec644802f17d2099c0cd81e3131e0644028806700c900be0068c6918ea13ec1f2820b066601ac0068c6907ca232c1ac836f00a22c5c37086ab1b2a1a9c31886b100362d6c08e8097041e021c0688957006d00a600b802d001a00cc10a4017810200b4261800d002e31c400d802900b231f41b784fb193a10841a386b90c7204045f7826700a2066c5b181e30112022c04b813701d62c7a014c00d0102005c638802d0986309405d802918fa0dbc27d8c9d028a099c11a819a8053005c0068c2501760204638801b005a130c27d8c9d050605b45f7826700a6066c0f18079020a107a00bc081005a003400b84fb005200bc01e80510172012c0358069008900be035800d09f631cc6338421005e00f600f8040805f2c4c140800900a22d5a014c059002f020401684c3001a24d400b802903220ccc02080bb04ce07cc05981af0d8a00f402d81e3048204cc11580cb051a0f141db85bd0d9500a600b802d098624d40358081001a00cc029802904ce07cc05981af007a0904115828d005e048400d80bb02920214102402f983231ac5898b570176141c0f6402997ca22dc5ed8bf1160e2d3400d80090149005e01684c3126a020400680cf05ee02e41fa801703220ccc05f81390772226436481571a6e00a44ad82e90461005e05c8017005a130c49a806b010200340298029005e0522020cbe517e20b7c5f34029983200a4639402f840a00a41ba8b0e805b0034016800701022e72016c02d001a001c0408c6d00b203d2016c00d000e02040378294801b07ec0064029852601f200fc26703e606bc020400d803e00a4035800b026a002c000800d06de044a014c06b005209d400f8029005a0c1c00d84b3025a3382016c029005a00cc183402d8052007c021802f09ce))) (q (ReplayFast.packedGroup 5 0x51c265872b0cba1b3c07f4035896200440074021896232a200fc4b50572003a00cc4b1001f07ec0108cb9195a003c616801f18c20204651805500ba009c65b82df00b200c2007c00f196a0064019834100a607ec6518b6b006e32b401a8021197100d605d842502b202a404e8687078a048c367825f02822cac3998bf2803332bc0078cb503f632b421187f90d0e1cac49c8cb905260062010c01f00163182007c0350016008400780331972017465b813d0102328a007c00f00ae009a007ccb9001e07ec65680b901762fcc61681d3196e023c02c8032801f003c010c1fb1959003e65c82d11656003c01c82130042014c01b403980122dac6578239006601642ac8c2d078a0a2c1514035806a32ba01bcb6b039e32ba01ac4b318c100ce0198034806332940088030806b329c2588ca48067004412d8c58806312c46534027804e0b9c0088016804f009c5d8402f802a0522015cc2d096230a2014cb2709622caa013c4b117690086653827d1971007e2598cae803b12cc64f401982b213d42da40138372027c19d82bd0aae0122002c0050026006400e8081014231bc002801304c100760028013003e0066002800b8a920742002c1fb001605c401480048017002c040803305720c1c15c801900ae011c1c2802b01ae00840bb80b080330ae40178091070a006402b802a8033067c25a80b5044a09ec193829300a203da005c2b9001600cc00c805503220c1c259808d020d0066005820d12c60f5c00e84f3086a0cec0b480810066076c2598385096a00ac5c08ce9022e0dbc0e588da801702040198019060e12cc1c2802f096a00840058ce9019a015407b4019803a00cc00c802f096a00ac1128b80803b0204019801d041a013c1ac84b3070a12d40158ce9022e07941b780e502ea070a00ec4b3070a00bc25a819f19d2013c015806d1aee0e6a00cc4b3006500160028057030a001401d824500ba0204029805900622f145dc8bcf16022e545a383df01760302002c01905a2092c1228181033a060c0e481d1095601740408005081e048c0dd807700e6017c098830f06260074196833709a60f140318155006e009c67a8ce1198a00d46204027804e080465e4027804e0614210806b1bca02743648c35052203b201bc4ad095607dc2fb8528804f02ec1b0400580320b441228181033a060c0e4805d0102015402781bb05ea009c6e780c504560f140718251003a00146628c411ad2347c0ac4005800a01ac65e8ceb166a2de4010817e800b001405d818d186a0bc462586750842019a00eccfb19da344466a804d189900660408245003200c45e28bb9177e007401c8b8c803b) (q (ReplayFast.packedGroup 4 0x20400640018006001c1688000800f07ec00280430022003c01080bb000e010c00280110055001e00280430022003c02a80270076010c00380590061001e002804305be002c012400383f6010c00b8003000a006c05d8055182d000e000800503f6005c02b80550322010c01c801a8003010c00280070002005c5888009009e2d52000c1fb000a010c008800f004200140218011001e0004001810f0c4612c40028043164e00245b38051048a002c6148183064a0092001c005008600440078b2d00122db40288245001632c461780030049001e0028043000e00440078019002600ea00cc1fb0039004e0028315008600bc0a4801301e2009a003c1fb000a010c00382ff0036318c1ef80190066379c210803e80330014003804309c631740168018803b010c0104015802a02aa006c00503f6008c01a800d0039008e0028023005100d60fd803c805300d464f401380260b44014401383f600a402b8005001a00cc009803780aa0a82014c005005207ec006823a805300140118028802707ec0028013006e2c92009c04f002607ec006801f003500a60088028808707ec01b4041808a005a01fc939004900c60028030804b00fc0088024807f32cc2598c64807b003462b403b896232c201cc08d006500de011800c8007000c2e98293084a) (ReplayFast.packedGroup 1 0xa010c00f800300ba0002001c01700ae07ec0028043002e0204006801b006600dc5888041009e00545aa40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23634 : (runProg 6 (evenMask 217) (s23634,get4 s23634 0) p23634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h74 h85 h89 h98 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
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
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have good : Claims4 f s23634 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5101,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1199,Z6116,Z1199,Z1199⟩,⟨(R u48 Z2255 48),Z7369,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z309,Z5267,Z309,Z309⟩,⟨(R u96 Z1440 96),Z6420,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2435 112),(R Z7547 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3519⟩,⟨⟨Z618,Z5538,Z618,Z618⟩,⟨(R u96 Z1654 96),(R Z6743 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2796,Z7829,Z2796,Z2796⟩,Z3827⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5826,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z2019,(R Z7028 u118 118),Z2019,Z2019⟩,(R (R Z3025 u51 51) u57 57),Z4808⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5143,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1244 96),Z6164,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2312,Z7407,Z2312,Z2312⟩,Z3327⟩,⟨⟨Z366,Z5306,Z366,Z366⟩,⟨(R Z1516 u85 85),Z6592,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2483 112),Z7601,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3618⟩,⟨⟨(R Z667 u73 73),Z5582,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1791 u33 33) u51 51),Z6805,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z2831,Z3864⟩,⟨⟨Z1010,Z5868,Z1010,Z1010⟩,⟨(R u112 Z2064 112),Z7088,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3077 u52 52),Z4882⟩⟩,⟨⟨⟨Z186,Z5197,Z186,Z186⟩,⟨(R u89 (R u74 Z1339 74) 89),Z6300,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u48 Z2349 48),(R Z7469 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3393⟩,⟨⟨(R u74 Z501 74),Z5427,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1559 96),(R Z6636 u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u113 Z2613 113),Z7773,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3670⟩,⟨⟨Z739,Z5704,Z739,Z739⟩,⟨Z1873,Z6880,Z1873,Z1873⟩,(R u113 Z2930 113),Z3883⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5978,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7149,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3146,Z4957⟩⟩,⟨⟨⟨Z262,Z5234,Z262,Z262⟩,⟨Z1394,Z6352,Z1394,Z1394⟩,⟨(R u112 Z2390 112),Z7498,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3452⟩,⟨⟨Z538,Z5487,Z538,Z538⟩,⟨(R u96 Z1605 96),Z6700,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2718 113),(R Z7798 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3756⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5745,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1950 u34 34),Z6956,(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2979,Z4767⟩,⟨⟨(R Z1147 u118 118),Z6050,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2204,Z7304,Z2204,Z2204⟩,Z3184,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5110,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1212 32),Z6136,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2269 112),Z7382,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z323 u5 5),Z5281,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1451 96),Z6436,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2466 48),Z7551,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3525⟩,⟨⟨Z630,Z5558,Z630,Z630⟩,⟨(R u96 Z1658 96),Z6770,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7843 u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3831⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5833,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2027,Z7054,Z2027,Z2027⟩,Z3037,Z4815⟩⟩,⟨⟨⟨Z153,Z5147,Z153,Z153⟩,⟨(R u89 Z1284 89),Z6264,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2318,(R Z7418 u118 118),Z2318,Z2318⟩,Z3335⟩,⟨⟨Z379,Z5310,Z379,Z379⟩,⟨(R u32 Z1523 32),Z6600,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2511 113),(R Z7613 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3644⟩,⟨⟨(R Z692 u10 10),Z5586,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6814,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2835,Z3870⟩,⟨⟨Z1018,Z5883,Z1018,Z1018⟩,⟨(R u112 Z2076 112),Z7093,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3101,Z4904⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5213,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z6320,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u48 Z2360 48),(R Z7480 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3399⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5455,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1575 32),Z6644,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2617 113),Z7779,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3699⟩,⟨⟨Z743,Z5720,Z743,Z743⟩,⟨Z1900,Z6897,Z1900,Z1900⟩,(R u113 (R u89 Z2937 89) 113),Z4733⟩,⟨⟨Z1095,Z6002,Z1095,Z1095⟩,⟨(R Z2159 u10 10),Z7155,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3154,Z5028⟩⟩,⟨⟨⟨(R u69 Z276 69),Z5253,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u89 Z1401 89),Z6372,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2405 48),Z7532,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3460⟩,⟨⟨Z557,Z5501,Z557,Z557⟩,⟨(R u32 Z1629 32),Z6712,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u50 Z2745 50),(R Z7809 u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3761⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5752,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1977,Z6967,Z1977,Z1977⟩,Z2991,Z4776⟩,⟨⟨(R u21 Z1164 21),Z6070,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2228,Z7313,Z2228,Z2228⟩,Z3211,Z5068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5127,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1219 32),Z6144,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2287 112),(R Z7391 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3319⟩,⟨⟨(R u69 Z341 69),Z5289,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u21 Z1481 21),Z6446,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2473 112),(R Z7560 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3566⟩,⟨⟨(R Z639 u5 5),Z5564,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6793,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨Z2817,(R Z7848 u118 118),Z2817,Z2817⟩,Z3855⟩,⟨⟨Z967,Z5849,Z967,Z967⟩,⟨(R u48 Z2039 48),Z7068,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3046,Z4825⟩⟩,⟨⟨⟨Z158,Z5168,Z158,Z158⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),(R Z6276 u118 118),(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2338,Z7453,Z2338,Z2338⟩,Z3351⟩,⟨⟨Z403,Z5368,Z403,Z403⟩,⟨(R u32 Z1534 32),Z6614,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7625 u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3651⟩,⟨⟨(R u74 Z702 74),Z5642,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z6851 u118 118),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,Z2840,Z3874⟩,⟨⟨(R u116 Z1025 116),Z5954,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z7102 u118 118),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3115,Z4916⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5220,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨Z1360,Z6334,Z1360,Z1360⟩,⟨(R u112 Z2376 112),Z7484,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3434⟩,⟨⟨Z513,Z5463,Z513,Z513⟩,⟨(R u32 Z1581 32),(R Z6676 u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u116 Z2672 116),(R Z7788 u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3706⟩,⟨⟨Z749,Z5726,Z749,Z749⟩,⟨Z1911,Z6932,Z1911,Z1911⟩,Z2958,Z4745⟩,⟨⟨Z1121,Z6026,Z1121,Z1121⟩,⟨(R u98 Z2170 98),(R Z7166 u118 118),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3158,Z5056⟩⟩,⟨⟨⟨(R u69 Z283 69),Z5259,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨Z1411,Z6385,Z1411,Z1411⟩,⟨(R u48 Z2410 48),Z7537,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3500⟩,⟨⟨(R Z563 u67 67),Z5524,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1644 96),(R Z6726 u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2749,Z7815,Z2749,Z2749⟩,Z3810⟩,⟨⟨Z883,Z5794,Z883,Z883⟩,⟨Z1993,Z7002,Z1993,Z1993⟩,(R Z2997 u114 114),Z4782⟩,⟨⟨Z1181,Z6088,Z1181,Z1181⟩,⟨Z2237,Z7319,Z2237,Z2237⟩,Z3234,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5139,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1235 96),Z6156,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2306,Z7402,Z2306,Z2306⟩,Z3323⟩,⟨⟨Z356,Z5298,Z356,Z356⟩,⟨(R u89 Z1499 89),Z6574,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2479 112),Z7564,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3614⟩,⟨⟨(R u69 Z652 69),Z5577,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨Z1783,(R Z6801 u118 118),Z1783,Z1783⟩,Z2823,Z3860⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5861,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u48 Z2048 48),Z7079,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3052,Z4868⟩⟩,⟨⟨⟨Z164,Z5185,Z164,Z164⟩,⟨(R u89 Z1335 89),Z6290,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2344,Z7458,Z2344,Z2344⟩,Z3384⟩,⟨⟨(R u1 Z421 1),Z5420,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1548 96),Z6622,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7631,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3663⟩,⟨⟨Z735,Z5671,Z735,Z735⟩,⟨(R u116 (R u98 Z1858 98) 116),(R Z6864 u118 118),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,(R u113 Z2921 113),Z3878⟩,⟨⟨(R u116 Z1031 116),Z5970,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z7140 u118 118),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3133,Z4932⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z5227,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R Z1383 u25 25),Z6342,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2386 112),Z7493,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3445⟩,⟨⟨Z522,Z5480,Z522,Z522⟩,⟨(R u96 Z1601 96),(R Z6688 u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7792,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3716⟩,⟨⟨Z773,Z5733,Z773,Z773⟩,⟨Z1924,Z6951,Z1924,Z1924⟩,(R u50 Z2963 50),Z4757⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z6042,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z7171,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,Z3176,Z5060⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5263,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1426 32),Z6398,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2431 112),Z7542,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3509⟩,⟨⟨Z590,Z5531,Z590,Z590⟩,⟨(R u96 Z1649 96),Z6734,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2754,(R Z7825 u118 118),Z2754,Z2754⟩,Z3823⟩,⟨⟨(R u50 Z902 50),Z5813,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z2009,(R Z7011 u118 118),Z2009,Z2009⟩,Z3006,Z4802⟩,⟨⟨(R Z1195 u85 85),Z6100,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2241,(R Z7365 u118 118),Z2241,Z2241⟩,Z3260,Z5091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5104,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1200 u85 85),Z6118,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2259 48),(R Z7372 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z310,Z5272,Z310,Z310⟩,⟨(R u96 Z1444 96),Z6422,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2457 48),Z7548,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3521⟩,⟨⟨Z621,Z5540,Z621,Z621⟩,⟨(R u96 Z1655 96),Z6744,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2797,Z7830,Z2797,Z2797⟩,Z3828⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5827,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z2024,Z7031,Z2024,Z2024⟩,Z3031,Z4811⟩⟩,⟨⟨⟨Z141,Z5144,Z141,Z141⟩,⟨(R u96 Z1245 96),Z6166,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2313,Z7408,Z2313,Z2313⟩,Z3328⟩,⟨⟨Z372,Z5307,Z372,Z372⟩,⟨(R u32 Z1520 32),Z6594,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2484 112),Z7602,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3619⟩,⟨⟨Z671,Z5583,Z671,Z671⟩,⟨Z1796,Z6809,Z1796,Z1796⟩,Z2832,Z3866⟩,⟨⟨(R Z1014 u52 52),Z5870,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u112 Z2067 112),(R Z7090 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3078 u52 52),Z4889⟩⟩,⟨⟨⟨Z187,Z5203,Z187,Z187⟩,⟨(R u89 Z1340 89),Z6314,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2350 48),Z7470,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3394⟩,⟨⟨(R u74 Z504 74),Z5429,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1560 96),Z6638,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2614 113),Z7775,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3672⟩,⟨⟨Z740,Z5706,Z740,Z740⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6887,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u113 Z2933 113),Z3884⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5980,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7150,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3151,Z4971⟩⟩,⟨⟨⟨Z263,Z5236,Z263,Z263⟩,⟨(R u89 Z1397 89),Z6366,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2402 48),Z7499,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3454⟩,⟨⟨Z544,Z5494,Z544,Z544⟩,⟨(R u96 Z1607 96),Z6704,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2719 113),Z7799,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3758⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5746,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1951 98),Z6957,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2984,Z4769⟩,⟨⟨Z1148,Z6052,Z1148,Z1148⟩,⟨Z2205,Z7307,Z2205,Z2205⟩,(R Z3206 u118 118),Z5065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5111,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1215 32),Z6138,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2273 112),(R Z7388 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z326 u5 5),Z5284,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1452 96),Z6440,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2467 48),(R Z7557 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3533⟩,⟨⟨Z631,Z5561,Z631,Z631⟩,⟨(R u98 Z1749 98),(R Z6774 u118 118),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2811 u53 53),(R Z7844 u118 118),(R Z2811 u53 53),(R Z2811 u53 53)⟩,Z3832⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5834,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z2028,Z7061,Z2028,Z2028⟩,Z3041,Z4817⟩⟩,⟨⟨⟨Z154,Z5152,Z154,Z154⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6266,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2319,Z7419,Z2319,Z2319⟩,Z3337⟩,⟨⟨Z385,Z5312,Z385,Z385⟩,⟨(R u32 Z1531 32),Z6602,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2512 113),Z7614,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3645⟩,⟨⟨(R Z694 u10 10),Z5597,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6815,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2837,Z3871⟩,⟨⟨(R u116 Z1019 116),Z5895,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2083,Z7094,Z2083,Z2083⟩,Z3105,Z4906⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5216,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u74 Z1347 74),Z6322,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2361 48),(R Z7481 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3424⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5456,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1576 32),Z6646,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u116 Z2660 116),Z7780,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3701⟩,⟨⟨Z744,Z5721,Z744,Z744⟩,⟨(R u69 Z1901 69),Z6899,(R u69 Z1901 69),(R u69 Z1901 69)⟩,(R u113 (R u89 Z2939 89) 113),Z4736⟩,⟨⟨(R u21 Z1101 21),(R Z6012 u118 118),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z7163 u118 118),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3155,Z5030⟩⟩,⟨⟨⟨(R u69 Z277 69),Z5256,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u89 Z1402 89),Z6374,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u48 Z2407 48),(R Z7534 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3462⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5502,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1636 32),Z6713,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u50 Z2746 50),(R Z7810 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3762⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5785,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1978,Z6968,Z1978,Z1978⟩,(R Z2993 u114 114),Z4778⟩,⟨⟨Z1167,Z6072,Z1167,Z1167⟩,⟨Z2229,(R Z7315 u118 118),Z2229,Z2229⟩,Z3222,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5133,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1221 32),(R Z6150 u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2295,Z7392,Z2295,Z2295⟩,Z3320⟩,⟨⟨(R u69 Z342 69),Z5290,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R u21 Z1486 21),Z6448,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2474 112),Z7561,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3572⟩,⟨⟨(R Z640 u5 5),Z5565,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6797,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z2818,Z7852,Z2818,Z2818⟩,Z3856⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5852,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u48 Z2044 48),Z7075,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3047,Z4848⟩⟩,⟨⟨⟨Z159,Z5178,Z159,Z159⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z6282,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2340,Z7454,Z2340,Z2340⟩,Z3352⟩,⟨⟨Z404,Z5389,Z404,Z404⟩,⟨(R u32 Z1535 32),Z6616,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7626 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3652⟩,⟨⟨(R u74 Z714 74),Z5649,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u98 Z1848 98),Z6853,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2865 u52 52),Z3875⟩,⟨⟨Z1027,Z5956,Z1027,Z1027⟩,⟨(R Z2105 u33 33),Z7103,(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3121,Z4926⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z5221,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨Z1370,Z6336,Z1370,Z1370⟩,⟨(R u112 Z2377 112),Z7486,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3436⟩,⟨⟨Z517,Z5473,Z517,Z517⟩,⟨(R u32 Z1582 32),(R Z6680 u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u116 Z2673 116),(R Z7789 u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3708⟩,⟨⟨Z767,Z5727,Z767,Z767⟩,⟨(R u69 Z1912 69),Z6939,(R u69 Z1912 69),(R u69 Z1912 69)⟩,Z2959,Z4751⟩,⟨⟨Z1133,Z6030,Z1133,Z1133⟩,⟨(R u98 (R u74 Z2171 74) 98),Z7167,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,Z3163,Z5057⟩⟩,⟨⟨⟨Z287,Z5260,Z287,Z287⟩,⟨(R u32 Z1419 32),Z6386,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2411 48),Z7538,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3501⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5526,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1645 96),Z6727,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2750,Z7816,Z2750,Z2750⟩,Z3813⟩,⟨⟨Z894,Z5807,Z894,Z894⟩,⟨Z1996,(R Z7004 u118 118),Z1996,Z1996⟩,(R Z2998 u114 114),Z4783⟩,⟨⟨Z1192,Z6092,Z1192,Z1192⟩,⟨Z2238,Z7329,Z2238,Z2238⟩,Z3235,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5140,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1238 96),Z6158,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2308,Z7403,Z2308,Z2308⟩,Z3324⟩,⟨⟨Z357,Z5303,Z357,Z357⟩,⟨(R u89 Z1504 89),(R Z6584 u118 118),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2480 112),Z7565,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3615⟩,⟨⟨(R u69 Z653 69),Z5579,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6802,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2827,Z3861⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5862,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u48 Z2050 48),Z7082,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3055,Z4870⟩⟩,⟨⟨⟨Z165,Z5186,Z165,Z165⟩,⟨(R u89 (R u74 Z1336 74) 89),Z6294,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2345,Z7460,Z2345,Z2345⟩,Z3385⟩,⟨⟨(R u1 Z424 1),Z5422,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1549 96),Z6624,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7769,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3665⟩,⟨⟨Z736,Z5679,Z736,Z736⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6865,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,(R u113 Z2924 113),Z3879⟩,⟨⟨(R u116 Z1034 116),Z5972,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2110,Z7141,Z2110,Z2110⟩,Z3134,Z4933⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),Z5230,(R (R u69 Z244 69) u85 85),(R (R u69 Z244 69) u85 85)⟩,⟨(R u89 Z1388 89),Z6346,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2387 112),Z7494,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3446⟩,⟨⟨Z530,Z5483,Z530,Z530⟩,⟨(R u96 Z1602 96),Z6690,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7793,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3719⟩,⟨⟨Z774,Z5738,Z774,Z774⟩,⟨Z1927,Z6952,Z1927,Z1927⟩,(R u50 Z2964 50),Z4760⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z6044,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2189,Z7293,Z2189,Z2189⟩,Z3177,Z5061⟩⟩,⟨⟨⟨Z300,Z5264,Z300,Z300⟩,⟨(R u32 Z1430 32),Z6400,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2432 112),Z7543,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3510⟩,⟨⟨(R Z591 u10 10),Z5533,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1650 96),Z6739,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2758 u53 53),(R Z7826 u118 118),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3824⟩,⟨⟨(R Z904 u17 17),Z5815,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z2010,Z7013,Z2010,Z2010⟩,Z3009,Z4804⟩,⟨⟨(R Z1196 u85 85),Z6110,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2248 48),Z7366,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3261,Z5094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5106,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z1203 32),Z6120,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2260 48),(R Z7378 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z320,Z5277,Z320,Z320⟩,⟨(R u96 Z1446 96),(R Z6432 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2458 48),Z7549,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3522⟩,⟨⟨Z622,Z5541,Z622,Z622⟩,⟨(R u96 Z1656 96),Z6745,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2807,Z7831,Z2807,Z2807⟩,Z3829⟩,⟨⟨Z936,Z5831,Z936,Z936⟩,⟨Z2025,Z7032,Z2025,Z2025⟩,Z3032,Z4812⟩⟩,⟨⟨⟨Z146,Z5145,Z146,Z146⟩,⟨(R u96 Z1247 96),Z6168,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2314,Z7409,Z2314,Z2314⟩,Z3331⟩,⟨⟨Z377,Z5308,Z377,Z377⟩,⟨(R u32 Z1521 32),Z6596,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2485 112),(R Z7607 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3620⟩,⟨⟨Z679,Z5584,Z679,Z679⟩,⟨(R (R Z1813 u67 67) u97 97),Z6811,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2833,Z3868⟩,⟨⟨(R Z1015 u52 52),Z5871,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u112 Z2071 112),Z7091,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u116 Z3080 116),Z4900⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5208,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z6316,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u48 Z2351 48),Z7471,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3395⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5430,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1573 32),Z6640,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2615 113),(R Z7777 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3677⟩,⟨⟨Z741,Z5707,Z741,Z741⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6894,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u113 (R u89 Z2934 89) 113),Z3885⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5994,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2136,(R Z7153 u118 118),Z2136,Z2136⟩,Z3152,Z5001⟩⟩,⟨⟨⟨Z267,Z5242,Z267,Z267⟩,⟨(R u89 Z1398 89),Z6368,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2403 48),Z7500,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3455⟩,⟨⟨Z545,Z5497,Z545,Z545⟩,⟨(R u32 Z1627 32),Z6708,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2724 113),Z7800,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3759⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5748,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1957 98),Z6958,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2985,Z4773⟩,⟨⟨(R u21 Z1160 21),Z6066,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2209,Z7311,Z2209,Z2209⟩,(R Z3208 u118 118),Z5066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5114,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1216 32),Z6140,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2280 112),(R Z7389 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u69 Z329 69),Z5287,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨Z1466,Z6442,Z1466,Z1466⟩,⟨(R u48 Z2471 48),(R Z7558 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3536⟩,⟨⟨Z634,Z5562,Z634,Z634⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6775,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7846 u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3852⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5836,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z2029,(R Z7063 u118 118),Z2029,Z2029⟩,Z3042,Z4818⟩⟩,⟨⟨⟨Z155,Z5157,Z155,Z155⟩,⟨(R u89 (R Z1302 u81 81) 89),Z6268,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2327,Z7420,Z2327,Z2327⟩,Z3339⟩,⟨⟨Z400,Z5332,Z400,Z400⟩,⟨(R u32 Z1532 32),Z6604,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2515 113),Z7615,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3647⟩,⟨⟨Z695,Z5603,Z695,Z695⟩,⟨Z1818,Z6816,Z1818,Z1818⟩,Z2838,Z3872⟩,⟨⟨(R u116 Z1022 116),(R Z5934 u118 118),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2084,Z7098,Z2084,Z2084⟩,Z3108,Z4910⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5217,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1348,(R Z6330 u118 118),Z1348,Z1348⟩,⟨(R u48 Z2362 48),(R Z7482 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3427⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5459,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1578 32),Z6648,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u116 Z2662 116),Z7781,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3703⟩,⟨⟨Z747,Z5723,Z747,Z747⟩,⟨Z1905,Z6918,Z1905,Z1905⟩,Z2946,Z4739⟩,⟨⟨(R u21 Z1102 21),Z6014,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u98 Z2164 98),(R Z7164 u118 118),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3156,Z5042⟩⟩,⟨⟨⟨(R u69 Z281 69),Z5257,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨Z1403,Z6376,Z1403,Z1403⟩,⟨(R u48 Z2408 48),Z7535,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3465⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5505,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1642 32),Z6715,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u50 Z2747 50),(R Z7811 u118 118),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3763⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5791,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1989,Z6969,Z1989,Z1989⟩,(R Z2994 u114 114),Z4779⟩,⟨⟨Z1173,Z6074,Z1173,Z1173⟩,⟨Z2230,Z7316,Z2230,Z2230⟩,Z3228,Z5070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5137,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1229 96),(R Z6152 u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2300,Z7393,Z2300,Z2300⟩,Z3321⟩,⟨⟨(R Z351 u67 67),Z5291,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1489 u25 25),Z6570,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2475 112),Z7562,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3591⟩,⟨⟨(R Z643 u5 5),Z5574,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1765,Z6798,Z1765,Z1765⟩,Z2821,Z3858⟩,⟨⟨(R Z984 u81 81),Z5858,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u48 Z2045 48),(R Z7077 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3049,Z4850⟩⟩,⟨⟨⟨Z161,Z5183,Z161,Z161⟩,⟨Z1307,Z6284,Z1307,Z1307⟩,⟨Z2342,(R Z7456 u118 118),Z2342,Z2342⟩,Z3353⟩,⟨⟨Z405,Z5407,Z405,Z405⟩,⟨(R u96 Z1546 96),Z6618,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7627,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3656⟩,⟨⟨Z721,Z5652,Z721,Z721⟩,⟨(R u116 Z1854 116),(R Z6858 u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z2866 u52 52),Z3876⟩,⟨⟨(R u116 Z1028 116),Z5958,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z2107 u33 33) u57 57),Z7104,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R (R Z3130 u53 53) u57 57),Z4929⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5223,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1380,Z6338,Z1380,Z1380⟩,⟨(R u112 Z2378 112),Z7487,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3437⟩,⟨⟨Z518,Z5476,Z518,Z518⟩,⟨(R u96 Z1599 96),(R Z6684 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u116 Z2674 116),(R Z7790 u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3710⟩,⟨⟨Z770,Z5728,Z770,Z770⟩,⟨(R u69 Z1913 69),Z6946,(R u69 Z1913 69),(R u69 Z1913 69)⟩,(R u50 Z2960 50),Z4753⟩,⟨⟨Z1138,Z6032,Z1138,Z1138⟩,⟨(R u98 (R u74 Z2177 74) 98),Z7168,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,Z3167,Z5058⟩⟩,⟨⟨⟨Z289,Z5261,Z289,Z289⟩,⟨(R u32 Z1420 32),Z6388,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2428 112),Z7539,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3505⟩,⟨⟨Z565,Z5528,Z565,Z565⟩,⟨(R u96 Z1646 96),Z6728,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u50 Z2752 50),(R Z7823 u118 118),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3820⟩,⟨⟨(R u50 Z896 50),Z5809,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z2001,Z7006,Z2001,Z2001⟩,Z2999,Z4787⟩,⟨⟨Z1193,Z6094,Z1193,Z1193⟩,⟨Z2239,Z7362,Z2239,Z2239⟩,Z3248,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5141,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1241 96),Z6160,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2310,Z7404,Z2310,Z2310⟩,Z3325⟩,⟨⟨Z359,Z5304,Z359,Z359⟩,⟨(R u89 Z1505 89),Z6586,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2481 112),Z7566,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3616⟩,⟨⟨(R u69 Z658 69),Z5580,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6803,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z2828,Z3862⟩,⟨⟨Z989,Z5864,Z989,Z989⟩,⟨(R u112 Z2058 112),Z7086,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3056,Z4875⟩⟩,⟨⟨⟨Z184,Z5189,Z184,Z184⟩,⟨(R u89 Z1337 89),Z6296,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2346,(R Z7463 u118 118),Z2346,Z2346⟩,Z3388⟩,⟨⟨(R u74 Z497 74),Z5423,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1556 96),Z6628,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7771 u118 118),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3666⟩,⟨⟨Z737,Z5692,Z737,Z737⟩,⟨(R u116 Z1864 116),Z6866,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u113 Z2927 113),Z3880⟩,⟨⟨Z1036,Z5974,Z1036,Z1036⟩,⟨(R Z2130 u97 97),Z7142,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3139,Z4935⟩⟩,⟨⟨⟨Z247,Z5231,Z247,Z247⟩,⟨(R u89 Z1389 89),Z6348,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2388 112),(R Z7496 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3447⟩,⟨⟨Z531,Z5484,Z531,Z531⟩,⟨(R u96 Z1603 96),Z6692,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7794,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3724⟩,⟨⟨Z775,Z5743,Z775,Z775⟩,⟨Z1934,(R Z6954 u118 118),Z1934,Z1934⟩,Z2965,Z4762⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6046,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2191,(R Z7302 u118 118),Z2191,Z2191⟩,Z3181,Z5062⟩⟩,⟨⟨⟨Z305,Z5265,Z305,Z305⟩,⟨(R u32 Z1431 32),Z6416,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2433 112),Z7544,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3512⟩,⟨⟨(R u74 Z593 74),Z5534,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1651 96),Z6740,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2787,Z7827,Z2787,Z2787⟩,Z3825⟩,⟨⟨Z920,Z5816,Z920,Z920⟩,⟨Z2015,(R Z7017 u118 118),Z2015,Z2015⟩,Z3018,Z4805⟩,⟨⟨(R Z1197 u85 85),Z6112,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2249 48),Z7367,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3262,Z5096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z5107,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u32 Z1209 32),Z6134,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2261 48),Z7380,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z322 u5 5),Z5279,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1450 96),Z6434,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2461 48),Z7550,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3524⟩,⟨⟨Z628,Z5557,Z628,Z628⟩,⟨(R u96 Z1657 96),Z6765,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7832,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3830⟩,⟨⟨(R Z957 u17 17),Z5832,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z2026,Z7033,Z2026,Z2026⟩,Z3035,Z4814⟩⟩,⟨⟨⟨Z152,Z5146,Z152,Z152⟩,⟨(R u89 Z1281 89),Z6240,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2315,Z7410,Z2315,Z2315⟩,Z3333⟩,⟨⟨Z378,Z5309,Z378,Z378⟩,⟨(R u32 Z1522 32),Z6598,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2487 112),Z7609,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3642⟩,⟨⟨Z680,Z5585,Z680,Z680⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6813 u118 118),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2834,Z3869⟩,⟨⟨Z1017,Z5872,Z1017,Z1017⟩,⟨(R u112 Z2074 112),Z7092,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u116 Z3092 116),Z4903⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5211,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u89 Z1342 89),Z6318,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2352 48),Z7472,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3397⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5453,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1574 32),Z6642,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2616 113),Z7778,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3688⟩,⟨⟨Z742,Z5712,Z742,Z742⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6896 u118 118),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u113 Z2936 113),Z3886⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5998,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z2158 u10 10) u34 34),Z7154,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,Z3153,Z5007⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5247,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u89 Z1400 89),Z6370,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2404 48),Z7531,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3456⟩,⟨⟨Z548,Z5499,Z548,Z548⟩,⟨(R u32 Z1628 32),Z6710,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7808 u118 118),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3760⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5749,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1974 u118 118),(R Z6966 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2988,Z4775⟩,⟨⟨(R u21 Z1161 21),Z6068,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2212,Z7312,Z2212,Z2212⟩,(R Z3210 u118 118),Z5067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5122,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1218 32),Z6142,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2281 112),(R Z7390 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u69 Z340 69),Z5288,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u21 Z1475 21),Z6444,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2472 112),(R Z7559 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3564⟩,⟨⟨Z637,Z5563,Z637,Z637⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6779,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨Z2815,(R Z7847 u118 118),Z2815,Z2815⟩,Z3854⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5837,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u48 Z2038 48),Z7066,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3043,Z4822⟩⟩,⟨⟨⟨Z157,Z5167,Z157,Z157⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),(R Z6274 u118 118),(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2333,Z7421,Z2333,Z2333⟩,Z3341⟩,⟨⟨Z401,Z5362,Z401,Z401⟩,⟨(R u32 Z1533 32),(R Z6612 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7624 u118 118),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3649⟩,⟨⟨(R Z697 u10 10),Z5624,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1844 u34 34) u52 52),Z6817,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,Z2839,Z3873⟩,⟨⟨(R u116 Z1024 116),Z5951,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2096,Z7099,Z2096,Z2096⟩,Z3109,Z4912⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z5218,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R u74 Z1353 74),(R Z6332 u118 118),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2364 48),Z7483,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3433⟩,⟨⟨Z512,Z5462,Z512,Z512⟩,⟨(R u32 Z1580 32),Z6652,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u116 Z2671 116),(R Z7787 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3704⟩,⟨⟨Z748,Z5724,Z748,Z748⟩,⟨(R u69 Z1906 69),Z6929,(R u69 Z1906 69),(R u69 Z1906 69)⟩,(R u50 Z2957 50),Z4742⟩,⟨⟨(R u21 Z1105 21),Z6020,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u98 Z2167 98),(R Z7165 u118 118),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3157,Z5053⟩⟩,⟨⟨⟨(R u69 Z282 69),Z5258,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨Z1406,(R Z6384 u118 118),Z1406,Z1406⟩,⟨(R u48 Z2409 48),Z7536,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3495⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5508,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1643 96),Z6724,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2748,Z7812,Z2748,Z2748⟩,Z3764⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5792,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1990,Z7001,Z1990,Z1990⟩,(R Z2996 u114 114),Z4780⟩,⟨⟨Z1180,(R Z6084 u118 118),Z1180,Z1180⟩,⟨Z2236,Z7318,Z2236,Z2236⟩,Z3233,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5138,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1232 96),Z6154,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2305,Z7398,Z2305,Z2305⟩,Z3322⟩,⟨⟨Z354,Z5293,Z354,Z354⟩,⟨(R u89 Z1498 89),Z6572,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2476 112),Z7563,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3613⟩,⟨⟨(R Z644 u5 5),Z5576,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1770,Z6799,Z1770,Z1770⟩,Z2822,Z3859⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5859,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u48 Z2047 48),Z7078,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3051,Z4854⟩⟩,⟨⟨⟨Z163,Z5184,Z163,Z163⟩,⟨(R Z1333 u10 10),Z6288,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2343,Z7457,Z2343,Z2343⟩,Z3372⟩,⟨⟨(R u1 Z417 1),Z5414,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u96 Z1547 96),Z6620,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7630,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3661⟩,⟨⟨Z724,Z5658,Z724,Z724⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6860,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R Z2890 u118 118),Z3877⟩,⟨⟨(R u116 Z1030 116),Z5966,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2108 u33 33) u57 57),Z7138,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,(R (R Z3131 u53 53) u57 57),Z4931⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z5224,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R Z1381 u25 25),Z6340,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2385 112),Z7492,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3439⟩,⟨⟨Z519,Z5477,Z519,Z519⟩,⟨(R u96 Z1600 96),(R Z6686 u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7791,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3712⟩,⟨⟨Z771,Z5731,Z771,Z771⟩,⟨(R u69 Z1917 69),Z6950,(R u69 Z1917 69),(R u69 Z1917 69)⟩,Z2962,Z4754⟩,⟨⟨(R Z1142 u85 85),Z6040,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z7170,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,Z3175,Z5059⟩⟩,⟨⟨⟨Z293,Z5262,Z293,Z293⟩,⟨(R u32 Z1425 32),Z6396,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2430 112),(R Z7541 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3506⟩,⟨⟨(R Z588 u10 10),Z5529,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1647 96),Z6729,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u50 Z2753 50),(R Z7824 u118 118),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3821⟩,⟨⟨(R u50 Z899 50),Z5810,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z2002,Z7008,Z2002,Z2002⟩,Z3005,Z4799⟩,⟨⟨Z1194,Z6098,Z1194,Z1194⟩,⟨Z2240,Z7363,Z2240,Z2240⟩,Z3257,Z5088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z5142,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1242 96),Z6162,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2311,(R Z7406 u118 118),Z2311,Z2311⟩,Z3326⟩,⟨⟨Z360,Z5305,Z360,Z360⟩,⟨(R u89 Z1511 89),Z6588,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2482 112),(R Z7600 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3617⟩,⟨⟨(R u69 Z664 69),Z5581,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R (R Z1789 u33 33) u51 51),Z6804,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z2830,Z3863⟩,⟨⟨Z992,Z5865,Z992,Z992⟩,⟨(R u112 Z2061 112),Z7087,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3075,Z4879⟩⟩,⟨⟨⟨Z185,Z5192,Z185,Z185⟩,⟨(R u89 Z1338 89),Z6298,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2347,Z7465,Z2347,Z2347⟩,Z3392⟩,⟨⟨(R u74 Z498 74),Z5426,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1558 96),(R Z6634 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2612 113),Z7772,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3668⟩,⟨⟨Z738,Z5697,Z738,Z738⟩,⟨Z1871,(R Z6875 u118 118),Z1871,Z1871⟩,(R u113 (R u89 Z2928 89) 113),Z3881⟩,⟨⟨(R u21 Z1044 21),Z5976,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7147 u118 118),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3140,Z4940⟩⟩,⟨⟨⟨Z261,Z5233,Z261,Z261⟩,⟨(R u89 Z1390 89),Z6350,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2389 112),Z7497,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3451⟩,⟨⟨Z536,Z5486,Z536,Z536⟩,⟨(R u96 Z1604 96),Z6696,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7795,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3733⟩,⟨⟨Z777,Z5744,Z777,Z777⟩,⟨(R Z1946 u34 34),Z6955,(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2978,Z4763⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z6048,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2203,Z7303,Z2203,Z2203⟩,Z3182,Z5063⟩⟩,⟨⟨⟨Z308,Z5266,Z308,Z308⟩,⟨(R u32 Z1432 32),Z6418,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2434 112),Z7545,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3514⟩,⟨⟨Z616,Z5537,Z616,Z616⟩,⟨(R u96 Z1653 96),Z6741,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2795,Z7828,Z2795,Z2795⟩,Z3826⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5823,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z2016,Z7019,Z2016,Z2016⟩,(R (R Z3023 u51 51) u57 57),Z4807⟩,⟨⟨(R Z1198 u85 85),Z6114,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2254 48),Z7368,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3264,Z5097⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23634 ok23634)
