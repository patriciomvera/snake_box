import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s39501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 16375709708) (lf 57349)) (node (lf 127005338443943) (lf 6346382606463792283672) (lf 127005338443943) (lf 127005338443943)) (node (lf 17114325151) (lf 8855364989270316662824) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 891801246435426318) (lf 14967070927) (lf 14967070927))) (node (node (lf 94568470151309) (lf 3539277) (lf 93468420816916) (lf 94568470151309)) (node (lf 91277957943850287122169870) (lf 7527082313574408159256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053962173398212802) (lf 7822338320538517733428) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224444023324234301610) (lf 17248337958) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004497941) (lf 927848735286345744) (lf 115460130095146) (lf 29139004497941)) (node (lf 1387141674337476628) (lf 7600770212876601507868) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1522263958689046546) (lf 9150548933142830039098) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1135043461982863540) (lf 17248698450) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14698143901) (lf 981897981551394894) (lf 14698143901) (lf 14698143901)) (node (lf 1531963) (lf 7379481342685233922078) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 9372081016405773746266) (lf 8120901717) (lf 8120901717)) (node (lf 9445872510601273245884) (lf 5534653800828964536328) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1543626759) (lf 3260711) (lf 9076464695083194810382) (lf 1543626759)) (node (lf 828759099802173576) (lf 6346391613663047041048) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1515697) (lf 7379508373079091216430) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 1157507577538592788) (lf 1827033) (lf 1827033))) (node (node (lf 96217938927759) (lf 3375457) (lf 1098993767732101140) (lf 96217938927759)) (node (lf 131403384938639) (lf 9297978751853001097240) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062963875027697804) (lf 7822257256844736544822) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1648386740367253582) (lf 1125991177113255974) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 117110136316053) (lf 1144021517937393688) (lf 115462009143366) (lf 117110136316053)) (node (lf 65424767508503) (lf 7600842270470639566876) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771155) (lf 8855401035659521736776) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805995245751) (lf 16778272890) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164998020239958036) (lf 6862873421732043227152) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16845889723) (lf 7896107270340352737310) (lf 16845889723) (lf 16845889723)) (node (lf 12765696389844770185298) (lf 801729253485199368) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445881521099733975230) (lf 82472499068936) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 79791760605869319544422404) (lf 3227955) (lf 97866064740366) (lf 79791760605869319544422404)) (node (lf 128655344124075) (lf 6420223625954293252120) (lf 128655344124075) (lf 128655344124075)) (node (lf 127007486189767) (lf 7896107279136445759534) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892547) (lf 1157560354097512468) (lf 1892547) (lf 1892547))) (node (node (lf 82209907356971112272592904) (lf 3342711) (lf 135249997512726) (lf 82209907356971112272592904)) (node (lf 11879702697) (lf 9298059816646293913624) (lf 11879702697) (lf 11879702697)) (node (lf 113813078204559) (lf 9371900852629469298742) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 1157555957527330858) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84023517546408279781031942) (lf 918841536971112478) (lf 137453047332946) (lf 84023517546408279781031942)) (node (lf 135802505322675) (lf 7379535384781250838556) (lf 135802505322675) (lf 135802505322675)) (node (lf 65427317907539) (lf 9372026965513663807564) (lf 65427317907539) (lf 65427317907539)) (node (lf 2056315) (lf 945866977925742625) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613844549646) (lf 7526983229984559317008) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8389107741) (lf 9371729708147047514152) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 1157506477490077708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 135249057988616) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 3547567) (lf 7453376396575170412558) (lf 1155085)) (node (lf 130304007577741) (lf 7600833261072361553944) (lf 130304007577741) (lf 130304007577741)) (node (lf 114362699792520) (lf 9298140893534214635566) (lf 114362699792520) (lf 114362699792520)) (node (lf 991273) (lf 1157540563022135318) (lf 991273) (lf 991273))) (node (node (lf 5570207763) (lf 3506557) (lf 16375922726) (lf 5570207763)) (node (lf 100617462112403) (lf 9298113859841822457880) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436448841) (lf 8855337977568157040698) (lf 5436448841) (lf 5436448841)) (node (lf 16846348531) (lf 141303083319346) (lf 16846348531) (lf 16846348531))) (node (node (lf 1253401) (lf 963877534855512118) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 8043744272225569259548) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164759) (lf 9371909876321398472788) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372081034554964132026) (lf 1108000967859552338) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1319071) (lf 9371756716550672252944) (lf 1319071) (lf 1319071)) (node (lf 8523341883) (lf 7379535391378320605224) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 1107974028415385612) (lf 16980353237) (lf 16980353237)) (node (lf 3326217) (lf 7748299120674179547148) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155655) (lf 3375389) (lf 7748542315054057996300) (lf 155655)) (node (lf 1035927981531660455) (lf 6862891440528599253016) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 499769) (lf 9150566937645734903848) (lf 499769) (lf 499769)) (node (lf 17114587351) (lf 945844441963970574) (lf 17114587351) (lf 17114587351))) (node (node (lf 918828892453732493) (lf 3277139) (lf 7748434233061047418900) (lf 918828892453732493)) (node (lf 131403519221931) (lf 8043591147639215128600) (lf 131403519221931) (lf 131403519221931)) (node (lf 1495245659191222346) (lf 9371864822732938641460) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 132507057627309) (lf 909818394999078950) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801155093) (lf 878287699444989976) (lf 135251339690026) (lf 46732801155093)) (node (lf 16443154611) (lf 9150296715071022415900) (lf 16443154611) (lf 16443154611)) (node (lf 118211795902611) (lf 9150566947541339553850) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 2105580) (lf 2023543) (lf 2023543))) (node (node (lf 12550660243) (lf 981901280086278228) (lf 12550660243) (lf 12550660243)) (node (lf 67623924949035) (lf 8043564129339985739806) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384969) (lf 9372081032898448162936) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634747966) (lf 9076428662987640897544) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4764917767) (lf 3244331) (lf 7748308128972945932302) (lf 4764917767)) (node (lf 10994520702001000833034) (lf 6862900447727854010392) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 2105521) (lf 9150404811357684154414) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 9932382228) (lf 1810649) (lf 1810649))) (node (node (lf 95668115996815) (lf 3490145) (lf 7748380190965030502422) (lf 95668115996815)) (node (lf 8781442908838841073806) (lf 7822257240352062128152) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523139655) (lf 9150422830154240180278) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192090831) (lf 11408850977) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954862087250813074) (lf 878304192388087836) (lf 135253218738246) (lf 954862087250813074)) (node (lf 65424633258023) (lf 7527082315773431414812) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771093) (lf 9150566955237920948296) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372063017957968232630) (lf 1157536168196784198) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12684861589) (lf 9371630615761105649680) (lf 12684861589) (lf 12684861589)) (node (lf 16845856939) (lf 7896125284738862252062) (lf 16845856939) (lf 16845856939)) (node (lf 138003542139083) (lf 17248092168) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056895) (lf 91268592222216) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110512261243017) (lf 3391797) (lf 1062947378124177422) (lf 110512261243017)) (node (lf 1351112876580225036) (lf 7379454317788934766616) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1035941177416278210) (lf 9371846805035894243374) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 133056612319426) (lf 1157518572789252118) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 97316511015053) (lf 3506553) (lf 7748542320551616135190) (lf 97316511015053)) (node (lf 11879686289) (lf 7896125281440327368728) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491847) (lf 9298122883533751631926) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974385) (lf 1125993376136511530) (lf 1974385) (lf 1974385))) (node (node (lf 100615985504407) (lf 981891931754414110) (lf 16779149434) (lf 100615985504407)) (node (lf 105015642742935) (lf 9150485866255372320796) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003799) (lf 8855401038958056620110) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243499579) (lf 1071967772794011722) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14966579351) (lf 9297870661063897497616) (lf 14966579351) (lf 14966579351)) (node (lf 16980091067) (lf 7822230227550390878248) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 801729253753634828) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 8781596009781667708936) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42332338626565) (lf 3260743) (lf 9224281842053018107918) (lf 42332338626565)) (node (lf 130304812884109) (lf 6862972505321892069400) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 9372026949020989390894) (lf 1663051) (lf 1663051)) (node (lf 7583899689) (lf 141303619960854) (lf 7583899689) (lf 7583899689))) (node (node (lf 10134659219) (lf 3408255) (lf 7748524314949199642662) (lf 10134659219)) (node (lf 133603213598867) (lf 9298122867041077215256) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027448525) (lf 7822338323837052616762) (lf 14027448525) (lf 14027448525)) (node (lf 16846315699) (lf 1107983375673507890) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252200188107210760) (lf 918844288233209928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639529) (lf 9372080982320913285148) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 9372081013107238862932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711438235534573660) (lf 17248977132) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 12148121769) (lf 7822320286348798918672) (lf 12148121769) (lf 12148121769)) (node (lf 4228243487) (lf 8855274917277769089064) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 725162012908371982) (lf 16980353181) (lf 16980353181)) (node (lf 3293455) (lf 6272640659568023879692) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1589394) (lf 3490077) (lf 1098993767195230220) (lf 1589394)) (node (lf 1384489) (lf 7822122132363240767512) (lf 1384489) (lf 1384489)) (node (lf 1564857) (lf 9372026945722454507560) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 1071945231530573838) (lf 17114587295) (lf 17114587295))) (node (node (lf 43432789811215) (lf 3424597) (lf 15838904340) (lf 43432789811215)) (node (lf 105015105904807) (lf 6863008534118911098904) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724082829) (lf 9371900851529957670964) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218401956012) (lf 129753513467942) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 83417800140907063963435012) (lf 878297595049787416) (lf 111062620389426) (lf 83417800140907063963435012)) (node (lf 134702591025301) (lf 7379454319987958022172) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929206032956583854226) (lf 9298276008120105762874) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69826975031351) (lf 1999009) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 102265185861778) (lf 1144031966183538774) (lf 102265185861778) (lf 102265185861778)) (node (lf 138001394393267) (lf 7600869293167915466782) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885013) (lf 725156514947497992) (lf 16711885013) (lf 16711885013)) (node (lf 140204578889967) (lf 7453124191697502322696) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 22541129293829) (lf 3375405) (lf 6567806580245934718990) (lf 22541129293829)) (node (lf 1342104577880973322) (lf 7822131139562495524888) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1663171) (lf 8043618181331607306286) (lf 1663171) (lf 1663171)) (node (lf 1777873) (lf 891801246838079508) (lf 1777873) (lf 1777873))) (node (node (lf 113261375897743) (lf 3260783) (lf 97866601611286) (lf 113261375897743)) (node (lf 3288719405) (lf 9371783742546483036184) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556239) (lf 8043681236124437119030) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735727) (lf 891806195512819754) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 30238247673875) (lf 981891931620196380) (lf 130855440597066) (lf 30238247673875)) (node (lf 93696104730989123407855638) (lf 9371756723147742019612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 9372062992111659581512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 1071965570347876385) (lf 2039929) (lf 2039929))) (node (node (lf 14832607389) (lf 6715317483540607893520) (lf 14832607389) (lf 14832607389)) (node (lf 4094124077) (lf 9298113863140357341214) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356819) (lf 141303082975240) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105599) (lf 97865662087176) (lf 2105599) (lf 2105599)))) (node (node (node (lf 109962438312073) (lf 3391803) (lf 108861181181966) (lf 109962438312073)) (node (lf 12684992683) (lf 7895963151853741735960) (lf 12684992683) (lf 12684992683)) (node (lf 5436416071) (lf 8855364992568851546158) (lf 5436416071) (lf 5436416071)) (node (lf 16577781959) (lf 10805755926) (lf 16577781959) (lf 16577781959))) (node (node (lf 97316510998665) (lf 3277179) (lf 7453250308979743342630) (lf 97316510998665)) (node (lf 16174686353) (lf 7822347312344609701912) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297862) (lf 9150666024534118629430) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731837136) (lf 11946434610) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 118208171532435) (lf 878301994572759086) (lf 16510779510) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 8043699236229295472668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 8855419053356566134862) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204713140467) (lf 1157560357721391178) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 105014031999119) (lf 6715398548333900709904) (lf 105014031999119) (lf 105014031999119)) (node (lf 12684992669) (lf 9371756729744811786280) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 17248124940) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 6272532573176966791180) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143932933) (lf 3244363) (lf 9224480000436622770190) (lf 42333143932933)) (node (lf 26941189349391) (lf 7822203197156533583896) (lf 26941189349391) (lf 26941189349391)) (node (lf 1486237360156401674) (lf 7822239241346715402292) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 15906726091) (lf 1157562553255018518) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237139) (lf 878285499884830736) (lf 8781559997477323096102) (lf 1237139)) (node (lf 1089973376486105234) (lf 9372026936926361485336) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14027432137) (lf 8855364999165921312826) (lf 14027432137) (lf 14027432137)) (node (lf 136905641320661) (lf 13288128545) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 119307280507017) (lf 1135017070347386952) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639129) (lf 7379454321087469649950) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061472918) (lf 9372026971011221946454) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245805) (lf 141303620681838) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1474728) (lf 9371864802941729341456) (lf 1474728) (lf 1474728)) (node (lf 12819325103) (lf 7600959370658021179432) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 765700456868823054) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 7453250294686092181516) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1006706695) (lf 3490079) (lf 6567707501054132387854) (lf 1006706695)) (node (lf 11342766217) (lf 9150287705672744402968) (lf 11342766217) (lf 11342766217)) (node (lf 1548473) (lf 7379535393577343860780) (lf 1548473) (lf 1548473)) (node (lf 1056861) (lf 1107974028549603342) (lf 1056861) (lf 1056861))) (node (node (lf 43433863667727) (lf 3539287) (lf 137448886583316) (lf 43433863667727)) (node (lf 131404458746027) (lf 7822239225953552613400) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306155323533) (lf 9371927873127721943092) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574799) (lf 141303620091942) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108257235091) (lf 918841536568459288) (lf 16376021042) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 7379472334386467536924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995624981) (lf 9150512912042392404040) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204444672243) (lf 16510099574) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 119859250970770) (lf 5756068777307456864272) (lf 119859250970770) (lf 119859250970770)) (node (lf 12819325107) (lf 7379535385880762466334) (lf 12819325107) (lf 12819325107)) (node (lf 16711884953) (lf 725162012505718792) (lf 16711884953) (lf 16711884953)) (node (lf 140204578693311) (lf 9224011622776840503304) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 40133852274697) (lf 3506477) (lf 7748398200965493506062) (lf 40133852274697)) (node (lf 102266259734699) (lf 9150296712871999160344) (lf 102266259734699) (lf 102266259734699)) (node (lf 1468216364308684806) (lf 9371783754641110941742) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1712289) (lf 1157540562887917588) (lf 1712289) (lf 1712289))) (node (node (lf 26939175854089) (lf 3211639) (lf 115458787917846) (lf 26939175854089)) (node (lf 7583703085) (lf 7896107267041817853976) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 7896134305132256542774) (lf 114912858300559) (lf 114912858300559)) (node (lf 131407143362735) (lf 945849391041364010) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 47832447049751) (lf 878296495940796446) (lf 15839412306) (lf 47832447049751)) (node (lf 135802102669479) (lf 7822239228152575868956) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 9371900864724097204300) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 1107994370789785670) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52228882882575) (lf 6346391609265000529936) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094074909) (lf 7600842277067709333544) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 1157562552315494408) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162371) (lf 115457848393736) (lf 3162371) (lf 3162371)))) (node (node (node (lf 5033271307) (lf 3408193) (lf 130851414065166) (lf 5033271307)) (node (lf 130304812884139) (lf 9297915701458217795608) (lf 130304812884139) (lf 130304812884139)) (node (lf 5973286921) (lf 8855401021365870575662) (lf 5973286921) (lf 5973286921)) (node (lf 991345) (lf 909809593067249686) (lf 991345) (lf 991345))) (node (node (lf 7674638256168252833928) (lf 3391869) (lf 111061815083046) (lf 7674638256168252833928)) (node (lf 1378131176279400466) (lf 9298086838244058185752) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 8781650092566125265038) (lf 9372062982216054931510) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 909824992068845618) (lf 16577896691) (lf 16577896691))) (node (node (lf 963857191877664914) (lf 963877534318641198) (lf 9224317901636362715206) (lf 963857191877664914)) (node (lf 9076653869361651826838) (lf 7896161312436369653788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 9372026966613175435342) (lf 135804250415255) (lf 135804250415255)) (node (lf 138004481663163) (lf 141303083581522) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 270367) (lf 7895990169053459496976) (lf 270367) (lf 270367)) (node (lf 1564735) (lf 7896026211044618059816) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1157540562351046668) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 7748272099076415275020) (lf 3383707) (lf 3383707)))) (node (node (node (lf 95118293082253) (lf 3375437) (lf 7748308132271480815636) (lf 95118293082253)) (node (lf 61026049810471) (lf 9297942723055982067736) (lf 61026049810471) (lf 61026049810471)) (node (lf 129207314800843) (lf 7896107282434980642868) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 1157522971909570598) (lf 16040943787) (lf 16040943787))) (node (node (lf 1728659) (lf 878297594512916496) (lf 7748434245155675324458) (lf 1728659)) (node (lf 33538661834773) (lf 6346391615862070296604) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027399313) (lf 9298113878533520130106) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028053) (lf 17248632906) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7969822190145161576584) (lf 981896882039767116) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622837) (lf 7822194193255813709854) (lf 16711622837) (lf 16711622837)) (node (lf 5973401673) (lf 9298239996915272777818) (lf 5973401673) (lf 5973401673)) (node (lf 139104664527037) (lf 1157562559160598638) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1324083581899038726) (lf 8043744265628499492880) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 12819292319) (lf 9298059825442386935848) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 9529729038) (lf 6376054815) (lf 6376054815)) (node (lf 3227927) (lf 111060070252556) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 90117) (lf 3424537) (lf 135249326424076) (lf 90117)) (node (lf 127005875314855) (lf 6420169582758764707864) (lf 127005875314855) (lf 127005875314855)) (node (lf 9371806279240076607646) (lf 9150512894450206359592) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587355) (lf 1157533965415399438) (lf 17114587355) (lf 17114587355))) (node (node (lf 112160656195725) (lf 3539279) (lf 7748398204264028389396) (lf 112160656195725)) (node (lf 91277957943850287122137102) (lf 7600869289869380583448) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 7896125296833490157620) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 891803990382395425) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46731190542357) (lf 963877532305375248) (lf 15839084586) (lf 46731190542357)) (node (lf 12416622771) (lf 7895918118056491204636) (lf 12416622771) (lf 12416622771)) (node (lf 1522266157712302098) (lf 9298122885732774887482) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1117027414004367540) (lf 1933345) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 12550643859) (lf 1135020368882270286) (lf 12550643859) (lf 12550643859)) (node (lf 67624059232307) (lf 7600842271570151194654) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385241) (lf 9298276037806919712880) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 6567671468958578475016) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 6567716508253387145230) (lf 2617368583)) (node (lf 1400875) (lf 6420178589958019465240) (lf 1400875) (lf 1400875)) (node (lf 1515681) (lf 6863008546213539004462) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 747686058761961492) (lf 1827025) (lf 1827025))) (node (node (lf 113810124972175) (lf 3408225) (lf 1126029659147812884) (lf 113810124972175)) (node (lf 131404458745999) (lf 9371765728147973521432) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472097464460) (lf 7896044233139708969014) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1648386740367253550) (lf 1157562554328760358) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 117110136348821) (lf 878288799225069596) (lf 15839313990) (lf 117110136348821)) (node (lf 34638307680295) (lf 6715425576528734748700) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307530389) (lf 9150548940839411433544) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310192311) (lf 17249026170) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020239958028) (lf 7526956208386795044880) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12550824107) (lf 8043681222930297585694) (lf 12550824107) (lf 12550824107)) (node (lf 12765696389844770185290) (lf 9127075848) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 9445881521099197104318) (lf 7305586267904576503816) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 92919001391241) (lf 3277107) (lf 7305712371992677990414) (lf 92919001391241)) (node (lf 1417261) (lf 6641584554839210524696) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 8043681231726390607918) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 747686058896179222) (lf 1990891) (lf 1990891))) (node (node (lf 82209907429036952849072140) (lf 3408249) (lf 137449020801046) (lf 82209907429036952849072140)) (node (lf 11879702673) (lf 9371846792941266337816) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491851) (lf 8043744286519220420662) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762365821102) (lf 141303620124714) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 87421443301523) (lf 927848736225869854) (lf 15973843054) (lf 87421443301523)) (node (lf 100617327796375) (lf 7822257242551085383708) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641470487) (lf 9372062994310682837068) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827377979483) (lf 945866983227408458) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86441664369572614550765582) (lf 7822131135164449013776) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685107381) (lf 6715425583125804515368) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 725162012774154252) (lf 6241869909) (lf 6241869909)) (node (lf 3260675) (lf 137448081276936) (lf 3260675) (lf 3260675)))) (node (node (node (lf 15944059559947) (lf 3162439) (lf 7748524301755060109326) (lf 15944059559947)) (node (lf 12684992653) (lf 7895981166252251250712) (lf 12684992653) (lf 12684992653)) (node (lf 118760746303624) (lf 9371927869829187059758) (lf 118760746303624) (lf 118760746303624)) (node (lf 598057) (lf 141303083089942) (lf 598057) (lf 598057))) (node (node (lf 3422740499) (lf 3539325) (lf 135251071254566) (lf 3422740499)) (node (lf 133602945179827) (lf 9371900836136794882072) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448785) (lf 9150485882748046737466) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 1071954578654478386) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 900827140340645946) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639543) (lf 9298122869240100470812) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 9298140914424935563348) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298289549712696230074) (lf 1157560358258262098) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319069) (lf 7527091316375616405520) (lf 1319069) (lf 1319069)) (node (lf 4228309039) (lf 7822257249148155150376) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 1157560353560641548) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 9076464693983683182604) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3391773) (lf 1098989369148653580) (lf 155659)) (node (lf 126455515512999) (lf 7379400274593406222360) (lf 126455515512999) (lf 126455515512999)) (node (lf 499745) (lf 9298140890235679752232) (lf 499745) (lf 499745)) (node (lf 14967038111) (lf 1157540562485264398) (lf 14967038111) (lf 14967038111))) (node (node (lf 1171471) (lf 3293523) (lf 108861583835156) (lf 1171471)) (node (lf 97318524477583) (lf 9150395792063801491480) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249052440094493458444) (lf 7822347327737772490804) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139104127393965) (lf 1157536166049300518) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 29139004465157) (lf 878288798956634136) (lf 137450362978346) (lf 29139004465157)) (node (lf 134702322573461) (lf 6420223628153316507676) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929206034056162730178) (lf 9150666026733141884986) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69827109511255) (lf 15973228654) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14698143891) (lf 1135023667417153620) (lf 14698143891) (lf 14698143891)) (node (lf 11585104751533025091634) (lf 8855220868584682405918) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885015) (lf 91270270689318) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186634616894) (lf 5534662808028219293704) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4765048839) (lf 3260715) (lf 9076473702282449567758) (lf 4765048839)) (node (lf 1342104577880981547) (lf 7379409281792660979736) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 2105505) (lf 9371765740242601426990) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 10805739540) (lf 1810641) (lf 1810641))) (node (node (lf 113260302041231) (lf 3514795) (lf 9076545764274534137878) (lf 113260302041231)) (node (lf 8781505959783715651726) (lf 7896044216647034552344) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232104534087) (lf 9297996782744185028662) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203907735783) (lf 11409825834) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087519248530) (lf 900827138327379996) (lf 137452242026566) (lf 954862087519248530)) (node (lf 65424633258007) (lf 7822230220953321111580) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206549) (lf 9298239987019668127816) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150697582724241866934) (lf 945864784204152902) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14832345237) (lf 5829873768000938803216) (lf 14832345237) (lf 14832345237)) (node (lf 9224227824150620029098) (lf 9371864810638310735902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853195) (lf 891801246032773128) (lf 14832853195) (lf 14832853195)) (node (lf 1056893) (lf 7748380183268449107976) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92369178460297) (lf 3424565) (lf 8781451897892126474254) (lf 92369178460297)) (node (lf 1351112876781576204) (lf 7527028270378879615000) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1035945575462789314) (lf 9371864819434403758126) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 801729254424723478) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697059469) (lf 3187075) (lf 8781596017478249103382) (lf 114908697059469)) (node (lf 16174686381) (lf 8043699234030272217112) (lf 16174686381) (lf 16174686381)) (node (lf 122609439662223) (lf 8855419040162426601526) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192107217) (lf 1157562554597195818) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118208171548823) (lf 1144021518340046878) (lf 16376512622) (lf 118208171548823)) (node (lf 135802505322663) (lf 9298059818845317169180) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907479) (lf 9150548944137946316878) (lf 65427317907479) (lf 65427317907479)) (node (lf 1702429936701104186) (lf 1157555959674814538) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 12819095695) (lf 7895963147455695224848) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 7896017203845363302440) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 9395511308) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 1071986462813962248) (lf 3326211) (lf 3326211)))) (node (node (node (lf 24740957921293) (lf 3293511) (lf 8781596013080202592270) (lf 24740957921293)) (node (lf 8707709976289488486540) (lf 7379481339386699038744) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 50033081294923) (lf 9372062977818008420398) (lf 50033081294923) (lf 50033081294923)) (node (lf 8120770601) (lf 1107974029086474262) (lf 8120770601) (lf 8120770601))) (node (node (lf 1220755) (lf 3441023) (lf 1062958374851231782) (lf 1220755)) (node (lf 837769598330101906) (lf 9371909843336049639448) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027448521) (lf 9371864826031473524794) (lf 14027448521) (lf 14027448521)) (node (lf 16309182643) (lf 1157560356110778418) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054252200188107194376) (lf 927851487487967304) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639513) (lf 6641584558137745408030) (lf 8120639513) (lf 8120639513)) (node (lf 8191327264458147414166) (lf 9298140915524447191126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020102025499227422780) (lf 141303754883190) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12081004712) (lf 9298059812248247402512) (lf 12081004712) (lf 12081004712)) (node (lf 8523341871) (lf 9150422822457658785832) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1157507577135939598) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 91268860657676) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 872488965) (lf 3522845) (lf 9076743917160580661260) (lf 872488965)) (node (lf 2751782921) (lf 7895909108658213191704) (lf 2751782921) (lf 2751782921)) (node (lf 1564849) (lf 9372062974519473537064) (lf 1564849) (lf 1564849)) (node (lf 778333) (lf 1157555955648282638) (lf 778333) (lf 778333))) (node (node (lf 43433863553039) (lf 3539285) (lf 130851816718356) (lf 43433863553039)) (node (lf 96218744414351) (lf 7379517368183718068248) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629963) (lf 8043744285419708792884) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135037413930401964) (lf 141303083221030) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 83418980840614172431630340) (lf 878301993096364056) (lf 115460666966066) (lf 83418980840614172431630340)) (node (lf 12685058197) (lf 7600815248872875294748) (lf 12685058197) (lf 12685058197)) (node (lf 8929206034056095482002) (lf 9372062984415078187066) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1684415537923154006) (lf 1998977) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 119857371906194) (lf 1144034165206794330) (lf 119857371906194) (lf 119857371906194)) (node (lf 12685107371) (lf 7822230222052832739358) (lf 12685107371) (lf 12685107371)) (node (lf 14564368537) (lf 1157502079175065608) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889919) (lf 7748272096877392019464) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 40133315338245) (lf 3391789) (lf 93468018163726) (lf 40133315338245)) (node (lf 102816082665643) (lf 7895918115857467949080) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728707) (lf 8855274920576303972398) (lf 1728707) (lf 1728707)) (node (lf 2105561) (lf 1157533965818052628) (lf 2105561) (lf 2105561))) (node (node (lf 1187857) (lf 3285391) (lf 7748434234160559046678) (lf 1187857)) (node (lf 3288719377) (lf 7527172385566955733016) (lf 3288719377) (lf 3288719377)) (node (lf 61028197523471) (lf 8855337975369133785142) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191861423) (lf 1157533967294447658) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 30238650343447) (lf 1080971123422527516) (lf 16376217674) (lf 30238650343447)) (node (lf 101717107957927) (lf 6863008536317934354460) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098997070630109332) (lf 9372081006510169096264) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13872528070710259286072) (lf 1071965573770756166) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 8117414157133615890572) (lf 7379400270195359711248) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094124061) (lf 9372026940224896368670) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356811) (lf 1157555955245629448) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105597) (lf 1062947377721524232) (lf 2105597) (lf 2105597)))) (node (node (node (lf 900812294652559497) (lf 3506491) (lf 111060204470286) (lf 900812294652559497)) (node (lf 11611234445) (lf 8043537104443686584344) (lf 11611234445) (lf 11611234445)) (node (lf 5973286983) (lf 9150512897748741242926) (lf 5973286983) (lf 5973286983)) (node (lf 16577781927) (lf 10067386390) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697043081) (lf 3309947) (lf 1062942981688213542) (lf 114908697043081)) (node (lf 1466419) (lf 7896134288639582126104) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 9298239977124063477814) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107209818288) (lf 17248436274) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118209782145171) (lf 918841538044854318) (lf 16779214970) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 9298077833243826683932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 9298140911126400680014) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067229403) (lf 1126010968322555978) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 122608365592719) (lf 7379481334988652527632) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980091053) (lf 6863008542915004121128) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 891801246301208588) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 78074720927756) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42334217674757) (lf 3260747) (lf 6567716511551922028564) (lf 42334217674757)) (node (lf 26941189316623) (lf 7895990173451506008088) (lf 26941189316623) (lf 26941189316623)) (node (lf 1486237360290619402) (lf 7896026217641687826484) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15906726059) (lf 765703206922960934) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 878287698908119056) (lf 1062964971921096742) (lf 12013723795)) (node (lf 1089973376620322962) (lf 9372062965723380514840) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16174948557) (lf 9298086856935755857978) (lf 16174948557) (lf 16174948557)) (node (lf 136905641320629) (lf 13288874054) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 6789122479188201341064) (lf 1144024269602144328) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622839) (lf 7895963155152276619294) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 9372062999808240975958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 1108016361022341230) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1474732) (lf 7896134284241535614992) (lf 1474732) (lf 1474732)) (node (lf 12819325087) (lf 7822320299542938452008) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 1157518572252381198) (lf 6376087583) (lf 6376087583)) (node (lf 3277077) (lf 97865930522636) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1543577607) (lf 3522847) (lf 81373390077966) (lf 1543577607)) (node (lf 97318121824393) (lf 9297861658262689251352) (lf 97318121824393) (lf 97318121824393)) (node (lf 1548465) (lf 7822320301741961707564) (lf 1548465) (lf 1548465)) (node (lf 761889) (lf 1157560353694859278) (lf 761889) (lf 761889))) (node (node (lf 81605370651179753903570950) (lf 3359067) (lf 7748524305053594992660) (lf 81605370651179753903570950)) (node (lf 131403384971407) (lf 7896026202248525037592) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629901) (lf 9372026952319524274228) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574767) (lf 1107976778603741222) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339626131) (lf 927848735823216664) (lf 135251876560946) (lf 99516339626131)) (node (lf 1499191) (lf 6715398554930970476572) (lf 1499191) (lf 1499191)) (node (lf 1531274456747122770) (lf 9371873840927309676616) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 136905775538359) (lf 17248993398) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1286173) (lf 5829855753602429288464) (lf 1286173) (lf 1286173)) (node (lf 138001528610995) (lf 7822257243650597011486) (lf 138001528610995) (lf 138001528610995)) (node (lf 1794139) (lf 1157507576733286408) (lf 1794139) (lf 1794139)) (node (lf 140204310388959) (lf 6567707497755597504520) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 40134926082057) (lf 3359023) (lf 8781415869095107444750) (lf 40134926082057)) (node (lf 1053944579064430763) (lf 9297870665461944008728) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1468220762355195910) (lf 7527172397661583638574) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 9445732885817342951584) (lf 129753177817108) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 44531361898505) (lf 3252619) (lf 15838920726) (lf 44531361898505)) (node (lf 3288670225) (lf 8043681219631762702360) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967751) (lf 8855364996966898057270) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773255855) (lf 1157540564364312618) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 84022336846697872777953286) (lf 878297595452440606) (lf 130855977467986) (lf 84022336846697872777953286)) (node (lf 135802102669463) (lf 7896026204447548293148) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587207) (lf 9298122895628379537484) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812229816) (lf 1157560357452955718) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10551816850933027094542) (lf 6420178585559972954128) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 8389107765) (lf 7895990182247599030312) (lf 8389107765) (lf 8389107765)) (node (lf 14698569931) (lf 725157614727577612) (lf 14698569931) (lf 14698569931)) (node (lf 3195139) (lf 15838806024) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2885804043) (lf 3440961) (lf 16375726094) (lf 2885804043)) (node (lf 130303739125901) (lf 9371702677753190219800) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502125705) (lf 9150548926545760272430) (lf 119310502125705) (lf 119310502125705)) (node (lf 925769) (lf 909815645481811990) (lf 925769) (lf 925769))) (node (node (lf 1204243) (lf 3416479) (lf 115459861659686) (lf 1204243)) (node (lf 1378133375302656018) (lf 9371873814539030609944) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 8781650092016033906830) (lf 7822320309438543102010) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 1157536166854606898) (lf 16846332147) (lf 16846332147))) (node (node (lf 963870386017198226) (lf 900827139937992756) (lf 8781596046065551425610) (lf 963870386017198226)) (node (lf 9076653868811560468630) (lf 8043735265026314502172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068499) (lf 9372062995410194464846) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372081034555501134042) (lf 1071972170840522834) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 270365) (lf 8043564121643404345360) (lf 270365) (lf 270365)) (node (lf 4228341815) (lf 8043600163634562908200) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 141303083008012) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 6272559594774731063308) (lf 3178761) (lf 3178761)))) (node (node (node (lf 112710479126669) (lf 3391821) (lf 6567788569145960087572) (lf 112710479126669)) (node (lf 34637770743823) (lf 9371729699350954491928) (lf 34637770743823) (lf 34637770743823)) (node (lf 981897982156300482) (lf 8043681235024925491252) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16846250187) (lf 11140382753) (lf 16846250187) (lf 16846250187))) (node (node (lf 14161436819) (lf 878304191582781456) (lf 1062947380003225642) (lf 14161436819)) (node (lf 11363464596172608782356) (lf 6715326497336932417564) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16174948497) (lf 9371900854828492554298) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028021) (lf 14093533217) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7969822190145161560200) (lf 1135019269370642508) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416524441) (lf 7895981169550786134046) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 9372026973210245202010) (lf 8120901719) (lf 8120901719)) (node (lf 9445872513900345131196) (lf 141304023384186) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1324087979945549830) (lf 9372026932528314974224) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 17114325175) (lf 9371846801737359360040) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 10805690382) (lf 8523604047) (lf 8523604047)) (node (lf 3277079) (lf 115458116829196) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 137448349712396) (lf 155653)) (node (lf 127005875364007) (lf 6641530511643681980440) (lf 127005875364007) (lf 127005875364007)) (node (lf 516153) (lf 8855401018067335692328) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 909815644944941070) (lf 14967070879) (lf 14967070879))) (node (node (lf 112161729937549) (lf 3195219) (lf 1062942980480253972) (lf 112161729937549)) (node (lf 97318524510375) (lf 7822230218754297856024) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388921869) (lf 8043699249423435006004) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091597) (lf 891803996489564198) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 29138736029701) (lf 1135014318145765392) (lf 130853293113386) (lf 29138736029701)) (node (lf 12685058227) (lf 8043492070646436053020) (lf 12685058227) (lf 12685058227)) (node (lf 1522266157846519826) (lf 9371909862027747311674) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1135041812513849524) (lf 1933473) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14698127507) (lf 1144027568137027662) (lf 14698127507) (lf 14698127507)) (node (lf 34638576115755) (lf 7822203200455068467230) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 9372063014101892137072) (lf 8120901657) (lf 8120901657)) (node (lf 69827243729007) (lf 76974940848136) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 4764852231) (lf 3326247) (lf 82472901722126) (lf 4764852231)) (node (lf 32438747504683) (lf 6641539518842936737816) (lf 32438747504683) (lf 32438747504683)) (node (lf 2105529) (lf 7600878309163263246382) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 1157516373631746068) (lf 2105567) (lf 2105567))) (node (node (lf 113811198713999) (lf 3440993) (lf 91269531746326) (lf 113811198713999)) (node (lf 7010555477762724118670) (lf 7379535382582227583000) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062970472298815628) (lf 8043618185729653817398) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1648379043718479918) (lf 801734202965245994) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 810733705035423890) (lf 878294296783290396) (lf 130855172161606) (lf 810733705035423890)) (node (lf 34638307680279) (lf 6862999529118679597084) (lf 34638307680279) (lf 34638307680279)) (node (lf 134705007206611) (lf 9371909869724328706120) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957968363734) (lf 909835981346619425) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 85837127663781805736230924) (lf 7822104113566684741648) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001260109995) (lf 9150485867354883948574) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139091) (lf 10805641224) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881518900173848766) (lf 7748308125674411048968) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 110511187435657) (lf 3309875) (lf 7453286324582622838798) (lf 110511187435657)) (node (lf 33538124898317) (lf 6715371531134182948888) (lf 33538124898317) (lf 33538124898317)) (node (lf 127008023109831) (lf 8855337970971087274030) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925315) (lf 1157516373765963798) (lf 1925315) (lf 1925315))) (node (node (lf 82209907429036952849055752) (lf 3424633) (lf 7748524306153106620438) (lf 82209907429036952849055752)) (node (lf 16174686383) (lf 7600977376260437671960) (lf 16174686383) (lf 16174686383)) (node (lf 122609439694991) (lf 8855401025763917086774) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372026984762097385646) (lf 1107978977626996778) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 100615582834835) (lf 954870333990141982) (lf 1999084) (lf 100615582834835)) (node (lf 135801968418983) (lf 9371783744745506291740) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 9372081008709192351820) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979451) (lf 1157540566511796298) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10671546511) (lf 7895918111459421437968) (lf 10671546511) (lf 10671546511)) (node (lf 12685107373) (lf 7379508369780556333096) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 747686058225090572) (lf 6241869901) (lf 6241869901)) (node (lf 3285391) (lf 7748524298456525225992) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42333143932939) (lf 3211591) (lf 9076689875064563744782) (lf 42333143932939)) (node (lf 15906349229) (lf 6641611576436974796824) (lf 15906349229) (lf 15906349229)) (node (lf 972891882211819656) (lf 9150666020136072118318) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121098313) (lf 1071945232067444758) (lf 8121098313) (lf 8121098313))) (node (node (lf 5570224147) (lf 3359103) (lf 137450094542886) (lf 5570224147)) (node (lf 133603213631667) (lf 8043744270026546003992) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436416017) (lf 9298059835337991585850) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 1157555958064201778) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945329673) (lf 918841538850160698) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825639449) (lf 9371909845535072895004) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068439) (lf 9371927890719907987540) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372076526007534436538) (lf 1157562557281550418) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1319065) (lf 7896026197850478526480) (lf 1319065) (lf 1319065)) (node (lf 4228309023) (lf 7896044225443127574568) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 725160913396727822) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 82472767504396) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1161938600137375748) (lf 3440925) (lf 1062964970176266252) (lf 1161938600137375748)) (node (lf 126456052383911) (lf 7526974227183351070744) (lf 126456052383911) (lf 126456052383911)) (node (lf 96718788214909369626001440) (lf 9371927866530652176424) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 129753177767950) (lf 17114587343) (lf 17114587343))) (node (node (lf 25839664226311) (lf 3342675) (lf 111060607123476) (lf 25839664226311)) (node (lf 131403519221927) (lf 9297969744653746339864) (lf 131403519221927) (lf 131403519221927)) (node (lf 1495245659191222284) (lf 7896161325630509187124) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1135039063399416012) (lf 945847192018108454) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 46732801187861) (lf 878294296514854936) (lf 7748542331546732412970) (lf 46732801187861)) (node (lf 12416622741) (lf 6641584557038233780252) (lf 12416622741) (lf 12416622741)) (node (lf 8043744303020015894674) (lf 9298239979323086733370) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69827109511223) (lf 17248927854) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14698373279) (lf 1144030866671910996) (lf 14698373279) (lf 14698373279)) (node (lf 11585104751533025091626) (lf 6715425577628246376478) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564384921) (lf 141300532297761) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186097745982) (lf 78074452492296) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1122313) (lf 3309867) (lf 6272640660667535507470) (lf 1122313)) (node (lf 1342097980676988938) (lf 7526983234382605828120) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 9445588753034933305504) (lf 7600896323561772761134) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 9933168660) (lf 2105565) (lf 2105565))) (node (node (lf 113261375783055) (lf 3539297) (lf 93468555034646) (lf 113261375783055)) (node (lf 8781505959783715618958) (lf 9150422813661565763608) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197556295) (lf 7822320307239519846454) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192058063) (lf 11409563690) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954862087519273109) (lf 927848736091652124) (lf 115462277578826) (lf 954862087519273109)) (node (lf 65425170161687) (lf 7896017197248293535772) (lf 65425170161687) (lf 65425170161687)) (node (lf 1098999269854716114) (lf 9372026963314640552008) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372063017957162926262) (lf 1157540566243360838) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12684861581) (lf 6198808649475800924176) (lf 12684861581) (lf 12684861581)) (node (lf 1548349) (lf 8043708244528061857822) (lf 1548349) (lf 1548349)) (node (lf 16846135515) (lf 909815644542287880) (lf 16846135515) (lf 16846135515)) (node (lf 1056889) (lf 93467615510536) (lf 1056889) (lf 1056889)))) (node (node (node (lf 109961364504713) (lf 3424567) (lf 9076599803072016171022) (lf 109961364504713)) (node (lf 11879686315) (lf 7600815246673852039192) (lf 11879686315) (lf 11879686315)) (node (lf 1035945575865442498) (lf 7896134300734210031662) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 1157522970835828758) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316511015049) (lf 3219847) (lf 1108015260772515862) (lf 97316511015049)) (node (lf 11879653521) (lf 9298077831044803428376) (lf 11879653521) (lf 11879653521)) (node (lf 131405532684431) (lf 9150566945342316298294) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107185) (lf 11945787425) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118209782161559) (lf 900827139132686376) (lf 135255903092846) (lf 118209782161559)) (node (lf 135802505322647) (lf 9371846795140289593372) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 9298122896727891165262) (lf 65426780905495) (lf 65426780905495)) (node (lf 1702428837122097210) (lf 141303620386890) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14966579343) (lf 6420241635954756255760) (lf 14966579343) (lf 14966579343)) (node (lf 12685058205) (lf 8043591156435308150824) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 10805673996) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 1108015259832991752) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42333143965709) (lf 3342663) (lf 9076743918260092289038) (lf 42333143965709)) (node (lf 1433647) (lf 7527055291976643887128) (lf 1433647) (lf 1433647)) (node (lf 1486237360290627659) (lf 7379517383576880857140) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040960235) (lf 1157560354231730198) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 3506559) (lf 8781541983078813581350) (lf 12013707411)) (node (lf 1089973376620331187) (lf 9298140881439586730008) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948559) (lf 7896134307331279798330) (lf 16174948559) (lf 16174948559)) (node (lf 9224480056519836713138) (lf 1125997771565187105) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122774184073) (lf 954873085252239432) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 6715371534432717832222) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 9371927891819419615318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227422780) (lf 137454792163361) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12081004712) (lf 9371846788543219826704) (lf 12081004712) (lf 12081004712)) (node (lf 8523341855) (lf 9297996775047603634216) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 747686058359308302) (lf 6376087639) (lf 6376087639)) (node (lf 3408145) (lf 7453232280287582666764) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1409359877) (lf 3359007) (lf 1108015260101427212) (lf 1409359877)) (node (lf 11879653543) (lf 8043483061248158040088) (lf 11879653543) (lf 11879653543)) (node (lf 1564833) (lf 9372080988917983051816) (lf 1564833) (lf 1564833)) (node (lf 778321) (lf 134151224279054) (lf 778321) (lf 778321))) (node (node (lf 43432789794827) (lf 3359063) (lf 16375775252) (lf 43432789794827)) (node (lf 131403384971431) (lf 7527091320773662916632) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793849485) (lf 9298122882434240004148) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399170220) (lf 1071947981584711718) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 83418980840616371454885892) (lf 878304192119652376) (lf 15839150130) (lf 83418980840616371454885892)) (node (lf 16443220149) (lf 7895963154052764991516) (lf 16443220149) (lf 16443220149)) (node (lf 1744981) (lf 9371864833728054919240) (lf 1744981) (lf 1744981)) (node (lf 1684412239320891446) (lf 2105588) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 119859250970780) (lf 1144046259834699888) (lf 119859250970780) (lf 119859250970780)) (node (lf 16845873339) (lf 7896017198347805163550) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 725157614459142152) (lf 16711885001) (lf 16711885001)) (node (lf 140204578824415) (lf 8781289765007005958152) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 22541666164741) (lf 3440941) (lf 7305676343195658960910) (lf 22541666164741)) (node (lf 129205167038635) (lf 8043492068447412797464) (lf 129205167038635) (lf 129205167038635)) (node (lf 1630279) (lf 9150422825756193669166) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 909815645347594260) (lf 1777825) (lf 1777825))) (node (node (lf 9346855575561) (lf 3309935) (lf 108861718052886) (lf 9346855575561)) (node (lf 7583703087) (lf 7600959361861928157208) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929465358) (lf 9150485880549023481910) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131407411798191) (lf 909820594022334506) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 47830836387863) (lf 1135014318951071772) (lf 135253487173706) (lf 47830836387863)) (node (lf 101717107957911) (lf 7379517370382741323804) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364884) (lf 8043735291414593568844) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775554777) (lf 1157555959406379078) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1302559) (lf 7600761199080276983824) (lf 1302559) (lf 1302559)) (node (lf 8389107771) (lf 9372080983420424912926) (lf 8389107771) (lf 8389107771)) (node (lf 14967070923) (lf 1107974028146950152) (lf 14967070923) (lf 14967070923)) (node (lf 2105593) (lf 108860778528776) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1006739467) (lf 3350935) (lf 115458251046926) (lf 1006739467)) (node (lf 15906218155) (lf 8855193843688383250456) (lf 15906218155) (lf 15906218155)) (node (lf 4899528713) (lf 9298086850338686091310) (lf 4899528713) (lf 4899528713)) (node (lf 15503777959) (lf 891801246972297238) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638256168252850316) (lf 3342715) (lf 97867675353126) (lf 7674638256168252850316)) (node (lf 32439284441139) (lf 8043708241229526974488) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781587041621250719886) (lf 9372026953419035902006) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153054011731607728) (lf 891810593559330866) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 118209782210711) (lf 927848737299611694) (lf 137455463252086) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 9371864809538799108124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 9371927887421373104206) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067229371) (lf 1157562556744679498) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 8191210140627843072142) (lf 7527055287578597376016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980091037) (lf 7379517376979811090472) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 909815644810723340) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 7305550241306580729868) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217805837) (lf 3293515) (lf 82473304375316) (lf 42334217805837)) (node (lf 34637770743847) (lf 8043564126041450856472) (lf 34637770743847) (lf 34637770743847)) (node (lf 120410416455883) (lf 9371765743541136310324) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846282987) (lf 1157518573862993958) (lf 16846282987) (lf 16846282987))) (node (node (lf 14161207443) (lf 878288798419763216) (lf 9076743931454231822374) (lf 14161207443)) (node (lf 1482805) (lf 9372080980121890029592) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 9371873833230728282170) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576181) (lf 17248600134) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7969714099905612644488) (lf 954875284275494988) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416622761) (lf 9150341752166807830558) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 9372081014206750490710) (lf 1777753) (lf 1777753)) (node (lf 139105067180253) (lf 1157560360137310318) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1368103) (lf 8043708236831480463376) (lf 1368103) (lf 1368103)) (node (lf 17114325179) (lf 7896107275837910876200) (lf 17114325179) (lf 17114325179)) (node (lf 6376054863) (lf 801729253887852558) (lf 6376054863) (lf 6376054863)) (node (lf 3293461) (lf 7453286323483111211020) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 2617319431) (lf 3211559) (lf 7305577264003856629774) (lf 2617319431)) (node (lf 11879653513) (lf 9371648634557661675544) (lf 11879653513) (lf 11879653513)) (node (lf 1548449) (lf 9371864818334892130348) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 1157562552718147598) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 81605370723237347941498886) (lf 3490139) (lf 7748542319452104507412) (lf 81605370723237347941498886)) (node (lf 105015105872015) (lf 8043600154838469885976) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472298815690) (lf 9372080995515052818484) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129856700463) (lf 1157560355305472038) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516339658901) (lf 954870333587488792) (lf 137450899849266) (lf 99516339658901)) (node (lf 31339772796967) (lf 7379481341585722294300) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544200349672429731860) (lf 9150539933640156676168) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136905775308983) (lf 16778215457) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10478020867438799912972) (lf 6346364587667236257808) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12819325099) (lf 7600959365160463040542) (lf 12819325099) (lf 12819325099)) (node (lf 51133398278219) (lf 747686057956655112) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204310388927) (lf 81372987424776) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 79790579942186610048679940) (lf 3506479) (lf 9076563774274997141518) (lf 79790579942186610048679940)) (node (lf 128654538801323) (lf 9371657641756916432920) (lf 128654538801323) (lf 128654538801323)) (node (lf 1468220762757849094) (lf 7600959373956556062766) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1925351) (lf 141303083073556) (lf 1925351) (lf 1925351))) (node (node (lf 44531361882121) (lf 3277175) (lf 130851950936086) (lf 44531361882121)) (node (lf 7583703057) (lf 8855337958876459368472) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967695) (lf 9150512902146787754038) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 129753781903402) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84023517438318590189256710) (lf 878304192522305566) (lf 16376283218) (lf 84023517438318590189256710)) (node (lf 105015642841255) (lf 9297978754052024352796) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106587159) (lf 9298140910026889052236) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315055288) (lf 1126008766681628705) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10551960966121102950414) (lf 6862900443329807499280) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 4094009373) (lf 8855220874082240544808) (lf 4094009373) (lf 4094009373)) (node (lf 16846119123) (lf 725160913262510092) (lf 16846119123) (lf 16846119123)) (node (lf 3219847) (lf 130851011411976) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033287691) (lf 3506497) (lf 135249460641806) (lf 5033287691)) (node (lf 11879686285) (lf 6420241640352802766872) (lf 11879686285) (lf 11879686285)) (node (lf 118761216090310) (lf 9371909855430677545006) (lf 118761216090310) (lf 118761216090310)) (node (lf 925737) (lf 1157536164975558678) (lf 925737) (lf 925737))) (node (node (lf 1543675923) (lf 3441021) (lf 15839051814) (lf 1543675923)) (node (lf 1378133375436873746) (lf 7896161310237346398232) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 5436465229) (lf 7896107285733515526202) (lf 5436465229) (lf 5436465229)) (node (lf 16443662547) (lf 945853789087875122) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870386419859607) (lf 918841538447507508) (lf 1098993771355979850) (lf 963870386419859607)) (node (lf 1515577) (lf 9298113862040845713436) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 8043744303011894837332) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372081034555501134010) (lf 1157555960211685458) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 270361) (lf 8855220860888101011472) (lf 270361) (lf 270361)) (node (lf 4228341807) (lf 8855256902879259574312) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 1071945231396356108) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 6567707499954620760076) (lf 3211529) (lf 3211529)))) (node (node (node (lf 112711552868493) (lf 3457357) (lf 91269397528596) (lf 112711552868493)) (node (lf 61026049810447) (lf 6715425574329711493144) (lf 61026049810447) (lf 61026049810447)) (node (lf 1053955576194228418) (lf 9298059832039456702516) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16846250155) (lf 11141390374) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 900827137522073616) (lf 108863060230186) (lf 1220629)) (node (lf 1387141674337476658) (lf 7379409283991684235292) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 1728595) (lf 8043744288718243676218) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 14094180434) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671595667) (lf 1144026468625399884) (lf 10671595667) (lf 10671595667)) (node (lf 16711622825) (lf 8043555122140730982430) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 9298276025712291807322) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 1157562559697469558) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1324087980348203014) (lf 5829873772398985314328) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12819226783) (lf 9371864816135868874792) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 17248141326) (lf 8523603999) (lf 8523603999)) (node (lf 3293463) (lf 15838838796) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 90119) (lf 3522841) (lf 7453376395475658784780) (lf 90119)) (node (lf 100067236446375) (lf 6715317487938654404632) (lf 100067236446375) (lf 100067236446375)) (node (lf 516129) (lf 9371909852132142661672) (lf 516129) (lf 516129)) (node (lf 14967038159) (lf 1157536164438687758) (lf 14967038159) (lf 14967038159))) (node (node (lf 112161730035853) (lf 3227987) (lf 97866467393556) (lf 112161730035853)) (node (lf 97318524510351) (lf 7896017195049270280216) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132458688525) (lf 9298077846437966217268) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104396091565) (lf 1157533967026012198) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46730922074117) (lf 1144021517400522768) (lf 16375955498) (lf 46730922074117)) (node (lf 12148170901) (lf 8855148809891132719132) (lf 12148170901) (lf 12148170901)) (node (lf 120410953392339) (lf 8855419042361449857082) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982617780) (lf 1933441) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14698373277) (lf 963886881576763476) (lf 14698373277) (lf 14698373277)) (node (lf 67624193450035) (lf 7895990176750040891422) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384981) (lf 9372081028500401651824) (lf 14564384981) (lf 14564384981)) (node (lf 69826975227999) (lf 1062926487000285192) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 2617434119) (lf 3195179) (lf 7305586271203111387150) (lf 2617434119)) (node (lf 32438613270539) (lf 6715326495137909162008) (lf 32438613270539) (lf 32438613270539)) (node (lf 1450145) (lf 7896026214343152943150) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 1157522970701611028) (lf 1826977) (lf 1826977))) (node (node (lf 113811198828687) (lf 3473761) (lf 7305658333195195957270) (lf 113811198828687)) (node (lf 8781505959783715651750) (lf 7600896311467144855576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 8855274924974350483510) (lf 1695823) (lf 1695823)) (node (lf 1648386740299874350) (lf 1157522972178006058) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 954848893111279762) (lf 878300893853155356) (lf 16376184902) (lf 954848893111279762)) (node (lf 30239992635415) (lf 7379508363183486566428) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319253) (lf 8855419050058031251528) (lf 134704470319253) (lf 134704470319253)) (node (lf 9372063017957968363702) (lf 909835987185123398) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10537312397) (lf 7895891089861657165840) (lf 10537312397) (lf 10537312397)) (node (lf 16845856947) (lf 7600977379558972555294) (lf 16845856947) (lf 16845856947)) (node (lf 14832853203) (lf 9127862280) (lf 14832853203) (lf 14832853203)) (node (lf 2105473) (lf 1062931984558505992) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261177481) (lf 3326259) (lf 7748434229762512535566) (lf 110512261177481)) (node (lf 11068316686594672508940) (lf 6862945483724127797272) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 963883583378350274) (lf 9150485876150976970798) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1990851) (lf 765700457405693974) (lf 1990851) (lf 1990851))) (node (node (lf 79724190736521) (lf 3449251) (lf 9224263832052555104278) (lf 79724190736521)) (node (lf 11879686313) (lf 7822338305145354944536) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717199) (lf 9150548930943806783542) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372022478413690945710) (lf 1157560355573907498) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 118207768879251) (lf 963877533244899358) (lf 16510713974) (lf 118207768879251)) (node (lf 135801968418967) (lf 7822320292945868685340) (lf 135801968418967) (lf 135801968418967)) (node (lf 47834326425623) (lf 8043744299713359953998) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727731871803) (lf 129755929387082) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12819095703) (lf 8043492064049366286352) (lf 12819095703) (lf 12819095703)) (node (lf 12685107357) (lf 7600869298665473605672) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 765700456734605324) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 1062964969907830792) (lf 3293443) (lf 3293443)))) (node (node (node (lf 15944059559941) (lf 3227975) (lf 9224263827654508593166) (lf 15944059559941)) (node (lf 15906218125) (lf 6715398552731947221016) (lf 15906218125) (lf 15906218125)) (node (lf 118761216090248) (lf 9298239972726016966702) (lf 118761216090248) (lf 118761216090248)) (node (lf 8121098281) (lf 1157555956185153558) (lf 8121098281) (lf 8121098281))) (node (node (lf 5570453523) (lf 3383707) (lf 7453376409769309945894) (lf 5570453523)) (node (lf 133602945163411) (lf 9150548914451132366872) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965201) (lf 9371846811632964010042) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 141303620190258) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054252200188107210772) (lf 927848738104918074) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639541) (lf 9372026939125384740892) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 9372026969911710318676) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 141303218012270) (lf 2072701) (lf 2072701))) (node (node (lf 1319057) (lf 7600959357463881646096) (lf 1319057) (lf 1319057)) (node (lf 8523341879) (lf 8043618178033072422952) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 675618011645919246) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 1062931984826941452) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597587) (lf 3473693) (lf 8781596011980690964492) (lf 1597587)) (node (lf 126456052433063) (lf 7600761203478323494936) (lf 126456052433063) (lf 126456052433063)) (node (lf 1564861) (lf 9298239969427482083368) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 141303083024398) (lf 14966972575) (lf 14966972575))) (node (node (lf 25840603766799) (lf 3391829) (lf 115458653700116) (lf 25840603766799)) (node (lf 131403519221903) (lf 9371756720948718764056) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323595) (lf 9298113875234985246772) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135039063399415980) (lf 1157540564095877158) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 46732801122309) (lf 878296495538143256) (lf 108863597101106) (lf 46732801122309)) (node (lf 16443187381) (lf 6715371533333206204444) (lf 16443187381) (lf 16443187381)) (node (lf 8929188018558074372242) (lf 9372026955618059157562) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440148023) (lf 1998881) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14698373267) (lf 1135024766928781398) (lf 14698373267) (lf 14698373267)) (node (lf 12685107379) (lf 7379508364282998194206) (lf 12685107379) (lf 12685107379)) (node (lf 14564368585) (lf 17248911393) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711701987074490430) (lf 7305550239107557474312) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13745036271621) (lf 3326251) (lf 91268994875406) (lf 13745036271621)) (node (lf 1342104577746755594) (lf 7600770210677578252312) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1630403) (lf 7896044228741662457902) (lf 1630403) (lf 1630403)) (node (lf 1810593) (lf 17248190484) (lf 1810593) (lf 1810593))) (node (node (lf 927837191354318991) (lf 3244399) (lf 1062942980614471702) (lf 927837191354318991)) (node (lf 8781505959233624260750) (lf 9297996766251510611992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 43435743043599) (lf 7896107283534492270646) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735759) (lf 17248370730) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1237015) (lf 963877533110681628) (lf 15839346762) (lf 1237015)) (node (lf 65424633159703) (lf 9297969746852769595420) (lf 65424633159703) (lf 65424633159703)) (node (lf 990910679573217428) (lf 9298276015816687157320) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9372058511608756486326) (lf 141303083483206) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14832345229) (lf 6420169578360718196752) (lf 14832345229) (lf 14832345229)) (node (lf 4094124085) (lf 8043735266125826129950) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066955) (lf 945844441561317384) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056881) (lf 1062942979674947592) (lf 1056881) (lf 1056881)))) (node (node (node (lf 109962438246537) (lf 3359035) (lf 9224173755661961019406) (lf 109962438246537)) (node (lf 97318390292621) (lf 7822176175558769311768) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 8043708253324154880046) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 10066599958) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059465) (lf 3244411) (lf 93469628776486) (lf 114908697059465)) (node (lf 16174686377) (lf 9371864807339775852568) (lf 16174686377) (lf 16174686377)) (node (lf 131406606491791) (lf 9298140897932261146678) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507191877809) (lf 11946696754) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985488019) (lf 900827139401121836) (lf 137454926381166) (lf 100615985488019)) (node (lf 135801968320663) (lf 7822338307344378200092) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 9371909873022863589454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1702429936633724986) (lf 1107996569813041226) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14966841503) (lf 7600833256674315042832) (lf 14966841503) (lf 14966841503)) (node (lf 16980091061) (lf 9150395800859894513704) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 9396297740) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 1126029658342506504) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217707533) (lf 3195211) (lf 9224317870850037137422) (lf 42334217707533)) (node (lf 26941189349415) (lf 7600842268271616311320) (lf 26941189349415) (lf 26941189349415)) (node (lf 1486230763086635018) (lf 7527091336166825705524) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16846266603) (lf 1125982378402258966) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161191059) (lf 3539327) (lf 9076689888258703278118) (lf 14161191059)) (node (lf 1089971177462849682) (lf 9371927857734559154200) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14027448465) (lf 8043708259921224646714) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028083) (lf 1157562555134066738) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101715094462613) (lf 963880284506996808) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639145) (lf 6862945487022662680606) (lf 12416639145) (lf 12416639145)) (node (lf 9076770979996205891734) (lf 9150666042126304673878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711438235534327868) (lf 141304023318650) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1409192) (lf 7600977371862391160848) (lf 1409192) (lf 1409192)) (node (lf 12819325111) (lf 9371783751342576058408) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 1157516373229092878) (lf 6376087631) (lf 6376087631)) (node (lf 3440913) (lf 93467883945996) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1409392645) (lf 3408159) (lf 5534689832924518449166) (lf 1409392645)) (node (lf 12416524455) (lf 8855139800492854706200) (lf 12416524455) (lf 12416524455)) (node (lf 2105535) (lf 7527055302971760164908) (lf 2105535) (lf 2105535)) (node (lf 778273) (lf 141303619895310) (lf 778273) (lf 778273))) (node (node (lf 43432789794823) (lf 3424599) (lf 135249863294996) (lf 43432789794823)) (node (lf 105015105904783) (lf 7600878297068635340824) (lf 105015105904783) (lf 105015105904783)) (node (lf 130305886871693) (lf 9371909858729212428340) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 1157555957258895398) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 900827138058944536) (lf 130853829984306) (lf 86321931657363)) (node (lf 16443154581) (lf 9150341751067296202780) (lf 16443154581) (lf 16443154581)) (node (lf 48933972369429) (lf 8855365006862502707272) (lf 48933972369429) (lf 48933972369429)) (node (lf 1684415537855774774) (lf 16509747233) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 119859250954386) (lf 1144052856904466556) (lf 119859250954386) (lf 119859250954386)) (node (lf 105015911276715) (lf 7896026205547059920926) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 725160912994074632) (lf 14564270233) (lf 14564270233)) (node (lf 140204578824383) (lf 9076437670186895654920) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 22541666230281) (lf 3457325) (lf 7453250295785603809294) (lf 22541666230281)) (node (lf 129205167055019) (lf 8855148807692109463576) (lf 129205167055019) (lf 129205167055019)) (node (lf 47834058006599) (lf 9297996778346138517550) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 945844442366623764) (lf 2105553) (lf 2105553))) (node (node (lf 44531361898509) (lf 3342703) (lf 111060741341206) (lf 44531361898509)) (node (lf 3288702993) (lf 7822320290746845429784) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 9298077847537477845046) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773452495) (lf 1157536166317735978) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 47832447000599) (lf 1144021518205829148) (lf 137452510462026) (lf 47832447000599)) (node (lf 101717107859607) (lf 7527091322972686172188) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854716052) (lf 9298113888429124780108) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 136905775554745) (lf 141303620354118) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 34636696838159) (lf 7822122127965194256400) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074925) (lf 7379481348182792060968) (lf 4094074925) (lf 4094074925)) (node (lf 16846151899) (lf 1157560353292206088) (lf 16846151899) (lf 16846151899)) (node (lf 2105585) (lf 111059801817096) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2885787659) (lf 3375425) (lf 15838855182) (lf 2885787659)) (node (lf 103915460059277) (lf 9150341748868272947224) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436416009) (lf 9371873826633658515502) (lf 5436416009) (lf 5436416009)) (node (lf 1108016365720617126) (lf 1157533965952270358) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7674638256168252850312) (lf 3375485) (lf 108862791794726) (lf 7674638256168252850312)) (node (lf 11289668611578937106450) (lf 9150512885654113337368) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 8781650092566125297806) (lf 9298276005921082507318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011597390000) (lf 1157533967831318578) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 819742003801809042) (lf 954870335063883822) (lf 9224281872839343685702) (lf 819742003801809042)) (node (lf 9076626847213796245654) (lf 7896134290838605381660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 9150666037728258162766) (lf 119311441649815) (lf 119311441649815)) (node (lf 138005018534075) (lf 129756465610785) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1318945) (lf 7600842263873569800208) (lf 1318945) (lf 1318945)) (node (lf 9298010295745849426076) (lf 7822239234749645635624) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832853205) (lf 945844441829752844) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 7453124193896525578252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 81000834017446539126980612) (lf 3342667) (lf 7453160227091591118868) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 9150368770466037219352) (lf 25841409253391) (lf 25841409253391)) (node (lf 129206509478091) (lf 7822320306140008218676) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943819) (lf 801732003941990438) (lf 16040943819) (lf 16040943819))) (node (node (lf 1466515) (lf 878296495001272336) (lf 97867943788586) (lf 1466515)) (node (lf 31339638579221) (lf 6198817663272125448220) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948553) (lf 7896161328929044070458) (lf 16174948553) (lf 16174948553)) (node (lf 134706483601589) (lf 13557309514) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7969822190145161576596) (lf 963882483530252364) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 7379472335485979164702) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 9150666044325327929434) (lf 5973401685) (lf 5973401685)) (node (lf 139105067180221) (lf 1126030756914511905) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 30239724216359) (lf 9298113855443775946768) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 9150485872852442087464) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 1157522970298957838) (lf 8523604055) (lf 8523604055)) (node (lf 3211543) (lf 108861046964236) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 4764803079) (lf 3227943) (lf 7748299121773691174926) (lf 4764803079)) (node (lf 12416524425) (lf 6198817661073102192664) (lf 12416524425) (lf 12416524425)) (node (lf 2105533) (lf 9372026947921477763116) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 725162013311025172) (lf 1827037) (lf 1827037))) (node (node (lf 81605370723245044522893318) (lf 3318163) (lf 8781596016378737475604) (lf 81605370723245044522893318)) (node (lf 131404458746023) (lf 9150404799263056248856) (lf 131404458746023) (lf 131404458746023)) (node (lf 990906280989769868) (lf 7379535399074901999670) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826438094895) (lf 1125991174495322145) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117108525703317) (lf 963877532842246168) (lf 111063962566726) (lf 117108525703317)) (node (lf 31339772796951) (lf 7527055294175667142684) (lf 31339772796951) (lf 31339772796951)) (node (lf 1531274456747122708) (lf 9298113886230101524552) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 140204310421687) (lf 16778535034) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164982626875768844) (lf 6420151563962208682000) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 138001528610987) (lf 7822320294045380313118) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626072694859) (lf 765700456466169864) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204310257855) (lf 7748299118475156291592) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 79791760605864921497911300) (lf 3195187) (lf 9224137726864941989902) (lf 79791760605864921497911300)) (node (lf 128655344107691) (lf 6346436649659320827928) (lf 128655344107691) (lf 128655344107691)) (node (lf 118211393167559) (lf 7822320302841473335342) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990887) (lf 141303619944468) (lf 1990887) (lf 1990887))) (node (node (lf 82208726765350394861289480) (lf 3309943) (lf 16375791638) (lf 82208726765350394861289480)) (node (lf 11879702701) (lf 9150485864056349065240) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717255) (lf 9298113876334496874550) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762366017710) (lf 1071950180607967274) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84023517546404981246148614) (lf 900827138461597726) (lf 135254024044626) (lf 84023517546404981246148614)) (node (lf 105015642841239) (lf 9371765730346996776988) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470535) (lf 9371927886321861476428) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153058410180837560) (lf 1157562556476244038) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10551960982613844549654) (lf 7379409277394614468624) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8389107757) (lf 9150368779262130241576) (lf 8389107757) (lf 8389107757)) (node (lf 16846119115) (lf 666609719321985036) (lf 16846119115) (lf 16846119115)) (node (lf 3227907) (lf 16375676936) (lf 3227907) (lf 3227907)))) (node (node (node (lf 5033517067) (lf 3522881) (lf 137448483930126) (lf 5033517067)) (node (lf 15906250925) (lf 7379472332187444281368) (lf 15906250925) (lf 15906250925)) (node (lf 972891882211819656) (lf 8855419035764380090414) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 991305) (lf 945844442500841494) (lf 991305) (lf 991305))) (node (node (lf 3422724115) (lf 3473789) (lf 130853024677926) (lf 3422724115)) (node (lf 102816619602099) (lf 8043735262827291246616) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465169) (lf 8043681238323460374586) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 1157540564901183538) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870386419851410) (lf 1144021519816441908) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3825655861) (lf 9371900838335818137628) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 9298122900026426048596) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372081034555501002938) (lf 141303620452434) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 270353) (lf 7379508356586416799760) (lf 270353) (lf 270353)) (node (lf 4228341791) (lf 9150404808059149271080) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 141303619878924) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 81373255860236) (lf 3293449) (lf 3293449)))) (node (node (node (lf 112711552966797) (lf 3490125) (lf 6567806583544469602324) (lf 112711552966797)) (node (lf 61026049777679) (lf 7379508360984463310872) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053962173263995074) (lf 9371846808334429126708) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15772246187) (lf 11141128230) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944596496389) (lf 918841536031588368) (lf 111062083518506) (lf 15944596496389)) (node (lf 1387141674136125460) (lf 7526983236581629083676) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 50033618231379) (lf 8855401027962940342330) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863572) (lf 14093918290) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12550660253) (lf 963883583041880142) (lf 12550660253) (lf 12550660253)) (node (lf 16711622809) (lf 6715398556030482104350) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 9372063002007264231514) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513899808129212) (lf 5460866824533992112136) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100617059377319) (lf 6198808653873847435288) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325167) (lf 7896134297435675148328) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 891790796242821134) (lf 14967070935) (lf 14967070935)) (node (lf 3326231) (lf 130851279847436) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p39501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x65c00780f7162e49cc5618bc317931ea45864bc383fe0d4258bc46524161cf2586ca9314fe4a24552492583c207cc16383c5085920d60f081b5025e00cc01880b90176077c0458015002600b441a835d08220ddc1bd837106fe07542f586210c0a182c308817501d62c34492817f023e2c5c5e1928917b62f645a48bd697872f945f38b4917c52c5e5e68bc916922f2a492c031161a24940cb4b0f854a0aac327820c961b1ea43d68c12924b0e040178031017202ec0ef8015002624945e1819d162a2c345878b17179f15ec1964bc3802a0014000880b101a1f3c3e88859109610345e182fb064a04ec16e87f7a3661fda5e1cbd107ce2f0a492cbcf124a00425e7c3b9179a2f3c5e585c90af62f860cf8b198c3a202c46d88a2906b07840978173245215d431085930b2e16642c681d501d60f641f983f907fa100458c8181023a2f8460c88350f521eb469848359836170c28e8c79106a32ba60dcc7b106a32c260ccd1d18ee32b43d6883497c3338c3d68cdb19ba337c5a4c5c30a392c661ec8b1917c22fdc5ea8b1107661eb41b18b1da486067258cc12b07b2306458e8b35169a2d245a087a906c607a458c83b1044a1034123885911b620ca60ccc19033a203440787d10fa6224441b81e91836173c28f4c1b9836336c61f8225048d30661d983bd03d2306228ec5ed0a394a261ed8834865b1eb418088490f9e2164461840d065a1cca943c4f108c114762bb84ff0c3a1474447c8a311b6223a454c7d511521872942c3f114520f641fb83ff144e28f4941c7a9106921fe1df887e9073172c41c52818c42134a93fc3d103e521fe2e888398496123441c88ab10fd49f61af8711081a480c93dc85724f3239c4725277919a1fda93ac3bb06ce2dda939ca6b01262ad2938c70d0e222b9a41ac3af06be0b54206883505f549be46d884894f729ec0498adaa4db299c0498a96a4d729940498a82a4d3280c0498a0e96ef0c0420688359092236c42c454b8f5a147c44787cf1146230c30e854b0e6509ee16382c116ee48cc1db83011092212c3e787d110b220d4206827b048d499e2ca873ca4cb0d9c900526389ee1b5a930c66f0d25497e1cd833d24bb1ba4179525b8cde1a42927c3b9249d49660f292290c6610b292bc1a50602203492ac8c71095494e3708648a4a319f4324524f85aa0f6c30cc61905f5493632a8648a4970f2c924c2c70859491e0f28172a48b19bc3244a69954e024c5344b6f96de0dec5145243902210343ea885ca483193c14f87970d8d388e7118e25085948fe52c817917f148f67538ea5085948ee3cb86bea47339cc73a842ca46f0c3491ac21703e148b6092922d025548ce5c081791445472e8e587f6a4630dec916522f916620aa916c593245148ae1838124a31711bc8c5822e82f307942cb8178a45307940bc5227895e4482912c6410021488e8e5881ca44321c4443521fa2de21ba8e6d1cd0a0948763268648a43719fc324521988623fe290bc6792425485645d87e68f1f10c433f84808a871ea42fb878e8a7b150c29e861ca427192c32447bd90ca1ef4437846ea4231e44325872ea41f19f490747c5800a000419787c4a41f0e94120520d8cea1922905c651089948263f387c1103e07e2903c6750d7948163d485fb0f1d480e3d4878ea4031eac2ea840d034a21648ffc8db101547f644388cf9176233a3fdc25301011f1609d87fb0f8a20840fd51fb8dca192244ac8e7112947e68c59194a3ef08b48fad199104d47ce18b81f28c33212442587cf0fa22164406840d0c3206928f8c82123df22cc3fd51ed84f209fc6f94beb8c6e10ac214807d01a92fa63db87b517d62f843328be8a35f1b8c8d751d5a3aa10e28f5c89f10d547a623991e7a31608c23e6c8250a0a1f3444651e580b609dc11851cf8f6e1ed48e751e38f9a20ba8f0c82d23bf00343e3c7c90f8d460e8c18438a3bb1f3441251db904a10f48ecc7cd10d91f9646687e4a35746ac0fe51d783f24756435889f104533463db87b50cd219ac66851d38a0a47468e6843ca39f19a43358d6ea39b21948e5c8cd110921c645d8870a3930ca416e51c78dd219228e0c7b70f66470265dc69f0d3632ea66ac65919a9471616d91b90a05222e44f888aa38722cc44451c184aa1a3a8dfc02b03f546f60748010a377141416e91b99116227c42251b7804609fc0fe51b58652468a8d9c8cd107d46c67ba84ad1e7546be3da87b1084a105c39287270ac20d428d6c1fb235720743de883f05b938fe0848e3e85af0c9c16b91a9907e2334013881d03f5469e16b81fd22de20fa8d2c0230056380a8d1c3271cd946863da87b30a4e1bfa8cfc8b310854676006887111761efa8cdc0c7015946668b781f8a32f1c44635519580be11c28c9c70f1ab5459e02f9166a3231ed43d983090e01463e8c48472a31b10cc324518b905a462644f8874a30f12b48c2c473087a460e8bc886ea3031ed43d8855d0e49317e3db87b118be318c34c8472a2ff03cc008517da2e208c28bdc82d046145e64668864905322ec4144d519aaa1a6c6a851778e4a0d1c2b55175804e00ac72b517383fa45c6413916f919a20728b6c4ad087945ae73382791c9145a63db87b1052a1afa8b3c4ad08e5459601581fca2c71ed43d987b10e520b7c38051619eba09e4747515f81ce038c747834f1cc1) (ReplayFast.packedGroup 6 0x18641b9836d14ae290c38583af14d31e2c37cd27b0819186652d87a914a22d245278a450e224a24521837902461ca484b453d83be0dd41b78bc90022188c3108cb0871704bc04581e108220754308860b0c0a187c2f584250832077c1c589ff14b6294c52887a90b922d240cf8a4f1012202c3ec87cf1136228c30e853d0af6168452b87410e861be452c438b825e022c0f0841103aa1844307860b0c4618841ae81df06ea0dbc1be8bcd0716186448b8bc9124b0624008461986de0df43948bcd06ea10842088cdf001e03ac0c481f30c3224949388a9b0e162a7a492cfe304a62f4230cca8f15624a24551438b83be29ec934926b24da0ee41f38bcb0c310c7e41a802f00620c7c1c5890d10f305f4008438b863e249420083fd07f20fcc20b83d9106a0784019802f017202ec0ef8015002600b41c5860f02fa06045348ac3154a29ac5498bc915761ea43a485f10bb621e431d8abd157e1c341b1878b11ca1f6442b840d076249ca55ec5910b162adc5a48ab890f317c43d484ed09d22af4559869b0b8a1e3447287d910f21232939c1e914bd29a6275924908c10e2e49281cf005e20d449283fd002a077c05c83f314d20fe4936840114f61ea4944926b006649cc0168413063e105c0f0801302fa0e2c2c4859524e24a3e39490030f8b069c84b438b94f649b4059838b0f8a480494584f10e1a213a945d225250f3064393484f909e3f8c68ec1e90109213e0d390028f8b18ec2edc1af03563f7a1c5c2210e7a194c107431f924a10041fe83f907e6105c1ec883503c200cc01780310172077c00a80130f8a29244ff8a5b148e291452087a90766024c0ce8a4d1012202c30784eb0fb21f3c4278859081a0d8c18f8a57071616543a487450c76294c2ed8a588f8b249420083fd07f20fcc20b8413081e0f6441a81b5006600bc05c81df002a004c68e920b0f8a10041fe83f907e6105c1ec928aa417282c5618aa515261ea41d9819d1012202c3ec87cf109e21642068363063e2afc1c587410e921d1455d8ac10df6176c3be47c5805e02cc00a8013005a482c2c485950e524a1c07b80eb01f21f149328fe31fc23f742a4832b15354a1e2c780b3002a004c016812724924a1a946c6d90e4d4a2e0ef80b324da49cc53d8a6924d21ea41d9819d1796202c3e78859081a0d8c90081e90102165439f831706123f72900cad7012629da68ec92508020ff41fc83f3082e104c41a81e1025e00cc01780b903be02cc00a80131a3a2f2430784eb2516162421f856b0c7603e49004bc997922b0a945c1b501660054009802d241616542c78729025a1f14943cfdf24cb4a1c04147c58882083c3e2524f88ea46ca924c42f0021482e016920aa487134c26c86770d7d1f160178031002a41f43e29096a41713ac9038464a403049490052078882083c1105201832e17648d9c0831fbd34760ef926d14d249a49358a5d86be493a492c83503c204bc019802f006202e405d81df01160054009802d03aa188431186250c0a182c3078611124a05f40bf8a5d079a10b468e8a4914b6294c5288a4d148e1ea43a48b490126293c5208123058a295434c909308be426432692069a3b0f3421682c108ce49ca66fc011196310bc23247298e5218fc3964a5d94ba24340084c1b86b22f6e37282f094bb2f6c0ef8a5d24e62c34545cc1b178529760ef8a8b14ba0b049358a69251249b460d835506a2194c656cc190e49306e1788c198c8e004252ec42d035a06a47ef4925825e022c0f081d50c22182c30286250c3e17ac41a802f006202ec0ef80150026249452e89ff14b6294c52887a90b922d240cf8a4f1012202c3ec87cf1136228c30e853d0af6168452b87410e921d0c37e8a4714b20f0c3be4a5d825e022c0f081d50c22183c30586250c46188441a8033005e00b452e8bdb8f522f345458ac294bb00b40098015017200bc019812f106a249452e808b03c207543128605249602cc040819701d63f7a5e5c1df14f649a4936819d07ce0c7c9214b178ca21cba557d2791011297604581e103aa1844307860b0c4a188c31085eb03be0f0c21682c7058249cc53d9269151629741de819d1012202c40787d90f9e1f4c4728859106e091c1118aaf24da0b7c1aa83510756194c3708724955f0f9c9389203081a09f41b18a7694bb29740498a60951711942178b16924b04bc04581e103aa184430586050bd620d4019802f006202e405d81df002a004c0168bcb179a249452189ff14ae294c52883b9183124960178835025e022c0f081d50c2200b40098015017602e4018803317962f3430586050c4a17ac0ef892517b6003c07b8aaf15152f363d487ad15e52abe097808b03c20754307860b0c46188441a8033005e00b45e1835506a249cc3298bcc955b0e2416e4a8b83e649241d68a8b07a62ab49448aa3153e281c55083e124c92ab65048aad15222ac4557836707ce4802545ca89140a2a1c5458c198b9206742bd8b1897c71f5c4564bdb811604bc0f081d50c4a24945ebc605032d2f461528201179b11342324bcb825e022c0f081d50c22182c30286250c3e17ac0ef8bcb148627fc52d8a5314a20ee40ce87a90b9220244058b490fb21f3c527889b114614f42d087410e921d0c5238a5907921be637c877c9797022c0f081d50c22183c30586050c4a188c31081df124a)) (q (ReplayFast.packedGroup 6 0x235a21fc4eb0306337a1dec3af0e9229a217dc1e3078e0fbc21642d789d610fc22f427b81d604a2123c1e3025e077c0b9922902f2047408f81170aea18a431885990b1a09ec04781b705ae0b0451f83bd05f6091c1af836719690ef61fb8a8a848f0bec1de82470f5a348c09c8cb4947f0f1c1f89258877b327c09c8cdc85f731b409c8c7885af077c1c58c3f1882308462383670f5a152c5a485cb188630ec23a81a7093d09ee09792290b1a16640f18173023e04740bc8ba1173e2e3c5d281a906ce1eb413d8b4924b22e8c1ec81871732091e1d78b7682eb0c7c019802f006202e40ef80150026091c1ae817505ae29245b88b1106ee0dfc0db8bc514ce2fda16bc35d06ea0dec1be8a7f1456282c53d8abe82eb091c210841106ba0c7c01780310172077c0458015002600b416b8175143e27fc04781b701222904526819d163a0ecc1dc83bd148e290c51f836d04662c3a0cec4eb084a10843d487af14b6295435d86d482eb108c1ae812f03be165c1bb837106fe05d40ce81b701220bec27580eb19bd0bee5e38c0314ce2c4a0cecaf716d62dd45b683b90f5a0674405880d0f9e1f4442c884b081a0c9417d42d7848e0d7418f802f01720054009837506de0dec1be82d7173a3f7c059808b0ff632c6210841117c3085c1524b9d83be18645ce808f07c627f45128a6714712e765118a0314ca29dc53dc1b714cf0ee43d68b1c8a7b024c0488a2285af091c1bd83751739091e18f812f006600bc01880bb03be0054009802d048e0b5c5248b71162248a40dc85750b2616645f98bf70b9e1eb45f042d7848e0c7c097802f006202e40ef80b301160054009802d02f2287c04781b7037202445208a4d05ae14f47ef4a5d87e210b229ec02d025e05e450f8a4d09d624340418a5d148614f420a841707e20fdc0ca8a450c02176409c863b0b12294229ec08107960afc041853d1fc606540c887fb0bb211d407b80f905560c642e086b90d6a297e36d864894bb27fc00a80130772067440487d911ca297c1f883f7148e29745224a5f81020afc0418a4d13fe0054009853d032a291c0c886010bb211d452e80f701f2135c52285c10d661aec1aa874114aa296c38487af0f1521f63e9887d09190bfe15f826a85af04bc0bc80eb1962049a123c31f025e00cc01780b903be02cc045801500260b5c17f8a2b1416023c0db81b9012229ac55a920114f637046df8dbd048e103c53342478582091c8d9842d14be09441e282a503fe2c3253dc917002a020400880f714f62f445c04a7b9416005400981e914f62f0c53f8aa514ba2a4a900ca0b173a46cc207841707fe0fc41fb920aa367091c93942ff8166005400982ff23664802927c8650875492e300863aa3670b5c18f91b3005a00bc019812f01d6049c0c883f119620c861908abca36746cc17f80b3002a004c900c1e901023f7a8d9c2ff05ae0c7c019802f0166004c0168bd123664802919c5ff0c7546ce16091b2a40f1edc931520181d6049c097832124022af28d9c31323654806275858f08cd46ce6e68dd108593f8e3128627085938ee2ef849e996313ac2c78cde97a307a404042ff85ae0c7c01780b903be02cc0458015002600b45ce81f3058e0bfc71d83f107ee06545e88091196246cc41ac60109d611d441a4e3b8026005416b8b9d03e63f7c5ce8015058e099c1318e3b1c7a10b2658ca0f15062a9c52e8a9697a327f45138a2914ba289253dc2c70a791b5e3db86d685ff004c00a82d7173a3f7c04580b3025e0c7c16b8b9d05fe03e401681f3005e00cc1908abd14f613ac0418bd1032a18042ec847509a6135c2e084410cea1e5c35f868909392f46059812f063e0b5c5ce802d03e600bc0198321157a29ec16383ef005a481c9324a7b802a004c7ef82c7010614f40ca85d908ea13ac133849c8a7b00545e843218126024491942ff85ae0c7c01780b9002a004c01682ff0a7a2e74059808b032606441fa832109d64924300924f09a50c8619087a914f50bfe16b831f005e005400982ff05822e740c881f317a30f147178e2b08590bfe5ce8193032207cc1e282c705fe37046de842c85ff022c059808317960f143fd826705fd2f2e27892490c022f2623a84d285ff176427881df24d249ac1dc819d101a1f4442582ff05a60eac2df849c973b03ac0924b8187fe0fc41fb8bc8957b28bc0478a6e86430f640ef926924d60c841dc819d0b2a202c90087cf06ce2ac642c840c94cf0ffc1f883f724162f2241ac221053e135a407c139152d0c8620b841307b2077c934926b0772067440587cf10b210341af836724da480439e834b0441091e16083bd033a2024405880f0fb21f3c3e988e510b220dc1238223054a0aac0ff86970d762a4c56187a924060c842064619944e023c53342d7863e04bc019808b005a07940b992290c4218c42cb82d701d620d430c8010906b03ac1c5853d87e2064216bc02d025e48a42c9863303ca05cc18f8031016603ac095924b010214f40c8838105ad1866217843109a50b5e17a8013000a08541838ff305ae3faa29ec1e502e648a42c9925901d60c4c095438b8716024c0488b8087172e740478c3c863f04bc019802f006202e405d81df01160054009802d03c220d418f835d082207542f586050c1618441c5817f02fa14f452d8a5314a2291c3d483e10e92) (q (ReplayFast.packedGroup 6 0x2ec0ef808b002a00b41238173143e292404781b7037202445208a4d03d60c843d387b30f6a48fc52b86f3111e293a190c90d06420ec452783ad0b1229445a48a6514a50ec61e684eb03c6178c2c7863b0c0e294409c8a4507ee10b415f81ee83d704bc52181eb0f4e1ecc3da923f24ea295a0f5ca43149213ac48681e3025e0c840f58a4f075a15d431085890b2a294452b813916920d9c5228a530a960fdc2e685cb14b2292c1ea8475085a134c26b84410d6a0a3432483590dca0d421d6ca4f09d61be416b8a53169229420f5ca490b1e07aa190c4eb0f521ebc52d8a550d760b1436a41eb949213ac0f185e30c76181c5288139148a0fdc93f81ea82e7078c09781df02e648a40bc811d023e15d431985990b1a2dc45e28bf317ee2fd4047836702722edc2a58bd50b9a0fdc5fc83d503d710b415f81ea848f05d40f1831f006600bc05c80bb03be02cc0458015002600b41238321122e28ac04781b7037202445358ab505820eb41e685db085a0ec41ff83f107ee15d45618aa5152604e455c85870b162adc55f870d162e299455d45db8f4e1ecc3da8ac1157e38bc091888f156d0ec61e682c103c610b41ff83f107ee2b0c5528a9302722ae430385db157e1c342fd8ab70b022c5c55d83b10df117ee1e681e30bc6048c31d81b309d234722edcaa503c617ec55b85db0c760ec62748ab324e60ec441c45fb879a048c37e83190e7603dc2dac6e505e50eb616081e314fe2e041d6842d0f4e1ecc3da8ac124ea2afa1d6cb8105820f1c1e883d515821eac58681ff054a0ab435a823e864300b40098015017602e40178033063e05d412381e3025e077c059808b075a0f342da81b70372024419085750c6616242ca858f0bf60b04407842d07fe0fc41fb872911ca28b454d8aeb155649c458b8ae5106a213a516c3ff07ee1ca45e682c102721f045518a9f106a1c2c42745fb811e077c4888a7314ee29c43d68b4914ca29d2190c091037206dc0ef83210bf61e9c3d987b50de628b416b8ad715b22b44447c581111d28b654587b50f621ca45168a9b15d649c45b54a2d8f6a1ec409c8aa316da2a7a472ca9902722b72379c1231c5d17ee16083cd03c610b41ff83f107ee17ec5e686f305ae2b6c5538a9715ae1c3453d8ad10b022c5c56a85dd0bfe18ec2788ac50b961f1630e88a30f9e21ec24646f3879a078c160842d07fe0fc41fb85fb179a203c27586f90de61f0454d8ae715d62aac56e8ae50b0249c458b47c182722a645a48a9c8de7178c09187c1033117ee39f86fd0de61cf437d82d70e122b6456d8aa715a21eac3e243218372023c09781df0642244416b8a7314ba29c42bb85fb0f4e1ecc53c888f8b9a215e30e888f0a3d17ee27586f914ea2d243d587ad14f229dc37d873e8b6b0f340f181df016629a41608a8b144e16d431985890b2a10b45198a3907fe1c3c94745b58b6a299c51745b59516289c2da87a70f621ecc3da87b7147a28ec51c8a370bf60f9c1b1870d0d32480c47287d910ae10341df81e9144116d65458a2705820f340f1842d07b20ffc1f88a3d145217ec2da8a3f14721c3453d8a310b0228b458b8a350bba48ca58bc7a90b861d24587c61d161e1e2a53dc5e3024629ec94585090a5d28fe3d4873f0dfa1cf437d8a310e1228ec3e2c3b50e8a173451f45b5879a078c160842d07fe28f43d483d91516289c51987110de628e4394857b14f628c45a48a350bba28b431d85b5109e1f1424f4a2d8bf61ea427884f7145a28dc2e58699162318749018b0fa4f2228253dc123212d1bce160873f0de61cf411082010e5d29a648581df0642299c2c485950b1e28cc51c8a310f5a2d2451a8a65830a004252ec5e3024600443e0c0f90a5d1be60f18b16875b00b40098015017602e40178033063e05d412381df01161be40db81b9012229943e085750c6616242ca858f161e203c54582c103c629a454d8ae706be1eb4944832d15560eb452e4a698582078c09c8a9f15321eb41b38a7b169210b42a58a9d0b9620d454a480f95a62a2c40747c185822c443e084eb14d20b5c5458b1c96eb10cc2b54b1d83c62c7454d8ae70f5a4a2455583c707e210b43d8872915d61c345b54b1d82722a7c53d8b1d0f622a8c3948b6d8e162dae72081a71bc52c760f1842d07fe0fc45518a910e160ef454e8b178bba492a53dc3670f5a0eb45bb47c18582078c5458a9706be2c5c53d8ad70f5a4a2455383c7085a1ecc3e08ad8962f0ffc1f88adb25062a9a588ca8305ae2c3e5438139151629f2534c4eb05821ed439f8a7b05ae1cf423286d907fe0fdc58b4a65811e04bc0ef808b0642299453385750b1216542c78a7314ee29c43d683671692152c53a85cb14da1f9e0c28bca8f830eec5bb43bd86ce1eb41de46f9805a004c00a80bb017200bc019831f02ea091c0ef8a2514d209b416092851516289c37c8a7b14711be60ba81e3063e00bc05c81df002a001400180010f5a0d9c94486f91452027c1e387e7085a1f043d987f9147604f41dd8bce95170b040ff82208df30d9c3d681e3251228a41e3842d0f621ecc3db8a3d147628dc1f3870d07761a6437c920494f7078c3da927f085929a6512812f03be022c1908a670aea16242ca858f146628e451887ad06ce2d242a58a350b9606145e58a2c94cf13ac2334a3f8f161dac22fc8e511ce) (ReplayFast.packedGroup 6 0x2292535c76f11c21f5440881a094d3239c40a4a6788ba346a531c16b144e0692530c717107e22e646688b894bb08640f84a5b81ce1ed43d987b10db21c9439387010a720c6c17a8a598a0246e416c4a4f8f6a1ec45274a579cc63b84212841706aa3dac195884e94ab1ed43d886510e4d294e3da87b1084a105c1a883530db21944527c5670e49293601581fb01ce2926410919f05b1291e0b680e902b529060758010947f3cbc7ac85451ed528b6059803e9457167c39d49f19dc23dac2128417148d23164628f0892270c5c0f848df8cd63042462c317145521263338bfa90732bcc3878aea906f119c3328d3290631c3c6b847ed8f6e1ed43d88d85182219ac69647d387560642273ceeb23463a721d6c6370c6611721c3c425082e03c41aa42fd864e213a061c7b50f62350c3db8d4114821ec43da8d430f6e350406186651a2906de3da87b30c6618b438087070dba14ba061c3ad00c21ec43d98d450f6e35040db802d008e27c40ef82bd09ce03143f687cf1066030c64481e912263072061c7b1036e01245678047018627c215cc0fb002106de1d680610f6a1ec46a187b31a8a18cc2158425036e27c415c8b55010e17541e081e919120d9c17e80fd0202292217ec1db24ad0ae631b84290856035c04583ad00c228fc3d887b31a8a1edc6a087a70c66109403c8c1d05720efc6c78f691b62092c418883703e61f643e98317102a237c0bd8e3d0ede2b3c0b186131cc606f40e28baa836f0eb40598d1d0f62077c1d680610f6a350c3d98d450c6610ac2128c8907760d9c0618acf02f603f4180884b0fa220340d3883916a9030e3da87b11a860d9c3d98d4507761edc6a082bd03be25f43d38425082e1614061810116aa06dc3e7884911b20bf41698387081a216c3e888c50e661c240c1801119d603c416a8355109d0e1e3d887b31a8a1e9c5168bab02fe06046758d3f070e171c3b54a2d8f6225f41ef8a2c836f1ed43d88d4306ce1ecc6a283bb0f6e350415e81df12fa1e9c42c840d03060044675817d07be2eaa061c7b50f62350c2c283670f6635141dd87b71a82139c15e81df075a01843d386250856105c18088490f9e1fb440088590186059c206808b025e06dc0ea8baa875b28fc3da87b11a861ecc6a287b71a8218cc316842b084a107c33286671a2a2ff452689f103be293c0f48c8907760eb40d98b5514a605ec56781011c79294e1b3802d00922b3c2c2810102d60c049378800875b1ed43d88d4306ce1ecc6a283bb0f6e35043338bfd0cca345407e830110921f3c40083ad005a0124567858502d5294633c9168949f1ec43da8d430f6e35043328d150cce2ff452689f1147e18b4215841f183a376c7b4806b16aa47cc0d94a4d8c6e10ac214804701b1292e1d4875c949305ec5674a479d2629161a98a438652213a51fca3f0f661edc34a87b10f6a350c6a081e91483199c5fe4a3f8f661edc34a87b10f6a350c6a086370c6628ac12a861903e228fc10c866508ce345251fcf711d861ec42148417054e3a6413c8c4a945b060c6754a2b8f6e1ed43d987010c861a32513c80b11b6200248dc2670d1d244e1df824a921b03f429b48e581e20042465c8db11b1223e31b842b085201f406c48078fae201a444c7b50f6607a4380484f8f621ed466c87b719a920e62ea81a4906b3dec76183891dcd1b168ff88c28d871b1431e86c2901f18b4215841f01d606ca3f3c6e9074e1f6e07b82f28f83017423747af9e7e12b47bc47ad8dbe464239dc3890df3039c8dd46f39e1a3c2430cc7b70f6619b434645fb8a0a176e006888911661f0a2a5c18f0021113632586bc877b1edc3d987b10cea1af431f875c876f0e9c0c843b18c9a05ca1d6c6370c66119a1aec8cb0fb50cb641291d908750c8619391aa863f03e400842d78b3e140a0dcc38905b506763db87b30ce61a320bac3e306be10320b9c42f089902e658c81a4806718943d89242806300cc0178031017202ec0ef808b002a00b418f817502e60d74212824705ae287c524808f036e06e40488a41149a06741908a4f075a15d42c4859514a2295c5a48a530a96172c3f38a4a864313ac486842503c6178c2c7863b0df218343038a5314b6294409c8a4506e60db452b8a430e160ef40c18a4685af091c0ef808b06ea0dbc1be83210bf606dc0dc809105ae245c55f87ad03062c3216bc37d06de0dd41ae82d70c32176c1d888e515362a1c5738581065a0edc5318cb1075e08cc55545db86fa0dbc1ba842108220d745418a9715ae2b443d6858125120cb455383b70bb6298230cc5390272239454b8a9f0b02152c3d685cb0f821f9c54a42d786fa0dbc1ba858f0c321bcc16b891f15362a1c57387ad2512060c55546f386fa0dbc1ba891b15062a5c56b87ad2512060c55346198b1e178c1be836f06ea10940f18139152e244c53e8a9f09d61be431d8a9d0c1a2a8c38583bd03062a422fdc37d06de0dd40ef8a25144e28e43d69289087e2dba2edc23317c110fe485818383060042190c36f048e14f430c8abd0642023c09c8a6b14e60ec62c482d68643091c29e8abd06de18641be8375084a077c5158a2514721eb49448b6f064228c41d8858914662d240c38a34876313ac16b86f914662d2451a43218a7a2af42c7843e848f0dec0f5c37703e105ce0ba831f025e00cc01780310172)))) (q (q (ReplayFast.packedGroup 6 0xc2c2c080bb06c6213c0a1c3550db21bfa05dc42b084a18cc0bb8e69082e1ec43da87b71b0a1e9c399870906aa213c1f486dd234102de06087b10f6a1edc6c28637085610a405b89fb0dee036205bc7b10f6a1edc6c281bb1ae215ec45188170f66361c2ea81db01821e9c15b840506d20d8c608884f028605240b68bb30bf218740e180bb016e364a15bc7b10f6e06ec6b888c30f621ed43db8d850af626543d380110a621cca0a1c42b084a18cc0bd87b10f6a1edc6c2857b11461ecc6c385d503b626543d380491a5a139430e85f91766050c00841bb8f621edc42c87b31b0e0f040ed87b51b0a1e9c0a5814d1766213c1b183e5081a1ec43db82491936205c0ed80c10c6e10ac21482b713f6035404581ba856f1edc3d882bb056e30440f48c1e849320043d887b70f6a36141248af1077e15ec2c08d711ace2a7c319842b084a051c08c8176877f1ec43db87b51b0a20041248af106ce230c4ca87a70c6610ac2128733077e03f40bb853100211bde0218045109114c63d887b50f6e36140a381451ae21c3c42743bf8f621ed43db8d8506ce1ecc6c383c10baa0ae60ed830110961f4440681a084930d9c0ed85850202059a060c7b30f621edc6c387b51b0a01845498af103ba16141b583bf1936030446f80c10f621edc2988bb315262bc40ee8995030609240088d0f11ae06141ef87d91af620542f981be84931ecc3d887b71b0e0efc64d83bb132a1e9c0c180111a1e06146bd85c70e8e1daa060c7b30f621edc6c387b51b0a0efc64d853117662a4c578836b0b0a01844ca87a7084a105c0978135026635c442780c106aa1c24390873311861f3c40582b916ce069c00880f90e02092215cc1dd0baa04040d240c18f6e1ec45498af10a622ecc09a8d71025e03044ca86330c4a142415c856c877f0efc3d683bf0f621edc2988bb315262bc44ca801101e60b8442d45098f6a1ec432983450dca1c9a1dfc3bf0fda1ec43db80c10f6a36145498af106d6161403087b31b0e265431b86330c5a10a420b846708ba00b40258655018e08341058aab100a07bc1298079055600445b385d50782298c0818d670dee14bc32485090d6a05ca531c1dd14c520163d887b50f6e36145498af10b0a07743d38425082e03f455988050e120d52555c7b10f6e0efc2988bb315262bc4212841f06322acc55587b70f621c2407e87b51b0a2a4c578858503ba1e9c31b8633100a2124016846695671ec43db899523792aae212841706aa216e42781331cd10efe060821903d20efa419c0f102ad20c63da87b125190fa63d887b50f6e361431986251cda15b441843bf8f661ec43db8d87183e0efc2988bb301821ed46c28a9315e20dac0ee8061132a1e9c31b863308ce34b453c86550892216c0ff8c6907d20ac4125c40d10b21f3c419824a90b71ecc3d887b71b0e0efc2988bb301821ed46c28a9315e20dac2c281dd0f4e213c107813307ca2aac4fd82b7007210340b4885b1007231c4014aab8c6e10ac21480a501ad14c63db87b1132a14c4362c0f7002114c63db87b1132a109420b85310d8a2a9e1aa87c9829e0042362c7b10f6e265400887b10f6e1c243da8d8515262bc41b5858503ba01843d98d870f4e05f45b385d50782068c36287328a6303043d887b715262bc44ca87b50f92194c39386d90dc62904124c7b10f6e18cc3168425083e0c6429882488f93213c3d887b7132a1f2400848df96ce175408081a5144e059a3e4c7b10f6a1edc6c286330c4a1f243878d7102a203e42b647c98f621edc5498af10c66189407880f91cda15b43e440c18f6e1ec44ca88e50f621edc5498af1132a109420f80c1002203ac46f87ef154b03dc18c47ef8f6e1ed43d987b10c66189421284170f5a1fbc1a886ff109e04dc6b885090ad629542b648df8f6a1ecc55280f711bd2a9638087ef8f6e1ec43198625084a105c36c86dd06b215b455247c9826e35c2124cd671c7e326a060c7ef01821f243db87b10f6a36145498af106d616140ee82488fdf366c72287b70f6210a421282210fdd1f2672287b70f6239243e48deb154e31a48b584cd0d852a9e7228e490f9237ac3d887b70852105c15384cd0c9a1af43368e628fdf084c60847c98f6e1ec42148417011609dc1528c68818339143db87b10852105c0608deb0f920a945558e488f931ec43da87b71b0a2a4c578836b0b0a07745538249805a05a440087cf1066088c3d887b700c21ecc6c38253183e0efc12440c19c8a395c8ba8ab304da2a9c04587b10f6a1edc6c28a9315e20dac2c281dd00c200b4063816913f6012c02688030422113c3e881f90fde208c06087c909be21ac21c4ab38f621edc6348aa701161ec43da87b71b0a2a4c578836b0b0a0774030802d018e05a44fd880305661f443f780be955709dc6344aa78c6e18cc2148425044211943f64aa59ae204dc4274aa3834e049a549ca9301e22a7e3db87b1153b26540084a9784fa3a5a549c7b70f622654008842b084a18cc075817691932c640d1480586d61ccc0b588c911562012548cf1b0a8a3c02541ceaf1e1a09e47404a7b8f6e1ec432782a10d7d06961e081a494f336a422a8ef491bf3b9c74c8425082e39a41a882fc90931edc3d888490cca237a424c7b70f6221246964a778f6e1ecc3474a7594d22282539c0c709a529c630e8803118e) (q (ReplayFast.packedGroup 6 0x39e476b8eeb0056030c239886f119a219421e89d513db151476f40c38e921d1c06149e78c7e109420b80f705e606640e2835893bb18b431289d50b81276e3da87b1016e197432c8c1293ab03e491249c1921a35543a28d52932b19746bb490d8f661ec46778cf50e8633ca46fc05f231523663d880c318c61d1c61c48c58d3227740488b8a918718dc312864f0caa134242dc6370c4a205426b4859863607f2425d1f9045d1a7634f869d016d20e64ea89ef0132270241bc837138e02644ed48378122024c5c4481b8d1e3dba40ac63d0c6e1894405864d09a5204661e8d1b0d36345a406c38b13cd202e3db87b10852105c36186bd0c9e0a920d9c6350c520f340d9480585920352400c6030f491fc630485688fdf30a48cb8c5a8fdb45c411547d988660664289860b03a9118e27d82d101ad1186230863108c51f5e1ea877e8fab13a45e447d189e2176431d47cf89f203523b5c1e303650f7e164826a857b0f043b642b78b8e1eac2f981d9076a1d1c1ef82b70ed905360a683710ed50ac633686c68387187453a81c282eb0eec3d582b102ea0af43d3c7ab0b9a1dba077c6dd086603bc29385108ed716340bb47338dc21d72196c32d03f517be14982408a631944298457b8ce64702061c0c31e2914c6371918087cb16ec2b4436391561fc2061c3e50c5a030c3d987b10f6a265c319801101f205f407880f7176a17bc1b140c38f621ecc3da8d89016e18dc31988370f621ecc2988c9d0f6a362405b86370c6619943338d33182a11740238bd1018514c61f282f5036d0f963d887b3132e29021b1c7b30f621ed46c486330c4a109420b856d06aa35d4427870f027239b20d2c5d507ca069217ec55f02b1030e06187b70f660bf434a8f0885fb18dc316849f094a19c453b40c3885e1ed43d987b10f4e18cc31686250856109420f8a410366004407880f90ed605dc17e8a1d15e62bd42ea83c10ede23643e788c30fa2213c06183630ada2bac298857b0e651f462178a41002203c407c87d08ed710bc520801101f203c43d687b50f66109420b8e4d1cc21f54427835506d21daa3eac7ad1c9a0c6c06191b51c8a195410681e9036d0bf620f87ad085e290400880f101f20bf4316842b036602dc3da87b10c6618943e8884f018604dc2b68d7316ca04043338c9703d2301a3e8c7ad0f6a1ecc319862d084a105c1aa85ef8db214bc37f42fd8f6a1ecc21284171c4e388471c82fd0caa17bc42783550ed71b6437bca5b0a2a1bfa2f7c31b0656030c72042fd9c4e294c17e8e248b0b17541e08a6a8b031b6432445318f6a1ec441c440586b20fa60e282ac86d703c42b642bd9196216215dc67109490ade47181c104931f5c40d4121816e1ed43d88d130cce2fba061c6d914a9030605b87b10f4e27b45a68ac319ce31fc0ef82bd02024a2205bc0c10f621edc05b8b67101e2a7205bc0c10f621edc31b842b0852109420f8417016e04bc09080d924b227ec5788249018601b46c981631b8223146ef42498c6e030415d81bb8c5a127a090c2bb018218dc3168121093e030a090c1bb03b61ecc3d887b71b0e17541e0802d080a359c12481a302422bc43da8d850b0a0dac0d08101193602dc09780c1132a18dc2158429083e01b403a89fb183e035415b826b0f5a07a400887ef0526082c1b48206856f1ec43db81db0f66361c2ea83c1005a10146b38249034601d460f848302422bc43da8d850b0a0dac0d08101193606ec05b812f0f4e109420b868d0ede1eb40f4863d11b21f3c46187330e120d54427820d06560cbc73c41bb8f661ec43db8d870baa0f0401684051ace048457887b51b0a16141b581bb0341092640887d511c20ada0d0c1db07d1048605b812f0f661ec43db8d87078217540ed87b51b0a18cc215842502ee048407e8c9b034220343e8884b049110163d887b50f6e36142c087b31b0e02dc09783c10baa076c319842b084a1014578817701fa068440683678fa2224428f42bb816e04bc3d987b10f6e361c1e085d50f6a3614319842b084a0d9c01682bb1ace1014578817701d62a7a202c58103b60dac08183e982d6289c0d042bb8f6e1ec415d8d7b0b761ecc6c383c10baa076c3d386330c5a14bc07e8a6a87cb20443ea88e10edd0d9e3db87b1057635ec05b812f0182265431b842b0852109420f841701b249644fd8af1153e03dc0c58bb3026604d44278d7106aa0da439086490ce211e46ac80ab0122383a15dc0b7025e1ec43db89950c6618942158417057617bc2f985ed1ab22ecc6b881d509820c7c2b542bb8f661ec43db8d870576343c3a383668577166c15d83e501ee2a7a1f2c7b70f62265420f8417075619fc23f80c10c6e18b41dfd1c109490da6212841706a2194c1aa436788d21ecc3d887b71b0e0f042ea87a70b46226c3ec88d70ed50aee2cd8469016e04bc3d987b10f6e361c1e085d503b618cc312842b084a105c3a083a70cf6168c3ad889b0dc21b9c3ec83550ada20244278d71034204dc07e817715e102de05b87cf11b20ade3d987b10f6e361c1e085d50f4e1dba124c367060106ee319862d121902ee0ed81a0816f1ec43db81db01821ed46c286370c6610ac2148801016e2bc42c2836b02d200b406c89fb0072119c69640b78f621edc1248c9b11861ed46c287b30c6610ac2128417016e05dc0908e691ace) (ReplayFast.packedGroup 6 0x2e2622e8c48957716ec55d4a6b8c823de453588e506d129ae5788a6a95af3dd431986250ae22b5a5c0cc5b1776199c62c4b778a9a2daa5b8c7b50f6218dc31980b71a26199422e8ce696df1a743db87b119e21a6c67a4b6d89821204058818b002120be417874f10aa23525b5c43d16cf003443288cd0f75230e20b842506a618f43db87b30f6230e461b8c230e8630c423a868d14c5206e3db87b50f6230b461c8c351866308c38686991ee91f36327864b0c9a1f34562881a8f9b1c3c4618ac50f992d96466924e94eb1edc3da8a7519a232cc3338cb48f9b18f432084c70902193c326864b083e105c1d585bb15e21f347228ea31d3a3a1c73c832b16cd1f36327864b0c9a105c2128353163a2d943e68f3f07123b5a3e6c64b0b361edc3d886c304da1f345b3c64b0c9a18cc31285690c9e105c21283530f66213c5b283890e8a3bac76f854519911f360158f7d1dde3d94194854501ce1f340fe4b658c9e19043db87b5085210946538ca90cce19945e98c9f002208840c5804701552c762738329065e39324f3c3292355230e327864d0c96109420b8def1c06469446189e7163321d41ac49e78c9a192c3278def10ea279a568c65b17ed29d63db87b517ba2f7c3328bd493cf380c8d28e1b0f6e1ed431986251bd615c4197854d198e331433386650659230e6f78e1b1c3a1edc3da8425083e105c1d58df706a60ca41c48ca71952213c33386650e160cb243ac64122fd1c3e3da87b10c6e18cc3878df31d963adc43a8ec114ea195432988c31d663b1c2568785016e279c6ad4a759d823adc31b86250852109420f841724720a9c53a86511d66134425689ef158a39243db8429084a107c20b923d06d20c9c4278cbb184929d676086411d8e1e143628a459d8e10a420b8425083e48e4522923c90373b1c2148417084a107c40d923890eb1904362887493b733145ec8667198d21d63258ec70852105c212841f0c9e48e4326881b9d960eac91e835306522bc44278eb31d8e1ecc31986251c9215c42a68ca30e8a3322387c8750e1e381c7aa8f4b1036195432988c31ea21e1453a8aab0402276a555cf511e521ec4319862513de39742b8854d18b929d67a88f290f6218cc312826d0d3a27bc72e857114e9206e43a8f4b0c6e18942148417054e3a2c13c881b0ca213444f78ac51cba3d5420f841707563b6c1b48389064e308a40dc8751e963a2c13c8f550c822aac7a8470f90ea18dc312870f0ca61944268881b158a2b42586c7450e8647a2568c429082e21d432982a70c6e189432884d113de1ed43d8863315a12b9e6008c030cca2fc256cc7b50f6221246094ad186d21ca44ea856a94d71edc3da8e971cce3b941c48327194e1964654485b9ef209e4751481b8852105c15387b30f6238747098def1c0647b42568c5718aa1d145358e0e8e1f21d4320885b10361954461870f15a22b6410282010d8a2b9a579c7850d4d2b9e3d886330c4a107c20b83ab15e215c45738ad70f0a04841c48ed71c9a12b453a4ae78f5e2b9c7774af181e24892573cf3f0c6618942b88e7115b715341958cb895b3230c32a86330c4a109420b89ef0ae21fbc56283548fdf1ed43d887ee95a319545688f7c95ab1edc3da8c5318a2199461e470f8caa18cc312826d13de15c45618ad5158a1ed43d8841f082e0eac1b48ad70d3a1e144278d5b0e1e353a56bcf351cce3b942a683890656328a56ac65504da27bc5618ad1a3622b14775838914d63daa561c6250c6615c43db87b11ef23df479f87af1ce21534559cd4f0d36352240dc8751036216a3f7c7ef15661c343858c2695671ec43da87ef109e1c3c62e4a758a9a353a4f7c1c50161206e43a881b0c8227bc53a8aab8d8a10a420b8875054e19043168625084a107c1d5835315561e1446c831f0b812aae74b8ee506520e246114a7590ea10a420b82a7103627bc3208f750d8a1edc3d88425083e105c1d583531dd60e2461c8c3318461a645358a6293df2b144f74a67894e11ca4f7c87513de105c40d86410c5a189420f83ab002203e407885c122c2167c5338e971cf21a741c48a7494cf09e48b58ee5065e152439d49ef9eea09e474e49dda3b607f240dcf791d4609e45558f7d1d461904777881b0022009c0788e7090b71ed43d886370c6610a420b8e1d10b6384c70d82ab0f0a02dc4ee91ed0d3a37bc6ad865513cf199453349dd816e18fc31e87b70f6a1ecc3d88c6b1c2e199c7078bc111121a3a43acef913de09b432688150c96193c02f8ab313ba279c118882d113e21d45618ac581ee4892561c63d0f6e1ecc212841f082e0eac1a989fb14c61a3424191950b3e3c6c55d8e8f157f0ca476f4abb8c8218fc319862501f2144c0cc81c50ae1279e3d987b10c6618941c08389018627544f38ed71dd63b7c2b48545156b35ac3a28d6c95671934325864f1d463df479f802b10362aac777481b80be18f43db87b3065207f440e88cd104e08b4121881a95571eb47bd49ef93de3be2549c7110e9d27be3db87b10d86129c40a864b0c9e107c20b8f2313ba27bc5358a7515260eaa54fc53908792a766c18c0f0cd634aa549c7ad1ed129d65358425082e279c1a98a6313f529ae31e87b70f661a3434784830486237a531ce931ed60ca477049fb8f66213c6528743195527be02f864d0c96193c1c0838913ce))) (q (ReplayFast.packedGroup 6 0x1ed43d987b1085618b4394831b068e07544f68a57004607f440e88cd104e2e1c3ae80f7033206442e0847d17e22eec5db8f35118a29aa5ddc7b70f6a1ecc3d88c5118ae314c62a8c2d0e8a3cfc3328bcc970f030431f838122c62e1a5dbc4b317952e1e8f28ec294af295c74349ed81161edc3da842b0c6e10a46268c5918b62e1c04889d913da199406b804718811f36060808b082e10a415a864b055a2f22140cbef05023cd215ac6330c4a15a45fa8f3b1776195c0608e9d1d8e09dc214841701160a94012863d1016129c15a8bfc8e1f1c3c3e68bbf0cca2eda5fec7b70f6a316462d843d0cce475a15ac87505692fee3d987b11a9e35343a283a319d92a5e54b827704fe3b0254bca971ce92fd643a8bf497f33a1c2a28e8e97ef3aec2a28eb297eb2eec31986250ad2109420b83590852105c060808b054a1fbc3d68e9904ee3b0a5f9d179104d2fc62158637085201ec06a4bef896212cc7944be9874a1d725f2c9e5011e2e5a5f0c5451ec92e9631f87da86d33cd42a28f5c850312bc7a540c18c822e940088be10502195432780c10c8218f431b8625052608f4120818f01e206241b480b10152081c268847f0432223a5f0c28101822f6631f863d01ee0e8c120820505e50a06060863f0c7a1ecc3d88a4b05012f563c28e971dca3d747a5832917b10a061409224877f1ed43d880b71afe199c60642818502194432680c101ee23645ea818b17be1304055863d0c822f7c23e86370c5a063c11f807d077d2f7e316862517bb03e42e04bd597aa2eaa46cc8d91c392eae07c8baa93f727ec0618bde975719343288bdd082e10941a980db01e2139c4278bab1d461e1474e4bab882e10941a984e71756213c3db87851dd639b47b18f51004e167c5ef8ccb07021a6c8d54bdf8f66213c4fd8745199d2f7620b842506a63de474b8f751dca3d2c1948bd901f23d725ecc84f0f6a1ecc2cf8ccf199a1d1438586f897ab13043c74bd38f6e1ecc05b8d790e8a341a140cac505012f4621e86a5115e219a54ec2330d1d197632e8a9c95af1ed432e8ad690231edc3d88810979f1ecc3d88d4d1a9e1d0c6a34bcd805647548b24ab58f661ec455a80c31a0a1d0c6814bcb9eba151c73348af917622ba5e4c63d17692ef63db87b11eea3d447b184ad0b3e2ef25e3d19d08e52f16427869919892b463c2874e8cbb196432e8ad0978319ac6ab4bbd9aa2313a5ddc3a30c7e109420b80f717752ad63d987b1156a33f25ddcb1905e52ed61d182408503190414089d511ca2e725d9c43d10ce21ac45d889f115e208c352865d03f12eae31e91c11edd2e763da87b10c6618945ce470f8f6e1ed43874b818cb610e25b7c1fd0f8f00343e3882285030a0432b49dd8056277256cc417084a0d4c3d98f791d2e3dd47728f5d065215144278cc90e8a216e3a186f8907b105c21283531e6a3cfc79d8e8710b63b5a140c417084a0d4c5d280c1044618f43db86330c4a1a5c14d8241244a03c40c7818901f215c4273884f05020fae15a8b811e750ad65b78ad88503309c6628b9719860fac15a81d90be607041408819115620f25d2c0c10c7a47047074ba38f6e2e8a559c7b70f622acc6264ba3a35632ec4274b9f84da46aa5cec3690ad61ca25ccc7b50f6202dc6b986651a492e3e65c870d1a952e263db87b51ade1c346624b819e5a152472b4b6f8a8a15347304ad78f6e2b5a5b6c547163b00a45b540c181821ec431f863d0f661d6c3ae86410a95139e58e8e4509ce0cac73c40c181823aba54ec8490f6e1ed454e874517d2342c3358ce0953b1edc3da87b315392b667b185471cd92b5e60291cf1a4121263da87b1016e212456c86691a612aee3a791fd0a0929ae05b865918d5295e72285471d1d27b63db87b517011f363338669188d1c3e6328bbd0cd631121f2c8750ad5030656287cd0e1e190431e8429084a105c06086550ca20a9c1a983e516da236620b842506a6384c6f78e1b1bee216e3c28a4287cb194432a86410c7a18cc3128e1d10b63df426087ef090227bc2dd856c8183105c21288d90ca60304578835481831c3c3e6841f082e0eac46c8f230ca618cc3128ad701820f9455d856916e2295c1008b6f0f0a0484535838913da3b5a5b7c6330c4a15a43db87b51e763bac7b18e6d0712151c6808be50cce33fa52bc6330c4a15a43f78b891e763d8c7368547185d0f96214841705560f9470d40c18e1e1f3420f8417075623647918ad70ca61edc319862504da2dbc55d82070ad22dc406087850d363cec7758f631cda0e242a38cfe8183194c320863d0f6e1ecc21586370c6618b42148425083e213c52b868d0d1e125c22e81e9148208640bb876b01b229e40604b6f8c6e189426c8df707122dba56bc6530c6618947098ad7157615a45b8c0f1038a057a535c7b50f6202dc6b98667180d236646c8af106d1236638787cd083e105c1d58429054e29ac79188d90c821ed43d987b10c6618943948b71171230e461b8743186216ec472856a971318f43db87b301860e245c4874518ce318434c8c551dc211d43464b898f6a1ec431b8633016e31ac3328b8896e31ec43da88d90e521c3c3e6841f082e0eac5358f230f6e1ecc319862504f239e41c48b710d3634343a18d070b762bc42b548d98f9a195a1f2c6330c4a1e143f783e511b12e2e07881c50331) (q (ReplayFast.packedGroup 6 0x1c2c8c9884e8e171c2c3888cbc8f7f1efc00643bd8f6e0ef43e6866b0cce345a3e6c7b70f6a355c3348d188e1b084c0fd44458b7612021b5c7d50d1908062dc875a812f275404b4147916622f2060c8b311a1025e060808b0c7a1edc3d98429082e025c32686550ca20ab40a3853904022a5c1b58211088a1fbc74e8ec70046016c0fc881d119a209c11682430d1e3daa222c0970ca21954212841716320d4a1b5c0c1012e19543268201152e022c20b8429055a1944320863d084a0dac38684451d8e202c2588f51090216fc5628f7d06a61f3477583891035111604b86550ca20304045841708521934156814704022a5c29c84250fde11141a9480b8f6e1ed45dc8c530cce3142222c0c1012e19543268201152e051c29c808b082e10a415686510c82109422287ee8e1b030404b86550c9a080454b808b082e10a415684410e1d11168bf83588403030404580970caa105c214864d055a190431e86370c5a08f412082012382094c00884a508fa1c341d4818f17550dae04b864d028e19443208f751eba15244728e66840318f4060808b012e195420b84290c9a0ab411e8641085618dc212844104020884129801101aa1112100c0c10116025c32a84170852193415681470ca208041b5827f0e1d0dae21284171d3a2124388878514ea3a8c9078352840318f4060808b012e195420b84290c9a0ab412081470ca210947ba88490e2229d41d18352828f030404580970ca219043198625028e0044221836b018219543268a970116105c21482ad040227b2221c42b0c4a105c07881d4840303040458655082e10a432682ad152e1ed462d87b718b211043328c40828f030404580970caa105c214864d055a1944320863d085618dc3198625084a08f412082010886088412980d5002206240a384a71185110e10080c10116025c32a841708521934156880b0886205434e870e902b025c22186510caa193421284171eea3a5c40a83531dca0ca453a4815812e1944312863310ea15b2405c2010182022c04b8655082e10a432682ad0f6e1ec4405869d18b21a6462e480b812e195420b864d0ca210947ba8e970e1a0d4c772832913b51c3604b864d0c7a03040458655082e10a41568bb4840318f4060808b012e195420b84290c9a0ab411e86510c8218fc21586370c661894212820104422224129801101aa1c344058147888615b40a3804c90172acc7b8470d8182022c214842b0c6e195420b864d055a18f411e842504a60354320822100221104222c04d0c8210ac319842501e22e72100c0c10116025c32a84170852193415686510c6618941008b8f088615b422288110f6e1ed44058848888b03040458655082e10a432682ad0ca219042128e97077a2b540fb8a7522fe0d4a100c441088a2b5a04bc0c1011618dc31986250852105c04b864f0ca615a410082ab0e1a295c573827d102a12cc79d87ef0406117438748158182025c32786530e1a2b9c1008a5704fa10a420b808b0556189431b84d90c66117456a470d8852025c32784170182022c10082ab0c66189432985690c6e1364320863f0c7a1ecc3d88815050212042cd8af10eba2eec1018ba50e1a1a7425987ef1e751c363da87b11eea3d747608f791dca0e2437c8d050e1a34025ddc6250c6e025c31986530ad2117456b4af18182025c32786250c6e022c26c86330ca615a4214841704020aac40a8281158a1f3240ac6530c9e1edc3da87b11a92353c6a58ab31eea1c343338cb904062ffa100c63f0c7a1ecc3d88a4b0401202e1de880b15a9080604b865304022bc41f54201812e18f440a8241040218cc3128653176f15a41d68ad6973b29040bb4b8f8f6e1ed46a48d4b0cce2ffa5c3cb8f1a9d205604b86530c82205447283ea95cf0da47ba48158c66189404b86530ad218dc060808b0c9e1364320863d0f6e1ecc40a820504661a3c53582810a961202535c7b50f62353c6a58cb90e1a3daa40ac815070218cc31280970ca615a431b80c10116193c26c86410c7a08f442d828108fa12045f5818d118727b404980991389216e3da87b30f62353c6a58d4d15663dd47728f5d1ef21c3442d481597b2025a15acab317f63de204bc097056a2bc45ce470f8f6a1c3a405c69b17810ef63db87b515cd025e32b82b5082e10941a986330c4a15a4060808b0c7e18f43d987b10852025c152881510161f343ae83bd0e520f9452b82770fde230c1c48eea94af2fdc76343bd856a025c060808b0852105c152842506a618cc3128569077a295c1108af1082e10941a9808b0f6e1ed4215862509ce07546628cc717ca19940238cae94af105c212835313b62bc427349db8f6e1ed44ed47cd8c7e18f43d987b1083e105c1d585bf0eb51ca679f8be11ef90f965fc8e9c812f2bc404b43bd81821edc3d887ef0d863cec74e84a7004a2ff204bc3e5056a105c21283530c6618942b480c1011610ac27381d507d6213c060808b0c7a1ecc21586370852309c6648b970d7232e4048809713ca0354394823f077a328c12d87451edd1ca661387b30f6e18f41c082330d1e3b847498f5901ce46aa1f2caf107d6030404586250856105c0ea82b509ce18f4136823d084a0d4c31985690c6e10a45f2825301a90ad6319862507ca030415a864b0f9a2a5c045841708520ab4312863709b2190431f863d0f6e) (ReplayFast.packedGroup 6 0x17047a888d9895a236400848c3852627ba43ac63701de18942688bcf05021a742568e071ea20a4c3c28aaa87cb18b431287410b8218cc2b483e51d1612b45e743e981de0fa48e08f668f871f0c006486b91ca0d521f4c67301de3d9a11bc23707d220f621886c4903b0a4c10743e98c6618942b483e907d60d0c07983a3080b306417943e98c5a18943a085c107462ad211bc0330f5a3a62019c033046e19fc04b8874846f07d40198097107a46bc21580ef0f6a1ec431b862509a208dc1f486430cfa1c9c3928f551e7e3de418d853902aa1ebc4ee826d04fe02c470e43e981de1894019809703ea20f48d7842b0c5a101439985c10852105c078819907d20902399c7b30f621cca202c237075221ac7b74237846e10143398f2e880b08dc4358f2e846f18dc077862509a207d40198097107a46bc21587b50f6210144868381103a08dc32189ef0e4e1c9418d853913060a0413f88c29307381c7058df70b3e1be240ec83d0066025c0fa91af0856101440e890d8c5a18943a085c10c6e03bc2688817050212b45c58e06902f24340618816903b00ac3168625012e07d48d787410b8218dc07784d108561ed43d8838101e2207434e84ad1e8a3b6c07391ab06364a1a40ec097103a23663d987b11302260c3a1898490d718dc3db87b30c5a1a34347885b84b6127a202c033107a03bc202809703ea46bc0778f5d1e96167c31686250e82170431b84d10856216c40b82811716384a42dc09703ea46bc0778f5d1e96167c31686250e82170431b84d108561edc3d9885b0502384c4f782330d1e3d9a42dc0971302192436c8f70907b1ed401980970f621b9439383470e4a18cc31287ef0ad5205e3d987b113811fbe21986c4806700cc3c3c0f908660042202c6731ecd00ce0fa80ef0c6e18cc31686250ad200cc322867d0ce619fc2e084d11e5e1b1456c87ef080a1e1c3948f550f5e2aca3c3c1f5082e10941a98ab5177a27b44fd440583ea105c21283530c6e03bc312867f09a219cc33e86330ad20e0453a87291eaa1ebc535403381de07d43d987b10f0e191c20280330fde292c41e403383ea101401982408fdf07d420b842506a618cc3128569085209b41568b7110b510160078647086203bc31686250852109420b88150b820e8c0cc8241080a0bca3c3c6330c4a15a407781f504461ecc2148425082e1fbc3628353048209b4156808b16e2139c8ba83eb109e07f46518cc910460f843a283b5113e0e343fe885111b6205c42d8f351e7636347968ed71cae1e1c0e080e70281216e8ba81f509ce07f4411889f10d6105c21283530c6618942b487b507d6331c3db8cc50cca10ea3f7c6330c4a15a40fa80ef0f6e10a4212841707460d4c1d4883d15b200cc13682ad16e2139c1f58bc513b500ce0fa80ef075218cc3128569107a2b640158417084a0d4c1c08a9100661e3c0c6818f10b61a7425987ef11b23d8c7758b7101ce139c5d1485b83ea20f431986250ad22b640198417084a0d4c42d815f07d500ce0fa8417084a0d4c31986250ad2025c3db8637094e00cc5b884e707d6276c427869b19892a460fa86330c4a15a441e8ad90056105c21283530c6e134453a8f651dde3df419480e7174529d631686250b8207d456c8417084a0d4c5de8bd50fde213c34e89ed10b5298e05a809c94af47047974a51a2f220fa468c097103903be07786370f62025c3db86790d7a189435f829b09a621d6218881d8c921f6636c872da3823da2215c0970f6a1ec43198625084a105c1a8856b0e590dae1d4876081df025c3d887b70cf21afc14d8a5101de37bc74380250c6e1af431284d30862129c1b58e790856025c32486dd1d3110ae74387b30f623a3c1f280e7087a2194466883f110a1414280859b08560b6c1c080c30ec23a8a215c5150f6a1ecc17a87071d310dae04b87b10f6e19e435f829b14a203bc6f78e87004a18dc35e862509a610c4253842b082e20541d180f71d460dac37585bb05e6144c3ec815503310dae74386330c4a15a474783e5087a2ad4432859b119a221428280e522fe3912077c6790c6e1ec404b87b70d7a189435f829b09a621d45288417084a23441a991a504da0dac79d8f3f1dae0ca40fe881d119a20fc52b85bb13f60e048d580df1c6603bc79b4a578652213c3db87b50f663cb407391c90e8a334c32c8cd686d718dc3d880970f6e19e435e86250d7e0a6c269843110ea0c7c1b548758f661ec41d485bf0ec10dae04b87b10f6e19e435f86330c4a15a443a8a5704662a441b549ed8a8a2afa1b5c8d1012e1ec43db86790d7e0a6c35e86250f662ad41b589ec90eb23447be872910e9295e33c87b70f661a3c4688a3f13db025c3d887b70cf21afc13686bd094e294453189dc93b7139c1f589dc91a318dc3d880970f6e19e435e86250d7e0a6c26988bd0dbe3cdc46886370f62025c3db86790d7a189435f829b09a610c48bf48d1812e19e43d887b70d7a129c35f826d0c6e189414d84d3234a22f437583eb087a21ac44f882303f208443198625176d230e04b87b50f621c9c392831b0a72277245ec4311113025c3244875812e1ec43db86790d7e09b435e84a713ba0ca476948498dd619223f4c89f0fd120962a6843c90371b948bb8726902b1ecc3d886e917d1202e412847310aa21da3e6cb9701222792385c7b50f62))))) (q (q (q (ReplayFast.packedGroup 6 0x10ea46cc01511a32d943dd48ab804a22aa466c0eb034e065a083c001021e041c463c2d90fee04fa462c42f11c922ee423887691671ba407982f2915b1b1c2cd8a66915712bc21e48a787ce49f205cc1db017122961f08b1691471a7c46241a583b60692450c0331505209601488248b0b076c2c2453d8a7a2af244fc0331d5d22765c480b6857b1eac15e486186de2f0a0d1c1db0345067e0ed819e8f171ea43c5478d8f521e323c4c7a90f1102fe0ef80be818b077c062416b83ba05aa0b3c1dd02cd05a60ee81688edf1eac3b747698f561da23b6c7ab0ed9204e430881290ab22ac44e4819915620623e5c8550f95211e42a88468fff21543ff47e190aa1f823fec89f0ff91fd644f87f48fbf227c3ef4897918e225a448c8c711212136463884c90f7236c43d485191b6214244dc8e711351fce45987f28fc722ec3f147dd919a1f7230ec8ad0c3921d6453861c90cb229430e485d914618723dcc8a10c39103642e840c801b1ee400647cb8f9600323ddc7bb0019217e3db80970f621af20dec1d9037906fe0ec81be838307640e047d58c021f52400c7b11001210e3da92668faf1ecc3eb480583ce20123e7c1e70f9d1e9e1dd87a69077025c52740d983ce036206bc1e701ad03560f380d488fb10c423e41d583c2075236ac7b70da91b4e3db86d28da31edc368450f8866143a286c4330a19142e219850a889710bc2254447885e111a224c42f0891144621985108a2710cc2894481886212020bdc1e502f505de0f2817688f710c423d447f886211fa3c0c7b30f011cfe3da873e8f4b1ec43d2473d8f6a1cf239cc7b50e711e8e3d887a28f431ec43d0477f8f661dfa3bec7b30ef91dee3d9877a88c7079c231414d83ca0532418c0971061206e16e84db045d2056206861d17c6217a3ecc40d10c2217a385c2dd0462136e917884289ab198438a442b838a02aa1f4c64d099a05ca1c3c0c701090ad62a2859f056a001c004836b88e60cb69108504856b15142cf82b50016474a15ac5450b3e4612157c4db0c461352154c2a908260aba140c6dd0c9108de473883a833b00ac19640ef81ce1402019c0ef14ae00cc077c6731e1100ce04b819d00661b8c8c64033833a00cc04b87b50f661ec43198625040203bc33e86e10e661d6c39387250702166c18d85390ad60d3c73c86f91d1d03be0ce80970f6a1ec4319862501de190c33f87270e4a15ac1a7823681df067404b86330c4a03bc140856b069e20c43964281856a0672077c6250c6e03bc14084d9033a08040198e971d4639e47478def01ce009425982b50a72474c2cd859f0f1e3a2a1b4c18d01610a06140843111a2067215ac0970f6a1ec43ec87248503067407780970f6a1ec431b86330c4a134411b8293103a0904058834f031215ac65642378c5a18942e0863701de13440ce820100663a5c7518e8f08563a2c2cf84ad13022392100c0970f6a1ec43198625103506763d987b1033a19fc15a82370dce080211bc2b50502067411b803310ca3a8a15ac19d0cfe10c411b80ef070e12041b4836b0b7e0ad47bc4369833a10c41c38281046e00cc1f488d9033a19fc2188033012e0da21f4c9831d450e1e3128281033a10c4077863709b2260c1b5c19d0cfe10c411b8033012e3a8c1b4ca5f1d310a060ce867f0862025c4248033046e0dac75180ef1ef2067431b86250502136415ace1d09660da2140c67f05262ed20cec237006603bc04b86370c4a13444f88281056a0e1c219870b10ea0f947aa8e1d004a0fa43e08483033a3dba394c0f506a91c2e21988d887cb19f44ed4387856a0a04019823713e218dc077862509a21ecc3d886330ad20f9443a83690cfa0ea43ae87610c8e166c1c3870b1ea2386c02e802507d211ca1b4c6330c4a15a43db87b51efa1ca43858d4b1566352433381ff17fd0ad6019823713e218dc077862509a218cc1b58f7d1eaa0ad43d786eb01f60e8c17983430ae239c4561854d102a313215ac23706d63df4140803313e218dc077862509a218cc2b4836910ea1ca415a870b102b07fc5c7436b8cfa20521b4c6330c4a15a431b80ef09a20a4c9078f550e521ebc15a4281806608dc4f880ef012e3de433e89ed01de3dd433e88151dca1ecc3d883691eba039c1f28e13004a0a048e9859b06d50f9631b80ef0c4a13441f249f18c6e03bc31284d1012e18cc21284171d2e3a747458ea3095a19f440a83530e1615a44f6c43313b71b9c324470b8e161ed43d88b868ccb1ed43d880b71ab6199468d4985804a461246cc097084a105c149881d154e02c211bc787046d230e339825b047d21d614084ad1c0d219633f843301de18dc3128445130613621f4c7b70f6a21bc46688650872197c32d8d5687cb025c2128417103a230c1aa42378e8200cc07786370c6618b4312856907d208dc339867f09a217041f28a3f10e908de11b83eb11b2243621888e4846f08dc1f4890d11b218cc3128569130a2ad4120859b0526276c31b863308ba2e624c2c4310c6618942b480ef0c6e0e044c184d90902166c4c289db8f0a3bac7b18e1b01ce270601284b323a526163d88d4f096637dc70580e71575260e04b881d070f0e1c008490d80663a743c291c113e123661f486330c4a15a43a0803301de18dc31684d10b820f9443a83eb01e224342a288d91e89243631686250e82) (ReplayFast.packedGroup 6 0xcc75780330e821edc3da841f082e3c543d68ed307560e24671865919c10b9e4178230836f0b9c78a86710862054c04b8429084a105c53b88bd0dbe1b641f5885f0cba00cc1538a41036e07a44728355041919761f588bd0db21b7404b86330c4a05cc486856c87d715ec0a98429082e0fac25f84c105550fae33887b30f6e1a3423a8741083e105c45e86df075629dc36c86dd08621ed431b86330c4a15a422e8ab507d6311432e42e78ce210c478a82e71e4522f633888bc85cf025c52f415382a619c452182e7085e2222522c84505b9265613f802303f1054e52182e7085e025c0a9884f8ce6192241dc67304b608f20a9c15305ce10bc52180970c9219bc79141539972054c786483580be2c32379c4830de51cee465885c82a7054c17386f7885e1b122afc1e90d29054e3a082e7012e109420b855f0dee31245228153041d1bde20b841f084a10a42af923d1d6e1d0452182e7012e1ed43d987b10a6229543928ebb063614e42cf80e70df21414446884705b20bd437b455f8e76157c78d469da31e20b22afc74105ce18b431285310b821a720a9c3550e82107c20b83ab012e18dc319862d0c4a082c10c8467089605540a9855f0b82066239dc7090f0a3c541738cc914a6213c46284e68def1c0441a469d94860b9c29880970f6a1ecc34e8edb1e8a1bdc7a6469d884a290c1738a55082e20ec1a881f5012e1ec43da87250a720c6c2988cb90f6e1ecc02f873b1eba3b7c1c4915f0e16206c16e869d0486211434a918909062a0a39dc05f0b3e1cec7728e4d01ca1414443887108e61a7462f46618f6e1ed433089949507017c2374a4395063c5466586d90dbe32f45218f1a99971b6436f8cc985ce025c21284171992083a602cc05110d1cb63968ec2997b1b6c36c8cbd1e453326462835494873a04212841706a6290c7694cc58752090265ec7851e3501de02a807698933b2c3c28ec6988b07a400880e9036d2b5602b881a83771a3431b81ba94f3167c53347e18fc221b2450c0f707551c3e10c820a85cf3bd41738a831df212b438748118cde297a387c6330c6e117465c862505ce1344541881114f21c3c56a821911412a0e65c8f0c911f19c424b847c85cf0b9c319863708ba19c465c87b70f661a3c3468497111e3c34387c70f0d3a0ef2447c2430c6618dc22e888f14f23c34408c7b70f62204434e8c450d323122447c219042232f226cc05704590b9e21880330f6e1ecc338868f0d1a125c312863719721364541801101b6025c32482430422109420b8cbd041e086418d82e7111e02a40a783550dc237447578ed31e46330e02b8389103532f677a889f114237447408057005647da65dc01f19512a0e04b820b0c6618dc22e803319722a0c3874cb9812e1edc3d8866d0d7d32d633686bc8d771aec3d24cb386e61cf2658c6e901da0c1c1784cad87a209aa655cdfb1bfa18ea1adc6e70b7a0d6a654cb670871329e05880ab194b0b0c06c47318e621c52651c01d1f89327e00e80271f45326e23386230ad931ae256846e98d300248b94c6786da0d52632c4ad16d5318e0f781f104860bd46014c6183960a740584c5d8b1a05ea620c0e71881316e8f0822e954f006c5534c598b7a03e45fc4c578cea27b2629c32b01c60b725d5c2431755293e527822e917722ec16d4c5187960afc2164c4d8c9a1122625cdd91bae10b2623c675053e48ea621d1e10459310619482d8987f13cc36b4c3d8ad205625b2c6e9060a2d9226dc1f103de0bd412182d909b608b261dc59302ed30e606f908e986f037c7f04c3585ea07c2619c147104130c618481f0985f05b40944c2d804e07ea5ecc0e50a920cbc5ec4bc18a8a2f02614c4ed0891309e1ba822098470c241774c21861e07c260fc4f5100930462a48c10983b039c070907a982b113c29c844a8ec31d8443b4c1386360b72608c32b1739303e8cf87c2973b03745ce4c0d8ec61d741fd8800980f0f3c3c04c05905208ba601c22f09b60b6a1adc0f90a210d5e1ad841106ad30062cd848323292a9e06e8aa697fb166c29c8bf88b6313dc2c7845c8b4b16942d8863a97f7036c8ef4bf98dce144a5fbc0c90101299e533850497eb06b40c84bf1803600543e147bd895a1ef48b64bef89da1b4a5f5c4732442140a5f4c0e521612f9600c902497c7064c0f181af0c752f862ed850097b3009c0a04bd5865e009c0fe4761a3c608b23afc7610c861d7a5e7c27d04592f3625389ee9797166c2394bc98b362e2a5e2c277004607f25e1d17304592f06015843a977f1c5433581fa977b09dc1164bbb88aa10ea5dbc31714b92eae10881ee974b08640f64ba395b21dca5cec163002a006c5ccc13f172f47bc3e14b8fa3be211416c4b8990ee11ba5c3c1c501512d961c882f096330dbc1aa4ad9872a2b623b9c6db0cea1d943b187970ee610b258bc30f24692bc616c810901dd2b9e27a80d695b30e842164ad78b3204a2562c31303e52b0e2f483d50ed52afe327828d157b08541054ab38cea193c8e34aab87f20752553c01523bd2a5e014843a952313b416786d694eb11cc535c539094e05ca533d22123291f8e150820a80ef006405a80130f7e1f8c03b4a5786861f9a527c24303e5292e33a842f0c9a297a51fc3c504d527c618489838dd20e9c07b82f0930308bc16d88e784860bd40f948db94a2)) (q (ReplayFast.packedGroup 6 0x2a441054b0d8b7211fa57dc6e905e10bb618482ec95b30c9c0718ab58f8e07ea552c0d9058608f254ec58b0e7929ee1be873e94ef04042be816694b705240bb419f80da067a391c60907f61c8c3d0468b87a61a2c3bf4a558b320dfc0bd4a538b12165c0ad4a438b3205da4fdc56702e5272e2cc873e92371b8490948c9847a0fc411f48bd8bb2177c288489f810e020c16480d6913b04ac0938377245100ce0198c50911300cc5d1477380661dca42fc03317c5169601985a4909f00cc56c47d180661f4217dc03305f518ee019863a885b00cc2164835879a2a92418c381235520be0128438902f166c2538480901f166c3c747b7975608aa3dad1e304551ece10881f08f63130424047af8bfa0fb4587476187da1e32399cbf123de04ea396cb030266284a379cafb026a281a332c6e124a1198618c81f28cbb03e42de81928c6f024404780c28c67031c026462d8cfa0ea411f46258a9a0cbc0ce461996e62ffc04889ca8af719f466243538ace0d4a298c0f7033114261c4870a89cf0d0c0ab4443834e021a212c05b0139107e0d380eb0255105e0da826d01610eb6257802523061f02100c25303dd06de2cd875e82a701b446440b78432014204bc2490c3900ce784882f0af63abc04b866d0066105c253815304da1edc3d98619084a1a3a04bc57b00662314019842f00220804321866f00660eb40a981b703fe025c05b844f089618943da87b10c661c9c3c3856c836f1bcc0db8bdf02a600cc20b86370c4a135c05381ef04ce203c0ca4417816e113c04b844880673bd420b841f106a00cc2568f0c885308640f7403382a609b43db87b3113e00cc347868d084b090c24180c28067227c02f841702a600cc20f826d0c8a19bc2128243045a20b4791918908e6166c40b86f3002110963378643082e107c41a80b702a6025c3da87b103de08640ff8727089e11543328db91b661e146db441f836e18dc31284d109a619b453d44178066054c13687b70f6610a420b82a70cda20d430c868f094e120c12180c3113d06ee12184d8816f02dc20f88c30ce606ea20fc661016d0ef602f91e8816f02dc100c65d0375048625389dc816f02dc10081b702a6025c3da87b10c5a1894214841f082e190c336866f0e4e0a9c0ff850907563dec09087870b8108060db8153012e1ed43d987b10c6e18cc3128429083e105c36c88310e4a1bfc28a82010cda19bc15381ff0a120eac21281211eaa3bbc52d8f650a62117426887af0779109631686250a0e1702100c7b50f661b6437f85150e0206dc0a9826d012e1edc3168625088629dc3468483040210940f484e70b36170439983810e5a296c76d805f23ce4652396c1b70ec23d12273c7b50f661b6437f8515012e1ec420f84170eb60eac0908f6514b63bba212c7b50f661b6437f8515012e3aec52d8ea6840314241d68200816f054c3da87b30f6220bc27380b70cde109439686db14ee1d743ad86ff0e020e04119859b0a2a0bd41d38ea70f5b039c8e2472d905e02dc212866f0e59109678d805f0cde054c13687b70f661ec4347868d0486120c116882d105646248cf91950b361d6c3af86470db61ba41c08ee718a6239473440b7905e02dc0a9826d0f6e1ecc212866d106a129c53b868d0486120c2bd8ecb0187017c0614425816e3dec05b84250af63b2a212c1b7016e139c7be862d09fa18942e081530f6a18cc2148425083e105c11182ab0f5a3bbc1d58b8b1ce215b41aa85490656227432c8cc689cf02dc2738f22906b025c3db87b11969139e41784e71ebe1d86337815304da1edc3d987b10db629dc346875d0eb6090c11984830b363aec8ca805f0ec1139e337809713d9110e219888887d70ea446143bf842230d20a8c66d0c91030e3b0846e816f054411183eb0e8206dc1df8bdf0de602dc0618bd30cb2110a061c7b70f6a1ecc06187431a1a196468840b78e82054411183eb077e1bcc0db8bdf106a02da090c4e702410efe3198637249211721d6c153012e1edc3d88429082e0a9c152866d099a1af20a8c3ad0066054492441218242030c1df46618ce6054c3db87b3153905461d6867302a61edc3d98a9d036e1d045ef83ad02a6230c40781510329139e3db87b50f66139c06187431a1a34443338bec89cf1ecc5e984430cce302c3a28be688871ed43d98d7d0e8a34220a8c033012e109420b844301ee0a4c053835302e627ec0a884e6875b0fac3a081b71d8619847608c49016e0eb4217801117be1bcc41ac6590f6a1ec46bf80c31a251bce20f84171141198631b863308ba186424187b10cda025c3db86bd094e29dc0db8eb70e821ed43d9862d0c4a10a4212841f082e10bc2668df30c921f0436f86dd10e648f41d585c11d76470c073859f0a0619845e985150cb21c1c0f48c088cbb1edc3d9891a837706dc3db87b303750fae1f5842f012e20d478d865d0de61b744278eae8de715ec761465d8de620bc0a9826d00be479c32e48358de620bc3a081b70c5a18942e0885f0b3e20d47af485f8f6e1ed469486591a4d20d63a0815304da025c3d987b1083e105c2bd87ad07563aec2248ce719ca129c41a482f836e3be2379c7b50f661ec437986591a5e1d1469846f38f6e1ecc05b87451a5519763db87b30de6196405b865d1a551bce3da87b30f6234bc698865d8e861e14379919487d7) (q (ReplayFast.packedGroup 6 0x2c003859b1c2601946bc8df300c2383c5348de11daa03c407580a906a23954718826d0de70c9c0fe88231042222c8cf85050a060b6408686f29be7079c0f180831ba53786705847908ea384c0328ed51af2079c0f081e303220e0405481e103ca002c003826d23560c6c19381571ca935e60f381e3010637ca032ce0b08ea11e40f381e3185212fc0328e1100aa016c6ee87fb1d7d0196705847508f230a42138415097e0ab4190842303ce07840f181e50b36376c6fe8241070229a40c78d791bc236ec1a98de906a20c9c37c86f300ca018c4f143538846078420a81e502ae0d4c0ac4de183c20794005800700aa09fc8d589e706360c9c6f08dc30ace0572709c1e703c63a146148ded00aa020c6e2444d8f221132707ceb100ae374a705cdeb1c1638366db80551b99382e6eb8dfd111e383402d8ebc9bfb37f46e3805b1b75381e2a486f893cf002c00389e69c0715142a38e6a995718d431386390c5e32ac02d8eaa9bfb015c02a8df08e5b079c0f081e303ca1cb26fbc1e103ca03c41a781569be7374c02a8e009b93151c19386f89af3372402a8df48e5b1cb40318d789bdf47ac21c4deb83ce07840554de38c6a18e40f2845d0099377e0f381e5009537660f381e11ba313040554c49889e0132534c0f718910c8653483209897079c0f1808086430c846258dc19b82017c02e8df09b833ad402d8e0498970c840f381e31896381402a87fb1ba9312e190805900ba375c6dd432183ce07846e88dd906420a6c05443218c4e079c0f086390642134405543219ba2376421181e703c2078c20e8427082a002c00380a9186a09b419080591bb6371462582fd01f2370c0c88c49070237026edc1e703c6020a6ecc1e703c6020c6dc4dd19ba2376402f87871d7137663c38f429b7336fc6dc4dd183ce078405584a7015209b424186270c72166c61a829b09a20c846e88dd783ce078c3fd4dd180b2108c20e8427082a001c6e28c4b05fa03e46e1846d189221bc6e4916f064e07f2190c26d03c2078c00580071e863a2417e8e5b01f20644624838106423b6217ec1e103ca03d417e4dc1864237226dfc05f00ae37526dccdc700b23ad2534c5bb1df9202605d81bf14d220226dbc6350c4e18e43178caa9b6717f41f681c09b63037c5c74da98dbe0bba6cdcc0f05b936460f381e5042200dc0298d909b27129c05543918dd20e443ae4d8f86e208326c6c37506da08326c4c64307960f3c3494d8784ce07ca6c2c42d071e0d526c1c1c5171603c46bfc1911afb17743b54d7b8096014427c88049af3271409989a69aef3a241978e5a9ae700946b8c4af16d535be1b681f08ae70b3416080ac8adf15cc310856e9adb10cc21784310c0e134c31885689acf10bc21884eb09a52a2e1b78a8a9ab718440ea4d598b1e161c2254d578c3e18ac26b4d5584ca097c2164d5384ba098c2164c29898211f2391c1730d821b0c33a872289ef13dc61486d49aa3481c61486d69a9f19545f681730b12119a6a6c2c517fe13dc5f647e38c9e1f8a6a5c4f70daa13ec0274d498ca6494a6a3c677098e11f26a1c349041d35062a385009a7f0b240f741eb8c9e0864214870f157e07c414f8033016f07ac02587cf016d34c6233844a9523193c5484d2f8efe1c12696c23f048209441268d2b852210b2691c2531a4534a62768bff047a093412a86d69a4f09543484d23847a08fc4648d089a43094c12a84a48d770ffc35d4d0d8cfe340c0f981ef047e0f0c6864d1d87f61e8268dc6bd0d8e346616286d69a2f19fc23e878f1a2b11240b987d18bfe1f42689c4f501b1344612a86929a13094c1008cfd1a1207ca5f5c59f17d5342e11f823d03de07cc68183c31a1534261e18d089a1f19e411e4d0d8cfe32f411e8d0b87e23426160842c9a0f179c3b54d058bc61daa681c1f306ea07ba680c21f03dd33fe10f81f099fb094c100837503e513de27b86d499eb08646784cf38c9e0a841074cf183de0f2c0f84cef8ace056a676c3c303e533ae2cf8504894713a426b44a1894618ac2504ce7808605ea672c7270e5e338e2c5873e8d77183435d4ce186f6055a66fc655041d33760b1804099b3167c1b54cd7852a08f23ffc7ff027d335633c864f0d8d1f462c487d099a712c42394cd199661c6c3244ccf8bb2127a666c67f0caa0904105823d07de332e1b78cb89993090465c823c82ab0fe40aa860b03a9331e30786110d8d32f633f823e99730b1c1e2842c996b0dbc2164c5f8416081c31e83ef048131466cc8c4583ce079462244e783c207942734c4983c2078c1d18190988b08640254c3583ce07844f949fb83c60794076922a93e70a4c05449d98ca227ea30cc05b0f95025604a8df500aa094c6e4409583ce078405481e703c202ac119800b000e079c0f081e3094e1fec6e480591db206440ca85bb098203c42cd8edd1daa392c01dc54723a500d60f389f303c2271404c89d915a604cc3e6809502c6039409780190846078c20a81e506b20d540ff82050c3205cc01a803b0f861f2c8e1886d0a02145421d8e3101da049a569c1e703c2079456989a7012228ca605c6eb0a1d30263478691079e17943be4bff89da1acc16286d497db19542244be78c7a1a4c5f1c68f17bf13cc36a4bd3828210f43ffc7ff10d92e8e2c38b738c0e18ea587c64b0f221c92548c6bf0d8e) (ReplayFast.packedGroup 6 0x472e0148b67152d47060b091c0a38b03ac0789078953f129c54f51c1889e01428ddc7910ec946d62c48050a3670f4411f51b19fca005c83a51af9ffa005c84851a5a00a005c84c51a386561c528d0c04b0f9e01428cbc2cb0dad238e40388e2949301548ef4633949207ea2c7c58f0b2618ca8c9c01f00523e825e9c54d06562f4a8c8c0f32171463e2df8480a31b3b2c16e518b905a2ef28c2c025005640ba8c0c20f06de082a1b4c369090145de8f88bd8a2eb031c040517384321f8a8b5d1d10a011be62cd86f8a2d30ce410751638a8e473454b443b8a8a10ea8b0c21100950da6705829b06d129861958a609efb00a47be4e939d26013a8afc61f0c56134283dcf710095405e161842c9fc3009c7f04fe38a8e00a421e4fe184f2310a7d1c243070d3df62a391d11a813dee01485db1a812a5e2a38a969ef30a541074f758a8a10f27b8d24702ee165c0274f6f8b0e14ba7b5c61f0c5215aa7b4c24f047d3d9e2168fe30c6a15aa24dc49b0c753d9629c8eb29ec713a424e4f5f8c56177c44f4ae781022b9c0434f2f879a0f2c797841b079a0f2c06b80808a6f161c29b4f5d81ca3d662a3802923a538960148e249eab0d1c3f34f51a37214027a6c185010d3d2e24c80d301093d161a58f3f853e083a79dc6311e6f127444f4f3587fe1c9a797c08709ea0202796c3ef0859125624884949633083c58c820a9e530fbc1f88cde9aaf18ac6ab8d4e96e712046628b7299c30cdc670820c9e470fc41074f1b8f221d6a5c6cc73171a04d453e4a25944a2e540998a86944b04e409b8a249e2b0ff40ea44bb89761b2c3914f0d83ca078c0924f098586035a780c1ad08593be607180df202d3bd61ff87a284d309a4130842c9ddf037c16d4eeba39604fa6a0c0e51a810ec625f8481076211f2773c3431d013b961a280f705dd3b862eb85df08fd3b7e0b08040961b10f440b8504812b16e45868095090114d62b3844a8a6714d431485329db70ea43b24ed780be08ba769c5391d813b2e1c0826d0481203e253880e892b125431d4ec7849e0a2411e4ec38bb6140a722c1df1c8904ae073812a914f1ea44534d8587de36126b9c05d1ae52b660138ad897a700a45e947af83b21eba083c0df020d22962f888a49d1f177c74740b7843202da391c64d0e4507ae62281ea9a130fc46844bf181ba2fc23b9cbad0ee506961e081a4846b0f1411a4d6f86de35ba5fcc0f717f1212e02f884a923719d448d419f8ba6067a53bc36514ed317e1488c5e954b383c5524ccd999a337a41ac11b106916163d58584847719cc11d4e698df639a2731c37d1cc504662c98118889b19d42264a5b86e2296a586c67b1619139e07984e69d831b849084b0f8dc22c3a176c6df05d9335614a8cd49d7700ac0fc4c478c9e311a222c43308890af62ea82bc90c30fdc4304eb78cfe11fa738c0f31ce101fe1e8807e8dfb164437e4eb38caa05ca5d1c4011745356e2008d5a9d5f19542254ea78b2a29ea4e5c37f1395302e07d8c0a94870dfc521468b8bca1a2a751c67f04811f5e2f487d69d3b10c490d4a4f8dbe0c241768381149d3a6612a81f29a5708341078217042a34aa74bc011009a03ac0788e9386f605da747c52f0c6212922f0c3d30bc21dfa745c42f24993a1e209842106a13a0607982ee9cf3153421d4e758ca60d3c1074e718dca0d1c1774e6d8dbe1c0a734c3cf06f21df4314873e9ccf0afc1524e638b221cfa730c3c90eaa1df2558c1dd06ca2ac272ec26703dd1d6616083f703fe0a9211ac759046a0eaa538ca7102d1395e37092449c9b17543b74e498db238f2722c4e300da217443d848a8477095411d4c4f8ca619225d6c1e103c606524fac1e703c22eb44fa808f189d39060108bc69c7f192c2c04e3d8c960542032c4c700c938e62138415054a193c1554e338d061922717c7850e2d389e338849708fd389607191de865b0cb42384e21896209f406147618bfa1d82432c865112f225c2a74119823205da671c7910e4e338c9084e1d81ee0e3c1784d7983f630b4015801d1f4534c66bc8d30977b016c5de4afd83b6077c0ec89ab008a2bf270dc5ff0ad5385e149820a8d4b09f43524e138cfe11f203fc07f1a0d1bf61bc86fd0e7d383e16480d89c1b164c2964e0b8cf20a6c1204dfd81ce17ea626c88d0a090ec61d887d1189937ce01587ca9b7b007c21e4d79889613ac0b946c3900a13bc27d86c299971b843378764998b11fc2748480996b19bc36d87710ec50a06219828097f30e8c18382eb05e2190c5da823f03e20afc1fb8251196904ae420888705b6140c17a851502552e8e30887a0917b0c2436f87048de70a5c143842c86430fbc0f98ccb03e1025627486e7117a1b9c5fc8ba30a21019633b84808077002c003859b03ca105431781e303c2079c2118627064213f401d85c100ca0edc6bc8db913e619f431683a9012a33140c8826d01d603c41a88dbd00b2396c74486f31c6936f60f081e303ca002c0038dbd1b861bcc6e243b781ee0eda6bcc1e703c6020413384798c7218bc24e8dda80cb00ec6e08dd700ca015402e8dd480cb381402c8dba8077382c03284a708620c8400580070b36239401d8e5080cb019423c8d791c1937862278d909af3079c0f08dd913e6383a23cce0b08ea376a032ce0b08ea11e4190842303ce07840f1841503ca)))) (q (q (ReplayFast.packedGroup 6 0x2bce45c916f22f200ac2a28329177e2f0219acaf30f0a0cd2988c29f1a854c260b68d7a8fef0d3c106463383e607bc17a82110c6504ee16c87f702753b9e36f82f0971b3b9c1a1863f041928965128b8c85130a641444ee18ca619542b74d118cfe34b25b9cee116e533863398d10916319fc11e43358e9e03044584333866603cc670833526114c3e37283450ca61cba8d9d1b303210cd619a837702ad4c362b7856d0b121122982c21526094c2e27d86d4a61318fc740530785a20352982c24d03dd4c0e19082f0a6031b7428852ff85b220fc8bc8e78858b0fdc162842c8aaf155c0bd8156a5fb18fc31e847f0a22144c2ef8b738b0e2dca78dc6751e3532ee22a8cba95af2b5c38152fb834e020a1bfc59906fe1cf297cc3ab07e6064a97bc1a703252f5e5eb8190a5eb441413f90cea53f015494f52e9857e4ba2531d21514c51aee35d918ea5e713048c752f1a5da477442380e524c51ece17a87b315b14bbe0d38ae6a4cf208c422926703f94bb6436888d1619229e2fb88a68d7719f435d51fd802a47f24c2c05d13093dee0738f7a8f5f1ea43d749db8862276a8e3c431238d337600a8cdc812b19ec04a40b7884202da0d2c7ab03494b1632992c487cb10cc1f2445b8ca2116a7bcc64f1ef114d63288534a5d7031c02752e983320ff415652e7834e0642972c09f0b360e040da8198a4a716fc4664d518c9e082a694c43124a51c8e69486be85130a2421640478caa1c8c3f18047059e3542971c6db0cde3a2a70bc2c707a609aa61ac7710eb50a4e3298293186a45a470b52e184aa47ca8d4c3272351488601392209c2f385c14992c519914b7e12a823f0d221a3c2498e60a5bb10c400852db898205ca930c77124c14b661948bc4a5af008c81352d58cfa348a93dc67b24f54b4e3b8868ea4f71b6c93d52d1861e33fa94ec6db2539317e67a8c45043210a41268c5e9db719ec76d518f8cf6463a967c2550c594b3632986649ea315147a88501110a22348b7884725923102965c02b04f21eda964c2f505aa07c410891be9ea315147a891c88f6f1fb417a82db107e21048b788290f6e07e23f6c1f103e6084412187ed03f1498e1939263237d4b1e0f881f3042e354a962c34b053a083a961c1d903ba04ea3a5c7a90f561d2a960c59f095a3d6262fcc5f0859203e40785049c7f19dc71f43698cfe0da295fc8cb0edd2abe5579202a57b145491752178db2485a95dc6d9245f467c06082db245e1d32627c6d9189d381e1958e069f473e8c11652b98cda1a4a35dc6bb0af54ade3b8868ca56b19cc12c8393047d0bb61a082eca567099c8f94f4d9c4e125c1338f4ca5630b3406b4047899a0fa467982a1008e11242c484bb08cd4abe31f8771196a1d745f3880188262002173c78505cd4ab61848d86a55713e423352a98486316a5cfcb9f047d49ee3b8927aa52b1c0467f9294a54f09dc83551a99b0e397417a821123520b62952c4010f4949ee38287011dc249ea3bcc7790e0d4a8e195854914b149a60079268a543003c408529f8f8e46da91dc771247632d294ec7710e094a6e935923708594a6631386350ada34c294bc67b14bd4a562c8873ca527006c0b1813e8e1b007438652918b3632d2947c6f50d1d4a3612a81ee99af19b412a8cd69faf015c7eb4d0b8ce6342a6cdc027064e366a945c27d046146ae013832723554a2602f83891b354a1e34f874ea3570e248d5489585ea361a2a8c8950aa14a1602f84729a1709546855283801e395a8f0c0230712016c8f0527f8bc614ba93ec255047d49ee2c8852ea4eb208c0fd5273863605728c5c05b231523be40388eea4e30efc620526d8cf61202935c25115891c3e622870ea05b017c02e902ca4d319d452f4249849223ba92bc27923be208c4169256a4a719ec929526785ba09b41c08ea2a3ef0c5c8fb91f2a4cb094c8f95263877e0b628fbc1f1048608448fb525984f2495e1168bab03f1494612981f2a49f19f4120520d8dd24832926c7030bc31784380524b885a1bcc1ce82388b57125431d85ab08f5471e33d91c6a4871ba4928470f99ea1c3c10c8429041a07c415f83f71b1a10b2278c4f11a9d48fe19781faa47b3634019523b8eb648d61fa87a499bb006c66e4d239bae348a391c4cd05421c8c6795233862a07ca1d8c677076148be3b3922e8e631cc438149db8cf6276a917c2f50e092dbe013832716dd48ae3288664a453159c1f4518b8046462a8f0d1e123c948861938b8ea4371f9404f52118636337a24dc4990935476612191d88ac715740b944cb8ac6132c0b9520f8b7e389a74bce97009d3b6e2df847e8d771aec2df8eda9c8b174c7224ff580ae3fd28c5d1df2315482e0638082a40f0084621c27d1885011e26682a10fc602b40238448a40b04e416e4b9f847a0e045cf445b8aaa116c225520187ee0a9268acc290982376468a4d178982376468b4113822604dc28047d189021f4423e518d904621148c681fca35709e48d54369898e0da28f6c0210c311f4623a8bed0fa23aca8c8c32b1c5d345668a848081f747b407d9190a3fb00a422a8163042601028fcc21303f147b685880f5222547a61b9873ea3cf03dc07890b0930b12bc4c251d989060e1a8ebc0f901e242e28e8d0ad01ea44028e7c0f922710a0e25380b0846f08dc14151cd871208c28e2c0f92389) (q (ReplayFast.packedGroup 6 0x33c51082c903ae0f4421683fb147a0bec51483df1216084410c8a65146a1d2429888e506360d5c6658e9f1cde3bb401380e3262d033e0ec81dd022e242c03d8143030628a40678a6511ca066407b8860822f051408c8117263905161c6811882770fdc80b41198276010c0f8813b008604641b8807b04460f3498081b30c5605dc0eb81ef07be053c6aa83ef1b05050e12181ee827704640a6837103be07644e28143137605141e383d5137a04ec2c9817703b2077c47a88e4827707640ef89c911ea186c20589c314ca271c3a3813b0c36185c3a384ff0b4105161fb81d903be27140eb876b1a0e35f4162842d0bc617a44e382bf138609640c44143823205341b8807b03be0764148876b0c5205dc0a2814285230f441e389b9044a26f20a1c1d903be27143b58d7d0bc6270c28682908277226c46b876c82330dc40a68597023201ec0ef81d9027623d498e88e5030603dc7b889bd10c208944dd413b86e205342cb8119035a01ec0eb81d9018e034417d842d07ee04ec49e8225127504ee0ec807b06e20c6c09d84070b2623940bb413b91ca004406d80f703ba07647278e291bf23b3402d8021172e043c09d411983b224e45bd88e50f0e00440c2811916fa050c5bc4597829a0dc40ef81d900f223d44e288e502ee165c3c38e4f1df615242a38f171de2194422545ef928a00422d1c93f0021101e5cd822517090e8e5da8bdb05e20d6431f820a871b010c08e81f0852724f400842599816143428586e30e51062634a84ff1ead053e03c8804819f0894511407b819e076c0ee807b0746242400840cf8746096414983f900f63aa430d840b080e185c0ee81db0312053c0c58a09142a033c0aa81d51ab6284c3078a1d141e1d241c6885310a2215447485a30b421e343c585490962379a067c1dd03b6062c50a81891412077c4cc80a10146033406781cd1c1615ec50786d30f46285c50e86990e923dda1d1c667052601ec75481d702fe05f41d180790bde08fa1d1c3f9145e0b0c05087cf00220144322836f0745199e149807b03ba077c21fc8f110f10dce025836f2585096603d829307f23aa421f88c30ce6090411f8259057e075c216836f06e6199c02580a1100a18ac311876b26120752333c2bf03ba076c0ef899901421f3c0ed81dd143227fc3358a0a887f0a4c03d81dd03b605fc484892485270a4c0ee807b03b6076421f89fc85273aa403d829303b207740ed89fd14522fbc3338a1f0fae28ec51b86790f46180c51a87471ed928de03d81d903ba076c4fe8ea90526077c4cd81d718bd287e754807b0526077c0ec81dd1336076c4fe81d70cfa317a333cbef03be01ec0ec81dd1336075c75481db13fa0a4c51782c30ce60e8c1b9836f1472287c3338a370d62352a5f7cea917de32ce339927c97df07740ec807b147a075c75481db13fa077c4cd829314522fbc62fc69b07452fbe0ec81dd03b627f433e87d714761d147b64a2f84720b241e8842d0d370db467f429383ba076c0ec89fd08260fdc1f783fb144609049278a29147a19cc33c87d714761d147bb869f0d3628bc5f78a3680f73aa403d829307ee0fbc1708240976b0d441aa865304150e8e120823f05860f4421642939d5201ec075801100f603ac0eb829302da0dc40ed81df03b21904322892311ea2ed462f81a9202d0a4e0b6837107f20a4c0ea80eb0c0a0e8c00886410c8a317c142842d03520e4c0cb4c5f9992082a1d1c0eb06e20d441ac83a317b604740cb429387f205b41b882e101d60a4a170c645148101ee1b881d7029a01ec1fc8a5b029218842cc81d505c20a4c2f7c64500210a4e5da85ef05260e8c1aa4bb586a20d641d18bb517b600cc11f42e187f20754007818901ee382c1a883550bde4b3432986430f461c9203dc37103b6076403d859302ee051498e82e1263d306627d930685c3178c17080d100f2004417d8645047d0b863b583c7002219148d9429183be07642ee89c7028713fc77d407b9e1e0dc40ed81d900f6103c60c892300220514521829105c20f3c0a14c1980f60f341ea87050e0e1b642cc8cb280f7075c62f932100f64c943b585e918321c12992c1db03be07644d5804303e101ee0eb8c5f03b6076498f837103ae01ec992842d07ee0bec9915325849e03440424f698c8a3da2990c1d718be0dc40ed81d924ea10b479683f726464c8498f532384a608e2990cd7d033149d61268e87843a07ba62fc371028a05dc521862905220b8462f8d0b06ae3a1c1a886d91e5a0fdc37f924f0efd0a463818e6d0c861b641ab835505220e74120407b86e2076c0ec9321028a05dc52186290c6249d4021807b15fa2bdc95ac66b161101ee03d8d07256a129293ad27526420514521800f03b6077c0ec89ab009e01fc99182e110c2060c11c53238e0639b4321886104794c860ed81df03b24c84008892300f623d2990d2dd03b6076498e84f5093e179c98fc92300214c760ef81d911ea004293ac37103be0764022804911ea3dc40a280109493008c5249274a6071b7c18493029493008c52452c387a210b416392c2995b0b1c65652c38592012a5cbcb9725854c6e32a870ea6330fe40cc5317a58647bc4108c2c8ac3158462c5301879a1daa292c52526014c5602b80170f753cb61b68f2ca40b48146fe531384f207e25dfc66d0d9a302255ec28b1579) (ReplayFast.packedGroup 6 0x2084414814704523b147178ec88e8f189c31783a70b811ca6313862f175a2bec2e046d386361ab40458dc10486079c0f281e9009600dc1168827105a45bc8c482df236e2eb4744859b19a514c620a86270d2e1e9435686390116135c21382a70486108c0f381e103c607941ac86d314de275c5908b83184a04cc72d8531090601b46ed8dc28d5b108c20e8427082a1ab201bc6270c721a5c04584d7084e10541538423083a3ad46cf9239096209fc01b46d3884610541ac81e703c212c44518f4f1aee30aa356c27d04fe48e201bc1e703ca29bc4eb803717711aa60f381e1106e27d234ec4ad0962380234dc69d04591a6631381e103c618bc0c981910752170234ac6350c4e07840f2842f001e10cc0ab8159069e15a2335c0230042390a334c4b30879199e31c862f10b6127230dc6e11e350e2e0f381e10715185e13b8eba8b332eb431a862703c2107431c84150b3117a607192208bcb18d40f1862f03ca3c3409383170a5916862f285a11c3d17962d080e11cbd168607280dd1c6d16661d580f710bd0e2e1c5859913a602644df459983ce078440645978c4e079c0f08639015202ac15084d08a6339947238e211bd114367ad8eb91c423822250c4a11c2237b413c84ad018512862578e21018609dc74a446b8eae18d431381e103c60794745818f0cba37dc61e4447800600045e1443f9116462406d8a750a09101e1be83d5858e08821d1c6df18450e364458d4086e731740ab4291842e0c0c0f842598c0e15b2101c63f04060bba112c155041e0ff42164189861239b20aac20d0582083a0a6c66f1819052616680d8828b1b5472486d682330f3c3be411785be319a067c5f70e8a1e2c066c45f0ed901ee274849f09421794347404f8ba6173c4ba404583120fe408b837102920114027835101ee077c06781db00f623cc008407b83ae010c0668cf10859013e08b818902920fe4022837100f6013c02180a11769013e08b818902920dc40ef81db019e01140278011043203ac7b8407b83be076c0678117008a0624362804f8c8223cc02180a10415011608b80cf03b6077c0ec8145008a26ac57e804318320dcc57b4045822e05241fc81d50c42033c0ed81df008a010c02488f31d2d011608b814907f207543108a5b01d6055430781190c46033c0ed81df009e011422e89b2808b01144958010809f055408b814907f2075430781190c460514067807b03b6077c02789ad162a2c4c06a8437058637fc1128b0a809f113c08b814907f207543108a5b01d6051406781db0cd2053460c804e829b24cc0084145822e05140a683f90292183c0ea414d828a045c06781db03be07644d5892315fa010c06980d115ee19a43358b0716121b5435685990d5233420a2c14503b60764067811704b22c0c148814c86e719a4583429183b2076c4918a4084b30fe40a4815503aa24bc3108a4114b505160a28189822e033c0ec81db124623940c4422584da09dc13e8e831aa23cc20c4c1db03b2077c4d5804315ee2bf44918a4114864ad20a2c5390232045c1b880cf03b6075c0ef83f9029207546ad86210c0a296c4668a41126e23cc498892d008a0344495842d109e10dc1e48f3d0e8624d208cc11706e2033c22381731d66113c3288afd07f205241ac4117819e07740ed81df03b224244fe899907f2045c0aa8a130232075431186050c1e285450781450312280403e8a0d08f611ac72c82251e4a05cc75980110ca203dc1ab42258a8e1e1c7a0418983ba033c0ed81d913fa045c1fc811900f605540ea86230c1e05140ef899901a21884111818914060a94759875908ba01420c4c1dd03b607644fe8909044a2494504414583b607740ef899901aa20140a1c2cd03dd046606781db03ba07644fe89090f91045e0ed81dd019e07644fe89090f921a6c06781db03ba242436281db03ba033c0ec89fd07f2077c4cc80a106a208645da40cf819e05f406783f9022e0f340eb836d085a046409d82c900f605fc0c4838c8233062406783cd03ba077c03d817f07f2075c1b6842d07464b0c148411784b22e9406783f9022e04640bf81c50289046612c818900f6088c0ee811908360f1c90083728233033c08b825903120fe403d81dd03ae05fc216811902860b0c1d1c2c10095045e12c8189022e033c03d842106de46840bf804b01420e360ee83738232050e0a180108523267c4ce8225134109660c480cf07f2075c34d92c2843718f43464189822e033c1fc81d706e205240be817f0312051412c83d1085a086c15f83a284b3033c08b818907f20dc40a4817d02fe2e940a24189823a06cc52d414598360d4208bc0cf07f2075c08b8371028a03447804145819e045c0be814906e20fe403d81d703be05fc0d681a7002223ec2168f71058e0b0447b822511f1045e06781dd03be045c063843e822f033c1fc81d7022e0344780811700f20db41b781ec8287243c1128910823324540084117819e0fe403d822303ba075c0ef8373009626743ac899f044a05fc4d040cf83ba045c0ec81df1336033c03c8a2101a2031c485807b0446060c514822514460fdc21482a4819f077c0ec81dd022e266c485807b0446075c6b780cf14420f441ef82c9085a0bec1fd8a29147a04640f88a65033228d452080f70e920c6465a8f1c823307740ec811700f6088c6b781df1336))) (q (ReplayFast.packedGroup 6 0x1054211835507ba37a46ca8df51c320cac2a68455195d0f7625084af07ba36b2250c6270c72134c31a857107ba105421183551b42366456d8db487170e2c6db440d988a45e42068d9508f3007c5dd440d91563bda1eec6350c4e18e421a845509a611941c54363903608b41c0882d175a46245e542e9802a09c63ee87ba84573b543128ee883af0c9c1978ee88243380c77e40ff88aa3692046cbbd00a745c45e2403783ce078402980ff015237ac253826d011a00dc21181e3083a109c20a81e501e2055c0ac819103260c6c29c83810b360ef491c89dd1d6103fe01b8053011a048423c824301fe075c3e78e431cee038c211841506a23a1473981e703c21074213866b1ece3a347608e9b0656206c1c08bad0b36364c7ac41d7806e03fc7428e430052023473980530242090c21181e103c61074213841513f6388c06e80f70322064c1c0859b045e212c416848323be376c00b8dc481ff00dc0eb8e55004e02347588053024211e4121842303c2078c20e8427082a07941158ed506a219ac07183271ece3cac2988ec11e72206c2a4838115362cec5d681910b3603ac6fe80ff1c6108ae0f081e313f603dc7188191032603741c0859b109608bc241882d1bb6477c00b8dd283af014c046847903ce07840f180a9015609b435c84a70d6a075c0c9859b03c2078c0c88381077a391c1158433109219aa115c3810b361d1c75c8dc91d49075e02981e703c202a423c80ab0d6a129c35c826d006e023409086270846078c20e862f001e03e40eb8bad0b3617041db8a5f01d60c640f8821110163aea0ebc037084e108c20a841d00a6079c0f080a908f202ac35a86b9001e192407c8f67094e09b4015808d0242090c1c082e906a214c476080eb14be0c640f882111d76208c40f91eb105210f41148e031d71048621181e703c2078c20e8427082a00ec02f8db90b32064c91c8eb1076e19740788ea51d7202a40558e47064e151c1368120811b014c0f381e1011a09b4054408d80a600dc7938e89011a396c75a81e103c6075c413882d22de3aec8b28211064e3b644fd8e35045636fc01d83b70b3108ae0f381e5154e012c6d641d7848608b4121803b175a0e04115408d9d6a090c0f381e103c602a46f5826d094e0234413822d007603160788192811b00ac0f081e522f245bc21e91650a7249ca029c0531c0a3aac74482771b82090c11680531c0a3aac7448277006e3c9c413916f1d7608446ef82131b59014e75580370c4e18e426984151cce37046fd8053095e3bca029c24303c2078c25085630d3a237c0618a830c6e0e041d983dd04ee09c4046886f10e23a148bc805300ce1efc06d819080a707840f2853d105e362c0f381e103ae0794227803909ca3674062805306c607a4206836517211a762b181e503c214f412184831bb601b46e28dd300562ef413b882722f245bc21c8de11d75158e0f081e31642023c58044a183ce275c13b8e7c88f300dc313842303ce078c20e8639084e10540f284d1054e37ac23c826709423ad475f92391d6237c46e3869d04fe2c844eb80b500da367c62483ac894311e413386270c7200dc2688deb1b82109c20a82a70486079c0f1856309421ab47998e951c22377425782770fad1ab62508427082a0a9c0f381e30d3a1ab46f68dbb04f21f5e590806d13ad1ab62138415054e079c0f181e50d5a08b45908a6f13ae209c036917922de37146e98ebb1b22113c41745638c4e18e42688f271d123d2470284b304fe25542b180db002112862508e011c423cca2b1c1e103c607947938e891c0a12cc13f918b164229bc5c1844701fe04cc71a91bd1cb50d4e217864d24190b9621786270c5e193490681510b820b945d6403786a600dc2178f0b0c9a11e40a886df1e2111e620e842708f10d4e01b82430c4e108c0f381e10c7210541a9808b1b82399c2b18ebf1d2a3b8c26b8277045a209c8b792d91ee627641a88e65064e30944e8809116fd158e335853114963c42298c627083a18bc20a83ab0b822eb21a9c03706a637ec0f381e1099a02aa1a9c1e703c2109c20a82a70152384201bc243006e158c21384150d2e0a9c0f381e103c614c41a98193007602a46f88ded1bea37a413c80e3064e111c5b7453181e2109c20a8697054e079c0f080eb015237946e08df11bda14c46f446d38c4e18bc2e085988cd707840f1841d082a03e432e87d28ac7090c01b89fb084e105434b82a7085e079c0f080a91b8237c46f68de50a6245fc6f4453184f208b4413916f105a079c0f28027154e4c4c8b08d94806f1f5c01b89830da61f9a01bc5310ca2189c31c86970116135c2b184150c4e1a5c3eb89fb0c72022c26b853113b21ab46e08427054e090c31785c10b422eb43548599070203dc01b831b0cd608a475a8eb90b3e3b22335c82722de46dc73e40378c4e18e434b808b09ae14c43eb86e513f6276433586ad1b82090c0f381e505de07a40258037045a20b48ef91b11c562a9c6d247d78f9e14c4328842f0dc21ca620e84270c9219bc23cc47904d514c631c8697084e1ca436a85308f9f189c0f081e3083a18bc20a83ab0f932eb42e0875781f20642394c6ad0c4e18e434b808b09ae37042138415054e090c0f081e505fa03c40ab835306361b4c0ac85390e520e043a386a9074e1d5c8db8e891d1a167c7504757903e) (q (ReplayFast.packedGroup 6 0x3bdc78f82290c4e18e4269818f063e3bf20c7c6270c5e13f42cf85c10d51024e0278eb7012609b4751818f25b9024e1ee804f1d9e038c75b859b1c26129c2dd8efd081a37ec0108427082a110425f80931cfa0ab419388311d45024e0278e1307ba3b3c0718eb70b76166c01d84a71dfa10346fd83dd0042079c0f187fb188a37340498da508cb298c3df444188d60f72206c3dd1bb21192027cf11083a10541d5840d009e14c46ed80eb1d9e373431786350a5e1104250c0171c55110606d8bad0b360f740f381e108823764055846b894e3bf4232cf591de5110606d8bad0076166c1ee8eab1e3e37ec77e83890042381c3e192bb1e31103620e8415075607840f1875683af03e40eb43e5852a343a1eec06b1ca108ae03580db03ae168207fc1e103c603fc0c941d783c2078c2dd8192818b079c0f284651bd603140eb84410099075e0f38de308c904861938027234d03161f280c5085e19f452f8f10818b08ac0f381e101520a6c31c84270daa27cc33e840d018a075c52f8e9d25be3a440f381e113e6103400880db018a02a41368deb094e19f4090823307b908ae23281e703c227cc03581e508d612846ef80c50422013422791c71c9608ac73b44a1885e490c767446b83ae10bc33241d7881a1992090c2d303ae04821eec5bf175904860358e5507ba04844ee41d785a6009c0eb8b9e88cb079c0f089f3084e108c110928d1e09103621880c487bb01ac7358e430652392a090c06b0241031631381e703c218e406280aa85fb151c976423584e200fa07ac02b0f8e3aea062c0a905361342035c06b03c2078c0624093881a3732035c0f501e64b7411a403783ce07840f180371072024c60b806b163d024e0478093174d08d607a862703c2078c3178235076e1702172c0170bf508d607a843322fd014e02991e481eb03d476740ff8b7e013a07ac0f5046a0bf477940f58c7218d411a82fd08ba0b9407f83dd007603d40f081e303ca056429c8507024e3694715801f01be2362206c0131b490f7611a80f5071707840f1819286a7482404e42e583ce0794026423581e20b9418d823485cb07840f28156846b3bf40f081e5046a14e40ac423583c2078c0c8819307021be2095c73d0e0101d62cd819280df303c16d404f83c2078c20e84150fa500de0f381e1006e013c0378075137202644e6406f83ce07840f189af013226aa027c1e103c601bc048806d15f100de01b806d0ac500de0f381e3139e01d44da40358dca0f72017c037006a165c01a86270c72134c095802f006e013c11a80f70f9d08d600882298c4e07840f1862f001e10cc2e08192809f18d4622863908ca194c384842303ce07840f1841d0c5e109c20a8741123619d43c8844d001e10cc34a86c71a32179429780ff1ece1a244b588fd125624fc4b6897312de013c26f85770f5d04ae01b8c45006a189c31c84d11bd618d431c8465084e105415580ff071500d601b802f0ca6107420a842f006a0f740958729075504ae5d68235006e00bc3298035085e0f7429892451d7a10bc017803507ba00dc329841d084e14c4922826b0b3600ec09581e703c6020c241847110ee478c48d835314821684121862703c218e4116826d0152135c2868eb30a72299a095c02f006a0f7401b842f0ca63ad476c812b071208a47a9412b806e00bc01a83dd06a6396c095826d19be0c6c76c80e31d6a090c172803b10350f7637186e10a610d4e0f081e501e2159c0ac412b82560b9601a8037085e00bc329841d082a2eb41d58229a48a3d1a095c0351db200dc6228dad1d6a090c0f1859b007608a44168829046a3d0c5538e3501d604aa11ac66b006b00dc01786530dca0d1410681e91dc900be3c38037005e311401a8597046a195494c4035806a01de0f081e3076d00d631381e103c618bc29885c101ee064a017c037188a090c31a8627083a18e43178427005e27ec2738035085e19541ee856d0b423acc25384d706a62eb41c0920d0da609ac17283630cda337c36f8e610d661a34241840d11be37c46cf80771b8d10367028dad00ee37521a9c6270c5e0d4c2e04035806e00bc27389fb1b820f742d0803518a237a472d8e1f1caa397c00f84af002a380c5b54035805e27ec01b84e707ba168431a86270ae218e42698c4503c61034014846b006a36b46ca8daf1b2e12bc5698b57020645aa01ac46b005227ec6e084a11c6a379471b84af006912862358dc102c62a9c4168ad3173a37c418d8a4f1c2911ae2a3854d1ec110366d58e011e7238c479581630a922b4a1eec7ef005d03fe07f8ef286c7193c0a8402f805e08d601b87cf03c2078c20a80f10322064c11a846a805f1f3c01b8c450846109c20a8355005e195466f82ab0cea27b494c402f882a108c1aa87cf1b8200dc12186350c4e18e421384d30ae20f7413682ab1c7219d44f68363005e31446f48e5b1c8e397c257822d1c062fcc6de402f9b8200dc6228029005e3b646d08df51dd23b74257854d01ca00d601a803116d500be6e08037188a090c0178db51d8a38647b0822d0a8e00d441680311c4900be0718029188a079c0f081e50656153456d840d153627943e687bb005e36521b1c6350c4e15c420a842306aa37040f381e11daa380479c8eb11e4e395479580e3065615243e6836287bb00dc6228ef30c6a18e423286270ae2) (ReplayFast.packedGroup 6 0x19f622a910e8cd717fc0c94667a14e42ac2a290a8870b040c0d041bf870a17f41c481bf04921e2a332c4ff1dfe2d2232ec4e9010916a62d4847e82d704240b5463b910612d215fc2bf054d18e607382da8afb15f442e463786ca068231ac41b08420c62085c15902be164c085462f838a05621e3c193078e0eaa313c05f00ae3fb2312c67d0cf21e8a2f2c0e1107e221457845b581d205b40ac45ab8dc219d48dd440581da1012093c0e7024a049c17a851514b11696073805d095e33622d0d1db1d7516664b48648805f00bc9814597805e48f209dc02f02750a260178288858b00bc1624563805e2dca2aec02f25f914f60178d108a6300bc7964225805e0892286c02f258d139e017929a893700bc24d44df805e16aa25fc02f1a151286017924a892f00bc3e84095805e025224ac02f09290ec601783b084d300bc134446b805e34aa220c02f17f110b60178d52884f00bc6c24423805e34b220ec02f1aa9105e01786f2864300bc1904415805e32e21eec02f1a110e2e0178d0c86e300bc6664033805e00ca196c02f11110c7e01785a4845300bc42741e7805e18ea0f2c02f0859078e2cf832c83c32f6420b8bd483af0d1c2da41cd80fa383a0c7c1cd194d048602e84af004a2d9c417411182b2042e1b8817a81ff19bc6a440c584f20cd203bc389066901ae25787c080c74624635404f8dbe3a2a01dcbf10fe6044201ac53911a100be017804f018a19fc03b806b00c6001401d859b175a0e0401a83dd0c7218bc6e6842700263b3c6d28d2103e6311411e82f51cfa09b409040c580ee01ac03180c51b9a005c2138e2b01d603fa062c03b0b3607840f18599018a0edc76740c58076166c5d6838100d63aac03b80631896090c117882b233e001431a81e30c5e0794169866b01fe03ac715852f05b6042c082810f142101ae03b803b0b362eb41c083dd03ce07840f1841d082a002c017819303ae03dc77e806b1d5632ac1d580571bb202a433d8dcd1de609b4040854704861ed4976406b805e075c77e81e103c600ec2cd819301ee3b3c0058077175a0f7403586350c4e079c33f8dd71b9a01546fd8dd9015227cc779856b046639f42a3872d173d01de1ee8027003639f46228da480c700ec2cd8bad03c2078c20e841500c6129c017878f231e22840c9402f806a079c0f186390c5e00bc24f40638c5e18e401a8063093e1294338838b086200ec2cd8bad07020f740f081e323be21140c980f71d9e314c6cd8f191cfa313c788406380c63bdc1c587bf1052312c01d859b175a0e040f381e3048608bc3fd8eaa80c700d42418b890076166c31a862703c218e43e580db10bd00ee0318dcd00763bf401a81e703c6075c017c02f0101018e01d8efd006a18e4317806103ae127a01dc18f0076005c0628e2a80770f743178639006a063c030849f00ee37647798547005201ac31384fd0c6a15ac252867101ca018c240803b0bf503160f081e301d606441c0822880ef063c0f081e300ee06441c080c5002e08a47154077831e37ec07584a100ed018e1ee854701ca079c0f184a708ea2c745b0806313f103166fd8077831e18bc31c803500c2127c03b8475063d01de0c7805507ba008427e81e103c62eb40c9838101d603dc06280771d9d0c7e0c7805507ba008407285fb0a7215242a38f191de619440b9418f806a37340c78c4b005f199c017422989fa18d40f1862f03ca3c3409382f50a2a14b43d6830b1d9d063e0278dcc818b078c0f08b0503ca28d431a862f1c5614bc0818bae80ef03948ef88452409013e01a84971e0900d601a8edb006a01dc77b803507ba3b3c0718ddb1b9a01640c7802f018a37ec010804f0752003c07c80eb175a3bf4715859b002e17ec2a485471e3248ac779418f806a3c449308f0480e32164179404f83c2078c32e8698806f151c2fd4035806a013c5348eaa806b063c038804f03ce078401b8ef701ee00d418f8dfa806b00dc77b804f084e015c78f822307ba008411480350dd63c6477e80e50b3e0d462a485fa84530f7401080370452013c213805700e23c144fd8e2b01ba0cd413b827d1cfa0d8c785403787ba013c03883511bf600841c58431084e015c19a826d04fa00dc78584a7097e108c7794427802e27ec715442387ba47b443688251e323c14206c6e51c790d4602b835087170f7407281d71df90d461ee8dd91de600a4111862703ce07842138415015602a425384c704da1e8c1538231104e45e4412843d1e3214e4987422b8ce2192201bc05707ba008401b8243045e27ec416822b23bd0cd68ef917a863f0e2c05580a90b36129c13683bc812719b490e4071809e0e040f081e301ee0642027c3dd00d6108c0f381e3082a3b3c07180931dee013c1a88e7d064e0c7c19a83811b36020c6e6807113c6019c59b407183ce078c038806913610cd631381e103c618bc3e4431f80b2063e6ed8dcc809f3c7c0498ef704523b3c1ee80e3009e189c0f381e10c7227cc6fd818f04da0a5426b8f0b09620c7c779801101f23bf42cf8f58863f079c0f089f31bf612c402e81e30caa05cc29c8cd91dfa03e42ae838b03223c642cd83810669063e0498ef703ce013c0f089f31bf6017478f82291d9e0f7407186270c5e063c32a8cdf06360c7c34c85c11dfa2eb42cf8381087e29120c7c1e7009e07844f98dfb0126)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e7420e414b86fa164439e811f001e053c00786470c820694110804d18760d34397814b032506963208f44829f10540cb40cf86fa0b3c36a81f30dae164421785b10e7a047c219800f028a079c29780fd024a033c0218d870291033e344866d06fa053c06783c50385033e16781e5019e0fc40e140cf87b21e6c2f587090c8e19043368697198e0ac430386010e5e0fbc1a58221008a033c4bd88ff12a625044bc8965011e0ada067c1a5124e24c449a892f126e24a41dd85c5019d069627085d30b3201b40d2898f132e15e42c14599920a23ec48189070782033a0a7c6470c82166449585f900da23f208fc4330c820f442f181e503ce14bc08f81d3029e01347a2822083a7133c0e98613854602c22fcc92b034a25c22d1c6470c82339439c45958c820fbc791424985961a1c36b41c3801e2f5a0a2c1450da207c40a2c145079e0de473486fd0df61a0c4e5873f0c52162c2ca8c070d0a1a1c0f781bd8aea1c243a08647085e19142188641059e1b540f286970f223b041ec83f7136a0d341fc86c70442242c022808b037a070c4c885f91295070e30a86130f5e17dc4a341bd801e09242d181c3130e17bc4c681bd1239168e007896f0b4625cc0de89168387172c27085831322252c49081351ca6070a2c1c7a9162109264bb8919128225f40dec1350f1609240de441b8c0206620a2c41b028905ae2c1816a8aff13842e5857e88371dec20d86830dde106c3bd868313e91dee20d86830da30b3c42486d68d070de437d87388837192c36a82cf059607ba0a2c683028a1b843bd841b08421b4439f86291c661e02368c1450d061dc448d86d08ef70514341891b0da905163418e69028a1b643bd88498d0e07ca198c331109a2d545068b3702122122198cb4d166a2d041988a0a909b172c2708543143a2cfc5a2810905aa421a2a1c7a90bee2c441f083e716650cc61af854307ce04dc16a88eb109a0cc24fdc1db156e2b8c5638aa909c21ea42fb85d307c22c420b3c10302cd27e65428c81165631c46488c7703ba174c1f389f38f5217dc2708b1091df23bc2a148498a8623bc0b3454387ce150a0a2c1451c661dee36b841b0ef5051673486830e6a051442486ef859607b2341c9f90e7a1ce431486ef0c921a0c36b86d1083619d44f949f988420de41be89f58dae1a1c0f6466589c2042433249f38efa1dfc37781508f170fb43c549e581ee00ba4f1c6230c6215aa2d7c6db0cde30d2222c0e525810aee2d786230c3e111415d847a880f0c5c8f98913080e1c0a4ecc155041e36343c149d784ce126493049d38c861c0a4e7c63f0e05273627584f90155096622582590891272630780a71e29271e0b68156938748dc0748343060e080a4e0c0f102b526fe2ef81e6814b13bc05249bd8a8a14024ddc30b1b5126e607683070dca26b41838bda936b1e741a58ce4936318fc3a349af860e0bc44d6c32105dd26ae32992c502aa07924d0d2c515cd267e14e8d42933b0fbc1fc819093371e0c1fe819092d303b4017494587f6083a49fc1a7024924f600280030712300a49cc65322d1118e23180d709ea1a42499c9ef153e2dc2496c92d1f3a004c7ef492d802e00547c2492586b208540f2492388260cf4110491586aa103c18c490f9f720054847490b8c624a02484c0dd16ed23e602e8cd291ef071407888f703ca08a45fa48f7851e032405448f58c6218a424f416786c204dc0b3457d83ba15f2298c3c30a61054e271815291e704041dc8a77144e02ea478c60109d2079a46fc28b040d236647386389147103c20d82a49073192c41c48a180b64a2a417c4af105d1cb621891bc89b320945288c52814b029478442e384f2136216fc2df05c63032102c2050e59226e32a820c9113191411f823d03e6340c16087828d9f0ca4386444d8f2219d42268d1b0d9e30fa43cc0e701c642e2432cd030512343a430cd8903e5217e121808c90b719ec36d8e8a90b3294c69848558fc20102429c0a90de602c2028cd4306920ff40ab404b80a2012c27c845c83ab064c0ea8196850b08fc11e839d07260a140f245278a4e0d6a428d22720a9213e0728b6c90130b3c1b781e487670ecc09a880890930b3c0a28a7a90731e4433a86be8b5319ec2d4483787361d941fd82f2834717541e081a28557103c20d82aa906312c402e8e40901b0fbc20a47fb879207923f7c06d02023dfa017c02f07451f5e1be81e48fa72a0c02f919c873f0f140f2839f04d51f461e08e4c857b076c2ea873b057915fe2bf88568f9f204c05d47cda2560e2487e45c98b921f345a785c316a11f362e285cb16b517262e785d30b9234d23e4c13306c205a23e0c4ff0bda21920eac3f303a9073627a81cc8f6b0e1c1e88082827317e409c88088f5b1e9c08485cd06cf0d9c46e416b86ca05aa2adc6e30ab6144a3d1c73f04420b1c8f9478f841e0ff46c6820d02ae057c2c68307043205ea3c1c3c307e20792101c1f303e20bac1018f2308291d5e32a8747841608340f881ef0e5b0fdc2cb4729a60a07941ce853c8df3017c5e146f389de0522375c54513811b4e20d840f047e08e433c82ac8d7329846294353896609fc1a946b58e9e08c43c1826d05611ab62cf80e707122fac28188871052233c94382308a3b171c0ee81090a391aa647688191b651a760e281568d3316dc3b146959f62) (ReplayFast.packedGroup 6 0x17046a3847d0d5e21ac2e084690a2a103c1fc8039030a361c094876a80731454096814f212e011406b889f02ce16c401c920311d2232c43d816902121e9c50d416996521224593416783b605a2022c515029e00b4022816702d3043408185a3150d059e28a814f0b6217542fb83ed240623ac401833109c22ca40848a0c8297052c1fc841c8297065409bc27b07a204da066c37d0176051416786d70a2a1c1436c873d0c4218a454e837f0dba18fc94e86890daa19b406687a10d5e2e8c1fa840f08fa17040ca827b026f361c3b540cd8c4218a416786d70d12145436a866d0d2e03342e084691a8e11f45ff8137025a052c84b814f02d2076c15b8167020605aa0b3c1db0b96138c036848b1102204c0d1819f021a059a0b5c1db0b9626a42cc89a682d3174c0ef81dd1331052e16786d71b0e035209bc3d1030e060420181e4819b1a5c0de802d0816052c066813707b60d7c0ec413782d204dc2f887a708be480a0b4c1d902d205ac64b41d995d605ae27f913e819b102c0a580cd02d62bbc3d68c9882d704dc3d388d711ba49e4401920302d61022066c40b07b6360205dc2cf0dae1a2405086d50cda1a5c1be814513961ce439f8e630e12192c8fd86290c42162c71e86e10dc61c6438d85ef037a00b405d83d103ca0f6406681d90817170c2e685cb1a7907660a581d907b604dc3d388d711ba49e44018789240605ac3a184098bee2b9209bc137150e2a2427f8efb0b4504de0ee84090c2a13849018c7918da31ec47584ff026e225a204c7a907da2c442f88c9287b70f6c90188eb100610240ee816b0b06138463e440995d2033c57684ff1df60fb21edc5f10bee35aa0ecc1d91b022bd41afcc9d1a6635d40ee866483b31eac0ec8a8f1932325c63f8c7503ba138409b87c083b31e9c46e880302d62bac57784ff2279052e0a58c89159e05a46a2414b8296321c69d8acd196e23bc0b5414b82963214565816982d6238c3d3414b8be21d0c90188e911d6232c401876d0f4e10246418a8118de04dc0b440cd87a207941ec8697029634d469c8d371902171c2f8874324060eec066414b87a207941ec802d0d2e07641af814b00f229043b5435f86be357c6ae8d6115ba1eac2f881dd16210d7e1ed8d651ad22b8c6608c910bda1eac0ee835f026e29c21edc5f707da480c0ee840b11d22b7c57088cb0e861db20ecc5c50ba2358a09cc1d903ba28c205dc2cf0dae1b5434486290c4217bc0de802d0d2e172405d8139082a0fcc1ec8f0f07b60f9e5a78b5916be27cc5a343db8b6217542fb83ed240623ac401833109c22cdc50687c915fd0cc6505816b164d04e609681391e1e16c42ea83310a862ca42708b26827304e45088b4f16b22d7c5a381dd13e502ee16786d70176054e1ec841c827304e41ed83e1198104e667d83e7194102ee0ed812d059e1b5c34486290c4217bc2e486d5037a00b434b81531b0e2014045841d05460ac405180bb06c206842d1851d0772043451d81391541168e5408a7f13e62a3a0d0c15d020606841c2ca2520e906861dc86368177173c4fc83b90176068457140bb877217dc90188e911da47fc40c80bb1b66040451841538d12172416781bd005a1a5c2d18689059e06f4016869702a506f61108f3f0839054e1b08153077204342f580bb0bee2aba0a9c153037a0a4c540415383b60e141f68c99193a27842f687ab0782054a2f7c2cf0dae1a2436a866d0b82351c23e8bff041e08841338805009917ae28e83b9021a18dc57a45998f5217dc1f68e4509c20e1428e89ea856f0adc0de438589c216621b0c5eb192a31cc54383c106c20e122f5c51d0772043431b8ae88ba716c42e985d5965a2d8c3d68a128ba717dc1f6920311d2232c2e981bd0f4e2ca22e9c4e109c626ca2d8ca1d16621eb45b445a3829e168c2d88b4f16b22d7c0a583ec8b63053c2d885cf9abe323456e83c1034116c62d189f9077216c40d0c365020206822d8cae3134a2adc27283ec8b47077c0ed89b6891313842444167965e31f40b38c948b3331fc4ef84e307d9059e270848907da22045478c75100e059a28ec10d0b090fb62fb8582856f0f041498acf15922a5453689a315020acc4534293820616120decc87159a34ec5a98cb7026e23ca0a7c14f037a17342e78b52837b053c5a785d51a6d053e2e585d10ba62d720a5c4e109c627a2067cacd09c22b0201cc5f70bfa28cc5ca8ba9138a2c0c5d080390fdd028616786d70daa19b434b837d028a10c4323843303e61a24050870513961ce439f8ea7056e18a431085750b16168c06785c1037a047e1ca875c819f003c06783d105f64c640f240cf8e12003c32387050b92052c0678f0f023e26444b9899712be25f44c989210f56138428e411f801e166408f92030b0623a4465814f0f4e25c4270897a829f256c270895c823f0f641f083ed082a0a4a067c00f12da25d44c5898d131217bc27087430f5d028616781f3085e1b541be85910b621cf408f80cf0bae02841be800f0296053a2ccc5f10bfa25220a7c00f0325052e1fc814e81430b3c36b86d50c8207cc1be85910e7a0adc73180cf0a56187c219800f0c8e10bc336872f1ed6052c6738157078a1b1c1fe80a104d220121e2c42f0862028c269414b819e10bc1be85910e7a0b3c36b86d503e60adc2eb8e630a5616c40a542b786fa)) (q (ReplayFast.packedGroup 6 0x168e01489088b430dbc492459986da24522c2c37d0f450d4e0158352831f188c0c743e78cde0f9a2c1c0e5239515fe072916282ab03cc0aa457d8822248a2bac6e9106d15462188e3e8a87038c8d541eba2e607aa2a0c0e705b1147e075893e826f10c409b43c58c1e0f1228ec027247d146e02d8bce89ff03c431744fb801e1922273c05f0459138e3398d26822f0fbc08b438f8c9e0e3a267c5d911e1075e07981d68997193c98844998c224a92245c6510995122633c8ec688eb038c931445f81ce3d42205c66f255d102607191a8880b038c6cd43e78db648ea1f0d30509cd0f7639586090e4d0566078815887b7017c5e343c19a9a033a1dcc277095e3aec90f8a82876b1154109885517750ece19590e2875f1cbc3938f6b13c6182c2c581e6871f3de414a83e50cf2082c8c0880d04810e164429179003e151c5dd42c3803a47e2156c2a905862324156437f8bb2180423a8bdc86cb0ff41fb815684d3181c30486c6830f12f4134818686c31aa43b0435f89da1b1a1a8c49901090cc630381e70aaa1342168c2d120b10b8e2c5858d0e4e055c98642d184f240ca162c05f0d350af601585a0830f02ac267818685730b4498542b7898e463a149c667052643bc2a390f4852715242a690e884d313ec35e41a18aa21ee20c3c4bd03cd05ae94e816b03421b6c3b886ff06f20f2c0c3426187fe0fc43ae41dd895e32ea0ecc609246906f61f8803283431dc4337868d253a1b6c37f8379037a1cf40d0918f03b106863b881bd253a1b6c37f83790e7a19bc34681a10ec611d40ecc16b04ce23d20d0c1d90db61dc437f929d06f206f439e862103420fd43d286b702a1076636d87710dfe4a741bc81bd0e7a19bc34685af0ee219bc36d875d253a05ac37f83790b7e08a413088f4837b1dc4337929d02d60f2c36d86ff06f206f40f2879307421d720dec25f02d5068e3d584e10ba22174465876883434a740b581e90db61dc437f929d06f205ac1e5866f030e1a340d081a3001e244c20e8e5d1a0e0fd42008190834710c433787710db61d742d783a10bb209a424f41a18ee219bc36d86ff253a0de40b581a10eba0e8420e41a18c620de420e8379033f1e4c39e41878cde1dc436d82cb045207943ae87970f261b54318873c830b0c540f2416b8ee21b6c37f929d06f207bc930866f0ee21a3c27986db059e0c5436a81e502d31e5c0b3c2290eb9057640086d482ab0d0c0e2833302aa10141cc81e511be0a2c16680a882ab06a41c7819082a70d2c19c81e4829f03941a8414b8dc6144a09cc67f1a4504de7a68010821b230c1ee883a8013002c004827922fa4c4a051c02b0145040e13b8bbd004647d2080c2c107ee07fc153403b802a058c06e803a81ab153400d816308aa1ffc73c40cf8caa082a066c34302aa1e3c0f240bb803e004c8ef40b9834e0202051d31322e20b8a050c32903f501b621986e31c7901162a291d2807307cc05082cf0daa1b5c1be8045007215d453d8e490e7901161be88431c923a9a01cc2cf0dae1a2405086d506fa051405d8039021a1c1494e863f0db21b7439e8a9d0c5218841bf8137019a04b40a78045191e32045428c77191a2cac3d583c10ede077427088e1115217dc2fa8c910d5e322a022c2cf0dae1a2436a866d019e052c0228ae315c22adc5088add158e2aa43d487450bee138415e4045859e1b5c344814f0daa1a5c08183af027234dc68f8d6916ba357c27087a907c21c442fb8101017232fc1d9806100da01145d889f70562028c06a4139875e1dbc46b9279027235845ac87450202426209cc13916be0f843a285f70f1904e608085848207053c5a18cfb19d233dc67c8cdb07721ea42fb876f09c2232c2be40cf8d1219b434b814b0d12033c50889fb15b9033e344814f03ba033c0809096819f2d7c1f383e116850336086870506fa10541ec83f307ea1b6439e8629153a1a5c0678139020604dc0a783e7019a2b8c55b8add13e62b1a086c37d0de2164471e873c8207323c6408b9318ee32442e885fd09c2160a067c37d101a10541fa87090e7a2a743148591026e053c0678103019a3234648871118e1040e5718add0e222a62067cb3916b21c445af40cd86ca0ee408082b8807302ec16786d70d121b54336837d028a1454382929d0c7e1b6436e837f0e7a2a743148621007204dc08185150c5204dc20a83f5101a03341f9814f025a06f401681a106c2033c547871114f9033e0668515029e04b406740cd8baa16c438880cc8207054c0818515029e04341dc851f0f9e224a067c10d03b614740678ae91c5a215c2a0908e8207076c28a814f02062a045468a7f150e1eac3e884e111ba238445488910a82146a081c515025a040c0b38585193a2e8c68e815d0709059e08181db0f520a4c6438c7d192a17dc2bf41538a2a053c2ea81531a3a16c43d485f702ce2ca45978b27140a2c9427083b5257e15f20b3c7a902ce0774084816916a615fc5a5416982120d943d383bb11ba495418041678f5214540a78a0d1416286c50484e10f4e1d1478e873a82a7175406687110b62052e3578ba308fa17040ca40cd940e2cf43d68b2280730df416786d702a60df405d8145059e1b5c28a87050db21cf43108629153a0dfc36e86df253a028401c80cc808b09941624039901a0b3c36b86890a2a1b5433686970296) (q (ReplayFast.packedGroup 6 0xda2e8c4110ba1264e0758aa28c6f19c431b43458ca60d12283c5d70a0d054621981508a171b8c285499181d64b9a4c7c0e9138d263633792d2931703b44dd4123879a048a185c0ed06151a36160868c878b13bc1e247f78ca61fda171c62105c5061e3188186931303e492445a797ca3e82292c0f90b4e1492456c6231e6d17ae33a864d07d21b1c13487912619041e13688ac820b1524077c001020e17ac07781051dd51796434917923de17924bbc549064e009c2f48b9902122f82456c381115900f60b1803c8a1f25dc88b43618a921c5c1b0850e930f02e483d497d8a2a05ac899497b80b2171a4bbc91b22351ec62a384ad0f6125d67e48fa512ee25d24bcd09f154e432a4bbcf9f01ba3e924bac02700e125ce8838811220525c60d3920a92df12b413c89dc92db0e045e448818bbe14ba1dbc3a7130607146c183cd076d01c63e380708eb7084444041d98eb607643b14965863615024afc5d9093925762a2854721811f863f08a9692b7017402a8ff892a707dc11647a58dc21e924a5c01d1f25252621988e4928335fc0cc48ad8cea192c3c888ad0b5524fe20f8e0d0a3d24f665a8c0124c11e9632886488c5b0ea42bd92e90c591a663b886db0cde0ea42bd86990eba09843d2451d996a07642d742618cde1b6c3b882608a1f45dc28e410b8216143a13fc99504fe208c29c91890a26166c47c435f8cea1e44325835f107124de29c85b4926b488c28e469b8c0e1a6a498c34d1d8124be27684d2828b3b04587831b22ca09b441c86c709da051426986010c35024e21780929257004c65d49298046004c05a8455042608d2493c0e317a5248685d89212285249629c84fe924703ac96e492184f2245a48ec0e701c2039483949199fca245e193854713b9245607592488f5b016c3d649098ca23452483c3810b551bc637885a9911647ac2a28b0c80e309e40388334898b19ec262847d090216cc24a44c5898a12e424a85a8920b129c2cd804491ff09b405648ab8c9622aa47ec51513790ab6156823c91f700740118f8c91e7194469448f1804e008c81248ef803a3e3a476c01d1f69199e011866691d70a6c68748e9a3124a12471c2790b8d23862a28cea91bf006c42a48dd8a9233aa46bc59f178d21565e388550bf5232e42a8cea906303942cf883088b7116c245849b070d2326256916d17fa4a12461c32b171d00de0148036915745bc8bc87910cea00ac8df8ebb063609b47608a9f0d8d22a62cf843e8c07180c2a9407784f2017c03b47e18fc233722edc05f0bb60b5a038c38100e1229e07388978a8a2bcc4428cea912712b415a489184f217e2440c44f25d521ae0ad82111dbd1e863d08e2e8dcb194c0a981e51e6a337a1a2c6e5068a17b242ac4a71ec9213600987ca9093151c19385ea876b151c1da42bd81c21524197929323e2147213fc4b304fe0af241bc329171e477c17a882303e208440504819883248b22e6c32b01c617320dec219085206f410343b5802a058c1da481396ca0792406c0dd2525201e12a863290070c3467f4801895a09e43d74615803a18523ffca6b0bf51fee00e81fb10461f7c3fe8cdd182a4a4a3f9ce9300991fbe27680388faf13a44df45078a0e3dba3e8c4551fed1f3e1c4806e8f93039c06f90a0878f0f1c0cc47c187860eaa3dcc28721b11ec619387b08f6b181c0f347b18056476c8df456389da1afa1f6c53b07d9052e37185110ac6052a3d7c02b08aa4754161471f8c1a1c7a0a8c64f02a11eb613e833487cf16bc30683e68f5300947ba46ff80be08c22a9c72523d21cba25cc4b90aa50446088815e86f318fc37f873d08320de469746ff8c7e273c3d486fe8f5713d478447a9879e1dfa3d3c3cb04d51e8e1638a3e8abb03e42ae47a1917e1ff4949478fa23a1e1488b478d9f6e058c84641518dba05423c5cc290bb21ec21b5c0e706d50ebe6ad83ae8f13151c4c2455d8b7615723c0c0151f751dee80d80151f191db607080e520e91da67f582131f091c7e38f8d1c8927124c24781e68e2f0cbc28e8c330e2d1d8687b904104ee43523a2c27705851d0e0f28f2f0a191cee10a821703c91ce610a8217030a143238dc0c70f690d4e02a80b506a50c2e1858ee68e330b1c3eb471183de07c412182f512791bf626389ee8de30ca493346ef8a8a22aa14bd0d505863ec2143d0e50b3e436a019c287052e00cc3c1823e87231ddc1c8412382463412369c2791ffd1b460d581248d7b09b44f7409581f2025235bc54525d90bfe45182fe8d5b02cc04445ed8bda0bba354c3f10ff51a6e2178b748d1b0dd43c146898086055a341c2570da501f603e8c1e87cb094c1f2466780b609dc8cc87ba877b12c413e83bc8ccb1ddc3474637998a11fc24981e68aa713140f3450b8a42154c285462fa32222fc45c87fd0bcb179409f461584264c4a308c37b1b1d182e07890ba8c13484455643b3864e0eca089c02100b618643e18b8f111a1fcc08945fd82a611aa2fcc05f239917de86790d921b629e487245f184262652168c5f105a240ba2f8d2f504ee09f486f45ef8a2a05ac88345ed93b20bca2abc55702bd17ae07791b90a8117561a7815e8ba7039c95145d18826266a2e7c05f0d59173601492fe8b9314a456b45c781c62dba2e2c023253d16c602d9206876b007c1da40d581ba0352226c64b0899) (ReplayFast.packedGroup 6 0x33943108ef4947f47948b88616946700ac2a38bb29433329421548ff894e02cc47f44938ce212e4249847c90b3007c22a88d08acf167c3c745358ca203c429a8567069e216249ecf8d0042169a0d0cad90341228631f922e8f430cac2a487a08fff017400c878f8ffe2f1a0bac1750e991c5e4c4842f2022404c724900e899b44ec85c913f2452415222dc05f11f212c413e92e5114107860e2885280a7014c88884db00a649244fb805f01b62624217911323ce03ac0139087222a446422d8ff3002e4c544db91df24ee45bc82089bf222e133472481e12235116e0139119222a262488982671b0e39746808315042208740f2893d2082031c22d81cb223602ac05485490e2e1334130878e927b2624889805f04ee07e4411881f231220a48f28381127a44742cf88f9087e193488b49f7a1ee171e25f911489b728cc029c05309b6171c92480db01d603c484690b7064e009c3198891002e3fe4133912e912317a402b87b3a25e10247fc46f9871228222e3d24901b603c487f8a19216d136e029931b21b1060637c808d04f241aa0b9c42f0ca2395a029c17300a6060402f842f0b8e1ecc4fb891511ca017c0738a050b3e10bc85f90bb0022136c3288e49087e42f44168890947728248124a05871227e24fbc05f148246942f488e5218525ee4db905e8f67017c2e380e7085e239452080110f660e242cf89f909b6194421f88450c72225485d44db8712039c02f90c1065247244fb8845217a193426d47b3a18610248a445c7931245041c48989085e239443c89f9217106060298173030225ec48a85c71446016425f8ffc8b8f10bc4728a050ca210bc51d84bf002245242cf843f0b8e42ec8d787b294773fbc84090ad002e17a2502c42f11ca281425f90bb01ce451c8d78977212128160738fef210242b4884801712ed25ee4c488a9a20214de25f91388303262421788e5002221e40c08d23097e494431e82f5227245242cf85c7087e001c29b89ba8b8f21142a08537864e42ea26dc8a922aa426486184d586521524077897680a7171c0b9842f00a6194448d8e57228609e420588c52175102e193853680a710bc4bd805322a2239452590c1229a0c9c13c853680a7014c0738a0500be1d04217832909aa239421790bf0db62044525877102d642f494a82790e16136c1c081e90815135619480270a6e15245188279118213541b04a0580be10bc01182770f6e0e043e391511022292c65a840b229a166c12184b105891f1e01192d9140a1f1a4bdc42f228e0ca48a28a4b228609e429b85eb91ca42ea029c989085e014c89f86510ba7395c89c4053931210bc194913900a6415447290b90a6e09b413c85eb2275014e19492d9011a014c41182430702462449e913c8b8f05cc21785d312f615ec96a84bf122a00441368ffd00b2182c8d785c692f710bc4bd86511cae440a4bdc42f0302288c7f780e722122454008908101e2005c4bb90ac830323940c090ac8ba7262488092490af64b548eb80eb211e09b47fd801712f50a1e20b924e82e74c6c2e98a3b1472433c4c490db085e0a1c872817321be437472490e091b310fc416884511b208ba0b9c3890ca2039c2e7851521c21b64917887310564a142fc84a70d3e05cc29c8aba9477194421786e10c9219bc86e45d393124c6c86d842f21c628ec31f8a39219e438451f90e321ba05ac3b88515252a0bd42e98a3c94774c6c871898921b610bc51c90cf21c228ec51fc28721ca0e247038a3d91ca429251dc81121b928e625f90dc946f20b442286098c1217e2024c0f1009128d62cf8854809314d43fb834f009233ba1dfc02314920efc5c74a19864e009c50c49f9864e009c4fc45eb899a17aa519d31b21a928c642391dd24e20282517d2d5220528a6724913c93ef09e44fb4a27802e421a512c05f00b23fa2313c62721a1288e02f80591fdd0a0e136828293ef017c1c485f918d21c2a29bc0e3004e27da0ecc6e718b216f41ad866f0a6e1dd40ec49f793ee1be2510c2cf17cd06062049102811306040444a1f8ce2345250ec28120b51ae63c286b89413008c504451d98b216f428e49999b0e266472e4a1b84ee016c50285c69433201c89748e380b62814471460984da1822409c2911025285e3388e8a942b0e243d64a13859a2b9a508d093002a3ef2507ca0f002a005c7c14a0f9f36004c7ee4a0da006005c84b4a0ba0fa005c7f54a0984ee1eda502c3291409281e80080131f7d2816002800113ee0232501cfb1002a421a500cfc3002a42624ffcfa1002a41d24fecfad002a42024fdcfa9002a41f24fcc81b13ef090c31949f584ee0e243db49f3a102005c7f749eb9f5a004c7f749e99f52004c7f549e39fa6005c80d49e19fa6004c7c649df9fca004c7d049dd9f62004c7f949cf9f86004c80249c79f82004c80149c5865218ca4dfc823105a49624ddc2530c650f560f883d503e526de8c58bab0ccd26d60f88cad03e517a63d985e89367009c06e8070935f101476585c69353016402e805f1fa1204e55f8812934f017402f9032934b35bc1ac49a3a10e0374858499b894e1ad24ccc3751b120c624cbc2551d324a346138673059e30224c0c845105a0e244c047a181ba1e82066c0f30199080e1488202820b039408240ef81ca03ba01ec01b007924a602a8928932b03b44d7403781ca)))) (q (q (ReplayFast.packedGroup 6 0x2be4337810723e6244c18b877104be099438087370e321e4c0b341598eb20472083c107224d051e00e884c824b03a4401816d03e60494094841d0bc614b42c381c702b10476370811c827f0c9c61688230ffa222c0738547027e35040b0851504f5041e57c81f5020e15fc0a382f522a244f46208af3107d051e0f88211005645440508823104247ac0a3913d065200ac2a2843b0cbe1c522bfc6db12260c5c3b8816b0e0214a494a8584823b192c671410795f62be4083830d062e1b8433786a5042239740f7825f083a1e4c10986631f7e44f407582290eca166c2bf90bf069a047457246a5861a0c5c17a86e1227a1a944b2914a8d4b039c18b82f500564c4c9658823103e20841c091eb115e467c2a080eb06360c9c85f811d20b61a942598b8092cb192c3c888ab19ca20fc4b2410795f61b840158af90cde07d40f881f31b0e08441218265020e1dc40b587010a52161438c87930b5e1d742cd838106420fcc3f6898f04f2386c76090bd1b9244ea083d00100ae028c8a5891b115610c4413886f226608b4083822e95f72bec57c4a47869a291a57dcafb062e441a57dd1010dc219bc0fa81f103e60994883877102d61c0429485850e321e4c2d7875d0b360e0419083f31b92263c8564af9a246451418b86db22062be48a39139118300ac4604af98056244c10891f304862be42a8914304f22bec00591f695f74b2c051838124a63ff257cc02b23e644bc02f91f704da09e48a18af790720d7c8cb4a8792ba14124d4d10915e644022a9c7910dc20d7c363890b09a6181c2a947a7a0663fbc4948fac85ff2a1c4d442cb83e207bc3d382ff059620e222fc0e70a050d4e0158af7014220840a3845f227641547fd83531f712bde82e9003229a0d4c7e0473185460744054445f8652117c2a285150e612306194845f0a8a28c428a88c10e611d4633a87970ea21074347496d81ce00ac51886b68dff09e4256832f0dfe4a144b690b895eb015c92b411d8a6a071408e815695e3231443c4aef84f24a9a576d1e323ba015c92c4aeb80be015c8044ae980ae402a407c327101d097612e842d04522b9e0e3899095cb4c240f74ae3859e088216cc32923924b2416c49958dd22652570c02b004e4b5a432c02310c92b7e0e8898e95bb167c8b34ab780ae28124d4c9a9156e40da56dc59f2329203e9338547101d23be1c492ca90cb00ac47747a38712236a135c21d060e07cc07689b50f4609ac09282eb081e05b44d244759046211423a4289851219e44328241152b09341ce81e4951f07cc0f882430422040a12cc98904b1236e01488da950b004c547453581e22a121b9c63106e5055607881548093012429a4a258cde4ada313ca250c4d00f600a803c820b0cac0824a8780b62a52537c029150d22b60728a6e89b711a426d47fb81ba1fea089c0e30225061e31581868bcb038c2f241458c3e22b202ec7910c9619d402e84af08d210d4239898510de14e48b78144901f222c8f5880f08790e361c6882285d703b417546e38dc6484a334c0250cd12b5e36586b31a9d2b4e36f8a16959f224c7c848dd81ca23721a2c0f70689236e2a688db18a52ace0128ab2958f166c5634333a42a0cca566d11301c2421a08fc791023d2b2e02d805d21fd247648e8a6f216521ae078886a8a3b10cc0a8851c959301647e946498866157474e86490ce2440a563ccb524c20e049544ac18712450255dc6db086216fc8c78aa301fe0f9a55bc0551fe12ace02e84af11ad2abe0cd803a955300e43934aa38862193c33b86488f53151c42c409f804a039c02d87bb0fca186445b886d096609f43d687a9109e1a9c0df809e9543194c4b74a9f803e3e2a54dc025003e3e6254cc4b314c1232e2cf91891116232c2394a9580be3f5a547c01900aa2a3a28ec0ff0a39047e337811e8b27107c2c9851e951f02d411a4a8d81be039c84d4a8981c6039c8624a878042006c7c74a85838a0642540c64f24d129fe3278c5694eb29d496e4a7d954e3f1253dc00f15650e4633a86bf07222022524c0f1217d05360a682068b672f7c349411f8eee047a249c16b0a5214ac24985b3149129e60c18bf694ef017c60848c38052230a53ac2a103170194263818b0161296e8af8a5a90330eac1e18818831f18040c74a718a92133a399c0dd0036058c3994a6f81c603748444a6d8bb21702535c0c720f529a62cd82fa94cb0b345c3496f886225ba531c54508f11c1618a870489ef107434842fb83320bec0c941d981fe07621e0c65507820b3c27b4465803209f423247d79ab21f5a2eac34f0ba9298600c846494b718042e045dd8bba170250cca1913dd1c962c887248c2319fc0a5c0f90b76052a2eac6530baa056c308822494a7151c0148a528c5f0cac31749cb8ee2272a52cc6290c42170227fc1710ab213fa232c05508c9294e8c885a9117d1bc601586f091d312b446b46f181ce19fc37846b98a9a1ae20ecc51d03b114464748822857716ec28885130b0e15c430382ba8ab7156c24a4a518906496a527c02509662daa4b7c6710b0121ae1a7886b0fed133e1c486b886170e04185445b90a6082a1b9c4f5099e10aa199c82910e2116a197c54d065e25ba0aac155068607145b8833306e511960098464949312e49364a4580262162521c0e51fc11ea625987a88d4b12cc352473f8e7e) (q (ReplayFast.packedGroup 6 0x8e2119c253034e2fdc9358cfd0941063e93591bd031e07143228241080e08cc6814585981215de36a8bdf0c56046467044fb880606640c8879f0bb913be31085ff0c05101e20b823c848302c405484ef154908f61208a9504790c86163841c85e30c8417843bf8762004c8f09143143e41621ddd0c120062adc8aa41d3862e244c8f986d90b92101c2c285e08147248c051418784f6040c0138327140a18cc42f905e8207430c37c902481db151c97840e99fde09ec1df9032814703b44b480e901da47cc0518267227103a607691f30146099c0749115020e47cc133912f23e6099c12180fd06ce4522074c0ed23e6028c13391028147061c88980ed030e0eec43f805f03a60e248f98243045e209c8b789130422040c18b8ffb20aa44e4074880300a61074890802b01463aec050913b04da0b1c89f40e99ff647cc121822f104e45bc18b891303ea0f547dc801d00261b3c62d913f01d221e21ddc1872201074e0839141030f061c0768913042221fc0e991f30486040c02f831701fa0d9c8208ff3222a09941dd880300a61074887802b014647dc88b826d058e446c13582b5179a42c21ddc87f0b3e074c02f80ed062e041c0fa83d513ba10441d58915031e443c01b90b086cf167c02f838901ce08bc601884b105a20ac44580c108be33ac3a685cb0aee0eec1b3876e830f041c88e80ed1226084443f81d323e6090c081805f020e401482f89650056028c8fb914f04da13ec40186d101d6061a368c02b020e039c18b891323e6452420e82c722aa15145188c4c858f19b436c864b0f3a0ac435f84ed049200e4380418781da200c48991f3058e0c5c083859b148248943228647118245540c3841d082a26d40cb41878f3a072c35f818705f62aa227dc10300be041c4e78ad91269074e87b80e710fe03b449b859f062e244c8f981f52206288c3fe880300a6107487e88a722121b6438c91050c9619b43ce84fb0b921e2481981cb0546074c054818700861b440f347898b3e16943c48539148e42b238cc445095a42b45f585150e311ff67f780e703ea3eb43fe81470db222343f68406926f041c885493581ce041c4e7805f20be3f0c861801d18b60e040c7487fa25a43fc0768913042247cc12181071ff2444489b887f00ae0e24073810310062b544fc9053225e0c6c85b8adf083921fe7fc9111226e3edc02b838901ce00740098c5a8fdb145422f45f9834e4be446643618626098c0f940eda266441c0768361228a361c17a8307227a018488c84dd8b3e017c073838905b6300c4228841231220a44678adb250a17e43a684dd04de21fa1b0c10722a504962b2849b0d2503b689e8107220e24dc18381f1042226e48998125200a400c5478fd304d603b47f2426b926a2372092d133220e24dc3f6826b024a288c18381f103e6090c10889b9020e2a3c1b0859f135a009c85f49ad9466053c48a90b486c3430c521836081db0c1c07688e5031e191c4d6426b93720c1c0f881f3002603b40fa8a3b100609ac20e86c50732191c1784a3b922a3ed2519c91522511fb68998a23020e441c49b89b9060e00ac5478a3322a6454482d859f056a00dc25390bf13de063c13683810fd9049649b9107060e2a3c07681f5024a416c1ea8d6f02de1a72519c30703e208444dc810703ea0014009915322a23efc2cf8545024a141449a90be86c3430c1b09154824b0c1c0f889b9024a09aa4cac9f9147524de49b8915224d25960838915225524de083802b22a6446489e9107226640042cf838901ce015c6e487b7141242fc136905b038a27bc253892b19b224dc7df418f9716071429a81ab0b8217fc2da818e9297017c01589bf095a37ba031c02b00c626fa464c2671389041e3c381068927017c01589bf23d646244644107932a124c08391128927124c4a583a51961252e0838493222a249697091189123079411488018396264239bc5452099124e48a89950926041c0fa90f7221e22444a58801222e1cdc2bf91188e6f041c88c87910dc219bc8f983170ee2097c380875d0e6e08a2400c02b00be09e440084ad137e28cc7d891eb216205b4492916c9297041c88a4891820e443c015849321ee017c0fa8761112122be88883b1222d124e249810703ea252c0b9857f132a4462249c107115e25944ca849322212596083894b932a4452457c10703ea265487b910f0ec2041c4ca904100b600ac448449389264462448d1f722312136011894a904344b41d8913a901f11a44ad8ac8900f05cc88147fd9f5a27ac884801d106d1ece7d6903314c23fba2c3c1c702bd0e7e2c3839e820f24540834759a16e43fc7db889100261eca2c3d0ad00b640921cfd0ad21821f1c812427b84f6016c02b8fd284f73fbc02a9032827f10b40f74107827e09ec083438d81ce42d40138327100e448a13dd12725c2448a09fc27b020e4b8409f913884f744f409fc1070b0e4b844898317042209ec85d802b027d0a1e193838d185909ee36d83171182244c8f992e124ca07d438c85150eb2039c8a3824d24d61ff482b80e9073e0a1a074c0e904f51ff601584af22d614e47fe89291f76291c0b34759a5c21cb4897471981d20c5c61784068d4b0c9c4dd45e381ce00ac4074587820e0cee25f914484f70dec19d869c82cf49ac93a880303c9041e0fa8af902ce15fc08341678dc2) (ReplayFast.packedGroup 6 0xec433891050506208c8ef827b09820a1c48490ad0f424422141c3b1220a19c414185f120650a0e48481d38d9e44220d0cead22163fbc754801d21fe288c2cf88d70f96477c6fe85f5111a21dc41182d708e2145c28c848504261b3c0d0410b803a042c7fe80a3125a0be4094898903a644e4326828285f30ec40e98ffc850745242b3912e8217028c496801d014204a48ef8837137e042c14187168217028c496812923be26fc41b842f051223941dd40a1803a028c1d88671014240147ef8dcb1b9e3ffc1c491e104f2042c4f38fd31212400a050c3b1003a015c8ef88450142453c1df83890ca247248a642f7a00a3f7c6e58dcf0712042a144c42f0ca239248a7856722610a0e00e91df108a26248a0838923c2051c20291c9099909d602f8ff481f71d9424c819480cb00540098fda8013002407d806484df028c059406580ca002488a9103224600740518ffd2122015c05d93151046084c3678615228e22ac8a141618702360a032c00900ca03ee88a80a301be4242032c009222a002407d910302c2015c13d8129200a16ec4a48065049b3f942a18ffe82c3028c4968289229103ee00491030012448c7fe80a3125a007402b87cb2272074c0b08057017644e4051892d003a234c21b80fb225d074e8a4805707120cd413c914282c319dc35b8551228d03ee8a48f031e0e176c46b85370a2e146425584a90c390106472891c8013028c00480fb02b643dc7f98057221e028c8438a0f003a031427e801d23be208c006835d1fe6010488740c58f9622340b585150ee21b6c88989bd0a06446c2cd819d196a445c1c080c481f70024051911d01f6056e5668949134503ee00490f71fe6015c88780a3210e283c00e800d23be0d7441181d3008319f41098a4523fa1c34020853901f642c418d816102b5074e87b8057003a1f2c436910f136e41040e9911b0cfa2f020e9d0f7028e445c02b85512222167c01b80bd038a42c20a3c057014300748ef88230c2900260518009014202ce07180df01ce41d44a4908e814305ac28a80b31fde3fdc050805f0252486404a918f1ff623942538f7d1fc902860598ff701463fbc496801d03ea477c4118769237e4c4c050885906363ffc7699002816705ac28a86db014602cc87e814700b243fc2ae843124f6440417a88e5109242b20a3d0fd014624b400e800d23be0d7441187a7042624ac22a803f858623fc01f40b3814624b40b585150ee219bc36d801d00ae051c8ef888d0bd220dc4df80b303a60674125913b224a117c40b892a83a7074c2b090bc8167007402b91df104600341ae9129042624ac22a82c30e8a00fc253826d01664172125c16b0a2a1dc436d838d049a0674125913a849b05ac28a913f04972b1c22f419d8c96186c3c885d70a0e1c942974009814600240ce80df1fbd06760ce8fee816702cc056419d803a028c0fa892d200a3f7c6e58dcf1fee0e248f08fd3021604a43b4824d1fca0a1c25384c70da61eba085c33500de316c137827505ee0be41254009814600242e3908121fa1e9c08591010dba067402c855c833b084c009892b15b203d425386bd2159042e22a8213002600741da90ad038a02f402c90ff050e129c21c87af10c609b41ae8a2d015102f6109801312560a0c07a4009814602f407180df01ce036c8479099211641d436e8213071211540048a3f2126406c03681c5212e042c1948539033902f602b8013017a00748ef88230d9e1854144914f00da4552144c01d048b0e2411ac28900dd02f6009801d00ae477c41187cb11aa05942348441042624a449588590586185422a84a70bea09b411a80b303be02f425a848f110614dc12244418d9e1854894855122490596009801d00ae477c411800d06ba1f2c46a8441086e084c494892b10b21b3c8fe82c30c2a1154253826d046a010405981df02ca123c2fa80bd0a6e11f431d448f815a417a23ec7cb11aa22341c4853700de226408482d70a9d110600e91df10461f2c46a844108fa123c3e6912b1de20b0c386859f00de05d462d45c781be42022aec64921fd14de8ef884507122ab419a874b0a6d10de00980571be62354446801d0146423c846909919d6235c21b82448a6f01bc191831d04de0be43ec448f81462a348ef844108fa176c895447d9302455a220c98122b10e3647a888086a7039c61b430181be477c42283891dde0a264738c5a8503157414042878ce20a1c23e424580ae1eec3ee91df108a0e24556874b00de0cd462d8323063a09bc0fb8245060201049378ab0850f123c50c4233846641fc07090f88467039c06f908281471e1c051414b8ce2052a0e9c4330dc5063e02f8a0482cf038c4fc412980be015c7fc410780be2ba2051c0a30882028c083812925c244f2094d139020f028c0838925222a041e05184bf0146041c401926b02ce24541448923228a244c10890bb225e450c3d8838c820f028c22080a3020e08cc05185cb020f041c29b80a2820f245408380a303a612fc49180eb031e44540fa9145062e244c1ea821106f604a428a90bb050e0e320e9c915014612fc075926b020e07d452086470b8e451418b91f31226074c926821106fa0a241a99122847b12bc258912482cf200c0b380eb02da46f41b286450479172e12981438172050c977440781ce20da126c3272359090612681ef0582))) (q (ReplayFast.packedGroup 6 0x24051806f00a603d4479818b0002001450689c5014628341948053076207d448692f31db6061c1ab82a905a2278c03f807d11c62c6c4e880671ffd062e004806f01ea0a0c02988f30bd2061e96e890d25e6036c1cf40f580de002402980a3016603d400191a5140a24348d840f5801201bc029890d014602cc1d8818703a60ec42f490bd218609e41c4870b21760ca450f8651218101be0c580a300de02cc00480f503ee3ffc0dd800304960afc7fd424b9ffe09e46e78dcb00c648647fc918f094e245c4728fe480c700ac4df918923d6018c256894b22da138423984530a7e16743e241bb83ee3ffc13c81bb025210c404a918f11ca3fec253891883ef015c0dd802b0146005c849829725962bb48478381111a46bc84a8cb502d6166c3f641bb8056028c4db85e923be08d44df83812286416485e826f04ca0b2a07ac06f01ea06ec1908ffa837701bc05180b30316092c7ef81bb03ee3f94077c3270a8e03ba0fbc00900de028c059818b0496000c33a81f505ee0bd4126824303d2300c1c08d831fa602343e3831b03ee400a126c0f125ba3fe401580a31a0207bc4e282cb0632087480182f91fa506ee0dd81f304ca3ff2125c6970056028c4db8fd3056e1e1c0948ffb1be61eec579888d1ffa092c80040f580ae01bc0c580a3016603d400b824d211e0c864ea8c56849b028c0c5806f01660934190907508ea059c2a3888b070246bc282929121290c8603786750316028c059800903ea0bdc17a8321048607a460183811b06406c04687c7063607dc5064321814603c496e908d005634040f789c505960c6410e8a0d20360be6196859b00b90bde05181f119fe2a3c10e89e30452360a126c0a3037607cc13291ae837733c410884190056028c17a83cb062a29344e2831b023a283207ac057005617a46f987c30f7e477c3dd89b7046a21b48cf882910464b2416c8b8f063606ec07a88ab04da417449990c08317028c03780b30012028c8458ff7002e26dc82880570bd242d416582430316360c12683a105ea07c467f841483170e540c542cb9a0207bc0f9821d0452360c1e68534857f03e404a84931ff10a5e051909301f20254249908c84df17a405189b723be26fc82c8d83217909367fb80a32116005c02b85e9216a26dc601816120a107de0f786e10f22192c165875d0e4e272c6bd41bb842207dc0dd81ee83170f4429a406f8f0e0024051806f06a63fdc7fd900500560e249658a090f6e3ffc7e9826d0316091450287112362087c37e8ff909ba229c17a8a0d03e6400419091ae831704a40c592dc80df0024051805700de000400291a5002e0e24845908f140a4b2c50487b72362424c4f1826d0dfa46bc84688a7141a42541b381a100e60bd445d8ada80df028c037807781ce30e2037c057001201dc01591df048a208c42282d922aa454c12291df137e453c2f490c3014626dc82f914903420bd418a816100dd06860f881f319fe107415182c680ef015c2f4912b0f9a448485a91e120a2448c8938077224a09e43858231065220ac89486d90342243488f41a18b3e4af42e74077a2564484051908b00ae01dc17a8eef108a21048c48829046209b40d086fd223d06862cf8bcd08e501de0f881f319fe090c20e8cc305460ca41909128801300247d880091f5a01dc00480a3125a3e140d08fb5085e015c2f488e51f41068602b80a31f3a037c015931523be45bc4168845137e0b647de8fc1115608440f881ef05ea090c4a98b8e80ef002403b40a18a9218ba03bcfad1f0a015c051892d1f860e242028fa11f3a01dc4628fb480ef015c1c484051f42037c8f08f8d005637cc8ef833510da21141368c1312650196094816480130a5c03281a100ee01940049107014624b405089b720b5028697980a3125a007405082f883a7015c126900480ef01944c4800901461f2488380a3125a01dc141842f0bd2074a03bc01d014624b4094913300ee262400e913d226609bc3c740778c9a452c03b915284df262489e9133017b167c8a94065852e019400480bd220e028c059918f094e40048938057125502f605180b3125a02f488380a3016609ec00e87bb0fca0074800905b2266449c05a8277095e109205ed107014624b409485e90179056e0519094817b42fc0e29001017a449a032c26f00ca028c0ad426f84de019214bc0092231019600480652231059651190fe80cb0194004910680cb0024032805720010196051892d001200748ef882300ca0a5c00e91530712478419a840520b609b437e90be80cb0074051892d0012059403242978c2a452a0b2c5e902ca10cc0e9c8e5217d042e8ef882d0f9623541c4859f1336235a032c0a305ed00260518009085e262403281a10081019603280090216292c00e80a303ea421c7f990f7222e4c5413c916f052d0196004810b057e019413d8a2325e643fa032c01d014601948ef8823100e074a15fc01d1496028c496828323be26fc41b914d02e6450a141c27b25e604a2085c0090216028c4c48acd0343028c4c488ad085e039c06f814791ca41e2085c009021643dc004810b0146283c88e90871fe606840a388ae8343007402b87cb111a4c548b78989222633ac0a38539222e0fa43a290408217042c0d040ad876213046e880ad07fa0afa0d0c0a300ca4204881910b1312440400e84350342) (q (ReplayFast.packedGroup 6 0x4894363410786fa056c37480930f0e0b2c12681f7067e07d407b83bb01462bac1cf80a1020d04560f786c320f5041e896908f224244fc85c88510b4502360469106820307ec411888b0642424c846908b212e0cbc83a408d811a0df40838e5d02b61f9c0808d87060a0bd413380a30f0e14cc37481f5184e15f416782cd24b60204241819b022a16844628657248a2e1c15782d120b6255c4aa823d12f904560ad87e706360e9c07b821106fa028c0b98f551af2208c3fa823b0006002c02f897d022a423211dd189037611bc8ca84a70b36066466585731ab507f60fd8823103e4624414913b225a448489f83330dfe41520c0d13b225a23e482a4107a20e028c046815b0dd207d407b82ef0302041c1cf82ff014624b447d807182b61ba4051839700e1041e0ad87e706360e9c374824d014624b41be866f02e60d047aa8297083a07bc108880903f61a3c92d88231586120c8c482750b36041c8ca83568303056c3f3831b074e260c374824d01ee02341be866f0f0e028c0fa823b073e0b7c8ae8aef109a060456181fd048603ec41181ef0b3646242be880914a2465211dc78715d6056c37480f705de1f9c12680a3125a02341be817306823d5414b841d227625d411d89bf03de0a0c4048a50811b441c046837d1cba08446c3830305ea099c0ad86e90126028c0fa8c2708261b3416682c124b6120c12588390cde07d407b87e701020c6c1ac819b11ee21940fd88230fea462415b897d07224234070811487230e6c7db42b780be11bc25392250d81092e1be815b04ce39740fa8d87184e1b3492d8483058220e4209821106061ba40498787049607d43f3831b06b207ec47b88232312457402f885108dd02360ad837d0dd2024c10f82b706fa056c1c880a303ea03dc1cf82ff0146056c1be87e706361ba407b82ef125a023419f841d03de084455a839781c24252046c15b06fa0e4407b87e7063607d4051839f134a15f40f78243011a416a1c8c6e9081a192c3c8800f072e0bbc20e811d03de2a2c1c8439f874e2d946c1839e85df0c0c6b782ee820f1f9c18d810715690eee1658b65072e07da1dbc0570056495a1cfcb650fce260c1d3894106060fe41ac439b802a42321cbc39b068249721bec15b13e2451217bc02b004e0bda1abc0e501c241da19fc39b067e22ca17bc6f721890bb63c98ce4852f00ac43283b7193d0a0e02f9189052e31ac4bc423ba21a42748ad90c915d626ca0adc15b04760a0c18486df1d3249d416581f304a249340f282f7072e0bb439e428384760c240ad86df1d3207d41414299978e415c2579122850707cc14181f08477056c8a283570ce6095493a82cb03e60c1460481f70aee0e5c14c823a86af45140ad81f5132d0d4e3188176868f44048408fad057a4422196c02b00464072115c431045501c6038914a86430384543912682b720f40ad42f78c5216443bf88bc82b7056c4f29106849700ac651421f805623b20adc9e50dee0adc125913302b6017c03080e1224e3c4c787915300560bdc28c8517043e235c6f984ab095221dc43a887d15b5087e2cf80151f7e3c3c789805f00c245140318e5d1b0e452c108821f060a062c17c905b095e144430b42f9818e0a8c15f42f781c2017c5f582d70bb6129c2578887002a416c41488711f7e466c56d826d09063e8a125c2b72266028c84a805f0146038489380f522a600ac4748df30b3e2acc2fd914b10da00dc82d8545228a42fc8a88e7103ae0d1c181824b0f0624ca165c30319fd0afe0e580a8856f1e1c89e4297a13629f48624283a49a0df41ea427581ee065a137c057200d09361828e1c8497097c5df42338fa23e120fbc1e5083a3a1a0e9c3f1031506ee85b908d154e3eda0d1d0bf01ba42520d0c43d08f23e3411e8fb6831707942168e86818b019c887814701462b34015805700ce028c88a80c52231051e03380a3028e05965138ff2828f019c7f980570146019c0a3818702ca443a0c3c90d1239059603391130056477c4df8df300ce059488b911b0cee1ada0b2c02b23be26fc03391190aa2445a0a3c14702c3019c88c41478146019c8878147159a443c13a8df3111a444c88e911111c2446a0a3c06701462b34015806704ea002405189b71be6477c44688d5105a26fc889911d2222410488b88d719d6167c3259115094e151c0d086b521620c540b040f5a002005c84a40ed81be038c0a340e99fee005c84540a1a11e005c7fd406780ce440c004806701d2014c05088f30762463c2df83e7220d028605180672102440c00480e900a619c4051806713e60ec44c4823301ea001c076910104f6441488589090142442207ac0530bd203b648690ac81d3019c05189f300e901fe3b8819d02d501f61ef907a80eb019c03a91030ce2019c21892dd0f0e239406d90fd0056440407690ac80eb019c88187870146019c1198075220e3aa417f81f521fa440487f903301d237cc55981211ae612bc18d832910ee442c2bc85390a7e11bc88487711d82068c15482af05a2315203ac0a300ce08cc004910700ea03c487e8165215a00ac8ef847480eb028c87e910121fe05940158df323be1eec4468475135242b427f81c500fa442c2f7816b08be49fc03a407d838a23a446b8ceb220a129c29c81a113de10ac0af8315061e04ea037c005000218cc121844680cf) (ReplayFast.packedGroup 6 0x10cc083406d806a003496a807121ee00d4006806100e2017c036878700ea3b34768911700c6444a03ac67500464b5403881f5222a1dc4133876120821a4c241807480db008c01a806d00e2040c07781dd2229040e2568279018503be03891168187017c0b0882710de139c8ec846e80db00d400692d500e2028c501806d018640c434a8120818701b40518071140626dc820406d80e200d400692d521ee028c0388a0300be00fc7d8400d806a0034036810d224501b6036800d018644ac06f90510df243f2074c0270d4901b601a802303ea03a49288cfd04020c5403640e9801a00d4061802301de03a496880c70f0e448c6c382671e960c540c581cb015602a452d84d107e20664310800f08ba3a5a077c00d018600d401180e903ba448a074c0df21fa017c0fc400d806a030c0068d230c8a043401580df13760c9c2f5406d84e2088420b932304a604341668bf7010a06bc0bf824c801b030c01a810f00da0034754910b2202037c44b859f0056008c8198ead134e442425785a50db2440c5f584730a7e14ec72e82670a2a14644378873042218cc8bc916f245e0c8c18e882f1d760e0c228827310290036061810f00da017c0118035001a4b4406f827504964504141905f01de003c13b8a8f020601d4037831509060c6c0c59149038e397413380e8849701841c48a0920aa137444a905680db043c06180350496008c36e84fd0056037c81991030812397413391d10422271413f910900da4412125c433021e030c06f824b0507417c13b840b11ca040a125c05f0866037c1c488e51329043e01a800d0f0e043c88580c700464b44880859f2206361c1338315070e062c24181cb015602a4253826d08da0584437410f806a00343c380c3021e450402f802300c23c8478e8063229e45240eed2d11b0e0c5417c818a821f017c063802b01be01840118245071228143db826d233602a425381dd09ba043c5f541dda5a242e489c81d11b0e0c540c5400d8186077401a80c304960a0c0fa829708c20034109845511ca25348818d87184e0b04532403f805600fa14bc283002a00ac06f805f007f1eec8b7803e85073eb401580df00be0a0c1228fc285070184051890f1f86137417a8d871f75092e06189490019077606f89a70496005413a81dd206509d6015824512f5092e0158f8d1f8627d47d6400d81be063c00690ad23fa1f7c23a400d802a00ac06f805f001a0d7412291fd2185063e7e18fa1031e3eb2061c0c3049509c693a8cfd04a61282126cf63015d030e01a80c300e2043488a40e98d120212061c071006a018401180a303ea3b34768911d21ee017c3c38acd2226167c031911701864b4488a8d871cba0c54108818b05f21d848208ebb095e202a061c02b00e2028c5018fb1136e477c8208823007d01d625780c2806b093401a80a301d201c403a84bf2245093601a824b80e2443a062c41d246607da01ac0c5006a01c403384bf225d03160389111006b00d40628071097e019a061c3b91756030a062c0a300e2059401a802b1fe601643c39113159a092c88b88e9018a4b3c88e424b814601c40b28ff300b22b346f9886d2226008c062825511d6410455986ef223a446c36d807e818b01c47f980a302ca031201ac24b00e208ec03380df005607d401a824d1ffa01648a184ad11d2213c5e391492176182c2cd83a9171618b201ac07100ce037c01580a30cf246bc7fe805923be208c42282d9228e26bc8c690bb06363ff402c80df1be621b401587bb04e222ac7608663006909c67fe805901be45242cf8299053624ca126c0171ff9092e11d9139014646bc7fe807100ce008c36e843301be00ac02c91df108a208c1259143095a2dac5e385390b36473c289424b8046485c16c9146818b031487b423b80e2445207ac07100cd00fe01587bb0fba1154109803f1975008e19d8023228a04dc07a421f92da44e20fec90d1345008e0119106837f06fc90d41fb918a24720fcc21f1f6a44ac00a82448047008c8994161a2de45e401584390eb63aea011c0f500e2028c8a28d871cba099c108837506320f340b0805322ea416c011827703f2208c3f4912704ee008c25783b9084a120c356418184da2e1a076c0e701d905866c380710146397431a81f5184d056e02f849317f626fa08ac015003a037413891fc820f239485841018cde27b207ac07102c1024e0a3807182b60df44f88071074a32ca038c83d00e102360f286cd09ed01c6883837d011a0b2c0ad866f0dd2028c07b824d0fce0eec0fb831b07ee0cfc2ba859b0b6e041c04980711cba099c10892491e9613448cd8ae1020101c60ad837d011a03dc1dd8093020e0b2c374824d03ee0cfc05181f5073e0bfc05188f101ea01c2049c15b01ee0df4337808d05961ba412681f70aea16dc3f383fb07ee024c11d815b06fa023407b83bb0dd2024c083866f059609340fb87e707f615d42cd833f07ee0c6c05181f5073e2b8408a821103f6208c44580a306424252083c15b01ee0df404682cb0dd209340fb833f0fce0c6c1dd878705ee041c0c08e5d042249240fe41818f0e0234083815b06fa0b2c374824d03ee0cfc17b81f501ee0eec33785750b36028c575839f229626fc8c48180820f056c07b837d0cde0b2c374824d03ee15d42db87e707f60fdc04981070477099c17c8f4b09a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c60068009026e450a036c00d001204e4038800d001204dc03640e98046003400485250b7603a428584b908f501c6011800d001203d40fa8103026e23cc2a88071220623140774071801a2624004813700e2028c0fd90fb00e200340048137020e00544db9048820f0034004813700e23eca081c6510982122c96d84490aaa4aac24a80ad010903d6006800901ea019c09b9103001a002406f8137020e0054109866720ad03d607a8107001a008c0048137098a040c218811522460ed42f54115801a0024087c1372271041e0068009026e3eea081c5b90a1503d6011800d0aa2019c0068009026e440c006843111ca03be0068009026e450c85d8543229103a62dd80f90a16156a033c009001a04dc11d400981d212fc03880670012009c0068071121a42c2004c0a300e2003400483b102ca26240c391171fe62bd487b400980e2019c00440c58146040a049c5af07ea32d201ad2d10189002607780e9001a10c401181f5006a03d404988110cae03a4011809302d61dc436d8071001a00249689295062a07dc3cb85bf0b5d03d603890f6806b03bc00680230dba00d2077c70901de028c0388165001a10c4287910f03fa3fcc1db90f681df01c4077814721ed03be074814b001903a6036800d01de041c01180e91ffa005c00680ef020e03d411d80df0046028c0878115228e0ca42e29056822b19fc4c48d1718521e2c74784a50c620de2087c3b12285041e00680f50476008c03886d90ca23a7403340f5a246041c006823b01de03d48a386f12271041e011800d01de19fc14040f5a24603d400680ef047644e42f1860b25b903d6006861101df03d411d40e98db61aea01ac90d01f20aea006c00d006a028c846403581d2043c0fa810d00c20034011807f020e03bc0519081213200d484740ef801a041c0fa8023021e03a403f810d014603bc840410f821e12fc074410f81ea041e051800d020701c48434101874207da077c05f086613f405190990712059c8e2801081d30034036c0a3212100d626e88e706cd003600684bf00d90036074800d118a01c4006803500a61d62074c071006a4442036c035225d018e02f8989220100d601a8071001a01b402f8063021a231487b8409215901b600688c5006a00344c4802303ea018c030810d1b0e397403f82f5042201b4074801515b242e485684dd218503a606f8071001a014c0c7406d80e2003402989890046028c48e8a031f6200748ef911321ee447485889bf04d60a2488d4063806a01c40068053097e002201ac06300be00d411d8071001a014c462842f03ea01b412992510402309c166824103060202036cfaf042601b485782131312028c1a3406da15a19440364063806a08ec038800d00a603a400a88c500c503a646280df01de03a47d340ef81be008c7d38faf140a102c7e7827914963f2a01ac00d118a00340388053131200d407780591f0e084c8068fe7057a4052077c0350476037c077801d002a084c55a8ad906524332077c035001a01c4029823b01be26247e380ef002e3e9c4bb8fcc81df037c7c484d51f0100d6006807100a608ec01a80591f0e19441098fe700db0c9c3fd4035806a0054031c21315b242ea01ac0350bd23e9a01ac0171f0d0036006911f005600d4036826701de037c4e2800d226a00d4036800d021a43fc01a80ef01be00ac0368267004600340fa807f0c660c6c0808d87061e0c54081818b00c61b64336864b0f3a1c9c39787350df60492081c035001a01b407780df020207d4011807f1cba361c187826704420b0416682cf06a2040c031d13711de018a081c66d0c961b0435f879b170e134a03fc05d00fd040620490b681df01c4006911081870fdc79a406d801a44ba031c00d226100fe968842d2466062a006c023006a00340fa803f00c601fc8914063807e008c01a800d03ea448c02ec6750db61dc46c38e5d01de0c54187821d02d2062a01fc06d004600d400692d503ea00fc02e8063220601fe33787711b0e3974133806f0d1e0c3c57140638056037c01186db25aa028c517877102d6099c0ce89c52211017601f8035001a017401192d50202440a02ec03f004600d400692d52206315c33a877102d6099c4eb868f0a421aac18f85ae807f01b40068035004600fc3c3805d00c601be33787711cba099c4eb868f043a1b52031c05f00c244e48a18f031e0e018a02ec0df00de19d401192d100be00ac36d807f151e1f1c50483150702062c20987970ee61d742cd877100ba451a03fc0230db6028c82b807f020501be01180c703ba030c02f802b2272451c1948407020a01bc0c090ba8187008c0ee92d1020e129c25e80c304da20e457b8e870dad041e8cd844d051e0a8c38d81e482074174464905680eb10b474382a6807f017c015806d01be00d400692d500ea040c08391df137e3ef402f802b23be208c0fa82c3007e0b42083c05f00c2028c00a8a11121e368c6d380628207017c01580df004607d40778781106e1eec7dd82131156451a077c67501dd01d60118075020604063378771020239741338a210d1d040e03a805f0056037c3c087bb02b61f747de894923fa42f203ac02303ea19d403a80ef8ee2361c72e82670d1e0c3c366822080eb10cc48d805f0056037c3c088371f8204544a490c080db01c4887806d01ba01c40518acd00e2) (q (ReplayFast.packedGroup 6 0x3e32135c22b09861bb438385290a56079a130c29f02d3193c107414d853e193c1a5820e819f47cc82d40b3a46e107405981ee80f7416c336807b1b0e193c3878abf04ce118c17a83e50762051c95984cb0102414c0cd8f8d134e406c01d902480f72afc1d8866d1d16262421781390c9e1c3c03d80cf19be460425d8d4f09921c7c35f8169029a23d43eb8cd11a621c842b6834302ce1bb418a877882d31c3c6a7898904ca10740f480e90492054c19e87ef0dda1c1c6ac846704b1053603d864f0cda04e466f8e8b0e1e12ec6a784c90d26053475787210cda1a4c7458989085e05a40f9856d1b121bd4314877c829b01ec66f84bb0cda3a2c09c864f0e1e119c31481f30dea04620a5c9890296415203dc64f0e1e19b40a6807b15ae1a4203dc3b1049a1acc03d424d89e22fb2125c2171b1a07b20a6c29f0c9e165c0c1414b93c2417c7c69053204a167c40788de82731e1c82a813925c6416a09cc0ef208204e4828864f0e1e039c0a6905c827319b43278d491a521e440d28139157e060c6c6841d03ca07bc18a814b0aa505367c6801f08aa10ec82d886902d6470c47e40b7a0a2092c126406f8db61dc403780350432297405b841304c202b40a6424da0aa417482c905b049a2aec829424d82d614542a284ad1efa409452b86992082269c073836b22d6166c00f8093006a3e32125c66f1a92194c694870f20b211841578f8d20a61154256896a84770e2402b8c028443024c01a41a18f7645e40d090672086091481a421f8656035210dcef920320374811421386860e8a0fec32b118d07ee148821914ba10a418380f483f3015c009801b0489078e22a87e083bb0d842fc419d803e3e320c7ca6f153e409a0c3c91320b5060e0f881f304ca1cea0c0c51502d643820bfc641133d05ee123817a82fb132c0b380b319e105a60b3836304ca21820b3cabf0996079419b864f09961cec106416180b640b4868415b8eee099418981a907ad0566078869c8297085c0ac4147962e1ce409f41258522049209cc2950c9e1c8c66a4125842e2c5c49c9237041216640f84115a60a335c12a88b1197a0454354821703da0c3c2c2411584aa2f8c670410792c2247c099894681eb41ec6bd8353100903be53d925f102503a66b78349083902ce39d841d158902b629881bc80ab0bfc3f181cb10a50016004864f0c8203bc00280291479001632790dd01d203bc32590e30a8a015405680b30c7e18f400281371fd6015c083859b01ea129c2618b6b002e41f407583170b9218da083c05721ba438c2a285050bf62214443801722f222e4414907d087615fc8f9865f21ca090c38a822f06360e244c590d481eb166c240400581de193c86c80f5095212ac00240f58c9e436486e864b21c603bc05680e9008a0ad42cd80f521c90016327864b016603a4056805501de438c2a290dd21b2001402f8223020e04548b584af205d001602f907d0afe0c5c8f990e51b0e090c2cf8feb06ce17ec002830b21a9045686e80fd020e2f8400b89fb03ba3faa083d0dd1cf639fc28a85170a3205ac42e90e50bee21ec2cf82e5091903d6059864b0c9e05ac3b885af0afe0174355838d043503be326864f21ad0156326864f21ae02b407480b30c96193c31e80ef21c6433c1b49185205e1adc02a92e121b9015608387cb00aa03d2083d07d002e04e47f540ef815a03a43278641219e43640778a4120f903be327863d01de03d66918fea81df192c32790e30a8a016400b8d73205e0a6c2bd90e5056a167c253803713de4292056c0e901ce193c86a80e901c2039406d864f20fa02b485240e98c9e436a056c3070159031601286188167193c05140ad8c7e0bc474040a380124382044c48b0ca24b6c26085550892137c24a84f9139a11ec056808880e7016c62140718c8e190420883f707fa0ffc06180ab19ca1cbc39a869a80db10841608a6a80cf00a417e402b8a5a264a011d13522aa017c2b3400580ae001467581e300e6301200ec17b14aa1564395400d80be09ba004c00d001204e409b9103001a0074033806d001204dc96e914720ae286c305401d801a00ac9798023001a002401580a30762019c09b898900e209e45788107003a3eea051c4c1018e00fc8cd83fd1ba100ae036800d0862008c0fa80b30cae4a5c00680b30146019c0158009026e045403840b380da019c051800d001219dc09b9123043e451a051c00d00da008c0fa89490146195c4ed80ef00cd028e33b828080db00340048139026e440c0fa800d001204e403680a3016623cc09b92dd01b6019c8a486f920ad02ce96e84c1018e02ac056817d22e9028e0068009027204dc0518125210a02cc0068009004601b406280e9028e056a074c00d0046154409280b3018a00ae051800d086203b4845802b212609e408340c5824a0312059c00d012a028c09280c502960e24074832d01ea09e405987b68297003400481370146428a0a3d2d10db2051a092c125001a002409c8137220504960a58067001a049404a815b81ea00340118551001204dc891913920ae12cc4868920829700340048139026e440c004806d001a008c96886d9024a051e26287350b1e1c0c18a818b08261e4c33d85bf04521d92092c00d0012019c09b80f5022b448c13c80df0056041e0068009026e1edc081c389229103d600680230aa2) (ReplayFast.packedGroup 6 0x29e02680d300ba01d42098009085e10c44858d6d09a616d4300860d020d0136004814d00ba01d4817800f085e19142188641009a057c1fb83fb07de029c15786bf09da106c26940a7885e191421886410d8e029a026c05d015605c42c4804c815735b40048433029a40bc007842f0c8a10c432085690bfe06640e98269014f06944aa8901011e250a03ac00f018e07440c3815f033a16340ab405d80ba031c03a8731085a062c0c781f280eb0174063806d00ea02a410d81d1047901d6218842f00ba01b48af84a7018e19146918009029a003c13680a700ea061c1f8815f066213a41c38b8b0486166c86c82c5219d01d63228d23029a01d2036c0c70c8a348c8cd80ab00da0ff411ec361031501763228d23001205340d0805d0866191c2188641047a096401f842d031609540f983cd049213bc536808684b3191c2178645086219041a6879d0e5e1b1c35f8269125d09562168ced0315092611e800f049210b40c581f3079a065a124c34d0f3a071c201423d80ba05343228d23001e191c32088a303a6062c1ff83fd069a1cbc2b281d7033108ee72e86d683af10cc00784310b8206bc0c8405d8c8e19140eb87910476074c02e87648477075c3c8842f0c8a10c432080c306be1b1c2d5861b09a60f2413489310315075e004814d0c8a348c0d041d38c8a348c0a688a303a501763228d23029a01740b080c311460ff40c541618012068202ec14d0c8a348c004805d0342030e2178645086219043c8835f0d8e1804269405d83ae166c2188433029a19146918009205e0584323864104da0aa4451879103161d74061834d0e5e263c29c8ce500ba1bec87981f3183a090c2828887105208b486942378766435210fc3fb043e057c0b887f0843f10041fd8156820f10cc0a6800f0c8e10bc32082fb02be1cbc85281770526041a05fc433085e15bc149890312c20acc05f83e3046e1faa104c1a7085e10c41048601043e034c539421f885e020c05487d4814f10bc21883fd078a029c3078e670cba134a10dc42f08620abc06380a90c1e134431884eb170e1fca036c14d018e466c05583fd054e10ac0364209801e4bda0dec0c7085e10c48cd80a90c1e13442748970834b069487384b121d9069625984af21e10686154842f08620abc81790d905a208f44aa419d8866003c21780ab02be181c2b4407780ee2b32025c42f236a012a068c14d055206741528e6701a20b044c3419d8866003c323842f0c820fdc3ce83fd01861cbc0cc858b1c35063e1e69174830f0fdc1fc80a8829b190438740278042009c8174115805e415a079c291067a34fc0f240cf843226c414880f306862e340de82f280df34c464d825880732a744218eae805f00bc3c38114805f262482a802f20b64b8c0378039019e40ca017d05b25c6063c82f8187029a00bc82992ad119628dc820414b9aae19546a784d70c42052a0a6c1370339052e3da8d30805f416c971905f20b64b8c0378187029a00bc079814a830f262482d80db005e41540739040829b061c82d92e300de00e482090590296414c1c48049029a41720ced2dd00de278482d8ad3031e41047e98f8d048a07e407885a6831f015c02f8fd3026e414a0c3c98920a904560209050819f0f043398115019e138a0a6c8cb0b3e234c56840b784aa19cc1258284808310d401c80b720aa416c020865312de053425f806f0072417c82c90331f1a414c22a84ad23062b720a6c06f0339010625f8435007202dc037905b029a010409b92b3255a061c80d877b031e41bc82383012071063e21a80e1034a1cdc0d04041829a10d401c80b700de05448208209008224340c74041807201bc21a80b7029a054482082090ce201044f080e70f9640cc12286b720e1010601c806f086a02dc0a6815120820824218906b20de3f6481c906d1f260e2400982350d7201048de9028841327840c39055034b039c0d29069048a40da0d2d05f01ce0914474903a830f007c54d8f951f262b3c7cb415193ca416a0a6c27b026e02b64d3905280df416c01c821926361c3c52e842919ea00d46188c211cba244c946863d0c82194c17a824304be02b407a806f01d2081c13683fd029a01040a881a5030e243417f41a5a09e412c823904d112624348224187830e40ec81f9039207a224c4869036830f300c1c4905e82a3410c7ea90350476419a0a6c2810a4a1dac0ca859b20b2414482984ad058a40ca09cc3490b0d046608c855e819f195412684a30c0e1884698407b844a155a02ac2170cde1cec20e86648073416c02a8211007201ec327870f0cda054406782f5062a0c240b3873b027205340c3906d1f2e40840f1902a830f061c7c9901f208e087c81441879f1a409422a85cd03c640620a6c18f0436418c7c7901d2086409c832816301d904e60d28c4e81db15240fe40cf80f641440a8864f0e1e00e402a82111f1a406c82a81e3204a132c0c1404181da010202ac0550c9e033c104828d19e207c40f2830f20b5033e02a80ce821733c46b781e4819f33c40f78d6f04be079202ac64f053e082a01cc0b3030e193c3368a1d0c9e0a7c3368039128a1afa01cc07b246e05f406781e9029a193c387826713c2095414f818f02721b2c124803904c215f41fd82b1094e09ac02a826f20c6410c8339061206a2a24085426f93c2410443c8ca908aa))) (q (ReplayFast.packedGroup 6 0x447a07dc12301f5024e91b80b30cde1b6c0b58771062e14a404940618cde11a403091270db605ac3b8806d016648dc18b85290742024e380819f0eb901b633786db0ee205ac28e825f04ce0e345128b17083a08a4049875d0b5a1e4c3cb806d02b9035e3298153041a085c39d80d38dc2194c1a582ec81a31ddc065c08f0ec5031e337808f0ebe1a4c34780c9032e1e5447a84f303ca06c40f340bf886629fc0ec406180c2448428e912680c302fc0308469018d0326209866f0d261a3c0478bdf0f2e1d7a063c4fd224e030e0b5926123e60e3205fc66f1fee02bc72e8d03042a08a489380b98db61dc40a3898d0eba1e5c5ef40af80ea00ac930866f1b0e1a4c6818777063102ae31c88e71dad029e32787510f2e1ac458c40a3a46e08a204cc40f07f20892048c29d057d023e349868f09e6333a03ac0f716ca260c3f3836d00ea497c041c41d0e7607ba03ac9f1014501c6315806d8c6214ba026c0e70489010e2d0810a807f00341c48231245e20aa019d2c5028d00ae0d380eb00da00ac0c981cb006610b418682470a3d00ce01588cd01d6069c0368193039600cc021804d038a20641ca878708862fdc8f9803f03ca0c3449f402b80da0024019804d005616dc3028601132201c48f98361075631848704071805618144c886010bfe16dc075806d00860024019804d034e098c1d58411133a31845b88075245900ae07580430012069c047844304c601c431485d71326107c44e8377062e2394015842d0b2a4382038c08f088601b404180c900e2248c3c385c103ce164c1868229100210b2047c06d0106032449180eb00861e1c2ec81cd0b820d846818890810701c449181a70102020c133895e80e303ac03680430f0e069c31586310196020c1b984e9113a01c4296851f2462244a03ac31721c101c60d3808100da03ac186842d03961744057406d80661e1c02681a701d601d403680810106098c2fc80710bb2188c24885c080e3069c03680830066013407580750102098c2fc85d904ce4b7424e406d924601c403a80eb009a00cc0ee85d909ea127472e806d256101c603a80330f0e0134075844300e2098c2fc806d01ae18ac31186310b821cb4047407580da069c0758075013218a4318889f012207542df849d04ce397450980b8813301d40478091812209740a1409182de0c3428f408f8f0e069c075889d03aa175c29683171226147c1bd922c80eb1e1c0d380eb0c3e18842db81930392183c44e918f0a5a4acc0a240338066248c0d380eb04a60434221807500da127401fc6290bbe2272019c08f00660f840484033811e00fc4918787034e264c28f8033049e095c12d81e506da0c440ac8f5f1e7614b2019c51f132600fc49180eb0172110c03a85df093a20ec33987ab00660db434e4091811e069c0b7809107260794127848901722fdc17082ac812305bc04781a701d614d434181e51ed20042047c39d15cd00ae038803f0f0e069c4c88535038e227c0f2862b0c6205bc188802a80f3448431c910e80eb02e427a844280e3069c04182c9088501b6075804280bb04141958547005203947bd8db102122e6201fc03f11c9013607b81a7060e07c428f81f306f610b41cc899d05d5010e008803f829a002401f92d121c100fe0048433029a10bc32284310c82013401f805d0ade0a4c036902f0086356c1fe8071055e183c0614071885e1914218864112fe1b1c0d24043801210cc0a6806d205e10bc026805d052615bc01f90a5001e251c038897f013202444ac890303a60fdc4b08133123e010c0f78079032101c6026806d085e10c4485807109a6359c06984e925f61fca038c42f086201b41578433009a01742b7814d00120a4c4a3902f007e104c852800f0c8a190431186010c1a06640e983ef12b21afc4b0808f0266240c48f8043047501b601f800f00e20a8c1fe83f100da106c217804d08660534004805d052615bc85280c7007e061c4b0807107fa251c099891f054601b421884d10c6213a44b8817680e3031c01f8187011610bc0268433029a002402e82930ade0184016919b12b202fc34b81bd0435017601f805d018e0afc02e80c7007e0134038405d809a1914691805d03a6034202ec433007e003c218805d0f2610041fa83fb09f501760a680090c8a348c0d0805d0c8a10bc21886410d8e1afc27684d3198e082202ec009029a40bc01f804d214a10bc218805d00ea02ac3ce82af014d02ae817842f0c8a10c432080ab055e030e2b184d2815710bc32284310c821b1c053c1a512a901d6219800f085e18843cf8177122201d405383f9127604d44ac8e1b0331029e2198647085e19041d7840280eb0fcc1f7893b0266254202ec42f0866053400486451a46013481790cf007e191c320827d00ba0fbc1fa87270e5e162c2b5826921bd01760a686451a4600fc02e879f039e002481790cf04fa003c32286410332180436390de80bb0534026805d00ea19146918433001e10c40d781990b82030c0b040758866191c217864115560eba02ec03f009a10cc0078647085e19044ce805c807f00240a6803e80bb0ebc0c8404d80120534026803f807e4382026c1c700ba10cc007842f043e029c02680090866053402e80750c8a348c0078647085e1904055815f0d120b8c0f7856900f219aa055c40f0c8a190409d86c70341) (q (ReplayFast.packedGroup 6 0x16fc8c7920f094e436c7f590cf01ce015c4958fa904420102022c03700ea4352021c00901e200dc03a818121aa00048c784a721b63df4852403780ea19bc0fa8043001e03e407880eb1a9200dc022804b00c2015403680c280ab446489e90bf22a2400484a913300b20172025c07525c601ec88c4045a31e129c55d8075008600dc967800f0cde352407580f101f2036c0fa9119220e454485f909500e200a4412854d065645e42f293151ff5010e0218abb0081010e01b80410a3a030c036825f0146024a020c0750cde0024870804b223201c4021804501fe1fdc06b8431042e09943bb83950081011600490e1008601d488c807100964b3c883866f00aa01a482d805b004a011491b80b302fa24341a481c7229644cc0af827d095a14e45e887bd087a1b2424188670d2220a4121851a808b002403a911900e24384021804b00aa01a482d8025259e441c02d9151006e02fc3e4807f0102166c2df9133095e2f1c02280a081030024870804b008601540cb404180821a4a03fc00921c2012c0218055006e2b0c03f875f0cde1d8c01b81990932059c20c82650ea2031c357918e80ff2b0c33785bf00fe35f2034c0370cde2e2c0e285bf0a6a01a44a08ac300ff09940474069816605fc520405584520cdc034404380fe42fc03a911901c6002403890e1009600dc96791070cde015418d808122a202340218381084e045c16e84d906de07b442084a7048620a48c78ed72265023685f91510a9a00a400490e10b3616fc899805f230e26148a5905b0c9e07ac3f182a1163249043798090808742fc0048075223201c4870804b00fe015404091510a9a0c6c01480e3259e441c021863f033206d41fc892702820d5458c84a70ff2092c136918f1052090c27391328087020433787650ec60fec3bb8042810300dc33780ff06960ce40a986e10862107411480d080ff002403a911900e210d4870804b006e19bc03f80810dc2035c1328777072a032a040c66f0ade1b9c2de80bf06b648dc0598523045215c43cc876480ff10c404a8d490add015685f800921c2012c03f80548097097c0254055801201c4870866f0102047432980d301ae083402a841d0eee16ca040d1510a9a0cac4b0801080ff00248708069842e4894106404b842a07ba020c429006e23d424192cf086a19bc02582ff008200bc07580b303e6034c06487750d0a127c6238623010201fc503806881031b9c1ad85bd01f501fe2b4813910f101a601287bf10e201ac899404180ea4b3c01b804b05fe02fc0208661004a01d401b8429125a02fc3378777011e1a3c3af84f317be127c35885e707ae0bd40b4831b00ee2e3a025c429006e344c03a866f012207943bb808f0d1e1d8c3af8b8b17be1b84053403780ea00ac1338e5d1b0e10a40578d03042a08a401b8319081e06b479780550a6a2f7c67983550dc2047a01bce5d042a099c33780b88003000403f90e0800301c496786271fd6000401b804b20fa433c06f90e102d632d411083811f52007c62d8243131a49842798e3a80973fac0008037259e189c86c85bd0302166c967807100ea433c86d80771ef63b0c22f90a5003e4614443888d1f5220a442380ab0702360c207803521c100de00b907c80033fac967862721b201c4000902f004a12bc01b81b50096166c2de818d08e6056c43787e5013602d40408bc713d201a486790db100607dc53381c70a8e4292040c0e301ce42a47d581c7100607da025c071095e0094967804b036a01c44f488030162056c0fb81c708024294665892721c500de86c8001205e4b3c3138037010227a440180b1196a4382040c071004a4b3c025c08121b6039c3e5886d0dde433c871809f046a241c86f4037a1b201c4000902f095e4b3c313859b0b7a00dc4f490db06d614e42a385b5214900de03884af0b3611cc43885bd004a1efc07390da80033fac967862721b202340758071006e00044f48803009642942a380b102b607dc0e581990b360dac8c384a70c26437a058c3950201012e40180e701d607140b6898f0b6a0c6c29c8127035207dc2098365069a0bec058890521c500de0738071006e3ea43d48cbb148a4294253853921c227bc5b88a8b122500de0388e7f1cf603f4401804b094e12ac25684a921be02dc85285831ef600dc22985c310ad02de40181c5131e27bc215828f027608a40ad404b948203ac42790a5038a05b44c785b50a72012c1b5821d14d1023686d80818a4e4382038c66f00c210bc3d2806100f610bc046806100f601c42bf90e080e301843268081131202dc0b580e901860e3412f8a2500e21b52074d18f0b7e0f9a05bc06100f64382040c06101024922046c81121c102060308075241e014c03d90d907d600ac4c480f1219e436c83e8fa9214a017c60890e30ca24a0a03dc989085e01d49718655263602dc922817300f6492407580f1136201bc10b808d04ce361c18c83cd081e3cbc0408055008e0ae2046c98911ea287c13d810680f710bc520842f0caa491497180750cde266403d824b0d26496c3bb8ac30eaa1d4c0ca83c10132023203dc07b131210bc32a924525c601d44cc8173016e4c6c0748a23020d01ee078807a820f44f48a890951f7e304485f40e99db64b8c899407b84ca4c6c32a80e91136085c03d4061a1ae018455d912680c3018488f4105826e) (ReplayFast.packedGroup 6 0x448c25f90fd224e020453891288103019c030874100c612fc3e690fd008a036c329896f0e1e447c7da859f03f20ef47fb803320a101ce039808d01010246004806721ad023603391230012019c86b866d00c213f4002800f0e1e0234540858100ce0184031804501b61f347da912b2252381c0fc859f020a3fda046c067224d0206039806721f901ce0048067071e12fc875406780ce0024040406780ce01cc04886530e8e08447df804500c2078c0464091a2a23efc031804506560354046c0eb212901ce03380630e1e297410c865305ea01cc8a8406780c201142a3806300ce2214443888d070a45e445c8829108e2a5c7f184a7011a3eec25f865f000202447d68fc31f820e2432980ab12de3eda048c06323460112046cb17008a04bc52e82190852023418b8e5d083a318407a406780c20114014806301b6350428a8091097e05ac033870f14ba086432982f5062e39740398a0d2006442404a915480cf018402280631a8214540b584bf01b6151c2828435001e1184049821101363eb47e18ceb07123edc3388067189e211c6298fc08137018458b8045001e078c04d86531c9225bc075909321321114846409b808a01842a3847910d2467c0f18455086a018c27e812f01ee036c2b7809b06360d541fd82dd1a4a1d24075909881370114030854700c611540f18caf065603ac84b4093886a1184030804500c6350428a816b09fa12fc58b8029025e036c3a38e5d122607c43298ee1125a491c17a80931f5a3f0c7c2809580ae0912049c04500c2151c0318455157217340b190968123018427e8b17008a151c21a812f01d6424404684611f76491c0b181e308aa084455c8ee10e8d0236031870f14ba086432982f500e6451a040c08121b203ac03080450052018c86e8001026e12fc8728feb1416433c02b804c8103020403084fd000a01142a3806301ee003c870926921ba439425f8e49219e08dc5154081a1be11a4022806109fa12b47ae87b900ff000486e406d80c2018c1c4805f11b1018e031822300d9018e00480f721aa43dc031910f00fe4444457911501ee4c6c7d8865501b619c47a68a1f092e3fcc82084a708c901fe02280f700124354031910f26363ec400d90f700be01fc0408a0313ba4acc88c408180c203dc06d8a350002447203fc0f72229018e03f804500c2151c01480f721ee002486a80db222a018c8888671026e019c7f98057148a1f2c7d88bb7144d018e03f804500c203dc87b800921aa036c02f80631f621ea40758a0280c701140308547005203dc06d870f14ba0864327831700c6319488b407f81ee446203ec21918c501ce022802901b615342e691c103f901b607b89f680c7445472e816480c303e4030800921b50156329800f071e4c14966805503de07cc6818063081e0c541e18239047e07fc3218ce50e7e0f743124063a60a194c2fe4061915201b4896806122762a8c03e86d922790186036912d01ee444c03086531a521c3c8a080731f710186036912d021e44fc02280f72226018c890854d099e4504097913d162e088c06d8ffb00ae29147dc80eb00020182036c063224203dc889804501b6017c03f913b095a01b47fd892b1f721c3c52e865305ea44fc89e88c3062e028203fc00f00fa28a489c407d80c64484002870f1f72115407b9113008a44fc89e88db15022b02036c06d0432397489c406d80c64484256805f01b63ee465d80eb121d018e007865500c601b42e9807d008a4c6c7dc801b00c6036c8a0912d227212fc880875703f2017c10a8ffb048a099c6c3890f02362684059407da6363ee403186551a5201b48a08073a272011406d84bf1e9a44040fc8ffa80c744fc98d8fb9227a4c6c022812f0caa01bc3148b17007201d4487801b1152088c03982f500960c540f7873b1e52026403e81950ed644e47a6804501ee036c889912d0656018c5c7407d8caa0114097931b00de2c5c01c801b115201cc02586311a9e44e403dc655254229641bf867107620f043484073a63618a432a8d59162e01d448786311a9e129c06d81f303e21c0c3838243042a1b6c1e9873b0efe3ca404c8d8701b22b0c0488195005e166c03983db104101d60078a4080e305e42c68eae80db03dc88940558ca60152025c1e9041a0814105404581e200248528045216e012c03680db01d642ec25f8001215a430c02f838918c608647d089ff003e0912025d0b50012429402290b7131242e4038859f009501c6022806d216e01c4856805f131242e432a80db087e20b442286090097012c8614071897e42ea036c0f7216101a6962802e80c333d4214821900f901761c582510e51015612885fc808b011407580f72162003c06d804b21860174030805507624c6c0348a49217a27fc614847f162e40942d3854b142a14f4856405d80ba018603080698ce242ea030c653001e160485f405d8096430c8eb84fd01d603dc85880db14922c5c02a83b10caa4c6c85e89ff049a01bc23b84b7098218a481285a7142a42b4690828480ab475c85a895d2176012c86180f72162036c25f8f4d215a3f941c48057148a318c10c8fa08097000485d404580124292020c01b05d2337201bc02500323ed2000c009000210d40388044800300dc03a8041012a002400090d4808300dc02080438012435a020c0370086002496780450002)))) (q (q (ReplayFast.packedGroup 6 0xc03f80210012000c87240218012000c03180450656036c0108aad219d00860228063065601842a4800300ce002441f88451172222c71788dd21b20ec486f400381ee011409780670caa00f40188b19081e337c1f783f900c213f43a3821700724c6c031800f01b601bc31486311ab2353c01084c101520524991805500ea017417a806d00d205ac0388003000e017c011878d01d901c602a80670caa018427e8045025e4c6c01e806f1ab201a40b5803119be0c6c031800f0e8e085c01c80f71632103c314863107f20084054814900ba0bd42a0884500ea353c26080db0376232c03d406980c6018401e8067004200c466f800f09fa19543a38217007203dc022812f1632103c98d806f0c52356431883f90152052402a805d05ea0fbc991806d00ea353c260912f228e3eec53b909080bb361c4e9870714be1dfa02ac0f7008a04bc0338655007a00c458c8cdf00c213f498d806f0c621d1c1fc80210152052402a8d87228900860338045025e195401e80f700622c642078747042e0084034806300c200f402e8067004213f432a804b26360114097806f0c62052c1e0807510b601c48a391431f7645243d0909080e308ac338928e8043019c018806109fa4c6c022812f0caa00f4037863100ba052c1b88747042e356431480f71632103c01c806301b607cc038807513a61c1c42d868b0efe11fc6c3802f0b3609ec4968021029e4424122915480e303ac033803100c213f498d8045025e195401e806f0c6201740a5837100e6024413d405d808a04bc033806109fa4c6c32a803d00de35641d8838f00ba01c40758073159602b2039c03d00c213f4033931b00c60114097810680e307cc07b8045025e019c32a803d00622c6466f83fb0e8e085c01c89d30e0e2a4434386be80bb0e3c03383b100c213f4022812f2636195401e806f0c621d1c9588d4f094e18a407b80311632337c1f783f90636018c17a804b0a8201b4422918900aa01d45408a59032a06cc0428483093a2a0c0178acb037501560338655008a04bc3a38217007a03dc0188b19081e01a2018c03d00c213f403386550e8e085410b931b00c60114097805501d601cc01883b1071e0a7c39d8743062a0bfc083403180e6019c03084fd263601140978655007a01bc3188d4f094e03dc075807100aa0bd43a3826d042e018c08a814b00ba01b4155805b063200c442d8231071201ee84c8fc318224552039c06109fa019c98d8045025e195401e806f0c62353c052862901d601c402a804b0e8e07fc031881d053a1304881873b093a0c540428129020d01c60758045025e019c03084fd2636195401e806f0c62353c4e48bff0c521d1c02a868d042e0004038883502320dfc0ca407180c213f4022812f00ce4c6c32a803d00de18c46a789c90c521d1c02a868d00960c5403d873b032a0a7414f93011e9a052a036c04500ce018498d803d00c6036c7d69109003603b40b18075210101a6075831880ab019c32a874703fe09b40f9824300aa11ac39d829d00d2361c017803d00c213f4033931b0caa011409780db00de09ec3188d4f094e1ecc022802101b608b441691df01d624b2034c06109fa019c32a874700aa1cec14e81ff08d607cc121826d007a4c6c022812f00de04543188d4f094e440c02d822d0063011401080db104e20b43f291df013a00c47dd405580c213f40f983d107a6098c12880670caa1d1c10b803d00724c6c0318045025e01bc3188d5900e2353c383812d020e288c13d84c1025243fa01ec055007a01cc0f9806904ca440a034c073008a0184033931b00aa01a401e8fad003601b436c86550e8e085c00780db135640cc4b991032216285c6c390ff12b627ac2b3407380ce01a466f803d00da1b6403080550caa1d1c10b931b008a003c18a83170e7626ac4fe829f206644144b991032216285c41890fe80d301b403386550e8e08540a98315011900f6075803d00da1b64033865500c2003c84880ff142e020201ec067007a01cc0f98243011a337c0498069022a011c8a1409384da03f403386550e8e085410b931b008a036c045802100b608b44168aa723be3ef4496829f0e8502360f9806d0db2019c32a8747042a4c6c0a983d30e0a1c046ac871d1a6101ce01e80fd00da1b6403080670caa1d1c10a82172636018c02280db062a054c39d86e519be27644d587350df60a7c1ff90591a62284401091ed00b614e444682450a0a06dc8a7403d80da1b64384806100ce19543a38215042e084498d8063008a036c01e82f5062a054c3728cdf13561cd4039826d022a34c400d80150f5a47b402d85390226223445b80410076141428b84570cb6076c45286a2807b01b402280db03e6090c039801b002a16c40348f0720ae00cc7fe8057262a2fc43ee9277238600f2034c069030501ce03686d900c2019c98d8655001e3eec07f8a171f8601cc7db403d80c2011403386550e8e084403180db0036058c01e8cdd03be139422784591d5e14e4282880d027a140419285f30382146404b406d80ce4c6c031804501b601b4479808d1f7e454c0fc900101233d348a2408d80aa441a036c06700da05cc8a2406d80aa019c32a808d220e44cc0369152811b44cc05e80608103423484c80738b3e01b2033c0672246019c0398001225501ce039806700c601840228091224a) (q (ReplayFast.packedGroup 6 0xc1c00c403180521b1200cc02102a2005c00c892d000227941a2829108d20c14041833d013618fc06681a30062003466f829f012900c63c38d73006225748a040318f0e2acc89e402180221e1c0038469002e00c4017800100be1904217814d001a11842578035081e00842ca809100ba01540d5859b0b8211cc300886f12d6259c8bc8695071202c201ac787000e10bc006814d08d2005c018802f006e0004059818300ee24b417a80c5024221b434a80ad016100c604c8001002219043228abd005202cc0c187c1006236340258319079a0f3c047804c80632c5c0c24029829a190420781cb0b2a02fc0484017800211a400b8029028e00c40178011039631842ca80550c02075a018c075002e00ac72e82151b0e0bd413384290002022c01a8483006100d63c3800700ee003401b84af00d60eb43e988730d2a28048cf81b8806302142318645002100a63c382671a0600ac6c38001063200441e183cd009a021c0e18a590935005e04080108013002405080170126027a00bc7870012005c09b8d8705ea436c073806505b6210400080070f0e436402f90e50f72018200bc787000e002486d8feb00ae011486c80630082010c86a805301ce0034870803507b2005c83e91f304863b5c40d882d1056462444580c100021e1c00390d91cf6436c87287b915b62b7467580310e9e121c24283ec802f1e1c003840f00123fac02b90db01ce318c07e8017046a461401490a503a2360c1f783f100f62e1a020c0090081018e004806300830e04032809f00824382032c0070712000487240638f0e001c0048fa913d23fac02b90db008643540738235003e006c00688c5214901863c3800721b620a443888cf045e08c456d84730e9e1d3412184830d3e1d9c95c90de808700240494041861201c2018cceb0b3e2a4a003c0990f0e440400490cf000e00c410c9103220e397448989f28063001c05489ea800f01d40068009219e001c0188fad003e115401e90ad220e279487b80e70f7623443ee85390a8a21ac88440318012003c86740078012433c003800f829a0042003c075001a00248678fad2206441c0038e5d2566051c09b8211210243fc0f189a7215a002e0bf8010800f441c881800b000e01d40068009219e019413d843114ea4414338800113ca313c88590f7221215142d48785001e22d445f8713215a196401884a70d4100fe03981828077018c55e829100c20792006c03b1fee003403f910e80330294020400d808a447c05e804301ce0b4c06180450076003404c801900fa028c3e64019a24600048938787221e039c89180c3008a00ec00680990f9a44ac2cf801905ae2fac2e78887094e449441488cf000a1ad200cd12b0132443c3e68fb50026030c022803b001a145403c8509007e0cd418d863f0db2006400d8cf3041e44a485a808d224901e6895910f1f6a004c061826d00f24a2455680190036211485a9189179a4a1203cc26d0a2a44ac04c910f0f9a030c18d80791dae20ac450820e80f30c6c1368099221e1f347da80130186011401d800d048647cc84580790f862fc400c90b503c2081a03cd12b1de2467c060817500f10206320864701560cf4040403b8f0e4484022803b223d01e63c38099221e1f3403c403b8076422c89192b3224d00ee01d807f93ca449a01dc07f002a00ea03fd1230086397410c8fb48077443c07080c300be1e1c0088641005a03f402180c3008a448c8938d870002051c17a85950042015402e8a5903ae18042ff819b18c201fc01d802f003202b486340ab8522143418280aa8187026487e40bd8f0e448200cc01920a10236895809904da0a74173859b038a023204cc009013102961658219017a033c67a907b014a03cc10340bf957a48dc0f280a50042116a05ec30714b902e649e801b0b4d01b64da806c816f09f454c409b8732026a058d1371f86115441740af8b1a05ea056c05b0f9d02ae39d813e815300ac4fe40a7826e44d2052c28b053a0792051c0012245009602d802504fa031425987bb0f5a22dc0df86a68143002486e409f8012435204dc33d0fb5026604d8a3906762c5c982825103ca0264008409b83de222400840958caa262404a40998c8a16542114073867a01ca04bc3370692079204ac14b0c6201ba049c9e521c1000e00182128123000c4a0408d80060f1a044c0030ba9020600185ec80ff000c088407b80061a22028c00300a101d6001924880e7000c101407180063b9a036c003245901a600185c880cf000c912406380062d92030c00324bd0176001819080b3000c0af40118006004202ac003033101360018196808b000c96e4041819e07ea00ec01d248d00f607287a88063223c143402781ba0102011c41101a500862088098801f039c529400381d6019c00180210012438c3288045001e43640118031004e287c86e40238006002401190cf001e436401090e300ce016c02b902f01123faa018c00900c2000c01090e300ce003c86c88f321ca018c01190cf009a282c7a690dc80470024001800f21b2019c01090e30ca23a7436c90e0801f03dc03084fd008a019c00180210012438c328800f01b611a426d8fa913f6006c01187b90ffe1e3c817805f00b2433c7f5820124a2094c6138a790481008e004800300ce0084871865125064372010c0210006002451c40218012) (ReplayFast.packedGroup 5 0x1d400680351386022488d802301ce004c0124019a29a022485e40118012005c01b80050002010c0038009002e00dc005802f00b601d4006801f04fa12cc3348867242a20a404e851b016a090c8f9803c800b001c3c38001001600bc02d802d00ea003401a800513ca01dc008854500321bac527859b125a389c1c84019805a284442c4011800a0004008913115424532008c787000e00144f28077001600bc02d8075001a007c01684b3016e008c329896f08aa0e44654400580ce001c3c3800100ea00b4230800b005e016c0068035000a340c0089247007e0d14010833d0052452c4ae856f195e2ae400c8131217d00fe3c3800700ee452c05b80190a8e3f9409b90b6802302643c38007006a01d4005802f00b600140f98d03000200340088305055601dc73a914b016e00642a28023814e400a00cc00700b6293c00a90948023033418c4005805a097c1328019012e012c107818307fa014405780588003001c3c3800b005e016c0168075001a00d4002801104ca059c000803f00331db40038267005a24b4121800d003e477c416822d04da049420e8019068a00a44ae88d0803300b44968019217e008c88c90951822454201fc0070f0e099c496802f00b6279403b80408003001c008826502ce099c005802f00b600b403a800d006a02cc14f803f12d2244c18b82c70002013400c80e717d10136003802d001a277400989cf138e277c11987a2807f001c008826502ce002c017805b00ea00340168035009a000401f911901ce00f40098018809b1e1c002804a8023001c005802f00b601d4006802d006a340c0f9801102fa0c1c18b911901ce00f400980418002006201ed133026e4002008c787000a0044010833d1e7d00a622a800c802307bc108800b005e01d4006802908aa1e1c03b8a85002100a6003800b005e016c03a800d005a00d409b8391007a013426590b6802301147fc400b8052001c04c82430016089c0168075001a01140f9801108c21154094808112c600042ca87c0801701d40068041026e361c008845505ea0204888804d00164b1485b85cd2269013609b81472265010603a800d003e00b401a804508aa3fe40098583216e01043dd88d10fba14e42a2886b22690106022803501ce01340209110809b1e1c070807702aa41d2014c075001a00b42308455002219044a78267009600a40c140378012003c01b4043808a44c2020c307007d00de00b80451f6d00d63c38045225900c63c389e52279005e00b800880430a440c183050105006600387872326006412291131f6200f485840198f0e45047e1803d2185005e00b8021052200fc18280830062))) (q (ReplayFast.packedGroup 4 0x47cc48992370022004c36d802b00d2385c09540138206001a008d145000e39d41368049001a1fdc10c800b01ce00148f9824309ce209c4169179000e001402f8fbb08aa02ec4178ffd0066415a001c7870002000c89c400b8f0e44e2001c00121221e1c0048001000601dc002800b002200b400a8075001a451400991470ca61fdc1a786d9042e007441989c1038a14e46b990568027001c02f801f0f9621b453140119f760534472400b8012000400580032229002e00580090002004485d80070002001402f8c11228d00463c3800300ee001c3298015000a017c85d801b02c62fc411a91ef070200441068211004e113c00985fb101a04f42cd82d5036a2abc0ca40138a72151c225800c8023001c002805f002a006c0b1831b17321ccc2a381b5001a21542cd805480170024000800f1f75000e0078fbb2122001c0188003001e0d14002805f01c200540058011001a257442c4011813200142348655008e00ec340804f2289002e003801501c20d14002805f02a202e4005800d146a1e1c32a834505220014234803900de02546ac80ef0312454a005c00700be25746b8400380064512002c045225d00060048017006e01d4006803500020014059840f002214e42a285470032002c4ae90b70ca625bc85f400b800e02cc207800b005e) (q (ReplayFast.packedGroup 1 0x1c91b9145062e00ac03640078432244c8a24005801e001c008800b000a3eec8a2914723e6090c0098ed7104e45e453180750019004e04c9145062e) (ReplayFast.packedGroup 0 0x90002000c002911512d24512002c099000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39501 : (runProg 6 (evenMask 217) (s39501,get4 s39501 0) p39501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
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
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  intro h50 h52 h66 h67 h69 h77 h82 h98 h116
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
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
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u34 := (R u52 (R u50 (R u49 Z2525 49) 50) 52)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s39501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,(R (R (R Z6998 u34 34) u58 58) u98 98),(R u1 Z3 1)⟩,⟨Z969,Z4906,Z969,Z969⟩,⟨(R u96 Z1608 96),Z5393,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),Z6134,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3679,(R (R Z7228 u34 34) u98 98),(R (R Z294 u66 66) u69 69)⟩,⟨Z1172,Z4982,Z1172,Z1172⟩,⟨(R Z1923 u69 69),Z5618,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2731,(R (R Z6412 u34 34) u98 98),Z2731,Z2731⟩⟩,⟨⟨Z471,Z4020,(R (R Z7645 u34 34) u98 98),Z471⟩,⟨(R (R Z1333 u18 18) u58 58),Z5065,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5740,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R Z2994 u114 114),(R (R Z6544 u34 34) u98 98),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u77 Z648 77),Z4632,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1466,Z5225,Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z5868,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3210,Z6715,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3503,Z7051,(R u1 Z99 1)⟩,⟨(R Z1040 u116 116),Z4922,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u96 Z1652 96),Z5511,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),Z6172,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z334,Z3758,(R Z7275 u58 58),Z334⟩,⟨Z1193,Z5000,Z1193,Z1193⟩,⟨(R Z1973 u98 98),Z5656,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6446,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z501,Z4120,(R (R Z7734 u34 34) u98 98),Z501⟩,⟨Z1370,Z5107,Z1370,Z1370⟩,⟨Z2165,Z5775,Z2165,Z2165⟩,⟨Z3041,(R (R Z6567 u34 34) u98 98),Z3041,Z3041⟩⟩,⟨⟨(R Z694 u13 13),Z4740,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u77 Z1508 77),Z5271,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R Z2318 u13 13),Z5986,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3260,(R (R Z6769 u34 34) u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z165,Z3557,(R (R Z7118 u34 34) u98 98),Z165⟩,⟨(R (R Z1094 u69 69) u81 81),Z4938,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1797,Z5545,Z1797,Z1797⟩,⟨(R u113 Z2513 113),Z6228,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z375,Z3857,(R (R Z7360 u34 34) u98 98),Z375⟩,⟨(R u96 Z1232 96),Z5019,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2016,Z5692,Z2016,Z2016⟩,⟨Z2836,Z6480,Z2836,Z2836⟩⟩,⟨⟨Z538,Z4220,(R (R Z7753 u34 34) u98 98),Z538⟩,⟨Z1399,Z5138,Z1399,Z1399⟩,⟨Z2201,Z5813,Z2201,Z2201⟩,⟨Z3105,Z6601,Z3105,Z3105⟩⟩,⟨⟨(R Z748 u13 13),Z4775,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u32 Z1535 32),Z5339,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,Z6036,Z2342,Z2342⟩,⟨Z3322,(R (R Z6846 u34 34) u98 98),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z247,Z3620,Z7137,Z247⟩,⟨Z1137,Z4958,Z1137,Z1137⟩,⟨(R (R Z1867 u98 98) u116 116),Z5579,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u52 (R u50 Z2643 50) 52),Z6268,(R u52 (R u50 Z2643 50) 52),(R u52 (R u50 Z2643 50) 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3878,(R (R (R Z7594 u34 34) u58 58) u98 98),(R u1 Z415 1)⟩,⟨Z1283,Z5040,Z1283,Z1283⟩,⟨(R u48 Z2041 48),Z5713,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2930 113),(R Z6516 u54 54),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z565,Z4492,Z565,Z565⟩,⟨(R u32 Z1419 32),Z5178,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2231,Z5842,Z2231,Z2231⟩,⟨Z3155,Z6646,Z3155,Z3155⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4837,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1576 32),Z5363,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),Z6094,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3359,Z6910,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3451,Z7009,(R u1 Z9 1)⟩,⟨(R Z984 u81 81),Z4910,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u32 Z1632 32),Z5409,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2433 112),Z6142,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3703,Z7241,(R Z299 u66 66)⟩,⟨Z1178,Z4986,Z1178,Z1178⟩,⟨(R (R Z1945 u34 34) u54 54),Z5624,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨Z2776,Z6418,Z2776,Z2776⟩⟩,⟨⟨Z475,Z4052,(R (R Z7650 u34 34) u98 98),Z475⟩,⟨(R u82 Z1342 82),Z5070,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2113,Z5744,Z2113,Z2113⟩,⟨Z2999,(R (R (R Z6552 u34 34) u54 54) u98 98),Z2999,Z2999⟩⟩,⟨⟨(R u77 Z656 77),Z4656,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1484,Z5230,Z1484,Z1484⟩,⟨(R u112 Z2273 112),Z5872,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3233,Z6729,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3521,Z7061,(R u1 Z103 1)⟩,⟨(R Z1063 u17 17),Z4926,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u96 Z1656 96),Z5529,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),(R (R Z6193 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3762,Z7325,(R (R Z347 u67 67) u69 69)⟩,⟨Z1197,Z5005,Z1197,Z1197⟩,⟨Z1978,Z5660,Z1978,Z1978⟩,⟨Z2816,(R (R Z6453 u34 34) u98 98),Z2816,Z2816⟩⟩,⟨⟨(R Z509 u66 66),Z4148,(R (R Z7739 u34 34) u98 98),(R Z509 u66 66)⟩,⟨Z1375,Z5118,Z1375,Z1375⟩,⟨Z2178,Z5780,Z2178,Z2178⟩,⟨Z3048,Z6572,Z3048,Z3048⟩⟩,⟨⟨(R u77 Z703 77),Z4750,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u77 Z1512 77),Z5279,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2329,(R (R Z5992 u34 34) u98 98),Z2329,Z2329⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6808 u34 34) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3564,(R Z7123 u54 54),Z187⟩,⟨(R (R Z1120 u18 18) u54 54),Z4942,(R (R Z1120 u18 18) u54 54),(R (R Z1120 u18 18) u54 54)⟩,⟨(R Z1814 u67 67),Z5550,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z6248,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩⟩,⟨⟨Z382,Z3863,Z7370,Z382⟩,⟨(R u96 Z1241 96),Z5023,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2020,Z5696,Z2020,Z2020⟩,⟨Z2840,Z6490,Z2840,Z2840⟩⟩,⟨⟨Z544,Z4236,(R (R (R Z7762 u34 34) u54 54) u98 98),Z544⟩,⟨Z1403,Z5154,Z1403,Z1403⟩,⟨Z2205,Z5824,Z2205,Z2205⟩,⟨Z3121,Z6614,Z3121,Z3121⟩⟩,⟨⟨(R u77 Z763 77),Z4782,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u96 Z1549 96),Z5345,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),Z6058,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3326,Z6865,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z260,Z3647,Z7151,Z260⟩,⟨Z1141,Z4968,Z1141,Z1141⟩,⟨Z1871,Z5583,Z1871,Z1871⟩,⟨(R u52 Z2647 52),(R Z6284 u58 58),(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,Z7598,(R u65 Z434 65)⟩,⟨Z1299,Z5045,Z1299,Z1299⟩,⟨(R u112 Z2058 112),Z5718,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2937 113),Z6526,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z590,Z4556,Z590,Z590⟩,⟨(R u32 Z1431 32),Z5192,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2236,Z5852,Z2236,Z2236⟩,⟨(R (R Z3179 u54 54) u58 58),(R (R Z6680 u54 54) u58 58),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R u82 Z920 82),Z4861,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u32 Z1580 32),Z5369,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),Z6106,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3388,Z6959,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),Z3456,(R Z7019 u58 58),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,⟨Z989,Z4914,Z989,Z989⟩,⟨(R u96 Z1644 96),Z5414,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),Z6154,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z309,Z3710,(R (R (R Z7252 u34 34) u54 54) u98 98),Z309⟩,⟨Z1185,Z4991,Z1185,Z1185⟩,⟨Z1954,Z5637,Z1954,Z1954⟩,⟨(R Z2783 u114 114),(R Z6430 u54 54),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z480,Z4068,(R (R Z7689 u34 34) u98 98),Z480⟩,⟨Z1349,Z5078,Z1349,Z1349⟩,⟨Z2134,Z5750,Z2134,Z2134⟩,⟨Z3018,(R (R (R Z6558 u34 34) u58 58) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4692,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1499,Z5239,Z1499,Z1499⟩,⟨(R u112 Z2280 112),Z5954,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3248,Z6740,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z153,Z3527,Z7107,Z153⟩,⟨(R (R Z1068 u17 17) u53 53),Z4930,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5537,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2481 112),Z6198,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3822,(R (R Z7343 u34 34) u98 98),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1203 32),Z5011,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1993,Z5667,Z1993,Z1993⟩,⟨Z2822,Z6458,Z2822,Z2822⟩⟩,⟨⟨Z515,Z4172,(R (R Z7744 u34 34) u98 98),Z515⟩,⟨Z1383,Z5126,Z1383,Z1383⟩,⟨Z2185,Z5787,Z2185,Z2185⟩,⟨Z3052,Z6585,Z3052,Z3052⟩⟩,⟨⟨(R u77 Z707 77),Z4756,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u32 Z1521 32),Z5296,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2333,(R Z6012 u54 54),Z2333,Z2333⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6829 u34 34) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3591,(R (R Z7128 u34 34) u98 98),(R (R Z191 u66 66) u67 67)⟩,⟨(R u82 Z1126 82),Z4946,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨(R u52 Z1824 52),Z5562,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u113 Z2615 113),(R (R Z6254 u34 34) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z391,Z3870,Z7570,Z391⟩,⟨(R u96 Z1247 96),Z5029,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2024,Z5702,Z2024,Z2024⟩,⟨(R Z2887 u116 116),(R (R Z6495 u34 34) u98 98),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z551,Z4376,(R (R (R Z7766 u34 34) u58 58) u98 98),Z551⟩,⟨Z1407,Z5160,Z1407,Z1407⟩,⟨Z2214,Z5828,Z2214,Z2214⟩,⟨Z3132,Z6624,Z3132,Z3132⟩⟩,⟨⟨Z767,Z4814,Z767,Z767⟩,⟨(R u96 Z1559 96),Z5351,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),(R (R Z6064 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,Z6889,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z265,Z3665,Z7172,Z265⟩,⟨Z1151,Z4972,Z1151,Z1151⟩,⟨(R (R Z1896 u33 33) u53 53),Z5591,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2713 113),Z6292,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3976,Z7608,(R u77 (R u65 Z443 65) 77)⟩,⟨(R Z1305 u81 81),Z5053,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u112 Z2067 112),Z5728,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2975,(R (R Z6533 u34 34) u98 98),Z2975,Z2975⟩⟩,⟨⟨Z600,Z4584,Z600,Z600⟩,⟨(R u96 Z1445 96),Z5198,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2240,Z5859,Z2240,Z2240⟩,⟨Z3189,(R Z6692 u58 58),Z3189,Z3189⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4875,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1600 96),Z5374,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),Z6122,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,Z6974,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3465,Z7042,(R u1 Z89 1)⟩,⟨(R u82 Z1018 82),Z4918,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u96 Z1648 96),Z5454,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2463 48),Z6162,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z320,Z3724,(R (R Z7256 u34 34) u98 98),Z320⟩,⟨Z1189,Z4995,Z1189,Z1189⟩,⟨Z1966,Z5646,Z1966,Z1966⟩,⟨Z2795,(R Z6440 u58 58),Z2795,Z2795⟩⟩,⟨⟨Z489,Z4088,(R (R (R Z7694 u34 34) u58 58) u98 98),Z489⟩,⟨Z1356,Z5092,Z1356,Z1356⟩,⟨Z2143,Z5765,Z2143,Z2143⟩,⟨Z3026,(R (R Z6562 u34 34) u98 98),Z3026,Z3026⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4733,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u77 Z1504 77),Z5258,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2287 112),Z5966,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3253,Z6747,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z159,Z3533,Z7111,Z159⟩,⟨(R (R Z1089 u69 69) u81 81),Z4934,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5541,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z6208,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z359,Z3852,(R (R Z7355 u34 34) u98 98),Z359⟩,⟨(R u32 Z1216 32),Z5015,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2007,Z5681,Z2007,Z2007⟩,⟨Z2832,Z6466,Z2832,Z2832⟩⟩,⟨⟨Z531,Z4196,(R (R (R Z7749 u34 34) u54 54) u98 98),Z531⟩,⟨Z1395,Z5131,Z1395,Z1395⟩,⟨Z2189,Z5801,Z2189,Z2189⟩,⟨(R Z3100 u116 116),Z6594,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z742,Z4769,Z742,Z742⟩,⟨(R u32 Z1531 32),Z5332,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,Z6028,Z2338,Z2338⟩,⟨Z3317,(R (R Z6841 u34 34) u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3615,(R (R Z7133 u34 34) u98 98),(R u1 Z201 1)⟩,⟨Z1130,Z4950,Z1130,Z1130⟩,⟨(R u52 Z1838 52),Z5573,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 (R u50 Z2639 50) 52),Z6261,(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩⟩,⟨⟨Z405,Z3874,(R (R Z7589 u34 34) u98 98),Z405⟩,⟨(R (R Z1278 u17 17) u57 57),Z5034,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2028,Z5706,Z2028,Z2028⟩,⟨(R u113 Z2921 113),Z6502,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z560 u67 67),Z4400,Z7781,(R Z560 u67 67)⟩,⟨Z1411,Z5172,Z1411,Z1411⟩,⟨Z2225,Z5834,Z2225,Z2225⟩,⟨Z3151,(R Z6636 u54 54),Z3151,Z3151⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4820,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1572,Z5357,Z1572,Z1572⟩,⟨(R u112 Z2376 112),Z6076,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3341,Z6894,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z287,Z3671,Z7181,Z287⟩,⟨Z1161,Z4977,Z1161,Z1161⟩,⟨Z1911,Z5611,Z1911,Z1911⟩,⟨(R u113 Z2720 113),Z6408,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3996,Z7636,(R u77 (R u65 Z450 65) 77)⟩,⟨Z1313,Z5058,Z1313,Z1313⟩,⟨(R u112 Z2074 112),Z5736,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2984,(R (R Z6540 u34 34) u98 98),Z2984,Z2984⟩⟩,⟨⟨Z616,Z4604,Z616,Z616⟩,⟨(R u96 Z1452 96),Z5215,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2247 48),Z5864,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3202,Z6700,Z3202,Z3202⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4889,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1604 96),Z5380,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),(R (R Z6129 u34 34) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3425,(R (R Z6993 u34 34) u98 98),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,(R (R Z6999 u34 34) u98 98),(R u1 Z4 1)⟩,⟨Z971,Z4907,Z971,Z971⟩,⟨Z1624,Z5394,Z1624,Z1624⟩,⟨(R u112 Z2430 112),Z6136,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3688,Z7231,(R (R Z295 u66 66) u69 69)⟩,⟨Z1173,Z4983,Z1173,Z1173⟩,⟨Z1924,Z5619,Z1924,Z1924⟩,⟨Z2762,Z6413,Z2762,Z2762⟩⟩,⟨⟨Z472,Z4028,(R (R (R Z7647 u34 34) u54 54) u98 98),Z472⟩,⟨(R u82 Z1335 82),Z5067,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R (R Z2108 u33 33) u57 57),Z5741,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R Z2996 u114 114),(R (R (R Z6549 u34 34) u54 54) u98 98),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u77 Z650 77),Z4644,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1473,Z5227,Z1473,Z1473⟩,⟨(R u48 Z2255 48),Z5869,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,Z6720,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,Z7057,(R u1 Z100 1)⟩,⟨Z1042,Z4923,Z1042,Z1042⟩,⟨(R u96 Z1653 96),Z5521,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),Z6182,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z335,Z3759,(R Z7286 u54 54),Z335⟩,⟨Z1194,Z5001,Z1194,Z1194⟩,⟨(R Z1975 u98 98),Z5657,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6448,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z504,Z4124,(R (R (R Z7736 u34 34) u54 54) u98 98),Z504⟩,⟨Z1371,Z5115,Z1371,Z1371⟩,⟨Z2166,Z5776,Z2166,Z2166⟩,⟨Z3044,(R (R Z6568 u34 34) u98 98),Z3044,Z3044⟩⟩,⟨⟨(R Z695 u13 13),Z4742,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u77 Z1509 77),Z5272,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R Z2319 u13 13),(R (R Z5989 u34 34) u98 98),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3261,Z6770,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z184,Z3559,Z7119,Z184⟩,⟨Z1095,Z4939,Z1095,Z1095⟩,⟨Z1799,Z5546,Z1799,Z1799⟩,⟨(R u113 Z2515 113),Z6242,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z377,Z3859,(R (R Z7361 u34 34) u98 98),Z377⟩,⟨(R u96 Z1235 96),Z5020,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2017,Z5693,Z2017,Z2017⟩,⟨Z2837,(R Z6484 u58 58),Z2837,Z2837⟩⟩,⟨⟨Z539,Z4224,(R (R (R Z7759 u34 34) u54 54) u98 98),Z539⟩,⟨Z1400,Z5141,Z1400,Z1400⟩,⟨Z2202,Z5815,Z2202,Z2202⟩,⟨Z3108,Z6602,Z3108,Z3108⟩⟩,⟨⟨Z749,Z4777,Z749,Z749⟩,⟨(R u96 Z1546 96),Z5340,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),Z6038,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3323,(R (R Z6847 u34 34) u98 98),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z249,Z3642,Z7138,Z249⟩,⟨(R u82 Z1138 82),Z4960,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5580,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u52 (R u50 Z2644 50) 52),(R Z6276 u54 54),(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩⟩,⟨⟨(R u1 Z420 1),Z3879,(R (R Z7595 u34 34) u98 98),(R u1 Z420 1)⟩,⟨Z1284,Z5041,Z1284,Z1284⟩,⟨(R u48 Z2045 48),Z5714,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2933 113),Z6518,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z567,Z4516,Z567,Z567⟩,⟨(R u32 Z1420 32),Z5181,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2232,Z5845,Z2232,Z2232⟩,⟨Z3156,Z6648,Z3156,Z3156⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4840,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1577 32),Z5366,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),Z6096,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3375,Z6915,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3452,(R Z7013 u58 58),(R u1 Z12 1)⟩,⟨(R (R Z985 u67 67) u81 81),Z4911,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u32 Z1634 32),Z5410,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2434 112),Z6144,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z300,Z3704,(R (R Z7248 u34 34) u98 98),Z300⟩,⟨Z1180,Z4988,Z1180,Z1180⟩,⟨(R Z1948 u54 54),Z5625,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2780,Z6420,Z2780,Z2780⟩⟩,⟨⟨Z476,Z4056,(R (R Z7651 u34 34) u98 98),Z476⟩,⟨Z1343,Z5074,Z1343,Z1343⟩,⟨Z2130,Z5747,Z2130,Z2130⟩,⟨Z3005,(R (R Z6554 u34 34) u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u77 Z657 77),Z4668,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R Z1489 u13 13),Z5231,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2274 112),Z5903,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3234,Z6732,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3522,Z7066,(R u1 Z104 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4927,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u96 Z1657 96),Z5531,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),(R (R Z6194 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3763,Z7330,(R (R Z348 u67 67) u69 69)⟩,⟨Z1198,Z5006,Z1198,Z1198⟩,⟨Z1988,Z5661,Z1988,Z1988⟩,⟨Z2818,(R (R Z6454 u34 34) u98 98),Z2818,Z2818⟩⟩,⟨⟨(R Z510 u66 66),Z4152,(R (R Z7740 u34 34) u98 98),(R Z510 u66 66)⟩,⟨Z1376,Z5120,Z1376,Z1376⟩,⟨Z2181,Z5784,Z2181,Z2181⟩,⟨Z3049,Z6574,Z3049,Z3049⟩⟩,⟨⟨(R u77 Z704 77),Z4751,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1514,Z5284,Z1514,Z1514⟩,⟨(R u77 Z2330 77),Z5994,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6811,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3566,Z7124,(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1121 u18 18) u54 54),Z4943,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R Z1815 u67 67),Z5558,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u113 Z2612 113),Z6250,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z383,Z3866,Z7379,Z383⟩,⟨(R u96 Z1242 96),Z5024,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2021,Z5698,Z2021,Z2021⟩,⟨Z2869,Z6492,Z2869,Z2869⟩⟩,⟨⟨Z545,Z4252,(R (R (R Z7763 u34 34) u58 58) u98 98),Z545⟩,⟨Z1404,Z5155,Z1404,Z1404⟩,⟨Z2208,Z5825,Z2208,Z2208⟩,⟨(R (R Z3127 u53 53) u57 57),Z6616,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z764 77),Z4793,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1556 96),Z5346,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2359 48),(R (R Z6061 u34 34) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3327,(R Z6874 u54 54),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z261,Z3649,Z7154,Z261⟩,⟨Z1145,Z4969,Z1145,Z1145⟩,⟨Z1873,Z5585,Z1873,Z1873⟩,⟨(R u52 Z2648 52),Z6286,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3883,(R Z7600 u54 54),(R u77 (R u65 Z437 65) 77)⟩,⟨(R Z1301 u81 81),Z5046,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2061 112),Z5724,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2939 113),Z6528,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z591,Z4560,Z591,Z591⟩,⟨(R u32 Z1432 32),Z5195,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2237,Z5855,Z2237,Z2237⟩,⟨(R Z3181 u58 58),(R Z6684 u54 54),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4866,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u32 Z1581 32),Z5370,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,Z6108,Z2401,Z2401⟩,⟨Z3392,(R (R Z6961 u34 34) u98 98),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3458,Z7020,(R u1 Z36 1)⟩,⟨(R u52 Z999 52),Z4915,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u96 Z1645 96),Z5416,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2456 48),Z6156,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z310,Z3715,(R (R Z7253 u34 34) u98 98),Z310⟩,⟨Z1186,Z4992,Z1186,Z1186⟩,⟨Z1958,Z5638,Z1958,Z1958⟩,⟨(R Z2785 u114 114),(R Z6432 u54 54),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z483,Z4076,(R (R Z7690 u34 34) u98 98),Z483⟩,⟨(R u82 Z1350 82),Z5080,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2135,Z5751,Z2135,Z2135⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z6559 u34 34) u58 58) u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4708,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u77 Z1500 77),Z5240,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2281 112),Z5956,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3250,Z6741,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z154,Z3528,(R (R Z7108 u34 34) u98 98),Z154⟩,⟨Z1070,Z4931,Z1070,Z1070⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5538,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2482 112),Z6200,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z353,Z3823,Z7346,Z353⟩,⟨(R u32 Z1209 32),Z5012,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1996,Z5668,Z1996,Z1996⟩,⟨Z2823,Z6460,Z2823,Z2823⟩⟩,⟨⟨Z518,Z4176,(R (R (R Z7745 u34 34) u58 58) u98 98),Z518⟩,⟨Z1388,Z5127,Z1388,Z1388⟩,⟨(R Z2186 u98 98),Z5788,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z3075 u58 58),Z6586,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z723,Z4758,Z723,Z723⟩,⟨(R u32 Z1522 32),Z5309,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2335,Z6016,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6834 u54 54),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3595,(R (R Z7129 u34 34) u98 98),(R Z193 u66 66)⟩,⟨(R u82 Z1127 82),Z4947,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨(R u52 Z1826 52),Z5563,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u113 Z2616 113),(R (R Z6255 u34 34) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z392,Z3871,(R Z7573 u54 54),Z392⟩,⟨Z1254,Z5030,Z1254,Z1254⟩,⟨Z2025,Z5703,Z2025,Z2025⟩,⟨Z2890,(R (R Z6496 u34 34) u98 98),Z2890,Z2890⟩⟩,⟨⟨Z554,Z4388,(R (R (R Z7767 u34 34) u58 58) u98 98),Z554⟩,⟨Z1408,Z5163,Z1408,Z1408⟩,⟨Z2218,Z5830,Z2218,Z2218⟩,⟨Z3137,Z6626,Z3137,Z3137⟩⟩,⟨⟨Z770,Z4816,Z770,Z770⟩,⟨(R u96 Z1560 96),Z5352,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2363 48),Z6066,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3335,(R (R Z6891 u34 34) u98 98),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z266,Z3666,Z7177,Z266⟩,⟨Z1154,Z4973,Z1154,Z1154⟩,⟨(R (R Z1897 u33 33) u53 53),Z5592,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2714 113),Z6402,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3980,(R Z7613 u54 54),(R u65 Z446 65)⟩,⟨(R Z1306 u81 81),Z5055,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u112 Z2070 112),Z5730,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2976,(R (R Z6534 u34 34) u98 98),Z2976,Z2976⟩⟩,⟨⟨Z612,Z4588,Z612,Z612⟩,⟨(R u96 Z1446 96),Z5202,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2241,Z5861,Z2241,Z2241⟩,⟨Z3191,Z6694,Z3191,Z3191⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4877,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1601 96),Z5375,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),Z6124,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3417,(R (R Z6982 u34 34) u98 98),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3467,(R (R Z7043 u34 34) u98 98),(R u1 Z90 1)⟩,⟨Z1021,Z4919,Z1021,Z1021⟩,⟨(R u96 Z1649 96),Z5466,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2464 48),Z6164,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z322,Z3733,Z7258,Z322⟩,⟨Z1190,Z4996,Z1190,Z1190⟩,⟨Z1970,Z5649,Z1970,Z1970⟩,⟨Z2796,Z6442,Z2796,Z2796⟩⟩,⟨⟨Z491,Z4092,(R (R Z7695 u34 34) u98 98),Z491⟩,⟨Z1360,Z5103,Z1360,Z1360⟩,⟨(R (R Z2157 u34 34) u58 58),Z5767,(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨Z3029,(R (R Z6564 u34 34) u98 98),Z3029,Z3029⟩⟩,⟨⟨Z671,Z4734,Z671,Z671⟩,⟨Z1505,Z5261,Z1505,Z1505⟩,⟨Z2295,Z5968,Z2295,Z2295⟩,⟨Z3254,Z6753,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z161,Z3536,Z7114,Z161⟩,⟨(R Z1090 u81 81),Z4935,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5542,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R Z6214 u54 54),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z360,Z3854,(R (R (R Z7357 u34 34) u54 54) u98 98),Z360⟩,⟨(R u32 Z1218 32),Z5016,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2009,Z5683,Z2009,Z2009⟩,⟨Z2833,Z6468,Z2833,Z2833⟩⟩,⟨⟨Z533,Z4200,(R (R Z7750 u34 34) u98 98),Z533⟩,⟨Z1396,Z5132,Z1396,Z1396⟩,⟨Z2191,Z5805,Z2191,Z2191⟩,⟨Z3101,Z6596,Z3101,Z3101⟩⟩,⟨⟨(R Z745 u13 13),Z4770,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u32 Z1532 32),Z5334,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u77 Z2339 77),Z6030,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3319,(R (R (R Z6843 u34 34) u54 54) u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3616,(R (R (R Z7134 u34 34) u58 58) u98 98),(R u1 Z206 1)⟩,⟨Z1131,Z4951,Z1131,Z1131⟩,⟨Z1853,Z5574,Z1853,Z1853⟩,⟨(R u52 (R u50 Z2640 50) 52),Z6262,(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩⟩,⟨⟨Z406,Z3875,(R (R Z7590 u34 34) u98 98),Z406⟩,⟨(R (R Z1279 u17 17) u57 57),Z5035,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2029,Z5710,Z2029,Z2029⟩,⟨(R u113 Z2924 113),Z6504,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z562 u67 67),Z4432,Z7799,(R Z562 u67 67)⟩,⟨Z1412,Z5173,Z1412,Z1412⟩,⟨Z2227,Z5836,Z2227,Z2227⟩,⟨Z3152,Z6638,Z3152,Z3152⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4821,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1573 32),Z5358,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),(R Z6084 u54 54),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3351,Z6905,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z288,Z3672,Z7216,Z288⟩,⟨Z1162,Z4978,Z1162,Z1162⟩,⟨(R Z1919 u69 69),Z5612,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2724 113),(R (R Z6409 u34 34) u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4008,(R Z7638 u54 54),(R u65 Z452 65)⟩,⟨(R Z1328 u18 18),Z5061,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u112 Z2076 112),Z5737,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2985,(R (R Z6541 u34 34) u98 98),Z2985,Z2985⟩⟩,⟨⟨Z617,Z4616,Z617,Z617⟩,⟨(R u96 Z1456 96),Z5216,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),Z5865,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3206,(R Z6708 u58 58),Z3206,Z3206⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4900,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1605 96),Z5381,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),(R (R Z6130 u34 34) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3427,(R (R Z6994 u34 34) u98 98),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,(R (R Z7000 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z980,Z4908,Z980,Z980⟩,⟨(R u32 Z1628 32),Z5404,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),Z6138,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3699,(R Z7233 u54 54),(R (R Z296 u66 66) u69 69)⟩,⟨Z1175,Z4984,Z1175,Z1175⟩,⟨Z1928,Z5620,Z1928,Z1928⟩,⟨Z2774,Z6414,Z2774,Z2774⟩⟩,⟨⟨Z473,Z4044,(R (R Z7648 u34 34) u98 98),Z473⟩,⟨(R u82 Z1338 82),Z5068,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R (R Z2109 u33 33) u57 57),Z5742,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R Z2997 u114 114),(R (R (R Z6550 u34 34) u54 54) u98 98),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u77 Z651 77),Z4648,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1477,Z5228,Z1477,Z1477⟩,⟨(R u48 Z2261 48),Z5870,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3222,(R (R Z6721 u34 34) u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,(R (R Z7058 u34 34) u98 98),(R u1 Z101 1)⟩,⟨Z1044,Z4924,Z1044,Z1044⟩,⟨(R u96 Z1654 96),Z5524,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),Z6184,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z336,Z3760,(R (R Z7322 u34 34) u98 98),Z336⟩,⟨Z1195,Z5002,Z1195,Z1195⟩,⟨(R Z1976 u98 98),Z5658,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6450,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z506 u66 66),Z4128,(R (R Z7737 u34 34) u98 98),(R Z506 u66 66)⟩,⟨Z1372,Z5116,Z1372,Z1372⟩,⟨Z2168,Z5778,Z2168,Z2168⟩,⟨Z3046,Z6569,Z3046,Z3046⟩⟩,⟨⟨Z697,Z4744,Z697,Z697⟩,⟨Z1510,Z5274,Z1510,Z1510⟩,⟨Z2327,(R (R Z5990 u34 34) u98 98),Z2327,Z2327⟩,⟨Z3262,Z6772,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z185,Z3560,Z7120,Z185⟩,⟨Z1103,Z4940,Z1103,Z1103⟩,⟨Z1808,Z5547,Z1808,Z1808⟩,⟨(R u113 Z2516 113),Z6244,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z379,Z3860,Z7363,Z379⟩,⟨(R u96 Z1236 96),Z5021,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2018,Z5694,Z2018,Z2018⟩,⟨Z2838,Z6486,Z2838,Z2838⟩⟩,⟨⟨Z541,Z4228,(R (R (R (R Z7760 u34 34) u54 54) u58 58) u98 98),Z541⟩,⟨Z1401,Z5147,Z1401,Z1401⟩,⟨Z2203,Z5816,Z2203,Z2203⟩,⟨Z3109,Z6604,Z3109,Z3109⟩⟩,⟨⟨(R u77 Z761 77),Z4778,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1547 96),Z5342,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),Z6050,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3324,Z6849,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z256,Z3644,Z7143,Z256⟩,⟨(R u82 Z1139 82),Z4966,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R Z1869 u116 116),Z5581,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 Z2645 52),Z6278,(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨(R u1 Z421 1),Z3880,(R (R Z7596 u34 34) u98 98),(R u1 Z421 1)⟩,⟨Z1293,Z5042,Z1293,Z1293⟩,⟨(R u48 Z2048 48),Z5715,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2934 113),Z6520,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z580,Z4520,Z580,Z580⟩,⟨(R u32 Z1425 32),Z5182,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2234,Z5846,Z2234,Z2234⟩,⟨Z3157,Z6652,Z3157,Z3157⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4843,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1578 32),Z5367,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),Z6102,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3384,(R (R Z6922 u34 34) u98 98),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3454,(R Z7017 u54 54),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z986 u67 67) u81 81),Z4912,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u32 Z1642 32),Z5411,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),(R Z6150 u54 54),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z306,Z3706,(R (R Z7249 u34 34) u98 98),Z306⟩,⟨Z1181,Z4989,Z1181,Z1181⟩,⟨(R (R Z1950 u34 34) u54 54),Z5632,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R Z2781 u114 114),Z6422,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z478,Z4060,Z7660,Z478⟩,⟨(R u82 Z1347 82),Z5075,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2131,Z5748,Z2131,Z2131⟩,⟨Z3006,(R (R Z6556 u34 34) u98 98),Z3006,Z3006⟩⟩,⟨⟨(R u77 Z660 77),Z4672,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R Z1490 u13 13),Z5235,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2275 112),Z5918,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3235,(R (R Z6738 u34 34) u98 98),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z141,Z3524,Z7095,Z141⟩,⟨(R (R Z1065 u17 17) u53 53),Z4928,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u96 Z1658 96),Z5534,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),(R (R Z6195 u34 34) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3764,(R (R Z7333 u34 34) u98 98),(R (R Z349 u67 67) u69 69)⟩,⟨Z1199,Z5009,Z1199,Z1199⟩,⟨Z1989,Z5665,Z1989,Z1989⟩,⟨Z2819,(R (R Z6455 u34 34) u98 98),Z2819,Z2819⟩⟩,⟨⟨(R Z511 u66 66),Z4160,(R (R Z7741 u34 34) u98 98),(R Z511 u66 66)⟩,⟨Z1379,Z5121,Z1379,Z1379⟩,⟨(R Z2183 u98 98),Z5785,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3050,Z6576,Z3050,Z3050⟩⟩,⟨⟨(R u77 Z705 77),Z4752,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1519,Z5287,Z1519,Z1519⟩,⟨(R u77 Z2331 77),Z5998,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6819 u34 34) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3575,Z7126,(R (R Z189 u66 66) u67 67)⟩,⟨(R u82 Z1122 82),Z4944,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨(R Z1817 u67 67),Z5560,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2613 113),Z6252,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z385,Z3868,(R Z7390 u54 54),Z385⟩,⟨(R u96 Z1244 96),Z5027,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2022,Z5699,Z2022,Z2022⟩,⟨Z2870,(R (R Z6493 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨Z548,Z4276,(R (R Z7764 u34 34) u98 98),Z548⟩,⟨Z1405,Z5156,Z1405,Z1405⟩,⟨Z2209,Z5826,Z2209,Z2209⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6620 u58 58),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z765 77),Z4799,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1557 96),Z5347,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2360 48),(R (R Z6062 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,(R Z6876 u54 54),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z262,Z3651,Z7156,Z262⟩,⟨Z1148,Z4970,Z1148,Z1148⟩,⟨(R (R Z1892 u33 33) u53 53),Z5588,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2708 113),Z6288,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3885,Z7601,(R u65 Z440 65)⟩,⟨(R Z1302 u81 81),Z5049,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2064 112),Z5726,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2942,Z6529,Z2942,Z2942⟩⟩,⟨⟨Z593,Z4564,Z593,Z593⟩,⟨(R u96 Z1440 96),Z5196,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2238,Z5856,Z2238,Z2238⟩,⟨(R Z3182 u54 54),(R Z6685 u54 54),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4867,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u32 Z1582 32),Z5371,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),Z6118,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3393,Z6963,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3460,(R Z7029 u54 54),(R u1 Z37 1)⟩,⟨(R u82 Z1016 82),Z4916,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u96 Z1646 96),Z5417,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2458 48),(R Z6158 u58 58),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z315,Z3716,(R (R (R Z7254 u34 34) u58 58) u98 98),Z315⟩,⟨Z1187,Z4993,Z1187,Z1187⟩,⟨Z1959,Z5641,Z1959,Z1959⟩,⟨(R Z2786 u114 114),Z6434,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z484,Z4080,(R (R (R Z7692 u34 34) u54 54) u98 98),Z484⟩,⟨(R u82 Z1351 82),Z5082,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2136,Z5760,Z2136,Z2136⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z6560 u34 34) u58 58) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4720,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u77 Z1502 77),Z5241,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2285 112),Z5958,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3251,Z6744,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z155,Z3530,Z7109,Z155⟩,⟨Z1077,Z4932,Z1077,Z1077⟩,⟨Z1765,Z5539,Z1765,Z1765⟩,⟨(R u112 Z2483 112),Z6202,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z354,Z3824,(R (R Z7353 u34 34) u98 98),Z354⟩,⟨(R u32 Z1210 32),Z5013,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2001,Z5669,Z2001,Z2001⟩,⟨Z2829,Z6462,Z2829,Z2829⟩⟩,⟨⟨Z519,Z4184,(R (R Z7746 u34 34) u98 98),Z519⟩,⟨Z1389,Z5128,Z1389,Z1389⟩,⟨(R Z2187 u98 98),Z5797,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3081,Z6588,Z3081,Z3081⟩⟩,⟨⟨Z724,Z4760,Z724,Z724⟩,⟨(R u32 Z1523 32),Z5312,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u77 Z2336 77),Z6022,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6839 u34 34) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3613,(R (R Z7130 u34 34) u98 98),(R u1 Z195 1)⟩,⟨(R u82 Z1128 82),Z4948,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R u52 Z1828 52),Z5564,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2617 113),Z6258,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z403,Z3872,(R (R Z7578 u34 34) u98 98),Z403⟩,⟨Z1255,Z5031,Z1255,Z1255⟩,⟨Z2026,Z5704,Z2026,Z2026⟩,⟨(R Z2891 u116 116),Z6498,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z557,Z4392,(R (R Z7768 u34 34) u98 98),Z557⟩,⟨Z1409,Z5164,Z1409,Z1409⟩,⟨Z2223,Z5831,Z2223,Z2223⟩,⟨Z3138,Z6628,Z3138,Z3138⟩⟩,⟨⟨Z775,Z4817,Z775,Z775⟩,⟨(R u96 Z1561 96),Z5353,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2364 48),Z6070,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,Z6892,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z267,Z3668,(R (R Z7178 u34 34) u98 98),Z267⟩,⟨Z1159,Z4974,Z1159,Z1159⟩,⟨Z1899,Z5597,Z1899,Z1899⟩,⟨(R u113 Z2718 113),Z6404,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3984,Z7616,(R u65 Z447 65)⟩,⟨Z1307,Z5056,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z5731,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2979,(R (R Z6536 u34 34) u98 98),Z2979,Z2979⟩⟩,⟨⟨Z613,Z4596,Z613,Z613⟩,⟨(R u96 Z1450 96),Z5205,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2242,Z5862,Z2242,Z2242⟩,⟨Z3192,Z6696,Z3192,Z3192⟩⟩,⟨⟨Z936,Z4878,Z936,Z936⟩,⟨(R u96 Z1602 96),Z5376,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2406 48),Z6126,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3418,Z6984,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3500,Z7044,(R u1 Z91 1)⟩,⟨(R u82 Z1027 82),Z4920,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u96 Z1650 96),Z5480,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),Z6168,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z323,Z3739,Z7265,Z323⟩,⟨Z1191,Z4997,Z1191,Z1191⟩,⟨(R Z1971 u98 98),Z5652,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2797,Z6444,Z2797,Z2797⟩⟩,⟨⟨Z497,Z4096,(R (R Z7696 u34 34) u98 98),Z497⟩,⟨Z1362,Z5105,Z1362,Z1362⟩,⟨(R Z2158 u34 34),Z5771,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3035,(R (R Z6565 u34 34) u98 98),Z3035,Z3035⟩⟩,⟨⟨(R Z692 u13 13),Z4736,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u77 Z1506 77),Z5269,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2300,Z5978,Z2300,Z2300⟩,⟨Z3255,(R (R Z6754 u34 34) u98 98),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z162,Z3542,Z7116,Z162⟩,⟨(R (R Z1091 u69 69) u81 81),Z4936,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5543,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2511 113),(R Z6216 u54 54),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z366,Z3855,(R (R Z7358 u34 34) u98 98),Z366⟩,⟨(R u32 Z1221 32),Z5017,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2013,Z5684,Z2013,Z2013⟩,⟨Z2834,(R Z6474 u54 54),Z2834,Z2834⟩⟩,⟨⟨Z534,Z4212,(R (R (R Z7751 u34 34) u58 58) u98 98),Z534⟩,⟨Z1397,Z5136,Z1397,Z1397⟩,⟨Z2193,Z5809,Z2193,Z2193⟩,⟨(R Z3103 u116 116),Z6597,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z746 u13 13),Z4773,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u32 Z1533 32),Z5336,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u77 Z2340 77),Z6034,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3320,(R (R Z6844 u34 34) u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3618,(R (R Z7135 u34 34) u98 98),(R u1 Z207 1)⟩,⟨(R u82 Z1133 82),Z4952,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5576,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u52 (R u50 Z2641 50) 52),Z6264,(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3876,(R (R (R Z7592 u34 34) u54 54) u98 98),(R u1 Z408 1)⟩,⟨(R (R Z1280 u17 17) u57 57),Z5036,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2032 48),Z5711,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2927 113),Z6506,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z563 u67 67),Z4436,(R Z7800 u58 58),(R Z563 u67 67)⟩,⟨Z1413,Z5176,Z1413,Z1413⟩,⟨Z2229,Z5838,Z2229,Z2229⟩,⟨Z3153,Z6640,Z3153,Z3153⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4822,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1574 32),Z5359,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),Z6086,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3352,Z6906,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z289,Z3675,(R (R Z7217 u34 34) u98 98),Z289⟩,⟨Z1164,Z4979,Z1164,Z1164⟩,⟨(R Z1920 u69 69),Z5615,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u113 Z2725 113),(R (R Z6410 u34 34) u98 98),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z459,Z4012,(R (R Z7643 u34 34) u98 98),Z459⟩,⟨(R (R Z1329 u18 18) u58 58),Z5063,(R (R Z1329 u18 18) u58 58),(R (R Z1329 u18 18) u58 58)⟩,⟨Z2083,Z5738,Z2083,Z2083⟩,⟨Z2988,(R (R Z6542 u34 34) u98 98),Z2988,Z2988⟩⟩,⟨⟨(R u77 Z645 77),Z4620,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u96 Z1457 96),Z5217,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),Z5866,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3207,Z6712,Z3207,Z3207⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4904,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1606 96),Z5389,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),(R (R Z6132 u34 34) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3428,(R (R (R Z6996 u34 34) u54 54) u98 98),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3439,Z7001,(R u1 Z8 1)⟩,⟨(R (R Z983 u67 67) u81 81),Z4909,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u32 Z1630 32),Z5407,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2432 112),Z6140,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3701,(R (R Z7238 u34 34) u98 98),(R (R Z298 u66 66) u69 69)⟩,⟨Z1177,Z4985,Z1177,Z1177⟩,⟨Z1933,Z5623,Z1933,Z1933⟩,⟨Z2775,Z6416,Z2775,Z2775⟩⟩,⟨⟨Z474,Z4048,(R (R (R Z7649 u34 34) u58 58) u98 98),Z474⟩,⟨(R u82 Z1341 82),Z5069,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2110,Z5743,Z2110,Z2110⟩,⟨(R Z2998 u114 114),(R (R (R Z6551 u34 34) u54 54) u98 98),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u77 Z654 77),Z4652,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1479,Z5229,Z1479,Z1479⟩,⟨(R u112 Z2269 112),Z5871,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3228,(R Z6726 u54 54),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3519,Z7059,(R u1 Z102 1)⟩,⟨Z1050,Z4925,Z1050,Z1050⟩,⟨(R u96 Z1655 96),Z5526,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),Z6192,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z346,Z3761,Z7323,Z346⟩,⟨Z1196,Z5004,Z1196,Z1196⟩,⟨Z1977,Z5659,Z1977,Z1977⟩,⟨(R (R Z2813 u51 51) u53 53),Z6452,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z507 u66 66),Z4140,(R (R (R Z7738 u34 34) u58 58) u98 98),(R Z507 u66 66)⟩,⟨Z1374,Z5117,Z1374,Z1374⟩,⟨Z2172,Z5779,Z2172,Z2172⟩,⟨Z3047,Z6570,Z3047,Z3047⟩⟩,⟨⟨(R u77 Z702 77),Z4745,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u77 Z1511 77),Z5277,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u77 Z2328 77),(R (R Z5991 u34 34) u98 98),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3264,(R Z6774 u54 54),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z186,Z3561,Z7121,Z186⟩,⟨(R Z1116 u18 18),Z4941,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨(R Z1813 u67 67),Z5548,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2518 113),Z6246,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z380,Z3861,Z7369,Z380⟩,⟨(R u96 Z1238 96),Z5022,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2019,Z5695,Z2019,Z2019⟩,⟨Z2839,Z6488,Z2839,Z2839⟩⟩,⟨⟨Z542,Z4232,(R (R (R Z7761 u34 34) u54 54) u98 98),Z542⟩,⟨Z1402,Z5150,Z1402,Z1402⟩,⟨Z2204,Z5823,Z2204,Z2204⟩,⟨Z3115,(R Z6610 u54 54),Z3115,Z3115⟩⟩,⟨⟨(R u77 Z762 77),Z4779,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u96 Z1548 96),Z5344,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),Z6054,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3325,(R Z6864 u54 54),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z258,Z3645,Z7144,Z258⟩,⟨(R u82 Z1140 82),Z4967,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5582,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u52 Z2646 52),Z6280,(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨(R u1 Z426 1),Z3881,Z7597,(R u1 Z426 1)⟩,⟨Z1296,Z5044,Z1296,Z1296⟩,⟨(R u48 Z2050 48),Z5716,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),(R Z6524 u58 58),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z588,Z4524,Z588,Z588⟩,⟨(R u32 Z1426 32),Z5189,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2235,Z5849,Z2235,Z2235⟩,⟨Z3158,(R Z6676 u54 54),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4860,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1579 32),Z5368,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2389 112),Z6105,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3385,(R Z6927 u54 54),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3455,Z7018,(R u65 Z32 65)⟩,⟨(R (R Z988 u67 67) u81 81),Z4913,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1643 96),Z5413,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),(R Z6152 u54 54),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z308,Z3708,(R (R Z7250 u34 34) u98 98),Z308⟩,⟨Z1184,Z4990,Z1184,Z1184⟩,⟨Z1953,Z5636,Z1953,Z1953⟩,⟨(R Z2782 u114 114),Z6424,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z479,Z4064,(R (R Z7688 u34 34) u98 98),Z479⟩,⟨(R u82 Z1348 82),Z5076,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2133,Z5749,Z2133,Z2133⟩,⟨Z3009,(R (R (R Z6557 u34 34) u58 58) u98 98),Z3009,Z3009⟩⟩,⟨⟨(R u77 Z663 77),Z4688,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u77 Z1498 77),Z5237,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2279 112),(R Z5934 u54 54),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3236,Z6739,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z152,Z3525,(R (R Z7097 u34 34) u98 98),Z152⟩,⟨(R (R Z1067 u17 17) u53 53),Z4929,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5536,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2480 112),(R (R Z6196 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3821,(R Z7338 u54 54),(R Z351 u67 67)⟩,⟨Z1200,Z5010,Z1200,Z1200⟩,⟨Z1990,Z5666,Z1990,Z1990⟩,⟨Z2821,(R (R Z6456 u34 34) u98 98),Z2821,Z2821⟩⟩,⟨⟨Z512,Z4168,(R (R (R Z7743 u34 34) u54 54) u98 98),Z512⟩,⟨Z1380,Z5125,Z1380,Z1380⟩,⟨(R Z2184 u98 98),Z5786,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3051,(R Z6584 u54 54),Z3051,Z3051⟩⟩,⟨⟨(R u77 Z706 77),Z4754,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1520 32),Z5293,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2332,Z6002,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6824 u54 54),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3589,Z7127,(R (R Z190 u66 66) u67 67)⟩,⟨Z1124,Z4945,Z1124,Z1124⟩,⟨Z1818,Z5561,Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R (R Z6253 u34 34) u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z386,Z3869,(R (R Z7568 u34 34) u98 98),Z386⟩,⟨(R u96 Z1245 96),Z5028,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2023,Z5700,Z2023,Z2023⟩,⟨Z2876,(R (R Z6494 u34 34) u98 98),Z2876,Z2876⟩⟩,⟨⟨Z550,Z4332,(R (R Z7765 u34 34) u98 98),Z550⟩,⟨Z1406,Z5158,Z1406,Z1406⟩,⟨Z2212,Z5827,Z2212,Z2212⟩,⟨(R (R Z3131 u53 53) u57 57),Z6622,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z766 77),Z4805,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1558 96),Z5349,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),(R (R Z6063 u34 34) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,(R Z6877 u54 54),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z263,Z3663,Z7157,Z263⟩,⟨Z1149,Z4971,Z1149,Z1149⟩,⟨(R (R Z1894 u33 33) u53 53),Z5589,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2712 113),Z6289,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3886,Z7603,(R u65 Z441 65)⟩,⟨(R Z1304 u81 81),Z5050,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u112 Z2065 112),Z5727,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2973,Z6532,Z2973,Z2973⟩⟩,⟨⟨Z594,Z4568,Z594,Z594⟩,⟨(R u96 Z1444 96),Z5197,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2239,Z5857,Z2239,Z2239⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z6688 u54 54),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4868,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1599 96),Z5372,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),Z6120,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3394,(R (R Z6972 u34 34) u98 98),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3462,Z7037,(R u1 Z40 1)⟩,⟨(R u82 Z1017 82),Z4917,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u96 Z1647 96),Z5422,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2460 48),(R Z6160 u58 58),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z318,Z3719,(R (R Z7255 u34 34) u98 98),Z318⟩,⟨Z1188,Z4994,Z1188,Z1188⟩,⟨Z1960,Z5642,Z1960,Z1960⟩,⟨Z2787,Z6436,Z2787,Z2787⟩⟩,⟨⟨Z486,Z4084,(R (R Z7693 u34 34) u98 98),Z486⟩,⟨(R u82 Z1353 82),Z5085,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2140,Z5764,Z2140,Z2140⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6561 u34 34) u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4732,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1503,Z5252,Z1503,Z1503⟩,⟨(R u112 Z2286 112),Z5962,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3252,Z6746,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z158,Z3531,Z7110,Z158⟩,⟨Z1083,Z4933,Z1083,Z1083⟩,⟨Z1770,Z5540,Z1770,Z1770⟩,⟨(R u112 Z2484 112),Z6206,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z357,Z3825,(R (R Z7354 u34 34) u98 98),Z357⟩,⟨(R u32 Z1215 32),Z5014,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,Z5678,Z2004,Z2004⟩,⟨Z2830,Z6464,Z2830,Z2830⟩⟩,⟨⟨Z522,Z4188,(R (R Z7747 u34 34) u98 98),Z522⟩,⟨Z1394,Z5129,Z1394,Z1394⟩,⟨(R Z2188 u98 98),Z5800,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3082,(R Z6592 u58 58),Z3082,Z3082⟩⟩,⟨⟨Z741,Z4761,Z741,Z741⟩,⟨(R u32 Z1530 32),Z5330,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u77 Z2337 77),Z6024,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6840 u34 34) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3614,(R (R (R Z7132 u34 34) u54 54) u98 98),(R u1 Z200 1)⟩,⟨Z1129,Z4949,Z1129,Z1129⟩,⟨(R u52 Z1837 52),Z5565,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2626 u116 116),Z6260,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z404,Z3873,(R (R Z7588 u34 34) u98 98),Z404⟩,⟨(R Z1275 u17 17),Z5033,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2027,Z5705,Z2027,Z2027⟩,⟨(R Z2892 u116 116),Z6500,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R Z559 u67 67),Z4396,Z7775,(R Z559 u67 67)⟩,⟨Z1410,Z5166,Z1410,Z1410⟩,⟨Z2224,Z5832,Z2224,Z2224⟩,⟨Z3150,(R Z6633 u54 54),Z3150,Z3150⟩⟩,⟨⟨Z777,Z4818,Z777,Z777⟩,⟨Z1570,Z5356,Z1570,Z1570⟩,⟨(R u112 Z2375 112),Z6074,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,Z6893,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z270,Z3670,Z7180,Z270⟩,⟨Z1160,Z4976,Z1160,Z1160⟩,⟨Z1900,Z5610,Z1900,Z1900⟩,⟨(R u113 Z2719 113),Z6406,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z3992,(R (R Z7633 u34 34) u98 98),(R u77 (R u65 Z449 65) 77)⟩,⟨Z1310,Z5057,Z1310,Z1310⟩,⟨(R u112 Z2073 112),Z5732,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2982,(R (R Z6538 u34 34) u98 98),Z2982,Z2982⟩⟩,⟨⟨Z614,Z4600,Z614,Z614⟩,⟨(R u96 Z1451 96),Z5212,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),Z5863,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3193,Z6697,Z3193,Z3193⟩⟩,⟨⟨Z941,Z4887,Z941,Z941⟩,⟨(R u96 Z1603 96),Z5379,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),Z6128,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3424,(R (R Z6992 u34 34) u98 98),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3501,Z7046,(R u1 Z92 1)⟩,⟨(R u82 Z1029 82),Z4921,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u96 Z1651 96),Z5505,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),Z6170,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z326,Z3756,Z7274,Z326⟩,⟨Z1192,Z4999,Z1192,Z1192⟩,⟨(R Z1972 u98 98),Z5653,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2807,Z6445,Z2807,Z2807⟩⟩,⟨⟨Z498,Z4100,(R (R Z7733 u34 34) u98 98),Z498⟩,⟨Z1363,Z5106,Z1363,Z1363⟩,⟨(R (R Z2162 u34 34) u58 58),Z5772,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3038,(R (R Z6566 u34 34) u98 98),Z3038,Z3038⟩⟩,⟨⟨(R Z693 u13 13),Z4737,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨Z1507,Z5270,Z1507,Z1507⟩,⟨Z2312,Z5982,Z2312,Z2312⟩,⟨Z3256,Z6757,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z164,Z3555,Z7117,Z164⟩,⟨(R (R Z1093 u69 69) u81 81),Z4937,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1796,Z5544,Z1796,Z1796⟩,⟨(R u113 Z2512 113),(R Z6224 u58 58),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z374,Z3856,(R (R (R Z7359 u34 34) u58 58) u98 98),Z374⟩,⟨(R u96 Z1229 96),Z5018,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2015,Z5691,Z2015,Z2015⟩,⟨Z2835,Z6478,Z2835,Z2835⟩⟩,⟨⟨Z536,Z4216,(R (R Z7752 u34 34) u98 98),Z536⟩,⟨Z1398,Z5137,Z1398,Z1398⟩,⟨Z2200,Z5810,Z2200,Z2200⟩,⟨(R Z3104 u116 116),Z6600,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z747 u13 13),Z4774,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u32 Z1534 32),Z5337,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u77 Z2341 77),Z6035,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3321,(R (R (R Z6845 u34 34) u58 58) u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3619,(R (R Z7136 u34 34) u98 98),(R u1 Z213 1)⟩,⟨(R u82 Z1134 82),Z4956,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R Z1866 u98 98),Z5577,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u52 (R u50 Z2642 50) 52),Z6266,(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩⟩,⟨⟨(R u1 Z414 1),Z3877,(R (R Z7593 u34 34) u98 98),(R u1 Z414 1)⟩,⟨Z1281,Z5037,Z1281,Z1281⟩,⟨(R u48 Z2039 48),Z5712,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2928 113),Z6508,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z564 u67 67),Z4468,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1414 32),Z5177,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2230,Z5841,Z2230,Z2230⟩,⟨Z3154,(R Z6644 u58 58),Z3154,Z3154⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4828,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1575 32),Z5360,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),(R Z6092 u58 58),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3357,(R (R Z6907 u34 34) u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z293,Z3677,Z7227,Z293⟩,⟨Z1167,Z4981,Z1167,Z1167⟩,⟨(R Z1922 u69 69),Z5616,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u113 Z2726 113),(R (R Z6411 u34 34) u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z470,Z4016,(R (R Z7644 u34 34) u98 98),Z470⟩,⟨(R (R Z1332 u18 18) u58 58),Z5064,(R (R Z1332 u18 18) u58 58),(R (R Z1332 u18 18) u58 58)⟩,⟨Z2084,Z5739,Z2084,Z2084⟩,⟨(R Z2993 u114 114),(R (R Z6543 u34 34) u98 98),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u77 Z647 77),Z4628,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1458 96),Z5223,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),Z5867,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3208,Z6714,Z3208,Z3208⟩⟩,⟨⟨Z967,Z4905,Z967,Z967⟩,⟨(R u96 Z1607 96),Z5391,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),Z6133,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3430,(R (R Z6997 u34 34) u98 98),Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39501 ok39501)
