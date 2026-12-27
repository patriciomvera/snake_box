import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s14513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7919730792) (lf 57349) (lf 57349)) (lf 104466222637210) (lf 14020102025499227422780) (lf 666610814739972110)) (node (lf 42334217707533) (lf 1486237360290619402) (lf 3195205) (lf 115458653700116)) (node (lf 84628054252200188107210760) (lf 14564368595) (lf 7527046286976412385308) (lf 84670314594330)) (node (lf 22542605918217) (lf 14832738461) (lf 891787497708077064) (lf 852036))) (node (node (lf 2483200005) (lf 12819226783) (lf 3293443) (lf 747675606824828942)) (node (lf 87420906365067) (lf 114912724082829) (lf 3162451) (lf 81371780186132)) (node (lf 120407194837147) (lf 119311441649815) (lf 1318962) (lf 884772)) (node (lf 1433647) (lf 1826977) (lf 8781596009781667708936) (lf 14093746258))) (node (node (lf 1122313) (lf 9445588753034933305504) (lf 3522833) (lf 78072573739022)) (node (lf 14161191059) (lf 113813078204559) (lf 3244397) (lf 10067181590)) (node (lf 8117414157133615939732) (lf 14564270233) (lf 81372987424776) (lf 115455700910116)) (node (lf 16174686383) (lf 1648379043718479918) (lf 84671790792716) (lf 909835981346619442))) (node (node (lf 1812062219) (lf 1646665) (lf 3309861) (lf 693635713723482132)) (node (lf 7822230218758660702340) (lf 16174948553) (lf 3375485) (lf 84670314479642)) (node (lf 1319071) (lf 138003407790235) (lf 1125974681820889096) (lf 91264028917798)) (node (lf 104465954168998) (lf 1666398940255895602) (lf 9396125708) (lf 115455969345604)))) (node (node (node (lf 1138821) (lf 8389107741) (lf 1153061709118423230) (lf 675618013994729486)) (node (lf 86321394720901) (lf 119860459298954) (lf 3342661) (lf 9933078548)) (node (lf 119307280490633) (lf 14295916693) (lf 7822338307344378200092) (lf 945840592062660634)) (node (lf 97318121824393) (lf 17114587355) (lf 1071931485487251464) (lf 16778215492))) (node (node (lf 10000343173) (lf 1564861) (lf 3482023) (lf 108861181181966)) (node (lf 927837190414786698) (lf 1695823) (lf 3359067) (lf 82466727821334)) (node (lf 120407194820755) (lf 8191327264458147414166) (lf 13557047370) (lf 111055640870948)) (node (lf 105015105872015) (lf 1777873) (lf 74774710419464) (lf 15972810856))) (node (node (lf 92918464454789) (lf 1630279) (lf 3211543) (lf 78072305451022)) (node (lf 945840594210685075) (lf 122609439662223) (lf 3244399) (lf 137449020801046)) (node (lf 17044242358287) (lf 104576584825608357357961290) (lf 6124994647185017716744) (lf 7919697956)) (node (lf 1378133375436881971) (lf 139654017433774) (lf 747674506507878412) (lf 111058593857586))) (node (node (lf 10403029131) (lf 57729259986953) (lf 3227943) (lf 909808493555646484)) (node (lf 10256777031044749778950) (lf 6107619411) (lf 3383707) (lf 111061009776666)) (node (lf 1315075283132653572) (lf 6241820749) (lf 747672312182259720) (lf 557106)) (node (lf 3825655849) (lf 13872528070710259286072) (lf 76970377756684) (lf 137447141605444)))) (node (node (node (lf 1089541) (lf 12684992669) (lf 1056881) (lf 9529753614)) (node (lf 7527046280383705464964) (lf 51132458688581) (lf 3293511) (lf 81371108622356)) (node (lf 1269787) (lf 48934106587207) (lf 6715398556030482104350) (lf 909818389160312868)) (node (lf 101166882300040) (lf 14967038111) (lf 1125974681821151240) (lf 13288439878))) (node (node (lf 2617319431) (lf 1548473) (lf 3293449) (lf 9530343438)) (node (lf 9346855575561) (lf 61028197556239) (lf 3375457) (lf 7748380190965030502422)) (node (lf 1286173) (lf 8120901717) (lf 115455969345569) (lf 7919255588)) (node (lf 1071961176731410574) (lf 62129453998121) (lf 81373255860236) (lf 966764))) (node (node (lf 900803498022609028) (lf 1468216364308684806) (lf 3375385) (lf 909805197973864462)) (node (lf 10182981046451145187332) (lf 8781650092566125265038) (lf 3457393) (lf 82470620250134)) (node (lf 8191075032088930599054) (lf 121510733439131) (lf 675614718815289352) (lf 11140481062)) (node (lf 12685058197) (lf 140753663541456) (lf 945832893064970252) (lf 1126015363751493682))) (node (node (lf 13624369291) (lf 114362699792520) (lf 3457325) (lf 81371779596308)) (node (lf 118209782210711) (lf 119861130461395) (lf 9150359758868735950864) (lf 130852219371546)) (node (lf 1324083581899038726) (lf 6241755165) (lf 111059801817096) (lf 852018)) (node (lf 12416639145) (lf 140204713140443) (lf 76973733199884) (lf 909835984299442246)))) (node (node (node (lf 4630585349) (lf 12819325103) (lf 3162371) (lf 78072305188878)) (node (lf 1171471) (lf 59928820162629) (lf 3244363) (lf 909808495837659156)) (node (lf 10404369013426366930954) (lf 52232641372183) (lf 9298113888429124780108) (lf 13288128548)) (node (lf 11068532865974057410572) (lf 106390194915959185433296928) (lf 909801898499457032) (lf 13556875338))) (node (node (lf 4764852231) (lf 1515697) (lf 3293453) (lf 891790796242960398)) (node (lf 114908697059469) (lf 131405666967751) (lf 3211625) (lf 10066886678)) (node (lf 103914386137229) (lf 14564384921) (lf 76974940848136) (lf 137447141310500)) (node (lf 7583703085) (lf 1639378441600868428) (lf 666609718583787532) (lf 115454224400434))) (node (node (lf 1138699) (lf 117661570236615) (lf 3490077) (lf 1125977980356444174)) (node (lf 117110136316053) (lf 14027448521) (lf 3449251) (lf 82471291813910)) (node (lf 270367) (lf 138003676356811) (lf 74770146426888) (lf 11140956198)) (node (lf 65424633258007) (lf 974899) (lf 108861046964236) (lf 137447141720114))) (node (node (lf 24740152582155) (lf 50033081278475) (lf 3408193) (lf 9932521492)) (node (lf 963870386419859607) (lf 119861130453138) (lf 6346391615862070296604) (lf 945840589646479386)) (node (lf 11678318759) (lf 14832853149) (lf 130851011411976) (lf 16778215474)) (node (lf 16711622837) (lf 1144052860663316666) (lf 1125976880844701708) (lf 111058594103370))))) (node (node (node (node (node (lf 90117) (lf 137447141638248) (lf 90117) (lf 90117)) (lf 4094124085) (lf 2089087) (lf 675618011847245838)) (node (lf 80999653353768227677749252) (lf 120410416455883) (lf 3227973) (lf 9932963860)) (node (lf 84122774184073) (lf 119311307530389) (lf 7600833263271384809500) (lf 909811794104107034)) (node (lf 57727112241189) (lf 6376087639) (lf 945830694041829384) (lf 884804))) (node (node (lf 4630683653) (lf 17114325167) (lf 3318163) (lf 747675611388231694)) (node (lf 113811198713999) (lf 121509793849485) (lf 3195219) (lf 84672461881366)) (node (lf 102814874558611) (lf 122609976631495) (lf 1056818) (lf 15972810788)) (node (lf 61026049777679) (lf 1810649) (lf 945830696458010632) (lf 130855977467986))) (node (node (lf 79791760533807327459983364) (lf 1459208065542299652) (lf 3277077) (lf 78073244827662)) (node (lf 10403111059) (lf 122609439694991) (lf 3309933) (lf 10067214358)) (node (lf 8117414157133615939724) (lf 1794139) (lf 666607516205088776) (lf 115455969345572)) (node (lf 11879686313) (lf 139654084813006) (lf 693631311784656908) (lf 108859570569266))) (node (node (lf 5033287691) (lf 48933166964805) (lf 3326245) (lf 9932406804)) (node (lf 7822230220957683957892) (lf 14027399313) (lf 3391869) (lf 10335174682)) (node (lf 1319069) (lf 8191345281055680184474) (lf 91268592222216) (lf 909818389160558630)) (node (lf 104465954168982) (lf 2072789) (lf 130851279847436) (lf 1071972167417741380)))) (node (node (node (lf 1204357) (lf 12685107357) (lf 1153061708313116862) (lf 675618017350172686)) (node (lf 112711552966797) (lf 119860593516682) (lf 3162439) (lf 137448886583316)) (node (lf 7969714099905612644488) (lf 14832803989) (lf 9298077833243826683932) (lf 84669643948058)) (node (lf 101716168335497) (lf 14967070879) (lf 74774709944328) (lf 111063962566726))) (node (node (lf 10000375941) (lf 1564857) (lf 3547567) (lf 111060204470286)) (node (lf 927837191354318991) (lf 52232104534087) (lf 3440987) (lf 909809593067274262)) (node (lf 120407194820747) (lf 999917878962176150) (lf 1319030) (lf 115454224252964)) (node (lf 131403384938639) (lf 1777825) (lf 639588115316588556) (lf 966760))) (node (node (lf 92919001325701) (lf 47834057990151) (lf 3277079) (lf 78073244975118)) (node (lf 1220629) (lf 131405532684431) (lf 3285391) (lf 82467935895574)) (node (lf 87421577519247) (lf 104576584825608357357961242) (lf 82472499068936) (lf 137447141605412)) (node (lf 1482805) (lf 62129856946281) (lf 9395535884) (lf 115455700910130))) (node (node (lf 13624254603) (lf 57729259970569) (lf 3260711) (lf 945837291111481364)) (node (lf 10256777044238889312262) (lf 1522266157846528083) (lf 6346391609265000529936) (lf 115459056353306)) (node (lf 1315079681179164676) (lf 8389369941) (lf 9224119709167897591816) (lf 13288128562)) (node (lf 8120639543) (lf 140754200232120) (lf 909804095509250060) (lf 7919730756)))) (node (node (node (lf 872488965) (lf 16980091037) (lf 2105599) (lf 78068681310222)) (node (lf 7527046286980976582794) (lf 59928551710789) (lf 3342663) (lf 1125981278890770452)) (node (lf 32437673631771) (lf 48934106488855) (lf 8855392005370522796062) (lf 945847186716147748)) (node (lf 1417261) (lf 17114587343) (lf 7748524298456525225992) (lf 13288521798))) (node (node (lf 4764803079) (lf 1548465) (lf 3326217) (lf 130851414065166)) (node (lf 82209907429036952849072140) (lf 61028197523471) (lf 3440993) (lf 747680008495218710)) (node (lf 15944730714125) (lf 14564384981) (lf 115457378844754) (lf 111055641018404)) (node (lf 1071961176664227982) (lf 1621357445551554600) (lf 666609714020384780) (lf 15972876398))) (node (node (lf 900812294115631236) (lf 1468220762355195910) (lf 3195163) (lf 945833994053369870)) (node (lf 10182981059645284720644) (lf 7583965261) (lf 3482023) (lf 82471291486230)) (node (lf 8191210140627843104918) (lf 138003542139083) (lf 84671522357256) (lf 11140628518)) (node (lf 1499191) (lf 140753663295664) (lf 91268860657676) (lf 7248609330))) (node (node (lf 909811796654784651) (lf 118760746303624) (lf 3309875) (lf 91269397528596)) (node (lf 819742003801809042) (lf 981902380739747986) (lf 9297933711458680799248) (lf 10335731738)) (node (lf 1324087979945549830) (lf 8389369885) (lf 115457848393736) (lf 884786)) (node (lf 12416639129) (lf 140204578660539) (lf 1125976880844406796) (lf 945866979402203210)))) (node (node (node (lf 1409392645) (lf 12819325087) (lf 3195139) (lf 78073244712974)) (node (lf 43433863553039) (lf 59929625468997) (lf 3293515) (lf 909808496508747796)) (node (lf 10404369013426501148682) (lf 65426780905495) (lf 81371108483092) (lf 13556596772)) (node (lf 12617908397) (lf 1827037) (lf 909801899438981128) (lf 13556957258))) (node (node (lf 2617434119) (lf 2105529) (lf 3326221) (lf 909805195020877838)) (node (lf 114908697043081) (lf 114912858267791) (lf 3309929) (lf 108861718052886)) (node (lf 121508719730837) (lf 14564368585) (lf 630578719186059272) (lf 945866977925742628)) (node (lf 7583703081) (lf 1639371844329504812) (lf 9224038646573628030988) (lf 6979878962))) (node (node (lf 1006739467) (lf 13826064583) (lf 3178789) (lf 82473304375316)) (node (lf 117108525670533) (lf 14027448465) (lf 3473785) (lf 10335059994)) (node (lf 270365) (lf 138003407855819) (lf 74771354386440) (lf 130853024677926)) (node (lf 34638307581975) (lf 1007699) (lf 111060070252556) (lf 108858631045188))) (node (node (lf 42332338626571) (lf 1486237360290627659) (lf 3522881) (lf 9932668948)) (node (lf 963870386419851410) (lf 1744981) (lf 6346436651858344083484) (lf 84669375070234)) (node (lf 12215189671) (lf 14832804045) (lf 9127772168) (lf 13288128580)) (node (lf 12416524441) (lf 138555311210682) (lf 76973733675020) (lf 115455969525842))))) (node (node (node (node (node (lf 90119) (lf 130849803452524) (lf 90119) (lf 90119)) (lf 8389107771) (lf 140204578824415) (lf 82472901722126)) (node (lf 81000834017446539126980612) (lf 119860593524939) (lf 3260741) (lf 9932996628)) (node (lf 101715094462613) (lf 14832804051) (lf 9297933718055750565916) (lf 945840591123136538)) (node (lf 57727112241161) (lf 14967070935) (lf 74773770420232) (lf 15972810820))) (node (node (lf 4630814725) (lf 17114325151) (lf 3326211) (lf 9529868302)) (node (lf 783713206245908618) (lf 120960239378634) (lf 3277139) (lf 693636809342795798)) (node (lf 120407060603027) (lf 122609976631447) (lf 2105394) (lf 966692)) (node (lf 131403519221927) (lf 1810641) (lf 74774710386696) (lf 14093828178))) (node (node (lf 79791760605864921497911300) (lf 1459212463588810756) (lf 3293461) (lf 1125977980355887118)) (node (lf 14161207443) (lf 131405532717199) (lf 3342701) (lf 130851950936086)) (node (lf 8117414157133615890572) (lf 67626072694859) (lf 666607518889443336) (lf 1071972167417741348)) (node (lf 11879653521) (lf 131957436039342) (lf 693631315408535564) (lf 945866977925742642))) (node (node (lf 5033385995) (lf 57729259987013) (lf 3162407) (lf 81367216193556)) (node (lf 1237015) (lf 1728595) (lf 3416479) (lf 10335322138)) (node (lf 1319065) (lf 9224371956933029675162) (lf 747672308289945608) (lf 91267384508454)) (node (lf 101167352037526) (lf 138555109834932) (lf 9396207628) (lf 115456640434244)))) (node (node (node (lf 1204363) (lf 12685058221) (lf 1056893) (lf 84671925010446)) (node (lf 6346382602072256233604) (lf 1679437) (lf 3211591) (lf 81368424267796)) (node (lf 7969822190145161576596) (lf 990910679573217428) (lf 9298113862040845713436) (lf 1125984577426096154)) (node (lf 101166882300070) (lf 14967038159) (lf 1125974681821003784) (lf 115462009143366))) (node (node (lf 1006706695) (lf 1564849) (lf 3178761) (lf 115458251046926)) (node (lf 927837191354310794) (lf 61028197556295) (lf 3473755) (lf 945838390623109142)) (node (lf 8043492070650799079562) (lf 972895731106496662) (lf 2105462) (lf 6979731492)) (node (lf 855780697969049742) (lf 1712289) (lf 78074720927756) (lf 16778215528))) (node (node (lf 110512261177481) (lf 1468220762757857351) (lf 3293463) (lf 891790799464349710)) (node (lf 46731190542357) (lf 8781650092566125297862) (lf 3309935) (lf 909809593067388950)) (node (lf 105014032031887) (lf 121510733439179) (lf 675614714251886600) (lf 7919730724)) (node (lf 29140480991253) (lf 62129856913457) (lf 76970377641996) (lf 115455969345586))) (node (node (lf 10403045515) (lf 114912455614601) (lf 3309863) (lf 81371108507668)) (node (lf 10256777044239291965446) (lf 120410953392339) (lf 6715389541134645952528) (lf 10335617050)) (node (lf 1315079681447600132) (lf 6241820701) (lf 9127215112) (lf 13556596786)) (node (lf 3825639449) (lf 2056315) (lf 76972793675788) (lf 130849803452484)))) (node (node (node (lf 1409359877) (lf 9298010295745849426076) (lf 2105593) (lf 909805195020763150)) (node (lf 7527046286980775231620) (lf 42336231399437) (lf 3162443) (lf 81371779858452)) (node (lf 10404224882845128286218) (lf 65426781003847) (lf 7527109346167288709164) (lf 409636)) (node (lf 59927477723173) (lf 14966972575) (lf 891787499989942280) (lf 115462277578826))) (node (node (lf 1543626759) (lf 1548449) (lf 3178765) (lf 9530425358)) (node (lf 79724190736521) (lf 114912858300615) (lf 3514795) (lf 747680009434742806)) (node (lf 85837127663781805736280084) (lf 14564384969) (lf 630578717038575624) (lf 115454224400420)) (node (lf 1450033) (lf 1621361843598065704) (lf 666609715228344332) (lf 16778215542))) (node (node (lf 900812294652502148) (lf 1468220762757849094) (lf 3244315) (lf 945833994992893966)) (node (lf 10182981059645553156100) (lf 7583965257) (lf 3539315) (lf 909809596020375574)) (node (lf 8191210140627843104910) (lf 122610245066955) (lf 747672307484622856) (lf 111061815083046)) (node (lf 30239992635415) (lf 1007735) (lf 9395650572) (lf 130849266565170))) (node (node (lf 1155085) (lf 118761216090248) (lf 3359035) (lf 7748380189865518874644)) (node (lf 963857191877664914) (lf 117661972979858) (lf 7822320286348798918672) (lf 84666959151130)) (node (lf 1324087980348203014) (lf 14832853205) (lf 9127657480) (lf 15972810802)) (node (lf 12416622761) (lf 139654890217690) (lf 7748542315054057996300) (lf 945866979670638666)))) (node (node (node (lf 2483134469) (lf 17114325179) (lf 3227907) (lf 1125977980355772430)) (node (lf 43432789794823) (lf 59928551661581) (lf 3342667) (lf 945837292856688660)) (node (lf 87421711769747) (lf 119311441748167) (lf 81372518383636) (lf 14093533220)) (node (lf 11812577420) (lf 1827033) (lf 945830695518486536) (lf 137452510462026))) (node (node (lf 4764917767) (lf 1450145) (lf 3211535) (lf 945833992576712718)) (node (lf 10134659219) (lf 122609439695047) (lf 3342697) (lf 111060741341206)) (node (lf 121508719730829) (lf 14564368537) (lf 78074452492296) (lf 1071967769371164708)) (node (lf 11879702701) (lf 1648386740367253582) (lf 82472767504396) (lf 7248314418))) (node (node (lf 1812045835) (lf 14362935495) (lf 3195173) (lf 675621315213967380)) (node (lf 6641530511650192507012) (lf 14027432137) (lf 3187075) (lf 84665751076890)) (node (lf 270361) (lf 120410684874907) (lf 945830694041714696) (lf 11141038118)) (node (lf 65424633159703) (lf 1007667) (lf 115458116829196) (lf 111058593857604))) (node (node (lf 42334217674763) (lf 1486230763086635018) (lf 3547567) (lf 108861583835156)) (node (lf 1253401) (lf 46734814781461) (lf 6715389547731715719196) (lf 84669643505690)) (node (lf 12215238823) (lf 16980353237) (lf 137448081276936) (lf 13556596804)) (node (lf 1531963) (lf 139654822838458) (lf 666610812592488462) (lf 115456640614482))))) (node (node (node (node (lf 141837671120900) (lf 4094074925) (lf 140204578824383) (lf 675618012786769934)) (node (lf 81000834017453136196747268) (lf 113263389532298) (lf 3293509) (lf 130851816718356)) (node (lf 119307280507017) (lf 121510330785941) (lf 7822320292945868685340) (lf 945840591391571994)) (node (lf 57727112224777) (lf 14967070927) (lf 74774038855688) (lf 966724))) (node (node (lf 9463472261) (lf 96718788214909369626001440) (lf 3350935) (lf 9530015758)) (node (lf 927828394321764490) (lf 120960239378572) (lf 3424597) (lf 10066624534)) (node (lf 120407060603019) (lf 118211661586583) (lf 13556596769) (lf 4563812388)) (node (lf 131403519221903) (lf 1810593) (lf 1125974681821446152) (lf 884840))) (node (node (lf 79791760605869319544422404) (lf 1459212463857246212) (lf 3326229) (lf 909805195021025294)) (node (lf 14161240211) (lf 131406606491847) (lf 3211631) (lf 10067296278)) (node (lf 1302559) (lf 50033349713947) (lf 666607519560531976) (lf 115456640434212)) (node (lf 3691421747) (lf 1144046262788145326) (lf 9224065668171392303116) (lf 111057922768946))) (node (node (lf 9597722763) (lf 40136939708425) (lf 3211559) (lf 81368424153108)) (node (lf 10256632915856673923078) (lf 5839167571) (lf 3506557) (lf 108861986488346)) (node (lf 1319057) (lf 6241869909) (lf 7748380183268449107976) (lf 91267384836134)) (node (lf 104465886920854) (lf 8121147447) (lf 137448349712396) (lf 1126015363751493700)))) (node (node (node (lf 9799024772) (lf 12685058205) (lf 1056889) (lf 693632411296284686)) (node (lf 7526974222789667537028) (lf 44535388921925) (lf 3227975) (lf 81370840186900)) (node (lf 7969822190145161576584) (lf 1761367) (lf 7527046288075924013086) (lf 91262820859940)) (node (lf 828759099802173576) (lf 17114587351) (lf 945830694041976840) (lf 13288407110))) (node (node (lf 1543577607) (lf 2105535) (lf 3211529) (lf 9530310670)) (node (lf 1187857) (lf 43435743043599) (lf 3318163) (lf 747680004871340054)) (node (lf 8043618172539877081226) (lf 999917328870719638) (lf 137449758998578) (lf 7248166948)) (node (lf 1071953480082833550) (lf 9445732885817342951584) (lf 666609713080860684) (lf 15972810860))) (node (node (lf 756688309946753156) (lf 12027664488512367419398) (lf 3326231) (lf 7748542316153569624078)) (node (lf 46732801187861) (lf 8781650092566125297806) (lf 3342703) (lf 82470351814678)) (node (lf 7010483411371519295630) (lf 138003542139091) (lf 7748308125674411048968) (lf 137447141720100)) (node (lf 31339638464533) (lf 111225898279995991730552880) (lf 909804095509135372) (lf 115456640434226))) (node (node (lf 13624270987) (lf 118761216090310) (lf 3326247) (lf 1071938082556903444)) (node (lf 118209782161559) (lf 120410953375891) (lf 6862963493724590800912) (lf 10335649818)) (node (lf 1368103) (lf 8389369933) (lf 9127362568) (lf 14093533234)) (node (lf 12416639157) (lf 8523833403) (lf 76973062111244) (lf 137447141720132)))) (node (node (node (lf 2483101701) (lf 4228341791) (lf 2105585) (lf 945833992576598030)) (node (lf 7527046286980976582788) (lf 59928551710733) (lf 3195211) (lf 1125981278890917908)) (node (lf 10404368998033204142090) (lf 47834326425623) (lf 9298077842039919706156) (lf 557092)) (node (lf 59926403915789) (lf 17114587295) (lf 891787500929466376) (lf 13556842570))) (node (node (lf 2617368583) (lf 2105533) (lf 3244301) (lf 78069889384462)) (node (lf 97316511015053) (lf 114912858300559) (lf 3178857) (lf 10066739222)) (node (lf 86322065875085) (lf 16711885015) (lf 6124949611188743929864) (lf 7919403044)) (node (lf 3288719405) (lf 62129722466349) (lf 666609717644263436) (lf 111055641018418))) (node (node (lf 900812294652559497) (lf 117661570236615) (lf 3277083) (lf 78073245270030)) (node (lf 86321931657363) (lf 14027448525) (lf 3252619) (lf 945838392368316438)) (node (lf 8191210140627843072142) (lf 138003676356819) (lf 9127100424) (lf 11140923430)) (node (lf 65424633258023) (lf 974931) (lf 9395798028) (lf 7919730738))) (node (node (lf 15944059559947) (lf 1663051) (lf 3350935) (lf 747678908983590932)) (node (lf 963870386017198226) (lf 119860996235410) (lf 8855337958876459368472) (lf 891797393312727066)) (node (lf 100617059377319) (lf 14832853197) (lf 9127690248) (lf 966706)) (node (lf 12416622745) (lf 139654890217658) (lf 945832894541742092) (lf 945866980341727306)))) (node (node (node (lf 4630618117) (lf 12819292319) (lf 3260675) (lf 91268994875406)) (node (lf 81605370723245044522893318) (lf 100344827939109294114947084) (lf 3539277) (lf 81371109064724)) (node (lf 87421711769739) (lf 119311441748119) (lf 409633) (lf 852004)) (node (lf 12617883788) (lf 1827025) (lf 945830695786921992) (lf 14093713490))) (node (node (lf 4765048839) (lf 2105521) (lf 3244303) (lf 78072305303566)) (node (lf 10403094675) (lf 131405532717255) (lf 3178861) (lf 115458787917846)) (node (lf 8117288054694580748428) (lf 16711885001) (lf 666607514057605128) (lf 111058593857572)) (node (lf 11879702697) (lf 1648386740367253550) (lf 675616917838544908) (lf 7919403058))) (node (node (lf 5033271307) (lf 14362984647) (lf 3260709) (lf 84672327663636)) (node (lf 7822122132367603810436) (lf 14027432081) (lf 3219847) (lf 1071941381091786778)) (node (lf 270353) (lf 138003407855771) (lf 74774709829640) (lf 137450094542886)) (node (lf 101717107859607) (lf 679987) (lf 9396092940) (lf 115455700910148))) (node (node (lf 42333143965709) (lf 1486237360156401674) (lf 3178821) (lf 111060607123476)) (node (lf 13745439023113) (lf 12544200349672429731860) (lf 6862963500321660567580) (lf 1071941381091901466)) (node (lf 1384489) (lf 14832803997) (lf 74771354501128) (lf 14093533252)) (node (lf 11585104751533025091634) (lf 2072701) (lf 81373390077966) (lf 1126015363751788626))))))
set_option maxRecDepth 524288 in
private def p14513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbe242cc33510b122ce2418499108922c6245847f0a5922be13283b304a222b624884ba91570e440a8444f81da0954227849291530ccc453c38d075d22961ad82889117075444543eb80ce02d401387cf011e08440a04337866e0faa055c0ab01520e44078821f00da054a451c37706f60bda10dc035087a112404f84a701d9083610d820c90db086c43648158436205242cc21b10b120de10d8836875f086c1d7424184360902450c027020e227244fc34305520a2a28ac28d0a1f0aa4143450185520942096c0c706be04b2089c5150a02044c287489d816a014244dc02709691f3e01387ce8a5b0094121423f80d204dc04a423b805604dc05f80e2846f066c049422f8336023210dc23f047608dc117852d07b2086a44cc18302e1134601284d0912f052404f48959092090a438c18310e1224e0d1803702e122460308422911f00a400740b180b602c2446c0250029222e2108172911300cc246488784ca090c442c4e504a1083e09f8143041e0382441c1af036206fc0bd48818442055243fc33b0666095a271c35f018e0bda246c48d04a112a60d084a888f30ab413e4205840a1004271847890fb0a4c123827f10f70bec1a182f690f304cc043841b083921de17d82f490eb0d7c06382f890e700d404b420d841a06f41204871807605ca437c49904fd135e01184d7096d14fe013800e812f10743ec84990825005604b8019002a199a04bc55b004614fa049c0970012024a436c2f705ea0c7440a41e7901e05a20f2c1e704560792435c08f037a08440cd486987fe100c1fa485589ae091a183c0c1060e0bda209c2610825214e1a1830f05f120561a78357075d1ffe0fd818c8fb3135c12144e987960eca21dc43b091112be0c084ae88fb005c23e44df86860a0226ec03f04a51366081802900a9135e23f800689ab0ffc1dc44d384d2094a265c02d084505360be8179029a07c40f144c18526006412144b9807a094a209c41304b512de14982fd102912ce0c384af802e05a2254c1d302f9129e18782a904bd11f6017842288f706ac0bc40b1805a02c4009841d0836021223bc1a102f1104e154827c881f01b4061800e87d30f442338252870700e4157825486930e0c1a4415f882621520adc06910a504d60ad813482bb103c1f440b382be02ca080c15d020110062068400882311dc208444f88ee113a223c477088d10ee23b843a886711dc219444d895e1132222c4af088910e62578438886312bc218447189a611c222bc4d9094d110e27484a8886f132c22b442f8996110a212c4d70981106e26b84368833137c25c441789be10ba20ac4dd096d0f8626a83e0873312cc1cc40078832001a208c425000d0f4620d800684e7104c139412782c6049a0a0c163028104fe0b1813e8287058c0a1415782c2055a0a9c16102a506ee20b83d082cb10440dd410b82ca042a086c1650219102e209840a87d710541f5415182c205420aac16102a910262098408844f089c23e847a8fa30b2c12f47cf80ce02d4048412f8186052c09741b383661f3c3ec83df0ffd1f3e1ed83dd0f9d06ce1eb83d907aa1f420d7c1af045a06ca21fc061087d219e17d886290cb119c22e446f807e11ba40dc0391035012602480a4883f107c003484d909a0942431c025048921860c2817290bf009412344c989ae1322210c007084211b242ec03d0636216e12a848d800e123426f841a898f137c26344ef8a2a13fc03f84ee90470994121443f829200d404f8007104610fa139c389081509c613883a904e5216616e8377075d05160b1814490ab0e5c112840a906f0cd41c682d9075d139e060883688df11bc0b944b5818e215222cc4e7096a116242bc0c5079d2156034800e90a700ac05f800e90a303bc087484781820bd2220c103017a03da215c42b08811346121884702d110a621484d0909f094c426c24509cb11fc24544e389ca138a425c025048e2126244846302d920d641a8172908f1184243c4af090d2116031827c825f01b40974843829604b2418c465085b1374216446f88de20c41294841818e01b4007412786f2049c0a1436385ea0d8a1e9c41707a511e623c822687830f2c1e0483f826e1a2241ec0690119114e229844989be112222ac4d708a920ee1d182748a4b0abc128421b8a4a1484120410f82ca043a0a7c1610436053a41cc09f1072123a234c4691073135c21f483786120bda23ac4e908e912c60ee877686930c5c1898349073212a427484b0897f137425f446b88d6112e265844a892312bc2484825904a0a0220ec41d000d20d622d84648847001c210c4230841109e213846e906711bc12a8831884e124a21ec4df0879128e24684df0945126626b8498905f00940b64463884e118a250c47f09412036003880d02d9046602e81330231129626584a4905b00dc0d181749057099412848298266006c06a445b89ba116a21ac4dd0869209e13f8825800e1264411c4d70839208605a80670151207e0128168902f0a4c012827f102e090a24dc4af09352076149827e90370a0412a849788ce125a40cc27f048e205e24a847f89ba11fa40ac023048d204e01d81dd02e520460b5880f800e203622d84dd08310a5e0108065032e0a5c405c133010d2026033800e900f0a4c123446789be12321e7c32705f10b5626f846683770b540dd83b1079d) (q (ReplayFast.packedGroup 6 0x7bc133804283df003414382a903de09941bc8251007e00f42a443c182f205f40f8819086f30994012848b08b610541bc83c1120e05ac0e68544878305fc0c1817907ba15aa1bcc5890b0e13a40bf818302f215920f7c58507ba169a0efc025001a0a1c154800b03be00cc1338251091610b422d879f030e185a0efc00d050e0b14154859f0b4207bc2ce8379007e153c2b380bd0116028c05b817902fa077c0c84379801a09441bc848f02fe060c26483c10acd023e0068287058a0aa404783cd01822294045888d015e028c215803304ce0944245842d008a05fc0bc8477093f0f641ee874e88ef1cb40c2870e885715641ee8560879b1d142ae87410e8600cc13383cb04a222bc247817f030a132438983c188ee0f02047c00d050e0b14154800b016a023c04580d7018202f402787450e821d0c356817f079600f44574043802e00cc128848b085a116c02280430c9a05fc0c381790cee03fc35942d3807a1532059c0b304ed0a7e0c3803304d2195213bc3df03870f5c3df40b38c3a003414382c5055209dc03a81390ffe00941ef83d703861f542c387d30c9600cc0c3888504a222bc24582d3079a10b423f829f008a127c21580b28387003414382a90b1600cc133825109161dc40c389068273003400580b50f9e023c04580d70272013c0e1819a8fff0f7c32bc3d70e61195612888ad09d11936005800d030212bc43480448c97099c2c3463980661ffa30ec5010c720f64326461984d6061c26843b187760ec440f4617808a21a425945018122140406089168a03246404885010c6e181e1ec864a8a030a3428086450c06181c1ec800d0c2e0a2c1548885007a1954062860a8c2f0d6c32a46038c7e17f61ec86568a03003430b85fd0c261864062802307ba0994301861d048600f41ad84810516119c280463d92360a2a303c00d0c7a03141ad8607051600f448dc2a911092466048800d122e2294322c6450cb30f641ee86588c8b19141ea8642922f18f4108c3d90ca902461eb83df0c85022e005800d122e02440478211011510be01e86be81a710bc0694283801a0a0c09480a6922f002c00688d3024a023a48ac283117512ee14984bb096d244e42f839f073a09bc488c0b5001624423ffc26704a10b5e005800d016a0b34052839502a608a4116819b12010b3605a800b074a0b5c15283a3059a09bc0d581a7113a1ffc0294911913a236646c805290d70c5c45143a5816a002c006886b0f9d0b361cd83a50599243e006838b071202b40e083c29177003445d488584ca221446a454f806600f42a747e78fce0f543f248db8306061c2b348bb816a217c1c580a6906f20dc44e44c78796131a437c2fd008f00940c3802f01fe09ac46d88bb008d150e00b80210a85217e006886e8943217c25082ea89ab0f2c1de840309a9243601e802104d2061c45b44d585120fd414684d491cb0c5c01e825490d3064c057809089470094006885b04aa128c245834308fe2392263c289051a091c2408483098e10941de8869077121be05a8821014e08861108152897721bc24143798796099427488af09760aa42438379050d242e17e82651213008c12284e589ca12e2483c26508b611fc20a881f11aa0edc1d941418552050225cc3170971241623f88d486f30a3446a414185160d0c175408b8282022c1bc88d292070ccc1864901811a02441c0814091ff019430648fd80d60e341d782b5050d23ee149809691cf0af41c641f783ee0ce4087443188621182471c03d0845228e01e88e6871b0a84471423d84ce08f2177c2ef0516228c1c648c984da0142082c31d11920bd2077c103020a03bc0bd817d037e0642453c28b1146229a45cc1df117205ea47cc38b02a10b6e16d82d0871b0e3416848f7868e09fa47ac2bf11e70a2c461828691e30dd41bd828891df019420844dd84ca137225ec433097923b62458252863f0c7c17a48eb86b6229422f828a91d30dd41d74827868e019441348e780ca0fa2472c289051a217a471c2a3075d238642c828a84af0ce412b48df851a0a22445c03b1115113e01e844e91af0dec46b48dd817a223a197c039065d2276013889c83170dcc0c5423f805608fa465c03f02e103c610f80f0905701bc4154225844a232a46dc01904d6091246cc1fb0219235e18683a9054d2356132852c853f09142968369053d06f60de81ac91a701ac144423d8066094a11ac8cd007e124c128422f801a0d6c45282f106f6059e46483ae819f008c067824682c708f411a816302ce08ba468c379028503c6078839102a5233e0308410919b00fc20848a984ba0b6412f410b82160ce419e82f091470a2416b828a9087002c004884288bf0b5c45182f911520bda217c42f08bd225601388088947001412a84a305d505860b38161014d20ae0b381610582029a2c9c0251129062e104840080af062c02b839983e605ea0f7c58f0b3a09942c9419f83ea07bc0bd419d833a08cc0cf432f856620aa196c32f073a0cb2147c28f05220e62465c39702ad232619d833304b906a603381a9014a087c0be48c780de0b0414348c5818e1dba41dc225072e05521e9c2dd10760a9a1e4c3c3079207060e083d29187096c12f8859870a2162460c391110122fe0d5817c917b22ec02242cf85ae0b3a45dc433091122e60fd80f2916f03fc02348b586b6) (ReplayFast.packedGroup 6 0x342518411054201743714085808602142f6412580ee1dba067c025007a01dc00683dd02820494248848711c6033c02e82c5018e0704386412582820f74012803d001a118409280c7018207bc251841100ba197c0e6816d03ff065c37741ef804a00340ff805d07a2001c233847f038207bc0e6816d032e200a0ffc0c7004a07bc0e6816d032e1c2a0f7c0c10d0504962308141004a00f403b800d03da128c208805d024a1a040e6816d032e1e820f6c077058905061ee8025007a01dc021800d0282124424380cf0bee17e40e0c8a506b60a34145824705520bec254825482830f74012803d0086003423084c3099a04fc06380c1028207042be817f0bbe060c28785e10b5a179c2e9847b0216178a0e0c5bb114a0d6c23b85b68283171c452835b08ee171209fc07700861772092c0c1023302fc3754085804a01dc3e587d3018e030414e81970d061bec02e887880ef01dc13b401b803a006c333407787be01dc05e86b707be01dc05f808480ef0b9403b40d1804616ba042c2a1003e00f404282650972122c249847f0822208c02e829d0df9021600f803d00161cb437d87d3032e017414e841d0846077c20d846104c2099c04281690a8a161203bc3df0546007c0e0867905fa1dc413282450902120c244848508ce115422384a500ee0014019812501a2040635b80c30dc50346174813310520464068820303da0402092c00d02820932080c13307b60c441748101022e0464228821708ea07fa03bc3df054619e417e801f00861dc4132800d109a0aa41458287051a0ddc42a812511ae0a9c16e82df0a0e01dc27a4125824a04fa0e0c3df03de0bf41388265007a1f4c396829d038107be072801f07be003434782650972122c1ed847f10460a340f7828885470f7c150c0430ba909c617e890882370a74411411580b6108a07fc03910720942067c2650922121c059c2510a2a208a047c00d023604541a188df019d022e13280230fb1010e0458717011e0b4402182a103760a34063800d0016058c04582490aba0994059861d05461c8c39080c1018a0f2c07f410b86b60a2c15484d481ff092413886a70cc610cc2ab835b01fe042c27b40b384ca0304059832f091611fc41180230cc50b4604582d285670d8414540b38182031c33785610dbd02661ee874a8117023c005800d0166169c06380c50182010c0b1808b054602643c2867b0f060f2c35c856f030e09a448684bd07650266021828d0182031413288d50902122420b841908c6185c04c82b30afa061c1ec857a85671a1427481870a81026623186870afa061c2bc408b811e169c021828d018e02cc280808b0ed2023c2d380c70086092428080b3051a022c00682ef05420f641ee82d106b61e22045c039004a099444284e505661bc2021c0c10492003446982870086022c1aa809905b50b4614582f105a20f8c1c983f50fdd16261ec87a48afb00840e6816a893f1be4180c3d90e1102ce0b08249093e15f42c8861d00861e043b8800d0016058c15183d907ba167c05942a385460314006891505160b0c18040b384920264021828d001a0a2c15480b30b490c061c6830105e20ce441b457d82c20b1224fc161018e0b163e583d90ff9023e124800d0b121874162828b011e0b4c1ad8433893e1c52169c1610e39023e00682490b121874162828b0b42023c2d380c5018222ec2be82d30ed2185c21984a285a700cc16946178cf21adc486856c8afb09242c4861d011e0b14006828b0b4e031445d835b01821684021828d07b20f743c388d50902105c2be45a782c2159e3d2854f87b21dba094c0330fb1023e2d0800d0492162430e82c50516010c0b080c7017e030c1b08129011e153c05681a10356159c25187e68afb1b24345890d0af9159e2a78433084e22643588675121a159a2d0c00d0492162430e82c5051605843b883d907ba1ff42cfc35b0f5916260b085890aba167c3958727018e030413286dd0ac219922cfc16107b2167c39b85a101821d1a2d0c2650aca139436d459f818e1c722c4c1610b1216442cf8769004a099427286e28b3f0f643c3802504ca139437945918f3e1dc41ee87810072003401286ed00c21eb4264c8a506b613222c4c0c70ad71dbc1ec80c70f49159601186708ac3008c272455d8e5a0f643a4454980421a522a2c17f015e014a287c26509cb00e40068061067e1f64249828d0a1e0942264c28d0516215415482fb10b612a618782f089470994249848904a2145446a4477851a18f221ec039112110ae0ea8870879b05f40f8817886f307141e0409f8292027a1b2c0b5009d0cfe01c88ce853f119c47242838cca02f435441ef81920d8434941c1862e07020efc4e50a59070600684a3113e128204fc43d0892027a051c0a30db9027e04f84a901d9069e1eb87d682c30f7c09cc3d70eed02de34880bd0da102ce019826711620942051c0c30d51023e05a82a10546002c00682c505160584410890f050607040d581a7071a24541b283c31142041c1f8833b067e013c1f281f50319010e30e800d050e0aa416280b3011e02dc09c81df018a0304452808b015e028c0f7804304d21eec1ee87e883df15fc1ee859083bf163c3ef87e3053e1f8205bc00d0e6a1c9c45283dd0e71023e0068287058a0aa4047813903be031406088a5011602bc05180b70782))) (q (ReplayFast.packedGroup 6 0x1f4c132824509061224242849908221294175824b0501022e03b80b6807b020c0e080a3024a020c01e814f01160994065802501ca01dc12487cd018e1bf403288ef000e1f64249842d052a094448685ef05520abc2c389130c81053e03b869101821f32051c0a3029d070603b87bc8147028c0928083004a0994485886b00ee1a4405f86e28147020c045c0770fa5020e041807700861ca404580a30d520a0c03280c50e560d1c25d87268117010c04180770e5200f40e0872b018e030436e866500ca1cb4393829301150706021808300ee1ca40e086dd017e1994396890b0e4d070603283470e5a1c9c149826504fe125c25c41018d9e03143e5408380ee020c08086cb018a06560e187b882cb060c0f34101824a0a4c08080770d6e0594062876e820301dc080416580ca01dc1a3827f092a24143b840838106053e03b8768810704940418293004a00f403b814f00ca1f641328770829f01dc46286e2824b01dc021876c81a30abc40d40838526009401e8077062e209c0ef82650df602fc34782fd096e135c250848104f20a7a03bc08300ee0f6439b4083810601dc1ef80b38d7203143bf4083810601dc3c140838166034401e81cd004204940a780c70406032c072807700860924372875300ca238c1e8880d08c2105c0cb857d121a175c0bf856f02f206840b280830c4d0596157843e829f01dc09fc3df0efd049603b878081a301dc021877c81670f6403b83df016603043f240cf91f2053c11283fc81670f6403b869481070b5c48940778106008c012807707be1d0c060866c810701dc041808787b21d32041c3df00ee020c3d080c50d85020e04380cf00ca02cc132808300ee00f4477820311c6124c23082510afa0abc156817f0eb218c423d87ae819f0f7c03b87a1018e1bba059c0770f4d021e03b80430f31020e03b83df0106099404380c1017e02f421780cf0a6614c438386d700ca02ca067c087018201dc1ef80430fe9021e03b83df01060994043869d0a3a146c06380c50cc21974032803d016723bc45187d909120c641898291048a0a3c22b82fe810f01dc021869881071a7c06087fa80ef0f7c03b80250046198c060871c80ef0f7c041808700ca0a4c08882490166033c06580af018a01dc13288230fb2120c019803d0836126435386050a9609f414b82a9122616f203bc0af018a021c149808300ca0f7c06780b300ee10443ec849d04ce09f4154871f00ca01dc00384350196044414b82490c5e15d448985de819f033c06280c10cb600f43ec82650d05033e34080bd0f3e10bc06740b38072233c157849d1089021e02180b3010e009400f85ce810f02cc04180430bb61c6c3cb829d00ba065c08d82650fb2120c01e841b0d7a021c05e81330cfd02ce02183df01a2049413283dd07be020c08880430166032c38d87950a4e14a40e680c50d7a04fc3158195030605943aa419580861af401e80cb04ca020c0888249120e15f4245845d04a2105c154890d122615c20b2c0430e3609240bf818702f215c41668912827f00f4005800d00c2233c0a487d9083e2034249828d05360a6421b819304a60d2404a8131022d02ce02180b2824b010c3cb40d1804a008c33480c10e7502ce3ca80c10cfd026600f80ce8107026404186db0086031c05f80c301660a4c1ef866b0ba21d04217802300be033e13287d881670f7c39d40838132020c01280cf052602cc41183df09121bac23180c10cbe07340b681970b8102ce06780b300be1712067c0430dd1020e06180c7004a033c06882930106208c1ef8489085e104402f85dc81a307340638025008603441ef85f5032e212408d40d187be1fca067c0bf018e0f7c34040998132033c1ec86e0819f031c04c83df0e39026602182490132001406786ed0dd2018c14988ff11aa22141ef848105521bac20b80c501821a8c32f8913121a154a067c0c7015f0f7c2c44099813202bc01e83df0dd6031435140af8132010c05786e88167010c38180af00ee03141ef8704815f0a4c0128411000e127424484c508b609f423c827f100e14b41ef83dd05560d9c1a58263095612b422184570852138417f81cd0afa20340b2819508020ee204cc0830186031c012804304ca0f7c21787d905261e52041c0c707be0b1203bc03d0d81010e04c8083008601dc02e85ca80ef01dc06380830db5026604c80830e2d026603b80c100860264057801f004616ca057c09900ee031404186a9007a02bc396409980ee030404180430132007c068409980ee03140418099007a1a9a04cc0770822122424980af010600340e08098815f003420880ae80ef01dc041871c815f099424984890165021621d80868107020c05780c50d6e02bc0628085003a020c36181970d82033c0e6816d08c2121c08d86b8819f0304062865a815f04940f68085003a020c03b86bf017a1dfc3d08681053a065c0e6884911a902160218083027e03142de4083819e0304063803d010a095412687bb003a0924005800d0dea1a3402e81330f7a107400381970836116c0b484b3010e020c0bf857f051a02bc1438053009e0b641a0826e82a70e540a94255849a007406780c1018e021401e867b0dca073402e81410f05093604280430bad080e215818303df119422d857c8283065c40640cf80ee1dfc042c03d019e04940638085004a) (q (ReplayFast.packedGroup 6 0x204022429b83060a6a162c2bf04bd0af640784ae81e301bc07842bb80c6016c2f540e78046039a15ac42110590aae0a481a30a21086e0a4821a854700c443042a180ca0184327429f8d6a0f64357429b906a05a214cc061019d09c6138876e85230f6436a869b04061fe213ec0c50d6d09e606280cc81a7034c0b54271815e04e2126c46d02e5091e00583648217042c06080c70cbd089e03080350292107c22580ec843b183c38081dd105908461ef8224841b0f642d141fd81561f120fcc22707c1077e1ec83dd0f69067e0cf820c8353087420540e7805e039a0b3c1f9066d04f601688ce824709c433c411d8eee04661ea8778821b030433c410b82321a0205bc09f0e29010e02180b70271010e02180c5016e1dba067c183006e08ba021c0b700861ada066c3d90d8d02de1ef804307b21e9406286c6816b0f7c10840ad87be02ae1ec87f68087010c38a8043013f0f643924097803209ac01787d8811f0f6439f408d87b2186a021c0cd0ee603340918025019e027c0458043007623ec05b408b80ca1db2021c10d013e033c04780cd008603040918111004a039405b8293012e06a401784c30016003431287510ada02b43ba83cb0776064c0cb85d5015602d40458901011a244409e826d054902de04f80cd0ed9027e067808f019a027c312408f811e03343b9408f819e033408e876d019e043401280350246018420e8455084611840b384cf098a12241e88149019a010c060800d029e19e43ba80b70796042c29081df11e61de40bf82a902d60ef41f7808e821b03343b840cf819a033a073c26b116d033602180c1024604340fe80cd00ca018407382030bfe027c33f40e78f2e027c30140cd83fa00ec012842308da10ac0668603013e1e9c01288fb0f2d033601d8025084611b4215841109120f44224841d08aa07f40ea80c10292058c07380ed0f520c3c12e825f04c20afc122879705f60474178869f0686033408b41fd818200f433e82030f1d043608681c987b21ec20ddc3d90ecd04360918043048e09340608111004a0394005800d039219cc0e6861f0eae027c3aa8065052606ec0d4856308c215f40b6817f0326065c2e9808b016a2404027823102190726088827904fa0a0c13d80ad0392019414741c9839a0a3c14981a907b20f742308473098613342be817f02f605e40e981a1039207f43d983cb07720efc1ff840307ee1ed2147c3d90f350a0e1ec87aa84fb027c13dc3d90c6909e6060827187b21a22131c1870af909561ec8622849b0304012803500c2052400383d108b60934342857d02fe077c3ac424d80c2009401a800708b6233c26784c507a20524006811d049a15f40bf81df0eaa1d5c0a7875b02160f743af41df82f605e40e981de849b04740128035119e133c26280c10d0619fc060800d029e1a1c08583dd0d15092e1ec869a848f00f40e1c3d90f25010e0e18042845f1084449404380861dba0f6c2c905760eba0e1c0430b11054e0a9825e837711f40c384610af9069e0d386e28353121c24d84130a59048e09186e30246069e1ec86f282a722a415e822e8247031c021856a823b009414981c28157003405a83a5035202940a9882081470d841444043808601361ef81a680870b9407280430196032402680a3096e1224231848105aa06ec01183df0016003438a87510c4a00ec26b805f0baa1dc44378183113215b40b481a1016a064c052811d01190136051804305fa0a4c25b84830932121425283df019e07b41a2834301560b9407280cb019210940dd800b001a1c54312877910de01342b6877507960eec1dc8193032e0ffc2ea83fb016a048c04640a387be028c112c3d70f9107b613d84a705d504960cb812483770f5c02180350376028c1ef87c88377018c26b412580ba008c14e8133010a091a051c1ed029e0b9407280430196032417e802307be00341ed877501460aa4145828704be096c1b0852f10b1028e006877101461de206bc29d00b62152051c361098d027e00680f080870f7c32b809f004a0a4c1ef80ab019e070c005800d03ce02fc0928043104e1254017847f014614b40c9819704c215b42ea8625113a02d406b808c824b0f7c11240cf807a1daa051c47f0a5a12fc22d83b0813f0f7c38a81ed03ce02fc05583df0eda00941ef82e501ca003409286e3013e1dd405b85210146189205bc03500c20f4416a87510346226204fc3df01ca0b9409286e3001a03c43ba83cb0496003407883df004a039401a806102920f4429083db11e61de415482b5057a033c04f81bb016e0b9c289424b87ae190a112c3d70e0107b61ef803d07ae1f0a0e0c1c106b20d4c47e4165807605920f3c3d70d1102ae1ef8770809b1f4416581ab117e11ec0268379015501363e882cb035622fc23d80ab009a096a0efc1a10435070e031887283830a2c473828881e320ac05140ad801a1f440d588bf059603c40564167806a233a0b1c1d51059053e005800d057e23d414383a7075a058c1534125801a0afc47a825f07420eac19540b7801a02da058c197016102de47881668147231c160825b11c2097a045c3a307520a941f54083830a05c203bc065068e2072021c06511ed00f601e808300ee1cba01ec083007a010c03b86d1018a1f32021c03d01060704012808b05fa01dc02187c70da2030c37e8065068e) (ReplayFast.packedGroup 6 0xafc12d825f06420b7413a40e38f061c5c2eb8627016215ba070c3930485037e2d683290c21020e15f80fb0592096c162833505ba048410b8083065e0e0406f81030655020e1cd82a6809703ec15f8083045208cc11880ef01c2038c12b820b042604ec025825b068a0b741fc8405065d012e15f825707d60a141ac825b058a0cbc170826d078a0f0c0878185035a012c0bd40ef857e0acc17d887f0382096c1628261061e04841f7828505be0d0c13683eb02560f2c1228489090a12941b2813d05d61dba041c0fb01f20afc43f81c1058a096c13082b305e20bec1f5812107de0a1416f835905c2062c17483c5034203bc0958393048a120424482d506ca020c09ec3df027a1baa041c7710ada020c3a8413d87be04f42b9412b84ee1dfa090c25b05ba0dec15340fb80120d1a07cc2bf0566038407182570382050c46883810509024e0988092809703e4111827303560e241f883e701f60e2c09583e5044605dc19b804a81f703e41f8817707ce03ec19b83e481f3088c13981ab07e60fc41f381bf048205dc1ba8157024203cc07d80f901de0c32090c37502ee04841868903067a03da0abc35f05da055c07d4121871604840ad819d042903e619980f882af0e5c0af81ab1101012e0df8191031a003c0d5804b01ee055a129c7d70f7e0ed4398422b80b220420fac035023d03761f38491090e0374129411f80c6108a06ec30f10ee218a050c0370b550156081836b00aa0714050818d045607d408f80dc838f071c0b94175829205d2038c071018e0d2a068c30f068603420b1c1a302c611a41cc437d858a0c9c1be404f8606013a205c2670919009e013822c88130f9c0128403883a104424c8219891221f2100c219036208021e6c2c3065d0e660308035112d07ee0fd839883e705f41e681f307811006115819087ff0f643c343fd83060084407857c87ef0f643ee43e787ce0f64021878687cf010c3b442058062075c10242d785ae189a137c0610c59081600b818104dd025e02f8295012d05660ac820485a300dc168418b873e062a094c01902510eb601983ac875300ac1f343a18066134a181c0c106050e4e012839285cf031c173438f818a0eca19dc33b0741020e018808286e709ec3124329832e18c2171c33505c60cba177c3d90b49082601f82ee83170ea4081826d065105a64328168826b08240c58373026906a61c781a887df0d6c142421b80c2086a1f5c06f068d0f9e09b883c86e3075c0b9436b82060daa1b7c8a506b60a3414582a9110d0886053822101510db600b84ca86d70024028436986d20dbc1b5836d0a150dbe1b4850906e614621b4c36906de0dc428643e187be15ca1edc18304dd0b7e14282df04bd0bce037834a858f0f642b6428185b20b8c05340d7803e035a127c267003200cc1278281061e0d0c12282fb05e5051608180f2825f0e8c097820b028905561638154879700640128556877f22ac17c417583ba05d21c5c38b110104a61338128838301ac0e043bd8446102a1ddc06b06950c7e114823303590c0e181831e831f06fc0d6822b031d0ee615882951089026e04d8170808b10c402243b78702037a027c0290206013a137c83502d5013e02a804f05c609ba1d3c3c5074e0f0a1dac29d032e164a1aec491090e094428a824285cf0d7417382f887670c9c19643b18daa0c9c3f843af8612138a107c20f01bd0b9e1ae807105ce0bda1d6c26b030e241c476409b81360112196c32d05f1085e1ad82f6840b103410b8204817b02f400741b1845208cc0d843ab8562018c01a8824874f088c20443a58612211a1d1c843081d0e861bd82dd065d0e5638c8791032e17621c9c019003e14d21c6c1dd0b150ae62c583d70b0507be0f7817282ab0ae4197415182a2055209ac45902690a261a98288870f0094403437d8bee0f7c2f641ff83fe1b6a026c04d0f4107fe0ff85c085a70b4c2ee43798f320a543c14175807605d21bbc03b03aa05d60ba846b01d903d605e810301e90d9e3c983d90ed50d96048862c85df20cc465419f85de067a10fc2ef043d0b9e17782e685bf0bbc16f41ed85de07b20e0c2ef0381054e177815286970bbc475434985de0e32164c2ef05910d1e17788f4868b0bbc461434185de117a19cc2ef10d90cc61778814865f0bbc1d7424185de0902196c2ef04be0e1c45482f5020a23a218cc039110d0c5e157884486270aa442e431180461042182c0170302204217fc17f04c211ba177c52107b214aa15ec0390a490a8e01882bc849b0a5440c40f9867a03e211ac17b037e05f210fc33306fa0eba0a8c21f01ee0542116c06b001d047e08f815483e708b40f141b9806e093408ac0370229045e229811683330c1417b418583e60bba0aec03f030600941328885115e0614128884d0916124c22d8415084e05ac1da8173040e07ac198823500fa066426d83e702b906660dc84710331061644283b7115d039e15181851062039a178c0dd01c20dfc0a142ef86722142173c8f105cd0ba6196832b066a096a173c333114d09a6134888885bf0dd41998385075d09fe02f829504fd0b6e1ec875c85af1e140d1875285a70f5c2f242d180b60ad2068c06301a1054e0a988b48237007c08d401b803e006a166c06311fd028e03880a2856701c415942578682095a165c0610c5d0b2603588f48103)))) (q (q (ReplayFast.packedGroup 6 0x183c08a846d0439030e0128161019200fc06282b301460d8406182a9051a0d04443879e818b007c0b080cf0dd60d6c06282f705f6170406c81ff0dde0a7442540cf803e1b8a064c1610192030c1b082b301460d04012862d0f1a177400d87a30f3e016c06740c982c2007c06480c5093d032637586e706b60f3a05ec6e700361bc2059c6f700361bfa042c1d505a1012e012801d0bd1007e0ab804b00d606440cf804b003e02140b08157033a1dfc03580c9005602f401f80b30ae6099c1ae846d0f3e10ac35f40b380d600ac05e839d007e044444a81090166217c1238261055205fc1ae8461103e05743cf40c980d600fc3bf81a500d6044444a80c91142041c130824706ba05fc0d141a5841a0604133835d034711842be8680833f012c035815704e2064601e834a8167042444e408580d60214143828b06b20d22042c06b058602141a48288803f007c0b0804b00d6055c059819101820d2a0c8c157009605840c8819d804a1dfa0c8c26f119a1dfc035803f033902ce035803f0322067c01280b2833f0d2c062803f033e068c3248609040618020d1c4c906de0b2a0cfc03f00c213241ff4191807e09bc080c68107fa1e7a00fc161009601ac0ab81010322030400f87b8833b128c3cf410187ce012c1dd815702c21dfc035803f004a067400f836f0ee1007e012803f04de23342518653003e04020cec06b007e0eec13786810f3e0c44251419182c2012c1dd876e830b0aa40d0820882530a6436240b38c4e19ec3c0806107f90206012854280df00943b4404b809617541ec85e4809706140378157003a01740b0808100961dfc2b787690696060444580b280970174037801d007e012c26485728103017400e806f007e108c2368129007e0202094c05d003a01bc01f84c90acd02063c0876908560ff435c88dd0cf5012e01f801d07a2105c0c082670096020409441858322055c0c2803f0ed206740c7c1430f010036006818e8137009401f81810c72099c04d401f8ffa0c6c00f419182c2055c0c2802503220d6c01f818f001a03141b7828b0f560c4c36041918bba1dbc3d2862d0f3e075c0c181b8831f22d410b830f05f6216c42a82a9051a0fba090c1210f51055e0b08156830b017403085ac82eb00ac116412180c204820abc18f02ea1e34078862d006e068c0ab806b030a064444c846d030a01841b68572832300dc030859d002e06041174157834600dc0c8889908da055c2ee419180c217dc00e87cb0242075c3fe417587ce0bcc45a834b07760c3c02c8191071e06740ba862f0c0a18940c1888a82eb068c0678174833b009400e85d682eb1b040ba87aa83230f9c1a5805907760bcc314878f0bb20074067418f86ce006c3d180f100360e3c1f3815307760c3c31987b30bc61b1400e801e81a703f4069407f818a01fa0c6c02b0179062e133816c830b0f9c29f417791aa120c24c82ad08f20014442416d909a094417d848f05ee126426f416b90b6214c4124167817623220afc34f060d056e01a840282b3005c0c3802d1021055e00e811482ab00c4182414f805620220a1c1830267108c408846d038d0156099814508820e4402a413d85260c5a09dc26b00621f62089c11304b9047e01b811e826b0c5411e413386d613640e281f10319049e1338862824b0bec4274121806e0ad2089c0df04b503ee1a7819881e70cbc0aa826d04b5034e0e680d280a3236402840ef83ae075436a40e38296029206fc31d03d903660e683090cbd032e47c83be81430c24107409d84da0cba042c2b70799020e1f3832c80ff0cbc198832505f1013624e82188097005c151401b8096006c0d9404b809a0afc03f825b073e006c15f804a80ff01fc0a782f680ff053c1aa834d065e0c7417a404d857e096c162832305da0cec142404b85c20e9a00fc1dd044d006e0a7804b057e0b2412d834700b2006c041804d003e079c340401f84c20acc03f82fd0e3a1774375829d032e04cc00f407f856601fc1eb87250de604942f2404d809a020e164814f057e085c09083ee80370afc12d82c9033a0b1419a834700b2053c02582b307d6021413683c9010620ec1a98285051a0e043c187170bae19ec37286270036065c4058133083613e4281809d0839021615f825b05920f4c1f7812a80ff01fc2ee4083865e0a9c1c28284803f007c042824280ff1dfc3d0871d0dd60494340404b857e020c1f5828704b60a141a98359058a0cd419782e10786101c1e2804b07de0cac15988c107e204ec0d6823900d60c7c09380cb03c203cc06c8369057e0fac143825b050a0d4c1ac82c5066a0cbc17083c3080e0f140d6823903c206d4035831f024e09b40c783f101f60fcc15988c107de0cac0b382e304c201640e583ed01de000406f813d01c605b405084ef028601fc08981350a2d028605085c881c70b4c2308487027a13bc0a1807f01c2038a0a1c4f109d613b427981eb02b1037e06f8037005a04ac29b8555076a15a209ec4ff09fa13e428284fb03d20562077c0ef027a1dfa009c143003a004c2ad41438b9a005c29d40ef872604f43ec800708b6050c1be80ef0ba1050e14e87a0827b0f7c1eb82530be104ee0d288b903a2090207dc19f0379020e04180fb045903e61ef86ea81df236c0b5408381de020c02582bf056603ec162812103ee0edc10740ef8106) (q (ReplayFast.packedGroup 6 0x34032805f034e022443a830f01da051c09683d9107e0ebc2d840898d02177411d83a9047e0c2c05c82a480eb01a40728161001a01d405580c1052101d603482030306222c0b08065021501a60b0806900ea0084086876e80eb1dc4034807502c2003413880c7034e0434045818300760fb42118165102211b4291851f040e073c0b88871102606dc0ed81f8810b175c44a856e80d3013c0428011004a007403440858ee201d40278085020217540a786790ed212c4073408584e201d401d800d0eda02143b4407582c2029c03a86b680f7069c1af887509c60c3c052808880eb01ec13887710306013c03a80e10132069c1af887509c60c3c04440e1817e175204cc0750ed200fc027800d0eda01942ea8895018615b203ac04f00ea03843b4805d007e03d414a809881c3069c03ec35f09c60294084407b84e21dac1c786b680f31f1436680ff0f8101160c1800d0efa15c4018826b020e01e430c881f00f6011203cc07500fa01e445e80e0820f1df409d829d06f10406080856c81b7030408340a784fa159a052c40f01b60e8a044c06d0296103c1d18109011202940c280a6810b017c042410987460dfc097410787b21a52080c8950ba9032600680c881a3003412540bf80ce063204ac3f503520fea048c08508061782042c411093a0a5413f887b10a901a640485e8809f021402781a700d2031c48b8091010b003402781a700d20584063879500c6231401b80bf018e0402034c02b009e069c0908021003a00942eb867b01b21dfa015c02b04f60342015c0d107fe003402781a7010a03440848063005607340aa83d9025100ae08f846d08c20f7c0318069006e049c0e58107005604dc11d82fb10aa0a3404a8193103e060c1d7879e820f041c215868282130f7c08a8108825301a429f857a824f018c01b83d9101a05540c980690d1208fc146885505f6138c29f8572822b073408a8571040a1e6a08ac0690a7d042633f879501b300ac25a408581a200dc042810900c60ff408f8461039a003402781a70f02045406c412187be034208ac295105e21540cb82fb05fa138c3d0410982a20342042c0d1001a021406cc5db0bbe060c03180370265021606c800d009e069c0688109022a11b401b80850f02060c1b88786810b0454236805b006e069c14a885505f6138c1ef808482130ebc05640d981b203441ec85b8820f042408340d981b20342084c67b028a1a0a083c67d0d02196c07fc32710e9036602d803707b2063a068c06f0c4a00343b681390ee61dbc031803708061da2067c2250f89013e1f3804e819308440fe40c384ce005c20883e909120c3c43b812681370ab40b6404f809e0dca02ac4e701a20e92027c055009e01de00b80250add015602a804f00c200dc03b800d0822124c06480c3013605741c1409b806e0f4416a80cf03020dc420b84110926026c3ee40cf806e042401b83d105aa16640c183710b35030e064804f00ee030c01b8061019d030e030803707a20b54061838f05de060c21583710aa1030e030803707a20b542ca818306e2165a02ac04f00aa018401b80c3019f060409940c380c200dc1ec85a507fa151a02ac061006e015403b810900ee030c3b5838f00c200dc1e882d503021ddc40986b68187018401b83d105aa013c03b85810b0a060c1c78173071a153202ac00d00c200dc061876c809f018403b8111020e055c0c88121004a033c157804f07b20abc09486d2809f05bc0278055018a051c13082d701fd033e03b810702ae0644090802501b20f640af80370da605240b18169019e1fb20b4c1d502d21f6a06cc11101b21dea094c14903aa0574227412182ae018401b807702120482062c0290189048603b81070322057c08883d9033a04a406781208253018401b83d105aa067a090c061006e0f4416a812903aa10ac090412982521b020cfc78f08561aea0cec0d90f25064608383d900c200dc0c741638562058a0c7c7ab07fa1a220b4c42b08da1134076815d861e0e92061c3d105aa030c0c1837107fa1a6a02ac15f005205bc18188dd009e015403f883b05b20b841cf8881078d055e0838151801a0a3a0a2c183055e09940ae8169057903d6006876c809f00a4124816f01ea23740a2804f061e01540e982fe82130abc0b5410780de0322067c105019d032600680770eda018401b80c881b3215c193810301b20d5c0a840d9864e03d2067c32d064603ca064c76908061dca03bc077033a01dc0128276818b015446e40858f3e1dbc04287a480ef031403b8916818b003403b82a1006e1dbc0a1879e80ef024400680c500c200dc208849d019201dc0c787688193018401b87a702861dca062c061006e1e5c0a1876c81870f643fc408583060dc200fc63b07b21942006c0b7003e0acc1b080a3010a05843bf800d003e0acc1608361014602140b0878d007e0a3415488850f3d007e006801f01670f9c179401f8166007c07c40b382c202cc067400d801a169c05ec3e7077500360b0800d01660d8415980a3010a1622059c3610566028c042876e801b007c3728161004a030c00682b301460d84042862d0ede177435f81d5022a11b4438879e810b031c1a0400d803e0584042803f019e0c0401285c10c1a016c00684c8810b030c012801f01661a8c05e85c1010a1832059c0c3004a007c2e186a50166) (ReplayFast.packedGroup 6 0x1ddc08c80050e29000e00080030ea1000606680030012077c000803100da21d418e832301be0cbc089830f05c60a04054814703420ddc16d400980120a3c001800b07b21d7437987870f5615ec3d88065052601a2005c00303be002c1ec875d0de61e1c344803b00ca008c022400b82be002c1d24003801e000c08e400f83be000e00186b700060332005c323063a000404e81128007000c00586e30ed21dc438a84e305f621d4191831d00020ebc018867902260cbc023826d0ad9002e00183d90de61e1c3d5872509c60bec43a8323063a00041d780310d12044c197804704da15ea001c009000600fa004c0f10001000e02083e700020cb4191831d022203ec06f8113065e0b8c136822100ce000c3c3879b0af61eac04b85e48007000407d8113065a0c74191832f04da044406f82e30442019c02c8003002a0984005800f05f60bdc1a18009005e155c2bb88170ae100261ec80910ed9000e08880010182057c0a7832d01be044c18e832305c60cbc110826d0012000c050400f848a1224208802f058d002e1ff8768800707ec08740018002000c016801b0ed9000e000802d00360a3a000c001001e000c005800906960472007c003005a1db2001c00103be002c004802d06960a3a000c001023a077c000c00106b60f9c0a9821707c60252000c3e7005a007c007832d000200b4172824900e6000c1d883d900f1000e27182fb000200b401a877d0bb6035c3cc400187ce00b405e800100061db4047802b0ea9000e00080bd005a12d4027801f034e0cb41c7830f005a09240f98003044e074c11a817b0802220a027c0bd096a069c1c7832d000200b41248003003e003c02c832d06460c7418784b5029200d411383d103a611240be80e904020ef407e816706720cc410f83f880070ec41ec86cc80030ecc01680bd000600040f2804f000a1cf439486ab0e6603bc011866901b2032c0d381af0555013e38880250ec50006196831d0646013c000830901f60cbc13680bb00a1000601680bd096a069c027832d06460c3c19c82f706860002027c3cb00bd0006001826d0176059c12d805700a603f41678189009e01d40be81b10336024c00086bd03b21e6a03ac1d303c600041148131046d000e32380250c29000635e80030002052408b80ea806f00dc0128564806f152439b402d805a00dc027406f8c26009431b4037806e00b202ec607004a023201bc03707fd005604080148033017401280190ab1017e2b780170e2d017639380170afd013e0378714806f009404f402d808200b4002804f005a010401b80050e2d00de0168041000a00dc043872e809b1cdc026874c808b1e1c02287b0806f018c01b804480870a4c03d402d80ea0104021802d0c4a09ec016c38f005a1dcc35b8063006a01143b4402d871e00b41ec86c707b2018c01a805d008a1e1a02ec063006a104424e81f508c20f441ec88050fd61d341d583b9068617ec27386a1039a15f40ac817f0b5205ec0bc889b03a6068410d81a6805b018c1c783e70106017c07d832301e60f6402e86d90da600b4022405d80c600d4208849d09121ec443e878680870e3c02e863f0d9e1f4c02187ba80bb17f41c7878100c601f402e804480fb0f64400407b9166090a03ac0750ec20f643b2407580ea095431040758ea201d401a838f053d01d603180450375010e031804302b501a600c813a80270e4c009405f87ce041202ec62f006a1b02027c08d0c2501160218402808301043da83d90ef101061ea83dd0eed00fe36383d90d6d00b62a8802d0c1500c60638351033100a62c683d50b1500161f38005009e005c00e802501090036012812a800b00141418068800b013c006805f000a00c403a86bd017e01f402780750062003402f808b000a01ec35e815f007e069c02080bf02de176c2b8805d020600a40628007041e09843be847f10cd0106020800d009e01d402f80050d7a02fc022407b80f6003401880a700ea057c181807f064e013c0f6825904da02fc0028045808a176a03dc005001a1e2a03ac00500ea0344034403182c2003400280ab00d100160c18069009e0224002803f014e026403d40058112029c0648327074a013c04480a70192215c1ab835f064e022c1a7800d06c60bec1a180b90062001403a806907b2029412686948193070c03440b9814e02240c180690172215c1af81a700ca04ca05cc0a700ea01a4027867d017e1e4c0eb83950535029e02f80cd00d102962a388950b710266032814280eb022c02f818300d2013c00681cd0afa0f642308445013201d405280b9007e00c41d88875014e069a05cc1830afa117423383d903de074c05c830f076213743ee40b985ea03dc17d80d2814b01a41ec800d0da901d603a809980d20f64045805f0306013c0448099007e00c405281a706be1b1c42b8792814b15f423084450872073405280a78f260c9c17a82fb0af620a444a85e4814b154444a85bf052e1b6204cc08900d2060c2be8461088a0f640e6805f009e0ff403281a706be138c17d80d502620e8c363408b80d2017c13c8089815e01a203ac06902c20034055405f830601a4027800d01ca222c101807500be022404c81a700ba022c2ed409986be139c33f408b829e0a42044c0c900bf01a4215846d089a00ec0ea83db03960a6c0c98183111601641018161009e))) (q (ReplayFast.packedGroup 5 0x2c31280010072002c003801100c60abc00f80c70046006c0c587bc80370004003800b0022007c011801b0ed1008e2bf858705260c5c24a847f070e0bec2718028803f0abc03180390572007c20587bc803f006c0ca40118016001c00882e70ed9004600580cf0016000400381b30566028c154828d0ed20c643b8400b8022001c00080b50c8a14f400586268023001c00080af003e02bc003800107ba0044173879c802301c4008877c803f0abc0318039018e05aa00ac05b0281001e00380190029006e15782670085005600386e3000e189400080070ada1da400a876f00c200e401740158ed20cfc24981350eed001e03b80150002006c315853d059a00cc003847f0c4e099c260863080370054000801b0a7a1964019835b09ce18bc2ff8627030e0dbc0e6822a803702d400ac001002a069c00d802300c200e4467803900560abc01683e7003d00b62048576805700e40178570804701843be82af005615ba00dc001002a069c09f8039119e122405683df0ae6099c26087a0802b006c00a800100721b942a982670dde1bb41d680dd061e11841d280228037000401c8061002a006c016802f807a030a016c001087a118401c88cf09261e0413183a102ba19ea015c2690f01006e2b78039119e12242bb85750946046c0358538802b03e400083e107be1dfc00d85dd002a1e8200dc43d08c2006c1f3817480371a04131879e802f0f7c01740038182223a000c0010ed600040014015853a02c2008c00b0ae1003e012801d0be500062d38001038500261f385a70002003c3b5800f0062002444a87150baa1da414a801108f605fc3b8801b0ee500460078009112a17540188769052a1c543ba81770ee1002600785a700621c542b6803300121dd401581a70ed201940614009801e1c542b680170b4e01040188769002a002c004400f8b4e00040e1803107b2003c23d817f0022225404f85e50f561e1c3d88295003709940cb84d08023169c00783d9006200ac0d3801b00ca00442bd803301861e1a008c3d90abe00cc208804c801f0f640208031016e003c44a87b30bca1e1c14a81770f55003e05b83d90b4e00440d380650f66003c2bd40118b4e2104008857b00161e1a007c2ad002e003a015c47b0356169c0368841005600b40244031808200c401a876c8017099c019800a806b010414780318166169a017c025002e163a016c1ab02960532015c47b035601b41e081f3038a038a011c6ed0dc6197c1318552803f124c24e8489049d006e00888090025005601982670135003e019816a801721d4271830f0249002603281a6800704e4000854f0f4a00061c780030002) (q (ReplayFast.packedGroup 3 0x36006800a801f002c0108025000e02bc008800f004e0304009400f87ba003a009c3dd0d2d004601080250022036c0134011804a00841ad801d0025002e005862504f6002e00885a70002001c00a800b0ee600e4208849d0ed204f43b640158ee600e43b482e7007a005401384110912175408d8770802b0184371400b80c2002c15d401183920ffc1ec85a7000e000400a80110072104424e813d0f3500562d3800700020f741ec87b506b60f6400a84e70245005601c81cd002a00f401385e48027139c2da401180c2018c02d81a71136176a005c89b034d001e00580190016001c008801301b20202008c0170017) (ReplayFast.packedGroup 2 0xa000c0008750800700040014005800a02da001c2db000602da002c0050081000e1ec83dd000a1ed2000c009016e002c000806f0002017400540018016008401280070002003c025868d001a000c03580550f6d003e0058001001e003400883d900aa00da008c02507ed)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14513 : (runProg 6 (evenMask 217) (s14513,get4 s14513 0) p14513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h67 h85 h89 h114 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u122 (R u114 (R u113 Z2550 113) 114) 122)
  have u118 := (R u122 (R u114 (R u113 Z2553 113) 114) 122)
  have u98 := (R u122 (R u114 (R u113 Z2556 113) 114) 122)
  have u82 := (R u122 (R u114 (R u113 Z2557 113) 114) 122)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s14513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z7835 u116 116) u118 118) u123 123),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1513 u85 85) u89 89),(R Z3181 u58 58),(R Z7043 u98 98)⟩,⟨Z263,(R (R Z1897 u33 33) u53 53),Z3633,(R (R Z7231 u21 21) u85 85)⟩,⟨Z590,(R u122 Z2165 122),Z5093,(R (R Z7442 u89 89) u123 123)⟩,⟨Z992,(R u112 Z2389 112),(R Z6830 u89 89),(R (R (R (R Z7646 u21 21) u85 85) u98 98) u116 116)⟩⟩,⟨⟨(R u1 Z43 1),(R u96 Z1606 96),Z3325,(R Z7096 u89 89)⟩,⟨Z328,Z1954,Z3697,(R (R Z7285 u118 118) u123 123)⟩,⟨Z648,Z2224,(R (R (R Z6450 u21 21) u85 85) u89 89),(R (R (R (R Z7507 u21 21) u82 82) u85 85) u118 118)⟩,⟨Z1148,(R u112 Z2476 112),Z6865,(R (R (R Z7668 u21 21) u85 85) u118 118)⟩⟩,⟨⟨Z141,(R u96 Z1658 96),Z3399,(R (R Z7123 u89 89) u118 118)⟩,⟨(R u65 Z441 65),Z2016,Z3813,(R (R (R Z7337 u21 21) u85 85) u116 116)⟩,⟨Z720,(R u112 Z2286 112),(R (R Z6752 u21 21) u85 85),(R (R Z7546 u82 82) u116 116)⟩,⟨(R u96 Z1236 96),(R (R Z2810 u51 51) u53 53),(R (R Z6934 u21 21) u85 85),(R Z7697 u89 89)⟩⟩,⟨⟨(R u1 Z205 1),Z1818,Z3495,(R Z7197 u118 118)⟩,⟨Z509,(R u112 Z2073 112),Z3873,(R (R Z7409 u82 82) u123 123)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2341,(R Z6805 u82 82),(R (R Z7578 u89 89) u98 98)⟩,⟨(R (R Z1408 u89 89) u123 123),(R (R u57 Z2916 57) u58 58),(R (R (R Z6977 u21 21) u85 85) u118 118),(R (R Z7749 u98 98) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u32 Z1535 32),(R Z3260 u123 123),(R Z7058 u98 98)⟩,⟨Z284,(R (R Z1922 u97 97) u117 117),Z3641,(R (R (R Z7236 u21 21) u85 85) u123 123)⟩,⟨Z606,(R u122 Z2172 122),Z5158,(R Z7472 u123 123)⟩,⟨Z1021,(R u112 Z2430 112),(R Z6835 u89 89),(R (R (R Z7651 u21 21) u85 85) u98 98)⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1643 96),Z3335,(R (R Z7109 u21 21) u85 85)⟩,⟨(R Z349 u67 67),Z1977,Z3733,(R (R Z7309 u82 82) u89 89)⟩,⟨Z657,Z2237,(R (R Z6463 u21 21) u85 85),(R (R Z7514 u82 82) u89 89)⟩,⟨Z1191,(R u112 Z2481 112),(R (R Z6876 u118 118) u123 123),(R (R (R Z7674 u21 21) u85 85) u116 116)⟩⟩,⟨⟨Z179,Z1765,Z3424,(R (R Z7131 u98 98) u116 116)⟩,⟨(R Z455 u89 89),Z2021,Z3821,(R (R Z7342 u21 21) u85 85)⟩,⟨Z735,Z2316,Z6766,(R (R (R Z7555 u82 82) u116 116) u123 123)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z2839 u115 115) u117 117),(R Z6946 u82 82),(R (R Z7710 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z225 65),Z1828,Z3501,(R Z7207 u82 82)⟩,⟨(R Z534 u9 9),(R u57 Z2095 57),Z3881,(R (R Z7426 u21 21) u85 85)⟩,⟨(R (R Z906 u17 17) u50 50),(R u48 Z2359 48),(R Z6813 u118 118),(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98)⟩,⟨(R u32 Z1418 32),(R Z3075 u58 58),(R (R Z6982 u89 89) u98 98),(R (R Z7758 u98 98) u116 116)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1559 96),(R u48 (R u32 Z3284 32) 48),(R (R (R Z7083 u21 21) u82 82) u85 85)⟩,⟨Z296,Z1929,Z3649,(R (R Z7243 u89 89) u118 118)⟩,⟨Z618,Z2191,Z5223,(R Z7493 u82 82)⟩,⟨(R (R Z1041 u82 82) u116 116),(R u112 Z2434 112),(R Z6847 u98 98),(R (R (R Z7655 u21 21) u85 85) u118 118)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1648 96),Z3357,(R (R (R Z7113 u21 21) u85 85) u118 118)⟩,⟨Z354,Z1993,Z3758,Z7325⟩,⟨Z671,(R u48 Z2254 48),(R Z6633 u118 118),(R (R (R Z7520 u82 82) u89 89) u123 123)⟩,⟨(R Z1198 u85 85),Z2647,(R (R Z6905 u21 21) u85 85),(R (R (R (R Z7680 u21 21) u85 85) u118 118) u123 123)⟩⟩,⟨⟨(R Z189 u67 67),(R (R Z1788 u33 33) u51 51),Z3432,(R Z7150 u123 123)⟩,⟨(R Z481 u9 9),Z2028,Z3829,(R (R Z7348 u89 89) u118 118)⟩,⟨Z772,Z2328,(R Z6777 u123 123),(R (R (R Z7567 u21 21) u85 85) u89 89)⟩,⟨(R u122 Z1352 122),(R (R Z2887 u116 116) u118 118),(R Z6952 u82 82),(R Z7717 u89 89)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1867 u98 98) u116 116),Z3531,(R (R Z7213 u82 82) u123 123)⟩,⟨Z557,(R (R Z2130 u97 97) u121 121),Z4810,(R (R Z7430 u21 21) u85 85)⟩,⟨(R (R Z959 u17 17) u51 51),(R u48 Z2363 48),(R (R Z6821 u21 21) u85 85),(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116)⟩,⟨(R u96 Z1444 96),Z3134,(R (R Z6990 u89 89) u123 123),(R Z7774 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1600 96),Z3317,(R (R Z7089 u82 82) u116 116)⟩,⟨Z300,Z1936,Z3665,(R Z7267 u118 118)⟩,⟨(R Z643 u9 9),Z2207,Z5800,(R (R (R Z7503 u21 21) u82 82) u85 85)⟩,⟨(R Z1119 u21 21),(R u48 Z2471 48),(R Z6857 u116 116),(R (R (R Z7662 u21 21) u85 85) u118 118)⟩⟩,⟨⟨(R u1 Z101 1),(R u96 Z1652 96),Z3378,(R Z7119 u89 89)⟩,⟨Z383,Z2009,Z3794,(R (R (R Z7333 u21 21) u85 85) u98 98)⟩,⟨Z714,(R u112 Z2275 112),(R (R Z6719 u21 21) u85 85),(R (R Z7530 u82 82) u98 98)⟩,⟨(R u32 Z1216 32),(R (R Z2755 u50 50) u53 53),(R Z6915 u123 123),(R (R Z7690 u89 89) u98 98)⟩⟩,⟨⟨Z194,(R (R Z1813 u67 67) u97 97),Z3456,(R Z7172 u123 123)⟩,⟨Z501,(R u112 Z2061 112),Z3861,(R (R Z7390 u118 118) u123 123)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2335,(R (R Z6795 u82 82) u89 89),(R (R (R Z7573 u21 21) u85 85) u118 118)⟩,⟨Z1376,(R u57 (R u49 Z2908 49) 57),(R (R Z6973 u21 21) u85 85),(R (R Z7732 u89 89) u123 123)⟩⟩,⟨⟨Z250,Z1886,Z3615,(R (R (R Z7227 u21 21) u85 85) u89 89)⟩,⟨(R Z563 u67 67),(R (R Z2135 u97 97) u121 121),Z5058,(R Z7437 u89 89)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2378 112),(R (R Z6825 u21 21) u85 85),(R (R (R Z7642 u21 21) u85 85) u89 89)⟩,⟨(R u96 Z1452 96),(R Z3154 u121 121),(R Z7026 u116 116),(R (R Z7806 u116 116) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7836 u116 116) u118 118),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u32 Z1520 32),Z3211,(R Z7054 u82 82)⟩,⟨Z268,Z1899,Z3635,(R (R (R Z7232 u21 21) u85 85) u116 116)⟩,⟨Z593,Z2166,Z5094,(R Z7462 u116 116)⟩,⟨Z993,(R u48 Z2402 48),(R Z6832 u89 89),(R (R (R (R Z7647 u21 21) u85 85) u98 98) u118 118)⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1607 96),Z3326,(R Z7105 u123 123)⟩,⟨Z336,Z1959,Z3699,(R (R Z7295 u21 21) u85 85)⟩,⟨Z650,Z2226,(R (R (R Z6451 u21 21) u85 85) u89 89),(R (R (R Z7508 u21 21) u82 82) u85 85)⟩,⟨Z1167,(R u112 Z2477 112),(R Z6867 u123 123),(R (R Z7669 u21 21) u85 85)⟩⟩,⟨⟨Z163,(R (R Z1735 u33 33) u50 50),Z3417,(R (R Z7126 u89 89) u123 123)⟩,⟨(R u65 Z443 65),Z2018,Z3816,(R (R (R Z7338 u21 21) u85 85) u118 118)⟩,⟨Z721,Z2295,(R Z6754 u98 98),(R (R Z7547 u82 82) u118 118)⟩,⟨(R u96 Z1238 96),(R (R Z2834 u115 115) u117 117),(R Z6935 u89 89),(R (R Z7703 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z207 1),Z1820,Z3496,(R (R (R Z7203 u21 21) u82 82) u85 85)⟩,⟨Z510,(R u112 Z2074 112),Z3874,(R (R (R Z7423 u21 21) u85 85) u89 89)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2343,(R (R Z6806 u21 21) u85 85),(R Z7589 u98 98)⟩,⟨(R (R Z1409 u89 89) u123 123),(R u122 (R u114 Z2989 114) 122),(R (R Z6978 u21 21) u85 85),(R Z7750 u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 Z1548 96),(R Z3262 u123 123),(R Z7066 u123 123)⟩,⟨Z293,(R (R Z1923 u97 97) u117 117),Z3642,(R (R Z7237 u21 21) u85 85)⟩,⟨Z613,(R u122 Z2181 122),Z5163,(R (R Z7474 u116 116) u118 118)⟩,⟨Z1023,(R u112 Z2431 112),(R (R Z6837 u89 89) u123 123),(R (R Z7652 u21 21) u85 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u96 Z1644 96),Z3339,(R (R Z7110 u21 21) u85 85)⟩,⟨(R Z351 u67 67),Z1988,Z3737,(R Z7312 u82 82)⟩,⟨Z659,(R Z2238 u123 123),(R (R (R Z6486 u21 21) u85 85) u123 123),(R (R Z7515 u82 82) u89 89)⟩,⟨Z1193,(R u112 Z2483 112),(R Z6887 u82 82),(R (R (R (R Z7676 u21 21) u85 85) u116 116) u123 123)⟩⟩,⟨⟨Z181,Z1783,Z3427,(R (R Z7135 u98 98) u123 123)⟩,⟨Z459,Z2022,Z3823,(R (R Z7343 u89 89) u98 98)⟩,⟨Z761,Z2318,(R (R Z6767 u21 21) u85 85),(R (R Z7556 u82 82) u116 116)⟩,⟨Z1307,Z2841,(R (R (R Z6947 u21 21) u82 82) u85 85),(R (R Z7712 u89 89) u116 116)⟩⟩,⟨⟨(R u65 Z227 65),Z1834,Z3503,(R Z7208 u82 82)⟩,⟨(R Z536 u9 9),(R (R Z2105 u9 9) u33 33),Z4769,(R (R Z7427 u21 21) u85 85)⟩,⟨(R (R Z907 u17 17) u50 50),(R u48 Z2360 48),Z6817,(R (R (R Z7634 u21 21) u85 85) u89 89)⟩,⟨(R u32 Z1420 32),(R (R Z3103 u116 116) u123 123),(R Z6984 u89 89),(R (R (R Z7761 u98 98) u118 118) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 Z1561 96),(R u112 (R u96 Z3300 96) 112),(R (R Z7084 u82 82) u89 89)⟩,⟨Z297,Z1930,Z3651,(R Z7247 u89 89)⟩,⟨Z621,Z2198,Z5294,(R Z7494 u82 82)⟩,⟨Z1095,(R u112 Z2435 112),Z6849,(R (R (R Z7658 u21 21) u85 85) u123 123)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1649 96),Z3359,(R (R Z7114 u21 21) u85 85)⟩,⟨Z377,Z1996,Z3760,(R Z7326 u116 116)⟩,⟨Z676,(R u112 Z2269 112),(R Z6635 u118 118),(R (R Z7523 u82 82) u98 98)⟩,⟨(R Z1200 u85 85),(R (R Z2651 u50 50) u51 51),(R Z6906 u89 89),(R (R (R Z7683 u21 21) u85 85) u123 123)⟩⟩,⟨⟨(R Z190 u67 67),(R (R Z1789 u33 33) u51 51),Z3443,(R Z7152 u116 116)⟩,⟨(R Z483 u9 9),(R u48 Z2044 48),Z3830,(R (R Z7360 u98 98) u123 123)⟩,⟨Z773,Z2329,(R (R Z6781 u21 21) u85 85),(R (R (R Z7568 u21 21) u85 85) u98 98)⟩,⟨Z1360,(R (R Z2892 u116 116) u118 118),(R (R Z6959 u21 21) u85 85),(R (R (R Z7718 u89 89) u116 116) u118 118)⟩⟩,⟨⟨(R Z244 u85 85),(R (R Z1868 u98 98) u116 116),Z3560,(R (R Z7215 u21 21) u85 85)⟩,⟨(R Z559 u67 67),(R Z2131 u97 97),Z4811,(R (R (R Z7432 u21 21) u85 85) u123 123)⟩,⟨(R (R Z960 u17 17) u51 51),(R u48 Z2364 48),(R (R Z6822 u21 21) u85 85),(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118)⟩,⟨(R u96 Z1445 96),Z3147,(R Z7000 u98 98),(R Z7797 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u96 Z1601 96),Z3319,(R (R Z7093 u82 82) u123 123)⟩,⟨Z310,Z1941,Z3668,(R Z7270 u123 123)⟩,⟨(R Z644 u9 9),Z2209,(R Z6213 u118 118),(R (R (R Z7504 u21 21) u82 82) u85 85)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R u112 Z2472 112),(R Z6861 u123 123),(R (R (R Z7665 u21 21) u85 85) u123 123)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1654 96),Z3380,(R Z7120 u89 89)⟩,⟨Z392,Z2010,Z3799,(R (R Z7334 u21 21) u85 85)⟩,⟨Z716,(R u112 Z2279 112),(R Z6721 u98 98),(R Z7539 u82 82)⟩,⟨(R u32 Z1219 32),(R (R Z2757 u50 50) u53 53),Z6916,(R (R (R Z7691 u89 89) u98 98) u116 116)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z1814 u67 67) u97 97) u115 115),Z3488,(R (R Z7176 u21 21) u85 85)⟩,⟨Z503,(R u112 Z2065 112),Z3862,(R (R (R Z7399 u21 21) u82 82) u85 85)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2338,(R (R Z6796 u82 82) u98 98),(R (R Z7574 u21 21) u85 85)⟩,⟨Z1377,(R u57 (R u49 Z2910 49) 57),(R (R Z6974 u21 21) u85 85),(R (R Z7735 u98 98) u116 116)⟩⟩,⟨⟨Z251,(R (R Z1892 u33 33) u53 53),Z3619,(R (R (R Z7228 u21 21) u85 85) u98 98)⟩,⟨(R Z564 u67 67),Z2136,Z5073,(R (R Z7438 u89 89) u116 116)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2385 112),(R (R (R Z6827 u21 21) u85 85) u123 123),(R (R (R Z7643 u21 21) u85 85) u98 98)⟩,⟨(R u96 Z1456 96),(R (R Z3156 u117 117) u121 121),(R (R Z7029 u118 118) u123 123),(R (R Z7818 u116 116) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7844 u118 118) u123 123),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u32 Z1523 32),Z3251,(R (R Z7056 u21 21) u85 85)⟩,⟨Z270,(R (R Z1918 u97 97) u117 117),Z3637,(R (R (R Z7233 u21 21) u85 85) u118 118)⟩,⟨Z594,(R u122 Z2168 122),Z5100,(R Z7468 u116 116)⟩,⟨Z999,(R u112 Z2428 112),(R (R Z6833 u89 89) u116 116),(R (R (R Z7648 u21 21) u85 85) u98 98)⟩⟩,⟨⟨(R u1 Z45 1),(R u96 Z1608 96),Z3327,(R (R (R Z7107 u21 21) u85 85) u89 89)⟩,⟨(R Z347 u67 67),(R (R Z1971 u98 98) u118 118),Z3703,(R Z7296 u89 89)⟩,⟨Z651,Z2228,(R (R (R Z6452 u21 21) u85 85) u89 89),(R (R (R (R Z7510 u21 21) u82 82) u85 85) u123 123)⟩,⟨Z1181,(R u112 Z2478 112),(R (R Z6872 u116 116) u123 123),(R (R (R Z7671 u21 21) u85 85) u123 123)⟩⟩,⟨⟨Z164,(R (R Z1736 u33 33) u50 50),Z3418,(R Z7127 u89 89)⟩,⟨(R u65 Z447 65),Z2019,Z3817,(R (R Z7339 u21 21) u85 85)⟩,⟨Z723,Z2312,(R Z6759 u118 118),(R Z7548 u82 82)⟩,⟨(R u96 Z1244 96),(R (R Z2836 u115 115) u117 117),(R Z6940 u116 116),(R Z7705 u89 89)⟩⟩,⟨⟨(R u1 Z212 1),Z1821,Z3498,(R (R Z7204 u82 82) u89 89)⟩,⟨Z512,Z2083,Z3875,(R (R (R Z7424 u21 21) u85 85) u98 98)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2344,(R Z6807 u89 89),(R (R Z7595 u98 98) u123 123)⟩,⟨(R (R Z1410 u89 89) u123 123),(R u122 (R Z2995 u121 121) 122),(R (R (R Z6980 u21 21) u85 85) u123 123),(R (R Z7752 u98 98) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1556 96),(R u48 (R u32 Z3280 32) 48),(R (R Z7070 u21 21) u85 85)⟩,⟨Z294,Z1924,Z3644,(R (R Z7238 u89 89) u98 98)⟩,⟨Z614,(R Z2184 u98 98),Z5176,(R Z7478 u116 116)⟩,⟨(R (R Z1037 u82 82) u116 116),(R u112 Z2432 112),(R Z6838 u89 89),(R (R Z7653 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z89 1),(R u96 Z1645 96),Z3351,(R (R Z7111 u21 21) u85 85)⟩,⟨(R Z352 u67 67),Z1989,Z3738,(R Z7313 u82 82)⟩,⟨Z666,(R Z2239 u123 123),(R (R (R Z6488 u21 21) u85 85) u123 123),(R (R (R Z7516 u82 82) u89 89) u116 116)⟩,⟨(R Z1195 u85 85),(R u112 Z2485 112),(R (R Z6889 u21 21) u85 85),(R (R (R Z7677 u21 21) u85 85) u116 116)⟩⟩,⟨⟨Z186,(R (R Z1786 u33 33) u51 51),Z3428,(R Z7143 u123 123)⟩,⟨Z472,Z2024,Z3824,(R Z7345 u89 89)⟩,⟨Z764,Z2326,(R Z6768 u89 89),(R (R (R Z7559 u82 82) u118 118) u123 123)⟩,⟨Z1315,Z2847,(R (R Z6949 u82 82) u98 98),(R (R Z7713 u89 89) u118 118)⟩⟩,⟨⟨(R u65 Z231 65),Z1851,Z3505,(R (R Z7210 u82 82) u118 118)⟩,⟨(R Z538 u9 9),Z2110,Z4801,(R (R (R Z7428 u21 21) u85 85) u116 116)⟩,⟨(R (R Z908 u17 17) u50 50),(R u48 Z2361 48),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R (R Z7635 u21 21) u85 85) u89 89)⟩,⟨(R u32 Z1425 32),Z3105,(R (R Z6986 u89 89) u116 116),(R (R Z7764 u98 98) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1570,(R u112 (R u96 Z3309 96) 112),(R Z7087 u82 82)⟩,⟨Z298,Z1931,Z3661,(R (R Z7255 u98 98) u123 123)⟩,⟨(R Z639 u9 9),Z2203,Z5455,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89)⟩,⟨Z1113,(R u112 Z2436 112),(R Z6850 u116 116),(R (R Z7660 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z99 1),(R u96 Z1650 96),Z3372,(R (R (R Z7116 u21 21) u85 85) u123 123)⟩,⟨Z380,Z2004,Z3763,(R Z7330 u123 123)⟩,⟨Z694,(R u112 Z2273 112),(R Z6717 u82 82),(R (R Z7524 u82 82) u98 98)⟩,⟨Z1201,(R (R Z2652 u50 50) u51 51),(R Z6907 u98 98),(R (R (R Z7687 u21 21) u85 85) u123 123)⟩⟩,⟨⟨(R Z191 u67 67),(R (R Z1791 u33 33) u51 51),Z3445,(R Z7156 u123 123)⟩,⟨(R Z484 u9 9),(R u48 Z2047 48),Z3841,(R Z7375 u123 123)⟩,⟨Z774,Z2332,(R Z6793 u82 82),(R (R Z7570 u21 21) u85 85)⟩,⟨Z1374,(R u57 (R u49 Z2904 49) 57),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R Z7723 u89 89) u118 118)⟩⟩,⟨⟨Z247,(R (R Z1870 u98 98) u116 116),Z3589,Z7220⟩,⟨(R Z560 u67 67),(R (R Z2133 u97 97) u121 121),Z4861,(R (R Z7434 u89 89) u98 98)⟩,⟨(R (R Z962 u17 17) u51 51),(R u112 Z2375 112),(R (R (R Z6823 u21 21) u85 85) u116 116),(R (R (R Z7639 u21 21) u85 85) u89 89)⟩,⟨(R u96 Z1450 96),(R (R Z3152 u117 117) u121 121),Z7009,(R Z7798 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u96 Z1602 96),Z3321,(R Z7094 u82 82)⟩,⟨Z318,Z1943,Z3670,(R Z7273 u118 118)⟩,⟨Z645,Z2217,(R Z6215 u118 118),(R (R (R Z7505 u21 21) u82 82) u85 85)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R u112 Z2473 112),(R Z6863 u116 116),(R (R Z7666 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1655 96),Z3384,(R Z7121 u89 89)⟩,⟨(R u65 Z434 65),Z2014,Z3800,(R (R Z7335 u21 21) u85 85)⟩,⟨Z717,(R u112 Z2281 112),(R (R Z6736 u21 21) u85 85),(R Z7542 u82 82)⟩,⟨(R u96 Z1229 96),(R (R Z2808 u51 51) u53 53),(R (R Z6920 u21 21) u85 85),(R (R (R Z7692 u89 89) u98 98) u118 118)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z1815 u67 67) u97 97) u115 115),Z3489,(R Z7183 u118 118)⟩,⟨Z506,(R u112 Z2067 112),Z3866,(R (R Z7400 u82 82) u89 89)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2339,(R Z6799 u82 82),(R (R (R Z7576 u21 21) u85 85) u123 123)⟩,⟨Z1380,(R u57 (R u49 Z2911 49) 57),(R (R Z6975 u21 21) u85 85),(R (R Z7746 u98 98) u123 123)⟩⟩,⟨⟨Z257,(R (R Z1894 u33 33) u53 53),Z3620,(R (R Z7229 u21 21) u85 85)⟩,⟨Z565,Z2145,Z5090,(R (R Z7439 u89 89) u118 118)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2386 112),(R (R Z6828 u21 21) u85 85),(R (R (R Z7644 u21 21) u85 85) u98 98)⟩,⟨Z1466,(R (R Z3157 u117 117) u121 121),(R Z7039 u82 82),(R (R Z7821 u116 116) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u32 Z1530 32),Z3252,(R Z7057 u89 89)⟩,⟨Z272,(R (R Z1920 u97 97) u117 117),Z3639,(R (R Z7234 u21 21) u85 85)⟩,⟨Z600,Z2169,Z5150,(R Z7469 u118 118)⟩,⟨Z1005,(R u112 Z2429 112),(R (R Z6834 u89 89) u118 118),(R (R (R (R Z7650 u21 21) u85 85) u98 98) u123 123)⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1642 32),Z3328,(R (R (R Z7108 u21 21) u85 85) u98 98)⟩,⟨(R Z348 u67 67),(R (R Z1976 u98 98) u118 118),Z3710,(R (R (R Z7308 u21 21) u82 82) u85 85)⟩,⟨Z653,Z2230,(R (R Z6461 u21 21) u85 85),(R (R (R Z7512 u82 82) u89 89) u98 98)⟩,⟨Z1184,(R u112 Z2480 112),(R Z6873 u116 116),(R (R (R (R Z7673 u21 21) u85 85) u116 116) u118 118)⟩⟩,⟨⟨Z165,(R (R Z1737 u33 33) u50 50),Z3420,(R Z7129 u98 98)⟩,⟨(R u65 Z450 65),Z2020,Z3820,(R (R (R Z7341 u21 21) u85 85) u123 123)⟩,⟨Z724,Z2313,(R Z6762 u123 123),(R (R Z7550 u82 82) u123 123)⟩,⟨(R u57 Z1258 57),(R Z2838 u115 115),Z6945,(R (R Z7707 u89 89) u118 118)⟩⟩,⟨⟨(R u65 Z221 65),Z1822,Z3500,(R (R Z7205 u82 82) u98 98)⟩,⟨(R Z533 u9 9),(R u57 Z2086 57),Z3878,(R (R Z7425 u21 21) u85 85)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2349 48),Z6811,(R (R Z7625 u118 118) u123 123)⟩,⟨(R (R Z1412 u89 89) u123 123),(R u57 Z3003 57),(R (R Z6981 u21 21) u85 85),(R Z7753 u98 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R u96 Z1557 96),(R u48 (R u32 Z3283 32) 48),(R Z7071 u89 89)⟩,⟨Z295,Z1925,Z3645,(R (R Z7242 u89 89) u116 116)⟩,⟨Z616,Z2189,Z5213,(R (R Z7490 u82 82) u89 89)⟩,⟨(R Z1040 u116 116),(R u112 Z2433 112),(R Z6841 u98 98),(R (R (R Z7654 u21 21) u85 85) u116 116)⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1647 96),Z3352,(R (R (R Z7112 u21 21) u85 85) u116 116)⟩,⟨Z353,Z1990,Z3756,(R Z7321 u89 89)⟩,⟨Z670,(R Z2241 u123 123),(R Z6530 u89 89),(R (R (R Z7517 u82 82) u89 89) u118 118)⟩,⟨(R Z1197 u85 85),(R u112 Z2487 112),(R Z6903 u82 82),(R (R (R Z7678 u21 21) u85 85) u118 118)⟩⟩,⟨⟨(R Z188 u67 67),(R Z1787 u33 33),Z3430,Z7145⟩,⟨Z478,Z2027,Z3825,(R (R Z7347 u89 89) u116 116)⟩,⟨Z771,Z2327,Z6772,(R (R Z7566 u82 82) u123 123)⟩,⟨Z1321,Z2865,(R Z6951 u82 82),(R (R Z7716 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1865 u98 98) u116 116),Z3506,(R Z7211 u82 82)⟩,⟨Z548,Z2122,Z4802,(R (R (R Z7429 u21 21) u85 85) u118 118)⟩,⟨Z936,(R u48 Z2362 48),(R (R (R Z6819 u21 21) u85 85) u98 98),(R (R (R Z7636 u21 21) u85 85) u89 89)⟩,⟨(R u96 Z1440 96),(R u57 Z3118 57),(R (R Z6987 u89 89) u118 118),(R (R Z7768 u98 98) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1575 32),(R u112 (R u96 Z3310 96) 112),(R Z7088 u82 82)⟩,⟨Z299,Z1934,Z3663,(R Z7256 u98 98)⟩,⟨(R Z640 u9 9),Z2204,Z5479,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98)⟩,⟨Z1114,(R u112 Z2437 112),(R Z6854 u123 123),(R (R (R Z7661 u21 21) u85 85) u116 116)⟩⟩,⟨⟨(R u1 Z100 1),(R u96 Z1651 96),Z3375,(R (R Z7118 u89 89) u98 98)⟩,⟨Z382,Z2007,Z3793,(R (R (R Z7332 u21 21) u85 85) u89 89)⟩,⟨Z702,(R u112 Z2274 112),Z6718,(R (R (R Z7529 u82 82) u98 98) u123 123)⟩,⟨(R u32 Z1203 32),Z2750,(R Z6911 u116 116),(R (R Z7689 u89 89) u98 98)⟩⟩,⟨⟨(R Z192 u67 67),(R (R Z1812 u97 97) u115 115),Z3446,(R (R Z7161 u116 116) u123 123)⟩,⟨Z486,(R u112 Z2058 112),Z3854,(R Z7378 u118 118)⟩,⟨Z775,Z2333,(R (R (R Z6794 u21 21) u82 82) u85 85),(R (R (R Z7572 u21 21) u85 85) u116 116)⟩,⟨Z1375,(R u57 (R u49 Z2907 49) 57),(R (R (R Z6972 u21 21) u85 85) u98 98),(R (R (R Z7725 u89 89) u118 118) u123 123)⟩⟩,⟨⟨Z249,Z1871,Z3613,(R Z7221 u116 116)⟩,⟨(R Z562 u67 67),(R (R Z2134 u97 97) u121 121),Z5017,(R Z7435 u89 89)⟩,⟨Z967,(R u112 Z2376 112),(R (R (R Z6824 u21 21) u85 85) u118 118),(R (R (R (R Z7641 u21 21) u85 85) u89 89) u123 123)⟩,⟨(R u96 Z1451 96),(R (R Z3153 u117 117) u121 121),(R Z7016 u116 116),(R Z7801 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u96 Z1604 96),Z3323,(R (R Z7095 u21 21) u85 85)⟩,⟨Z326,Z1948,Z3679,(R (R Z7278 u116 116) u118 118)⟩,⟨Z646,Z2219,(R (R (R Z6449 u21 21) u85 85) u89 89),(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R u112 Z2474 112),(R Z6864 u118 118),(R (R (R Z7667 u21 21) u85 85) u116 116)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1656 96),Z3385,(R (R Z7122 u89 89) u116 116)⟩,⟨(R u65 Z437 65),Z2015,Z3810,(R (R Z7336 u21 21) u85 85)⟩,⟨Z719,(R u112 Z2285 112),(R Z6750 u82 82),(R (R Z7544 u82 82) u123 123)⟩,⟨(R u96 Z1232 96),(R (R Z2809 u51 51) u53 53),(R Z6930 u123 123),(R (R (R Z7695 u89 89) u98 98) u123 123)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z1817 u67 67) u97 97) u115 115),Z3493,(R (R Z7190 u21 21) u85 85)⟩,⟨Z507,(R u112 Z2071 112),Z3868,(R Z7407 u82 82)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2340,(R (R Z6804 u82 82) u123 123),(R (R Z7577 u21 21) u85 85)⟩,⟨Z1394,(R u57 (R u49 Z2913 49) 57),(R (R (R Z6976 u21 21) u85 85) u116 116),(R (R Z7748 u98 98) u116 116)⟩⟩,⟨⟨Z262,(R (R Z1896 u33 33) u53 53),Z3632,(R (R Z7230 u21 21) u85 85)⟩,⟨Z567,(R Z2159 u58 58),Z5091,(R Z7440 u89 89)⟩,⟨Z989,(R u112 Z2387 112),(R (R Z6829 u89 89) u98 98),(R (R (R Z7645 u21 21) u85 85) u98 98)⟩,⟨(R Z1488 u21 21),Z3158,(R (R Z7041 u21 21) u85 85),(R Z7832 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14513 ok14513)
