import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s44319 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3187075) (lf 9002776810074652622884) (lf 1138823)) (node (lf 56628003282983) (lf 1116982328389730334) (lf 56628003282983) (lf 56628003282983)) (node (lf 1548449) (lf 9371756731943835041836) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 1157562559563251828) (lf 14832853205) (lf 14832853205))) (node (node (lf 918828892453707914) (lf 3522857) (lf 134153572876356) (lf 918828892453707914)) (node (lf 97318390292621) (lf 1135007172595253302) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270217) (lf 9150566947541339553850) (lf 14564270217) (lf 14564270217)) (node (lf 2007269) (lf 7231862344203410636812) (lf 2007269) (lf 2007269))) (node (node (lf 29139004497941) (lf 3539287) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 8855211853688846254096) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609439662223) (lf 1157533965281181708) (lf 122609439662223) (lf 122609439662223)) (node (lf 1657395039200706640) (lf 882783599538503694) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 85835946946058649289785356) (lf 734172510832263184) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 855787295844155546) (lf 9298113862040845713436) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 103367511432038939215052822) (lf 1157559255659610148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812229816) (lf 11408850966) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1188989886728896521) (lf 3195149) (lf 1125990074984267812) (lf 1188989886728896521)) (node (lf 26940786647049) (lf 783720904101576748) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377215173) (lf 8043708252224643252268) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376054863) (lf 9126985736) (lf 6376054863) (lf 6376054863))) (node (node (lf 96217938927759) (lf 3391803) (lf 137455329034356) (lf 96217938927759)) (node (lf 34637770743823) (lf 1135017068199903304) (lf 34637770743823) (lf 34637770743823)) (node (lf 1053955576194228362) (lf 9372062994310682837068) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16712081577) (lf 108861046964236) (lf 16712081577) (lf 16712081577))) (node (node (lf 30238650343447) (lf 3260771) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544570728470) (lf 7526974227183351070744) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14027448521) (lf 1157559254183215118) (lf 14027448521) (lf 14027448521)) (node (lf 66528305913909) (lf 7231862348601457147924) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1302559) (lf 1134996725959720976) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 6862999530218191224862) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 1157533967026012198) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140443) (lf 1126007667169984534) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 900812294652559497) (lf 3522835) (lf 909818391442309158) (lf 900812294652559497)) (node (lf 11879653541) (lf 837765199141748782) (lf 11879653541) (lf 11879653541)) (node (lf 118211393167559) (lf 9372080992216517935150) (lf 118211393167559) (lf 118211393167559)) (node (lf 9371950412022486253726) (lf 107761266884616) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 9346855575561) (lf 3293509) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010555477762724118670) (lf 963886879429279828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114897932) (lf 137449759055994) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056427) (lf 6051198666989325418510) (lf 2056427) (lf 2056427))) (node (node (lf 828750302635262088) (lf 3277173) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3825639449) (lf 9372062965723380514840) (lf 3825639449) (lf 3825639449)) (node (lf 64327403610181) (lf 1318934) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 135249863294996) (lf 2023543) (lf 2023543))) (node (node (lf 855771900802187406) (lf 1080953530968047640) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8523341883) (lf 7896125284738862252062) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978075) (lf 13153894433) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792889672121417788) (lf 9076545766473557393434) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1206988891270283277) (lf 3473695) (lf 9224254835848416624682) (lf 1206988891270283277)) (node (lf 8633913991695816810658) (lf 954862087988478004) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12101460473106039095304) (lf 9371873831031705026614) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105565) (lf 639588120148426764) (lf 2105565) (lf 2105565))) (node (node (lf 114910844559497) (lf 3342667) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879686313) (lf 1144052854756982908) (lf 11879686313) (lf 11879686313)) (node (lf 44535523139599) (lf 1157506477490077708) (lf 44535523139599) (lf 44535523139599)) (node (lf 13429788191944845393964) (lf 7231862345302922264590) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 102815008792731) (lf 3277179) (lf 102815008792731) (lf 102815008792731)) (node (lf 9150418326558640242840) (lf 6863008536317934354460) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 119311307415701) (lf 10805788698) (lf 119311307415701) (lf 119311307415701)) (node (lf 139654621749430) (lf 765702099425329174) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 1400995) (lf 1080953531236483100) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 9372026945722454507560) (lf 17114325151) (lf 17114325151)) (node (lf 16846119115) (lf 17249026170) (lf 16846119115) (lf 16846119115)) (node (lf 14093889002893308837950) (lf 9076680874462378754074) (lf 14093889002893308837950) (lf 14093889002893308837950))))) (node (node (node (node (lf 9597689991) (lf 3350935) (lf 111061680865316) (lf 9597689991)) (node (lf 1324114369164197927) (lf 783718705078321192) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 2105529) (lf 7527109346167288709164) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 9002641686692668473352) (lf 14832804045) (lf 14832804045))) (node (node (lf 43432789811215) (lf 3260715) (lf 13288439878) (lf 43432789811215)) (node (lf 103915460010125) (lf 927843788759089210) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829174317131) (lf 9372080998813587701818) (lf 58829174317131) (lf 58829174317131)) (node (lf 16443547813) (lf 9224110704167666089996) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339658901) (lf 3539291) (lf 99516339658901) (lf 99516339658901)) (node (lf 846777897163456660) (lf 7527091316375616405520) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1712209) (lf 1157506477624295438) (lf 1712209) (lf 1712209)) (node (lf 13577380161132188794928) (lf 9224480000436622770190) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 85837127663781805736230924) (lf 783715955024183312) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126003273486385306) (lf 9298140883638609985564) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16577716439) (lf 765703206922960934) (lf 16577716439) (lf 16577716439)) (node (lf 69827377979451) (lf 1125993373518610454) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 110510650499207) (lf 3326221) (lf 107763280150566) (lf 110510650499207)) (node (lf 10920724719606218145800) (lf 900814494413422636) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125358017413317) (lf 9150539918246993887276) (lf 125358017413317) (lf 125358017413317)) (node (lf 6375989279) (lf 6272586614173472079880) (lf 6375989279) (lf 6375989279))) (node (node (lf 113811198697611) (lf 3350935) (lf 1126010965705195594) (lf 113811198697611)) (node (lf 97318524477583) (lf 963882481382768716) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388921925) (lf 9372026969911710318676) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355549839528) (lf 135249326424076) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 5838725143) (lf 3244397) (lf 5838725143) (lf 5838725143)) (node (lf 104465954168998) (lf 8043492068447412797464) (lf 104465954168998) (lf 104465954168998)) (node (lf 16174948557) (lf 9932382228) (lf 16174948557) (lf 16174948557)) (node (lf 13724936101522781667380) (lf 9002749779680795328532) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 34636696870927) (lf 756694357796782104) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091067) (lf 8043600158137004769310) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 1157562554328760358) (lf 16711885015) (lf 16711885015)) (node (lf 140204578660539) (lf 111057922768918) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 13624254603) (lf 3473689) (lf 9224471006431507546150) (lf 13624254603)) (node (lf 11879653513) (lf 954858789453594670) (lf 11879653513) (lf 11879653513)) (node (lf 117661570236615) (lf 7822338320538517733428) (lf 117661570236615) (lf 117661570236615)) (node (lf 761945) (lf 134149546344456) (lf 761945) (lf 761945))) (node (node (lf 44531361882121) (lf 3227975) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288719377) (lf 981902377450422358) (lf 3288719377) (lf 3288719377)) (node (lf 112713566560397) (lf 141296371154952) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250155) (lf 882783596853772302) (lf 16846250155) (lf 16846250155))) (node (node (lf 7969822190145161560200) (lf 3252619) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8120639513) (lf 6862900449926877265948) (lf 8120639513) (lf 8120639513)) (node (lf 12544308438262711230484) (lf 141300800765974) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 66528440148023) (lf 9002893894868871446548) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 999903581619609742) (lf 734173611149213724) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4228243487) (lf 8043744273325080887326) (lf 4228243487) (lf 4228243487)) (node (lf 12765570287955624935450) (lf 13288611910) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 139105067049149) (lf 7305676349792728727578) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 95117487743115) (lf 3195173) (lf 9224263843047671382058) (lf 95117487743115)) (node (lf 1417261) (lf 1116991674574110772) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 9298140897932261146678) (lf 13490512069) (lf 13490512069)) (node (lf 1777825) (lf 81373255860236) (lf 1777825) (lf 1777825))) (node (node (lf 7674638256168252850312) (lf 3539277) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16174686377) (lf 8043483056850111528976) (lf 16174686377) (lf 16174686377)) (node (lf 52232104534031) (lf 1157509776025010188) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114734799) (lf 93468018163726) (lf 17114734799) (lf 17114734799))) (node (node (lf 120409073901723) (lf 3441021) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 7600896313666168111132) (lf 34638576050203) (lf 34638576050203)) (node (lf 134705007206549) (lf 891797397272313882) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528440393785) (lf 909817289648668694) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 160532187643941) (lf 756694358199435294) (lf 160532187643941) (lf 160532187643941)) (node (lf 1056831) (lf 7600842279266732589100) (lf 1056831) (lf 1056831)) (node (lf 9224371956933029609626) (lf 1098986072023400516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114816703) (lf 1125984577426128922) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 13355835527) (lf 3514795) (lf 137449960325156) (lf 13355835527)) (node (lf 819750800968704162) (lf 900812295390167080) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 9445588753034933305504) (lf 8043681230626878980140) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 6124958618387998687240) (lf 14832738461) (lf 14832738461))) (node (node (lf 1216014782356914191) (lf 3506477) (lf 13556875338) (lf 1216014782356914191)) (node (lf 846773498580123788) (lf 1080966176089964602) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120410416455883) (lf 9298113888429124780108) (lf 120410416455883) (lf 120410416455883)) (node (lf 6912794663) (lf 93467883945996) (lf 6912794663) (lf 6912794663))) (node (node (lf 98966516727957) (lf 3440993) (lf 98966516727957) (lf 98966516727957)) (node (lf 1098981675319459988) (lf 8043618164838932889616) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5436465169) (lf 1157516373229092878) (lf 5436465169) (lf 5436465169)) (node (lf 7986913395) (lf 6051225691885624573972) (lf 7986913395) (lf 7986913395))) (node (node (lf 103914386186381) (lf 900809545336029200) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094124077) (lf 6420241643651337650206) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 17248337958) (lf 5973401685) (lf 5973401685)) (node (lf 69827243696219) (lf 884758) (lf 69827243696219) (lf 69827243696219)))) (node (node (node (lf 92919001391241) (lf 3326223) (lf 134151559610406) (lf 92919001391241)) (node (lf 92919941079177) (lf 963864889196724268) (lf 92919941079177) (lf 92919941079177)) (node (lf 47834058006599) (lf 9150666019036560490540) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587355) (lf 90169080578056) (lf 17114587355) (lf 17114587355))) (node (node (lf 113811198828687) (lf 3473729) (lf 113811198828687) (lf 113811198828687)) (node (lf 96218744414351) (lf 1135019267223158860) (lf 96218744414351) (lf 96218744414351)) (node (lf 42336231399437) (lf 9372081014206750490710) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664285675688) (lf 9076680866765797359628) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 13745439023113) (lf 3375473) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974287311014) (lf 7527055291976643887128) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16174948497) (lf 1157533965818052628) (lf 16174948497) (lf 16174948497)) (node (lf 139104664461525) (lf 747678909252026388) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 52231030431767) (lf 819744752580083736) (lf 52231030431767) (lf 52231030431767)) (node (lf 12684992669) (lf 7896044219945569435678) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 1157532867782803498) (lf 14564368537) (lf 14564368537)) (node (lf 1144052309766652090) (lf 90170288537626) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 11476885643) (lf 3391773) (lf 111062083518506) (lf 11476885643)) (node (lf 32438747504683) (lf 1116988376039227438) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646665) (lf 9372080995515052818484) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 9002893888271801679880) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 82209907429036952849072140) (lf 3424585) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7583703085) (lf 1144031964036055126) (lf 7583703085) (lf 7583703085)) (node (lf 990906280989769924) (lf 882794046778015752) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 59930564993069) (lf 84671925010446) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 50029859676187) (lf 3424633) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639129) (lf 9371657643955939688476) (lf 12416639129) (lf 12416639129)) (node (lf 14564368533) (lf 141303619682326) (lf 14564368533) (lf 14564368533)) (node (lf 113039213253971786519461942) (lf 9076897043945958047764) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 270361) (lf 810737553593761820) (lf 270361) (lf 270361)) (node (lf 12819325103) (lf 9371927861033094037534) (lf 12819325103) (lf 12819325103)) (node (lf 16846135515) (lf 17248632906) (lf 16846135515) (lf 16846135515)) (node (lf 9445872513900345000124) (lf 108861986488346) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 112711552835723) (lf 3326245) (lf 1107978974741233706) (lf 112711552835723)) (node (lf 59926403964965) (lf 900819991971561526) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564270279) (lf 8043681238323460374586) (lf 14564270279) (lf 14564270279)) (node (lf 876647) (lf 9395421196) (lf 876647) (lf 876647))) (node (node (lf 221207) (lf 3457359) (lf 221207) (lf 221207)) (node (lf 64325524299813) (lf 7526983229984559317008) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448519) (lf 1157516373094875148) (lf 14027448519) (lf 14027448519)) (node (lf 17114685615) (lf 107761669537806) (lf 17114685615) (lf 17114685615))) (node (node (lf 981886983818403978) (lf 3359103) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 11585104751533025091610) (lf 9150422815860589019164) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65426915254343) (lf 1157562553523453978) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872528070710125068344) (lf 765703198936973334) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 125906229469349) (lf 819744752982736926) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788214909369626001440) (lf 7527082324569524437036) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 1157560357452955718) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 91270471270436) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 22541666230281) (lf 3211529) (lf 9224254832549881741348) (lf 22541666230281)) (node (lf 1384489) (lf 981877088682983464) (lf 1384489) (lf 1384489)) (node (lf 178125984563269) (lf 8855355984270085161004) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087639) (lf 81372987424776) (lf 6376087639) (lf 6376087639))) (node (node (lf 113809185431691) (lf 3359031) (lf 16375513196) (lf 113809185431691)) (node (lf 26941189349415) (lf 954873083104755784) (lf 26941189349415) (lf 26941189349415)) (node (lf 129206375243915) (lf 9298140910026889052236) (lf 129206375243915) (lf 129206375243915)) (node (lf 16711983305) (lf 765688909715030028) (lf 16711983305) (lf 16711983305))) (node (node (lf 116560313417877) (lf 3539297) (lf 116560313417877) (lf 116560313417877)) (node (lf 65424767508519) (lf 9371864802941729341456) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965257) (lf 9530515470) (lf 7583965257) (lf 7583965257)) (node (lf 68727329415253) (lf 693635713723482132) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8117288054694580748428) (lf 963859940119330832) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094074909) (lf 7600833264370896437278) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 1157532867514368038) (lf 5973385289) (lf 5973385289)) (node (lf 114248139091603013227069530) (lf 891820483057057814) (lf 114248139091603013227069530) (lf 114248139091603013227069530)))) (node (node (node (lf 756688309946753158) (lf 3457297) (lf 882796793678037030) (lf 756688309946753158)) (node (lf 101716168335497) (lf 1135001675037114412) (lf 101716168335497) (lf 101716168335497)) (node (lf 1468220762757857351) (lf 8043618181331607306286) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 7305676339897124077576) (lf 14967038111) (lf 14967038111))) (node (node (lf 7600842271574581174410) (lf 3178821) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 105015105872015) (lf 1080977171206242382) (lf 105015105872015) (lf 105015105872015)) (node (lf 59929625468997) (lf 9372081028500401651824) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742763) (lf 909804097791148044) (lf 7315742763) (lf 7315742763))) (node (node (lf 84628054252200188107210760) (lf 3482023) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825655849) (lf 7822338305145354944536) (lf 3825655849) (lf 3825655849)) (node (lf 1753300) (lf 141298250317846) (lf 1753300) (lf 1753300)) (node (lf 1135043461982748852) (lf 108861583835156) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 86441664369572614550765582) (lf 927831143637172248) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 9297996769550045495326) (lf 1564735) (lf 1564735)) (node (lf 9150562459341049888920) (lf 141298653560874) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 68727732019293) (lf 6272640667264605274138) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 24740957921293) (lf 3522845) (lf 137450362978346) (lf 24740957921293)) (node (lf 102816082665643) (lf 837768497676632116) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166964745) (lf 8855355989767643299894) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105567) (lf 1125974681821478920) (lf 2105567) (lf 2105567))) (node (node (lf 114908697059469) (lf 3162443) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702701) (lf 1135039058432458864) (lf 11879702701) (lf 11879702701)) (node (lf 990904631520952460) (lf 1157559253780561928) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792233005) (lf 9076491716680959082510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3959676955) (lf 3539321) (lf 3959676955) (lf 3959676955)) (node (lf 16711622837) (lf 9371720694350722990108) (lf 16711622837) (lf 16711622837)) (node (lf 16443416773) (lf 1157515274522755098) (lf 16443416773) (lf 16443416773)) (node (lf 140204444672183) (lf 10334978070) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1319065) (lf 918823944650850332) (lf 1319065) (lf 1319065)) (node (lf 12819292319) (lf 8855211866882985787432) (lf 12819292319) (lf 12819292319)) (node (lf 14967070923) (lf 17248977012) (lf 14967070923) (lf 14967070923)) (node (lf 69827243728991) (lf 135250265948186) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 112711552966797) (lf 3326247) (lf 9224480015829785559082) (lf 112711552966797)) (node (lf 59926403915789) (lf 963870386754863158) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270277) (lf 8043708259921224646714) (lf 14564270277) (lf 14564270277)) (node (lf 1925349) (lf 9002704739286475030540) (lf 1925349) (lf 1925349))) (node (node (lf 5704458261) (lf 3490133) (lf 5704458261) (lf 5704458261)) (node (lf 93091568025198314593222676) (lf 7379472327789397770256) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 113813078204559) (lf 9396297740) (lf 113813078204559) (lf 113813078204559)) (node (lf 131957100495022) (lf 134149948997646) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 33537051025429) (lf 3473791) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911211163) (lf 9298077833243826683932) (lf 105015911211163) (lf 105015911211163)) (node (lf 65426780905495) (lf 1157532867380150308) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712114393) (lf 909818389160312854) (lf 16712114393) (lf 16712114393))) (node (node (lf 1026919682362613922) (lf 927831144039825438) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1564833) (lf 8043591158634331406380) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 134151224066156) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 7231889378995314442276) (lf 2105599) (lf 2105599)))))) (node (node (node (node (node (lf 1335431) (lf 3219847) (lf 9224137738959569895460) (lf 1335431)) (node (lf 1324087980348211239) (lf 1134996726899245086) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105533) (lf 7527091331768779194412) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 5460866824533992112136) (lf 14832853197) (lf 14832853197))) (node (node (lf 918828892453732493) (lf 3162411) (lf 135253084520516) (lf 918828892453732493)) (node (lf 103915460059301) (lf 1144014371850010678) (lf 103915460059301) (lf 103915460059301)) (node (lf 7969930299079227113608) (lf 9298140900131284402234) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876165) (lf 7305649320498383061004) (lf 1876165) (lf 1876165))) (node (node (lf 46731190542357) (lf 3359067) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460773) (lf 9150359758868735950864) (lf 134702859460773) (lf 134702859460773)) (node (lf 13893165199) (lf 141296640294924) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200706608) (lf 7453376396575170412558) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 85837127537679366701088780) (lf 734173610343907344) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1126004373065261226) (lf 8043744272225569259548) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564384967) (lf 1157560355171254308) (lf 14564384967) (lf 14564384967)) (node (lf 2056315) (lf 882798990016725014) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1188989886728962057) (lf 3244301) (lf 93469628776486) (lf 1188989886728962057)) (node (lf 31338833158153) (lf 810742501865848876) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377247941) (lf 8855364991469339918380) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604055) (lf 882780298318888968) (lf 8523604055) (lf 8523604055))) (node (node (lf 113810124972175) (lf 3473723) (lf 137455463252086) (lf 113810124972175)) (node (lf 11142112670088899641358) (lf 1144024267454660680) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1053962173263995018) (lf 9372081008709192351820) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16174882985) (lf 111060070252556) (lf 16174882985) (lf 16174882985))) (node (node (lf 47830836387863) (lf 3309923) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503480342) (lf 8043483061248158040088) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16174948559) (lf 693635715132768276) (lf 16174948559) (lf 16174948559)) (node (lf 68727329169461) (lf 7305649324896429572116) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 17044242358287) (lf 1144003925214478352) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107381) (lf 8043591150937750011934) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 141298385125414) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140411) (lf 108858899480598) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 9597722763) (lf 3375385) (lf 1107976775717978150) (lf 9597722763)) (node (lf 101716168319113) (lf 900815593925050414) (lf 101716168319113) (lf 101716168319113)) (node (lf 113812943986823) (lf 9371765743541136310324) (lf 113812943986823) (lf 113812943986823)) (node (lf 778333) (lf 108860778528776) (lf 778333) (lf 778333))) (node (node (lf 26939175854093) (lf 3342661) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450033) (lf 1117009266760155220) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 1157502079175065608) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925323) (lf 81373390077966) (lf 1925323) (lf 1925323))) (node (node (lf 972865490711117960) (lf 3309941) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8120639541) (lf 9372080980121890029592) (lf 8120639541) (lf 8120639541)) (node (lf 64327672045637) (lf 1056790) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827109511271) (lf 137448886583316) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 999887088878043278) (lf 1116982327987077144) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 4228309039) (lf 9298077834343338311710) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195851) (lf 13154656324) (lf 67626341195851) (lf 67626341195851)) (node (lf 114852675792886373586534460) (lf 9224119719063502241818) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1207006483456327693) (lf 3490079) (lf 7453376411968333201450) (lf 1207006483456327693)) (node (lf 8633859947400709554314) (lf 963869287243235380) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101460473106039078920) (lf 9371900852629469298742) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1810593) (lf 5682263784414951669772) (lf 1810593) (lf 1810593))) (node (node (lf 6493974569610265067656) (lf 3391821) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879686289) (lf 7526956208386795044880) (lf 11879686289) (lf 11879686289)) (node (lf 44535523106831) (lf 76974471168012) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114734827) (lf 738668411462385678) (lf 17114734827) (lf 17114734827))) (node (node (lf 120407194837147) (lf 3375485) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 8043600157037493141532) (lf 1531963) (lf 1531963)) (node (lf 134704738771093) (lf 10335821850) (lf 134704738771093) (lf 134704738771093)) (node (lf 136356019486902) (lf 11006148630) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1351717) (lf 1116982328255512604) (lf 1351717) (lf 1351717)) (node (lf 9371806279240076607646) (lf 9372080988917983051816) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14698504347) (lf 891820489163980868) (lf 14698504347) (lf 14698504347)) (node (lf 17114816759) (lf 9224254827052323602458) (lf 17114816759) (lf 17114816759))))) (node (node (node (node (lf 11208302727) (lf 3416479) (lf 11006738468) (lf 11208302727)) (node (lf 100617059377319) (lf 810740302842593320) (lf 100617059377319) (lf 100617059377319)) (node (lf 1450145) (lf 8043618180232095678508) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 639585915353808904) (lf 16980353237) (lf 16980353237))) (node (node (lf 43433863553039) (lf 3309867) (lf 134153707094086) (lf 43433863553039)) (node (lf 6936768500368374268044) (lf 954865386523361338) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1486246156383649867) (lf 9371864833728054919240) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15369543845) (lf 91268860657676) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525703317) (lf 3318163) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098981675520925860) (lf 9297978747454954586128) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5436465229) (lf 141296773808142) (lf 5436465229) (lf 5436465229)) (node (lf 1974481) (lf 747678904554274836) (lf 1974481) (lf 1974481))) (node (node (lf 86322065875085) (lf 810737552788455440) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998013082) (lf 9371927859933582409756) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16577650887) (lf 1157518573862993958) (lf 16577650887) (lf 16577650887)) (node (lf 68727732068443) (lf 13153894422) (lf 68727732068443) (lf 68727732068443)))) (node (node (node (lf 92919001325703) (lf 3211535) (lf 108862791794726) (lf 92919001325703)) (node (lf 10920724719606218129416) (lf 918828892922937388) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 125358554284229) (lf 9298113870836938735660) (lf 125358554284229) (lf 125358554284229)) (node (lf 8523603999) (lf 84671522357256) (lf 8523603999) (lf 8523603999))) (node (node (lf 96217938911367) (lf 3375425) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702695) (lf 981896879892283468) (lf 11879702695) (lf 11879702695)) (node (lf 59928820162635) (lf 9372081013107238862932) (lf 59928820162635) (lf 59928820162635)) (node (lf 131956697792680) (lf 137448349712396) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 5838921751) (lf 3309933) (lf 5838921751) (lf 5838921751)) (node (lf 1107989974287311014) (lf 6641602569237720039448) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14027432081) (lf 10805739540) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 91269397528596) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 52228882915343) (lf 774708756306296856) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685058221) (lf 9297978755151535980574) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 11408850977) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663447770) (lf 1107996566926999574) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 10403045515) (lf 3490073) (lf 9224480013630762303526) (lf 10403045515)) (node (lf 12416524425) (lf 963865988708352046) (lf 12416524425) (lf 12416524425)) (node (lf 113263121064070) (lf 9298077846437966217268) (lf 113263121064070) (lf 113263121064070)) (node (lf 761937) (lf 135249057988616) (lf 761937) (lf 761937))) (node (node (lf 44533509398537) (lf 3293511) (lf 44533509398537) (lf 44533509398537)) (node (lf 7583703087) (lf 1080981569252753494) (lf 7583703087) (lf 7583703087)) (node (lf 121509793849485) (lf 1157516372826439688) (lf 121509793849485) (lf 121509793849485)) (node (lf 15772246187) (lf 78072573509646) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269787) (lf 3277175) (lf 1269787) (lf 1269787)) (node (lf 94300641405253634983526424) (lf 7526983236581629083676) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 102762974726248130400518164) (lf 10805411862) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 65428660084791) (lf 9076680871163843870740) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1318945) (lf 756694358065217564) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 8855419026968287068190) (lf 8523341871) (lf 8523341871)) (node (lf 12765696389844770185242) (lf 13556596769) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 139104664395965) (lf 765696606296424474) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 112709673787531) (lf 3227941) (lf 909820590465564714) (lf 112709673787531)) (node (lf 26941055131685) (lf 1135006073083625524) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 9372026953419035902006) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105553) (lf 7453151215494289850380) (lf 2105553) (lf 2105553))) (node (node (lf 7674638256168252833928) (lf 3359055) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686353) (lf 9371648630159615164432) (lf 16174686353) (lf 16174686353)) (node (lf 12322848423588720623630) (lf 738678858970333196) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114734767) (lf 7305676343195658960910) (lf 17114734767) (lf 17114734767))) (node (node (lf 837756402579759242) (lf 3473789) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 67624193450027) (lf 7896044218846057807900) (lf 67624193450027) (lf 67624193450027)) (node (lf 134704470204565) (lf 1157536165243994138) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259515480) (lf 90167201529878) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 160532187676709) (lf 774708756708950046) (lf 160532187676709) (lf 160532187676709)) (node (lf 499761) (lf 6715425585324827770924) (lf 499761) (lf 499761)) (node (lf 1810525) (lf 1157559257807093828) (lf 1810525) (lf 1810525)) (node (lf 17114783935) (lf 9224470999834437779482) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 13356032135) (lf 3547567) (lf 7305793448880598712356) (lf 13356032135)) (node (lf 783718705347707014) (lf 918826693899681832) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1613893) (lf 8855337969871575646252) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 78074452492296) (lf 16980353181) (lf 16980353181))) (node (node (lf 1216014783430656015) (lf 3359023) (lf 134153975529546) (lf 1216014783430656015)) (node (lf 846771849111306380) (lf 1116994973108994106) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 113813212455051) (lf 9371900864724097204300) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712081637) (lf 7231889365801174908940) (lf 16712081637) (lf 16712081637))) (node (node (lf 116558702772373) (lf 3473761) (lf 116558702772373) (lf 116558702772373)) (node (lf 9002857885867424645268) (lf 9150485859658302554128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436448841) (lf 1157518572252381198) (lf 5436448841) (lf 5436448841)) (node (lf 8255348851) (lf 6125012668180596998164) (lf 8255348851) (lf 8255348851))) (node (node (lf 121506572230797) (lf 918823943845543952) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124061) (lf 6641602572536254922782) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 882796790993436705) (lf 5973401673) (lf 5973401673)) (node (lf 69827243696187) (lf 16375513110) (lf 69827243696187) (lf 69827243696187)))) (node (node (node (lf 110511187435657) (lf 3375377) (lf 135251071254566) (lf 110511187435657)) (node (lf 11342766245) (lf 981879287706239020) (lf 11342766245) (lf 11342766245)) (node (lf 56630151028807) (lf 9372026947921477763116) (lf 56630151028807) (lf 56630151028807)) (node (lf 14967070879) (lf 91268592222216) (lf 14967070879) (lf 14967070879))) (node (node (lf 6420178585566483398790) (lf 3506497) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11745452199) (lf 1144026466477916236) (lf 11745452199) (lf 11745452199)) (node (lf 59929625469003) (lf 9372026973210245202010) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925227) (lf 9224254819355742208012) (lf 1925227) (lf 1925227))) (node (node (lf 48932092846101) (lf 3408241) (lf 48932092846101) (lf 48932092846101)) (node (lf 135252682399910) (lf 7527091320773662916632) (lf 135252682399910) (lf 135252682399910)) (node (lf 8855378520966094717072) (lf 141297177165844) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664461493) (lf 93468420816916) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86440483642843358226989070) (lf 837759151089598488) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16980091053) (lf 8043618172535514284062) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 891806193365336106) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 7305649328194964455450) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13624369291) (lf 3440925) (lf 11409391658) (lf 13624369291)) (node (lf 1342130966160048171) (lf 1135002774548742190) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 44535120453701) (lf 8043618185729653817398) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827037) (lf 7453376393276635529224) (lf 1827037) (lf 1827037))) (node (node (lf 82209907429036952849072136) (lf 3457353) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3288670225) (lf 1080983768276009050) (lf 3288670225) (lf 3288670225)) (node (lf 8117504253868195217548) (lf 1157532865501102088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 7231817309306648477710) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3959660571) (lf 3449251) (lf 3959660571) (lf 3959660571)) (node (lf 16711622839) (lf 6641602571436743295004) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 141303753916438) (lf 14832804037) (lf 14832804037)) (node (lf 113038991888536552793096246) (lf 9224470996535902896148) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 270353) (lf 819744752848519196) (lf 270353) (lf 270353)) (node (lf 12819325087) (lf 9372026940224896368670) (lf 12819325087) (lf 12819325087)) (node (lf 14832853147) (lf 2105452) (lf 14832853147) (lf 14832853147)) (node (lf 1153060609606779068) (lf 111061009776666) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 95118293082253) (lf 3162407) (lf 1125993373519151146) (lf 95118293082253)) (node (lf 59926403964941) (lf 918834390481076278) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490512009) (lf 8043699252721969889338) (lf 13490512009) (lf 13490512009)) (node (lf 942183) (lf 6272586616372495335436) (lf 942183) (lf 942183))) (node (node (lf 150634838016020) (lf 3539279) (lf 150634838016020) (lf 150634838016020)) (node (lf 64324987297813) (lf 8043492064049366286352) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858267791) (lf 1157518572118163468) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114456239) (lf 108861181181966) (lf 17114456239) (lf 17114456239))) (node (node (lf 981886983952621706) (lf 3383707) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103916399583387) (lf 9297996768450533867548) (lf 103916399583387) (lf 103916399583387)) (node (lf 48934106488855) (lf 1157516374705487908) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130805) (lf 11140382742) (lf 16712130805) (lf 16712130805))) (node (node (lf 125906229502117) (lf 837759151492251678) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564861) (lf 7600869300864496861228) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 1157562556476244038) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 747687705345048612) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 40133852274697) (lf 3293449) (lf 7453376408669798318116) (lf 40133852274697)) (node (lf 26940786663461) (lf 1080956280485314600) (lf 26940786663461) (lf 26940786663461)) (node (lf 178126521434181) (lf 9150503889449974857772) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087631) (lf 7231790284410349322248) (lf 6376087631) (lf 6376087631))) (node (node (lf 87420906365063) (lf 3277113) (lf 16509747308) (lf 87420906365063)) (node (lf 26941189349391) (lf 963880282359513160) (lf 26941189349391) (lf 26941189349391)) (node (lf 120410416439435) (lf 9298239989218691383372) (lf 120410416439435) (lf 120410416439435)) (node (lf 16711983273) (lf 9002776796880513089548) (lf 16711983273) (lf 16711983273))) (node (node (lf 2080579607) (lf 3162467) (lf 2080579607) (lf 2080579607)) (node (lf 34638307581975) (lf 9372026932528314974224) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436416017) (lf 1157533965415399438) (lf 5436416017) (lf 5436416017)) (node (lf 68727329415221) (lf 9224065672569438814228) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 8117414157133615939732) (lf 981874338628845584) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107765) (lf 8043555122140730982430) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 891803990382395425) (lf 8120901717) (lf 8120901717)) (node (lf 114248139091603013227069498) (lf 107759387836438) (lf 114248139091603013227069498) (lf 114248139091603013227069498)))) (node (node (node (lf 900803498022609030) (lf 3490065) (lf 9002893904764476096550) (lf 900803498022609030)) (node (lf 12416524455) (lf 1144008874291871788) (lf 12416524455) (lf 12416524455)) (node (lf 1468229558850879559) (lf 9150485876150976970798) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 17114587343) (lf 7453250292487068925960) (lf 17114587343) (lf 17114587343))) (node (node (lf 7600842271574581174406) (lf 3195205) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12819226791) (lf 1117005968225271886) (lf 12819226791) (lf 12819226791)) (node (lf 59928551661581) (lf 9372081032898448162936) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255266891) (lf 1098955282677858316) (lf 8255266891) (lf 8255266891))) (node (node (lf 84628054252200188107194376) (lf 3506545) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3825655833) (lf 9298077831044803428376) (lf 3825655833) (lf 3825655833)) (node (lf 1786068) (lf 141298384551958) (lf 1786068) (lf 1786068)) (node (lf 1135043461982617780) (lf 111060607123476) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 105014032031887) (lf 954852741401444376) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341815) (lf 9371783745845017919518) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 1157559256062263338) (lf 1794139) (lf 1794139)) (node (lf 68727732019261) (lf 91269800181786) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 42333143965709) (lf 3359007) (lf 7453367404769078444074) (lf 42333143965709)) (node (lf 96218878664843) (lf 900818892459933748) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535120437257) (lf 9298077847537477845046) (lf 44535120437257) (lf 44535120437257)) (node (lf 1826977) (lf 6051171644292049518604) (lf 1826977) (lf 1826977))) (node (node (lf 114908697059465) (lf 3195211) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879702697) (lf 1144046257687216240) (lf 11879702697) (lf 11879702697)) (node (lf 990906280989720716) (lf 1157560353292206088) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13429788193594314408012) (lf 9224065669270903930894) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 6107160603) (lf 3187075) (lf 6107160603) (lf 6107160603)) (node (lf 12416524441) (lf 6715398554930970476572) (lf 12416524441) (lf 12416524441)) (node (lf 14295802005) (lf 1157516374034399258) (lf 14295802005) (lf 14295802005)) (node (lf 136905775308983) (lf 882790193923571734) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319057) (lf 954852741669879836) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 9371765736944066543656) (lf 17114325175) (lf 17114325175)) (node (lf 16846151899) (lf 17248993398) (lf 16846151899) (lf 16846151899)) (node (lf 14093889002893577470014) (lf 137449289236506) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 774704907479523466) (lf 3424553) (lf 108864805060676) (lf 774704907479523466)) (node (lf 59927477723149) (lf 981884785264377910) (lf 59927477723149) (lf 59927477723149)) (node (lf 119310502109321) (lf 8043735281518988918842) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876131) (lf 9224065668171392303116) (lf 1876131) (lf 1876131))) (node (node (lf 3557007381) (lf 3539285) (lf 3557007381) (lf 3557007381)) (node (lf 101716973625493) (lf 7527046280379342618640) (lf 101716973625493) (lf 101716973625493)) (node (lf 14966972619) (lf 882794047046451212) (lf 14966972619) (lf 14966972619)) (node (lf 139654084542638) (lf 135249460641806) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 51129237069845) (lf 3506559) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001528610987) (lf 9371864809538799108124) (lf 138001528610987) (lf 138001528610987)) (node (lf 12618104422856315822150) (lf 1157533966891794468) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 16712114361) (lf 91266713174038) (lf 16712114361) (lf 16712114361))) (node (node (lf 1026919682631049378) (lf 954852741804097566) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 2105535) (lf 8855247897879028072492) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 141303619682412) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 7305676355290286866468) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 1335435) (lf 3252619) (lf 107763145932836) (lf 1335435)) (node (lf 1324114368627277863) (lf 1144003926154002462) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 1515697) (lf 9371765739143089799212) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 76974940848136) (lf 16980353243) (lf 16980353243))) (node (node (lf 1171471) (lf 3195179) (lf 137452107808836) (lf 1171471)) (node (lf 95119232770189) (lf 900822190994817082) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 9371927876426256826426) (lf 1663051) (lf 1663051)) (node (lf 1876133) (lf 7453223273088327909388) (lf 1876133) (lf 1876133))) (node (node (lf 46732801155093) (lf 3391835) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460757) (lf 9371720687753653223440) (lf 134702859460757) (lf 134702859460757)) (node (lf 14966972559) (lf 1157559254048997388) (lf 14966972559) (lf 14966972559)) (node (lf 13577380161132188794928) (lf 9076689875064563744782) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 85837127663781805736280084) (lf 756694357259911184) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1126004373065261210) (lf 8855419025868775440412) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16577667287) (lf 1125990077601628196) (lf 16577667287) (lf 16577667287)) (node (lf 69827377979507) (lf 909820588183601174) (lf 69827377979507) (lf 69827377979507)))) (node (node (node (lf 84122371432583) (lf 3260685) (lf 7453250308979743342630) (lf 84122371432583)) (node (lf 10920724719606218145828) (lf 819749701120606252) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1026937276964864197) (lf 9298086849239174463532) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6376054815) (lf 891787497707847688) (lf 6376054815) (lf 6376054815))) (node (node (lf 113811198713999) (lf 3506491) (lf 1126007667170312260) (lf 113811198713999)) (node (lf 97318524510375) (lf 927853684363739212) (lf 97318524510375) (lf 97318524510375)) (node (lf 1053962173398212746) (lf 9372026966613175435342) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16711753897) (lf 9396125708) (lf 16711753897) (lf 16711753897))) (node (node (lf 47832447000599) (lf 3342691) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 6862900447727854010392) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027448465) (lf 747686058761961492) (lf 14027448465) (lf 14027448465)) (node (lf 13724936103172250681396) (lf 7453223277486374420500) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 34636696870935) (lf 734172511369134104) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107373) (lf 6863008537417445982238) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 1157559255793827878) (lf 14564384981) (lf 14564384981)) (node (lf 139105067163867) (lf 1107994367903711254) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 10403029131) (lf 3408153) (lf 1125991174495895590) (lf 10403029131)) (node (lf 12416524453) (lf 918829992434565166) (lf 12416524453) (lf 12416524453)) (node (lf 118210990497927) (lf 8043618184630142189620) (lf 118210990497927) (lf 118210990497927)) (node (lf 778321) (lf 111059801817096) (lf 778321) (lf 778321))) (node (node (lf 44531361898509) (lf 3162439) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288719405) (lf 1135023665269669972) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082829) (lf 1157503178686709768) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925291) (lf 693632409685639182) (lf 1925291) (lf 1925291))) (node (node (lf 972878685320454292) (lf 3342709) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 3825541145) (lf 6346391615862070296604) (lf 3825541145) (lf 3825541145)) (node (lf 64327135043605) (lf 2105366) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511255) (lf 7305793440084505690132) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 999903581619609754) (lf 1134996726496591896) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4228309023) (lf 9371864810638310735902) (lf 4228309023) (lf 4228309023)) (node (lf 67626341195803) (lf 13154394180) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067245789) (lf 93468823470106) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1207006484530069517) (lf 3522847) (lf 891806191956049962) (lf 1207006484530069517)) (node (lf 8633913990596238000266) (lf 981883685752750132) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455614661) (lf 9298122883533751631926) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777873) (lf 6051198665889813790732) (lf 1777873) (lf 1777873))) (node (node (lf 7674566190327676371080) (lf 3457357) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16174686381) (lf 5829873768000938803216) (lf 16174686381) (lf 16174686381)) (node (lf 52232104534087) (lf 141296639590412) (lf 52232104534087) (lf 52232104534087)) (node (lf 16175161551) (lf 91268994875406) (lf 16175161551) (lf 16175161551))) (node (node (lf 102814874558603) (lf 3391869) (lf 102814874558603) (lf 102814874558603)) (node (lf 67624059232299) (lf 9371765730346996776988) (lf 67624059232299) (lf 67624059232299)) (node (lf 134705007206597) (lf 17248239642) (lf 134705007206597) (lf 134705007206597)) (node (lf 139654554370230) (lf 882795691481792534) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 29140078370853) (lf 1134996726765027356) (lf 29140078370853) (lf 29140078370853)) (node (lf 516157) (lf 6641611587432091074604) (lf 516157) (lf 516157)) (node (lf 16846119067) (lf 1157533969039278148) (lf 16846119067) (lf 16846119067)) (node (lf 140204578889951) (lf 9002902905366661087258) (lf 140204578889951) (lf 140204578889951))))) (node (node (node (node (lf 13355786375) (lf 3449251) (lf 134151425392676) (lf 13355786375)) (node (lf 96218610196615) (lf 819747502097350696) (lf 96218610196615) (lf 96218610196615)) (node (lf 2105521) (lf 8855274919476792344620) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 5682236760618164142088) (lf 14832803997) (lf 14832803997))) (node (node (lf 43433863667727) (lf 3326251) (lf 135253218738246) (lf 43433863667727)) (node (lf 846773498580123812) (lf 963872585778118714) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1486246157188956235) (lf 9372026963314640552008) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 7986798663) (lf 7231871351402665394188) (lf 7986798663) (lf 7986798663))) (node (node (lf 117110136316053) (lf 3375457) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098981675520925844) (lf 9371765723749927010320) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 5436465225) (lf 1157509776159227918) (lf 5436465225) (lf 5436465225)) (node (lf 1974449) (lf 9932292116) (lf 1974449) (lf 1974449))) (node (node (lf 103914386186389) (lf 819744752043212816) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 9372026939125384740892) (lf 1548349) (lf 1548349)) (node (lf 1108007568621101254) (lf 11140382753) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732068411) (lf 13288128534) (lf 68727732068411) (lf 68727732068411)))) (node (node (node (lf 110511187370119) (lf 3244303) (lf 111061815083046) (lf 110511187370119)) (node (lf 97318121824421) (lf 927836092177694764) (lf 97318121824421) (lf 97318121824421)) (node (lf 125358554316997) (lf 8855419034664868462636) (lf 125358554316997) (lf 125358554316997)) (node (lf 14967070935) (lf 693629116653715464) (lf 14967070935) (lf 14967070935))) (node (node (lf 113810124955783) (lf 3408193) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879702671) (lf 1080976071694614604) (lf 11879702671) (lf 11879702671)) (node (lf 51132458688581) (lf 9372026971011221946454) (lf 51132458688581) (lf 51132458688581)) (node (lf 136354744303784) (lf 882782500026875916) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 47832447049751) (lf 3342701) (lf 47832447049751) (lf 47832447049751)) (node (lf 135252682408119) (lf 7527046284777389129752) (lf 135252682408119) (lf 135252682408119)) (node (lf 16174948553) (lf 9933168660) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028021) (lf 7231871355800711905300) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 52231030431771) (lf 783715955561054232) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058205) (lf 9371765731446508404766) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 11409825834) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663447738) (lf 137447141638166) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 11476787339) (lf 3522841) (lf 107763548586026) (lf 11476787339)) (node (lf 6789194545579406164104) (lf 981880387217866798) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117661167575174) (lf 9371864822732938641460) (lf 117661167575174) (lf 117661167575174)) (node (lf 729169) (lf 137448081276936) (lf 729169) (lf 729169))) (node (node (lf 82208726765350394861289480) (lf 3342663) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3288703017) (lf 1117010366271782998) (lf 3288703017) (lf 3288703017)) (node (lf 114912724033677) (lf 9127075848) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478797) (lf 6051225688587089690638) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2080612379) (lf 3375481) (lf 2080612379) (lf 2080612379)) (node (lf 12416639157) (lf 8043492070646436053020) (lf 12416639157) (lf 12416639157)) (node (lf 14564368581) (lf 17247862806) (lf 14564368581) (lf 14564368581)) (node (lf 69826975031351) (lf 909808495837659156) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 270367) (lf 774708756574732316) (lf 270367) (lf 270367)) (node (lf 8523341855) (lf 9150566932148176764958) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357895706) (lf 13557309514) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975708) (lf 9224137733462011756570) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 95118293049483) (lf 3260709) (lf 9224281857446180896810) (lf 95118293049483)) (node (lf 33538124898341) (lf 1144013272338382900) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027399367) (lf 9372062982216054931510) (lf 14027399367) (lf 14027399367)) (node (lf 1712289) (lf 666609717912698892) (lf 1712289) (lf 1712289))) (node (node (lf 188437) (lf 3408207) (lf 188437) (lf 188437)) (node (lf 1482805) (lf 6346391609265000529936) (lf 1482805) (lf 1482805)) (node (lf 12322848423588720590862) (lf 1157515273583230988) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16174932143) (lf 7453250295785603809294) (lf 16174932143) (lf 16174932143))) (node (node (lf 981871590655615114) (lf 3506557) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 67624193450011) (lf 8043618171436002656284) (lf 67624193450011) (lf 67624193450011)) (node (lf 9003002018649834291348) (lf 141297579819034) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 113643749955258445950812216) (lf 1098968476816801814) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99517413531813) (lf 783715955963707422) (lf 99517413531813) (lf 99517413531813)) (node (lf 1056825) (lf 6862999537914772619308) (lf 1056825) (lf 1056825)) (node (lf 6241869909) (lf 1157560357318737988) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 9224480007033692536858) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 891803995215036551) (lf 3383707) (lf 882795694166409252) (lf 891803995215036551)) (node (lf 819747502366670982) (lf 927833893154439208) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 46734412161093) (lf 9150485875051465343020) (lf 46734412161093) (lf 46734412161093)) (node (lf 9298154428528259072156) (lf 7231763262812585050120) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 1216014783430770703) (lf 3391797) (lf 135253487173706) (lf 1216014783430770703)) (node (lf 846773498580074636) (lf 1135009371618508858) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 129207314784459) (lf 9298122895628379537484) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175112393) (lf 7305676342096147333132) (lf 16175112393) (lf 16175112393))) (node (node (lf 954862087519273109) (lf 3490145) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1499191) (lf 7896125277042280857616) (lf 1499191) (lf 1499191)) (node (lf 7583965261) (lf 9529729038) (lf 7583965261) (lf 7583965261)) (node (lf 8255365235) (lf 84672327663636) (lf 8255365235) (lf 8255365235))) (node (node (lf 103914386137229) (lf 927831143100301328) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107771) (lf 6862963501421172195358) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 882796797234806822) (lf 8120901719) (lf 8120901719)) (node (lf 69827243499579) (lf 16509747222) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 110512261177481) (lf 3408145) (lf 137450094542886) (lf 110512261177481)) (node (lf 97318121824393) (lf 1080958479508570156) (lf 97318121824393) (lf 97318121824393)) (node (lf 56630687948871) (lf 9298276000423524368428) (lf 56630687948871) (lf 56630687948871)) (node (lf 14967038159) (lf 7231871349203642138632) (lf 14967038159) (lf 14967038159))) (node (node (lf 7600770206283894702214) (lf 3522881) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819226795) (lf 954876381639639118) (lf 12819226795) (lf 12819226795)) (node (lf 51132458688525) (lf 9372081016405773746266) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255283307) (lf 7453376395475658784780) (lf 8255283307) (lf 8255283307))) (node (node (lf 84626873552489231146975240) (lf 3441009) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515577) (lf 9371765728147973521432) (lf 1515577) (lf 1515577)) (node (lf 14698602709) (lf 141297579147286) (lf 14698602709) (lf 14698602709)) (node (lf 139104664330421) (lf 7453250299084138692628) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86441664369572614550798358) (lf 900809545872900120) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091037) (lf 8855274911780210950174) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 1157533967294447658) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084845) (lf 738675008532152346) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13624500363) (lf 3473693) (lf 134151828045866) (lf 13624500363)) (node (lf 1342130966965354539) (lf 1144009973803499566) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 48933166964805) (lf 9297996782744185028662) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827033) (lf 9224263824355973709832) (lf 1827033) (lf 1827033))) (node (node (lf 82209907429036952849055752) (lf 3490121) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7583703081) (lf 1135026963804553306) (lf 7583703081) (lf 7583703081)) (node (lf 936861435992506508) (lf 1157533965012746248) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727060930605) (lf 7453178238191565750286) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6107144219) (lf 3473785) (lf 6107144219) (lf 6107144219)) (node (lf 12416622761) (lf 6862963500321660567580) (lf 12416622761) (lf 12416622761)) (node (lf 16443482325) (lf 141304022384662) (lf 16443482325) (lf 16443482325)) (node (lf 113039213249465437307715638) (lf 738675003700232214) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1319071) (lf 837759151358033948) (lf 1319071) (lf 1319071)) (node (lf 17114325179) (lf 9372080983420424912926) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139083) (lf 16375513121) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609204125884) (lf 10335649818) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 112710479126669) (lf 3211559) (lf 9076897056040585953322) (lf 112710479126669)) (node (lf 59926672416805) (lf 927841589735833654) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399365) (lf 8855355991966666555450) (lf 14027399365) (lf 14027399365)) (node (lf 942187) (lf 84671790792716) (lf 942187) (lf 942187))) (node (node (lf 1220629) (lf 3391829) (lf 1220629) (lf 1220629)) (node (lf 11363716799950966136868) (lf 6641602564839673528336) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448463) (lf 9395511308) (lf 14027448463) (lf 14027448463)) (node (lf 139654084772046) (lf 111060204470286) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 1286173) (lf 3408255) (lf 1286173) (lf 1286173)) (node (lf 138001394393259) (lf 9371783744745506291740) (lf 138001394393259) (lf 138001394393259)) (node (lf 65426915254295) (lf 1157518573728776228) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130777) (lf 882796790993436694) (lf 16712130777) (lf 16712130777))) (node (node (lf 810742502202319010) (lf 900809546275553310) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1564857) (lf 7822230229749414133804) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 141300801044554) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 9076545771971115532324) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 40134926016521) (lf 3326217) (lf 891802893421166628) (lf 40134926016521)) (node (lf 31338833174565) (lf 1134999476013858856) (lf 31338833174565) (lf 31338833174565)) (node (lf 178126521466949) (lf 9298077842039919706156) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604059) (lf 9002677715489687502856) (lf 8523604059) (lf 8523604059))) (node (node (lf 96216999387271) (lf 3309881) (lf 16778215532) (lf 96216999387271)) (node (lf 34637770743847) (lf 1080973872671359048) (lf 34637770743847) (lf 34637770743847)) (node (lf 1053962173398221003) (lf 9372026965513663807564) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15369576617) (lf 9224137725765430362124) (lf 15369576617) (lf 15369576617))) (node (node (lf 3691192343) (lf 3195235) (lf 3691192343) (lf 3691192343)) (node (lf 65425170161703) (lf 9372080975723843518480) (lf 65425170161703) (lf 65425170161703)) (node (lf 7583965201) (lf 1157536164438687758) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 6272631656766815633428) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8117414157133615939724) (lf 1080953530431176720) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 7527055295275178770462) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 891803996489564198) (lf 5973385241) (lf 5973385241)) (node (lf 114248065300118170422165562) (lf 1098986069003108374) (lf 114248065300118170422165562) (lf 114248065300118170422165562)))) (node (node (node (lf 900812294115631238) (lf 3522833) (lf 9076680881059448520742) (lf 900812294115631238)) (node (lf 11342766217) (lf 810743601377476654) (lf 11342766217) (lf 11342766217)) (node (lf 1468229559387750471) (lf 9298077843139431333934) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 14966972575) (lf 765686710691774472) (lf 14966972575) (lf 14966972575))) (node (node (lf 7600842271574514024582) (lf 3227973) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11745419407) (lf 1135020366734786638) (lf 11745419407) (lf 11745419407)) (node (lf 100344237589254090412032012) (lf 141298384551969) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255266859) (lf 1125976880844734476) (lf 8255266859) (lf 8255266859))) (node (node (lf 101715094446217) (lf 3539313) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639543) (lf 9371864807339775852568) (lf 8120639543) (lf 8120639543)) (node (lf 1786070) (lf 141298653020182) (lf 1786070) (lf 1786070)) (node (lf 1117027413064843444) (lf 9932996628) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 122606218076303) (lf 963859940656201752) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 9150485867354883948574) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978123) (lf 1157560355573907498) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366077) (lf 7305658335394219212826) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 42334217707533) (lf 3408159) (lf 882798992701292586) (lf 42334217707533)) (node (lf 129205167038635) (lf 918833290969448500) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933166948361) (lf 9371864823832450269238) (lf 48933166948361) (lf 48933166948361)) (node (lf 1810649) (lf 6272532573176966791180) (lf 1810649) (lf 1810649))) (node (node (lf 114910844559503) (lf 3244363) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879702673) (lf 1135043456478969976) (lf 11879702673) (lf 11879702673)) (node (lf 1695823) (lf 1157503178955145228) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314407980) (lf 6272631653468280750094) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 50031738740763) (lf 3219847) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622825) (lf 6862999529118679597084) (lf 16711622825) (lf 16711622825)) (node (lf 16443416725) (lf 1157518573057687578) (lf 16443416725) (lf 16443416725)) (node (lf 140204310192311) (lf 891797393312530454) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351843) (lf 963859940924637212) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 8043618178033072422952) (lf 12819226783) (lf 12819226783)) (node (lf 14967070875) (lf 16778215457) (lf 14967070875) (lf 14967070875)) (node (lf 115457138711704186634616894) (lf 7305793443383040573466) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 918820095555379338) (lf 3457321) (lf 111063828348996) (lf 918820095555379338)) (node (lf 90673421238059478307602444) (lf 1080963977066709046) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490495625) (lf 8043744288718243676218) (lf 13490495625) (lf 13490495625)) (node (lf 1925283) (lf 6272631652368769122316) (lf 1925283) (lf 1925283))) (node (node (lf 5704491029) (lf 3359063) (lf 5704491029) (lf 5704491029)) (node (lf 134702591025317) (lf 7895981161854204739600) (lf 134702591025317) (lf 134702591025317)) (node (lf 13893197967) (lf 882782501436162060) (lf 13893197967) (lf 13893197967)) (node (lf 139653681889454) (lf 137448483930126) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 33537051025421) (lf 3539327) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001528610971) (lf 8043708243428550230044) (lf 138001528610971) (lf 138001528610971)) (node (lf 12617996333166656798742) (lf 141298250907684) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 136905641107641) (lf 1107976775717404694) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1368103) (lf 963859941058854942) (lf 1368103) (lf 1368103)) (node (lf 1548473) (lf 9150395803058917769260) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 141303753916524) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 7453250307880231714852) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 10872766598) (lf 3318163) (lf 108862657576996) (lf 10872766598)) (node (lf 1324114369164148775) (lf 774711505823563816) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1515681) (lf 7379535393577343860780) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 630578721870413832) (lf 14832853149) (lf 14832853149))) (node (node (lf 25840603766799) (lf 3244331) (lf 111063962566726) (lf 25840603766799)) (node (lf 97318390243469) (lf 918836589504331834) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033081294923) (lf 9372026955618059157562) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443547845) (lf 738667311950757900) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801187861) (lf 3490139) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 9297969740255699828752) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191291231262545068174) (lf 1157562552583929868) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657395039200477232) (lf 909805197302775822) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 85837127663781805736280076) (lf 774708755769425936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150619963546) (lf 9150566931048665137180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967038151) (lf 1157562554194542628) (lf 14967038151) (lf 14967038151)) (node (lf 69827377979483) (lf 93465736462358) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 92918464454791) (lf 3293453) (lf 765703203366191142) (lf 92918464454791)) (node (lf 10920688686960707141640) (lf 837764099630121004) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 116561924391109) (lf 9371873825534146887724) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523604047) (lf 909801896485765128) (lf 8523604047) (lf 8523604047))) (node (node (lf 113810124955787) (lf 3522875) (lf 909835983628353606) (lf 113810124955787)) (node (lf 11879702699) (lf 954875282128011340) (lf 11879702699) (lf 11879702699)) (node (lf 1679437) (lf 9372081009808703979598) (lf 1679437) (lf 1679437)) (node (lf 136355549839560) (lf 134149814779916) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 3691241495) (lf 3178861) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322663) (lf 7526983234382605828120) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027432137) (lf 1157516373631746068) (lf 14027432137) (lf 14027432137)) (node (lf 13724918087124272185396) (lf 738671709997269012) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 52228882915351) (lf 734173610880778264) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107357) (lf 7527091324072197799966) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 1157560355305472038) (lf 14564384969) (lf 14564384969)) (node (lf 139105067032763) (lf 1126008766681628694) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 11476770955) (lf 3424537) (lf 9076897053841562697766) (lf 11476770955)) (node (lf 11342749833) (lf 927837191689322542) (lf 11342749833) (lf 11342749833)) (node (lf 118211393151111) (lf 9298059832039456702516) (lf 118211393151111) (lf 118211393151111)) (node (lf 1056863) (lf 9127690248) (lf 1056863) (lf 1056863))) (node (node (lf 26939175837705) (lf 3211591) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288719401) (lf 1144030864524427348) (lf 3288719401) (lf 3288719401)) (node (lf 121509793849541) (lf 1157506477221642248) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250187) (lf 9529638926) (lf 16846250187) (lf 16846250187))) (node (node (lf 972878685320454280) (lf 3211639) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8120639529) (lf 6641539521041959993372) (lf 8120639529) (lf 8120639529)) (node (lf 12544200349672429617172) (lf 141300532297750) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 69827109511223) (lf 882786898073387028) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8191210140627843104910) (lf 1144003925751349272) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341879) (lf 8043708244528061857822) (lf 8523341879) (lf 8523341879)) (node (lf 67626072629275) (lf 13288128545) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245757) (lf 7231889373497756303386) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1207006484530167821) (lf 3178789) (lf 9076689890457726533674) (lf 1207006484530167821)) (node (lf 8633913991695749628042) (lf 1080962877555081268) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119310502125765) (lf 9371909859828724056118) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105561) (lf 6272559594774731063308) (lf 2105561) (lf 2105561))) (node (node (lf 7674638256168252850316) (lf 3490125) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879653521) (lf 6862891436130552741904) (lf 11879653521) (lf 11879653521)) (node (lf 43435743043599) (lf 725164211797442572) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175161519) (lf 7231871352502177021966) (lf 16175161519) (lf 16175161519))) (node (node (lf 120409073885339) (lf 3416479) (lf 120409073885339) (lf 120409073885339)) (node (lf 67624059232283) (lf 7527109337371195686940) (lf 67624059232283) (lf 67624059232283)) (node (lf 121510330671253) (lf 891797393312587802) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 891802890870751254) (lf 2039929) (lf 2039929))) (node (node (lf 160531650773029) (lf 1144003926019784732) (lf 160531650773029) (lf 160531650773029)) (node (lf 516145) (lf 7527055302971760164908) (lf 516145) (lf 516145)) (node (lf 138003407790235) (lf 141300398391364) (lf 138003407790235) (lf 138003407790235)) (node (lf 17114816735) (lf 9224263834251578359834) (lf 17114816735) (lf 17114816735))))) (node (node (node (node (lf 11208351879) (lf 3482023) (lf 135250937036836) (lf 11208351879)) (node (lf 100617059360903) (lf 837761900606865448) (lf 100617059360903) (lf 100617059360903)) (node (lf 2105505) (lf 7896107278036934131756) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 6051171642093026263048) (lf 16980353229) (lf 16980353229))) (node (node (lf 1215997190170869775) (lf 3391789) (lf 137452242026566) (lf 1215997190170869775)) (node (lf 792728653582860428) (lf 981886984287633466) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1486246157188972619) (lf 9372081006510169096264) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7986798631) (lf 747674511205515276) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136348821) (lf 3408225) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296204436) (lf 7527109330774125920272) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 7583965263) (lf 1157515273717448718) (lf 7583965263) (lf 7583965263)) (node (lf 16174948529) (lf 1107966880112623636) (lf 16174948529) (lf 16174948529))) (node (node (lf 121506572230805) (lf 837759150552727568) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094124085) (lf 9372080982320913285148) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 11141128230) (lf 1777753) (lf 1777753)) (node (lf 68727731871803) (lf 13556596758) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 110512261111943) (lf 3293455) (lf 11140956198) (lf 110512261111943)) (node (lf 101716168335525) (lf 954857689941966892) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 9298140892434703007788) (lf 1630279) (lf 1630279)) (node (lf 14967070927) (lf 6272631650169745866760) (lf 14967070927) (lf 14967070927))) (node (node (lf 113811198697607) (lf 3440961) (lf 113811198697607) (lf 113811198697607)) (node (lf 105015105904807) (lf 1117004868713644108) (lf 105015105904807) (lf 105015105904807)) (node (lf 59928551710789) (lf 9298276023513268551766) (lf 59928551710789) (lf 59928551710789)) (node (lf 136355549610152) (lf 9002893890470824935436) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (node (lf 135252279746726) (lf 7822194189957278826520) (lf 135252279746726) (lf 135252279746726)) (node (lf 14027399313) (lf 17248190484) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 7305658332095684329492) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 34636696838159) (lf 810737553325326360) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091061) (lf 7600896314765679738910) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 17248370730) (lf 16711885013) (lf 16711885013)) (node (lf 1135045110511911098) (lf 1108019656671526934) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 13624270987) (lf 3375389) (lf 108863060230186) (lf 13624270987)) (node (lf 1400875) (lf 1080959579020197934) (lf 1400875) (lf 1400875)) (node (lf 117661570228358) (lf 9372026952319524274228) (lf 117661570228358) (lf 117661570228358)) (node (lf 1056857) (lf 7305793433487435923464) (lf 1056857) (lf 1056857))) (node (node (lf 82209907356971112272592904) (lf 3408201) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3288702993) (lf 1135024764781297750) (lf 3288702993) (lf 3288702993)) (node (lf 121509793800333) (lf 9127862280) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478765) (lf 6272586617472006963214) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 32437673631771) (lf 3408249) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639145) (lf 9297870667660967264284) (lf 12416639145) (lf 12416639145)) (node (lf 16443449557) (lf 134151224066070) (lf 16443449557) (lf 16443449557)) (node (lf 113039213253971786519593014) (lf 1125981278891245588) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 270365) (lf 783715955829489692) (lf 270365) (lf 270365)) (node (lf 12819325111) (lf 9298140884738121613342) (lf 12819325111) (lf 12819325111)) (node (lf 14832853195) (lf 13557047370) (lf 14832853195) (lf 14832853195)) (node (lf 1153060609606975676) (lf 107762474844186) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 112710479093899) (lf 3309861) (lf 1098971775352274986) (lf 112710479093899)) (node (lf 24741897609229) (lf 837769597188259894) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 9372080996614564446262) (lf 114912455614601) (lf 114912455614601)) (node (lf 9445732885817342951584) (lf 9224038646573628030988) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 221205) (lf 3440975) (lf 221205) (lf 221205)) (node (lf 64325255864357) (lf 6862900443329807499280) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448523) (lf 747686058225090572) (lf 14027448523) (lf 14027448523)) (node (lf 17114685647) (lf 765690009226657806) (lf 17114685647) (lf 17114685647))) (node (node (lf 981886983952629915) (lf 3539325) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 67623924883483) (lf 8855274910680699322396) (lf 67623924883483) (lf 67623924883483)) (node (lf 1761367) (lf 1157559254988521498) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259286072) (lf 1107975676205760534) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 125905692598437) (lf 810737553727979550) (lf 125905692598437) (lf 125905692598437)) (node (lf 1056817) (lf 7379508371979579588652) (lf 1056817) (lf 1056817)) (node (lf 6241869901) (lf 141300532609094) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 6272640672762163413028) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1122313) (lf 3178761) (lf 9002893903664964468772) (lf 1122313)) (node (lf 819750800901554310) (lf 963862690173468712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1459212463857270853) (lf 8043699245025388494892) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826911) (lf 7305550239107557474312) (lf 1826911) (lf 1826911))) (node (node (lf 96216999387275) (lf 3424565) (lf 137452510462026) (lf 96216999387275)) (node (lf 1433647) (lf 1144016570873266234) (lf 1433647) (lf 1433647)) (node (lf 120410282221707) (lf 8855419052257054507084) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175112361) (lf 7453250294686092181516) (lf 16175112361) (lf 16175112361))) (node (node (lf 116560313385109) (lf 3514795) (lf 116560313385109) (lf 116560313385109)) (node (lf 31339772698647) (lf 9298077826646756917264) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436448785) (lf 10805690382) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 7305604288900155785236) (lf 2007157) (lf 2007157))) (node (node (lf 121506572181645) (lf 954852740864573456) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 7527046288075924013086) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 882796795087323174) (lf 5973401625) (lf 5973401625)) (node (lf 67627683373115) (lf 16778215446) (lf 67627683373115) (lf 67627683373115)))) (node (node (node (lf 110512261243017) (lf 3440913) (lf 7305793449980110340134) (lf 110512261243017)) (node (lf 11879653543) (lf 1116987276527599660) (lf 11879653543) (lf 11879653543)) (node (lf 12027736550504854519879) (lf 9372080991117006307372) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 17114587351) (lf 93467615510536) (lf 17114587351) (lf 17114587351))) (node (node (lf 7600842263877932630150) (lf 3547567) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11745452175) (lf 963883580894396494) (lf 11745452175) (lf 11745452175)) (node (lf 59928551710733) (lf 9372063014101892137072) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742795) (lf 891789699281633292) (lf 7315742795) (lf 7315742795))) (node (node (lf 84628054252200188107210772) (lf 3457393) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825655861) (lf 8043618169236979400728) (lf 3825655861) (lf 3825655861)) (node (lf 14631485652) (lf 90170758299670) (lf 14631485652) (lf 14631485652)) (node (lf 1135043461982748884) (lf 107762072190996) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 86441664369572614550798350) (lf 918823944382414872) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9298010295745849426076) (lf 9150422816960100646942) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711884953) (lf 93469293772842) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084829) (lf 9224110711864247484442) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1155085) (lf 3490077) (lf 135251339690026) (lf 1155085)) (node (lf 1342130966965370923) (lf 819754099167117364) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 40136939708425) (lf 9371846809433940754486) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827025) (lf 9224281838754483224584) (lf 1827025) (lf 1827025))) (node (node (lf 79724190736521) (lf 3539273) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583703057) (lf 1144034163059310682) (lf 7583703057) (lf 7583703057)) (node (lf 990906280989769868) (lf 141296371859464) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722466349) (lf 693632415188598798) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 50031738724379) (lf 3506553) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 9297933718055750565916) (lf 12416622745) (lf 12416622745)) (node (lf 14832803989) (lf 738678859909857306) (lf 14832803989) (lf 14832803989)) (node (lf 140204444672215) (lf 747682203089190934) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1319069) (lf 900809546141335580) (lf 1319069) (lf 1319069)) (node (lf 12819292335) (lf 6641602578033813061672) (lf 12819292335) (lf 12819292335)) (node (lf 121510733373595) (lf 16375881844) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 134150754304026) (lf 2089087) (lf 2089087)))) (node (node (node (lf 112711552868493) (lf 3309863) (lf 9224471008630530801706) (lf 112711552868493)) (node (lf 59927477723173) (lf 954863187500105782) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455598217) (lf 9298077849736501100602) (lf 114912455598217) (lf 114912455598217)) (node (lf 194621209395302) (lf 693631315676971020) (lf 194621209395302) (lf 194621209395302))) (node (node (lf 1946361877) (lf 3424597) (lf 1946361877) (lf 1946361877)) (node (lf 11363716799950966136852) (lf 6862963493724590800912) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 13893198023) (lf 10805673996) (lf 13893198023) (lf 13893198023)) (node (lf 139654084772014) (lf 9530343438) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 15944730714125) (lf 3441023) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001394393243) (lf 7822338307344378200092) (lf 138001394393243) (lf 138001394393243)) (node (lf 65427317907527) (lf 882795697723179044) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130745) (lf 891803990382395414) (lf 16712130745) (lf 16712130745))) (node (node (lf 1026915284316102818) (lf 918823944785068062) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1564849) (lf 7896017206044386557996) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 1157559258209747018) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 93469494558756) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 40134926082057) (lf 3178765) (lf 909817291930681380) (lf 40134926082057)) (node (lf 22542605918217) (lf 1144006675268616232) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 9371864818334892130348) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087583) (lf 693629111150755848) (lf 6376087583) (lf 6376087583))) (node (node (lf 113809185431687) (lf 3359035) (lf 135256305746036) (lf 113809185431687)) (node (lf 25841409253391) (lf 1117002669690388552) (lf 25841409253391) (lf 25841409253391)) (node (lf 981897982156300426) (lf 9298276018015710412876) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712081609) (lf 107761535320076) (lf 16712081609) (lf 16712081609))) (node (node (lf 5838675991) (lf 3228003) (lf 5838675991) (lf 5838675991)) (node (lf 65424633159703) (lf 6862891440528599253016) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027448525) (lf 141296774512654) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867061) (lf 90169885884436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8117414157133615890572) (lf 1116982327450206224) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8389107757) (lf 8043564129339985739806) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 891803994342080550) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140459) (lf 1107993268392067094) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 900812294652502150) (lf 3391763) (lf 891803992932794406) (lf 900812294652502150)) (node (lf 97318121808009) (lf 819750800632234030) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468229559387799623) (lf 9372026949020989390894) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 17114587295) (lf 9224137723566407106568) (lf 17114587295) (lf 17114587295))) (node (node (lf 1187857) (lf 3260741) (lf 1187857) (lf 1187857)) (node (lf 12819226767) (lf 1144027565989544014) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947084) (lf 17247862817) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7181262891) (lf 9076897039547911536652) (lf 7181262891) (lf 7181262891))) (node (node (lf 119307280490633) (lf 3178869) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825639465) (lf 9372026936926361485336) (lf 3825639465) (lf 3825639465)) (node (lf 1744981) (lf 270358) (lf 1744981) (lf 1744981)) (node (lf 1135041811574325428) (lf 134150351650836) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 122608365592731) (lf 981874339165716504) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341791) (lf 7600977379558972555294) (lf 4228341791) (lf 4228341791)) (node (lf 51133398212635) (lf 1157562554597195818) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658288700) (lf 747682207786909722) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 42334217805837) (lf 3440927) (lf 9002893906963499352106) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 927840490224205876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99135164195684672269221896) (lf 9298086854736732602422) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1810641) (lf 78074720927756) (lf 1810641) (lf 1810641))) (node (node (lf 114908697043081) (lf 3293515) (lf 114908697043081) (lf 114908697043081)) (node (lf 16174686383) (lf 1144050655733727352) (lf 16174686383) (lf 16174686383)) (node (lf 44535523139655) (lf 666609719321985036) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429734148749316948012) (lf 90169483231246) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 6107389979) (lf 3244411) (lf 6107389979) (lf 6107389979)) (node (lf 16711622809) (lf 8043591149838238384156) (lf 16711622809) (lf 16711622809)) (node (lf 134704738771141) (lf 10335035418) (lf 134704738771141) (lf 134704738771141)) (node (lf 139654621749462) (lf 1125984577425457174) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 1368227) (lf 981874339434151964) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 9298077839840896450600) (lf 17114325167) (lf 17114325167)) (node (lf 122610245001371) (lf 16778535034) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093889002893577273406) (lf 882790196608270362) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 918828891648401546) (lf 3506473) (lf 13154222148) (lf 918828891648401546)) (node (lf 97318390292645) (lf 1116992774085738550) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399305) (lf 8855419042361449857082) (lf 14027399305) (lf 14027399305)) (node (lf 15705342114) (lf 90169349013516) (lf 15705342114) (lf 15705342114))) (node (node (lf 5704687637) (lf 3424599) (lf 5704687637) (lf 5704687637)) (node (lf 134702591025301) (lf 8043555114444149587984) (lf 134702591025301) (lf 134702591025301)) (node (lf 14966972615) (lf 1157532865769537548) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 7305793436785970806798) (lf 1974385) (lf 1974385))) (node (node (lf 51129237069837) (lf 734170311808974864) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001260044443) (lf 9298086840443081441308) (lf 138001260044443) (lf 138001260044443)) (node (lf 12618104422856315822102) (lf 1098968479837356068) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 16711884985) (lf 1125991174495322134) (lf 16711884985) (lf 16711884985))) (node (node (lf 30239724216359) (lf 981874339568369694) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548465) (lf 9297969755648862617644) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 141304022384748) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 765702103854563364) (lf 2105585) (lf 2105585)))))))
set_option maxRecDepth 524288 in
private def p44319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ac330922d244611f426d522380ae01dc58681d3244532fe3fc87fd18da1ffc63587fb18de1fbc66b922d245e24d44068951245632fc631871d0b361dc265fc7f90ffa31b466b922b08e611f43ff8c6b245a48bc49a880d10f6379c6f784510a7e32fc2ca85a3166a00dc5ed8229246f1a4491ac43d2467106c918d0d7118948ae1a3834917b600dc59a4cbf99ae11f43fc87ff18d648b49178935101a25444238cbf0ffa31b43fd8c6f0fde199c33087710ede1c5c38f922b0ada310c09c810d166948be3fc87ff18d61fbc381522d85aa0b5c5ed8035161948ae3a087f90cce19642398def0b1a15e463352298ff21ffc63587fb18de107c62e86d308fa335a913c14b0ff21ff463687ff18d61fec63787ef0cd6199c330840f080603d42b6819b0e2e2d943b8921b02ee254436a86d3101a301462e883709b601dc586922585ae488e28e80d4a4430b5c28e8708a43f0e6c3e1521d96ca01e40cf521b874217fc3b887c32433253c90bc96712c948562d18145166942e685c8254a42719ac207840d00ee03aa908c71d0b3617dc3b8920f8a92462c4a7520ba4161072906c80110ce07aa905c8c32413445c0f55207911a081a895c86f1183242c460487190e244ac20e5205912e254c4b4520390262132900c56b0e6d47fe2ff8188a3fb10648fdc677117247e64ad891a9afb36e4681826f1af947de333840f081205128fac04d000d47ce14891f180a2001a8f7c04b02e547b61c18172a3d71ff43fc875ea3d3011400351e7a39635b2874c4b121d14796258826f01822bea40bc95b102d478e3fd87f9223f1eac2f2910a90f321e488f843ca3c310341fd801300220b028efc04b000d477617981eaa3b71ffc3fc86790de947663fc863b0cdd475e1e1833707e147562f9861923a146ae8d491aaa3a70b840f6824ca373149c8dc51d1a32a06228d0c6590ff246828e7c3fb0cb2071a0b2c165000d4736341842ca397011403f518d8ca246342a551c98fe217b43ca91c58ca247143ee51c78ca2453c8e2c9711219470e44a82f8a383075c1d383cf082146fe1eb9198a15b10141fa90aca37b1a140fc51bb85b20a428dcc41f09054696290862f236a469433784910b5a10b267fc20d049933ee67d8cff082146de20f860909a546d63008603085946ce2488506a3631b1437b51af915a0fc28d2c521234a19ba8d6c49109ad46ae10b824ca30b46141f851a983ba077c12651a790ae0dc440888a4a34b119c28351a38886001a8d0c5070d861bda8cfc04500f52d063f887f5168146762ca9194a337204c48c519984160ca28cbc80d12a14656328885112ce243a8c9cd8b030146460eb861100f206728c7c6510a8e4636487918b92ce23d248ac811122a19428c4c6550a0d239e2218014912317ec36c827d0982224448b88e6a30f0fc48a79185915625c64b98970a3071a0c215518185c20eac0f68ced19d610428bfc2e1075607b41454d859b0a361c208517d83b2457c3338410a2f706248bcc2f910a6254c44b51778d9219fa8bac1ed22e70eac18551718d1613420a0c1d9028107060ea81c09b17215c1f88811116534966928d27082136266c48d8b082145be1e78380a2db004c003516b83ba0bec11781f8a2cf04448b38118a2d30d6c8b3c5b122bd45962459163a1ca09528b0c1d90b6a051a8afc1d9028d457635c901ea2b707541e981c0905720ac4ae88da90eb19dc43a8204a2b342c446d514d874245328abc6c50cfd20b64a4882ca2ab1b2c25251538fc61d9244fc973113d4546360867e897b121c25e47e18fe2189c3f0514f8fe21f828a6c7f30bfe0fc40c488ad2297259c42851498fee1c1c8a3c3f1126e24e445851458fe61fdc36e5131a26223628a1c55b0a7545064b38932a27f25244af513d88d2112289dc047050a01ea89cc6890cfd44de4b988fca26b25cc47551339106249e4ad8926a263200449386e091970c1c0fd48879216232a402c805110d44be14f8256911b4404439480990122232896c88d083244ae40488c2a2531afc893c48f21ca095a892d0df0875448e4048878a24321e421f911f9012233288ec95d105544662739118a2371a443ff87fd0d4e1aa4228821908760814465890b10ed446635b90efa1de19da46ec94911b9445e4048870a22b1034201804909920a34040511383d644468808882a21f0174681510d8cee21d643a895d1239442e6b2910981e23512883c7fd0ff210241fd83290ec1441625b90f8a207156439b510192b6219a87fc7fd0ff61024201873921ea0c2287ec95b103d43ee2ad8118a1f31adc87bc807091942d685a88dca1eb1ff43fd855d0e6d43ce01480e8a1e3035c0048043016d43be49190ed91be123a875c4af21d31234873d0d90831439644588df9216237a403c8df0cee201c49150e38086004400350e1887e437e46388daa1bb12bc86dc48d083a436646c90d792b622e286ac7fd0ff2162c3af50d38086035c05b50d184320812867c885100621d410250cd863e081a865c0432193002400350c78086001a862c4af0839430e33b843f21832474463c95d118d221e4438254a16f19dc85b8256a17f252444350bd900a247e48f8676a17709cc25b8c16a17319dc85bc887216b252448f50b3910a42c64ae8874a15f1ffc3fc82b30ded42b60ef81e1058142ae28c82d50e0d) (q (ReplayFast.packedGroup 6 0x7441a486b1180a0b4436a8709126a203442388d1036204ec9098462836306c402b87f918c62cd44018c570cd6103c2068017003603ac58641b18ff21ffc635880318ae14643fe8c6d0ff631bc3588c050daa1fbc1688709126e203c48988b1126a203442389331016223c428921b1bf61c7c621839f18c62cd41a481d1175a167c204840304fa078c18980f5021e04dc0d88b648d631fe46318b3524362eb43fe8c6d1006315c3fd8c6f150619ac207840d0812100c65f871f1886470c62e86b106260a3414a810f008e238c003807d002e007c0748bdb001e474a358c7ff0ffa07cc0f686b091c71fe43ff8c6b0ff631bc36987fd18da200c62b85fb18c62cd41a4921b175a167c28c87ef00ae1c040e886670cc224cc49a880b101a238c42384c10276484e20980f50ad9470e3fc87fd18da318c59a834903a2200c62b859f0ffe31ac28c91c32426015c03c807716ca2c3416b9223106a20dc41c880b101a203c42888471162244c0d88138a427470c3fc87fd18da1fec6378cbf0e3e310c6318b3506921ffc635880318ae167c28c866b0cc2103420184db052a104c0f181ed08c62f6c46b82d5045647ce4098880997f1fe43fe8c6d18c62cd41a4921b0ffe31ac4018c570b3e14643fd8c6f0fde19ac3308dfb0ee21b4c4aa8c5d101e234c8e18463197e104c26d51c38ff2318c59a880318ae005c00d92131619318e5d687f90ffa31b44018c570b3e1fec63787ef081a100c90e91f323ee03d4086810b18862d941cd83430ee2318c4a782951016078c8e151f3975a1fe43fe8c6d0ff631bc38f91f31885487690d8bad0ff21ffc63587fd18da1fec6378a830cce198420784090806301436a8dfb0e3e310c086856d06260524341824703ed486e34087fd0ffe200c35351f3821a47da65fc0570ff21ffc63587fd18da200c62b859f0a321fbc1a4877112a2203463181d1106e2d940398b0d05ae0352631c0570ff21ffc63587fd18da200c62b859f0ff631bc3f7921b24521b4c586807718b92eb640191830ff61fe463787fd18da318c38e87ff18d6200c62b8a830cd6199c3308409175a317426884db0092015c45c8dfb0daa301403b8079161a2d94916834706922f6c59a80070056457a5d6c6d3082a379a401c7f90ffa31b43ff8c6b0ff631bc4018c5d0da62eb4631871d245e37ea630c6870e6d2eb63fc87ff18d6200c62e85150ff631bc36985fb0ffa31b43f78661081e100c5d6841318c232fc58682d70e1224cc40588e30982015c02d8b65033e043c2b58c430e3e37ea65fc7f90ffe32fc00b916d8cd6103c20680e918cf027404f86fa98c319ac65f8017175a104c3fc87ff18d6200c62e85150ff631bc36985fb15061fbc207840d18c2015c26088e3101624cc38482d7161a431c0744c618ff2200c62e8cbf002e19ac207840d18cd2eb63fc880318ba32fc00b866b0cce103c206848318c22eb4633c0eb23e62c325d6cc670ff21ffc63587fb18de200c62e86d3081e011402191cf1ada347c5d681a31a99319e65f80170cce19ac241922b18c31fe43ff8c6b0ff631bc4018c5d0da632fc00b8659081e1034204840307f6004422281c922fa35346338bad02462cd2401ccbf002e1fe4541866b0cce1984207840d0812100c1fd880317b6318420f91b909a2136c0248007002203a48be8b0d00322cd2630c7f90ffe31ac4018bdb197e005c3fd8c6f0cce102463086d5180a484c5868019247131863fd87f918de1ff46368c630e3a37ec45cc6811171200e8b6921d1bf619ac330869d1172107c40184da91731ff43fd8736900745b410c84a7197e005c228866b0cce198429f841f2372379c2688417009222e445d8801100621cc40c8c61245548ee0988d4ca4571fe4541800698c332fc22887f90022004c22180211a3e368c630808b0405487665f80170ff21ff463687fb18de2a0c33586670cc2103c20684090e2e1c7438f8c631886107c8dc856d021e134426d8049000e004400980e923a601ea8b6ccbf002e1fe43fe8c6d0ffe31ac3fd8c6f150619ac333866108121b549158c0524262c3490e84d109b6120c024805700f22d9491d92290e3e310c8b691d2a4771fe43fe8c6d150616546338445000d48a63fd87f918de0e842ff87ff18d6147416b81d30ffa31b43f7840f245148b63fd87f918de0e842ff87ff18d6147416b81d30ffa31b43f7840f0e3a166c914c771129e2544405880d10a220dc488818701a219440a581ab010a473c5d6521d8ff21ffc63587fb18de1b54602922b197e005c3fe8c6d0fde199c330840f0812100c209841f18c61c742cd85f70ee2253c40588f50a9603d40a48b35020648728f9c7f90ffe31ac3fd8c6f0da62a0c330840f081a100c681805b00ba2d9460291f30339489e0298006a42b07b414a41b18ff61fe463787ef0cb2103c1fd85ff074219440c383f10362052c0e28bac997f1fe43fe8c6d0ffe31ac3fd8c6f0cd6199c330840f081232fc36a86d3180a3174915922d2452136c02b807700f22c345b281d305ae17fc1d09223106a202c4288187031203d490a9226a4571fe43fe8c6d0cce10241a4922b2473457c59a522d8ff21ff46368c630ff631bc38e922d19b248be3408736a45b1fe43fe8c6d18c6166c3fd8c6f0e3a1fbc3b88951101a20dc3ff8c6b197e1b4c62e86d5180a) (ReplayFast.packedGroup 6 0x1a6206840908060fec8be87ff0ff22b6c3fe8069000e00ac01686ae80d3103c2048667028a03d43fd87f90ffe32e43fe8cb70cb20fec02181c917a601a45c6810b22da01bc0368ca904fa30cc38e86d91bf501a60e68045008e015c3fd87f90ffe32e43fe8cb70fde100c2ff83a12492214440588ad00d230cc9308be1068e0b341f883c5077e06c48b78c86a4c31fe43ff80370062323458d82cf24c101a63fd87f90ffe32e42ff81cd00ae4924428880b106a010c0238017081a100c1fd806900e22c6c13e851701aa0b241698c3f17c20b04118828ca4c31ffc3fc851b039e20d4333840901aa005c00d925fa2be2cfa92ec66b0cc2496402484d0a4b746540c352598ffe1fe43358661081e103420184d3092e013c02984931966039c0ce91cf194a2c6c5c68bd30112054468652578cd61984428924900ae136a92ac3490eda04ec929c95724a3245c42546b1809e1ac2927c7ff0ff20af437b524d8516492e0ee80069be31d846f8524987420622923c7ff0ff214542858ca4a43f1c7c90f524586861dc2921c7ff0ffa086435752418ca206dc91fd22b121948f64238953122148ee4078838a473204c484522f90b606da916c931245725cc42d481f805a457a400c8d91002207c033522980aa001a911cdd30aba1fec3fe873b060e3134911827ca40b04ec6218188928f25744a342f7a40a0bda911cbad16cb10342018b65051a078400351ff88120fec194514180d2001a5d6c7ff0ff61fe45d691411971470e0248006a2f7077434481f8a2db1ff43fd810b02121cea626c8b9189943fe2c68c9d8ffa1fec3fc8cbb0e9232c2649c10f0e6d313687f8c93193a1fec3fc87ff189a32e4000827d0ffa103420186af005201f414a8dd322831b5c61b50ff99261ffc3fe802f0d021a9a64ec003060e1a24088802b03f1324e626840919260c1c8b34c93800209f4649807d18d5324e3fc87ff22d931ae3fd87f90ffe32e4335840f081a100c0758295163a30dc02e86d71a053136206840908060fec2ae811302320c1c8be800104fa1034201802500fa0a546e98bad8ffe1fe45d64c1f8ffe1ff43574bad8da61b64619427d8ffe1ff43fd87f9193a328c559827d178a31ac36a8c1f16ca31343408c93000e1aa45d6807d11731a043fe87fb1172043c39c50c98ffe1ff4335866709061a9a66bc2d7194314743834c938806102413e8c4d0ffa1a043fd83090e712eb6335840f081a10240138bad049931363fc87fb194609f43fe8ca10812100c1858c4d0e3e3762635c27d0ffa1fe465087fb194610242018c93061631ac6fd4c9384fa1a0487f4c8b88fa10a2636c7ff0ffa08f43544bc584fa1fe43fd8ca30ffe32742068403052a307c36a8dd296f701348644b3d902620f258cc32903610bd6005800684fb1fe4559827d05ea1a140fb42f585ea09f43fe87ff03e61aa244ad0c10ced0bd63fc827d156646f213ecc6d00ae078c3fc87fd19421fec65187ff193a1fbc44a8c8b0b3e146413e8c1f03da313438f839b06861dc417a894e911f1ff43fd873884fb0b4436a839f04fa1c248a0888e912b31b402b81e30ff21fec65187ff193a225400b80351632074c16b851d01aa20d4405888f167a31340f68c1f0daa0e7c13e4b3d8ff2225401b8b3d0ffa32843fd8ca30e3e488a44acc6d0ff21ff465087fb19461ffc64e8667081e102444a871f0e3a313464981ed183e1b5466b8b7b021e2f125bdc66b081e10340418081008603a244acc6d00ae078c3fe87f919421fec651866b0cce103c2068409112a2c64074804323fe2dec04085ff074207b4626834322f603d408091c2a2f7073c8bd51ff881e31b43fc8ab30ff6328c3ff8c9d0cce10240398c1f0daa37ec66b868903f60c1c5e2c1491a6648ec59e489598da1fe43fd8ca30ffe3274330840f080602fc44a81ed183e020c03f86d5008a37ec183819a912b1ffc3fc8c9d0a3a0b5c0e98c6d00ae078c3fe8ca10ff6328c3f78667081e1024626839b0686488c59e814901ea0be444a88971016203441a88ad10a603441f88bc523fe2dea5e2c0850ffa1fec3fc840f0316042c8e7873b178a06a46b752238ffa1fe465083430ff6328c1cd81e30b46488c17ac80b112a0bd2911c7fd0ff232841a187ef243b253c3b852138b4604ea857c6c5215d42d6335840f081a00d40754c6d8ffa1fe465087fb19461ffc64e8661081e100c6368c4d242648740f690b5183e2dec36a819f1bf6043c38e8c92a43b1ffc342921b8ffa1aa2909c7f918da313434287fd0ffe19842078403060e067c5bd90b50d51470e0a48b3ca16b1fe46368c4d0ff6328c3ff8c9d0cd6103c20681ed048e307c0758b35163132fe34287ff0ffa08cc3544c6d8d0a1ff43fc8ca10ff6328c176871f18da1ce46fd4c6d8ffa1fec17686850e72100c20687f90ffe32743fd8ca30daa307c14887fd19421c7c68286850ffe1ff43fc866b081e1034354824701d6336458c80c11a421b1415b86f698d71c7c6264c638cee42d42454c5d8832315e89581e6988721444b38844980b203c49b4bdb813e001a5d6c00f01d12d962068403052a011c1464b3582ea09a436a80590106340a586c7fd0ff21d82471c955100724e446946b1801e001a0d8c7ff0ffa1fec3fc87ef0cce19846378c6b18da200c62b85190b3e2eb490d8c63166a))) (q (ReplayFast.packedGroup 6 0x32e43fe8cb70e3e0bb46a8855d0e7535261a181cf0b46040409b4d2f909221f649c887c99ff07449024ca58ff61fe43ff8cb90bfe17dc5c6810f1951319e3fe87fb220530fe1f88139115e211e4a9884692cb19ac207840d014a03a245cc8af07e101a603487ff0ff22b6c1f5c007008a442a1f3c6830d4d06be3ff87f9236101a63fc87ff00d2319c03cc7fd0ffe19ac207840d01d200a401386ae80d301e43fc87ff00d22cfc3fe86670cc2102420181af11720f9c01782470d4e1a0434183ea902b1ffc3fc866b23421bea1f3c8b907ce203e3ff87fd0ff2103420486a70cf21a1467f86f68c8b498c12643e7917206bc3fc87ff163601e43fe8cb700d22cfc1a485a303a21fec65c87ef0cc2103c20484031a5e02140078645194a14446a48c3f01562f4c314880f07ce0b3c61991d3189e1c7c0808771171a25340cd8815029648ba407c7f90ffa1ffc65b8069167e0d242d181d100ae1fbc20483fb01a220dc407880d078a25926a4c7f90ffa1ffc65b8069167e0d242d181d100ae1fbc20483fb0592034441b880f101a0f0c4b2c95103621dbc3a083308c8b34bc007808511721fe43ff8069167e2c6c4b281af0ffa32dc1a485a303a2015c3fd8cb90fde199c05680af17a630fc1e482c9101e034406686450a2e04c413e81b92372216c65488150e3a25343b8480f8ff21ff43ff8cb70692168c0e887fb19721fbc204883710722034407895111621dc41f8871f073e313c8e98c329a5f1fe43ff8069167e2c6c45c89650cce19ac24180010cb2103420483fb1a5e141c8d084c9041a0b0403f8285049934be45c87f90ffe313637d8b198ffe1fe420683fb041a0b0436286f492cb00043ff87f915b61ff432c840f081a10241fd8011002607241268bd30d0a49b43538cad2346048c65280891a1522e63fc87ff163600040348b3f03a2015c56d8be100320b4c45c8c1f12ca203441b80d5019a14440428ca5234649824b2c2d300321fe43fe87ff196e0d242d181d10fde211c43d895102722594114876f03fa1d04626496580021ffc3fc8adb0cb2103c1fd91a30022329466281c901122f4a45cc7f90ffe2c6c5f082d300d22cfc00c81af00f21ff465b83490b46074402b8659081e10241fd8009001a002c0e48bd31172035441b880d108e2c6409c48b98ff21ffc0348b3f0ffa19ac33386610cb2102420185170a2209f4652850709921aa4340868507d70c4c2b68c4f020a32a20d7cd2f00f31fe43fe87ff196e01a459f83490b46015c3fd8cb90812100c07a807907d60e841cd839f171a313c619818b021e4644039827d1636145c6908017003600646468be123a6473434e8013219101e607a87f90ffa1ffc65b8069167e0d242d180570ff632e43f7840f12ca192c2ff85f70bf62e34654827d0316043c03c8075189e30cc58d871f059e22e48e78bd3035e1dc2690c1d1027603544238953106d06be0e8895112ae20344088837115e212c06883f1035e04da45cc7fb0ff21ffc65c87fd196e043c627871f167e199c00880092372323445c801b19b125963fc87fd0ffe32dc0348b3f0692168c3f789650022003c690876f0ee21d0438b8c4d24d5348607a87f90ffa1ffc65b8069167e0d242d181d100ae1fec65c8659081e10241fd894f12ae202c40888511096492409b8b8d031607145e98b1982422c6268ecca9021e313a626c7ff0ff2199c32c840907f616341988cad024a06c24b2c0f50ff21ff43ff8cb700d22cfc2d181d100ae1fbc33586610cb2103c1fd81c917a649946268965024632b49368507194a34d469085350ab632cc268827d090e491c6fa8d1d23a22eb40448b8d00e62c6a690c0690ff61fe43ff8cb90ffa32dc65481130e3a062c6b781a31a4134d63358661244643d434384d092cb03d43fc87fd0ffe32dc0348b3f0692168c0e880570ff632e43f786610cb2352409b926b108a1c5c405885112ca49243df8b8d0f06062c2f48d350b8e32ca626c7f90ffe19641fd840f03922f4c07a87fd196e01a459f83490b4607443fd8cb90fde3134264920f195a048c6858137108a211c405880d24ae22bc5c6818b00f201d469a8c33163606a416783f0a41f1fe43ff865907f6103c0e48bd301ea1ff465b8069167e0d242d187ef0cce49b42c6874124ce1c5c2ae876d241e32a247cc81111f1499e32c86670ff21ffc0348b3f07f6103c0e48bd324da16343a080f500021ff465b83490b46074402b87fb19721fbc335926b024206c4933853b24de46841078015002e04ec92a88450e3e49a2937c6c3094949b63ff87f90cd6103c2068447001a111465280e9191a2c6c00d8089198931363fc87ff0cb20fec20781c917a601a459f8c4d24d6048c656800124ce1b0c251526b81ea1fe43fe87ff196e01a459f83490b46074402b87fb1972354409b871d0e3e21146549269989e202c087885124922e32933c7f90ffe19641fd840f03922f4c3fd8cb90ffa32dc29a85e319521c746b78d2103463542932c7f90ffe19641fd840f03922f4c3fd8cb90ffa32dc335861f0c5218946598ca5195a111c28385350bc612446548c4d0e3a35bc0d58d20a4c71a1435352618ff21ffc335840d081e03a458d86670cb2144428d8517194a323413e85070992120a643c7fb0ff21ffc65c87fd196e1c7438f8ca9021a313a44cc9731131) (q (ReplayFast.packedGroup 6 0x19ac330840f081a100c6a880530096014407382f9033e15ac13e880b8ff210342018d0305221cec575805f16091cee02d805d16b115ae33080530cd6135a17cc66b0cc2135c91140698ffe1fe43358661081e10342018adb00d20be45c6819f033a15ac448916d24461cec006800700964964073846b00751cee20180690cc2103c3fc87ff05f22e340cf88912446067456d866b0e76001c02984d68e771fe43fe87ff196e100c0348661081e0be45c6819f01ea225c448916d167e07442b580170fde168c92a87410cce196420483fb00160cc42c691908ad7224442880690ff21ffc17c8b8d08061984207819f0ff61ff4335880b0e7615ac26d480b8ffe1fe420180690cc2103c17c8b8d033e043c6548ca50ffa32dc8b68b3f0692168c428889701ea1fbc33584db0826152c47a880b2439224644b8dd890a31fe43ff866b081a103c03480eb1636225c330840305f22e340cf86670812488c66c885117c2006492f485180d2103c3fc87ff112e19ac20680eb163622444284897880601a4330840f0ff21ffc17c8b8d033e1fec65c87fd196e1c7438f8d1c912319840348403081e1fe43ff82f9171a067c9118d0504fa10346fd8295097607bc6f5855b0859214613e80690ffe1fe46198bad221d0be603487fb0ff21ffc65c87fd196e19ac207840d0812100c1fd889105f203ac8be8b1b167e214413e805b198604c400c8ce117c2488c682871f189e225c4b4cbad1a05225e206840324292146335806918c2198426b42f998c21fe43ff80690cd6198400b896919520be44288bc50ab2134a428c1cf0ff61fe43ff8cb90bfe0e8400b896919522f4c428818700d22b6c335840f081a100c02d805f163630cc073800923450be63fd87f90ffe32e42ff83a1002e25a46548bd305f22cfc3fe8cb70b460d2440680f50202313c2048403061921463fc87ff002e25a465482f9167e1fec65c85ff07422f4c3fe8cb70b460d244068101189e03d4204840310a21c5c186485190a2202c4a787f90ffe005c4b48ca905f22cfc3fe8cb70b460d2488148119ad612dc674480d839e310a17ccbd318c21fec3fc87ff19720e842ff81cf00d21ff465b87ef0cd6199c330840f081a10242018145190e043407a8c4f030a214c42b880d1022225c4b682f90f86078c14a8d4897a7318403487ff0ff219ac33386610cb2103c20483fb029607145e98151196632b459f8145190e34d42ad8d051bd637dc26984b104f925a663087fb0ff21ffc65c83a10bfe1ff465b87ef0cce198432c840f08120fec38e859b23a6052c0e28bd302a232cc2f487830f7e25a440688f7236215228e9c7f90ffa1ffc65b859b0ff632e438e8c61074217fc0e780690fde19ac3338661081e10248e78b3f028a03d40c2885310ae203440888f712da152c3e1841309a609f491184bb1a09473e2cd81cf0692040c621c13b188606126b7c0891a3d31863fc87ff18c235bc2f18cb29adf16ec630805302ea05c42dd8d6f18c2014c0ba87ff0ff22b6c32c840f08060fec1c1915502da072405680069adf16ec3fd87f90d8e1eaa630c7f90ffe01a433586670cc2103c2048c61239e2cfc0a28c871ade488c60f84daa39f22443fc87ff07f6196420781c502362f4a656c7f90ffe0fec32c8891081e07145e981230a6a32b2633c403081a0a2c13e8bad1af931860788890983f1a1c633489180d233946a687f90ffe01a4201840d11220a5461982791a71224660f8891101623d43fd87f90ffe32e42ff80690ffa32dc33586670cc2103c2048c6109b6104c20f8ca90e3a166c2a591b181ea040c0a28b3e98c3318460f827d00d2339403487ff0ff22b6c335840f081a100c02d805f163630cc0738029234747d41484d518cd61984206840300a2014c1488d4989ae2eb413e4c1f98c2091c60f4c8d809e001a17cc71f06860be2630c7ff0ff222444058c61195221446a88d490ff21ffc20784090cce03d40a48b3f0202313c335840d00d203ac58d8c8d183e468c0f68059186535463fc87ff0cd61034207806901d62c6c3fd8cb90bfe073c330924900b62f1426d841f191a156c3fc87ff0cd61034207806901d62c6c33384090292331c00d8b3e98c31fe43ff866b081a103c03480eb163623d442887fb197217fc0e787fd196e198438e859b1aa249242a5805b082631826a8c7ff0ff2199c207840901ea040c6a851a38ff21ffc335840d081e01a40758b1b0ff632e41d085ff039e199c2048189198603d400d8d5182922cfa6a4c7f90ffe19ac206840f00d203ac58d8891101621443fd8cb9074217fc0e78d49083e09f402d9109030d35263fc87ff0cd61034207806901d62c6c3308ce500b6318626d8bc491231fec3fc87ff19720e840e780690ffa32dc3f7866b0cce1984207840d108a253c6a48c4f18c22cfc2d18349027204dc00b80f5020603ac6548b1b0032006c5f08c8d2346078c0f68c3300b222446a8856c91230b3c209841f04fa145c44851a38fde102420183131aa31c5c3b84c618ff21ffc6a48c4f129e2b6c3fe8cb70ff6199c207840d0812100c1fd814522fa321c0868d511952488c2cd91a3068e2f84015800718c249728d1c40f0812199c0a28c870ff21ff43ff8cb722071fbc3b84d498ff21ff43ff8cb7108a352459f910323ed464665687490361440e3fd87f90ffe) (ReplayFast.packedGroup 6 0x24e44aa884b0ffa32ec3f78c6117c600dc1238b430b4604ec3b880f51789321603487ef0e0d318602b87fb0ff219ac330840d080608ac0f184db052a328c02e8c3696a3126423e8079189e01a43f78b50988700bc3fd87f915c2103c335840d01ce310c6309141186d31863fc87fb194601a436b8dd298871fec3fc8ae11885193608185f919fd01e600b809d0ff61fe43fe8cbb00d2103c33586670cc21034326864b0a3a145458e8ca301ce00d4019807700ea015c5f18b43186e2e3c1a3839d19fe040c03c4c4f80d21fec3fc82d505ae2f8c01a8b1c978b02743fd87f90ffa32ec33386610812100c189856d18a21c8465544998ff21fec24c802f15c21ffc3fe86af047a00ec003866b081a103c07387ff0ff219641fd8049008e2c6628382c10df512663fd87f90cb20fec20781c917aa00bc57087ff0ffa1abc11e824700622c740038499101f343c01787fb0ff22b840038b65186e347c13c827119ba011c68944998ff61fe43358659081a0fec0448087194e31042838055058101e607a856d195500be3fd87f90cb20fec207849903922f540e6800d002e01a43fe802f191e14643ff87ef00f21abc58e802b05ae2d0c38387fb0ff21ff465d83490b3e01a428c87ef0cce196449b893b1272245c4aa884911aa1dbc09c84610e8215e46424499805e027e3ff87fd101e1aba017c7ff0ff61fe43358659013e2c7424c84dd0886141c0178b19234100be24c844300d21fe43fd809f163a147416b81d30ffa32ec3f7840f0cce19641fd8017005e00b40e48be316862f541a385a30e0e24dc49c895510921dbc09c8741190d2c6614b809f0ffe1ff43358667081a10241fd84830d061aa4106824d05822c645e28c4f2236332c0608cf0989f33540608d00978b000414284c900fd2c6668d911b1a2125463fc87ff0df512663fd87f9194e126404f8b1d0ffe103c333865908120fec0a381c916862f540448cc500321bec58c8be2893301a428787f90ff6027c58e82d703a61fbc207865907f6005c0e48bd501121c1c0698497927606be48b883a813f103c335840d21e502763fd87f90ffa32ec03487ef0e2e12640d791f716860d242d1877112a2254c49a809d00f2335c58e409d892e015c3fd87f90ffa32ec38b8499035e47dc5a183490fde168c3b8895112a624d441b81d100d2021443f8b1d013a027c6208ca70596143c383487f85ae147406844978ff21fec0d78497163a01a416b87ef0ff61fe43fe8cbb0e2e12648fb8b430692168c3b8895112a624d46504497881e19ac20680eb0012039a0d7c68109321c5c3fd87f90ffa32ec3ff87ef081e198420181af189e2f140cf8b8f092e2d0c1a485a30ee225444a9883710fe42d4354487f839e005c03487fb0ff210342018b1d00720b5c28e824718c2035224bc7fb0ff2100c24c8661081e2f140cf8b8f039e06bc627847d002e1a043fe8cbb15c219ac0198037163a2f8c39b8347000e21fc02d8ca3092e46da43fc0690a3a0b5c3358661081a100c06a883b122e21fc11581e3052a136c4b44bc5835e313c00b87fb0ff201a43f7805719122d0c0198b1d03a60b5c28e80d5178a20ea644c057035e005c38b87fb0ff21ff465d80690fde07441a485a30ee225444a988371912489458e4c898ffa06bc62786810ffe00d43544c87824632162c68cb098c3016414a8c36835f313c3fd87f90ffa32ec38b840f08121264333814916860d243f785a30ee225444a9891103a21a0457080690cc2100c63081af190a1104653850f0e6e14d465a80070c360114328819b0be62e3a642cc61035e1fe43fd868115c2198432c867f000e14f402480450d8217a2630cc4f0cce19ac60f8482989f1ff434087ff0d4d310e0358006897b17bc25e4c338ff61fe4570800697c30d1c1a48be3006e2d0a5e9c5e30945126634090f4892f1fec3fc840f0cc2196420183fb00aa013c24b80530702071c0ce8c8909322e3a5e8c6810cfd17264b989030b9123ae4b988eb09d5216e365867e90731ffc3fe866b0cb2141c22186a687cb074c044862901a220cc41c89731272216c42a81b707ca06025e2c91716a324ec38348cb8d12232a0d7c7fd0ff606bc9118bc50d0e48024b4c96904f906be2018661081e067c0d74b1b88d610a20d7cb51221606bc32c840f07f6307c5e2827d175a340c6f384b11bea178c0b68b1b03912f163358b8d8cc2136a59fc7fb0ff2327459f8cb096a306bc206840316a249325c5c1d10692168c09b92530ee12dd64b68857922e215a5acc7ff24352d460f081af000d2cfe0928d52915b485c45648f591ea2e2c5ba815d16a123d647a8bbb02a2321258dc7fd0ff619ac33084f9093e129433c844b0e6e2bae20f84da85f335946f0836f1b5d06be2068403035e013414882f890270a5c37d473b9026219224cc7f911ea359217cc1af0cc2100c20782f9033a0134027866b0cc2103c20684d704fa202c5d680eb013237d4681844b096211ac6f341af8cc2100c20782f9033a19ac20680e7035e1cec02a880b092612642b5480b84fa2eb4405473b8cd6103420780e70cc2100c0ce87f909ae09f49118bad1636340c39d8aea963735b468181771a652c161a38891a28e1c220d7c89104b606ba47ac157029e2f4244bc6870cfd22462068403052121461b782548ad71ffc3fc86f485f3)))) (q (q (ReplayFast.packedGroup 6 0x149c301866e8e0f1fdc3834b5183b207225a1c52f01cd1c1616587048e6b1cd430587d0833f075c0cf4b3f87421f0258ed22b108525a63418c8a92a30d4404f49378b4e18d4290866e91fb1a7c350803c8983105428984c0915b194491f81b890770e6c3f982c50db2475c456883a91a71e3c7ed4881839e0e4c0ab818490cb06d42e5923910c921e62cb8123026d212e0e9805b0bfa062241ec1cf073a01640c4483b8fe617dc39187c2901f0bcc79c46458aba14ea24cc3490b460c4e328923d026d027e2d58144805f00bc1898009013e01346194313805e027c02687fb0ff22b840038313005e1ffc3fe866b0cce10342048011001e120c32286ae813f0c4c017866b0cce126400480110906027a24cc499005e010c61944998cc219ac189880f09a600bc0278499001230ca407c02f093200243fd87f915c2103c330840d0806328c1488c3712d2017c5c791df033912663fd87f9081e19ac206840301d62c7424c82910ff21fec6518c3700ba25a224cc66b171a0c4e017840f0cd6198420684030626010c025804d009e067424c80eb0e1319ac330840d08060a4426b880a89331a0c23e84d708510c4e3fd87f915c20c4c00343e78d2221e410343e58ab6045a189c7f90ff6103c204802f0cce00240a38b43001e01e432c83fb065231bc6a281251962441c2c6427b89ae109a04ec2b104cd01e63ff87fd00db11a41f3402f805e01e4407406998ae106a017c06d081e199c204802f08e6051c034406f808e001a034c7fb0ff22d0c3fc87fb0cd61034207806d005e11cc0748b1d0cb210241fd81c917aa021c0448c41194e110465891eb02462cfc6648c6f00320cc41058be2805f0f9403487fb0ff2323c28c87fd1976167c036842f08c2235448b895700f202743ff87ef0812100c3538683005e0c4c5e2924518a100be3fe87ff00da00bc3fd87f9089a1abc0348c8f0a3232ec2cf842f08c2234c49c884911aa245c49d88b3013a103c333865908120fec07a81c917aa07342c5806f19b2051c66d8b430ed204ea037c7fb0ff219641fd840f03922f540e68079005e1ff465d8ae100d21fbc204823d000e2d941988c3718de0b4419e83c50e120fc45d6827b073a09dc6518b8f00de33b21f2c7fb0ff2323c207866b0cce1034204801701d22c7400d8147168501e624c87f90ff619ac206840f00f203a458e81d307ca03d4036842f0cce196420483fb028e07245a18bd5003600646478be31076110465389510112342c090919918dd20ee3fd87f90ffa32ec2d1834908120fec65881230c4a04dc421897311fa16043a08c9d18de32fc198449980f21fec3fc87fd1976103c3338409028e2d0c2d1834900d21fe43fd866b081a103c03c80e9163a147416b81d307ca03d409d8d211096245c49d80690ff21fec335840d081e01e40748b1d0a3a0b5c036802f0fde1c2424c8469107501e61f280f503c61fec3fc87fd1976005c24c8c4f00f200d40198be316860d1c41e81d10b4634bc09d483b80ae1fec3fc8ae10cd6198441d84db171e016c65140798ff21fec58e81d3093201b42358079189e005c1f280f503c61ff465d80690fde1c1c49b893d127222dc4248881107a2f8c01b8b430692484a41ec347045512663ff87fd24c50f9603687fb0ff21ff43ff840f0cd610341f28b1d01d211cc93143e580da0f9423983e5017e00bc123803c87d743546f643e5805e1fec3fc8ae107d61fe43fd840f0812199c0a48b4303c602743308403033e0f945c78103020232ac628856d0d16126402c8c3703da2d6224cc4130ff61fe43fe8cbb00d210241fd8cc3107a00646478be3083e46044b4406d96a21ffc3fe86830d4e1ffc3fc87fb0cd61034207849901d22c745f08b510d061ff463586a900da01a428e82d719761fbc333865908062054857870704160a2c49b8c6f186e24e419e8c6712aa46e4655859b0ede1d0487f4c6b96a2103424c86830ffe1ff42048c43849a1aa25f0c7f90ff619ac206802f15c21ffc32c83fb197e205416086c50dea48a42834b5180da19ac24c87ff0ffa199c24192630cd61fec3fc866109b631ac65143e599c2331c0608d0880db00bc3fd87f915c2103c32c83fb00da2f845ea406d805e1fec3fc8ae123862d4407a87fb0ff201b45c7805700d219ac206840f093203a458e851d05ae19642838ca722120f925a8c7fb0ff201b45c780570cd61034207849901d22c743fe8cbb00d2199c32c840902922d0c6218413107a323c3418c8500322f8c5a88d091a62021c0448ca72236141c69390af197e4452642c4990ff21fec335840d081e03a458e806d171e310c33380690ffa32ec02b840902922d0c209883d191e1a0c3ff8cc716a21aa241ec5a30a3a0b5c0e9801b01aa118c41e8c61916e235a621c7f90ff6103c204866702922d0c04e866b0cc2120c2b68c8f1956006c0818cc680db00bc3fd87f915c2310c5ea806d000d310e01787fb0ff22b84207865907f62f868f481c680db1fe43fd866b081a103c24c80e9163a01a432c804900da01bc2838c371946329c36b8d6e96a303d404e87fb0ff210242018b8f020604046558c51083e0c4c0f680829077103c3308403033a354400344998ff61fe43fe8cbb09322f8424c8c4f08fa01e43fc87fb18862c740e9801716a2245c41d80d5190a24f445b8881126e) (q (ReplayFast.packedGroup 6 0x133e267842ca27312dc88ac0c100c9443e2578cd6a21313743aa91038fae1bf287fc315042d43e685f91011add43d6413888aa1e70af410950df8896114420c50c9a17e237448890c384a6122c36f8297198942f610b8215052e086485e50c188a2137422550bd84a642ee88881e6a1571f143d74df784a61b7c14b86ff0df137d637c86f5052e1f5c1298751129622226f6c86f111635ba6edc4af1bb3439c2454db5917a24443704daf91b223848808d91901235be0f38d6b84a6354e10c82970425354648e89470ea535263608cb09a6b0e941484d33922a25ea697c7b30dfe1b6a693c273096e1b8268ec48b08a2346e25384289963077489c4ca1808a062c0b84c8b896e122a633c6ff0dbd2f8e3608cb10dfa16ec6334be185da07aa5c5c4e7087d2cfe0c58118960b30144864709849e1c22426c5a1109921960e6886492e70b545824967839e47424aec1cf2325256e0e791d492a70f048e4494980a632824a0c51b17c112660e88498927f0d3c8df464d8b3a193249cc5f9239d24be3f992109253073c8a6492380a6322a48cc59d17c51c163fb8704828f0d6c0a349178fea2e2a43cc1d110f113062fa84c092171fcc59f49078fea487a45bc1cf24911dc63fa87708edf1fd43b7476b8fea1daa0c3c1cf030d06160e781848303073c0c04183839e060a0c4c1cf03111f763f887dc8fbf1fc43ef47db8fe21f6a066c1d30199033e0e980ce8edb1fd43b640d583a60352068c1d301a11c0e3fb87028e031fdc380413b83a204ea09bc1d1026d04d60e881348273074409c47bf8fe61efa3e1c7f30f851f063f987c0908322dc42048a7916e229a42cc8b710b1235648b89069153245c46a4863922e218a414c8a910512076454881c904f242c413481b9216206a478c93911e1239649c88e491ff254c47f48f792a623da468c95311a103ce4b380f2920b259c48248a192ce2282481c97312050d2e497834a922724bc4a04911929224a2411c949104520664ae8818921f256c49f4677924619da328c9190ca1243648986509167244432848b1921e194244ec90d0ca10fc645983f0913722c41f8434b91360d2a41fc89d069503ce41f80f29083210407941b5839a06d20dbc1cd036d06ce0e681b281a7074c06941b9839a06e25a8c63916a12d963178b649a231a4410447358ff61cd25c6c7fb17192f160ed8bc49687076c5a1409f83b2027a684c1dd237921fe0e9887e910317cc4404d018fee4882670c5ad2371337629391b699b30d548ba40eb83b603aa072c1db01c9038e0ed80e281d3076c074419b83ae066a073c1db01cd06660eb8198833b075c0ce41c983aa07220e2c1d5038909860f0826084bf078412f4cd78d7e123266ac7f7215505260ec8148828707640a1414583b20512109c1df04251f563fd87d4842b077c10a421783be085a108c1df04211e063fe878083ef07740fb41f983ba07e20fac1dd03e907ee0ee81fa838707540e141c783aa071a132c1e104c9099e0f0826684c7078413147ed8ff21fb23e9c7fb0fa51f463fd87d08f9f1fec3e747cd8ff61f325c7c1db171d25460ec8950999701548aa4cc998ae36d2457c22907e222bc43dc95310f5331e3d987ae998b1bfc26e86f8916b0fc4328919b1169330e1388ca291570fc41b8889f115532ee18f8f62997322ac1f84cb787e222dc45a4cb58a0600442274cb38086035c03f4cb18d821ec2656c6bb0d7a1ad48354cab81ae02ca654c4af08312dee0f08b7a994f31b48644ca59262224e4b988929947219c0f3491b923619da04ec1e1009a0272650c4a502d202f2403c807091e16ec29e856f2185327686f848e993348cc21d4c97a46210620d8cc730361315e8579107221619ac3fc87ff0d8a1bd432c86f7056e141c2f18c56906322a4418482f921620ba630c69118c1323e2bc843e9917178c2524c698ff61fe42f087aa929724bc4a54961925e2582627c00d000d30ee1388254977b12bc87c4b13977a30ec0438b1290cf19dc8fc88668363313c61e87fb0362313c3c48c68991347ec20e4c878d76171c247495fa17a257a642c4dd102531ce6398d9098ef221c21f4c758bc614f2490c9210ced31ce6ed831f1a8931be886820698d71e243c3912698cf13742474c61a242082262bc6670cb2163429e4c55a21a0822492c9250ced247648e867698a315bc21f4c4f8ff606c4629878718a930f63ca878f005d302625390f696cf1fec13e8c770f0e31ca5aac6bf22c92cd66048b5500b62bda587ccf104e6368a384c4850cc2100c207819d0e1219ac26b87ff0ff619641fd83870bd2318461e8c4f10222c3c5b38c75166a31da408c4851022171c6204c4f8ffe1fec6274c3d98c219ac242866109ae1fec1288c57187a1e246284c61890a198432c85e90ff631844088c410b8e30ba630c4850cc219642f4866b09ae305c6284c57890a20441b78c40982f30243ca8c1698a3121433086590bd219ac26b8d071ae237fc85d8273181205745cb4c4f98fe2db46418b35162120464088d6c985f302c3c48c2e9883341c25b8dfe986f326464b86d5182d30ce33b90c108752f8e0e78103068a04ea426c13b08c231844264be180360b3c02c8d2097ab1cc433f4bc585c6039a5d6c1730a7a18e40e441478056051a5c7c53105d603a25c6c3b50fa52d9628f91b296b3) (ReplayFast.packedGroup 6 0x1e0c3608cef1a36113c7b2856f063e08243aa82972205346e347891d2162247c46e90bf105a137490e848b091e0a7c89784b30412025418e831f02ba219630f886499df1a3c48f88dd1a35331e7b680ed1e51315614f8c54997b0a647f84be3a3f219dc26e88c121bd2c162f2853a915f155c29d42998f0609c414c84af09ca1a343478be31b3e366c36090c9237e21ac45e81eb03ce10742cc88af1116220c46f89270916123436f850d0c3617b45828cd4915f166419f84af04e20954129838f077a491416388d9115e122c246845b0c3617b445a4be38f0609c42578be310de21ac46088df217e244420c841d0916123412a82530dbe143430d85ed05961c1c498890302be172a5f1c271095e07ac0f38be31116220c46088df124e106420e848d0dc21b7c2cc80ff0bda1c8c66a854911f224ea5f1c27103d609541298be3000600443c186c117a23dcc07891d097c709c41298255095e1b048df84510896113426e84f10b06122c46c8927248a331c0e58cbd25051396257891f0cee246c46e89111182440424686e10dbe106420e81eb03ce17b41cd8723239d116644582ef9182237c20c90c109150a661388be31b3a0bbc347891f123a246c41190bf11ba2444880825504a60a5c1de829f05324a1c701845900123bfc76486c11e5d1166347891b220248bc48e8e4f0d823cbc71142ef97c6367400182ef2202246c3468d95206d0bbe5f18d9d000609c46778d971b2640dc360868d17a2247c33b903b217e2374488888704aa094c8618e09077a12cc2558ee700123dd471a8579191e07ac0f3843d09ca0e3c177822108b222d2797c31f0af24422796cf7701da3cba704c4e72232434c21f4d9d800609c4008800d1b3a1a3c48f90bf04a6365493c4d9da052365636091c897c709c45f18d9510de21ac88088df217e244448d82550d1a1a3c1b190371b42367436086832362129c21684290a9a11d47964d9597c609c46ca868f123e208c85f88dd1222095412983bd05324a1c7018e08a4e3123c869c56f24e13826347891f104623744888271217e095412983bd05324a1c14f829706c619dc443922f1c1216ec24784dd21a538263608e08a5131aac353928186ba1e02701c68304e209541b1922f049e1b048f191b1094e25a4214842d08ea11e42ad85591c0649ec796d283250136565f1902919df33bc4939289123533be67790bf251533be94686830d8209c4127825504a646c48d98363052e129c214842d08ea11e42a9902b0d1a19dc4438f2d0ad636543f3866f24f633ba946c8dd2517247c944c68d20554a1e13884b700ce019469381e709161b7c0e783a10a2208748a452858b4e16326cac6c11b2a1eb2704c7af0f661b7437f8e08a1a7390474f90d31de1382636082970df2137429e868f0ade10fc83d4e039c06477470452838ba2176c33752818f6214f431b927d0cdd49ee205840103ae076c1468082a4e7169c29c4f2d88a2137424785bb0a7a15bc21b902a9b2b1ecc37d86ff0db92f8e939927b04e2160c2c38be31116220c85f88df2202247c3478d1b1eea36546cc928108961374278848f0cde16ec29d85570aaa3cb48ee903aa50336646ca846d0cde1744076853b0aae3cb268dc68308d2112c26e8d1a97c71b04138825504a60d8c14b92810d1e247c48e891b11ba24444a3910123622f8c91784a70fae1d5418f8f8b12d23882940c3630b0e160c3609283089613c49428d951b324a02942c5870b0601e48c185350aa615643d787d5080219ba941c5870b061b04220846d08d215ac6ca92818cde17443d7860b0a7549fe18f8ec6a4fb154c29d527384e249ca93dc2710ade49ce900844f089a1374290847108e649ec44588df24e549ee12a825306c61b0427f850324f236546cc866f0ba214dc30587aea4f31a3c14f891b1c2a4404917527789ba113a93ac5590a7149ce24792718b7614f2936c90924d7229c1b842ff85fe1cf2934c23b0425499e86b8418a4cb09cc73f4c778cee139c63b50ffa1fe4422931c3f7080a0aac11b832d0421117622e9194a4c30aac92fc237042549760b681d7032619ba92cc82f1115495e23a84d6a1f3247c87c891aa4ab11f48c152538d0611a4214524d80264802924c41900ca491e41488c2a48b0ef488090d7124e07ac0f384190dbe0e3c19f82c70a32452291fc80904a511ae235842aa47b0d2445a523988d2112a917c21f03cd489628f8428994b329415151b184e246c2911c29f063e082262ac31f18a948863478208a43f16ec247521d89ba140c8fc8ee0a43742cc1295109918e251c884843ea42b13748815213a32e25da908c29f0411483e18e831911694816478890ca40311a422651f9895e318a8fbd1fb1951475e341918308521694304866ea3ab1aac353835d23a716a43c04d1b9a36122a8e8c38f077a363c6c68ee520620dc414d82ef114246ba8e7ccd50f7e485c49951c98d0619fa8dfc4af083246f686488bca373436424551b7923e0a7c85f8252a36709cc25b91b1998e468e2dd848ca3370a7c12951999a661f7a663c2550dc20d8c6635193846207d2870c4e721c2122a8c8c217042606ec8c0c34f06590df6602870686ef0ddc1be517d85fa08bc8bd51758d1607ea8b6c52b01d10df61be8410a2cb16dc08b5155860207ea8a6c7230dc1451e4a792170f7d))) (q (ReplayFast.packedGroup 6 0x49de009824ca4e3012c0e25125a24a122a619cdbf1b761c4c619524583be003c863523f980a25e2910c231243b002c109521b84de328a8e8d11703cd473e90d8204a37f48c421d4c97992e10ea8dec27d0f0e12325e1c3b9079a2f0c05881c8a36706640ce83ad022d46c62d885ab0a71468e30085e8a2330ec414851098026085a881c03706b6052287fc5ad0b4a112287cc911123d437e05e80b521a30b7407550c991ba122a861c82911c1430690b91ae9c1f0a7c7074fb3891a055c0334f9d87a60e027bbc56f1ecf14fc29c4f6584423ca60ee86c10d0a19fa791c56f1e4314fc29b4ecd8bca14f2764c3151a213b061d183809b3b12bc6ce4e518bca1ec2727c7a10a75388e1d582d90821383e48f891d217e42c4129826921a207da706c6630cda075c0ed84d100f9382625b84af1d3d37de2d881448843247c33b88dd110e10826f4ced308ae38326bfcef108ae384a6bbc4e7091534e611982129a3b1be417580b685fb091417e917a99df05d40334ceb91b2435c8624cd38a562f1265ec54521892f8e13481f696af09cc03248978d0a091c23986aa8ed309cc88a4751a47e23822edc31f24410a662578be28443088414c81df0e82176c007801300162d5c33b888711821d443b48e091dc2347470747699ece404c2578cbd19dd1d463608677110e247c46e88970ed2156c711853d0bca1d447918e091d811da629d8e4f1e51176e2ed82990d8208843b48cd30cee247444388c11a7216ec29d853d0a7e15bc6758e09218a3b8415e90fe9a73077c360867f0cee221c48f88dd091a123c25784dd2026382477082bd04261a5c37c4ceba18a404a669c1df16af1b043a0868d17a22d5c7118f670a7a32f62f280f11f652d5e29d85e51f6603c47b347698532077c6ca4751910e03bc7d98e091d99176e14c81df0d8208845e88f6d0ea214fc3b484af083a116445e88dd16ae122c29e84dd0b0615ac2258cbd052e095c1b187af0c16176c20087d48ed33db436081df239235dc6bc87691e4203b47b247698aae15442ed47518e820a6436081df17a243047b6926123920884242853b0a7216ec2e8856f0b06134466984af091a116446d88d9128e435c4938419083a1144225850301d21d4413482730ed2075c0418cea8ed314ec2f28b7f1a7203c46ac475185321b04110825504a61b841b182970f661eb410b87d723b20c543a88d371afe03b43b4892e99a735dc6bc8b7f8a7614e42c192828bb74a0c33785870a79139613890f8844309c414c81df0f061d04360867f0d062f44110800f00262dfc272891f11ba176c711853d0b7617942478cd309ce3b4c6f1c0f11d91176e5bf8677110e1d042ed8e091de12dfe36087410d1a176c29f8e231bc614f42f28cd28bb71b0413884850a7214ec2dd85e50bb61634332850719a612bc66b88d911c2249c4048df684430a64138822121f21b040ef8bd10e8237a45bf8e238d8214d42d2858d0ca61f9c70dc7b11beb1eac6f2c3a90fa92dfe5bf853c9bc709c425791bd08392dfe3a0868d16fe09c40ef86c10cfe1a0c6d785bb0bca123424784af09ba3f746f1855101de3d126f1c1df0d8219fc3418de51bc62f44941870b0df242f481d820b0d5d37a634682711b5e1b040ef867f0d0614ec2dd85e5091a12bc669cfdd01e23e625bfc6c103be19fc34184511c4641ea110c74105321b040ef8bd10cfe09c4110844b089a160c85e903b16fe08ec10586970dee1fa41964cd1875e1f525bfc2130d3b1bb43574221853209c40ef86c10cfe2f446d7874121823ddc5ab8f6d24c2114434e8e230426085414b831504a6220c880892708e20a6436081df17a219fc3418271044233425abc5bb0a6a49dc247422184e2079c11081eb0532077c360867f0d2a11c45e88683049e14f42b78587088215ac6fa8cd323ba0bc438f86e10dba349c25984ab0e0e24ec42b818916ae18343058b7f090e2e225abc66f0802075c14687d516ad334e6f48f9d0cde22bc0768f4899a3334c6688e512506477429e8e1b0b0e155c33750c188e608f4225844d042608542c186ed0d5e40ee1a987809eef09c46d7903b1eed3b9e773807ca07709c485e8f6d03be1b0433f84710d3a084c15d86c10a7614e4220856b2506101c1964f77889613747baceff091d3db62788f2f88da112a794c53b0a72109c2ed92849dff16ec29d4e4f894e468a71ac5550a75388e13891be9a3b115c6544cbd84261a8c37c442189ce108262ac80510d510de215842d0a7614e42d38e22866729e4197c33307ea0cba210cd1d08750a6665e868f123e237414c84af091a16ec3478677118233ba14cc299200a32f414c8c550d1e247c85f88dd1222393c73f868f0cee221c127891f11ba108448e86c10d0610a4253848d0b7614f42b78cbb21621a3c71a8d1088431b048f18451086e10f426e856f0a7214f42a9854d083e10842ed927b0cfe19bc002852d0a5e1be403f807d05b23b9e1d8828c98ab315414c90069c9f1b048d94e35852e4422711c5db16b110de2289271086d315665e868f18aa380e2578d9f923e19dc46e88c11b3b12346cbc5bb19df14ec29f841c98ab32f4347829919de00446cb8ee118aa3d926cbc2991b2e32f26cdc5590855365e67786c11b27000c8e44d1b88da11c4941853d0a76161c2aa866e99df1a3c48e89472162) (q (ReplayFast.packedGroup 6 0x1ffc3fd87f90ea2308c6138c250da633ca1f2cdd1040642f4106cd7b09ce343a101c0af0ffe1ff4206840908060fec10183e507ce315c6c4800f04190f9e05787ff0ffa1aa400880af0ffe1fe441c8c4c87cb02bc3ff87fd0ff21aa435383e50022110c62643e5815e1ffc3fe86a708a21aa410c820318ae332469e82f91b7a47ac586856f062a0f9a17cc579063e0f9a101c2030022093c8f080af0ffe1fe461b4203902a2d9c1348dd10d7e02bc3ff87fd0ff2312c00482f9052e094c44290b107ca36843548219040a080c34783151be10f9613486bf04a6221485886670812457c1278403081a0a3405787ff0ffa19ac1fd86a90d4e08640f68483188634ec07683e51a490be662580090cce10248af80af102a093c201840d16ce0a346e887ff0ffa1fe43358c6b0dee1bec36080ad05f223246428d470d521a9c0f6848301da0f946984c85815e1ffc3fe86a708a2323c348843a85f3093c5b382691ba21afc85f88dd04aa32141b185bb23de0be2647c24f080610341468269015e1ffc3fe87fb1b521aa40f687391b4a1c4c952868d220e369a635c7ff0ff24a8a625c815049e312a40ac24f080610345b38cbf05190836354820d1029312e20683fb18370b0440a4b678cd6306c00480110cce02bc3ff87fd16ce1a9c241800f03f6441c33386590812100c2c68539183e156c1864c438d22081260dc0af049e1ffc3fc8c1b23c230de41c86fa96cf02bc3ff87fd081a10245b3800f0012310a5b3c0af0ffe1ff460d8b670d51306e12780af0ffe1ff420683fb102a0b0410686a897a71a346474bc3815e35f259ac7150ced2596364927885a3431c85a41659906053c5c440af82ca374416880af008e059433c866b0cc22cd48b8828512ca099259ac6790ffe1fe40578c570dea1ff459a844316ce1aba4b2c2d1015e011c62b86790ffe1fe437b86f50cf609646a28c4f12c92cd605782d1008e2f4a3f7c5c706de44a2057c2d1221619ec8f486790ffe1fe437b86f502ca19ac32c91e1015e141a168c6790ff20b443fd911e881f1ffc3fd8c3685a30b443418cfa85a3100c2068685052a0594335866109ae1fe433c87ff0dea13743fe87fb08120fec20782d11bfe361468386b704f2122c60e8c1b166a2362168c71702ca19ac33084d704fa19e43ff87f90dee0a5c37a84dd0d761c4c16887b518d636e462b90af1b46318c34792a685a30594335866109ae09f4201840d052a19e43ff87f90dee1bd43fe87fb0fde19642048c9b183a327c1688ced056e039c58b81d30a3a0c2c3838c4b127a0d0c1cb8bc3196d103e342840f0d761fe433c87ff0dea137434186811bf636046f58d0504f2122c46c910121ae079c20c84512485340e139875099f71034204840307f6340c25b8cfb095e340e6f384b11a0535362578c5c9a8b011c03f4d0d83ce122c685c8df10dd33ce6358dfe99d312c46314ce59bf609c46dd4c478e42311a634c3470ee12eee8cb88b2975b01140c5808096cf1034204800d24ed2cd638f920c893737f41388d828927244436f440f8d0238020b2c493166a476c207849b0cf205942068403010a2d9c5d6929917761a141464bd38cf6001a5ddc67b0cd6103403f82f501d12eb633c87ff0ff21bda59ac67902ca083c634840307f6124c5b3838705f2103420182910cd602140738661033a2eb40788d6d19d22cd46ae4bad881a100c1488d4d1a7a339459ac27316692d9e33c929518ad124e33c8165041e3432207c67902ca083c8ed84dd18d2100c1fd84a3009e012402a838709ee205414b82f9081e3514685440f9b7236fc6798b670d0612ec6d8420f80a62f4a0b2d1db177613f433591db092214f4249867b0cf21ffc3fe87f9081e199c32c83fb03922eb40b68165088e315c2c691a10ec2083c94c4bbba3b6124426e867918d21ffc3fd87f90cd6196420183fb038a4b2462b838705f2343404291a1052e35146df8d5d1a7a068c5dd4d459a8a37fc6aa8d710d72068c6b2c25724b202526a2cd450d7a095c442911d012a068c6b24d0da3b6342e68591db09fa03c46864d0b89fa342a5d2cbb1174a04945924bbb97662ee43c38bbaa59319e494a52c780aa0992962c05504cd4b0e02484c909414b0600d8d20a57f136c251512589ce4492893c297224d4af60ee90c6a577156c29c51e38d82478a95cc01308994ade14281f69afb45dc36092970ffe1fe43608d7d0de94ad61e687de9afb1ffc3fc840d07f6140c36082c10ded35d6206840908060fec6ff8d8504e236fa676cd7d256a35d41398ceca56b09c413c8cf2a563002c95852b3929a25c43ee52b1846200fa957c19f02d545de0f09176a4b7073c1ce805f24b54ab60da873b0ca14aae00491dea55314d439b52a7a1aa37f28abc1e122ad4a9635d8925123e202446e8c3d987a32163ff87f904a6321424752a389ba1bea950c00d0079449e35f87fb0ff21eac3d685bb06c6449a94fc23103ed4a7617981e8a53709bc8ee47518d7e1d4424552998ffe1fe420683fb058213f437a529783be19fa94ac7ff0ff213dc37a529384d2079a444c96111114a461968214a17742ec12a527b83ce21bc93d886aa51f485c458528d9a02125c43f528b980a2152943d1fb08354a169428754a1db43b444552859296248293dc8df217e123c61ecc3d04a949e6028837f04cd) (ReplayFast.packedGroup 6 0xf6462bc639039131360238294982f1b141598c4b182e31061e981c8982f1b141598c4b182e099c1ec8c40989718f431f86fc988301440e34c3d8d964b1a61bc887183130ce17083a5071530be2a2841a984f08cc3564c1f801e307a612c1db03b2002c11880389847076c0ea8c1f856202ca60dc38302d53066346843c982f0acc1338001042d300e31c81c297cf16945e1c63508192e562f084a296ff12bc2454b7387a618cc0b481c496cf0ec40cd4b598dea029437b4b198eb640ea587c6c117a12c361dd8337235d25162ff805f0db2061c5ba87c09287016c0c149378c6e0f6c3ae87ec911f1ae4129485b85d603aa41cc5b70289205634a86e70cfd204e5e887d4902309cc5ab90f504a5202e33d86a88fff178429d47fd808e098c1e882648ff70f7c37a47f98c0e183429d47438c06182429d4709810201f417180e88cdf19740cb866b8aae0464089835722bd00860108e22886f008421b46678042346a330c02123ad1966010925c8ad700845bf449b80424a0a1bbc02106ed110e0108b58882f008449b441180424692207c02123811036010866e87170084208438986de3c52188c38907e60e2a187c31107fa0c3a204c4a709ba12821fdc165179d02be0a88b728043008405783fb0807078442d43fb804202bc3ff87f90d861bdc33f81df25310fae460894287cf1ca49048944814f18ac1e691c4804300840538de087cb17940b642d1968a2e6c0ab8b94814f2f0c053427d8cfa1eac0b487ac8417035c01d420381da06120d8c18700f321fc017d23b10a9008605380af0ffe1ff435386a908e610342048021049a42bc6e88dd3040612bc0d880210cd61984053807909a21fec2068403051a00bc60e820b21aa126a105c1b1014e43546de42038362029c03c83ea83631ff43ff80af0d52103435380a708e61024010824d1ba6086403c8dd10d76080c0d88d79215e36c413881e710d636bc85f8c3c83631c543fe87ff015e1a9c0538dd30cd6198403c84d108a2374435d87fb095e09f40d88c9f0e8647f20d8c0a70ffa1ffc05786a9081a1a9c239840900420934857802f80421ff43ff80af0d52103435380a708e610241268dd11ba612bc3da802f0cd6198403c84d104fa1e1c22886bb04061fec201828d081e1cdc29f8535082e113c45e84dd219100be05787ff0ffa1a9c22886a90432360462e90af19c900866e980af0ffe1ff435384511ba21aec65f81b100421c54017820b0f6a3694654868f23f5082e3358661014e01e42688dd1095e09f438a80af0ffe1ff435384510d761fec64f874323ed00be38a87fd0ffe02bc35482190d4e029c03c8dd10d761fec3fc8deb1b321ed4347802f123a21d48588297040e1bec3a6874704150086053807907d637440538079015e1ffc3fe86a70d520864228866b0cc213446e98021014e02bc3ff87fd0d4e11cc86a8cda804312bc35d8ca9117622f440c88dd004600848de87ff0ffa1fec64d82d1193d08361a485a304190b461a485a30a3a0b5c106c76f0e0e30144aa41b19ba6029c65f91ff161a19ac330807909a202bc3ff87fd0d4e11cc20684090d5246a43c182031ba21fec32c840307f6083433f81ed0d8a0e0c0d885e923d231cc67d8c5918b61b5460141b1a3fe2c340d8420d815e223a105c441195d01be0f0806e81530dbc12b40a7814e02a410540a7814e07f462b87ff0ff219ac32c840d07f62c62105cc570806103414680a703fa02bc6e887ff0ffa19ac3308409010a083435486a70416093400b847d09a232cc67d8ced17ce2bec60c82cb0a3a1c1c24b80d2841b478c0538dd1052e083405787ff0ffa1aa488d82191bde33246bd8df30d6e09c493d420d84061ffc3fc84dd0dea19f48ef910a841702bc3ff87fd081a102435486a7006a0932054d10b009607741018006814f315c6e887ff0ff219ac32c840d0812100c1fd820b09ba141c05386c1249e1bdc8938d88814f029c1f287fd0ffe02bc35482190cd61964105850709ba315c1018dd11b5236fc0ef8cbf0d7e361c8638c411a19029e1f280af0ffe1ff435386a90cd61964105850718ae080c20684030f06029c0ef8cbf05a20a3486391df0cd6198426b87831ba21fec32c840307f60e1c2f4819d1016305c4088c2e814f02bc3ff87fd0d4e1aa433586590416141c62b82031ba21034204840307f6362410681dd05a2431c0038291014e02a4025870887cb19ac32c820b0a0e315c1018dd1081a102420183fb07ca362458792bd04190f9662b81df197e431c676420b98ae080c6e8840d0812100c1fd820b1b1208340ee83e7161e431c1f243e784160fec2068c571836082c6e88da307ce12dc67883fb0812100c2068c571b1208340ee8203218d0f9e10587ff1ba20fec2048403081a315c6c4820d03ba1fe41f288131ba21afc10182531116237c66b856b0d8236a42e391df1ab50f961fd840d18ae306a106cda3015e1ffc3fe86a708a21aa410c840d081235cc126827108fa35346cc420b815e1ffc3fe86a708a21aa462b8dd10ff231b465f8ca70df615ac3608297057a082c3598761041a33246898dbd0d1a139c60f8c32841b19ac20680e918ae100c14681df1ba20f946768d75093608341388def1a3e1a3427391250fde129c8f3420d8406374410687ef23d235621f2cc57080610341468dd107ca))))) (q (q (q (ReplayFast.packedGroup 6 0x102c1f891af117206bc92883fb242e21ec63887bb17ba006448c8c7b0f721f540b2869f0bfe242c1158c7f03c6147436a80d51816015c14a47bb819624042e287b70f75240654781d51766075c1e683c511ea15fc62945c583ae032c5b681d5176610043318399074231142e281648f77076459b81d716da076c58881cb07e20fec3528c7087f749440d785a107f51ee638b872b02ca17fc3df47b783b62c4416982d717ba1a8463f4759a5621e022e2c72d0fa917066028dfc8aff19a432d83f90eb24ac481d43fb8036146c09d817701a9032e0a980ca86db0064169910702750c863cf8bd0819707540eb8159169902be32d81d707f21e0c1fd87ed06421d643ab80af01962c8c1b6814f17062d8c0968d4086db07545d48bc9024a3502065c1d50cc610043c187d31766320c63e8c53025a352c3da87731a9d02be3c1865b07f21fb43a0866308021f4c0ea81cb03b217042e2836d0f6e02bc3f980cb02a21ee45d28bb10b2e22cc47f857e81971fcc0ea81db0396075c5a48ae716c22dac090833b078a165c2bf8d4b120244dc3dd920319722274065813886db07540eb895486430fec33184010f061f4c0ea81d706420db44aac15d02ae1e3c5a7436d8f06196c1fc87ed0e82076c0eb895506da1ee40a88ae70a3a14445b786e916d10db61b687b692ab07540eb8bb702a22dc2057c1d503ae02ba3dcc1db03aa2bbc28e8511176a1ba45d747b783aa075c0ec8b1f02a22c921b6c5c50b82072c5dd436790fe05dc09b43218f06196c1fc83fb0fda1d0433184010fa607540eb92d306ce0db43db8321170e053c5e6432196461d040ed81cb03ae1fd41a485a30ede25344aa89591132301465b87b917762bcc0a786290c4a069c5748b7d17060c8416486f30eba2d6a579c1db03aa2bcc6fe82c917961bac5cf47b983b607543dc814f15e637f42888bcb0dd22f1a3dcc1db03ae2ba46fe8511170a1ba45be47b786de198c20087830fa607540eb8b2913be2e243db87b91bf236dc3628bd09653053c2ff8bce964707540eb81d91652053c5914bbb8fea0d242d18bbb0edd4b4e0ed81d50396075c0ec8bb31622320c5b68b3719021fcc2ff83490b461dbc4aa8957180a37f463f86e918f218a4288891487f707540eb88f50cc610043c187d307f64b4c0ea8bb303ae05345b643fb83aa075c3ca878907f54b4e0ea81d70f0e02be0578bb8840f1a4410352d185b20a52967c60703352d9e3038b66a59b09bc0f352cb839e074c03052c98562084a963c6c50df14af630583b50216067a958cb0f0fd94a9e31c81c4a54b164c3108650a54700fc07444d98d96136294cc2e301d5157e2af8565081930ee35c8c3aa52b1b1415b8266a507113c647844aa4f71134290844e8d9f1b3c3945279828616ac2d88536a46748cc21c52778946147c252525d96a216ac1fa8144a4b309cc25b911aa49f14fc08c524983c20a3c51552438c7e1fb2906c4c9093d48263638e1a97cf147c3a1853d17ce14ea244c6710832122421d51ff8a9a460a8f5c4690d061aaa8f3c27903cd478e0ed81d700f947863f186f4a3b70acc37c51d784321ab28e2c1db03aa470600884f9016946f63da87130a8a46961798728a343115c10f8c5ca2c71dcc39c5127800619fa88fc7b50e2643e687c86e0a237335c35f9162a21706140da922b109d441e42388b8a1eb18ac1e681b6a1e70e843df50d58d0243263b986aca16b0ef41f850afa1ae440420d810503d1368e2928da285f30d541a682148177115c17c40b98172000405d4e238c0e067a149c473001a112a147c28f07fe0a4a700c4b1249137fe01f80390b4e14bc2064dfd85ae14743834dfb8c7e07226f9c5ad0b4a1132143c28705120e2a39ac3af0e6937c602784f9094137be22786f90df61b0449b4deb801e43ca6f3c4b11d21378636184fd0941374e118800b0d0a34e40fc929f1ba308541eb834d004136fe34581f89b7b002c6de8351042936f601c8b43256136ee1f0863f038d36e630287d29b631c7c7c94d5984fe35626d4c26504ce0a0c13f82af0715369e1198685000207dc12d8d389b4b08cc342835903f1356614182330d0a096410883cf03f20d341c547fd850a098c13287fd1ab1368e16e80a501cd368614284da9b33115c7194d898c621ea43f64d878d960f7c1ea92c49b0b1b2c1eb83cf2589360e1d482649b0318ec1ed87ec9afb18ec6bdc3d50fd9323e3168c8e9af312c420c4d59850a4adc6988d5903f535d694787be9ae70a5c1314d5b8002099413181f703f6351c1d18d5a9ab30e8c6ac4d718d8a098a6b6c4b1237210726aec6cb187a098c6adc3d11ab30b6c1c54d558c22067a6a6c60d033d351e0fd835503ed34f6414892c9a77090c0fc4d31850a4adc1aa81fa9a4b14f429d85a50b19347e009844a9a3708c46864d13801e0af410b4d0f8c121032686c1f7075607e2683c23303ed3416009844e89b3015425044d589b2197c26a4cfb9c123a8a679c031029133c622b841899db04c40114ce58c5e18d429e4c73809a0ac400786c518e6027266dc6310fd933262f0853c997f099c1d2826299670a9417482e5195f084c0008262994f1b141324c9f847a487264dc6c50df9323e2d38442990b1b24159927898db004c1098c6d04cd31ce1098c6d84c60f3c1a78c3298d7099c619826298b3) (q (ReplayFast.packedGroup 6 0x45b603d916d01014b5e1d5828ca5ab0c2c1d68112a5a70d5c2d5915ea573075c0ed807a97470eb41d58ba325714b261f591bca58b14ec95a853ca5730ffc1d683ab01d201ea95ac5a50ad94ac611d8210a54b0e8c18552958a5613423cec7b50f394a460cb8112a51707ac8c0c6e122df244443542a7854e0e2a245c433091508de1fb8405046e4a42884c47f00791c262688708988b059c941475d8cf21d743d887ab075245ba5d1c0810a5601ea265c3cf0715131626284ca9743115c60c4b5d842e46041094b47879e44223dccb5d0f722d1c0ab8ba28f7305743dc4b5d96ba31140a88ba0a2130f448845283874e066a92dc5831be614e28fbc6b708ae47da924c5c721ed2f0e25292771785490e0228170a47b194c32a856ca46f197c332856ca41b1f8c3d551ff8cf207245ad83dd0df947e600591e899831ad466051e180fa0ec403f51db87ba07228e2c1d903ae04428e0c6090c0614da6fcc2dd01d11a766fc8ef88883110434e518b8b0611c495c5177918610728a3c5850819447e76380f11da1442e86288051179440e29286f89bf71bdc3858dfaa1e71cec4ac50bd8c0a1f3281dc2b3197d3d9632b85e89bf733942834c3d84d20d8c61e4df985e63b0a6e9cef50d7e3ba26dec7e30ec136de15982129b5f13dc25292830941367622b841a9b131d9c3934d758c0218242514d7389e23db4236870b0526051c8af835f0d5d357635f848e8d2b19e434a4d4f8b0614e234ac4710d2a103431886f49a97012427784c50941349e22b923697cf09a46b94b878bc22e1c5f384a49a4b16bc29c4d078c02103245fc00d08e61132368c58b0a711b3e46088df0d9b1adc6ce43e799820f9c20e88c3117e445c48986cf03d50f9e36886cd07cd330649089251912244c88b87290db207aa641c6b71c05320646090c490db244c4364c7f8d6e12bc6444c7d84e2444c61d4c7b8cf21bd4349876098f31ba435744cb89961032639cc8f094931c676580f11dad31b68af91610b561122629c2df058130fe48888bc98730a041538262984f1ae485e4c238d7e383a1b6c1d106d9307e3388dae91230744448481383a6204a0d3c1d3034d301e0088d24814f07340534bdd8bfa496a5e7c6b71ec92f3635b91f88cb3011432c484d83a221324b9c7f512e5254e30e895295cf0eec57348a783a6229a5ddc1d117752f2e28692a4979308c46de4b0d871e2c325e3c0551ab92ede636910884431adc1104bb58d6e349a4a0c5a1128112663fa849896231a34588494583ba49224a1c5fd12850e7e1cf894496ff1adc5bf44378cf610da25ec50b097923d62d188f4976717fc8794bb1801e4b225d7c6c523b52ea636091e0974b11e48ff4b9f809e47025cac04924192e361a88144971331cc6894b878d8e2e525c2c6851a0d2e0e0268c2296fb09cc4474b71809a307a5b7c685184d2db61598c9a96d71afc2454b698d2210f20a3c1d9028d242e2ff890a916f17fc45b4b258d962c925b1c3d9254d2d8602791c496bf0f849214b5b87c237ea5a7cc251ba52c662d48b1890b714c442d483986be20e25a6c3d51b112d2636592c4966f16d48814b298c262e32465c1dd11952c9602a84a296470ecc30587d2963f0fdc2028328962315e421e4af38b3e1dba577c2d905812ba6165870695cf0e3c19b889a92ab10141ff8308920300345b248f586921dba453c391059e32da2a5c13b0a96462c42247bb8f2a1eea448c5a3069230fa409c2d70a3a22423ddc3c10fb91ee60a78b5e8f6f246c48787288f3f012425147338fc61ec22f8c8a712dd171602692948aff162c29e43fb89fa49ba1e4c74718c10db62d1923c86cf156429d43218242442a057c1d503ae05bc0578d60839700bc06a41ad8036301a0d5c5f10f1e17320d4c24703ed069e1a2836c834b1a043b986a682ff1a043b986a882f30d0432641778d6a447a0b2d28b0309032e07a8184815f032c0af80ae819702bc0ea81d7019605545a440cb82b602be0ea81d701962ecc0bb8c7f015e0f341e488f50dd630e2057c1d701962db40ea8bb3151e05dc63f817902ca0e842ff81d9166e0fec64085a306921e7c0ed8b11015e072c0bf88f50c561f7c4bd897d122a32dc28882c918f21bb461c417f83b62c440ea8bb303961bac3748c3918f20b243148511116905f631592b482f7451c3b841798802198c3e98b0f0fa905de0ec80cb166e0fec64085a306921e7c0eb8b6d03b62c440ea8bb303961004331840b05ae14740bb81650fa61f540bf817b07320e740bc817d188a302c690873300322f740f69177051905fe54781d51766075c1e6832111e905ee0d2851d05ae22d41f8817b02fe06bc928887f034604da0d2c2d7034905de16b85a306920e840bb81a5835a06ac0d383f1035e49441b34177874217fc28e82d70b460d2445a86510352069459e887f02ee12621fdc79f01962a3c0ec8b3703ae2db40ed8b1103aa2ecc0578669080e072c20086630b8a0fec1a2833b06822f746298c450d4215fc63f88f50a3a18ac3db87d50f021a940b2874118e217fc2d080a68f6f076459b81d716da07545d981cb0e2e1cbc3968c7b02ca17e42ce8d748f3f032c54781d5176602bc0eb84010cc61fc43f98cc111ea05943cf881287f7032c48085c50f6e076459b81d716da076c58881d5176602bc0e584010cc6) (ReplayFast.packedGroup 6 0x754200866d07f2125436393f0a7e71004205828ca7e302bc32cc659070d15862b0856708192ec63428bb0991b002464653ef86b6027a9f6c6830d594fae25890daa7d346c40a253e78c5a14ea9f2c04f01794f8e3e78db91c6a1f4a15ac5b10569441e17380ea83db07b40f7873e826b0734090833b220e04d29f0c36f1f6106a634281a8a7bf1694305840ca30f189c3f882d7230d4f763b187eca7b70d5c0848144a7b3042c04f53d7890e17bc45885cd920a17329eac6330a794f4e218846089db10c4276523f8e0e48fc3ef53d192ea24142e545f18be20dc29e6d3cb279a001a9e7c1df06514f364d5825113594f2e4d98006a793121c2e653c785c20a2a974c3d725d14f1629584d286630f3c19853c393f6001a9e0c9f5000d4efe34581f693e727cc00353bd876201cc5e2865f03394eee1d38380978b01cc5e25219a4321dc29dcc52b00ea184426b53b78c261f52657c531195d097e023828504bd08fe13f823f03ed4ece1d8838b05c24eca9dac2e122314ece1718038a7630eb40cf4705980a1c12265c34d099545ee119917aa6674ccc129481b90362304011841b025e4ebe29f8116a75b1a042ae853b0a7231cc31691650b194eae08881170c1a06729d4c68308ea1aaa9d3c6010c621032446c88d18850ad60868144854f0ad415353999aea4e629d2c603092217a29d1c0550d96098a152c22d05494c0e0599303016d4e8631f81c4854b09fc152867903ed4e7e084819aa3e307848f84caf85d6039a152c27f054a32ba857c817043e42bc011539d8a721a1c9c2539b846634229ccc5a517854836360920ca72f18042d2862d08194e169c2842aa72b2ac44a286d5155945968b2873ca72712c424653918d5a4e3e35382e923514e36188938b87060f4c0b65389800a062c0b653878c6e1ec29c2c42d191e14ea9c1c6310a794e061a7824ca6ff19ec1aa83590d594df652d8a5f0862298a687c42b08521694687537b84f228a296ed2dd19514a2633d9288a6f305ac3198170a6ef077c8115375899210a29b9ca4f14421b5452942f583be0bd25f3c21f245e2f9c1025371860e45ea9acc18b22d9204e3fb881290231ae440840a78fe2029a04ec04d0139488e347922285f3002c17c49498d8625226b9c6651ae52e1e3638b86979310145e442b1809a0ac28b1c68122c5214635e8850a3f31a049ac50a98d7242a26f7c00f1bdd40ee0ef91f89a971b1481d40a98d7a02a261cc0471871082e004820a97131b0c6a54b839712003c5c1536fa2be045a9b6c18b02d54dae1ab830aa6d314fc59f52298bbe1292820c1e1245136be35c9040857301246d742b1801e0ac45c192ef05714d9e27b844e9cb31ae472c53658a5a169c241534785da04bc08b4dd18d0a374204ec6c901391ff602387fc98d7011c9a34bb1848e07e215ccbb105620ae4635536386520d3c3574b618c6a1d9227cc04f09f200445b046b183be1ac204ecb83056202745d8826306f608ec61947538ea611449b0c7670d594d7e2d28762a6bb07e40fd822f050d0ae619382b9042d1e6e3f887f30f354d6e361867ea6b31dcc39b479d8d6a1e72864c21921914d5e1a7832aa6ab30948b5838aa6a742a46569072a1531af435f90a8a6a312c4137911aa68b0b8c96b52f789761062975d2eb03cd2d862258b61089d455617692f69be3249c36e4c258506455217ccc2505f12ede15986c5176d31ce3b9873c96c32d8427c8c731be1473e18391cf11951ff69a287fca39f07e41348219239d4a7e14281fa9a371dcc3af4b238ee607ec39e8b230e710be668d922104624a7c10a81f905b20f5c17c838aa69f140c149534d83f234341864dd19a7208cc0fc8dd103ed4d2e82b871520b14d2677e87131df14d069a08f948ffb1b143fe53478ffa4d1614292b89bdf140c15e8def1a2536be3618daea687403c38a9010a6831c547cb533f9df61c5477e533da06a1c54819533b9fb24ce638a8fdaa1bb1adc86e4d6f8d7235ba99bc3a306194cd618f8f40979f1c445e748a78672229a471c76f11c61182999d1330dbd4cc635f9329a65237b2997c27104a533ae6758b7e85df12bc35b82eea65b1a04845532b87fa0512994c4af05dd23ee42c88fa8a031404279840ca64f0fdc146532589fe113a6b7c2711add4c8e249841ca6430ecc3d6531f8d724142220c441117d4c761eb82c0a637362c425531985d60ba401e531787a6071298ac68120a932762738c9d17154c4e33c87b10f560dd43ea53118caa0722987c23d1bd54c368cb88f4a617209c437530984e64be2983d24700cd4c163409098a60718f40e24c5189ba3142980c4bb04f2019a97fd00b0d1641fa97ec2f321314bee13c91dc92bf257c3ce49498b8a0adc27e89489ad709bc6b592cc8453335411491f312794be635c825487cf151417983e6998315141798713198146fe22b91bea5ef1ecc94552f58d721af481052f39f9a1ad47e552f1817e00f26f6c2711bd9090e12182fb03e94bbe1928216a37f46fc67852ed88ae10ea975d16f0dbd11ee23d8426985f115c6174c7b8fc631ea971d2e30071124e24988bca5d30b741c552e787ba0712972c2b3042d4b8e0a081450b6a00f2970c62f234511060098293047a487410a8b1908814b7e0c58112a5bb1adc8fd4ba397460c2a96dc2e505d601fa96cc3d50df9))) (q (ReplayFast.packedGroup 6 0x5c2c7866503a218641f6895b0ca2015c42c80eb110206b457b43ed802e199409787f7181a30c460981570b5e007c00d811517b22c046919243220d0b462c781d105a2186457e86510fee0fb4606815710192bf642c9203110204ec1a08bec85a3163c32a81d118162fe46088c2d06821fdc406813b0296053c424920305a248ec5e581c7184202140518aff15f30b5c069484d8b1e07443fa834915f204ec928884712ae22cc30c8c1115e615dc4264af98fea1d9c2b7858f0caa199400b849900ae259c4ad86250c422e6c6078c21014603a224cc1d1002e03ac57e8af9181e17cc30c8b030fea22c48a5849902022fbc00d8af4893312640918185029607141684b03982a006c5814c0f9822006c57f4af9981e304c28e8af8981f006c28c8b0095fb303c00d8afc9b9b0ffc202830c9b87156c0384d6b9186445c45e90bf000235aa682cd0524f636b6317840c9b5318bc300854d0a02103420892249adb09bc0f5423982da0e9c1c14235846a08e41c54d658c260ed40cd4d619c62356e72482f31c311cce36087329ab3147c6a0c475085134ae31a84290a3e306a68bc53925c214f2687c00d03ba06a412391411a0d19863418429099a1982683c473254133de8548cad26a61adc8364ce7853e3592647cbc3094601d4089407180e214e262ac6912242310a624c5210a5a2ea2038c071270930ce03892e8854f01c41534c1b80e2343a2b0c0710ac12f1e03893de978701c49cc4bc180e22f0a5dfc07127392ede03893a6974f01c49cb44cb80e2132a5cec07127652e5e038935c970f01c49aa4b7180e237425a5c071176d14060388500968b01c45c344c580e2131234ac0710d290ae603882b88abf01c42af428780e20a1a59cc0711b512cce0388dfe966301c46474b2d80e23562593c071178d2c860388c3295e301c46ad402180e2008221bc071086d199e03886668cc301c4330456b80e215aa24dc07109350dde0388376888701c4221441780e2105a208c07108212bb603891d8881b01c4206438b80e20e2a572c0710c0210349d3862f0ebe1a642244ae380e2113c317927b0a72496c683479d80e2129493b853d09f6451a232c07108ca48e489e80010f39119623284c309420004225479da72e12921fdc04f07f5198e3f883c71171102e03b9298870f012c0de90de83b719d46b641d983d602be985911480e302bc03893fd1a55075e2c58ecc83ab1ad433b414d8e261e7208dc98d03fe2622038c07118923582038d3f91b8605340388c1b02350536038811b0bc22c9208dc1db03ae4ffc08d81d519ce020c0a6838683ab046c03881db03ae07541c3808319ed07560ea81d703b1046e03881d503ae046c6b081d980a20f9208dcd41070e102c331811b03b1198e2588dcc8817198c20541d983ae076459081db03b22cb402c8ae28cdb3364020466383b607540eb866316960164578466383b607540eb805f00ba2b920a6c0470299196e0278de08817076c0ea81d7172e2d1402d8aec880f09bc62a92cc88031e2439443f98962335a08fd113233502be0768d4080e335840388c491b9901c60388d6100a202bc0ed81d700fa33da057cd6100e201442058dc3080e076c0ea81d707f207642588401015e0cb408f8b21164e2b8c02c8b2d04b2198c0438b30823f350408d81db03aa12c42008b7100a212142058d410cb6075c3368af1169601645cb8259173a198c5df8507023e162c5e0466383b607545b88d16815f370c25880ae8803101c1fc8329015f35040ea81d9015e2e9c08d8b32815f35040ea81d9024e0474593407188020fe41c18dc31bbe36b435e86631ac202bc2dd81d703b231240388dcd19ee044c25886698a7e436a331cdc323c6375c2008669080e198c186856d1a56151459c8d61189201c46e684b119ed478e6a081d703b203b4695855d022534de1598d70829b34dc8f14061829a018295cc8e116d531260ea81d728152ce60eb81d918922ddc0808b389a6f34dc95c540b8bc6014c0b64b1d963a06caa04c86f245d322e35b8c8aa80f440494e540583c21b148e45403843e07a2a00c27121f12efe043808b177d01c602281db03ae4ae4038807c983710041fc85e1015e0e0460d840107f2014c02a8380a7fb075c0ec855b02254fee0ef91c8a7eb11a48c14d03896e0a7c68153f3896e09cc0bb53f1846608428e2c6bf04a543b68cd90b3242138360b68380881707540eb816a870f4fcc205838703ba1b0433f81f3238a4fd21c3c65b0802198c1fc8386881710042058c1b008a0a4260dc1d503ae10041fc83e518350e1e1c385e9015d368687682529aaf09343554d379c1a4fec02a84130cda198c6d08269094e07540eb8d3702da355a438d1dd0a8a21c26abd3f527e24ff46ab53f183ae0764a004d379c1a4fec3658269094e075c0ec84911a6e4fc4a00d1c502260bb429f920a9a6f104c33686631c1a36849fd84911a6e50040788d56a8031b2c49153ff81e235029fec0f11a6d4fee20993f98cda198c2684c9788ae1a4464b53f192464fd2706c0710802102c1484d619a8203c46b04659853e310a038c07103aa075c20083f927e23834057865927ef0f941c04659815e19a432d81d5080219b41fc86589c1b104c70685e327eb34ac0778d60a7e301c49f984131c1a4fc40ee91c503e619fa9f8c6690cb6) (q (ReplayFast.packedGroup 6 0x215c0a58186925300140f0938c921700140408ea48aab015c1378ad3140d05564cd8601116e001433e87af02e2055450e89cb141e234c50c4155800a18040b8867d0f5e18241758155010215540f28a39139a289c4698a328aab288c1b4c26f1d49055610e821b0c020bac2f5855502aa29ac4e88a5907420da20aac5550c02086c10e800502e2242c54781550aae3c520aac15513a9242e30085eb071e0da600281710cfa1ebc1b489290fe6242c57f89de92171fcc0e791af242e452c485836f030924a64f28ad5039e055c4408d631b151556300821b043a24a400281710cfa1ebc175896314d6279454a8ad505e615546064963800a18040b8860905d617ac58081cf0742258c52c8a6511a7055c46949638fe6087410d81df03c20bcc3e1896312d625bc89a8c05196e0a741b48a8f150e290457780850e062a443768a890c360dae285848709d50da61b4836b1fb52c0630082eb13a227544ef82f30f1e155485049298cfa1ebc17585eb07722b4c02b892916021fcc5f489d113aa277c1cd82f30f1e377486087c297d31fcc17585eb039e0e848d7921722961f0c485818716eb0bcc1b78a58960300140b882eb0bd629ac4f28a9515aa0e640e781571ac6362c0c34929800a05c433e87af05d624a453589e5152a2b541cc81571ac62572494c2eb0bd61fcc49489d113aa277c1cd8aff8f1e1f044b78ddd196d266e17581191e7a266c17582f313a203f4530499b85d619ec39f9098873f0bac52e8a6b074217ac3c1839f1216288c4b68ad310ae015c0c348b783be40ba30ac5550e7d0bae3a182ea8baf2dd45d944bf800a07841d1938c85d7266c58088b715fe197c33d8005085a18540408c0f182628ac51c89cd144e12fc02d89870bae1b4c51a82eb17d1175e60a81e120fe12c4829909d21220dbc2eb8fd4982b175460a8cfba0fe12c48484c15897612dc83e44bf916e2c046098a39133627341d08c0f144e2bfc5178a2b0cf600140408615085a12fc39b87170bd630543c18bb312da215c0c480f5020620e44d54c159d4a305463485d719f531a6755836f1ce930c60ee81e1186209c474984af1d2d30c674084af1d09304e45b8005133602040ee8c131d4a3084137900a984307848294c139336001445b808103ba0784610827904e63fda608c1dd03c22a1c559878912b6304413c82732005256e0ee81e11d4a256c8104c0f9602266c57f861503c2303c2e98310981f2c0457f899b0ba218524cdcaff109912fe57f84bf109b181c29d44bf83ba0c3c5808aff0cfa044c1ab830b074612fc2e887ae897f12fc60781dd15fe0c3c089835706160e8c1c683ff07e62c0445b867b000a21348da84cf15aa05c45198a8f0fe630c44cd80591d4a304c608484d8e862132618c1cf01ea197c32985eb03be03ac0188329038a286453d89ff059a0eec19c814f185b0fc45ecc8570309213625f81dd160222dc00281e1010221345ec8c2100be09e41398ab120021ed48014c2183ba30541388e7e982b07847484c138f6a3a9a608c1dd03c23a241388e9c97b3213445b8b01000a020425f81dd15fe0c3c089835706160e341ff80f50cbe17ac5158a39145e1b4c51a8be90312214c8cb8c11082a28a45ec869f140e28dc2cd871d18d1304675787b51d652fa6515805b097612dc4c380e70cb641f2426c8b7000a020425f81dd15fe0c3c089835706160ffc32f884d145628bc752805b130e03ac0198a29082a41fa426c8b7160200140408aff0c2a12fc0ee830f02260d5c18583a307e62134543805f1d4921363298ea500be2fa40a5814f038a27da25fcc0f03ba2bfc187811306ae0c2c1d1838d07fe0fcc58088b70cf600144e689df13ca275430191b50fe6020442684bf17d3174c5f444bf829612fa5f4c1dd03c22fa47da44bf93b2044c83f8c0b13ae12fc5cfcaf71d4912fe24289d90bd6077c5ec89cb059a30444e481cd077e2e7c01983291302274c28b805d067212fc472889a973f272432f865d03be0784075848313022e7c02e82c11cc2021c4e74c118ca60712607caff1dfd30360ab8fd6960318145804c0b93b610544ec4be997d209e41378fca97d339dc1388e7297b300dc8d44b9980b2016c51548b783ba07845ec88b70c1e184c5cc4bd987562bfc0ee81e1061e45cc202835725220a2a5cdc67d0df122de57f8eff116e2e6c308860313bd2e6e0ee83ab15fe19ec39b835906122b4c0cb8b02916f07741d58aff0cf61cdc1ac830901ea1c5c0ba88b715aa180c5818ad383ba078414748b782ea2e6c1d58653000a07740f088b710aa215c14792d7247625b458183f705c60b641728bb30c06266c5268ad30f0621fc1c18085010e05c40e389fe9737078402b81dd051d2e66581828e9723186c28593d6960700140ee81e100fa4d140404b0183ba22bc71a830e95ff07742aa8557061d2bde0ee81e115ee09bc57ed06b0962417257bd0150962407a4adc26f20e525560ee8954909b279436c89d889330f4c76043ed81d20fb405180a517210fb65cc80a117d10b4616590b4835b163c32a866503a215bc0d6810102062fe45f68bf517de2fec30c81570b5e1fdc32888b317fa2164901919711a20d240c38af300ae126409c857908c106b62c78665109a0b4400b81ad185a303c3fb80e901d6015c4b386250c422e6c0518c20835b) (ReplayFast.packedGroup 6 0x18542e885670a751fe679382731cc918560f083110ba614ea2b4c2eb019a077452c85690ba2174c309d3e10bab0774808456985d629644e88a6b019a001433e81dd14ca05c43d781570f1e3eda2b3c2eb0c0218342b3856585d629ac175860d13a2182452e80cd000a07745078a2301021b6402f8e86819b033417580050cfa07740f085650ad2175430786050c16184c3fc84a302320a3c8288f3b04e218522b4c7430aca033417580050cfa07740f085690c0a1fe4251828f20a209c4511456985d629742b280cd03ba078453586d30db2299c51182e5051a0ec41d289d10ace1804530811901fa173c79d4565819a0bac0f0856511a61d0c52e8569096e288c74886d90ff229aa469c565019a0bac33e81dd03c209c45118569094e180c30786110ace0d8c1d28b55051a137416c82e50df115a60f081dd051e0bac33d8a5d0ff212bc53586d314ce0b9414683b1074a159c30091b50e7e42043da85d12109159e52c89d114d6001433e8a6502e21ebc4694565819a19ec0f087430ad21f147488271128a382421685650ace3a9c402c2f31cd11f1613c84b7128915a63a1800503ba07843fc85690f8a1834040807d05c60a341d280fb10091c062e38700900b19f430087af0c1a2c044f247f9800a07740f08613010201f41d989628f8b1d0c33d842d019a0bac2b4873f05e642042578aa7020e21344ec4615945e041c4e645d58e8615a4175867b0c2a1752380c36f151d175617980050cfa424c2e784a28ad30334175867b000a19f42b4873f0baa04640cb86110c0e2b4c21684a30e02382483e87c389763a8a380c1e115622a9c515872304e241522eac2eb0cf615a439f80cd03ba07847998f3f04e21f0c3da87231e8628bc14784cf1e6e175479d8701095e180c55345d58cba194c002867d098a175425147c38cf607740f08a39051e133c79b87430a762ac42e784af1e7515a606680050cfa078429f8d750c1218042b48cad0aae3ccc79d87c304e212bc8628ab1155622f43c788048e031adc33e81e11e663d0c79b82710e0115a6300867d000a35d429f80cd0ad209c435c85571e763d0c3d7836304aa222c46090c50f87154c79b47018f5e0d8c885456983c2155c799439fa0aa0bcc79940cd819a30820aac2eb0cf6001433e81e1073e055408c81970c22181c52e842d09462bf474c415585d60e7c33d856902aa1cfc3e287cb27c515a6175839f14c219ec0f080710ad21514799456983c241321cfc2eb000a0784304860b0c1a180452e89d10a2a0e7c511808100be3a6228aca6513a229ac002867d03c229643d7817102ae1e3c7e6415583c241ba066c7f905d619ec00281dd03c2033428a878702aa1c0408c8a610f860b84147828d099e0ff41d291a90ad2180c52e807d0e0a00d44d78a5b020610547a347c385d605543808a61023219ec3c3873f144609bc3a1867b000a10b40408ead1d76151473647018a2a1e1c17581550c1218042b4839f144609bc485456994ca29ac002867d14b21ebc0b881570f1e3fa21cfc67d03c20e9449487ab07aa0e7a2aac1dd03c20b841d2828a82ab0bac2b481110a2a1e1c066865f0ca6001433e81dd03c225bc14e8d750c1218042af855501020b8414683a5215605c407d81548ad31e1c06682eb0cbe194c33d80050cfa1c04483873f0ad2157c6ba86090e0a3d1c7a687c31cd9241e3c380cd05d6197c32980050cfa25bc14e8d750c12158438285548f8709bc25889448e0b0d6c002808100fa0b8401891a88e0303341ad865d01ea05122aacea504de33ec4a24515819a0bac2f589d10a2a15544f286a10d46278c4eb859f0e01155606685150e0a0bac4e880050c0a182c30788f3023202044e6855504de24a40b88c6913a91c1617589d10bd61a8435189e313ae167c38089e50c161f2c3e147018686241c38f92188a2b0bac4e8878713ca0e6c4f080cd0bd6001433e896f1aea182430089d90e0a277c28a83ff07fa46a44b487011266485c3e0878f13aa33ec1d2890a92df19ec39f87c382320a72382c2eb13a21e1c4f2839b13c203342f587c3022204641ad860113be1c1449489d50f1e4272382c9d90a2a279433e87830f5e1eac3e083d50e0a25aa3e1c9e113b2145417589d10f0e27941cd80cd0bd619ec33e829d0e2e1cfc39c87c30c020d744b5896f0f5e1eac1ea870587160b6c38289ce92df180433e80051aea24a40b88b0102a903363c380cc91e70ecc45bc1dd03c20b9414647878c161c0e302853a8aab1f1414ed2fd1e79055678c8f4d1e9e171c1c48a8e819b0bac2f580050cfa078445b899b1aea1824300815506c6155453589d11416297453283a1039e086c10e821f053a0c44494814b02da0e940d08081144633dc1378eb9030e121c42a8ce714be48ec0668e610146262a14ec2eb14d61fcc2f5867d0f061eac3e0896b12de301465b829d147a1bac3818a66873f0e040a5839e8aab05544cd86010c1219f40028d75116e17ac2aa821b043a07945078a39139a28ac51981cf11e628cc51c867d14761eac3c3909c91e70e6c3f98a1d146a1bac3748a21145a0a7c14e861b0a16121c65b88f309d528761cd851522920a7451086f3145a121c8484a0f800a07740f083a515a601f44b1c2e30519155633e81e1143a272c1cd855512160e9449487830f561f041ea896d0702)))) (q (q (ReplayFast.packedGroup 6 0xd7c19a83fd0c2a26c44dc89c116c2271c3f883c71c22269c0e687d5051a27144d5839b03ca0b343318cb910f625c491582250fc20c7c0dc46158eee1014506801701d2143c25a877b06ba0d4c0e8801f0c2a1a7c6918ce7024a048454d863913e9339e5b08aa3078e1fc40018617000a339c05e8e118c724f52673c085019a000c00281dd03c20cd41fe840501424f043ea828d03722a84514922b07360b3465c4b618006001431f86eb0179185653e8f47159604947ca874d27062b6a287c017141a12d4066835906a60d7c20289af0c2a007c4c58a5b01d216cc206850f0d3e299a287c61714be26bc52b867d0dfe0b542878f4714c6049437c8085014227bc38383c5245a06e250fc98b14be000c0ef8005147a02dc0ff808b1c21286633d870b0d55283650686650cae1dec001800507ea1ddc2df870b13d21fb494490ad0a5e02d450acecd038928362df86650cae000c3ab8e9893d319f438586f88b7f19f438586f4896b1dec1ae835f0eee3c245b084b506ba2d8450a87770ef63c2473b835f135207441ac8a0b06a6283406680050cfa0cd4202840d0c2e3abc34f8a1b0fee143c7a38a1719ce165c7ca81390e9a210c4238a1f245622cc318863f094a28644f48f8f0b7e0f140da4f478cfa3ae631b86f49d5f185c4d48a0d0006077401f8a111ac23abc2d080f50c6e18e409d8a1f13d23ae442183c702424a8c915808503712d86784835d0cf60d4c1af8eff16c13c2673b835d00060d4c1af85a90b6600fc7574eff8a423b6629186aa9d8314c437a4eb9930a000c01c8a151352283400289e9016a04840448e0a9d5f26a46738e209cef1ddc73b4e858cfa1bd273bc35d06be26a47428e770efe1dec25ac4b50cae3ab60018e999eda163225aca150a1226a40e8867d142e18842cb870b0df2286c94490ad0fee14bc2938085130a284c16b8dfd126224ec89a81af122a13ac25a80d09d0b1dfc1ae835f13520d4c50680cd081a1ddc7428a1719ce3e543a69383143d3a163bf835d06be0d4c5b080cd081a185c4d48a0d0cfa18e431b862d13d2287c50c8121078a3a145088e898d3e1bd2742c7f113d2285400b81d10cf611442d0801b0a1a1aac4c28b8f010a06e4430922b10c623c444e897b02fa16f42754b61819a10345768b6113522834066840d15da18f431a8a1f1842285c3a68f949cef149429089851ce7006c5084e6599ca10326ffc01d136930465158c11156106ae24381aa9bc3006400f89909bbf18dc3d54dd78b3a168454c4dd1829e3d626c5ca0903ca2882691ca0d003e29c2673ca0d024a285a663ca2d086228c2610cc2114f204844fe4c21824604944f84c15820a04044ed4c138c6a18dc37e4c0f935207fc4d64c0d944a01cc4e949e183be0d3c4f04be9819a16ac385840c96ab077c9ab4b018c4a18ac568476d8b1e16c42db8a7714fe1c841a1876c920f09c43a848a783be0cba12bcce5114e241c12b836317d23e5458080f10bba3f62580c00502e62d543f38b0097d319f4319863f037a1ec458049078006001433e8297189602f212bc00317d2113c846899b120e095c44290b11a223e5432a8657000600140f0853d0bba126c3198311151a04b44f94be9914e266c4838003000a19f40ee862d0c7218dc05e8297201e2d541b18aff04ae1eac44186f50f66249c37f909b04e21b7257fc00503c20c441e88238914f077c33e81e1114e18b431c863715fe1bd416f82c107a22d5633e87b1000a05cc580c99b21461c047ec4aff914e18dc57ec67d0df9229e4538003089e4232453c69115fa2bfc77d88a70a792bfe0f081df120e001433e856f0c5a18e431b86f505be0b041e887b102e62bfc2738c9d13f22afc544879502ba3fb257fc99b1e121c0476c48a789ce0a5c30b899b120e077c2dd86310c6644a46ae8abf13f20efc46d88e10fe2453c197911d216220244be8a750126310c453919a95fb19f437e863727052b56236840c943b154429c49e58a4610324f0c3db0655277e2d28b050389266e0f0905692df29e42188a7092c70b6c1604929819a000c226844b0c6a242e278840c920f1afc0f086b720e1234e9f38538909b000c3c3c58726491c0e2d692728c2b006c00c8a5b0d4a282a309c107020a2692308cadd158a1c8453545d580060014547815113e515a633d85270a521a9a2b3c13f0225159617091a885d72aec2188a9e82ab0ea41c140cd819a07740f08ff70ace03340ee900b0aca0bac33e800502aa35d430480cd03ba09cc51584b72011159e0aa86090aca0bac002860d010203340ee8e7e8acb055430080cd03ba07842b285670ad21c047fb456982aa19f40028d75019a0774804456782aa180433e860b0f5e03342ea456582aa1804002860d02e203340ee8fb085d705543068609141d055638181dd05d6213408c867b0e7e03340aa8cc6886f0774804900b095e40120aac43702aa03340f0853b0ba617441888515152a1c8c545451583ba184a21bc0cd03ba07847fb4155819a0bac33d80050cfa07740f087870ace055421b86110c0e183452e842d09463fe42578ffc886f1e1c2b3815505d629ac066867b03ba078428a873f14c204648008f1d0f6a15a480184371ff114563c3856705d618042b285148ad31e1c2b380cd05d619ec0ee81e10a7e151439f90008acf159c42685670ad2) (q (ReplayFast.packedGroup 6 0x2f5a59bc0f5165e052459b801700662f5c57a805b0a2e0b4c06a485d830e061402d80f5165e2bd40198148820f19241d983af040616045f983a917da0efc1da8b53029e073c1c6885d10c6452c4bd8187030a41945ed8bef1bc21034307860b17e22fd402d810715e937862d685b5165d2f6e1c6864907660ea41d78bed076a2d4c0a7885d2296061c02b873b040616045f987f5039e0ffc2cf86510a36144c57a8bf101ce183c27e84d68c930ecc1d782030b022fcc1d48bed077e0ed45a9814f14460ffc2f586490bf217f42f98bf517e22fe43178ba7081a2fdc2d885ad16562fbc0918349036a217c4238de1002e006c57a80eb01d201ac5ed420387660ea41d78bed077e0ed45a9814f040617f45f8852b0a52147c57a8bfb17e602240db85c110c1080e28483b307520ebc5f683b516a6053c3fa81cf07fa0e34101885d2456452c44e81850b2a168c07a88cfa03a2fda101c5090cbe2fb41df814f0fea073c0db8203229622c42cf859517de2fdc20b852f17e6022457a420397da0efc0a781b5071a080a401cbed029e1fd40e7838d17ea166c458865122961cec0c280f501862cba2c0c3b307520ebc5f683bf076a2d4c0a787f5039e0e341ff858117ee233c401884f229625c491581b7010a022457a80e9002e41bc5fa859b127222c4595850d00662fba837c3b307520ebc5f683bf174e2f1c5fc8637180241b63ca87de919f0ebc1d9858117ee0ed45a985f9119e16945fa4803875e0ecc2c08bf707522fb41da8b53029e0ff41c6818501ea200c835c09f165d200e1d783b30b022fdc3fa83fd174e2f1c5fc86371802200c2d1901d813e2caa401c3b307520ebc5f68795077e0ed45a9814f071a0ffc80e87de8b030ecc1d483af17da0efc1da8b53029e1fd40e783fd071a0ffc2ca880310ba48ac39d914b0b02061c5e5889d00ae2fbc288850b15ea2fc40758cb90c1e2baa2c0c3ff071a0ff41d783b3076a2d4c1d48bed029e0efc401885f11fe16541f985f90be62fd45fc88cf0caa16c42d68b2b17de048c21885810e821d1460087a10fd9233e1d983af076a2d4c2f98bf90bd641ac20648038b2a1fd40e781b7036a0214044812315ea2cac07380e900ae005c0198bef0a1a10c423088cf1006452c48681810bf203d46fb8bf4a03b073c4ba897b2296218c48a8187036e144402b8085203941ae1d983a9075e2fb41df83b516a6053c1c683ff0c5a18c45fb8c010e8a1f844ba897b2296218c0db81b5010a0224096812315ea2fac59580e7171a015c07a8180a0cb185c31d862f0c6a30045fc8bf70f2a1d143ee50218e561e020a0c14f02ae2e4c5fc8633038d041e1c6885d2296061c02b873b24560ecc1d781070a7e2cbc07a83fd07fe05040a24da387660ebc284851317e232e6307925509b5050633285b70b6a16ac0758bfd17de2fdc01887f517ae2f2c1a38bf31972368c1638be481872fb41df814f039a0ff41c683ff036a06dc0428145028220e404f86650b1e16d45fe8bf717de1fd40968beb01862bd401880e717ae015c1a3818710a6215c42c919707e22f2c3b782c717e61d145f286f31801030e3fa8bed077e053c0e6838d010e146c5f288b12296061c06188b5068e24fc5eb501f8a2622c48a5818700ae016c80ec0e715e92cbe5978b2b02062fd2597c10702022cba80ac0870592034a7f6c121067604e2456c62911590d7e1af85b722bd3ede01691609f6b18247a6c5270819102e295840a9e8f10a401e937527713c262db835f0f013bfe3a687dc9d6f474c1af811089db18842764eaf83a2168c48a4e998eae474a3acc7570b5218dc3ac4af98a3a2be2741ce831d32419413c8e949d07407474182731ff53a66138826f1d6d39de2d5840c9bff147c8d64de1824604e26c5c7811a47162429e4ce787460f441c54c0d80a22d2a5dfd2d302251e1e0098f6d23161e1c2064b6183d2106c17693ae941b1534206487d8cf24752424c273176a1dfe3c782548ef7082485991c48cc715645df46158a4a441a115c0ef1e3d046e08d8ce504550d760ef835d096b287c719435d9362308471042cd8b661484206422b8236033433d835d10f63bfc20642259bc237fc4bf411b844a283425a877b000607741ae835906a60d7c19a84050eee046c30a86630d3e00fc0758a1f1362295c5388d610b4203d4088813b02ea2124606887d03ca0b341154663941a1dfc3314a1f943e3882331c0cd0cc6103230aca0d019a1dfc2068225000619f41ae835f16c200fc34f8eb9019a18542064c0f800600149e64b6183be38ca08dc2250006077c1ae835f007238cc0018a0d019a1dfc20680050236384405a4a1f863e392a08dc4b506a642b408d8353096a42b4607835f06ba2d840018039044a1dec1ac833507fa10142888b9b0d3e287c51f808b1c25287e16981dd03c2287c0ff8d61148603d42d0813b1a42212402b887d0516362c1154c0f94ea07fc5234b61981e26c2112ca0d096a03341af887b081a08945b0897f003a26d434f8ce70006001433e80b50c7e1bd2673c67d215a1be25b0ca0d019a21ec2068225096a19f41a98de10eee1a7c75c8019131a26640928f950e9a4e0c4d1487b8b523492112c2250dfe198e7a386158cfa4e0c37a450f92f6218c87a42258c2e1014506801701d2021428784b50ef603340ee81e106a6) (ReplayFast.packedGroup 6 0x2fcc328808510b21cec42e81871726016c0518af4820f0ecc1d483af17da0f040148bef01862ff42cf80c5076a2d4c0e7860f0c0a2fc45fc85130f2a18748cc40eb87660ebc0148bef01862ff42cf8033076a2d4c0e783a917da1d04075840d0c1e182c302810681d71f5c0618033075e03ac3408c73178e1d7a075c65d0e820ecc1d483af17da0f043eb8bfd0f9a1e0c3af87db0b5625dc9868b2a81871a4c01980c507660ebc0148bef14461a845eb80c3180219fc37286c117e6050407587cb02df1de420641418c4e0ecc1d483af17da0f0401983b516a61d043ba87730fc2103485e89750c1e2fe44828bf102ae1e549e4410797e22fd45fc851312a503ae1d983a9075e2fb41e083b516a6073c1fe838d23a61e047848bf70b1e16bc5958b2f0c462fd400f8345034e193409d8af500ae211c42d8da3116503161d783b314461fdc3f887f517f630045fe80c38dc61a4c33f4033875e0ecc1d48bed076a2d4c48c86550c2e194c0148bef039e0e340198af501862e4c1df80c512fa03ac08386510a1a2fcc576862f180241b45fc4107875e0ecc1d48bed076a2d4c48c86550ca62fbc3f88c0115da18c431b8bf302de2fdc21884491ad103ae32a861707660ea41d78bed07fa16642cf859317ea2ff45fb90210c5a18dc3a08bf918021e543ee40c5871a0ffc42c873b030e217402b808501cd030e48c81cf01d500ce1d783b307522fb41da8b53123200a45f781cf07fa0e3428d803301862cac2d080c5172603ae319863f0c7a18e45fc8c0117e62fdc3ca87f1078249ac5e540c58caa185c32983bf018a02245f98aed0c6a30045fb87f102464ab2062c1b710c248ac91d889d07de034a061c38d076a0ecc1d78b5307522fb448c802917de03140c280f507fa00cc28d8617039e05045c980c301d62184083923b17fa2be40698bfb05a61a845eb41418caa185c319863f0c722e345fc8c0117ee2fac3ca87f10782164c6998efe81d7146c32a86170ca6073c04480c317e648ac576863518022fdc3f885931139031628d8bed16a6195430b8653039e213c42c814112e207045c9808917e62bb431a8c0117ee1fc42c986508067195400b801b22be2caa014c3b507660ebc5a983a917da0ff41c687c900522bd4019840d123203ac0c2818701ea015c02d8bf1018a005c0a48aeb165d03161c683af07660ea45f683b516a6073c3e4802915ea00cc206891901d6061c062861708f2300431f8aed17262fcc1df81b70a22218491d8af9202a2fec3758be488f30e341d783b307522fb41da8b53039e1f240148af50066103448c80eb030e031430b84790c6618bc5c98bf321ea16044308bfd24762be434f8bfa88f30ebc1d983a917da0ed45a987c90066103448c861717f21e542e583b307520ebc5f683c111aa0b464bd87de818b103430b80c505a22e4c319863f17f230041e0879524da172a168c40d0c2e0efc0448bf3082e2bb43178bf718022fe43f887950b96242448188d50e7622744bd81b50aea1f72075cbed16a6103448c8617109e25c4481814103822e4c0448bf315da18bc07541c18c2e18cc31f8bf918020f048364141909e240c9158bed16a6246430b885d172618cc31f80eb97f230043ca85ca80670ebc1d9802915ea1f241da8b5307522fb41c683f30caa163c2d985a70b6a37845fe8bf716560d24075803319fe015c02d8bf108f2136a075c0c9030a214c423887903922e4a064c14b028100ce1d783b30b6a2cac2d98bfd06921fd42d38bf7076a2d4c6f0858f0caa073c1d48bed071a0fcc0428033018e03240758035806a0612075c85310ae452c42383f1116221e41de862117262f940588bf2806716d4595801917ae37840c48855247621fc3518bfa80530ed41d983af16a6073c1d48bed071a0ffc1f98033165600a432a858f0b66169c6f08bfd17ee1fd41a481c1002e03ac07480570312214c42b884710f22e4c0508be5077a0b441f88bfb058e1a8c5eb41c18692203401ac14b029e07145c94029875e0ecc0198b2b0f920ed45a983a9071a0ffc2068029168603ac0428017006a2f5c1a2859701ea0704597459797da2d4c48c880d030a165c4278bf724561ee248cc14f02ae2e4c3198bf883830ecc1d783ff005203ac01a8bd716861f240198b2b038215b420f89688643240c2e541c1875e0d143e4840d0c2e0ed41d98b53039e1c5c395855917fa136c3fa85a317e21dc44ab89150a1614145f940298f9210341d783b3144600cc59580570642005c014803501ae2f5c1a291e907660ebc1c683b516a619345fa83a917da0fcc0a08187109e25c4915891903822e4a48cc61707660ea41d78bed077e06d4091906f17ed0c863e4840d0c2e0ebc1d9803316560ed45a983a917da0ff41c683ff07e603a40218919001e026c008808106522e4c6708beb029e0efc59783209233010c51180068f73185c5f686390c5a2e4c3dc885d877e06da019c3fd006645823e4c3b507660ebc5a983a917da0ff41c683ff0cba183c3e4860b0c0a2fc45fc815710ba214c42a914b108e48ec59b8919006604640a4491996a62fd4595891901d603a402180809233005c01a891917ad2cde5a98bf1166e2fb45fc815717ea073c0418af500b6145c5ed81151656398c7378cdf0b3a22c42e18e6b203b1b0c1074bdba2c2005c01b80d505a6))) (q (q (ReplayFast.packedGroup 6 0x2fb41da8b5301862fe40ab85f30fee00a433286570a12073c1fe838d07e603145fe82031726032c0838af500b603ac0c3919d17ed041e1d783b307522fb41da8b53005214243fb80c317f2055c2f981cf0a5e14945f78bf30b3e121c2e4889c81d71fdc0e7805b030e06c48a58085116249742d18b2a819717cc0e78a2301ea22048a588b10b3e16542d18bef17ee2cac40f8b5124e2001a062c3b3075e2fc40628c010186288c1fe83f30eb214f2062c3b307520ebc5f683b516a6030c5fc81570be600a433283fd07821e5430e80c517fa40843a093d10fb9031630e83b307520ebc5f6879507820ed45a985f30fee00a428481cf07fa0e341f980c501ea1f7c4bd89151d5e165446740c58c3a1e541e081070fba1d0421240c380520ed41d983af16a60ea45f680c317fa03143c187a118020f040658bf10bfa03ac29a8bf6820f17f428481cf12ea25ec8a589151096167c57a852f17dd032e284852b0a3e2bd45f982d70c4e48fa062c0290cbe1f341d98029018a14ac32b865f076a032c2f48559233e1352065c3b3075e0314511849517a903161d983af01860ed45a98bf10bfa0314398853507660ebc5fe87f70052199432b85090cbe0ed45a981cf14460ea45f6838d07e62fdc2ca80eb18024f7433f86c30dde1bc42f48bf317ca052c31083bd059619441b688591656032c5c640eb8b2a1fdc0148509076a0ecc1d78b53039e0ea40a08bec818b00a432f87cc81871fdc014865f0e561f341fe80290cca40843a08509076a0ecc1d78b53039e288c1d48bed0f061e843d2867f18021a641e08bef0a6a2fdc2c986230fba25dc4bd88ff122a15ec2fe843117e2147c5f94029875e0ecc51183b516a60ea45f683fd0052190c32585f90be62fd45fc80c318020f040628bfd0b5e1cac810874101d62fec8a78979180a1c1c16a90bd17ae1e9434d867e81d71a4c8a890bc818b0ecc1d483af17da030c60083c1076a2d4c01485f317f217e45fa8ba717ee17f45f886430bd6288c3248745172618cc20685b1165603143c192b311e9031685e8bd50abe1b0c26840c387660ebc1da8b53005217cc5fc85f917ea288c5db85af0b622ff459580c317f61b8c0d340c387e60ecc1d783b516a617cc5fc86310f421fb43a085f917ea192c511820d05962f943788bd5217900d63288859006900ce3ba840c80530ecc1d7802917de030c5fd8519006603141f981150c0a10340d68b2b020e03ac6008bf5178e16bc5fb8bfd0c461d145dd40eb875e0ecc0148033018a030c08a8605081a06b4595858f01d62fbc5fd8519076a2d4c0e783a917da0e341ff83f3020e30041e081c10ef216a43e68bf70f06188c8cc41c198020f045f78bfb0a32073c5fe86a7069219e48a486f705ae2bd405280e90192005c49c41ad8b1e0ecc1d78bef17f614641da8b53039e0ea45f683f30b6e16ac5fe8bf7020e30040a0c3c10c461d148e3411581d60ecc1d78bf9022a0ecc1d7802917de030c5fd8519006603141da8b5307522fb41fe838d07fe1034307860b17e22fd420a8599028230043798be515d224ec42b88a91102118c07a8b2f002e052208ac3b307520ebc5f683b516a62fe40ab80eb09ba00a45f780c317f6146406281cf071a0ffc1f9865d0b1e04540d685b70b561a9c5fb86810c321f3444e8783064106b65fa858f17da2d4c5fc815717de2fec28c81cf16562cbc0d6888117ee21548a585a9180a22c45fe8dfd15d2187c49c8af5002e0fb208ac3b3075e00a45f780c317f6146401983b516a60ea41c683ff07e62f1c0e040eb87660ebc0148bef01862fec28c8033018a0ed45a983a917da0e341ff83f317e604545fc80eb0c162f1c20681c197ee16c40d68b2a822b18142068605020e1bd433c86c10d4e1de43e641078c0a1e843f681a50f9903ae5fa85990a32073c0ab861b122a194449d885919aa37f4440818717ae2bd459780570062441a061c0c507660ebc0148bef076a2d4c0e78a2307522fb41fe80c317fa167c0758c010dc61bac3748be517e61434083811517ee069c5fc861b0ca2216444080f520d5069e30287a117a21f3208ac50d08621884459889d11a244d423084ed002e021404581c0820f0ecc1d7802917de03ac600803301862ff4062860b178e10345fb85b116560d241da83b3075e2d4c0e78a2307522fb41c686e30dd61ba45f28bf3077a2f2c65b867f058e1a5c5eb40eb87660ebc0618bfd00660ea45f683c1020e10340758bc70b622fdc59586230e8a453c90988f481d70ecc1d7811517e200cc083840d01d60ea45f683c100522fbc0618bfd0b3e288c0d38bf70c461d148a78977232e1dbc3b583470e2e2f5c3e6869722a1069e1d983af07522fb41da8b5307fa0e341f985ab16562cbc0d384258e8e0cb45f541c1971e2bd20d3c3c111ea25344a7897122961f84440818917e62fe402b8dfe822b00cc083840d01d60ecc1d780c317fa00a45f783b516a60e3425381a70c56189c3118b9317e62fdc5e385ab17ea2cac5978115082a07045f587471e960d163418424838331645b180a302962bd400d8938834f0ecc1d7802917de144c0198107081a0ea45f683c101862ff42cf80c5076a2d4c0e7838d0ca2227442c8971229e1d143a38bf717d62f1c2d58803165e2e4c0c2814b16c5050628981cf02ae1e545c8861d203e) (ReplayFast.packedGroup 6 0x77433f483d80922d1240fc3cf03f607e41a78b20822b16bc9af406ba43a002c23e8969007a14ac17a809700d60452401c71104411f861f983ff05810fbe38883ee8f9712ec13986e08f93139c21d477d8d6a1c4c4af42ff8efa158c17f4561a40248e423486350ac11eee29d85390b9e1ee62c2840c8eb3178c26484c3098e014c2ad854d081a1cc439dc63918e91cc60b9816d074e3552378c4bb19e11bbe0528df88da30b6c12683f505811a6e13791c48d331aec9244693864a0c9c14346699a8e0a9c6b8465f89ba2eba327d0cf225d19362588dd88ac310a4215851f0ac1192e5d0923119e1192625d8c888c8f01545a24643a5aa045a30cd20703d117ae29a85c08b9714f429c85bb0a7e43722e4ccf109ce46e22e0c16d188205c22cbc045031632848718c4102d916060c58b3f20762efa2bdc6f901aa1bd221ec43d0ced15d62738806887b221c460843d0ade3d9c20d455f8d1a320a2a3c5390b7619a228cc3ff080a0c2a245c8c111be122c20c451186fe1712276c4af2249102644388c10876102420c43138bc60c4c29e44bd8a7e362224bc5d3115d12562ad86d088f32b8c29e44638ab62c12230c55d1609117e25b90f6884b46cc08943ef8d1a19da189c6790bc6014c18943ed8b56044a1e0c2e301c50db606d80b4868f113c93d8aec868718bc5b284270a42141c29c85cf082d0c8629e8313978614ea101c0010d86128c3a1879c839712dc0bb41c187c24e820d6c83d00b2072a0d3c7e30d821bda0c3c50d09d905260e885f902060c4a01ac7210069050630e83c70e8e1f74909876e826717fc1d08186822b0b740734107870a0c441e8826281d71f3c1d98d8281ab0f7c3f640cf84e61adc0f5886f10d6237c85f891110921232065c5a7081903261e78b20818b146c2d0801b0682040469040c39bfa125c57c409f8cea19cc87040838aba14e203cc599082a463201ac3430ee100a61d983af076a0ff45a980290cca030c06283b3075e00a401a8af50a5e2fbc0618bf50a562fc420a853117f61fdc1c683fd076a2d4c04f85f90a12073c8c783b3075e00a401a8af50a4a2fcc2978bef0a622fec1da8b5301862fd42fc86570a12073c51183a917da0ff41c683f30c4e188430d862918022fdc5fc8b930f421d6449b87ed17fa2fac3a0833d07762bcc8a4894f0596452c5f281850142032201ac0c300520ebc1d98a23076a2d4c1d48bed07fa0e341f980cb006a191c03c8bef0a4e14842968bf117e62fec02d884b0c4e188430d82d710aa30045fb8bf924761e843ac887f126e2ff40428beb067a03241dd895c80f30fcc1c683fd076a0ebc1d983a917da00a406180cb006a2d4c04f8bf50bf201e4064818510a6465c47b808317e6147c5f884150a8d020e0148657075e0ecc51183fd07e6189c310861b0c5230045fb8bf917261e843ac8c590fda2ff45f58741067a2bca03cc3f3071a0ff41da83af07660ea45f680290186032c01a86470cae142432f8b53039e288c042807917e6189c310861b18022fdc5fc87a10eb224dc5fe8beb067a0eec0418bfb0a521bac5f8865b17ca016c2f482c902962572041c2d7229101e628f852317e22fec02d8079109500d65a9809f17ea17e432b8509039e020c5fd87f70069020e05f8b5317ea17e4284852d0a522fbc5f88083082a016c4b3842719f9032e1fe8b530cca031607a8145165d027e5fa85990b3a16445f78b2b17ee149c297852d17e22bd45fd80c5109603d404f40c58b822152061c029076a0ecc1d78b53039e0ea45f683fd071a030c5fd852d0a6214a45f78af517e20314327859f0b2616845fe8bf716561cac58c86a11bee2fac5eb80f507760b4c19c931a818b0ed41d983af16a600a40618bfb0a522fc42fe852317e614c457a852d17de14240e7838d018a03d4425885510b248ec06783b507660ebc5a9802901862fec2948bf10a622bd402d852d17de14243fa83ef17fa0354350801d17ad03161da83b3075e2d4c01480c317f614a45f885fd0a622bd402d852317e614b45f786650a120ea45f683fd071a0fcc07580c511d2041c46b841308be12f421880ca820f0fcc1c683af07660ea45f683b516a600a428480c317f614c457a852917e2016c2fe83fd0cca14b45f780eb018a148c5f981cf246e1cac5fe87f5019f19445e5861b01972fdc29a8bf8818b216459e8187019e021406440c38052199428483b507660ebc5a981cf07522fb41fe87f701862fe42f980c50a56149c28f8af517de2fcc30d80cb17ee2f2c2c9843110b222cc44088d101ea1184075c0170036052459540cb87660ebc0618bf90052031428f8bf30c36149c5f7852b15ea0ed45a985f30fee14240e780cb17fa167c48a893b1bf9032e1d983a9075e2fb41da8b5301862fe4065888101ea00a4062851f17e6186c2958af50be61fdc3328509039e288c1fe838d07e640843ac874118020f049f49187238e04cc59540cb87660ebc0618bf90052031428f8bf30c36149c5f783b516a617cc3fb86650a12073c51183a917da0ff41f9884f229625c4458859f17fa40843ac87410f763002062c3b307520ebc5f683b516a6030c5fc81570be600a4284838d07e62fc406286190c36187c5fb8bf3172614942908af517de016c16b818703622154042923b16a2035400d8b2a818b0ecc1d78bf10752)) (q (ReplayFast.packedGroup 6 0x16d43d08a1712b205ac6e889dc942f2b3c3b3867b1b52298a4acc67b03ba0eb41848c93061516d60ef832f0f4e29e209bc9fd0eda2a341df81cd014e19ec19a811b159a32ac4de85b514c60d341aa8c21142e256409b8391072a28c456788f30d51256616382d514961bac56541378b461fd40ee83f1196e49444ac813701ea0c3c38b87708b6b029c0ef85b505da32ac4de811b159a1db4053867b14f230843b187a70f422b3c6d4c7391b6132ae08d8acd0eda029c33d81df06a20d5c53c876314c61e9c3d08acf0e721c7c7c98ab7a062229e18f909e8f4f2a344fe81df000a2b240b9815d1fb23d6418f8fba8edb029c3d4853c8baf077c2dac7e3065d0b3652a874514a1068e54b87451525029e0538eff03460b342bc81df065e15cc766853906663d642d7811b0f02020c6d442cd8346029c78b8eff03be0cbc166857306660b4429e45738e8a1d24541433395be1d3453f42cd83be0cbc7c682f71bfe2a0c3a2853914fe0ad478493ad1071068e0538eff03462b44066800303be0cbc53c874705ee2b34226844f09fe0b3217bc1df1f1a0c7c81542d1800611342d98dac834733240d141b581ea1c5c395872f02162b3c53189dd066e0e6c17b8bb283472b440538eff0346077c1978a790e8e349456641a3814e3bfc0ef82d1065e29e40d181df24fe3b920d1c7831e2e2b440f082d1034605f44bd8863014e1a341e68b010cfa0ccc7c78f81036a1afc64e814b0b763c843d843339dfe077c1978a79024e3c5a0d1ceff1e2e292c56883cd160203340ef8783034602340438ab713321494206817d0c5e25ec564886302b606d4093833285a33c5c77f808503472b441e68b0103be1e0c1978a79024e06e443182d082a30d5475740a79e2e3bfc7ca81271dfe029c7668fd8814f3bfc78b88a71f2a3d2c58087831506175c4bb919714f237fc0a581a31df61db44e9815114f61e9c2da8a81211a17fc2b980a70a1246c424d476d819a000c00281e1074e4e7c0ce838114ae0fd41e8876d1956457a7a5ca791bfe19f43d68a6f1d9a14e47ec814f13a6042c6b245b5800616d2793c2571f5516d622685b51b593c860ef81e107a21f841c04f179dfe28144fe81df065e27c4782c74d02563e526d6c0cd000649ec6d6844e8663077c19848a7914e3bfe3af811b0eca3bfc1f993ce9cdf16447378a9a9dff1d7c77f80cd0ee61f5277fc75f02361d9433e87ad1dc70f3c9e74ad983c2059c9dd46d98dae1b6456c429d83ba0a748054ee18a4a00f2735c70b1cd53abe0ee92a49cdf16642c98ac09cd703340ef81e1034e2ea4160862f0bab13d420641578baa055c0a789fe9cc72ac451588b313b1396e1ef83d10f59385600493e49bff06842b78c21025a26c26fcc62b00f12e060e9859317013786301862d081936a60778f0c97cb2f942064d2fa3f234bc0d24da38b16112261bcc371669366e2ee840c96d3174c2ab8536864f115c5b44325864e0c941c54bbf977e14e26c4cf2701da3daa6c1ce5b04e63b8a6aac96924aa11f40d48bb1048e01dc02082b586ae0ad2699c269035133fe0778f5699fb0dec1c54ce1860e046266fcc8b096e030446c90fd16ad3356008844a99231a3c8664c578012010c06b9302983330bc895929c98030a7c867919a97f7004c1094b618316467a40bc4690d061a9c2d793f4825f205c88090d7004604bc5b04af588d22bd25fcc0ef1ce92fbe73480ed1ce1259605a92e7016d0dfe0f0805106fe2594003817301562fba5fbd0fd21ae019c20e8175249d2fce13c913897e309c48e24bef87ba315a5c0c51b11612de621880891e090d061a08399020245e40c24b7797022ddc2fb85f916f12dde5c08b770bfe32425c0c5f50bf617f45c0460f8c1e13425f6c2f31f251cb61d7872c97d7073403c4be58b5214e25edc10102062982486cb11110e2cd2472c4150bea152a03cc5130bea01e21e5c7f10796188c45a44c18bea166448688e509811f76770821f1c291cb61ac872d0615175e1e687dc8267175c0994bd7966218b42668c1a97ab14a42064bc38d224ddc33f4bbb898610325dcc62f0c6602f25d7c49d174e113a5cbc3131b85127e02985d90cae194c26d849e966b1a3459a4b938d06370a5c8c18b02212e3625d82791b6a107220dc41b246230625b3c04f16892d8e2c38b538aa610320d6c2cf03592d4603e8b6700fd2cf63619367000211247da84a0966f19cc91a454b8b3a152a58dc3f507fa0e0a586c5210a5e02d257ac683089a34ac2254af38d0e366a244c457091210e4247856f0b763c8420d4aeb8bc60c82571c639188125f6923841c92f31774691490b89fe242a377c5250ddd25d634090c89033206445d8cf092cf44648b3495f99b208420eac71303a924268b5890892a7171c5de494f83462ee24a6d17103ed24661e783d902d5245667383dd02d524265cb8301071524161178325042113b635b84ec91ef0cb41f9830c91eb3d740768f1691d319948c4406b847a01aa46bc2d9051923562c58478919f113c93d862f0c0237cc20648a1871e2c34450837084f716d42d886650cba09ec26948b3859e17fc0d648a987a22c82265c3a30995220644e91370af921fe317851f081921e62d9878090d71a0c45f925516360a4c2d286090c6a3564206485b88d21a0c2c5844927ea36a429e484b8d0a) (ReplayFast.packedGroup 6 0x278c60a8a69059e0312099cab700062de401d878302962f6c5f589cb142a0cd41aa81e105d20ff41488a11128204444c187f50b3e324c65b897f139226bc16784eb136605a44df8141138e1e84099871f138932de00d8981131604060808cab83ba07847348f1f04de3cca4a0c9b1131a274c52b81011281324e0ee81e11c6238dc1378e0494230444001803b14521fe43b68e189397000c01d81dd03c228444d489851396006c620828f140d310602c8e04982b07740f0899f13c601641478a3697d72de433d91d697b72de41df4bd98c3606e24b5c1dd0e5a046c019827d1d320774397872d0e92044a452c8a512d627423c0c05f0f021b4c7524b79806618e406685a7081a2de4236858c8267271409989a48287042c0a14b99806618e433e81c316b631047284b79806618e40668b78956f00cc31c80cd03be0cbc55b8b798b4e31242064ab78066077c19783d906520d3c553c75b11f9245e06687d481bb000c279844a80673b3406e80cd122e1034019867d0a72153c0e281c1262e0fcc53ec7d50f59203e845880f200d26e60ee830f137a270c4d789b5138a26e438f84312115285e0f08381074e0e8c0884a158cf64e3a505c017003e006c505898b05ce46a24ecc67b03ba0c3c18487c70e6d27264d289ab00b225fa4cec7211e7d260e0e981d112fd25b637580b6855b000c002867d055a34724b5c8a517b626ba48bd3d5006523fe11289851ce626a247ec67b0d59184e3b1861311fa270c4d789bb0e42229479f48fd91fa29fc52b8a770e4204147a848fd824a3e52309cacd1582298c39086131e7d238e2a7840c916727044d586d5138922963098c15137522863af832e900b2fb478645739d4e201473f40dd8ae6148c06e85be83670d6c0d9457381ba15cc019485f8cfa2c8417087ad07660e2a36cc1dd03c20fcc993405f8db2017c51547c183ba07843e08e668f4707847ce45738cae19f437b86f509ea476a199c57306662b322b9c57315a21d1c53c47a1800a1e843d181708ff3273451181011355017e36c805f13991f967838f010962398236cc7e500b21b623f2c98100ba27623e0c7f904de09c473647498cfa058c3a446d980be264a369c6d90da51e9e0ef81dd1d1e3a1c10f8e0680bf2e6402f898683632e640d847819cc6264a3b6c987003626aa018c1df03ba0b9c018824c8ecf164c9e946d780ba1b5c946474982c21eba369ca350da628e22f3c2d905c227a42908a18806f1c2c332867b0cfa1e0494486a9006e148416d86f886fb04cc5d98b9912d60df44ce44eb877622821b6c1df0cfa078429282eb0df10c1691d88f1180a034427584b71a0106e61b585ef240904de27a8003000a19f405b85310df1029e27a8003000a029a06ec65700660f8450a40a7855a037405b40378e1619ec0ef81dd0d521a9c23f824c806719ec0ef80a7026e00cc33281b9006e046c2f3832f0f023e542eb835f1072005c3a4847f0d5600c4124830507be1bcc1b6430581ea142433d800503ba07843c187e913d20e2c28f838d0f8e0c1439f810b00fa0a3c3b389831406272445989ea8ecf0734312812d14fa29c45398a810b261d9a1b6c00303be00140ee81e105b609341b682c08ecf17ec3fb86d3251e1f023a5c74b13da022c4c1474b811a02244c447498a62000c47e433d800614c4296803c806f029c3f1874b0e9206e4001803324f6199409b81df065e175c0d9835b22be005c01b8031067a04b4538898d077e148c5bc8a74877f19ec353433d877e19ec4f88a0113ea0cf435385090a4627e421888e28e97000c01980a70cf6001458685b50dd61a9a3a4c1b91f2a179e3f180a68b6b000c00280b30a4a02f22bec5290df111c62f985ef13b10efe2ca8593153d0d1e3f98a6914c227bc52d871d17d50bde2fb85fb154d06e63a08003006649ec09b80a703be0cbc7668cc90a7a14e43d481b90bae15e41a382f71fa227c4537814f13a50d1e08592cf07fa37da0dcc74103721d2c0ee81e11f023e3c1108f908373077c1978003000a27c453781b914ea1bcc2928a3f131a02cc0438ec6837327c41df81df03c206e4763808d068d06e64f88625000600140428b0d037229c442f8593086223fc2be4347811228fc4c683df05d70b741604033806646c43b380a68067029c06680030066113423883468067029c2da8033026e175c3d387490eda19ec2f386a7014e16d409b85d71f1a1ba417547a78eda04dc2da85d7014e07744d88a7f0a7a14e43d0849b1502153c50e830f14ae3d8c38f8bed122d1d9e06687668edb029c0668d250ecf1f9c2064033819a1f9401987628e931d247ca45e78a7a1c0c24d45d79bfe30844d345b58bae029a0dac9ed024626b20d9c67b0d5a14b44054137814e1f8c3c1876d026e2b3405385b50f4206d45468acf072a0b440ef89fd03c23e547c08f731f1a1a3c0ac85bb077e1e0c7ac83710bce22947c788630d7e32740d941b5951a2b3c1ca81df065e29e44fe867b024226f478485b710721c5c07a81b515821cfc2fb93db0f7e27744b6814f17b104de0ef832f14f204dc3b680a7142e1d9c3d087a68ecf1d9c0ef832f14f219ec5678c9314c61ce438f8ab699272b3c4fe81df065e29e409089bd0ece2a3433d8005056a2564560873702d6277438e814f1fad285e3b381370eda2a344fe80a7000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18dc3ed83c2806b2b4c16c85e701be19ec01980cd0cfa00d435385a9031310340bcc6351d7100d656982d90bce035c377867b0066037c06688f3078610342d486ad049616ac03985a5018a229403b8b770ace163c00b805700b21b6445b8a0f10be0e34374803514be27bc52e8a6b0c520d1a01ac67b085205e401a8f3682f326d44eb8179153100d66058189109e214c9159197006a27ec5248ab515160234314814f10b900d620a80348ddf1bb43fc45e78dde15942f389168ddf2b4c16c88450dde1fe406c8033019a19ec35586ad11e616a41e1840c908b0b644a0805900660334001867b000a16d405e8635108a103201ac035155d2506171867d171e440c07449178cf6159408d86a6908b16a442248d78cf622ce2d486ac85b300cc16c85a70cf616a400185ab007621163e086ac8ff3077c33e81e115de396c3f487db91e61bd23e0c5a70b5219ec2b286a70bcf0ff445b42d983ba078416c88f30766235c2f347a38d7e36822f3c0cd0cfa07740f086f90dee2bb42f3828c8edb02d428285d48e9705f43ed8a010e8e27c216ccad3019a00140ee81e10786103416c852925b63b9a16cc0cd0786103402c800303be001433e81e10db20b6428f80b515de1be23a4c67d0f562b643d642d9800a077456983c303c201f41d8828d05b2033420680330cfa1be40d384eb89e21632269cc1b09a50f0e019867d0c5a377a0a0c74b13f226540438a4680b305042f2805883072114928914b12ae060c4e889e3006a276a02cc03300b2300a1bec40d0b560df20a0c05916b605021bec0e701ca0b9c59942eb83be0784175414180b200cc33e8ae30f61016601981410c7201641f089de80b3016405180a115f9050602c80a1006618e406681370819016655b80330c7203345bc80590b5610340a08b9901ba36f42c64141806618e406680590b56103400180050282300c27a8964828300cc02c8b790b560504001835f007a046c33e824906ee39420a0c63907c20df4068c7570b1901660198639019a19f40ee805901a20eb4275811b0b520504396840d07861eb41f08dbb014e0e2a275cb79000600ec13e80d086fb18e4066840d01ba072213ec67b26fe4e42068c27d160a016406883b5019a1f54019805904fa18e40688bc7076a2de4066872b06fa11840cf437d800a0df42b4807e86fb19ec47986a684fb016406880330cfa3594275811704fa0f8429a87b081a301640018b79007600cc31c80cd0cf6077c33e81dd0e9203442d2840d06fa1ce408d84eb0f5a36ec053824d143113ae06683d3142e4a0a1bec0330e9219f41be85350f561ebc1f08a1686fb00cc2d280cd0cf619f40cc92830ada1ebc5eb842881a3000c01d8033019a19ec0ef867d03ba045c39f819b25060ffc1fe87ad049a3a6447e405980062de401d80330c72033433d800503ba078402c807d00f603441728529051a10341fe85a90aca1ab2068c37d05c21262062c67b03ba044c39b830e80b300cc066867d03ba031402c83c301a20c3c21284eb0a6a1eba275c0cd00b23344068c0c500b22de4001803b01a219ec0ee84eb0e5a1ab2275c0330c72031402c83c316f2000c01d80d10cf619f43d687af1b76126495480cd0b5210343758136893319ec35543c383c212621bec0030785040633d81df03ba0df202cc0590202000c5bc83c3807619ec0ef81dd077e0df608d8d5680b304440628b79006618e4066867b0cfa01642d2840d0a5210a429a856d06fa1ce43e387a303821ec21bec0330cfa001431c80cd0b4a1034291853500061cac3d787ab12da456a02cc11100b209a40198639019a19ec452837d0e7a1f042d48bd500bd0df6066867d06fa0fcc1e983e114f90df6062827da54e00ca080c0c5006618e408041c5800600ec081c67b27210166569805882030fdc0e2405980b203140018b7900762adc0198639019a19ec5128a29130e27343b6833b0b42146c08080d1140e0b4c08180f5084a34842d2805f081a071e29486aa820719ec0ee830f1c32040c517872f0d59040608887f91c3101660628b79156e00cc31c81dd03c226c413e897f134a000c01d805901a226a41128c4081a303340ef81dd06aa2854126851912aa1cbc212405992fe269402c82cf04d226d428d80030076260c4d78c93044a26a408091a907ea0ff408d81c70f46270c04289b30fea034491d8ae6820307841ff82db0f46303c74840c580062de401d8ab703be07740a580c50236050408089b112fe26944d7833707320df413482cf00b2324c11289a90d42093416d89c107fe26b43fb83c312ba204c45288b30e56245a1bec10103ba078413ec28f135504065bc80c502820444001803b02020df413e84eb0ee6046c001803b0cf61e8447985650d551e86001803b03ba28a4511876d1ac113ae01985a902364084582437d806618e406685a9081a142408d814b16f219ec0ef800503ba1e0c74c87a10e2e1cfc50c870b0aca09345a28559139a28e416184d506f905060ee896b061e1cbc58241018236000c01d810114b627444c58a0b188104ce8ca818482030444001803b0266324c00d8101130104ce08089d6818b000c5bc803b03c22f6c5f589cb142a0ba41fe83550522044450880c5136a275c0808a5a818b2de45ed8beb1396000c01d8a1506aa078417483fd0522284409989c3133e) (q (ReplayFast.packedGroup 6 0x18d43874135811a040402c82db026a066c2e683610e1d066e04680590066033431b87e90fc60fa209ac10105b6023409a80f500b200cc06681c503360b641bb86370fd20fa21bbc101019a071404680590a1d0b6604681010fc617341bb811b069e36f20e2c08d07fa21141db87e3006d02360ee813501ea0c3c0808033019a000c0ef81e10b4a16ac2d388a5038a1fa416c803b05ce023416080d7160a0662046c035026a077407a830f006616942d583c300b20bdc16c8017114a0334046838d0ff10f0e51189ab020a28ba17bc1cd03a2269a16cc0330b5604040ee813501ea0c3c2d288a50b4e16a40668a1507fa1fe2046c1c50fc604043f48b55006616ac2d481dd026a03d41878059011a27bc52b8a69135e28f41e281210fea0b14448408d8006016401985ab038a1f8c08087e916aa077409a80f5061e169445285a70b52163c06680051ac200ec5a28583160a06646b28c5700ea0f0c474808d136227144dd89b7107626b2046c10513f629dc54c8ab514922b141e281210a1a023417b88ac838b077409a80f5061e00cc2d285ab114a03341db87f8826b0b6409a83b70202016406681c50a1f1734429870e876f0fcc3a441c5819a1f5401985ab0b4a04d416c8101019a19f43d587ad188a054408b413585b2040402c8033019a18dc3f487e3026a10141fe835b06aa143c20685a5022e1fe209ac0330fc60edc08089e10fd218dc16c803500b219ec0ee80370b4a16ac2d38643142a0c3c0e2801707161a9c1c683b50dd60f0c09a8f3f0c1f1bbc308871d14d104d651789fb14ee26ec52483c5058a04d201bc0cd006e10321dbc11b23a50b6601982d9076e1ea430785a38b4a14ea1dbc7df0066016401a810105b205442d186d906c21c3c2d3867b0cca306c3d083d105d616a40e285a5019a00140f08b4507ca0e041fe83b68fbf016416c800503c21fcc1fa87de8fe719f437e87f309fa00cc02c803502020b640a885a30db20d8438785a70cf6199460d87a10b5207142d280cd076f46a410593c5076d1fce33e86fd0066016401a810105b205442d186d906c21c3c2d3867b0cca306c3d085a9038a033400280e701021fcc1f987d510b91fce01a8005020200cc02c82d906c21c3c2d386d90b4616a40e2866502a219ec60d87a101ce020433e86fd019a1fcc1c583a910bb1eac405c49109a11fce02c800503c21f7e1fe93f68f43169c002807b19561e82387c0cd0006001433e840d0e1e217c36ac1df03c21b52387c4f51d821db236cc5a305b2040402c8033019a000c0ef80050cfa07842d5835b0c1e33cc3b6836117d21bdc36ac3d112c50d86019867d0c6a21141b086d88b470b6401983ed0b46183e08084eb80b200cc06686370fd21f8c275840c8b47033401985a30cfa14d46fa45a3822604641ab8eae87db16941f642d980660b642e685ab0b46169408945a380660b642e6867d0f621eb401a85350b4600145a245cd8cfa1ec41a380590066033420688f307e60ffc735850e8b4719ec03886650b52183c1dbc00501020edc002808103ba0c3c6558a37133a288a1dbccab145d0b6602c8347020200cc066867b0fd21f8c275840d0b52169c3538033068e033402c803502021fa43f184eb081a16942d485a70b560774089830f038a0edc00286e90dd62d140028003017a19ec2d385a50856033412580e909a20b621dbc7e9006a0e2c72783b6838b101417381c489d719f4332850f0e1e0b6c27586f88a1f199406683e98006077c002867d03c20fa4494858c87871fcc3fa8adc820300cc0ee800300b20404187850f0cfa0c2c1d78eaf0f5e168c2d583f30786146406681df000a07841f4885c8b4714d4321450f82020f0c0ee851900b200cc066800303be001433e81e107ea4dfc1f4c4170b4e159c20680b50a5a0b0437c43c3819a33441e143cd83720dae4fb8ab30a1e05f2080c0cd101604020dcc3cd037206dc430886311e225ec3ef8abf06d62b5a1e6c9f913fe17bc1b584870b9a23b20dcc1cd07d20f341e28abf15be2b5c541850b03720d442d189c6820300cc08085a7019a105c01a80590006077c002867d03c210342b385090a4e2c342968c49094201fc37a86f90fd21f8485687d50656474c4a0895513ee28ac5398aaf155a2ac450981cd078a0e5c36a897292ab19ec369829d1b8633ec752494193de288c4c58a6714be297404486d6902312ec40846ef8e461842080c0cd02020ffc50c87d50786103446b8032820300cc08085ab0dde211442e433d800600f419e836d81b60db242fc6f70a461bf2377c6ef10be0402479c0cd0cfa29f242fc0330b5624a4001867b10be0fd408d8dbd0b1a18b41e186d911a64af4085923d1e8e49e236cc059006600140f0862d0db1217e019867d10ba0e2c31a8637068e0d861e886fc820304043778361071600cc42288d710bb033450c840c908b0f0c1d483468e930ed43a4436182360d82405c3c31bca0d1a080c845000600fc080880a908b1fa41f986ef0066033442287610b521c2c20688538faa0f0a422c3f50066474c47e47f9960a066a3edc523077d1bbe019867b16321ab236cce0d068d021e4f58087130d179e01e8b330a4a39da2b3c5a70a5e10321a3c0330cfa18b49c342d9800a020400180bd0282017c72f40358066033433e82d9006a105c2d3852f081a) (ReplayFast.packedGroup 6 0x1a9a440c9371b02113a43fc71510ef1af43ed487380a62d12434d27506ce218e2b785bb1939218613886b90d1a328a42fc03322a12176437887717cd214e34892ec80c309bc060922f053e21a4437911d104e0184047484591861b320a1c5b1028520ee2d58de0902b16a43fcc52b1bc101de03b8cd28c431884218859311011fce02580bc8eef08ec33c87770d5219f4482881516dd1fa625d8279015e479a205c05507f6196c27e85c5056e2dcc6b8840b01711f7e02382851a6d08d611a921c8fb71a3c88692108f9f01149b647cb8cf2386a3e3c4a716d5119e2338583089900a601487ce8f8b132432d47b189f6103238ec71d0f6230a43918c348f631c8438f8c2a8e3b2ffc5fe871d17e91eae8cb876e8f530ed49db47a181da3e62039c2e300e64462132c40507fa0a54083c10704c91e765df81188e97173c2064749895e431420c853f08a234ba377c70d0d511b662d68bb68d2b31a474844378c0237cc21b462b8ee61a040bf84838d5a14b4241459d8ab6460a245c671091505262ce81488c530fdc48a46178d861e72307c6b92665158e2b191648c0714843ed437f8bca0dfa2e6c4f7167916fe35b90ea8acf0d3447b41ab8c3606aa2b0c52919710e1e32b83868a9700448fa450f8a7e183a281c6b9265d13ae35c87ca886f004c68243e98a7e39ba1e6c6830ac10ede2d7902087031a0c6ac43778c5e4e9204ec00f01390dae3408c7281930d3c06443618a0633521a3c60310fd0cee2d68fb486571b1461c43059706305a17fc689239d0bde35c8dec85e309c461342eb88da1a52163c2a5170d0b163b986810e6e0ebc63942c38ec618dc3b04205851e0b84773419d853e139c621915916d505f6138886f1116079c0f58255111e0cfc16382f1077a22aa06ec5a90819023636592c280f314bc072405984f248ba01ac009120100ce01a80dd006602342d485a7006f19ec37686a6806b037401b8033011a16a433d85a50e6e1f1c39e80350caa169c3328c1b0b56163c06680050cfa077402c8a2114a226b4521834900f2291426884db0922015c9bf830901ea323c4c4851b059e4b0203cc033011a169c2d285a90cf600dc39e807926fe276203cc033011a169402c8a490bea169c52184150b5626b42d48a51069200dc38b867b01ea0bfc2a58017003e2854504405981ba00dc019808d0b5219ec2d287370f8e01642d582f70e7a00d432a85a70cca306c2c78717019a000c0ee8783033a0d541848a1501ea0fb400b803b05ce1a9c1c586e907720b0c1748205079e01e451589f7155e2acc54382c502fa1fd4182407980f22a8c56f82eb158d01e63f8807913ea28a454f8a8502fa0b14182c3490722461203cc079140227ec175c34911c901e63f8862b02fa01e44bb8ac3232e0d243b842e985ee269c4da89bb1682271c6fc89b6858701d426d4205838a04ec421925112e2255c3a5877115bd071619d834914fd0676019808d0b4e235a06ec037006602342d4867b0b4a1cf432a85ab019a000c33e80dd033a02140e2820516662e3c37c4205838a00cc04680370b5219ec2d2873d0e6e1f1c06e867d06aa0b9c1c587e90df9071600180cd0066023433280370caa16a433d85a50e7a1cdc3e380dd033a02141be85a708960bb460d85ab000a07740f08297215a0b746198309254636f41f6818b04322d1403a81c526ee0814439910103d207841619376840b310c102868f20cd07160e286b90d7e42420e2c1dd05d23f540e28fb085d3077c0dc82c3038a0b660788f908587077421b900f1ec60c7c53941c5a65e44440f441b981e23dca0cec03300b2023401b86550b5219ec2d2873d0e6e1f1c06e85a70006199460d80cd000a19f40ee87830d4e1ab49bf82e906120e2c1f687e90dfa339c15f87b106fa2d142f2807518e206741c582bf036f03c4763419d9da63b54257836a81bb169c00185ab0b5200ec13e408d81ba1c2c046419b954a27dc0448992831327ac5168089130d023606e808d010a00cc066867d081a0d1c609813583be07840ce40dd8066033433e8189026a195c5d48ead0065023606e8033019a19ec04684170c6a05e676c840c811b016401980cd0006077c002867d03c202340bc8529081a378431b834706c2304c5e083d127720b7c3b682c082f3023406e8033019a19ec33e8179081a149c355408d80b200cc0668003000a19f40cd876d036e05e45d4840d0ace02320dbc00500b2000c0cd80bd057e03343b682ad006607843c185310dd6103430b862d068e21141c0838b0296046c1e6419b806603340ef867d03c2066c206834702f2304c0cec3d118a5066e01a867d000a128402c80cd03be07740f085090e162ea437a86f90fd242b43f082eb05820cac03f82c3033606944f58a2d130e28d45158a250c520c1472f83c510c2017c0db814b033906966c1826f04e2398209ac0dd0066033431a840d019a04d4019419b83ba078476e8eed1dde1f1472e4135882e2862080c26f04f23bba06ec033019a037431a840d0a46105c01b8033125206942c640dd89d6016401980cd0006001433e81e10f061bf437a82db0d4216fc20686170c5a0d1c42283610daa0f441c0838b010a1db40a5824b0372441c03a836a811b03742c640378066023408086370fc6066c2028036820304d4046810100b200cc33e85cd0dfa))) (q (ReplayFast.packedGroup 6 0x413a254c53b0b4a033448544878066033431785e88803095c01980cd210e21342f4840084af095c21acfd306a703c47c7425782ae03340198d17082e19ec31a85e90a761694206851f0852148c292853f0ade137450484a903c20c4421a8691087e231446490d7217e23746438fc51f9e35745b590c506a612c44c78a91225e4a320abca0900660784188800304ae14ec0ab84010c362a2454785c7090e3f44543884d0676112a30dc53d0a76169401980cd000607844e8884d15aa112a21aca090066078418881df1f761c049bb44018066078418881df205a421c21a857f1f1e0cbc84a831f14dd055e12b84010a7a15bc29d853f02ae0d4c21a8a09095214fc01981e121b612bc4fb4435941207847e9836f20a10d4e50484a90f2e0d4c34886771912221c21f848702be3f4a0abc2570a7614fc2008a09095200cc0f0831115122a3c0ab843489530784656443586a61a4430d8a0903c2248448f8c89250e258485f850b090e17bc22a879b1b96414444e912f11d5055e01981e106222a3c29d853f0a7a15bc5048003000a1c4c3c8878b152e2a540e089370c6e2f1c4f98a6f0a120f1459b8455086a3f4c84981570c8a35944ea4435839a186c27385bd0b8e358c92043539412077c81685c71f75095e2008a090066078418880cd03be16ec2f486310c5a2134469853f04ae3f4c8169051210e1a4435e836f15122a3421892870e261c548498d1b2129095e504803303c20c440ef835315a22a343c48acf0952346c3958257065e0cca1a9c53f086a0d4a310c03303c20c4454a8aa10862274221aca090d76100401981e10622346c25484ad0c422a5457089d10f2610d2310c03303c20c4450484ad08021aec3108a970f0a10d484587b521111886504803303c227443c68434895b2a2455f8789157912a601980cd0f990d4e29f8a0900660784188825709522a2455f87890e9a1d1455e8a7515760d4c1db44a994121c5435d840103be10d46e38fd12056372434790f7250e03c425484ad0c4110d621a8431250d095e0ef8257206510062008a090066078418880cd03be19f44b58fcf20fa41348148a890e0217a4318862d109a2a3483d8431150a1bd434f81a30ebe095a216c0cd0cf610ac21685a71e990e7e28a8a0903c20e7c514c36f145e0e2228ac03303ba078428a8ff6941f07741878003000a29644f98a8d2796048c506cf0d17da3d8a200ca0f080228a45048033019a19ec0ee8dc306ce28341878a37148e29943c787cd14d5291e5068a090066078418882f320aa1c047eb4a37941200cc0f08311151e29642e38a2f85e63f5a514ca0900660784188867b03ba3f4c828836f1b860d9c79d830f1452424a200ca0f141200cc0f08311019a19ec0ee85e90c6218cc3168dc300e2213493a853f061e285c2008fd320a23cec5ba909294530bcc52c4a1783ba0c3c01981e1062227444078a58880307842008a119f8a03bc799440194121aec0ee830f0066078418881df14220dbc1c48fbb1fae1a4438982f3123629b44878400942307741878003000a27cc5468a5902522012507c67b03ba3ec46e1822a941b282401981e106223c543808f3294173f6c0778f42941300cc4ffcfdb13f703c47cb49f9896e09cc35b81e710de42ec41388df1f6527de829909d06de3f524fac6b90fb527c63af86d90a791eee3dd85d90a7527ae0248b50893b1b0c24e87b189de1ec2213d2bb0ab6105c21345318a6202da4f1c5cf24f911ee2a6847a93c31b0c25084a309de1d2a4efc28d23c20a3a4edd0970f6a42424ecc609141921ee43d840c91df0c445b98cca91a3234447749d78a9a1d2a4e8d04f1fa20dbc84749cd9b9a272e1d582909393028c056803a938b45d46a393368e6313240298b970e610b9617286ae938316945a949bf85c234d24d9c41726e926a62068d750f75269e32286050e6d269613c82f32515133e20686830aa6133a1acc35923a5267e2348af2933b131c5dd49838c5a18d424e48fb91f60612422c8e11089151e2c585470afd10de2bf858b086e14e24bbc68f03a917360788fa0834b04640d281128a5b12ec4bb44938976124c20c44f78f6a13aa15cc2b909ee43fc4ce800124de176429a85cc85730ae427b86c3133e195c296844b1b4600044c184a08a5b195c15c84f70d8614b437c86f50a72162c06a499f933e14ea3a5c5d90e95267e2ec85cf1a9e10324cec4f70d86112c9b385870a6a0cec24e49838a5215ea4bfd08512d741341b78fce88cb03c47ef42b992d60ae423287fe92f74c1c20c4977a25a2df24b9d04d1de20a7c81449719c6e384c14f8e3292db3dcc0788fba834b0d5c6364101834a39740808edc92d700045a2496584e609c4740446589ee1b0c2328f6d175e182426d446588d21a0c21586c309ee11924b1c88b1106209c493806501861b7a116c22d045e0e2a181c3030715257613791171b2125062348360925309bc258801d0d3524561b5915523f1240625786e0803b222c4418827118244040328419003a079a47bc4cd239523ce6ba85ad081923c68868d1091db1ae4472c271217510de009843691af1c5435d8924915b15dc45a48ab9ce203c473a48918fc21be204bc7130d7a246a01cc001007e00e404b82dd1685223e35b90c5095e36d2371c5390a7a1a045e88d1b0ee6153c3718bb708fe) (q (ReplayFast.packedGroup 6 0x147c29281bb02d20584527803d13120e0c52689cf08e20d6c590838d036102c60668003000a02c4052803b0b561db21d7c3fd279d028e0ef80a3065e1d6c30181df065e18d406687b88693077c197875b073e1d040198937010a01d40a58003139200fc01d91ef127e14945d38a51135a29544f68dd7069243d4879876e873f18d4066867b0b5610341bbc5230d4d028e31a80cd014609f62d585d4814718d406685d506ee3e342d485a5014600dc51f40a384fa029405189ad024227b213ec0030cf6077401d827d006e28f408b873d101d0dde06683698b06140219dc52f14310c461d783ad0189095e00180050a4614c20e1c0cd0006001405e85b50c6a10320e0cc210bae26f20d1c6310df906668d8840c82af077c0f08b1f2639053e47f8e0a824725bc53a40758066078418880cd000a19f40ab825700ea0a5c0a781990246128437c86fd0a5218c46dd840d090e46c450e85390a9e283a091c0750332053c12b81570066078418881df000a0774317837713c214e48d88a1d0a9e070c1878a0f073e298c4d789ef02463dcc7c0829f1d8d06660ab84fd029e095c066803300ea0a5c0cc853902ae19f427c81e10622000c00284a1016e121c19d852b150a2a24546840d086228742a78a168333000c0028bb8829f01d414b825702ae000c002867d033212440a780bd03821bf20a7c15704ae06642488075006618b40a78535052e19ec33e81dd0df21bf4294883b1bc21eec3f683f307ea068c18583090e6e2ca41f641a380ea095c08b92cf06d106660ab865b04ae03343168075034610348d880050cfa128420b814f0a6a19ec35386ad0e1a0f2413e87c101d2045c03f819906d322941b443c980660784188815704ae0334316853500ea068c3dd81df081a0cbc14b865b0386001433e84a10cf6105c0a786a70dd20f8c38686ad2362000c125803b07160df41e48bc5032a0eb41b48251083f3f141e1c0f11f0109461e1829704a2303c545810514b10da60ef81e106d10f260ef81e107da2c0c45283699e663cac14f8ec28347001433e84ef0941053e00285a913c2033431685a9081a0a5c33e84910af901d612b81570066078418880050cfa077403a814f0c5a068c25083c90b5213141b443c980ea00cc0f0831104ae053c00281570cfa068c2508a93079215a46f043c984ae053c019862d03c20c4403a8a4103be161406a832f152e29bc3a383b79fb203c47ca41a380660784188807504ae053c066862d0a6a2a2c33d80710ade29040ab81df09ba0ddc379841709de2a1c54b8a85081a1eec20a85830b5240a483d908307922a4a0a7c25702ae03340a781a30c5e13bc166cd250819068e0d1814f0cfa3a241664369851e289c1b48ff724ca402a1b4c1e105a2414c13c8e9085a309c41b442cd80ea00cc0f08311151200140ab867d09422a3412b814f05a2282454284311fa2413c054888b118214e4253853f0b5e107483d84c30e95068e12b814f05a200cc0f0831100ea2a345208157000a19f40ee86310de612845448539067616bc54284c508623a0c1478a26829f00cc0f0831100ea290412b81570cf6001433e814f0c621bcc37584a10a720cec353414f806607841888075151a290412b8157141203343af81a31fb2415c0548885111642c4460814f0c5e13bc2068703006d053e0ef903303ba403c5468003000a19f4250844f1512129c846843118862a1420c821f2106392c20f925480eb28240ef81e100ea053c16683b70ebe0cbc1998514876f095c50480331d0a1a7c25490bd16521dcc1db44a98006113c01981e1062212b40f0803313a212a43c48621159d12a6568843115450ede08d8a0903ba078439683b7023220e445283891e650b360a7807504ae28240198539095229543c48a53059a1cac85e42cd829e292c03a8a0903c21d7c16685159fb20dbc82b44a984ae055c31780cd0a72186c277840d0b5e00da0a7c25702ae282401980cd0cf60784316853500e225ac0a78377082e1004277840d0b5200da0dac7472065053e06682570c5a055c28a807503c22824019867b0a6a001433e84a11662053c20685a90f76000c22589d1094e077c35386ad0dfe08644fb86b525d609c48118bc3269621d20a7c0050cfa128429486f480eb095c0ab8a09006619ec002867d03c218c40da853500e225ac25484a100ea03543dd87570ad101d600281570cfa095c0da81e114120334318867b0a6a01c44b584a90942070400193e513da1a547e28ee9029e05044e7852b00ea0df234ac1e11412095c06680330c6219ec0da853500e225ac00184a9000a055c33e84a11662112c4e88a4308ae07049f28a4906de0d9476881410a560df440a8075107629444e78939135912a606680330a6a0ddc3798417080329145248415148506d612b863102ae2824002867d090e1284379840109520dbc0da91b113c106d652581b51eb1186e002867d0a4223ca254c1e11f8a00140ab867d04ae18c424384a10de610040ac89ec890f0784019800304ae14e446789d10a2a055c0ee8491067612a4262848713ee1a541478279198d12a60f080330006095c29c88cf13a2077450e854f061e0e7c9be4487806607740f084c513ee1a54147937a880313f46dd425782ae001433e832082af282401981e10622055c12b8401090e345c2548fd10e02) (ReplayFast.packedGroup 6 0x28e00d813903be0cbc3af87eb01460ca20bcc01b0272077c197803700ea06ec194811b0ebe054637483be8273006c09c85250cf61ab409dc0cd19ca0b3209cc037000600fc00d867b000a23fc35686ab02721bb405941398a46046c03a80cd03ba06f43748138820b1bb43554037800600fc01b88ff003619ec24c8523020a1ab409d81c11c4104ee08d80cd03ba18f45ad8139881a1d943bc85af0242190c18781199ac2295a082c4990a46077c00d80cd065e042400f840d0dd21dd43af40818eca2d6c0e040378006006c2268075006600140f0852501d20fdc1ff8383003e141c0e485e302e5007e03a80050c5e18f40b9401b819a19ec31a8139003619ec6958635019a007c01b85ab06b610342918081020a021c353410395ee2554511408786b6457c00b851f0a46051403a81dd03c2021c9ed818d03164f1c1ad803100662ca4124838b077202c47528cfb020504160668075000a19f42f18bc0820729cc52e8945155a264c19b8397102502c63699394810f147c291850901ea0d6c01881dd03c21c1408c872d22fe1e02040c63500ea00149ec85ea806f007c00d867b1a5618d403a8033019a000c0ef800503ba078401b840d0a46147c292803b0da2245c353807f023646ac1fb83ff03920e0c3e9817302d6388c29a8075039200140b9867b0d4e046c03f803303ba190c3b987ed0bc6304436987e51d4a41fc57b8087080100de00d863500ea033400186650b52169401b92df022e0df41aa803b142900de2d285a90cca006c33d863500ea033400180050162285401d86a706fa00dc0e483f30206170408288b70101040e0d78074806f00cc31a867b0b5202c450a86a70dd2033400d8665000600ec1be8057049200dc00b85a5003e0774081815107e60c2439e87d10276311429d413b8b4a16a42c78075029600140b688a5020a2ddc0d88183038a04ea0a8c075000a0e2c59083a702da0204082c58316c9040e03a800502d60f8c08240b18cca006c33d8d2b0c6a01d4066800507ea10141fe83c9039205cc0b58e23049603a43e0880b00fd007e33d8635019a077c197875b0d4e148c3dc401b83be077400d8297003e0cbc58f875b073e02c41a7824d139216140e140b183be007c553832e803f18d40668003003e179c05881030d421ba43b041038c6a033433d84f5081a16a4353401f8c6a033400f85a90ba9007e00f81028163007c33d8635019a05ec20685a901624e42090c1df096904160c8838a8163033431a817b081a16ac2d4801f00360a5c33d89c90d4e041405886e907c502c61f9867b019a10342d485ab0d4e000c01f820b002e16942c7808500ea052c0ee83d50162054418487170e6e03d42b082e9038a04ec42192512456255c3b88adf21ea2802058c0cd081a16942d585a90b1e021403a814b006619ec00281170e7a067c3e8816d114a178c26981b1038a04ec0bc8843016248ac87a8a82820b033431a817b081a16ac001803f003e092410589c9002e16942d4858f010a01d4019867b000a1fb41c5838d020a0e8c1d483a702da22942f184d316ee04840d8c9bb0a1e0ba2090c075029607140bc880d0162274a082c01f019a18d40bd840d0b56000c01f8249071600cc3f6820b1392005c2d285a90b1e006c14b80850cf634ac03a814b000a47bc0b58b9d075a0ed42f184d3182204840e28179016229fc52b8a77020a2a020bcc003000a28044f793c314060416082892e824307844da89bb181e1054826401f80360a5c31a8075019a000c00283fd0792007c090817b081a16ac2d289c9007e082c0b58355022e067a00fc179023609f400f89c313620fd431a8033019a19ec3f6817b138e10343a385a5137623f41aa89af0e7a1c8484f401f823619ec00f86ac835f058c29d417b8c6a1994279858c82f3006c14b81218c6a033409b87b88147046c47e401f84fa0f2408d801b052e18d4066867b03c20d5435382570dd210343b0858f0b4a045c00f80a3143e02940988f810f820942052d3351e19028e06683fd006619ec08d873d0fa20f2419a8a7f14de295c5418a7715020e3c39087890bee05ea00fc1df1ee638cc0988f2a803719ec0ef80a51486007c051827d135a048451f81790036046c52886a70dd229543b081b482f318d4066867b027305e447e401b8006077c0ee91ab05ce262400d8e328243077c0ee832f163e1d6c9c088fc82130f2477140a3814a290c04280750296000c0ef80170146272401f89ad13da16840588a3f06920f3c1a7832881630f140908b1d1fd9028e00b80a5010a18d403a814b019a000c2d581b1081a29041a485230a3e149451f8a4f148a262401e87f705ae2be40e993ef106a48ec07a914b15ce250c51e8109139d007e05186350ade1374066800318aa08642f3856f09ba028c62a821918c202945218635019a19ec13e89ad003e1494459840c803f007c2d081d10672021403a8033000600140f080b3131206ec28d82d301a620dc0d7884702720c6c7268e37199e0fc41c6836507062902052c0a30c6a15bc26e80cd000619ec37980a50162318462a8315043200f413e8225143e1d840bcc5a902f102c605281df016209f420b88ff1c65105e0ef81dd05b600dc08d824c84fb18d4066827c879300cc0f08b1a8363021431a8075029600cc066800303c216ac20681c30a46)))) (q (q (ReplayFast.packedGroup 6 0x44603a80051c2205ca05dc0750062063400d80330cfa07840b0816707062bfc96c403180ea00cc06681110176103409b8031097e0f540df862d00fd04de03a800526f102ee2a88112810f021c09b80bb0292033420680330fda16140a88763075e1f420a8c7030b0a46c42a785b8829318fc31881508177021c066815502de05ec0d68639081a169c2d58639085a1d8403a81dd0a76058c08981b5038606c408980030036112c3b08075029600cc066867b03ba1cf445287d1014a0e341d98a75136229fc5418a7714e2295c4e98a250a1a07143fa86270e42203c2fc8149068224e40f280bb1e91070e08981df11fa070c4528f2a838707741888355061106d60898f410226077445281b186220c241aa88fc835b14e40bdc16f010e05540bd83330036000c22780330e6a1d8406681df27aa10340d685ad0b621f441da8111030642349be903303ba029484f82f3201d06b606688e28307006c001844f024642320b7c155026e021c0ef93cf02de22840bdc639178d05be01980cd0cf60ff41a6873d0fa1055609b8033000a01d40aa8b2902d5055601981e102a9054603a8033000a07840b68173076a0e0a09bc033019a0fcc3e9407f83be1d7c197807e823301d4002863107aa05ca03fc2c302320704199807e82670afc3f94087819a00cc04387d28233006c03a80050cfa48a2085c0030036112c09081231c49021e0438075019a00141da83a902d605c4319816e810f01d401980cd000a1f441da83a902d605c4319887a810333ec515401f8a1e007c530405d869e285202dc23902e500de1fb83ff070500c601981e107460e0a00fc50f0c221c7c561401b803614840668e650e06006e03a814b0cf6006c01b8081010e0d6c0188119003e016c2aa8133085204dc54d899915a22aa451885170fe20174317816902ce27f44ee8b0117ba163c387405d86b600c44cc8aa900ba1fc428b81d3000a19f42518ac9186218742f784c1158245a46fb810b002e03d40d689dc826f15541ad8031026e2a0c5598aa3134628ec289859300ba14f403a814b02d2059c50289e70c4a04b46718bdc826f15543b2835b006201d409b874d0a7a059c02f8ea8826f188c3f8867b085201d40a580050cfa29c44c68a73144a164c28981d300ba2f744e9818302ce13042518c308267021c02d803706b601d4066867b000a147c0998145081a0d1c31e816d021610ac26d405b806e021c1ad8075019a016c28f8133028a10341a3863d271104ce8d8803680b7007c01b808706b600c4001801b089a01d4002867d0e0a472c0b08167031622a405984a311d2051200fc037010e0d6c03a801f00b61c140c593e8803f007c01b80cd0a3e066202dc01b1ece04dc040801b02321d9402d8a731e0a2aca02dc137006e021c1ad8031010201d40a5805b1322268c4c789970b26144c3f88623056a37dc085898b01ea26041c781cf0bfa04ca02dc01f023200dc043835b010201d40a580cd03a605ec5418ac7152e16c415a8df702160eec2068a6d01ea279c2918337071e016c2fe8adb19f205420bdc1370102006c08c8765006e021c1ad817b0bfa3c140c1ca7713a6042c6fb417b826e188c3f88119006e021c1ad8075029605ec5388a77170237dc085914b01ea250c4e9417b826e020400d81190eca3c1209bc01f0102006c08c8765006e021c1ad803100ea052c066899914f22b445548a8d03a61fc41e38137158216c415a8df7081a298c07a810b0a460cdc1c789dd159617f40a8c2d7185904de4cc8a9b0a362aa433d8429000a07740f083e90bea105409b8205146104de3f881d30066077c02e82cf07223ac47468eb30fb2483a08cc0870102006c0ef867d065e24fc3af86a10ded021e47e80372362000c03a80cd0cf60d7c41c803d0d56149498c840d0c5e18f49c4850501cd020601b91b1003600dc31d8081010e0fd40668003081a3b848af40878066021c9ee8351279d021e06685b706be0cf42064081806e03340408aed0b6e0542040c081006e0d6c00d8075000a19940a2808707c205ac0858538810f19ec28f8429006e0d6c3328145010200cc379863b003601d40ef800506524f7409b84ef0392021c085816a810300dc1ad8031006618ec00d8075019a078408483d516424f7437483830b6e20e41d383a9081a2d8428f805f01623a9203fc1df1e4e3df201bc67b00fe0ddc03f801b006e05ec1a7876306aa020429e80750bc614e46728003089a03340ee8507081a28742a78183024204620c1c3c907fa01d4066800504162724957417b80fe006c29e80750bc6339401b8003089a19ec0ef8a1500761a9c292850713921ba43af832f02f3070409dc3331f2901fe04080370006006c01980cd000a046c350813b0a3e149401d91a90aca0ffc03f81398fa6028e0588e468103006c29e80750bc6339401b82190006113401980cd03be00140ee81e1002e105c051811b0d4204ec8d485650a3e14941c083f707fe2c7c03f87d3016204e43b9830b026e3a9404081031d963ea47d18f7b033a3e1a09cc0330cfa1fb437b40a3806e005c20b801b0a72339410c8003089a033433d81dd142a1a9c1fe834f0792148c3748763081a0ccc50e854d0a9e266c45b8c0f014604c47a040a39e1e3e7c7d78fa518323dba01bc139006e006c0bc80a3023604ec9e783d70b69) (q (ReplayFast.packedGroup 6 0x7740f089de810f0a5c00f801b13d101fe00f801b00063cba02ec01f0cca457c1af81b2803326ac4c38019140d00fe00d80750066077c002867d03c21bd437c87e107be0e0c577817302d6472c711403789ce44a2018c01f01c2000c1249108803f007c01880cd006e00fc5ad81990caa4cac02e403f818a00c401b801f215a4fa201bc03f003e00c400d80cd03be19f40f0813d027e103403f87e1006e18fc1ee86f505be0e2a01bc1df003e078403f87e1019a00fc018813f081a00dc00d807500ba1774320407f819a00fc018813f081a006c03a80050cfa01fc04381a302d9021e066803f006204fc072840c80ff033401f8031027e103403a818d00fe0584319811080ff006c33e86fd00bb01d4019800503c2046431891ec807f00c4066803f0b6210342d8814322be0f2409b403f8a7200de03a80cd006216ac2068639000a18b40b9801b0cfa18dc0198aff0df9007e018801b00ea00cc0668003000a007c2d5840d0c7218b43f98aff02e5007e03a801f0062033400291b1081a06f42ee8172803f00fc01b83c90062021c00d80750066033433d80050cfa0784084876300ba1bf419983d119ce0e0c39c83a7074a01fc0b481bd01421294206919f0b6209ec00f805f1d7d01fe019801b0cfa00fc084876300ba1bf40188075019a2bfc8d88d9a80bb006c03a803300062d7c5a68aff0fe500fe018801b00ea00cc06680030b6e10340de87f315fe01d406680310b6e366a018c0cd0062017401f86a10176039c03f40bb806200fc02e801b0d4219f436a86f8806f00cc0f08036807f00c4066807f0006037401f801b08960174018811b0cf619f405d83310d56042c09a8b8f11fe048453a898d147e022c70b8c130245042e02e8003003601d401981bd0fe6177457f40dd80ba00c406685b3081a1a7c06e80e7803601d40198003000a19f40de80b50fe62bfc3188b5881bb00c402e869f003600cc0ef867d03c20374448838281bb017400d83d507a22bf202ec03100ea0334001800500ba05cc06e8125081a18fc073803f0d3e042a073c03100ba0374092811b00ea00140b980cd081a06f40df817100061a94124803b07160644073412580ea00140b9801b0066000c33e85b3007e1dd43508b5f0de90376018811b01ba1a848d482db00362e6a06ec075000a01740b9801b0062046c01980cd0006037420681bf037a18fc31c80bb279e113c085869f171e23fc0908a8314f629bc09187951ca9042e00d8e8481bb017401885a90a79017603a80dd02c600c40668633081a0174043801b006619f408586fd0eea2d7a085c5af022616cc08d801b0006077c0ee91db01420ab401d824d11fe042c3bc830e8217044c33d873f114a387206ec0cd0062037408d801b00ea000c002867d02d604949e781330c621bf437a86a105be1a7c01f838b021606441c34133819a00c403fc40d0b5e01fa092c0750006006c09983f70006033401880dd003619f4092863107b60f7c20681c10b661be435092a3007e05040a7412587ee033401880dd003619f406283d702161bd206ec62d01b9042e01886a100061d940e0869f254600fc47f810a818b006c57e40bb92f201d202ec0310e2e017403fc075019a14ec2ee8be480bb046c06685af00ba362c206405d80ea03342d78d9a8063021c03a80cd0cf6077c018805d00fe0f64194834f069a02ec0de840d018a049400f40c58cf61ce479f80c5024b16b435640c580ea06bc45240bb83be0cbc62c8b5b0ebd01fe02e8031010e01d4066867b0176058c319840d018a1ce409d80c5019a017405d8633081a01d40b18b730062021c0198b5f024a2e9c452807e824b19ec39c801b0006113c19986130b5a26e47ca8183024a2b345678a630e3e427a062c0cd00ba02ec319840d00ea058c018808703ba0c3c2a780c48177017405d86390a7904ee08a801f114a3cfa072c67d189502ee066840d0b4614f202ec01b00ea00cc002867d03c201740b6817315fe0e9c96c838280bb01745d3808703ba00c433d8737061e007c79f8087006201745d3867b0e6e0774187801f01da3e4a03fc76103ba19ec39b830f006601fc0528a7f150229bc5418a570e3e1e247a9407f83be3caa02ec0310a7201fc02e81c10ec604ec3b18075006600145a6863102d64f741f98d4c80bb01d40ef800502120cbc0b5875f00ba353203fc53900ea19ec0ef800500fe04241978b1f02d61d7c0c883db0db20e2c1a786ac80ff01d400281c10ec601fc0b58b4d027501fe0e08087006214e403a80030036113c019867b03ba064403f86310db24f741fa83090e723e3400d81dd141a4df203fc76302f101761ed83fd065100c604380750066033433d81dd006202ec0b1805d00fe1cdc08b8643069a0fd406581c10ec63e5466d8332819718b4065407f80ba01d401880bb02c603342d68ba70db201fc206405d80ea00c405d81630316021c00d8003000a017401f80e5016a23fc7098141215a256408b8ba702ae1d8c1ae40e5803601d400180e521a21fca02ec075006202ec0b1818b010e006c001867b03ba017417380e70fe605245d38737022e0d543214149806624fc0e087631f2a0ccc31880d480bb01d401880bb02c6006c00181df000a07740f080b5007601743688a1502820d5408b8ba703823b1a05dc0bb019a044420685a31439) (ReplayFast.packedGroup 6 0x2b948ab41239fa63ec40d58fd10d223f147ea827102c2048a0d7c21f08ae33b20d6c457215d06ae7e98139003e3f520d1cc8102f9000e00192aa8337000c2cb419980064d6a0c8c0030a9506360018c8c8313000c91341878006438a0c1c0032195060600191de82ff000c8e4417b800647a20bcc003218d05be001867e82d309c40b04031819a3ec4018885f1faa05a47e78fd31fa21a4425786b70cf2211488b91230b9615bc8708ed1009a2f9c5bd8e2a82d33f4c7e787831f8a036e3678d631abe036c7eb41639ad2359c7f281091f9100c60118fd51f9e00c47e9415584e20a7c0aa850282c312bc35b89150a7e223c90587b305da458a0aad111245d053e00186810cfe157432287a523f1008e7dd80231fb1048626e87d70df50356253896880473ec40a780d502423f4c011815508fa38aa0aacfdb0d761a3c99c89211226235c88b86830b3a055492a853f1fae3c54179929d0e4e055e10c936080471a3c00b821f02aa16742ad84511fb6235c40e911700464d1c0f44121800615648e492550d6638ac99c868f024203120aacfdb1c561a3c10f8fd711ae445c94e8f1480db47ac0368817250105463418dc3000d053e0a280d48293087c90d41458006365206ac0d51f9d050e7e3896b1875035606a8fd882831b1405840d581aa3eea09dc91b0cee435c46f86cd1fa504de2578d7681ab035409b40dd8006037209bcfd3267204dc09cc6bb0d6e3fa209bc68f01ce3f4a09ac2ed103504ce38a8e02824b4f8485b41239faa3f5c7ed84af04e205da090c31f1eb1046e2578271177a43e43c790b882331aec35f8fcc822312c46cf410b80020bba084c6cf01b5040e3888c8280ff004403f844c82031adc35f8fca81c303847e240e7923619dc86b88df0d9a3f52072c27123a22112070c2211fa903767688e2b219639d206dc6b702f903567ec80cd1f9e3f4c7ea8fbb01a21a3c64140d18e223f5a066c003161d031610f8c6e817708cc5fd817f0dce02c202cc86700b1026612382931a1e225c6838099195d02d61fe91668163000c5e840a780061a2c33f8dc304661ddc6df8d0d0cc60c32051c0030dc5028634482f90466198c315408784661aa49b28b6e8103181c2f4407f86d2112a03ac2fb1a75017e0018c4e80bb153c3dd403f8ba238d201dc00d081a242c237844a8067000c8e140318d6e007e257854680371adc49040198d7246da003cf1101da3d52002c0070007001402e801b0006006400f803f0a4e14ac01d8665007a0d6c0a2803100ea07740f08ea516c20b84146401b8006006400f803f0a4e14ac01e8529010e00cc066800500ba1f4c00d82db05c24dca00dc0cd0066001402e87d30006006400f803f0a4e14ac01d803d06b614a4043801b0cfa07740f0838b051a1fec9b9405d807e077c0f087e100bd00160018019003e00fc293852b0076199401e835b028a03d400d844b0a5200c400b865700ea052c01980cd000a19f404280b7016a0b6c1ee838b0dea15a41c6818d01aa03443b980810f9a1fdc0618991132a26844c089990bfe073c0c08859179500fe00c801f003600fc02e847f0a65017600d803f0cfa1be437a83df00320db400f403f8e16007a018c01f00621c2c01f40318032007c23f807f002e199432b8509003619f4294852b0ad200c404286f501a202040618991132a01744cc40818032007c23f80170a12006c54e8ab9159601760c388d10ecd00c600f8529003200c400d81df0cfa078402e805f8036007c2948b9a807f020400c8087003e006c0ef867d03c200fc522805f01c2036c02e405f80ae25140f081dd051e006c03a80330006001402f8b291562028405a816102c62a1c555878f12b502864a28087148a007c32b801b03ba07848ed819b0201020602b81dd03c20a3c253803f000a006c33e84a100ae006400b801f00ea052c0198003010214cc02f847716522bdc51c8a2d130e28d40508085016a2be40b081631066289c5198903035502860438a21000a006c33e84a70942007c32b87e523b60622040c67d0cf6129c01f80050036128400c8087003e077c0f0852f01c2036c2148af7144201763fd82c0807f015c00c801f0cae01d401980cd000a07740f0828f01621f4c59483a907e6017c0b580db0391006600f870b003e195c00d8075006619ec002867d03ba078437c86f501aa006416d805d23520ff408d83550ad21a9c297803f040a472a01fc01f0cf61a9c23a852f000a006c33e856909421d042848033019a07740f0828b0fa602c48b18ea5020602044db8aad13262abc167820c8033007c19d805d0142028c03a801b0cfa1be400f865723b600140f086f507be00cc0ef87e115de033433d81dd11fe006429384a1007e472c08087d31b86066c0588b9e8147077c00d867d0dea1be41ef81e101422bbc3f0801f00ea00cc06684990a4e472c09c40a1803e006c002867d0142128429384988143028400d8005003e029c01986570cfa1be437a80d507be01d4066867b03ba078405188ff0a4e05fc35493a902360e2c8f0828f0f9a006405887a700be2bdc0c683ad053a2972051c01f0932149c00f80a70066195c00d867d0df21bd406a83df019a19ec00281dd03c205fc354811b0716478414787cd0145028600f80a7010a286c4c280c3130a286c00f88ff0a4e284c36b8019000a))) (q (q (ReplayFast.packedGroup 6 0x392476681450b161b3c19ac80321050cce35b90551d9a2c140a2858b0a7e413482b84af0d1e1c4464441aba0a64264766858b0d7e3e4484d831f03550cc63609089209e0944445817f0d9e41ea188c25104e2241c442877b0f4612cc463911d171602540958138861721ac128888b052600340bd84dd05de340c74f4309843e391a174c88707dd0b6e0308103013a1794766856f05b60dfc82842db9dea0b6c84386912122094413886b90032221487688c7062a10fc26e885f019a424c3888c7b21290b6e2bf90911f1e4254166d223216609420a8c56f1ece3672081c103036d04be1758da282070b34030823902060ba416d84e702b2087c273869101c22e4c184812f019a217c840907f0d6e201c388908302a21f8c46d921f262504be10f845710a604bc4624309a09a115c276905285d31a445c982e91c820b4c72341038472018408142e981e2389a081c0f117260d4c0668f8d1f163e447c986b7095e151c7ca868f02050b4e35b82d285cf15bc87042df8e224202166c2db059a08e43488b9301e23e2c16f856f1716231446490d711ba1b347c842df8a7214f429f85bb21ba3e4216dc06106a50b4e25790e10ade172a166c207001a0b3411c42cf896245da166c0e124b611e42c3803a82bf1f8c36087330f5a18143ea415b8d6e1d220acc29f02be447404a815902b644a20afc6bf110a236c0af912e826f1adc09b415f82be357214cc21f11d909f635b829880c309f45a2805300c23ec213ec061041b03c47b142058012102a030c83d10e6018410285e10a7a14ec2d28fcf0aa609f424e420590e6018416682c11cea1784348826f0a7614fc7ea80cd0d72081425d8b8d041a3f5a166c0610c8e3f12161c419083a114429f85b885830ae47e842bf8d72249215ac45708110ab6253879e80c320f403042a9910e217214ec21f111a48ba105ce37043e3062030cb670c8e082c0308de30d06370c13dc0ef1d85018613d829d0d0601840778dc31cd10186341806101de0aa46e18e18855325a413e9254853b082c145c0f11f1509f626186090bc20d9c6648257138109ee10586c701e205fc7c142578c6e482200cc271003108960788e2084171b1c10580b10bc208e445787e32411082e209820b085e33243ff85a50449094614f8502849b1324961879f0d061044214424b8d72330a124c009000908e607780f11e1908962c686c70ca6195c26d8982841b1c6c905420b8572081e0788f8c840b1ae432441e18846154c24e41df809a0adc6b84121852e1bfc09041bf808e0bd20dac55908d506ae38887da82730f14432409f88ae027a08cc2691a6d041636282b3046e4b94934832d07e60f3c1338c4d04c104060098af481cf004c1e6409d813a3d645c980ed1e29036e00782a924bd034611e8c9f088211cc14986810209032e1b08def0d4637aa04ec09d1f9d027e64c81b50875027604e80d1013e06fc21b8fd302723ec47e88fd5019612bc005800f1c56172476840cb908a445c0378e7523ce08646db409f813a034404f81ab1fae1dcc34080cb0aba191404189a70b1217a204fc1bf1fa63ec404f81191f8a036c76884e701ce3f54257884504e205a4675848b222e07ac7eb892b2299036e7e2800f01ce3f54257848b05ed0276068809d1f9d027e21b8fd0813b3f4c0df8fb1086e040406d809d1faa3f4425785cb1da215bc04f40db9fa61e0c7ea8fc502d2036a0b1d0d31ab904060df8fb1086e0404364809d0fc60acc6fd8b6c82033f4c21b80e702021e0c7e28fd5095e05a4138884502c620245f88297091624ac63381a683bb1a5c0d340e78202039a0a1c809108903862e888ae81a303840688fb1037e3f4c0ee8fe11fba3f8c34686bb0e2a3f7c46b891d1012231c0a18f5b0d1a15e45c58b831da5077607080d11f6206fc7ec8fd303be04e40f08fd1166a221c46088df03ba12bc20c8d7705662e0c64f8de883bb1a341598b83193e3b5c0ee8e2c83c304e47f48fe70d1a12bc7af857921c22e0c76d41df9fa604647ed81e11fa21a3459a88d7110e445c40482050016003c0ef42059ade3f520f0cfc91f962cd425788c111be33c46bb8e29261e3b3a0efc1df0af22e8471541df9c3e3b140eec4e725d9074600993308217103c8b340e19f9e06fc00980d11f623f4c09c80e102823f5425781d111022d2c1598db70d8a011c08586f7043221bc49586ff23ce1b6c73d87b51cf1074600992e481c33f4c09c80131faa4ca47e240d19fb203340708fcf1fa603447ea855f1fa103860df8fd3019a3f648c5801301c21b2423c85871eda0acc972856b093649a41968bc7168e1eba070c0d101c1073e206846d00fd071697c88890299070e86283eb0e5107062b780a2837f008c7dd41b5919214fc46e8f7482a342c446387e30d82081c6218315052e454c62886fc8103156c8a185390f3a162404040cb82763c52018c80925f1008e018802301961a44341885b1b8623d2065c031004605440a286831fa6370c09c80cb1fae06ac48d9101121e3c54179929d0432087c715847d24aa12f49f640cb8ab22bcc8fc847524ea14ec30280ca827703b47ac403180623f3a091c2792302079a018c0310046048c09d814103673f5c0d5c7131fb504ee0d58fd302723f547e88691027506c6389930522ad06ae2c5853d0a72345c8d190ff0cae) (ReplayFast.packedGroup 6 0xe448078f1f1fee200c230900c87d70fac8418f3710061184840439182be07444228f331dd238dc41482db17e63a4211bc43701a2004c0a2900b1f22121407680f1013a0fa411b907f1c8e3cf416d80e307210fae0af904c87d3057c82943e384e221bc44581e71aa62fc21f0c079028a06e43c18485013a057c8118ff1071a40a46c6902f1b1e04242309030810f2d3c04343df8d1627121d4c50b17b1078632e83a8817715340f040a18176028216ac04526b108a616a8228819f12dc06743dd87ea18a21acc3591d6d0f3e2a68b62874f178c398413b81de04ea0dac687036900fe0f1803e82fb1ae40be436d8d7621221a2c6851645073e1a28479020b160c0e740e781e247c404e407981ce04141b6807885d744f492984ff13b24fd20e1c7b5038501e607381051dca039c08280790b160f3a03cc0e7020a12147b9902303ae1b1402880b1205201e42e985dd05d6172c81742eb8162160c485840d02de0bac1eb4079871a017c71990291ee60cbc24283dd16d214dc2a8890b089211b41d38e8b00f2337425880c1161204ac58a43dd8b06161c2e0818f1216103423683d78e1604021e7c53d0a7216ec29f9029079b43748174105890a0f3404e83c3002610dc08243cd981a462c00980d11eda1e1c32983b303450f2e7b080ed1e390f260768f32878f09e40e543c581e23dc21dfc0f11ef50ed616890ba87670ea420643af8ba649f21d4c18f0cd50e9e0c5870886ff174c29b860d0b810d162e98e34820321f42bd40e781ce3d8c7f880f11f62004c21b82371dbe093c24280d11eda040471880e9200a1e1c0c98e7f018212c480584d5051e09cc57d40e7890a0d1404e81b901a20dfc1d380e704710e9e4fd85c706de03c473893511f150dfe078837f0cde08e21cfcec7072f03b4761438f9f2a03b47a043819f2e03b47a14345868a1afc21b885b2052007c8174345868a03440068293117e3db427f8583081a125c1c64345868a04041b6c4690b3a0e321a2c381068a0db472081d11c8d0d161a28e3287030e041c780130d7e0e5c7028e4d1c96257446b43978f0e174c71a8397210a3a7c840826f039641fa1cbc01324c2038c0e88391849e121426a828f1d4a479477b438fa0663b947198e8b205240d413784b1222a20a446b438183261e1c814933d206a40bc08dc6bf02350d161b6838108d216741c68bef002649348c58d1f04de3db45b184dd183e1f1c1a243818326198c5d2806d27ea242c3858b6322790db6127848506da40a477880130f0e49840c980e31d3e09bc06084d5051e41fc25b8afa86db0db41c0438d9ee603b47954381849e121426a828f0702004c0e892611dee3a9407191e487030b4435f8ee51d1640d4817838117e612c400e8827125621221c0cee51d16030413784b107f2430c032436d890a01140c9837f01da0db40bd818b002640bc13884af070216ec0cd83878cae1c221c0c6bf091a436c46c853f22022f8459f437f8f0e3dca1b6c7871e55064e02286530326174c2e0435da1ce2daa19ac3cb0e9d0cce74f81831c81075e078809c820703bc734407f9082194201fc07f007e1444081403f80c2040c03f8ecd160a14fc2d2803f0006118c23081d701c2073c2b785e502960d74199836d1a4e420442f87cb20fe1f8c19a436d8f0639046678ccd1c9204247234333866641321aec783209e41ec8458dc71b92042484441d781c2073c2b7907d06ba39120e7c587039d00fe0a281a300c2040c03f8349160a14fc766856f06da00fc0eb837d1d9a15bc582853f03ae349c1bbc0ed1c41075e79b8d271c3100fe030810300fe0d240eb837d020601fc030834903ae052c3c18367007e03b46a18d3f1f2204247c941d79e72075c01f8f411e7a200c79f436d960a14fc0a5818306da0ddc1bec0ed1f150dde0768e7104de12c490580cd10090db63c18f371a5a34a479e80cd02123cfa1b4cf3906cf03b47c6435d9a4e421a1a4c1271f1d0cde10c862a8667349c71b42a98f9e026c5b0428b84d22d820a8d0b122022f9a03fc14500fe0184145809c80ff01fc030809d02060ccc364804d02a203c45bd8e2082a31a4442e82a911820542199c07f0d22018404e833301e20f0c35f8349019a3e4442284af04e2320c3679117234224ac0f583371c910d562578f3c86931afc0788103010a005c0c18e71096209bc7c8884512c620a412a815300cd0d06751929b21250cf644388c102a20c9a19dc70d05290cde38d890080ff040c19b80110676040c19b803f002211e42c58061013a0ccc07883c31f263e444018f94807f00fc333807e86770134002433780c2081c04e433380c20cc61a9809c85531a4415483268623014402f42db831601142f28ecd07ca2b8c65040af896202bc0f341ab81da3cf20d1cf3301da3e02093c0ed1e75040e0308103013a049c0afc37f1d9904e636087e32642057a093c6c105b60184081809d0f0606ac0938d151a323ba46e98ef7160a03340bf853f1df2068c77841278d221e0c273812702720a7c18841398d6e1b04766817f0ade413425790e0824f139c348878320a63b3414f86bf0ade2e2c64e90e118c223242f7882d012a049c09c41ab85b60184081809d03563bcc7748ef7019a3be440181d71df506ae16d80610206027419880cd03560ccc12882710616222c4419101245e)) (q (ReplayFast.packedGroup 6 0x1b603c80890722017c18f806d20fe27d482641018d1e066a02fc0230d8a32c403c808903fa0cbc0b3868b21060c7c21b84290202014402f828506560b520b3c6c51962059c0cdc06d2105059e3fe86c5196207f4197831f00da0406242843709aa4214840907f00a21ed470480eb18b5022603c81fd022a0222071c8092335022603c802301c6059c82b80f11fb20e3c14f83e10826121484d88451012466c5be82691d5202240808bac82cf0f84347816707224d2c38a829f05fe0e020b3c31f0d1e0f8464187db20a5038e011868501e2008c3fe86c519620e4403c81fd065e104c242816721463aa484f8fd9096203b40288f41184a017c3348e4b21361354075827f01821ed40718b1682cf1a3c0b390b105d624720b3c0ed063e1a3c3628cb10bb6324414b82190ffa1b14209848509aa059c78a8fdb1fae3f5461284af0f6a4f8c62d416780a2099c1318cbf06f209a413f838b01ce2fbc7a18f3f03963cf2073c2fb1a1100ee388900c8047008c03c803f1dbe008c0a28079007e40140118079007e3d8c03c81fd0046217c0738485007e059c2c1858701e202740af803b20162114891838f24463fda01dc1450d82038416d890b081a00ec26a846d0e1614cc37c82dd01c5059e2428ecd03ad05560aa90770e2241e20aac7150e2641d2044c58702f6066c0c5800d088e14d40d240238112008c2c5927505d605547c5801f803e3e420aac58b24ea020c214858b010603b41aa85468047008c77d8efd0e2a1aec03c868f1dbe0224763831f018a384c0da831106fe3bc2011c08905d601e4011900f20223d8c38a831f0fb605047fb4023811201e40118155213602c436282752695055638a8f97213a02c416686c52695008e03c808905de0bac0fe848501621b1413e80f102ce008c84d90570616055213ecf9100323e020b3c91d216201e418f922302ce414c00681b504fa4132177c68f213602c4362905704eb0554128800d036a222c1779082811301e40fe8115011201e4763839105d60f6c1c882eb1f22350c7b18f971a7e3e547c987b50d1e0c7418c891f122209d4222c06d1f1509d663f8901179a2ef42f6854104ee09d427084e911690f6e7b18f911f2a1a3c0628e21001a21ac13e8f8a879f1adc35d8fac875f4154389905885274034389901081130224097c07903fa045646a80e702de162c45f857f0a72180408a88e712161b943ba86a6822b15fc2c5853901ce455c6d1846d0db227c43b2869f163e4c7437d40e78b1622fc23c857f0a72180407388e712161dd408a875f07b61ba49b140e78afe162c29c8601025d02261d78089001a0a4c92d84ff0076121467b8089072201e40738efb03fa12140788023201e426c185905681cf0a4c26e886b001a01e40fe84850d1e03c4011817b0ba622bc07343af811201e4188c1fd090a03c4188802285d71adc35d909c81cf318c70481aa811301e404480e7063e3bec0aa91f1076d039e04482eb090a039a175c08900f212141e784672472242c1d781d6811301e4044806d079e0c7c17543cf87221114175cefb02ab403c725909b02aa415a036c06d27ea0bac38583ce888b1a3c2428cf718de059c3ee8efd06ff3ba477b811b1dbd059e3478925224608240fe922312e203147fb4089800201e424286c5011215bc1758101025603ac1c88167214607f4197837f18b6426c25790828203470408042eb80da1c2c17541678d1e118c34786bb11ae247c891891104120a5c131826902ce0314802900b201a0f5e3da890082cf39247208e47095e05da044c0010d8a03ac03c8089063e403c77d816708d216741c74167863e427c851909b0f6a392c10f8485210612bc3f480ed1d52029433781670b06161c222844707ae10320b3cc9502031344293851f0891022600086c501d601e40fe832f02ce05bc77d808906fe428a044cc650b0e111422391ff18be04045d58b8f01122c2a1bfd09b0f6a427a0b3c6c5072201e4347817f08c61b1403c868f000207f424286bb0e2a235c48e912301e2251c10480230eaa0a5c3eb8cbf0dfa099c13186f7088e3394278870d171e14f41bf84d1052a059c03e4463a022427435b80c51c9908d61c582ab0469113e22790470e2a4122227c7130e22412a226c0f11f25112e78f80ed1ec5110611c8f14886f3e2c0788fce886303c47ed442d85b23f52215cf9301da3cfa214c37d1e6d105e79e80ed1f21105684184118e2a4212200c4b11d150b7e16f908287ff1afc82943f18222397a1f5c19325690f8635f86bb20b10f3635f8e3e87230e44389871121450e4684f87152141047684e87132131026604c8cff1e15026607680f11e2501e603c823707c202642c5857f0a7216ec29f83cc813301e411b83e10d0a217c1c88079046e0264342838d06b23dcc1c684af082612140788fbb03c204721acc685060e0bf42ae856326dd04760788fbb206a0cbc1c690310f9a1ed408e84d509a2062c236870b09e21a9c1ac8448823b316c095811d192a2cec2c185871ae610321f0c38d205211a42ce439180f240bc11bc01316e1074625892668133003404c800480f301e41f08391046e07447b14237828a3e2a0e8c391046e03440098485108a074441483eb013a3b1c71083c317e601bc73843eb82be3e021c8c237086e0344242814501da03c404e815f07d6) (ReplayFast.packedGroup 6 0x88482b8711262a217a110c0db0166049c24286c110be0c2c04e8221081e117c98287112135117e6f58219057a003c23389f902f23a7a207c145016508868078711019a403206dd30f0166049c06d90571c6e1a340a2904d042f47dc82940db824e02cc06d800f057a37ac3608219028a085c84184672135085e09380b31bd6086435f800f0d1a088490d81791d49036e8078ff70442402a059cb83016502f68478715211902ce0599343024e4d2c2428cf71bd60864185809d017a1c541b788e5213502f6007909d13f205e475540b3824e121467b800d0166401c8278deb0432422413890bb06162742059c127090a33dc00782bd1a2637ac10c80b301b6027420785c708be010c10b84dd017a0f645ae445f8b8e0ed482b90531d221a3422f43b586de0ed2207d0a320b2218484e40db9a260af4059800f24d2036c093848519ee012c231840f0fe616ec26e8217a1de123c34688df042e415a059c127090a402c8088ff7248a02cc73f809d27c2171c92c412788da1ac438b800d170637ac10c90952012049c238446d88da1ac484944738ade14fc59b446d819a11b2238d08721224254430905088db1ac40cd846c88df2e94267446d88da2e0c3588cf7001a003c8439091212a414434684e488db1ac4804419b83364252098c131051e2caa235c2710dc1119e35f827108ce12bc66292ea88d3257425892b8859f257416740b3a48a000c059446796fe237c17b4463857a003c8c844598d7e45720eec6c103ba4a5a10bc3e3213500c61388031057d02ce15e80b284270e0c1d180b48167003c10b8b5d07b2012c00787f30166185410940d781ae4b8a044c08923b911262bc87531621017e02f86aa888f1e847a2440f82e6103c0b64445801600ca1f0c5af0ebd0bbe2ad82ef21f50f6e25d897a879f27ac592431992f21032038c0710a9a0c6429e85dd099e0f262668d408633162418c866084ab156c4f1914306861764046825487674b4414a8b4907ee0e121cbc77d187a05da0d0c1a101210dfe46688e1118612221b0c45708790ba617492ec86bb000c0d2435581e23ec21a0c5e30a7614f42d2858d0c6a127a115c56f0a7e106a003c5e30456001a197c4dd094e46fa18ec89525d90c6623a89c0862314d42c6863902d904be5c9812e8617003c0c042efa5be0d5c5d142dd8b3a2e9423a874b22850b363438dc284fb025c3da8df084eb404435a900a84ab136421291b11339083623d89e080bb1b0c0248b89064201743a541cf8e9606d62a887ba834b08347d8408f8342023a054c0a907c506464158092830f13741ae415784de0952054c8df1915016614f80a880230134828400d801a004446a80588197114406541158b8e0dbc92c410584e22142065c68f124a448c18f8c9102ae354202cc00d0322003415c805920ae425406590a306c225042289083213612bc65488bd217e2374488818719ae0db475440cb80b200340088479020a03841c740598572032c00680591ee63e047c7868f06c225040d284511f163e5c38a92dd1f21016615c80cb001a00440da81cf0d1e0d844a0934f08a233dc13a8059022a066c8488677118210640bc87c2822b032c0da81cf001a25049a782b919ee1a3c1b0845104ea016413e8715072204544ff427d801a32d4082868f0cee230446f80f101da1b347ea84971e79016634782b9001a421483e8e4120fe1c540768f37030e3a7c1398059039640141ac908084eb41449a5904d25ba414a0e7c0cb036a0ae40068011204640b481a90a906c225042289029205e32a425788bd08b223744888cd706da061c74541b5857206d401f81cf04ea3ca48044275807e217c06686852016200c80641cf801a004423c810501c20f220dac00d002211e408280e10719069642f803f1ec61a247c98bcf1f21059e2dd93928197032c00641339012471208ac00d0022073a00fc4b10d31003615c8133001a007c7c7400d803e06940da811502ce003411bc68522ad059e0b39094822b003411b8114836b007c006823720590696794800c83371c5484b4167863e425c43f90508267007c77a412f9ed203b479241278e22424a068c73b039103162f180530641022643691bc802703c47bc400d803e0ae4009800d022a4252006c2b9003e3e3c8048013205a00fc84b8ef50e2a0c7c006887720a1003600f82b9002640b47c7831f201200fc84b87150d1e02240068e4501a20312044d1f10111034635a90908027007c15c808900263e3c068918b0f0e3db432983b3024d04061a08f3a8113007c15c809d05720d4a03cc3130805017e43c86a8804703c47e2401f803e3b1c00f80231dee162c076857f0a723b0c2dd853f092a4374778402380be3ca4011405f803e01e402f407f8d16370a03cc6bb1df9017e00f802300be1a2c6e1839680bf017c00f8efd1df63bc40998ef680bf01e400f868f1df5007e0118f2900be01fc1e7801f10b63e2a03fc05f004601e403f868922ae3e5c7ca8f810e2a1a3c611407f80be01e41c88d3f1a863e5c7c98f911f2a022434788c1088a12bc5de8bcd218a1a6420c85c30b7a13842cc854500fd02267cb8f931f2225dc7ca405f825e017a036c1f9276a07ea02fc06d00f2008c044805f07c207f44cf9083209a25cc34782ff085101b602f8079004602241c8810100da420c82b868b1845))))) (q (q (q (ReplayFast.packedGroup 6 0xb748e64353861e0d24182c0530bc61b0c93784a309f61d64263899d0a6e1f342d4871c83b3424c02985e3172e0a3436184a31e7e3a9c25381d901da2fb2178d05920aa414482987b500a6178c5cb828d0d861ad42518f331d22129c4d242dd894e0b72075c08100a21b146c980c8805302047248e451c9a2e5c14680eb061e356c1478e051c8e09e401442ef83160b3c05a916c85d309bc75142dd84e20af469e911485ab0c94958838a859b020c4318644858b1dcc39b82c527c50af635c846a85431f8c14dd20d0c161f2a12ac6bf0ae90936341807084774b24617422580a6080e3618aea83b309bc0ec402980521ed45ff40eb8bc62c9418283a6811b0dbc0e24081810202740d3801d01020274715808d1fae080c7e7822503663f5476886c3044a3f6c35e8d5f1ac609c43da80eb1fb204ec78a80f31cea01240e7cb89039e0c82079c6f1187e13aa075c4570d1a30dc48680eb07ce05dc94385910aee03cc27184b91161089622b824f0d8e17841158cc9168a3f6400092970eba0bc47ea42038102027404680bb0d863f547ed8fd7013a093c13887b505ba09341878f15051e0bcc0148bfe810306dc040808d003a080c07880cd1c423e44112824f19ee03c421b81a11f1d08961668238840702040d3c6c30161038635e86b9213902060db80e1011a0074040822506a610b435f84370343139c22b8dda81d71a34174408181c20074078814501020a6c7c740e1836e10b400e808d01e2038441e8f93037e20f413889ff00660dbc01881c50d1a16ec10183b681c3038400e822501e222ac0608f8b0de2491c0ee40e185ba08e2046c0e11f8a027436580b1003a03847158fc5013a02347e784571fae01543658ed10c8e3f6c18282b31a6e352c5a48269070a04ec1fa8d871b0a3c548b991670dee08443d493bd0d421a8c7ea821916261ed46238068811b3f5c00e809d00aa1b2c7158ed1085e191c12a8fdb011a03ac1878f151faa39d417987b5018209e458383c117fd038607081b682cf033484240e183420f0c00e823b01e23e3c71080e1086e115c4ff85c70b7e10b2070c0f11f1e3884159842f086e0a843f181a704722db407081668543115c1db868d09da10b2040c08104710a6e4ff83b7008e1aec46f8b3484771b149fd422b8ffe08ac66442238d660d820d0c3c30d9602c400e8225034210b402a8b45003a1b2c0788f93047210dc22b82b31a6e352c1338269070a27fc1fa8d871b0a1ad43da91730dee084437f82190dba206c49541bf8e2627fa0d0c42f04aa08e2084c6791b85033e8d8915e808f139c643401d801a401c006801d057a0034084804708be00740679087211e068483d81bf0442062c1a190890316422c16787b505aa223c96b9368837f0034023904f04e242220d0d04f059a422c8448271076a413c8478fd113a2171c0e240cf888a01247c680f11fa202be0c585e302e205b41e98212803b117c084800d211e011c8278ef31d420684843801d1c86002c057812720f502be005908904de033c25b83e305da209c67790fa803b09bc35e8dc7018206fc83d84b11c0224a4057801d222a116c14d82a10446055c4138365125642248a486de837f0b3484590890d7a2fcc25b87b5104e24ac23541a1801a06fc361800d008e413c750826f08be042484786bd1de6030411d85e3172e014c107892320f6129c26e801d222a055c4108363223a06840b9423b801a08820dfce4305ea014c1104047801a3bcc084908f08c6421c35d83671e72119c02381bf21123e340788fd103160bbc83d84af060a0acc1958d4b0f9e05b41bc85bb0716436c11d853f04220d4496f4467a10e088402882f51c8634dc6a586c51d42422414a835d1966197a231c00d00f2088222fc00d06d1103e96f936b167d0ed602282ee86bb322c8618bf2868715743ce42ef8316198c17740c98d8a0acc6db92e51a6e0324133430b82da1cec2e0428d8bc60c4c63a927d13662e5205ac28d25ae02d2167c4050a32459a046c6cb00921324046879f041e0d0c12a89d70a4a2d420eec27909760192084c10903030034803410983021e0c0068dc91b8e051483d81dd210e422442f932d1f1a03c4084417d918205f20eed0890d722d143ff883d0a7e3a8425d81dc857b40ec110c2071fa107766b5841c83573b341f58b048177217c2f080bb0ffd061e25884af1d0d0606006904f040e05e60af86470139059e4748ce513c9049e35f816681cb02cc093800f01ca2e0c0c081791d2106065c18f810d6241446f582190302061c82684b101e202740018e3708ae317413c9052830f2e0c5c981a28023013c008418197063fda072c00f030206ac0c38deb043205e40ee8e9f01ca3a920eec6bf02ce4214110907e82cf0b3c4ae853f11c2059c29d4187835606040079005057a05e473f900b09623d8c422827310520d541ae8065009638c405f8457030e02da0d5c181049e02cc0079245057a37ac9778219051e2e4c9f4844b03ba06ac1c08bef04431afc1f188e5096e237c091878f19ad07761688f971ce23e4478683e3019e12dc41382ed100a019c2ac8b2e83031ac485490970d6240246f58219001e49141da81810139049e15e81dd1bd5036e29e84730a7502ce5c180b31bd6086436082bd001a036c8279007024e003c207907b08ce422206dc0db0166) (q (ReplayFast.packedGroup 6 0xe1e34581fb1b7e09a410c8c00833f0a340cf40d78012035a1bfc6b507ad021e342808686ef1adc480424597920072072c0e5003902ce059801c81cf09140734125824a3b7a1b2c653070d06460c88d5c86a72df489984ea866f1ad432442a18d7e3fda14dd247222909ee27390ee824b04940c041bf8d8605bc0df87bb0cca130c4f041bf8a9a108c4f0412f89f6332a092c12f0d8605fc092412f824a5014092814506ee04940978691037e0a8213acd230b810496092818083830d4c8044125824a3fdc13d8275200a0cdc1b28125003a070436280b120120ddc348829a86ef00747f841c19fde400c7ff8ffd0d220ddc27684af0e26115c8709001038238ba1b2c27506c9032e2bc80cb12190d9600e81251fee1b141b2837f02de402418981a486ff4d0c2ba437789ce2f347ff41d98d7615d2092c00d200e00740ec801d06fe04940b3900906fe3fc4802829f02ce116480584af026e438446d856f21623b248a9416790be1b042f081670ffd049600e812503b31a447f84125849e00740ec83771fe20a7c80890090d8605bc0588313052604921bbc37f1fe2139c802900b06ee13b4257829308a225d40ce437f801a401c1b2837f1fe20184804806108b21b040588575007700ec807437fa6863fc4807900b197627d21bbd005179a402a1b2c6910d1a3fd21aec0f100d10d561b18c7c867f0cfc35e86b91f590cfe7c486b51f0d0bde17b86bb07990bde72b86bd1c7500a631981c8803b00a419f900905ee3b7c00e835520221aec1b28ff709ce0d747188c9f052e402c3f784af1f621d4481d926486cb0acc64f8e3106bb06848054355803a00a476f833f2012139c17b900b19d614fc58281a486a71adc805433f80520cde11281a4860b0d8471842f7805240143418dc308950bc611e8f630bca0d52177d40520090a86434829b852615d213dc15f034908f63f1829b0a7506fe22c81bf1ff908ee2738cde833f1b0c02985e3172e248c10784fb074e131c2e081c907e6067a0ecd2f520061ad47ff41bf88b21adc7ff403d807a1af435c90a4807b417435a9060805300a400581d9007a3bc411d8ef5054206fc774422982363bda0f3c27b1da106fe09381be83bb1aec4ff40a99e861af4799403d83b200a4005801d054200f483f9053015204a484884e708d23a9481d842c81530894216403d85420764014800b003a079c09480a904520bdc41388c111be04dc01e8ea320760cc201ec00b0976077420c80bf08a208f401e42298016414427384af026e376446d823d193e114488e829725e2024a054c00b209a41f427380a91d3e40ec21b41e78542076401482ef05e2002c2228271002e07f464f82970a06220c88081eb03ce0cfc1148189115508a625d852d0452183a178c225083d0bbe112843685430a8401442d5897605da150c00b047a36da11dc00b0312447a0ecc06b005106fe72f903b223d05f675387131d5505d60d981bf089904ee09d8440825304a435b83fe82534c7c84840818d3a07aa034d2f30d721af47f44029810200740148069025235fc77881751dfa1aec77b84af195222f446188c1217e23744889117166a3bec0be8ee904e2335c3bf82bc82fb3bdc77e86bb00a2352c69b93e304d207ac1eb82ed22c63be20bac85f1d9a179458286c10ade14fc20d8efb02cf02c41504129805204665c9839e81e703b47634069805202041128ef4805300a400e808100d2139c079811920fe115c1bf883102ce19346ec8ea5094e011422b8f9101da3cf40c5879d00fa14fc05f9233025202420b3c6bf07d20baa08cc01d010200a403480f30d6e068408c816702ea1a04162855d085105d6841868d082215d20b3c78302cd04660408029003a01a435b80f30342139c1ae8e9f008a052c0ba81191f1605f407682ef1e6d05f602286c50566352c195826706f20b5208cd081210a1c4c3da8dc51b821adc273908302321a3425984ab21de246c63b85bb0b86243c2b785790ae2194429b88410a7e46920bacecd160a0b6c1f540f39c82391c25786b71aee236446f90d7124e431429f8b051c9a2cd472587490a72388472480ed07ae386413c85811c0901a6014801d010210bc07982251c8a41f48488457019a425c35a814120a209c43408175058a14fc2a7833700d105d60cd90950d1a10f2079c029010200740ec8225212641f4848845702fa425c4ed823b1e7605d482880f31d460bbe02282ee82eb424435a907d00a21b1469b82b31a9609a41338f8f06f2243484a82d506560b3c0ba8ea282fb373c6e5814b0f06057c58290510a7e05f46ce4119a10a41fc84090830d6a1ed4346940102ee0464826417582ea0f6a0ecc2251c8903868498713212d00a6331802880e3038482c86b520a500a60ec8029010201c418282dc80e300a40408305003a00a427381d9280a0bc4175808109ce0d4c2ba8bef0d1a05ec6c9838f0cf201c21a9c35d082d0bc60408e371c8e09c41784305890a0ed42ad81e1239a495c8c142f185d639247268e471c421ed40768e19076a381425b913119150b761c0828f8e2610aa0ecc081003a2c142a685531d9a1794217885f0f961f9c3f1858c81d70ddc70c402981020514075802905e2076414782dd21210a3e5cb828d061e0a3c168830485bb0b7414683b506910b76138828f06a62e5c2ad89db1d46) (ReplayFast.packedGroup 6 0x10da036cb930022018c0c68ef11e52421418e904c80231a1400840479d56397c02c8e748023018c0068f29172600440c18121032e11d4023806d269203841f580d1875e0a7c27380d102b206ca068c4770b7606443d180bf051501b67948b9300c600440cb804719ee060c00681c71e522e4c0318011032e011c67b867711be01b40908183073a10f47078ed11dfa254c77b406d9e522e4c0318011032e011c67b867711be11d40908183073a0dcc21e404780220ec4019401f89124152008c06300ea00347948011184a039c023908f1d42422c38983b51fa2007c3659041042e4222023c0111e52039c0878175021e01b40688046821f004461282eb00c5034679481dd0869011e794806300ea00445bd8c2501ce0ed403681e10cee237c0688eab1cbe3a8c0238e7481a33ca403189ff085a12ec699817680db100c008401f803e421a008c0d100da3ca40ba80d100da043c7948063049200440c68cf7010a005c48f81e1122208044ff84f7085908067558ea51d46254c06e41e1a142424c753801f1fad004682c8e911f8a007c008410f81a201b4794817501a20b5420f8e0f223d0346036810f00c6000c0688f29073a0ebc0be9349053e116408e410f9e52034467b80630006003408781c79de6383c827410f80c6000c068806d073a3ca467b86771182237c0878ee9088a397a087c67711be308c6f38d7681a33ca4031800301a20fdc1f98b93052207ec02985e3001a0d0429d810f04e9034602985e301a2016a0cbc285048601bc11f8c25256e4a7c593802704be44ec6a28197021e13447b2853a81cf3094073412188ea039e3228db90aba0c1c39f4063801a2e4c090869120f60484348868f00c60034794908f211a1a14073884b22ae42241a286c30882422c3da8f8d01e23f440f087cd038e00343489087211212bc5c98ea109aa09cc22c8c1d04020b845ef412180c63ca4090835908160a9a1acc12105ab3ca4038427da0fe3a7c1d381ca82431a14090421795e231ac13482d51d4104868ab868517260d6410b90811e524214389904d20fe025c48f87b5124e44fc208907d176a3a7c23a81211f9e25fc0a6c5c702990486389891f227e19dc46f892510121ed423b84790b7609a46ae8799238a048413e44119726085c0318283086d085e3428359001a3ca410b908b211e3e3482780970e2619dc49380f111be3f44844800d209e423c3da84eb1d4211d423b844d0b76443c843421786b23ca4208821701c20f8c1d4c11d05ff12bc67888bb117a231c46e832721a6123210bc21708ea10441ac8f29123e24441b08e491c9a391c722837f095e09a434c84791c55085e7948411124a19dc48f88091182244417f8217075239347238e0506da44121d4c4570751085e10b8e36889b178c23b441180c6013c00283b18d86449a1d4d1f71af23a921bcc6b31246083c26e84a7192d071e23a8477031617748b3818b03c2012c3ce8551081a03645b0807d19b2149c0e342838bc60fea031c68500c509fe141827e80c7455c03142ff9c8a42443788ea282873f8c35a8fde813f14a437d4063801a2e4c031809f0d2241ea04fc0631e522e4c0fe904d210a3bc44b986bd05fe0de48404063801a3ca4031809f0ce2110434889d11de6212c361912f2112050c843409f801a3ca41d881ed013e422c8478ef30e260c7635e8e0e813f3ca403181ed07622e4c04f8e131da23bf46bf836f1dfa1af468a8d1926923be404b9287063a435c2a0841907521df477b409f9e5201c41d8829f05fe212c04f86c307390ec67948e3700e23ca420881ed8aba232c9b88645089a07b41d88db8882300348278f29075e0d821f4c22305690f6e00680c086e73ca423b85bb177a1afc1ed41d1801a0052031c00d03fa018c060c01502f5018e1ac814b001a07f41b9806308821a440608ef31d420a7c22c908880c73ca467b800d01ea0e740e880632116423c77983798e26383a0e8cf2917260de404f8ef91cbe3bf46bf81d1012d027e79484e7013e383c1f1ce490e2639321bcc3791c6d0e767948cf701c20f8a060c00d0d22418c7298f031d6a0a7c0608811214d018e6d583af1dd63a546d990691c7212c406090f718c6249433b85bd0b86138441488c1222a018c6bc839d08ba06121bcc3af08ae027c33b84e7118235e472e406d860e01b42264373801a1042175c075076909fe028827e850701441418373194d0a9e17583e884bf0de4028818b07ba097a13fc2a704ce09fc1314345860e0d12170c2e105220ff42344489a1423be402c8fd6890f38fc35a8e3c88f71afc2588801272511e623b8bad0b76302223bc18b008a4e2c650447586020a240fd4473853e193a238c36f0b8e446a236c8c111be1112235c53f160a3f12234d17f12cd119e006904e88b7229c7c9445982862df2226c55d19c111162588d9707f11106348904e887b3ba409b9052885f2e4c8268e0f1de1108e14381f6847f309411f807507151086030803f20110f8e1f1905088371a2c3488c22882300540c443ff81e23e9a1f5c3eb211d0cfe078833e86bb0d7419f43eb8e26422a1f4d0910d6a425a09ec379172204f41c543e39c1e3bd21edce0f1ded0f5e0fd8dbf00da26fc0b843cd96f6102a1e0c691084105fe361817e876b0a9c36280510cd2099c13fc27f06f20e2a1d3c2690cd1))) (q (ReplayFast.packedGroup 6 0x60c008907f20f640140738e410d22087c125412381ae2e4c126813a822b2e4c087c0110895035e00880d70cc641f483d8e9f20fe421480286911c120454172809d0006390410f88ed0f1a048a06bc0d720fa41ec74f907f210a039c08740d7972608fc5f780d7025a09bc1a48369070210ac34881cb0612486a096c0112022401c804900b021f1a4417240d797de00443398293023a038413784b7070205dc215401b8d1e1a44846401180360804008831880db1b3c495401180da004479e81c7021e0034008806d1e723cdc257801b05fa04b40ad81a9048e0a1406b8f33033a3b0a0adcf37095e386432585791e1904b600d815b002201b479c8691095e1adc7a082ff1c321fac0c18d1b05ce3b0a087c01100da071c79b812d002239a479e810f1e82004434886b700361a2406691571e863ccc38a82e4821f006c0088f3d0d6e1a2417f8e1902760814087406d801a01b418c415b85fa1a24143842303f60904181406d80da352400d406d832e01b400d86890ffa01b40ee815b03c1067614f819c82b7091c00d82fd19ee1a4400880d704fe3ba421e905309ce23645e690d7124e056c9a5427f8022006c17e824701ae06a4134869101da3b1c8cd82559012058a0f0c1dd19ee03b471082ff1f2107760e3837c82c7139c46688e102c62e2a0cec4e700361a240ce406d832e01b418c419d83ba0672036c1e100d9081636282fd04fd078600d80f38d12455a036c691038e006c344806d03c203bc079905319f63f540018ef709ce067414f81dd84322f8c3a840f3802204ec0e38e0903c21a4403681290d22000c079831d09ce43848268bcd1eee076a0e3c663003506ae104815d852e35c20a6c205129104be2ec812e803708dc342801a825b003479c40a983264b12049ce2b050635fa00dc199051e02a400d831880e71afc48f88dd123a447413d8c7709ce35dc0498095094e02fc0ae812d23963d6200dc1dd003605340c1868b001a1afc00880731236435c1a28255211641ec79c8cbd211101ce0c1868b002201cc0d581c6829b006c0a681dc86b305ec013919e829b355435f8011029a308c48d90d703060d167788ec31df232f477b414d9aaa217c039c00d07d6039c08e807303064d22039c4af053e139c699875080371a1400d405b8b76036a00dc85f001a1afc0ee801100b63cf479c8f431e7e0d14389801b12c23c340658f41049a3c541c4814c80b7003435f805b00e619dc46082d506b242248458cbd20f50d6633b88c101da3e2c8fb8c2f21310b567238e4d1c920b547204073802200341f1811d01ce0bfc1b4405b801a0d9c1ac81dd0836004407683c908de3b1c021813b0a0a17740de805b02e605b41e883df00e602e21acc1dd072209340d9c0ef03650d1679e8f391e86386479f8f370e2647da16ac4af05a90c660088348851f00440d1423f800604ea0eecf2903b907860088bee83bb02a418c81e119ee00441478337047e0ebc799905520b2414c0ee904c851f3a8c84b8f3b01c241f484981dd212108fe008800d066e0a3c7a1908f2142427418e80ef1dfa000c11f428f80220cdc1a284b1051e0b9464490990a8a3cf21a2c0e706830b9483f43379cd23aac7538ea51d3e382416a41e1863200440f0431d89ce340a18cc06d01531a4405443078d0a0904377870d10f21aaa17bcf1b0d6a3c62175c6bd0d723d3a172c4b71236247c87b8927217e0db2170c7130f6a1ad43db42d58a8a1c4c64442918d7a0dbc38990b884fb3a743898e9a84bf120c35442438a6a0f842b6421784321c2c9d441e1848e06a45d8847d24aa27344e5872f05c9043e08781a9139a2ec2087c24703521dcc68686ef052101b6342885f03c201b400882170852090c799825f021d090e03880110486097c0f38387139a4efc10c8c0108e627dc1398c688487013c121813a84bf014c121c9e30bc60f5c4e693b107be05c210bc01103460784008842b042e0d2211fce751faa4fcc7ed421787022fbc9f9841683c3198c0f042018d8632c20f0c06d002210a2036c68500d907762a28336832f00441b4406d80da02a6008845e80db02a40368011032e077433a8ea305fe3a920eec4571cd204845fc41c7802204ea0cbc45700da19d4008819701b616ec8748348832f115c00880db0bc604ea090c5e301b501b642f801100da048470282f71c6e386472284b11c8e192415f827301fa06464148066824301b467b836080db01b4054c01101d501b6036801102420de435e80a901de3f6a090c06d0242004403a804f1c1e079a090c05300e901b67488e37002201b41bc8a10821f03bc7e2406d80da414a03ac3e90ced01b68fd86f080c74184389905e802300345c980110d2241ec34280110d221a3c33880631e5207b4006908f211a455c845884b088206a4361908904d2421c1bf84af125624b423888c111be20247e884452336000c72f824708ea060c03a81ed032611dc03685dd0e1610342c28a1c80db1aa4355887908fe120424b831880233ca40f68b93002201b4073d0850e264202036c6850022018c7948b93210a01b40c18197209a1af4217406d9e522e4c00890851d3e01b483e810f184a039c840827d00a23f3c2e3910520fd043e5c98011209a2e4c008806d20fa3ca484286bb00c6383c7788003086d01b65c9801100c601d40368c25076a) (q (ReplayFast.packedGroup 6 0x302023c01f0032001c01d81a7007e011c041864501aa18b40c1866f0bd1011e023808f0101011e0c180ea803f001c01d8019034e007a01bce2101e238aa00fc717007e007c07a855d0c8a16ec023803700e6066c34082c4808f007c32285bb01ea1c5c023826f00e63e3c0788fd300063914040c33d281101ce13790e908f64d449f584550bf20e4c0a9806591f61522023c03f1d463aac38a8ea902d23a9201bc6911d46397c14f816305a204ca00fc037007e007c075821f035a2fbc20388d906920e043cb83f8806f00fc79d8f431cd21c541378f4102c23cf200fcbef003e21bc46088df01da11147c7401f84de00fc96681eb04320bb400f84b1023203fc4be401f83364354051916306d611fc2c48bc68033001c01d803f0d2200dc03986771236440400f804700ca02043488093223e006421640938092062c2f1830a81030124127818d1c4203c40578e2a808f00ec348800700e600dc0238081011f09c420b4047803e1a4401f8049030601d47268e491c323304723401f8d22023c0498095123e42fc01f824f003e011c13791b71dfa0a4476840958d22246c880809504de07ac17686c3041e129c5fb40958d22397c16891b68127013c04286910cee00fc209824900ea39347248e0504de0a4436180930811023e348808f05a2020648d9101236e0202047c6910206005c01f80850506246c880891f217e023c137815703d628a4505408f9cd203bc06e4073806e001c01d803f072201cc04a808f02ea01242f1818b04e9023e01f808f02e9025601f8413012a02fc05481b2817f00fc04781b2812b3d0c3898f3e811f04840c1845707c501ce01d803f006e001c0be826f017e01cc9a4919b023e220c1768bf709760472039c03f009e092406b83e2806f001c01d803f0d2200dc33b891b220201cc04a80d1212e016477a80430492019472240598d22247c85f80591fa6011404740d1800e00ec01b8691007e0044080809d01b20342080c007007601cc3488037012a00fc022808f01a303441148efc81a3001c01d80730d2200dc48d91010cee0254032803f0306393408d8e46812b1a4448d9101123e42fc01f8095212e3a8c13791b7245e214477a8e4500063f4a04ac0f50d2200fc04a802f1d56046c7524073800e00ec348803700e63cec84983e7212101ce003803700760344348891d2162247c85f8101073e0a7c8db912f242209a40394101800e1a440c18361000e00ec348803f08260b5470c40d18d22246c880810101a20256348891d2162247c85f867711be20bc443829f236e139c13d87c91aee44bc90886590d3609b413580950bde187c22a845307760ce467c8cf511690346348891b220219dc41380d1023200ba068c691007e104c19b4037800e00ec01f80e1017e048c1f18175007e0e44127810f02fa01140c5800304ea4d242dd85dd053e034401b83f306c607243e74123807e0ea2087c03f04de12c48d083e30006047418e934881b3139c0ac40bf807600fc16e403b80761a440088007034a04940018304807700440d28007007602fc0878011024a03560c58003068502fe00881250526018480481831c620bfc805403b8076069c00380111cfe00ec80484b1021e069400881250106000c2b780d51c6100ee008829300761b04178816e811f062c348891f217e19dc417829f236e44bc134836300f61f3c05f808e8153178c05440d7843e013c00880610d221b0c32d82b5094e21bc8d092cd04e2035a069c09b01b2366c0b64065843e115c09a9402805f1a4448d9101123e42fc33b88df104e09bc90d8ce909620194033939302ae48bc0f5821b09be034c0a985f3073200bc0c2411984de12c403380fb03d503566789231064d001e0088007024a0354778907b023241fc348803f0032069c0734119800e03547788011024a41ec83e907f0d22095412840d581aa2e4c1b440d58022001c092869101aa046400c8b93082d03560bf81190022001c092869117260354434834881ab0a7c01f811d01c209c4273829d120e03541f14119800e046208ac0490291035e75e87131d75025e26480490419001e04b80070036198c0d38011200a00fc20a907d0022401406b8333043e092c83f40d78022401401f83412109001e04b80110036001c84182df200a249488b91231012035c199821f19223e2a06bc011200a00fc127826f02ae48bc4bf80cb80063902003c0970196063400387c51726004403080d6800f00445c9800707f5040e4929117020609bc9178d5b03d5040e0088e050ae6500a065c097022a00fc1c88b930036004406580030306027408189690e86135c10b921a8197025c0918b93022a1a0c5d283c9099e0da43418043007e0e445c9813b07020e3c0de85dd019605cc40283551f21048e5c98115007e035e1c8801b01d6087c90d8bee812f025c06b8123009e0044030824f200a10a432282490bc639044bf821f11da41fa04bc0d7009e092406b804f025a025c0a4c6c3039d025e06b81230022018483d9085200a42047208f370d22025c10f9406825b035c091801100c204b483d80e71c823a7c3488148825b004403090192026405c0cc86910cb64bfc253896502ed048e02781be81af004406b803f028a401206bc0d70306035c091812d049e00440ad907f200a39044bf829882b710a40c58342825b) (ReplayFast.packedGroup 6 0x4e600590f8826b002c6444133801643da096c00b18c504a600591448247002c49241218016248208fc00b1235046e005891e8233002c43a410f80161b7a075c00b091903a600586dc81c7002c3cc40d9818a026206bc00b06c1031e00582732646107445e8823217e2d5c88a82532612031c6fe83bd194900a60b8802902d502be0058c6e8153002c34888748147002c34888f0812b002c33b4081801647f2038c00b123901a610e83170c31018623a847680971a2c698929f1b860c3201cc6c1047a05ba015c011007e049200bc0112011004e1ab835b03f1002e009800b0c8e00aa005c00b00261acc01580d1002e031406b40178056005c0688012802f002c07880e2801701c400b804b0d6a002c338802b00260154359803910ba01a415a801100c2173200bc00b0ce200ac00980550d6600e442e8069056a0044030801715d6050a00bc01100260184015800b002e2e4c04082f70816067a040c01300961ad401c801100c21acc06280d88097004c015800b0ce20154359803910ba01a415a804b00e350140154069801a422400680110026018435a806907fe3f9a034c013005601543598aea807b102c5c4832b099203a41e740398022004c015800b002e102c092402b805600440098061007100ae01e802b0016025403886b90d7a004c822903908ae059c115904280b303bc7df403d805601c435c86bd002602040388013002201845c9806905d500ae00986b1003a0164009800b012a1acc051803d00560d72051c0130d6200743598cb110be178411e803a812b01c435c801305724222038c071002621cc20f406d857634e2009c129054e1acc051806d00260a9464282b30fbe369c7e9826704c632fc1bd80a9045a025410881f306a24eac11c4013821e0a9c057810f002601b6051806d0d660acc6d380eb1a6d02be0af80ae81471acc051810f205a1acc051806d80da043e1538011007e0702081c0a3054a0c9497280010203028c69b82b301d72cb41334095845e45f4482916b0422159c0fc400b812a002c15340e39efe1ad47bd40d79f861ad47df40d180aa01cc69b82b3165a2d22025c0c508ca3e6a005c00b01ae1ad40258f9101da3cf404980d08017035c35a800b082d03765d2899d12d1036635986750ce205fc0588fe31fd20f9c7f540d781ae1acc06280950861035e04a8f968017012c04a80d71726002c02a86b3025e03044ff40d78d6a3e4435a86b30096002c02a8b93025e0304068c0f11fa9030649185e3041e13bc2e0818f09b5012e04a82a700160254060814d0b8a0adc27e88ef00950306205800a8147028c00e40bfa05e09e47454095812a191c00540bb80220182057cfbf0d6e3f4a04ac095015e0044036902c815f025400586b3054a02bc05d80a9167102ee057800b012a0ff41178d37056632141088285069a0d449d5813a815f002c6d3809481530dd467e40a3856202ca04ac00b012a00fc718803f16f6049204ac00b00e6057c0dc809c80e72e0c00e406d8d6e40ba005c00b002201c401f82a100160044210807080731acc19f803880d333dc35980ef00730314034400b80da04a401c8073001606241ae40738072121c35e8e58807300e471b86b91c8d00e6094806d012a007400582312442085417a8033048a00e403989511991025609486b100d901ce00582f924420aec3448231042a08d41809193074a04e4196406d80da01cc35f8dae80e701b435c86bd00e641144398fbe810302ec822407380da1ae41df406d80da1acc1e280c51f7101b681286b7204d01663458198809713f470a404790be1a2411e403b8bc2003429e87ff0b4a16343298256805f1574340814f058900ae338820f065e248a00fc33b0df100660068007800e00640cc83130441001e00c9087003e001c017802b003605a4844402f8032421c00f803f211e001c845908904e201b41bf402b8032007c01f908f000e00ac08d9088805b45bc1bf402b8032007c01f908f0e26422c015802d210d00ae00c801f00563bcc01f908f0e2a4234389908b053e001c00c8f8d06d203c42ae80830c8a3f442c285890b76174c206802f1d424b7c59f82ed25a6047c06f828a805f0fe4872869a8057006400f803f211e1c4c845802b005b3e341b480f10c8a178c7e8402b8032007c01f908f0e26422c843802b1d423e341b480f101aa3f42015c0070032007c01f908f0e26422c13784b108e23f4402583690c8a09242dd8e4307f2342c917401f803200448034019803e069c00c401f8d22001c01d801f007e00ac016802f04e23bdc2ba909700b20d22017c67711be23048db8ef50d9a3bda016c691005a46dc2ba82e8805b0fc477a402b800e00ec348801f0cee237c46083610056060c72286cd1c8d00ae04280110056027407782d10d22247c85f803f21722144634802f212d00ae001869106c202140758e051c8a03d4017401f803e006401d802b005a00fc02e933b01e24d02016c049040500ae02380190d220044015809d01e200b40db82cd1f1d00b607781e701b23cea015c01f003200ec015826904e2105c041864503162eb45b083ed0ff100ae023801f00e605ec00c8007007602042ae80830c8a062c96f862d07da00ac016808fa1aa1632040c03f07021c541c7834902d21a4404080e31ded020684881631ded01ce023801f03fa)))) (q (q (ReplayFast.packedGroup 6 0x26c01f9087029a13f420590f10765026e0008011079a406a016c0010d2200440069007005a104c5c9809a805b0004348808501a601341248001007e1a4404280d303be09a4362816f001a423c996907b1c8648bc016908881a70034779409b80021a440069405088d0216069848500020214015801101361a440069157211e4cb4341907b21121ed410386cf06d20274495801306ee09e475040d381a60004348807a81a703c406980010d22003484340d380021a4403c82c080e701cc7244025804a4772064c11f02a201c203fc71300fd02ae0c18e4681073a7c7558cc11d4901ce0c18ea680df09e407f80fd03d64c2c980406d823e440413c84bb02d207ac3918138800b132c40f4001800203cc039400180da0014000838f0d1a117a002c06d000a04ec02880c8800b0014036806f06910016006806d06d201b409d805102be0e44002806d0106003c0c4839e800302ac00080c98106352c06940ab810603240368051027501b603980830fbe01b400080ab010501b6041807301aa01b416340d5810601cc5c1924b01aa19e40418073054a36dc15992e5045e07bc0f8810b04c103560398083054a09141189221055e096c1c5830103e901b6039806d010501ce039808281a33a2c0098034810700348159405010502e65b980b8810740a4041810101ae040406a8ee503be01bc8168109095e03640f180d105b205e2084c45701b616ec075c0eb0831040606a8ee5009a092471940eb917a2374075405b80b605c206cc06f205a12bc20082851fe50356041806f205a0b4c81740d1836240d2041c23701063fc205fc37f2069020e041838d1ee603c40098fba81071a3481986c501a201bc8168083009a17140ef82b7074a007c26e8e8b049236640a7408388023b940ad902f0916236405f886f1256435c04140d1a80a40a2060cb931e5501be03780d10d960362037c0c101a2015403780d52051030608480d100de03042058ee50d9605bc3428125205e38cc22b810082130344006902a81830344037896d00aa092406a86cb02120302037c1a7027a01545a2806f0492004c365810d0aa2044c08b83ad020e04349de8cd90902010209ec06f027e043602a812f098a2782037c40b01a2074403741098ca6195c2ef92be80c3173c33281b500c10116117804482073f0434682b91f79040674580bf1c6612ec14d92f68107020c1bb40d593c6450c084855b172e176421291b1133a109c25040d38d8a040a05ac405060d02b60088f7281571b14080409f802240b204dc0850249024e3468448811f1c4c0e1408382c210740f58723206101fea03811e80fb3dcc0058f8080f700347c64077879a0492030c2430f75001e00880071fed012e007801c808f00441c640459b4a1aa201cc07f071900d679580e51e7100a60059050804f002c8154025a22e048a009c18b008a05ec00988730bc6024c650816d00060f4c10980ad1995004e0bd818b0096155c2a8855d004a000c013919f005206f40098ca1074a00e423b8035008e301a01cc045031605ec02585570aa20094013807d005206f42068529015602b49634013808a062c0bd804b0aae1544012802700fa00a40de840d0a5206ec055919f001e000c2ae85e50a6a2dcc2e28039031600d414382fb1722004c1af867927ba1bda01ac2cf016900a6022818b02f6012c2ab8551004a009c03e919f00061f3c1f2816d068e02e412c83d10425009e02280d2804b012c2a8855702f6062c02282db00f600a4013807d004a037c5c8840d075617746918ca102da11dc5af825d0c7a096437e4027809601ec2ab855b0052009c16d807700c213445ad80350a3e027a030c55d0aa2062c02287cf02da0e942ee8443011e0a0409e810d0cd900d601a87cf074a0f4412c8382806b476c32b84d08053011402585510aae00340c58083081a177469183110a79009e03d804b0aae062c0138bad01060d644a64027808a01ec01382db009615442ab817b03160a1403080290bba103406f807d006a14a404d87cf23b6067a04dc3d507a21bea03dc07b07b5023e1d29327070501ee02282f505b6012c2ae85510aae156c0c58365081a01ec041cb610a562eb203dc01d0fbe062c022828900520fd448c82bb12be459a025c17b009603540ce92df010619148d88147167e0d5c7db862d001a023a025c07b167e062c142913b11960c045d6804b092e4a5203dcb3f25be0d5c0bd818b008a026c5b08bad00f614ac0b6883b0a71026e04d818b0f39026e5828b3f075611dc2e985dd25be05ec006818b008a060c012813f00fa10345b2852900520f740cf87cf07aa1bea014c383005101ee0c5804516c201ec04d916d22be0fdc988419f96b61bea0cdc6910335035659f92df06ae05ec06a840f22e60e8c15440618d0a018203dc04516c200940024027832a0ff41f98287060207d403d802700090676022840f03162cfc1f983a3005100e60c5804512320ca41a8834d172100662f280388017002c00c40078016001a0cdc00b04f501d60058074832f002c1e0418f80160b320c6c00b18ed0626005857482ff002c0d0417d80164a120b9c00b121905c600590e882d7002c6ec416980161922088c00b0221058e005849282b7002c6bb415980162e320abc00b1669054e00583ee829f002c3264149801642e20a1c00b2645) (q (ReplayFast.packedGroup 6 0x2c1c6402f83c6198c006800b005e40a4072907a805f002c009846101ea078c006804b01ca034481a846d02ae00bc819404b83c600340138ea10096049a004c037003e198c000804d0346118400980090002003482790231d221a44088802f26950146000800d209e1a4425782d31dd2060c71b8819035d01360268001001a0394827404d800200f40d140418cc60034020804d0a7614e42ee80870ef21632026c2330d120be4331800d0a9e097c397917a808308cc3448040806f000401b90508083028416285ad21a900de01b800b205900de01b800d01ca421a01bc03d0691007e01b801e807b1a2442f81ec806f1a2442f81ed027500b60058f72803f00b400e801e804f00040068027209d00b6000800d003e37ac0728219019a27440c080e50002003482788ed2111007e04e8017800203c403e4009a09a0006000801f02823e4a000c0010022005c242803d013a002401b801f007e00b47cb87130b8e1b140cd8ec7009a03241248e20807b01040098009007a007c000803f002e00b47cb8e710e260442020c03d0012007c01680411e1a0f9c7c840418012007c000803f008100f6004801f000200fc01e80418e263e5a01ec03d00a2002401b801f0002005c016811f22023e2c786929d043e38843418249032e3b1a01ecb93003e3e2a01bc07b003f007c0008011002e121401680f1013a00f4004803f001a423c01b81412112422c40781cb010900de000801f0022005c242802d006e03c404e8051001209a40f2815d0231007e000802d006e047c8808121122600f400f8741001200fc006806903d207ac10d80410636423c6e48dc70282422484582770f6a0b8445c87250b361eaa020c02d006e047c880800903d609a40008011002e1214078809d00a201c485881aa807b050401b8001001200fc00b8485005a00440c480f1013a00f420980d70222010402a805b00c20f9c76181831c3101860398ef880b702ac77b40559d4e020c73440418026397c0018e04807b00040088017090a00b401b80f1013a01440c480090d8a0324a0280cb1de1007e01b802d000201c446380ed001a1b1400f8369071e0294051857917a60a5c90a817c803f00040048011002e1214078809d00a200b401b86c501920034009801f063e04ac8468e4b031a000c77d401f8d8a01c48588001007e0044104829704ce35c465f803d1afa007a01ec33b0ded00de0a086c50002002401f811d006e039c01e804d002e00b4367885d04920f8a01ec0370002002401f8017005a003401e87170e26039c9a4908f05a6427201ec03d00820004004803f267e00bc1cf40418002002401f800d008202f4006802f06d1010600b8037005a063c21480ed05a63cf201ec0370002002401f8017005a0034073934921160b4c08e403781da00045c98009007e00dc3898f42806f2e4c3318f3e80130024000801105dd00260008011024a00240c18e310002004404d8037002e00b401e91f71b1100f600b8001002200f4257900a807b026c22b80db0b7603ac00b40098002004404d86c5024a013415b8cbf03be171400b802d052a061c1718009007a115c64b808101b6137405c40098002004409281df0d8a013415b8cbf052a0b8c00b8187005a002405b84dd025a00040088125006e005c0c3804d03be1b1415b8cbf052a0b8c00480b709ba09a473f8f1f2016076c07e8191108900f600080111c6100de0008011024a013412480370136005c0168e311cfe115c258805b010100de00080110026069200bc0010022005c03b801700aa1b2c01680f3025e00dc5c98663007a037409180c9222e391c7248e1925f6381201ecb93051a00f201bc0f3005a0254460812112c2005c09780550d96000405d80d5002202c401b80790642173c020840908a201844d4810d13c21ec43858265094e1bd4963841d052e14fc054853904323a64357406181e600b404a80d5002e1b2c0908961016200dc0208055000210242288321118216143ba806123621d8c1618315094e02bc26c821918f101063658055064216ec00080bb005a4214840907f0f6a0e5c07184a70fae01844f0403781e600b403890b10002040401b90830bb63e2a01bc0170d9600b40798055019203540708037000200b400b805501e60f3436580d501c210b404a840908a204040518123222e02c408482190176116c1f3806d014a22ac5c4810d0aa204fc0898041032a2f1408341018002035400b80f3025e00b40919117023e249c36580b10212087410d8071118e015405d829703fe4e8c5a48cbf04d235ec64d86f709ba1bfc21f843b0b260404070845303d60e141dc842d023e249c0388947025203a4087839b0bf6042c6ea88ad213d042e1cd87b50e3e377419a90a282034214840810120fd042600080a9052e4a4c9d141018f6a03a201ec097007903ce0798001002e02ec03c817481e7005c36580b081c301c44638923041e178c26e84a7087e3c8c09a40178d8a000400b803f01e602c407040f3802e4244000803f212e00b4079907d1726198c79d909305e601fc170821f0a7e495472240f3802e424401680010022050484983e700da3cec75180130661005e00b800081b3004c0eb40d5801a118c84340c98192000204dc00100220602042c0131d4100b60008011001a1a4404280d303be171415b83a5005a) (ReplayFast.packedGroup 6 0x10c0028041090a0fec32d81bf1712045402e85bb0b9e178c25387bb0a7e090c3eb801d206200dc0028047083a40a200ec04100ba045402181bf03060072023c713000a22f489f80e30f6a011602c8f308083001c008804500260102022c007000a011a020c00512d9003e009801c800f003c0c18007002d00862c2854d0a71005e002800100fa03b406040078cc60014000800d028a009c0308006801f005c007401d80160014000800d004e001c82a8f330416413200bc01300ae005c0028001001a0344076807c802f0014000800d001601f40038029209a414c0288f32801f027400b8005801e4914002800f003a00843498b8480430074119800f003a008410882bb05561a14484402182760014007804b0026008400e86850466212c3bb934c80434914007c0211bd6003c11980e4801f00846f58d13069e0014006800f00d241ea007c00d1d420084358908700ce003c6f581270466401a010c01d1e5200740108041008a3bc474f907f00d61a145a781991c8208ec83e40458042010400e80451f223a9477b80f11faa0894032909119f6115c273816a808b008400e80531cbe1a145a7819900e205fc7514041803a029c0024021803a0034010868b00b500860069089211e0074036908b0f6a3a84033802120f6488414b8352800b02cc036868504662d3c42f8deb00be00140208021800200348478ea1209e390c845908901a641ec25d87b50ed234f4275400580be02cc1198deb0d0a217c03680b50002003468681f9008a01ec9f1802127e2423c845908901a6242400980050f6a0f647e889d1129d017e059806d0d0a217c1c8823300de2e140fc804504d2008417d93f10026017c18a86ff076e10b44ff868d02ae047c0908887124e252c04980e90f6a3e4a037c0b300da1a1442f806f008200041c89085209a41fc8408e9f210609cc346814902ee072c4bf84a7203a41f2020c041016501be059806d0d0a217c1c8807708ae01bc7558ea902e639c2037c457082601bc02980730d1a3f54111808101c233ea03cc0011d22014c829407781662d3c038ce0500a6391a037d09b00a6420a022c2ab057602cc00081f71a1a07e48dd8909004302cc038806f02de4fc45c282bb0dce011401040718d0a02ca037c0b30ace01b6100800880d7000400cd053209a0064748406980f60004006866300d62e4c0538071019e390c187880f1e723a0c09840678002119a032c011205e2d3c723405380320194039806f0a8615140338b7d00a64c22033c2730976222c4418827124e2d5c03384eb021e37f43de816480a700641398065097601cc1de80531046209c45e892b083213ac08784530f6a1ef4165806d0e0d014e1de829700ca01a403785450a861a4400c8273097601cc5ab806705920e4c0c2884f10aa224c60282a31bfa1da4087892b091601dc03c902d044a014a03cd22101c901de72282251c5501be00c827300ca12ec039841d028622f441190bf12222d5c0338b7d261213ac6fe83a1077a1ed4036c079126101a600c827300ca12ec039817700da01a420e8143117a208c85f891116ae019c5be930909d60e841de83711146301428e8ae880d309cc25d87190a8615141a984eb125624b4413880900ce4c241c9806880db006413984bb00ca05dc03982bf029205a409c88291012150c2a287bd00ce2df4034c185077a469a029c00b1f750066032871700e600642dd805300d212ec000813321ba11ac1d74069803201cc03b40538b76014c07280690d0a0664000905080d30394000817108ae01b2029c69100d1006600c807300dd006629d84bb0a7e107402980651182054c38b80010106006482c87b503aa023c0ac869105da3fdc9cd90228107000482b405380ca12ec29f841d1182054c00080830aae415c000905100a6185a041c00103450196032808300024152041c1a7001101fe06d8077800201bc2f1905080df00047e24065897609cc03b806512f6019c22b845508a620844128823104e4474445892b16fa4c24275810f02520e541de85f705961c1c498893b127a24cc49a8c051126226447c91f3242e465c2a487bf0f1a055c005811b0ed60a8c21980ff00de03b407c822706460d2c44d81cd03a60242032c077097601cc03f84eb125624b4460880908324c2422a839300c901fe1d08273097602145ab807f0106058a042c3a10976208c45e841901071154032c0fd0bf2019203fc3a10bf237f449d885701fa061203bc273097601cc20e8143117622f446188c1118e208c85f8911222e2d5c965806716fa4c2427582d70a3a0e842ff83bd00ee002c6fe80c7229224c449d893d126a030c44c885723e6465c045818501da03ec07b83231ada089c41f876b0b2a167c21c4079913e0dc203bc3a102ae17c45d9407380ee01cc4fd4077802e3ca4072407580023e02039c001078600041b780f11f2201f498480e5111623043788b4f1c4101c6922801c809f013c03a406d969e38da034c001204501865c98691001641647998e3720aa087c03f405b9b860da202ac0391fe101363889032809701740044041800208cc0538b851b7e498c4e54037a05a2d9c81a402fa05638cc0bf902e803f00347964009803e00dc004800d005e010401e900701ca002c7f84041805e112c0088689071a217c020402f801a078c017836901ca))) (q (q (ReplayFast.packedGroup 5 0x4c0c4801702aa09f401089790326103406f88f68027089400580011f0a03b474b80131e69005e00a800b001a00143488011000600ac000818905a6018a007c14b00160014001800d0056001c0008e37002e3a44030800e802f0054005800d000a1a4400880010cc6413406b82d308ae01fa00ac0010006002c7744005800a009a008c00120a6002e005800d800a40bc0028015206200448168037000e005c0f1800d04e2007c2578871005a00d406c801c802b0024008c017000a40a401b8007000a00440b390350d8602c4818801504e2005c044801d006e001c00a8271000a00440b390350d8603140589031009204541908f130b76023200ac0050d860044062801700720112008c005205e007c00d8037000e09c400286c3016240c441e9035089e1ed400a8011002600bc081810506de220c0e289270b760ab415e402f800a00dc00380470061007e00280172051005601b800704e2005c04480430049004600381e3001a00d2003c02f0006049400280112052000c0928011000a00cc0049031205a007c00a8ee51e56001c81740338d8603140028003024a004400a8098803f00540028003024a004400f402f80060494008800500a900560028003024a004402a8011000a00f4818802f002a40b4026800500063b94006902b20661a340c44015808200bc0028011007a40c4001803f001a013401d801d205640cc81a801300661a3402380151a660522023c36f1f7501060178005002200f481880031dca003481f904300821c440c4902d044a3efc07880ac805f0014008802f205d00e63618115018a00e2017c011000a00f481880031dca003400e9029205604548168137005e236449386850352217c13480be807f004401bc001000a408a003c13721b232f2001c003008e00dc008804b000e000473e800d1ff6014c7fc8b930795000e001804f008e00047e2805101de2e4c799400380ae00dc027803f00020164001806080b30a0c02b8037009e1a4401f80470096001c00080591d26417c83083c720b5016602b8037009e1a44025803f008e001c00080531d2e09f46414057809e198c028c047000e01aa027c04700cd012e023800120a5011e0058037800a40bc00b803680730014006903f1d1e40e40398fbe803b001400e4037800a001c00ed029003700147458053004d001e00280010306007400d80070022027c03e8039205e00dc2579028800f006c0034043800a003481e868d206d0106002800d207e1a34821401b80862d140d3865b094e1f1400e8183000a0004006839100fa009c01b800b003641340278e36806f001401390331c6640a42bc864a803b) (ReplayFast.packedGroup 2 0x48c88b922f0002002c71b800f0d86025c826807501c2008a007c015001600340028691000600ac000800f20b20764014400f8016000c006802b00020ebc3318015000a1a44008802905a64132004c00b00ea0004004800b00450026008800704f2003c1348015001600340028691000600ac00082250012)) (q (ReplayFast.packedGroup 1 0x340158001001e001c9a583af0cc6017400c40078012002c00680050d22001c000801100f241343318b9320aa00947994011801a001c00480050d22) (ReplayFast.packedGroup 0 0x580050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44319 : (runProg 6 (evenMask 217) (s44319,get4 s44319 0) p44319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h66 h75 h89 h105 h115 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s44319 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3318,Z7509,(R u65 Z24 65)⟩,⟨Z943,Z4242,Z943,Z943⟩,⟨(R u96 Z1650 96),Z5442,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),Z6708,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3515,(R (R Z7694 u25 25) u89 89),(R Z298 u66 66)⟩,⟨Z1124,Z4506,Z1124,Z1124⟩,⟨(R u116 Z1864 116),Z5744,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6949,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z471,Z3724,Z471,Z471⟩,⟨Z1350,Z4809,Z1350,Z1350⟩,⟨Z2021,Z6068,Z2021,Z2021⟩,⟨(R (R Z2861 u52 52) u55 55),(R Z7132 u118 118),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z692,Z3978,Z692,Z692⟩,⟨(R Z1513 u89 89),Z5176,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2214,Z6392,Z2214,Z2214⟩,⟨Z3101,(R (R (R Z7332 u25 25) u75 75) u89 89),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3373,(R Z7560 u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨Z1001,Z4314,Z1001,Z1001⟩,⟨Z1752,Z5483,Z1752,Z1752⟩,⟨(R u48 Z2406 48),(R (R (R Z6768 u25 25) u75 75) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z334,Z3591,(R (R Z7731 u25 25) u89 89),Z334⟩,⟨Z1162,Z4582,Z1162,Z1162⟩,⟨(R Z1920 u97 97),Z5815,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u116 Z2672 116),(R (R Z6983 u25 25) u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z518,Z3771,Z518,Z518⟩,⟨(R Z1383 u25 25),Z4912,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2061 112),Z6160,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2962,Z7205,Z2962,Z2962⟩⟩,⟨⟨Z724,Z4042,Z724,Z724⟩,⟨(R u32 Z1535 32),Z5236,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z6416,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3134,(R Z7361 u75 75),Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3410,(R Z7607 u118 118),(R Z193 u66 66)⟩,⟨(R u116 Z1028 116),Z4378,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1796,Z5586,Z1796,Z1796⟩,⟨Z2453,(R (R Z6829 u25 25) u89 89),Z2453,Z2453⟩⟩,⟨⟨Z354,Z3639,Z354,Z354⟩,⟨Z1195,Z4650,Z1195,Z1195⟩,⟨Z1950,Z5951,Z1950,Z1950⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7039,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨(R Z612 u75 75),Z3847,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1425 32),Z5055,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2150,(R (R (R Z6250 u25 25) u75 75) u89 89),Z2150,Z2150⟩,⟨Z2999,(R (R Z7246 u25 25) u89 89),Z2999,Z2999⟩⟩,⟨⟨(R Z771 u75 75),Z4106,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1576 32),Z5279,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2305,(R (R Z6493 u25 25) u89 89),Z2305,Z2305⟩,⟨Z3182,Z7421,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3464,Z7651,(R (R Z268 u2 2) u5 5)⟩,⟨Z1090,Z4442,Z1090,Z1090⟩,⟨(R Z1843 u52 52),Z5686,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2479 112),(R Z6896 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z398,Z3670,Z398,Z398⟩,⟨(R u96 Z1238 96),Z4730,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1981,Z6036,Z1981,Z1981⟩,⟨(R Z2759 u50 50),Z7085,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z647,Z3870,Z647,Z647⟩,⟨Z1463,Z5127,Z1463,Z1463⟩,⟨Z2177,(R (R Z6306 u25 25) u89 89),Z2177,Z2177⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7308 u75 75),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4174,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1608 96),Z5414,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u105 Z2338 105),(R (R Z6532 u25 25) u89 89),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨(R Z3236 u55 55),Z7451,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3328,(R (R Z7514 u25 25) u89 89),(R u65 Z115 65)⟩,⟨(R (R Z962 u3 3) u17 17),Z4258,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨(R u96 Z1654 96),Z5455,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),Z6728,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z309,Z3522,(R (R (R Z7700 u25 25) u89 89) u118 118),Z309⟩,⟨Z1138,Z4522,Z1138,Z1138⟩,⟨Z1874,Z5752,Z1874,Z1874⟩,⟨(R u113 Z2557 113),Z6958,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z497,Z3741,Z497,Z497⟩,⟨(R Z1354 u89 89),Z4840,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2030,Z6104,Z2030,Z2030⟩,⟨(R Z2866 u52 52),Z7172,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z697,Z3994,Z697,Z697⟩,⟨(R Z1517 u89 89),Z5185,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u105 Z2227 105),Z6402,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3109,(R Z7342 u75 75),Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z174,Z3380,(R (R Z7578 u25 25) u89 89),Z174⟩,⟨(R Z1014 u52 52),Z4330,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5491,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2410 48),Z6781,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z342,Z3613,(R Z7811 u118 118),Z342⟩,⟨Z1180,Z4598,Z1180,Z1180⟩,⟨Z1925,Z5849,Z1925,Z1925⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z6990 u25 25) u89 89),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R u9 Z525 9),Z3813,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R (R Z1407 u75 75) u89 89),Z4932,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2070 112),(R (R Z6189 u25 25) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2971 u50 50),Z7212,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z738,Z4058,Z738,Z738⟩,⟨(R u96 Z1549 96),Z5253,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),Z6448,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3147,(R (R Z7372 u75 75) u118 118),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3436,Z7631,(R u65 Z227 65)⟩,⟨(R u116 Z1034 116),Z4394,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5618,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2461 48),(R (R Z6836 u25 25) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z366,Z3645,Z366,Z366⟩,⟨(R u32 Z1209 32),Z4674,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1957,(R Z5968 u75 75),Z1957,Z1957⟩,⟨(R u113 Z2725 113),(R Z7058 u75 75),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z617,Z3854,Z617,Z617⟩,⟨(R u32 Z1432 32),Z5062,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2159 u41 41),(R Z6264 u75 75),(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3009,Z7254,Z3009,Z3009⟩⟩,⟨⟨(R Z775 u75 75),Z4122,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1580 32),Z5298,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2317 u41 41),(R (R Z6499 u25 25) u89 89),(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3194,Z7425,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z276,Z3489,Z7659,Z276⟩,⟨Z1095,Z4458,Z1095,Z1095⟩,⟨(R u116 Z1847 116),Z5700,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2483 112),(R (R Z6906 u25 25) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z404,Z3679,Z404,Z404⟩,⟨(R u96 Z1245 96),Z4763,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1992,Z6044,Z1992,Z1992⟩,⟨(R u119 Z2821 119),(R (R Z7107 u25 25) u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z660,Z3876,Z660,Z660⟩,⟨Z1480,Z5140,Z1480,Z1480⟩,⟨Z2181,Z6315,Z2181,Z2181⟩,⟨Z3056,(R Z7312 u75 75),Z3056,Z3056⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4190,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1631 32),Z5423,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2345,Z6558,Z2345,Z2345⟩,⟨(R u119 Z3252 119),(R Z7482 u118 118),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3337,(R (R Z7521 u25 25) u89 89),(R u65 Z127 65)⟩,⟨(R Z984 u115 115),Z4274,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u96 Z1658 96),Z5468,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),Z6735,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3533,(R (R (R Z7707 u25 25) u89 89) u118 118),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1145 u118 118),Z4538,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1899,Z5800,Z1899,Z1899⟩,⟨(R u49 Z2591 49),(R (R Z6971 u25 25) u89 89),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3760,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R Z1358 u89 89),Z4854,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u48 Z2039 48),Z6120,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u49 Z2895 49),Z7188,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z705,Z4010,Z705,Z705⟩,⟨(R u32 Z1521 32),Z5208,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),(R (R Z6408 u25 25) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3117,(R (R (R (R Z7348 u25 25) u75 75) u89 89) u118 118),Z3117,Z3117⟩⟩⟩,⟨⟨⟨Z184,Z3390,(R (R Z7585 u25 25) u89 89),Z184⟩,⟨Z1018,Z4346,Z1018,Z1018⟩,⟨Z1770,Z5503,Z1770,Z1770⟩,⟨(R u112 Z2430 112),(R (R Z6795 u25 25) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z346,Z3617,Z346,Z346⟩,⟨Z1186,Z4614,Z1186,Z1186⟩,⟨Z1931,Z5862,Z1931,Z1931⟩,⟨(R u116 Z2680 116),Z6999,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z567,Z3826,Z567,Z567⟩,⟨(R Z1411 u75 75),Z4970,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2076 112),Z6200,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2989,(R Z7222 u118 118),Z2989,Z2989⟩⟩,⟨⟨Z743,Z4074,Z743,Z743⟩,⟨(R u96 Z1559 96),Z5262,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),Z6456,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3157 u121 121),(R (R Z7400 u25 25) u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3452,(R (R Z7635 u25 25) u89 89),(R u65 Z237 65)⟩,⟨Z1044,Z4410,Z1044,Z1044⟩,⟨Z1818,Z5652,Z1818,Z1818⟩,⟨(R u48 Z2471 48),Z6845,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z377,Z3654,Z377,Z377⟩,⟨(R u32 Z1216 32),Z4690,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1971 u118 118),Z5990,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2744,(R (R Z7071 u25 25) u89 89),Z2744,Z2744⟩⟩,⟨⟨Z622,Z3860,Z622,Z622⟩,⟨(R u96 Z1445 96),Z5072,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2166 105),(R Z6284 u75 75),(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z3022,Z7290,Z3022,Z3022⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4138,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5306,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2327 105),(R (R Z6504 u25 25) u89 89),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3207,(R (R Z7435 u25 25) u89 89),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z283,Z3496,(R Z7680 u118 118),Z283⟩,⟨Z1102,Z4474,Z1102,Z1102⟩,⟨(R u116 Z1852 116),Z5712,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u49 Z2495 49),(R (R (R Z6921 u25 25) u75 75) u89 89),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z3684,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1325,Z4775,Z1325,Z1325⟩,⟨(R u119 Z2009 119),Z6052,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2828 119),(R (R Z7118 u25 25) u89 89),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R Z669 u73 73),Z3880,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R Z1489 u25 25),Z5145,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2197,Z6348,Z2197,Z2197⟩,⟨(R Z3078 u52 52),(R Z7320 u75 75),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z924,Z4206,Z924,Z924⟩,⟨(R u32 Z1642 32),Z5434,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),Z6596,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7490 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3352,Z7530,Z158⟩,⟨Z989,Z4294,Z989,Z989⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5477,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2402 48),(R (R Z6753 u25 25) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z330,Z3572,(R (R (R Z7724 u25 25) u89 89) u118 118),Z330⟩,⟨Z1149,Z4562,Z1149,Z1149⟩,⟨Z1907,Z5809,Z1907,Z1907⟩,⟨(R u116 Z2668 116),(R Z6977 u118 118),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3764,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1369,Z4875,Z1369,Z1369⟩,⟨(R u48 Z2047 48),(R (R Z6127 u25 25) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2952,(R Z7197 u118 118),Z2952,Z2952⟩⟩,⟨⟨Z719,Z4026,Z719,Z719⟩,⟨(R u32 Z1531 32),Z5214,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),Z6412,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3126,(R Z7353 u75 75),Z3126,Z3126⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3395,(R Z7592 u118 118),(R Z188 u66 66)⟩,⟨Z1023,Z4362,Z1023,Z1023⟩,⟨(R (R Z1787 u3 3) u33 33),Z5537,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2434 112),Z6820,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z350,Z3632,Z350,Z350⟩,⟨Z1191,Z4634,Z1191,Z1191⟩,⟨Z1941,Z5871,Z1941,Z1941⟩,⟨(R u49 Z2688 49),(R Z7011 u118 118),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z590,Z3830,Z590,Z590⟩,⟨(R u32 Z1418 32),Z5022,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R Z6240 u75 75),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z2994 u121 121),(R (R Z7239 u25 25) u89 89),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z749,Z4090,Z749,Z749⟩,⟨Z1572,Z5266,Z1572,Z1572⟩,⟨Z2292,(R Z6476 u118 118),Z2292,Z2292⟩,⟨Z3166,Z7411,Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z261,Z3458,(R (R Z7642 u25 25) u89 89),Z261⟩,⟨Z1070,Z4426,Z1070,Z1070⟩,⟨Z1827,Z5676,Z1827,Z1827⟩,⟨(R u112 Z2475 112),(R Z6877 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z383,Z3661,Z383,Z383⟩,⟨(R u96 Z1229 96),Z4714,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1975 u118 118),Z6020,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2754,Z7080,Z2754,Z2754⟩⟩,⟨⟨(R u9 Z630 9),Z3864,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1452 96),Z5101,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2170 105),Z6296,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z3032,(R (R (R Z7296 u25 25) u75 75) u89 89),Z3032,Z3032⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4154,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z5323,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u105 Z2332 105),(R (R Z6524 u25 25) u89 89),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3223,(R (R Z7442 u25 25) u89 89),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z293,Z3506,Z7687,Z293⟩,⟨Z1114,Z4490,Z1114,Z1114⟩,⟨(R u116 Z1858 116),Z5727,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2507 113),Z6943,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u9 Z463 9),Z3713,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1333,Z4803,Z1333,Z1333⟩,⟨Z2016,(R (R Z6059 u25 25) u89 89),Z2016,Z2016⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7125 u25 25) u89 89),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z677,Z3884,Z677,Z677⟩,⟨Z1506,Z5163,Z1506,Z1506⟩,⟨Z2209,Z6364,Z2209,Z2209⟩,⟨(R u116 Z3092 116),(R Z7324 u75 75),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z933 u66 66),Z4222,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u96 Z1646 96),Z5438,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R Z6678 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7502,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3320,Z7511,(R u65 Z26 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z4246,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1651 96),Z5445,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),Z6714,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3517,(R (R Z7695 u25 25) u89 89),(R Z299 u66 66)⟩,⟨Z1126,Z4510,Z1126,Z1126⟩,⟨Z1866,Z5745,Z1866,Z1866⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6950,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z472,Z3733,Z472,Z472⟩,⟨Z1351,Z4810,Z1351,Z1351⟩,⟨(R u119 Z2022 119),(R Z6084 u118 118),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z2862 u52 52) u55 55),Z7137,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z693,Z3982,Z693,Z693⟩,⟨(R Z1514 u89 89),Z5178,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u105 Z2217 105),Z6396,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3105,(R Z7333 u75 75),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3375,(R (R Z7567 u25 25) u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨Z1003,Z4318,Z1003,Z1003⟩,⟨Z1755,Z5484,Z1755,Z1755⟩,⟨(R u48 Z2407 48),(R Z6769 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z335,Z3594,(R (R Z7732 u25 25) u89 89),Z335⟩,⟨(R Z1173 u55 55),Z4586,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1922 u97 97),Z5816,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u116 Z2673 116),(R (R Z6984 u25 25) u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z519,Z3773,Z519,Z519⟩,⟨(R Z1386 u25 25),Z4916,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨(R u112 Z2064 112),Z6175,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2965,Z7206,Z2965,Z2965⟩⟩,⟨⟨Z735,Z4046,Z735,Z735⟩,⟨(R u96 Z1546 96),Z5242,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),(R Z6432 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3135,(R (R Z7365 u75 75) u118 118),Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3432,(R Z7625 u118 118),(R u65 Z221 65)⟩,⟨Z1029,Z4382,Z1029,Z1029⟩,⟨Z1798,Z5597,Z1798,Z1798⟩,⟨(R u48 Z2456 48),(R (R Z6830 u25 25) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z356,Z3641,Z356,Z356⟩,⟨Z1201,Z4662,Z1201,Z1201⟩,⟨Z1951,Z5956,Z1951,Z1951⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z7042 u25 25) u89 89),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R Z613 u75 75),Z3848,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u32 Z1426 32),Z5056,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2153,(R (R (R Z6251 u25 25) u75 75) u89 89),Z2153,Z2153⟩,⟨Z3004,(R (R Z7247 u25 25) u89 89),Z3004,Z3004⟩⟩,⟨⟨(R Z772 u75 75),Z4110,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1577 32),Z5283,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2309,(R (R Z6494 u25 25) u89 89),Z2309,Z2309⟩,⟨Z3184,Z7422,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3465,Z7652,(R (R Z269 u2 2) u5 5)⟩,⟨Z1091,Z4446,Z1091,Z1091⟩,⟨(R Z1844 u52 52),Z5692,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2480 112),Z6902,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z400,Z3672,Z400,Z400⟩,⟨(R u96 Z1241 96),Z4742,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1984,(R Z6039 u75 75),Z1984,Z1984⟩,⟨(R u119 Z2815 119),(R Z7090 u118 118),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z648,Z3873,Z648,Z648⟩,⟨Z1466,Z5133,Z1466,Z1466⟩,⟨Z2178,(R (R Z6307 u25 25) u89 89),Z2178,Z2178⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R (R Z7309 u25 25) u75 75) u89 89),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z883,Z4178,Z883,Z883⟩,⟨Z1624,Z5417,Z1624,Z1624⟩,⟨(R u105 Z2339 105),Z6534,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨(R u119 Z3248 119),Z7452,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3331,(R (R (R Z7517 u25 25) u89 89) u118 118),(R u65 Z117 65)⟩,⟨Z967,Z4262,Z967,Z967⟩,⟨(R u96 Z1655 96),Z5459,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),(R Z6732 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z310,Z3524,(R (R Z7702 u25 25) u89 89),Z310⟩,⟨Z1142,Z4526,Z1142,Z1142⟩,⟨(R (R Z1894 u5 5) u33 33),Z5760,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2558 113),(R (R Z6960 u25 25) u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z498,Z3756,Z498,Z498⟩,⟨(R Z1355 u89 89),Z4847,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2032 48),(R Z6108 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7175 u75 75),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z702,Z3998,Z702,Z702⟩,⟨(R Z1518 u89 89),Z5186,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u105 Z2229 105),Z6404,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3111,(R (R (R Z7343 u25 25) u75 75) u89 89),Z3111,Z3111⟩⟩⟩,⟨⟨⟨Z175,Z3384,(R (R Z7579 u25 25) u89 89),Z175⟩,⟨(R Z1015 u52 52),Z4334,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5492,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2411 48),(R (R Z6782 u25 25) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z343,Z3614,Z343,Z343⟩,⟨(R u119 Z1181 119),Z4602,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1927,Z5852,Z1927,Z1927⟩,⟨(R u116 (R Z2677 u115 115) 116),(R (R Z6991 u25 25) u89 89),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R u9 Z528 9),Z3816,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R Z1408 u89 89),Z4953,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2071 112),(R (R Z6190 u25 25) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,(R (R Z7216 u25 25) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z739,Z4062,Z739,Z739⟩,⟨(R u96 Z1556 96),Z5256,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),(R (R Z6449 u25 25) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3152 u121 121),(R Z7375 u75 75),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3437,Z7632,(R u65 Z231 65)⟩,⟨(R u116 Z1035 116),Z4398,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1814 u97 97) u115 115),Z5623,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u48 Z2462 48),(R (R Z6837 u25 25) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z372,Z3649,Z372,Z372⟩,⟨(R u32 Z1210 32),Z4678,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1959,Z5980,Z1959,Z1959⟩,⟨(R u113 Z2726 113),(R (R Z7063 u75 75) u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z618,Z3855,Z618,Z618⟩,⟨Z1437,Z5064,Z1437,Z1437⟩,⟨Z2162,(R (R Z6274 u75 75) u118 118),Z2162,Z2162⟩,⟨Z3015,Z7255,Z3015,Z3015⟩⟩,⟨⟨Z777,Z4126,Z777,Z777⟩,⟨(R u32 Z1581 32),Z5303,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2318 u41 41),(R (R Z6501 u25 25) u89 89),(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3203,(R Z7429 u118 118),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z277,Z3491,(R Z7662 u118 118),Z277⟩,⟨Z1096,Z4462,Z1096,Z1096⟩,⟨Z1848,Z5704,Z1848,Z1848⟩,⟨(R u112 Z2484 112),Z6909,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z405,Z3680,Z405,Z405⟩,⟨(R u96 Z1247 96),Z4767,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2001 u55 55),Z6046,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 Z2822 119),Z7109,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z665 u73 73),Z3877,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1481,Z5142,Z1481,Z1481⟩,⟨Z2182,Z6320,Z2182,Z2182⟩,⟨(R Z3073 u52 52),(R (R Z7315 u75 75) u118 118),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4194,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1633 32),Z5431,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2348,Z6560,Z2348,Z2348⟩,⟨(R u119 Z3255 119),Z7487,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3339,Z7522,(R u65 Z130 65)⟩,⟨(R Z985 u115 115),Z4278,(R Z985 u115 115),(R Z985 u115 115)⟩,⟨Z1712,Z5469,Z1712,Z1712⟩,⟨(R u112 Z2390 112),(R (R Z6737 u25 25) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3536,(R (R Z7709 u25 25) u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1146 u118 118),Z4542,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1901,Z5801,Z1901,Z1901⟩,⟨(R u116 Z2665 116),Z6972,(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3761,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1359,Z4865,Z1359,Z1359⟩,⟨(R u48 Z2041 48),Z6124,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u49 Z2898 49),Z7189,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z706,Z4014,Z706,Z706⟩,⟨(R u32 Z1522 32),Z5209,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z6409,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3118,(R (R (R Z7350 u25 25) u75 75) u89 89),Z3118,Z3118⟩⟩⟩,⟨⟨⟨Z185,Z3392,(R (R Z7586 u25 25) u89 89),Z185⟩,⟨(R u116 Z1019 116),Z4350,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1771,Z5505,Z1771,Z1771⟩,⟨(R u112 Z2431 112),(R (R Z6807 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z347,Z3618,Z347,Z347⟩,⟨(R u119 Z1187 119),Z4618,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1932,Z5865,Z1932,Z1932⟩,⟨Z2681,Z7000,Z2681,Z2681⟩⟩,⟨⟨Z581,Z3827,Z581,Z581⟩,⟨(R (R Z1412 u75 75) u89 89),Z4993,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2079,(R Z6216 u118 118),Z2079,Z2079⟩,⟨Z2990,(R (R Z7227 u25 25) u89 89),Z2990,Z2990⟩⟩,⟨⟨Z745,Z4078,Z745,Z745⟩,⟨(R u96 Z1560 96),Z5263,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),Z6459,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3158,Z7402,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3454,(R (R (R Z7638 u25 25) u89 89) u118 118),(R u65 Z238 65)⟩,⟨(R (R Z1065 u5 5) u17 17),Z4414,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1819,Z5658,Z1819,Z1819⟩,⟨(R u112 Z2472 112),Z6848,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z378,Z3656,Z378,Z378⟩,⟨(R u32 Z1218 32),Z4694,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1972,Z5992,Z1972,Z1972⟩,⟨Z2748,Z7072,Z2748,Z2748⟩⟩,⟨⟨(R u9 Z624 9),Z3861,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1446 96),Z5089,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2167 105),(R Z6288 u75 75),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3023,Z7291,Z3023,Z3023⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4142,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z5309,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2328 105),(R (R (R Z6516 u25 25) u89 89) u118 118),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨(R Z3208 u118 118),(R (R Z7436 u25 25) u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z287,Z3498,(R Z7681 u118 118),Z287⟩,⟨Z1105,Z4478,Z1105,Z1105⟩,⟨(R u116 Z1854 116),Z5720,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u49 Z2496 49),Z6934,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R (R u9 Z429 9) u25 25) u41 41),Z3688,(R (R (R u9 Z429 9) u25 25) u41 41),(R (R (R u9 Z429 9) u25 25) u41 41)⟩,⟨Z1327,Z4779,Z1327,Z1327⟩,⟨Z2010,Z6056,Z2010,Z2010⟩,⟨(R u119 Z2833 119),(R (R Z7119 u25 25) u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z670 u73 73),Z3881,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1500,Z5146,Z1500,Z1500⟩,⟨Z2198,Z6352,Z2198,Z2198⟩,⟨(R u116 Z3080 116),(R (R (R Z7321 u25 25) u75 75) u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z927,Z4210,Z927,Z927⟩,⟨(R u96 Z1643 96),Z5435,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),Z6600,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7496 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3357,Z7531,Z159⟩,⟨Z990,Z4298,Z990,Z990⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5478,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z6754,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z331,Z3585,(R (R (R Z7725 u25 25) u89 89) u118 118),Z331⟩,⟨Z1151,Z4566,Z1151,Z1151⟩,⟨Z1912,Z5812,Z1912,Z1912⟩,⟨(R u116 Z2669 116),Z6979,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R u9 Z513 9),Z3765,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1377,Z4900,Z1377,Z1377⟩,⟨(R u48 Z2048 48),Z6136,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2953,Z7201,Z2953,Z2953⟩⟩,⟨⟨Z720,Z4030,Z720,Z720⟩,⟨(R u32 Z1532 32),Z5217,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z6413,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3127,(R (R Z7357 u75 75) u118 118),Z3127,Z3127⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3397,Z7594,(R Z189 u66 66)⟩,⟨(R u116 Z1024 116),Z4366,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1788 u3 3) u33 33),Z5548,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u112 Z2435 112),Z6821,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z351,Z3633,Z351,Z351⟩,⟨(R u119 Z1192 119),Z4638,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1943,Z5872,Z1943,Z1943⟩,⟨(R u49 Z2698 49),(R Z7028 u118 118),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z591,Z3831,Z591,Z591⟩,⟨(R u32 Z1419 32),Z5027,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R Z6244 u75 75),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z2995 u121 121),(R (R Z7240 u25 25) u89 89),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z764,Z4094,Z764,Z764⟩,⟨(R u32 Z1573 32),Z5267,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,Z6484,Z2295,Z2295⟩,⟨Z3167,(R (R Z7412 u25 25) u89 89),Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z262,Z3460,Z7644,Z262⟩,⟨Z1071,Z4430,Z1071,Z1071⟩,⟨Z1831,Z5678,Z1831,Z1831⟩,⟨(R u112 Z2476 112),Z6887,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z386,Z3663,Z386,Z386⟩,⟨(R u96 Z1232 96),Z4718,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1976 u118 118),Z6024,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2755 u50 50),Z7081,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R u9 Z631 9),Z3866,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1456 96),Z5103,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2171 105),Z6300,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨Z3035,(R Z7297 u75 75),Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4162,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z5362,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u105 Z2333 105),(R (R Z6528 u25 25) u89 89),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨(R Z3233 u55 55),(R (R Z7443 u25 25) u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3510,(R (R Z7688 u25 25) u89 89),(R Z294 u66 66)⟩,⟨Z1115,Z4494,Z1115,Z1115⟩,⟨Z1859,Z5733,Z1859,Z1859⟩,⟨(R u113 Z2510 113),Z6945,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u9 Z465 9),Z3715,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨Z1347,Z4804,Z1347,Z1347⟩,⟨(R u119 Z2017 119),Z6062,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7126 u25 25) u89 89),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z678,Z3885,Z678,Z678⟩,⟨Z1507,Z5164,Z1507,Z1507⟩,⟨(R Z2210 u41 41),Z6368,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R u116 Z3093 116),(R (R Z7327 u75 75) u118 118),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z934 u66 66),Z4226,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u96 Z1647 96),Z5439,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),(R Z6680 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7503,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3322,(R (R Z7512 u25 25) u89 89),(R u65 Z29 65)⟩,⟨(R (R Z959 u3 3) u17 17),Z4250,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨(R u96 Z1652 96),Z5453,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),(R (R Z6720 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z300,Z3519,(R (R Z7696 u25 25) u89 89),Z300⟩,⟨Z1127,Z4514,Z1127,Z1127⟩,⟨Z1871,Z5746,Z1871,Z1871⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6951,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z475,Z3735,Z475,Z475⟩,⟨Z1352,Z4812,Z1352,Z1352⟩,⟨(R u119 Z2023 119),Z6092,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2864 u55 55),Z7143,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z694,Z3986,Z694,Z694⟩,⟨(R Z1515 u89 89),Z5183,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u105 Z2218 105),Z6398,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3106,(R Z7335 u75 75),Z3106,Z3106⟩⟩⟩,⟨⟨⟨Z172,Z3376,Z7570,Z172⟩,⟨(R Z1011 u52 52),Z4322,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1759 u97 97),Z5486,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2408 48),(R Z6770 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z336,Z3595,(R Z7762 u118 118),Z336⟩,⟨Z1175,Z4590,Z1175,Z1175⟩,⟨(R Z1923 u97 97),Z5834,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u116 Z2674 116),(R (R (R Z6987 u25 25) u89 89) u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z522,Z3774,Z522,Z522⟩,⟨Z1395,Z4926,Z1395,Z1395⟩,⟨(R u112 Z2065 112),Z6182,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2968 u50 50),Z7207,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z736,Z4050,Z736,Z736⟩,⟨(R u96 Z1547 96),Z5247,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z6440,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3139,(R Z7368 u75 75),Z3139,Z3139⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3433,(R Z7626 u118 118),(R u65 Z225 65)⟩,⟨(R u116 Z1030 116),Z4386,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1800,Z5603,Z1800,Z1800⟩,⟨(R u48 Z2458 48),(R (R Z6831 u25 25) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z357,Z3642,Z357,Z357⟩,⟨(R u32 Z1203 32),Z4666,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1954,Z5960,Z1954,Z1954⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7053 u75 75),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R Z614 u75 75),Z3849,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1430 32),Z5058,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2156,(R (R (R Z6252 u25 25) u75 75) u89 89),Z2156,Z2156⟩,⟨Z3005,Z7248,Z3005,Z3005⟩⟩,⟨⟨(R Z773 u75 75),Z4114,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1578 32),Z5284,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2311,(R (R Z6495 u25 25) u89 89),Z2311,Z2311⟩,⟨Z3190,(R (R Z7423 u25 25) u89 89),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3467,(R Z7655 u118 118),(R (R Z270 u2 2) u5 5)⟩,⟨Z1093,Z4450,Z1093,Z1093⟩,⟨Z1845,Z5696,Z1845,Z1845⟩,⟨(R u112 Z2481 112),Z6903,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z401,Z3675,Z401,Z401⟩,⟨(R u96 Z1242 96),Z4751,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1988,(R Z6040 u75 75),Z1988,Z1988⟩,⟨(R u119 Z2816 119),(R (R Z7096 u25 25) u89 89),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z652,Z3874,Z652,Z652⟩,⟨Z1475,Z5137,Z1475,Z1475⟩,⟨Z2179,(R (R Z6308 u25 25) u89 89),Z2179,Z2179⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7310 u75 75),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z894,Z4182,Z894,Z894⟩,⟨(R u32 Z1627 32),Z5418,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u105 Z2340 105),Z6536,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3249,Z7458,Z3249,Z3249⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3333,(R (R Z7519 u25 25) u89 89),(R u65 Z118 65)⟩,⟨Z968,Z4266,Z968,Z968⟩,⟨(R u96 Z1656 96),Z5460,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),Z6733,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z320,Z3525,(R (R Z7703 u25 25) u89 89),Z320⟩,⟨(R Z1143 u118 118),Z4530,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5785,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2589 49),Z6961,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z501,Z3758,Z501,Z501⟩,⟨(R Z1356 u89 89),Z4848,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u48 Z2035 48),Z6112,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R (R (R Z7177 u25 25) u75 75) u89 89),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z703,Z4002,Z703,Z703⟩,⟨Z1519,Z5189,Z1519,Z1519⟩,⟨(R Z2240 u75 75),(R (R Z6405 u25 25) u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3112,(R (R (R Z7344 u25 25) u75 75) u89 89),Z3112,Z3112⟩⟩⟩,⟨⟨⟨Z176,Z3385,(R (R Z7580 u25 25) u89 89),Z176⟩,⟨Z1016,Z4338,Z1016,Z1016⟩,⟨(R (R Z1763 u66 66) u97 97),Z5499,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2428 112),(R Z6788 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z344,Z3615,Z344,Z344⟩,⟨(R u119 Z1184 119),Z4606,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1929,Z5859,Z1929,Z1929⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z6996 u118 118),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z531,Z3817,Z531,Z531⟩,⟨(R (R Z1409 u75 75) u89 89),Z4957,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2073 112),(R (R Z6191 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2985,Z7217,Z2985,Z2985⟩⟩,⟨⟨Z740,Z4066,Z740,Z740⟩,⟨(R u96 Z1557 96),Z5257,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),(R (R Z6450 u25 25) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3153 u121 121),(R (R Z7391 u75 75) u118 118),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3439,(R (R Z7633 u25 25) u89 89),(R u65 Z232 65)⟩,⟨Z1036,Z4402,Z1036,Z1036⟩,⟨(R (R Z1815 u97 97) u115 115),Z5624,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u48 Z2465 48),(R (R Z6838 u25 25) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z374,Z3651,Z374,Z374⟩,⟨(R u32 Z1212 32),Z4682,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1963,(R (R Z5985 u25 25) u89 89),Z1963,Z1963⟩,⟨Z2742,Z7068,Z2742,Z2742⟩⟩,⟨⟨(R u9 Z619 9),Z3858,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1440 96),Z5068,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2164 105),(R (R Z6276 u75 75) u118 118),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3018,(R Z7267 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4130,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5304,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2319,(R (R Z6502 u25 25) u89 89),Z2319,Z2319⟩,⟨(R Z3205 u118 118),Z7433,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨Z281,Z3493,Z7666,Z281⟩,⟨Z1100,Z4466,Z1100,Z1100⟩,⟨(R u116 Z1850 116),Z5706,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2485 112),(R Z6912 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z3682,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1307,Z4769,Z1307,Z1307⟩,⟨(R Z2002 u55 55),Z6048,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2823 119),Z7110,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z666 u73 73),Z3878,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1482,Z5143,Z1482,Z1482⟩,⟨Z2188,(R Z6332 u118 118),Z2188,Z2188⟩,⟨Z3075,(R Z7317 u75 75),Z3075,Z3075⟩⟩,⟨⟨Z920,Z4198,Z920,Z920⟩,⟨(R u32 Z1638 32),Z5432,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2349 48),Z6564,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3260,Z7488,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3341,(R Z7526 u118 118),(R Z139 u75 75)⟩,⟨(R Z986 u115 115),Z4282,(R Z986 u115 115),(R Z986 u115 115)⟩,⟨Z1723,Z5470,Z1723,Z1723⟩,⟨Z2399,Z6738,Z2399,Z2399⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3564,(R (R Z7710 u25 25) u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1147 u118 118),Z4546,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1905,Z5805,Z1905,Z1905⟩,⟨(R u116 Z2666 116),Z6973,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R Z508 u73 73),Z3762,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1360,Z4870,Z1360,Z1360⟩,⟨(R u48 Z2044 48),(R (R Z6125 u25 25) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u49 Z2904 49),(R (R Z7191 u25 25) u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z714,Z4018,Z714,Z714⟩,⟨(R u32 Z1523 32),Z5211,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z6410,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3121,(R (R (R Z7351 u25 25) u75 75) u89 89),Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z186,Z3393,(R (R Z7587 u25 25) u89 89),Z186⟩,⟨Z1021,Z4354,Z1021,Z1021⟩,⟨Z1782,Z5506,Z1782,Z1782⟩,⟨(R u112 Z2432 112),Z6808,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z348,Z3619,Z348,Z348⟩,⟨(R u119 Z1189 119),Z4622,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1933,Z5868,Z1933,Z1933⟩,⟨(R u49 Z2686 49),Z7001,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z586,Z3828,Z586,Z586⟩,⟨Z1413,Z5001,Z1413,Z1413⟩,⟨(R u105 Z2110 105),(R Z6236 u75 75),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z2991,Z7230,Z2991,Z2991⟩⟩,⟨⟨Z747,Z4082,Z747,Z747⟩,⟨(R u96 Z1561 96),Z5264,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),Z6460,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3163,(R Z7406 u118 118),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3455,(R (R Z7640 u25 25) u89 89),(R u65 Z239 65)⟩,⟨(R (R Z1067 u5 5) u17 17),Z4418,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1820,Z5661,Z1820,Z1820⟩,⟨(R u112 Z2473 112),Z6855,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z379,Z3658,Z379,Z379⟩,⟨(R u32 Z1219 32),Z4702,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1973 u118 118),Z5996,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2749,Z7074,Z2749,Z2749⟩⟩,⟨⟨(R u9 Z625 9),Z3862,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1450 96),Z5091,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2168 105),(R Z6292 u75 75),(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3025,(R Z7293 u75 75),Z3025,Z3025⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4146,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z5312,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2329,(R (R Z6521 u25 25) u89 89),Z2329,Z2329⟩,⟨(R Z3210 u118 118),(R (R (R Z7439 u25 25) u89 89) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z288,Z3500,Z7685,Z288⟩,⟨Z1108,Z4482,Z1108,Z1108⟩,⟨(R u116 Z1856 116),Z5721,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u49 Z2499 49),(R (R Z6935 u25 25) u89 89),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨(R Z1329 u25 25),Z4800,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u119 Z2013 119),(R (R Z6057 u25 25) u89 89),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7120 u25 25) u89 89),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z671,Z3882,Z671,Z671⟩,⟨Z1501,Z5147,Z1501,Z1501⟩,⟨Z2199,Z6356,Z2199,Z2199⟩,⟨(R u116 Z3086 116),(R Z7322 u75 75),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z930 u66 66),Z4214,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u96 Z1644 96),Z5436,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),(R Z6612 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7499,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3359,(R Z7534 u118 118),Z160⟩,⟨Z991,Z4306,Z991,Z991⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5479,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2404 48),Z6761,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z332,Z3586,(R (R (R Z7726 u25 25) u89 89) u118 118),Z332⟩,⟨Z1159,Z4574,Z1159,Z1159⟩,⟨(R Z1918 u97 97),Z5813,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 Z2670 116),Z6981,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R u9 Z515 9),Z3767,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1378,Z4903,Z1378,Z1378⟩,⟨(R u48 Z2050 48),Z6140,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,Z7203,Z2958,Z2958⟩⟩,⟨⟨Z721,Z4034,Z721,Z721⟩,⟨(R u32 Z1533 32),Z5226,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z6414,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3130,(R Z7359 u75 75),Z3130,Z3130⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3399,Z7595,(R Z190 u66 66)⟩,⟨(R u116 Z1025 116),Z4370,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1789 u3 3) u33 33),Z5557,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u112 Z2436 112),(R Z6824 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z352,Z3635,Z352,Z352⟩,⟨(R u119 Z1193 119),Z4642,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1946,Z5902,Z1946,Z1946⟩,⟨(R u49 Z2699 49),(R Z7030 u118 118),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z605,Z3832,Z605,Z605⟩,⟨(R u32 Z1420 32),Z5028,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R Z6248 u75 75),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z2996 u121 121),(R (R (R Z7243 u25 25) u89 89) u118 118),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z765,Z4098,Z765,Z765⟩,⟨(R u32 Z1574 32),Z5274,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2303,Z6488,Z2303,Z2303⟩,⟨Z3176,Z7414,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z263,Z3462,(R Z7647 u118 118),Z263⟩,⟨Z1077,Z4434,Z1077,Z1077⟩,⟨Z1833,Z5679,Z1833,Z1833⟩,⟨(R u112 Z2477 112),Z6889,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z389,Z3665,Z389,Z389⟩,⟨(R u96 Z1235 96),Z4722,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1977,Z6032,Z1977,Z1977⟩,⟨(R Z2756 u50 50),Z7083,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z634,Z3868,Z634,Z634⟩,⟨(R u96 Z1457 96),Z5116,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2172 105),Z6304,(R u105 Z2172 105),(R u105 Z2172 105)⟩,⟨Z3044,(R Z7298 u75 75),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4166,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1606 96),Z5368,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u105 Z2334 105),(R (R Z6529 u25 25) u89 89),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3234,Z7444,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3512,(R (R Z7689 u25 25) u89 89),(R Z295 u66 66)⟩,⟨Z1121,Z4498,Z1121,Z1121⟩,⟨(R u116 Z1860 116),Z5738,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2517 113),Z6947,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u9 Z466 9),Z3716,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1348,Z4807,Z1348,Z1348⟩,⟨(R u119 Z2019 119),Z6063,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z7127 u25 25) u89 89),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z679,Z3886,Z679,Z679⟩,⟨Z1508,Z5167,Z1508,Z1508⟩,⟨(R Z2211 u41 41),(R Z6384 u118 118),(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3094,(R Z7330 u75 75),Z3094,Z3094⟩⟩,⟨⟨Z936,Z4230,Z936,Z936⟩,⟨(R u96 Z1648 96),Z5440,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),(R Z6684 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7504,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z3326,(R (R Z7513 u25 25) u89 89),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨(R (R Z960 u3 3) u17 17),Z4254,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨(R u96 Z1653 96),Z5454,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),(R Z6726 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z308,Z3521,(R (R Z7697 u25 25) u89 89),Z308⟩,⟨Z1133,Z4518,Z1133,Z1133⟩,⟨Z1873,Z5749,Z1873,Z1873⟩,⟨(R u113 Z2556 113),(R Z6954 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z478,Z3739,Z478,Z478⟩,⟨Z1353,Z4836,Z1353,Z1353⟩,⟨Z2025,Z6100,Z2025,Z2025⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7147 u118 118),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z695,Z3990,Z695,Z695⟩,⟨Z1516,Z5184,Z1516,Z1516⟩,⟨(R u105 Z2226 105),Z6400,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3108,(R (R Z7338 u75 75) u118 118),Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z173,Z3378,(R Z7573 u118 118),Z173⟩,⟨(R Z1012 u52 52),Z4326,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5487,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2409 48),(R Z6771 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z341,Z3596,(R Z7771 u118 118),Z341⟩,⟨(R u119 Z1178 119),Z4594,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1924,Z5837,Z1924,Z1924⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z6989 u25 25) u89 89),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R u9 Z524 9),Z3810,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨Z1404,Z4928,Z1404,Z1404⟩,⟨(R u112 Z2067 112),Z6184,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2970 u50 50),(R Z7210 u118 118),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z737,Z4054,Z737,Z737⟩,⟨(R u96 Z1548 96),Z5249,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),Z6444,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3141,(R Z7369 u75 75),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3434,Z7630,(R u65 Z226 65)⟩,⟨(R u116 Z1031 116),Z4390,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1809,Z5615,Z1809,Z1809⟩,⟨(R u48 Z2459 48),(R (R (R Z6834 u25 25) u89 89) u118 118),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z365,Z3644,Z365,Z365⟩,⟨(R u32 Z1206 32),Z4670,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1955,Z5964,Z1955,Z1955⟩,⟨(R u113 Z2724 113),(R (R (R Z7057 u25 25) u75 75) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z616 u75 75),Z3852,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1431 32),Z5060,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2158 u41 41),(R Z6260 u75 75),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3006,(R Z7252 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z774,Z4118,Z774,Z774⟩,⟨(R u32 Z1579 32),Z5287,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2315,(R (R Z6497 u25 25) u89 89),Z2315,Z2315⟩,⟨Z3191,Z7424,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3488,Z7658,(R (R Z272 u2 2) u5 5)⟩,⟨Z1094,Z4454,Z1094,Z1094⟩,⟨Z1846,Z5697,Z1846,Z1846⟩,⟨(R u112 Z2482 112),Z6905,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z403,Z3677,Z403,Z403⟩,⟨(R u96 Z1244 96),Z4757,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1990,Z6042,Z1990,Z1990⟩,⟨(R u119 Z2817 119),Z7097,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z654,Z3875,Z654,Z654⟩,⟨Z1476,Z5139,Z1476,Z1476⟩,⟨Z2180,Z6313,Z2180,Z2180⟩,⟨Z3052,(R Z7311 u75 75),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4186,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1629 32),Z5422,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2341,(R Z6552 u118 118),Z2341,Z2341⟩,⟨(R u119 Z3251 119),Z7460,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3335,(R (R Z7520 u25 25) u89 89),(R u65 Z126 65)⟩,⟨Z979,Z4270,Z979,Z979⟩,⟨(R u96 Z1657 96),Z5467,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),Z6734,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3528,(R (R Z7704 u25 25) u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1144 u118 118),Z4534,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5788,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2590 49),(R Z6966 u118 118),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z504,Z3759,Z504,Z504⟩,⟨(R Z1357 u89 89),Z4850,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u48 Z2038 48),Z6116,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2876 119),(R Z7186 u75 75),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z704,Z4006,Z704,Z704⟩,⟨(R u32 Z1520 32),Z5192,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,(R (R Z6407 u25 25) u89 89),Z2242,Z2242⟩,⟨Z3115,(R (R (R Z7345 u25 25) u75 75) u89 89),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z177,Z3388,(R (R (R Z7583 u25 25) u89 89) u118 118),Z177⟩,⟨Z1017,Z4342,Z1017,Z1017⟩,⟨Z1765,Z5501,Z1765,Z1765⟩,⟨(R u112 Z2429 112),Z6794,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z345,Z3616,Z345,Z345⟩,⟨Z1185,Z4610,Z1185,Z1185⟩,⟨Z1930,Z5860,Z1930,Z1930⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6998,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z565,Z3823,Z565,Z565⟩,⟨(R (R Z1410 u75 75) u89 89),Z4959,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u112 Z2074 112),(R (R Z6192 u25 25) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2988,Z7218,Z2988,Z2988⟩⟩,⟨⟨Z741,Z4070,Z741,Z741⟩,⟨(R u96 Z1558 96),Z5260,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),(R (R Z6452 u25 25) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3156 u121 121),(R Z7395 u75 75),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3451,(R (R Z7634 u25 25) u89 89),(R u65 Z233 65)⟩,⟨Z1042,Z4406,Z1042,Z1042⟩,⟨(R (R Z1817 u97 97) u115 115),Z5649,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u48 Z2466 48),Z6839,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z375,Z3653,Z375,Z375⟩,⟨(R u32 Z1215 32),Z4686,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1968,(R (R Z5987 u25 25) u89 89),Z1968,Z1968⟩,⟨Z2743,Z7070,Z2743,Z2743⟩⟩,⟨⟨Z621,Z3859,Z621,Z621⟩,⟨(R u96 Z1444 96),Z5071,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2165 105),(R Z6282 u75 75),(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3021,(R Z7286 u118 118),Z3021,Z3021⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4134,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5305,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2326 105),(R (R Z6503 u25 25) u89 89),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R Z3206 u118 118),(R (R Z7434 u25 25) u89 89),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z282,Z3495,(R Z7679 u118 118),Z282⟩,⟨Z1101,Z4470,Z1101,Z1101⟩,⟨Z1851,Z5707,Z1851,Z1851⟩,⟨(R u112 Z2487 112),Z6916,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3683,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1322,Z4773,Z1322,Z1322⟩,⟨(R u119 Z2006 119),Z6050,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2827 119),(R Z7113 u118 118),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R Z667 u73 73),Z3879,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1486,Z5144,Z1486,Z1486⟩,⟨Z2189,Z6340,Z2189,Z2189⟩,⟨(R Z3077 u52 52),(R Z7318 u75 75),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z922,Z4202,Z922,Z922⟩,⟨(R u32 Z1640 32),Z5433,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2350 48),(R Z6584 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,Z7489,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3351,Z7528,Z141⟩,⟨(R Z988 u115 115),Z4290,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5476,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2401,Z6739,Z2401,Z2401⟩⟩,⟨⟨Z329,Z3566,(R (R Z7711 u25 25) u89 89),Z329⟩,⟨Z1148,Z4550,Z1148,Z1148⟩,⟨Z1906,Z5807,Z1906,Z1906⟩,⟨(R u116 Z2667 116),Z6974,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3763,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1368,Z4874,Z1368,Z1368⟩,⟨(R u48 Z2045 48),(R (R Z6126 u25 25) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2946,Z7193,Z2946,Z2946⟩⟩,⟨⟨Z715,Z4022,Z715,Z715⟩,⟨(R u32 Z1530 32),Z5213,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),Z6411,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3124,(R (R (R Z7352 u25 25) u75 75) u89 89),Z3124,Z3124⟩⟩⟩,⟨⟨⟨Z187,Z3394,Z7588,Z187⟩,⟨(R u116 Z1022 116),Z4358,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1786 u33 33),Z5508,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u112 Z2433 112),(R (R Z6818 u25 25) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z349,Z3620,Z349,Z349⟩,⟨(R u119 Z1190 119),Z4626,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1934,Z5870,Z1934,Z1934⟩,⟨(R u49 Z2687 49),(R Z7004 u118 118),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z588,Z3829,Z588,Z588⟩,⟨(R u32 Z1414 32),Z5007,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z6238 u75 75),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R Z2993 u121 121),(R (R Z7238 u25 25) u89 89),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z748,Z4086,Z748,Z748⟩,⟨Z1570,Z5265,Z1570,Z1570⟩,⟨(R u112 Z2287 112),(R Z6474 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3164,Z7410,Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z247,Z3456,(R (R Z7641 u25 25) u89 89),Z247⟩,⟨(R (R Z1068 u5 5) u17 17),Z4422,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1822,Z5671,Z1822,Z1822⟩,⟨(R u112 Z2474 112),Z6862,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z380,Z3660,Z380,Z380⟩,⟨(R u32 Z1221 32),Z4706,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1974 u118 118),(R Z6012 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2750,(R Z7077 u118 118),Z2750,Z2750⟩⟩,⟨⟨Z628,Z3863,Z628,Z628⟩,⟨(R u96 Z1451 96),Z5100,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2169 105),Z6294,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨Z3031,(R Z7294 u75 75),Z3031,Z3031⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4150,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z5314,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2330,(R (R Z6522 u25 25) u89 89),Z2330,Z2330⟩,⟨Z3211,(R (R Z7441 u25 25) u89 89),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z289,Z3505,Z7686,Z289⟩,⟨Z1113,Z4486,Z1113,Z1113⟩,⟨Z1857,Z5723,Z1857,Z1857⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R Z6941 u118 118),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩⟩,⟨⟨(R u9 Z460 9),Z3710,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R Z1330 u25 25),Z4802,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u119 Z2015 119),(R (R Z6058 u25 25) u89 89),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R (R Z7123 u25 25) u89 89) u118 118),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z676,Z3883,Z676,Z676⟩,⟨Z1502,Z5158,Z1502,Z1502⟩,⟨Z2206,Z6362,Z2206,Z2206⟩,⟨(R u116 Z3087 116),(R Z7323 u75 75),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z932 u66 66),Z4218,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u96 Z1645 96),Z5437,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),Z6620,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7501 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3372,(R Z7541 u118 118),Z161⟩,⟨Z992,Z4310,Z992,Z992⟩,⟨Z1749,Z5480,Z1749,Z1749⟩,⟨(R u48 Z2405 48),(R Z6764 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z333,Z3589,(R (R Z7730 u25 25) u89 89),Z333⟩,⟨Z1160,Z4578,Z1160,Z1160⟩,⟨(R Z1919 u97 97),Z5814,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u116 Z2671 116),(R (R Z6982 u25 25) u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R u9 Z516 9),Z3769,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1380,Z4910,Z1380,Z1380⟩,⟨(R u112 Z2058 112),(R Z6152 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2959,(R (R Z7204 u25 25) u89 89),Z2959,Z2959⟩⟩,⟨⟨Z723,Z4038,Z723,Z723⟩,⟨(R u32 Z1534 32),Z5230,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z6415,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3133,(R Z7360 u75 75),Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3403,(R Z7600 u118 118),(R Z191 u66 66)⟩,⟨Z1027,Z4374,Z1027,Z1027⟩,⟨(R (R Z1791 u3 3) u33 33),Z5583,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u112 Z2437 112),Z6828,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z353,Z3637,Z353,Z353⟩,⟨(R u119 Z1194 119),Z4646,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1948,(R Z5934 u118 118),Z1948,Z1948⟩,⟨(R u49 Z2700 49),Z7034,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z606,Z3842,Z606,Z606⟩,⟨(R u32 Z1424 32),Z5053,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2136,(R (R (R Z6249 u25 25) u75 75) u89 89),Z2136,Z2136⟩,⟨(R Z2997 u121 121),(R (R Z7245 u25 25) u89 89),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z766,Z4102,Z766,Z766⟩,⟨(R u32 Z1575 32),Z5277,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2304,Z6492,Z2304,Z2304⟩,⟨Z3181,(R Z7418 u118 118),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z267,Z3463,Z7649,Z267⟩,⟨Z1089,Z4438,Z1089,Z1089⟩,⟨Z1840,Z5685,Z1840,Z1840⟩,⟨(R u112 Z2478 112),(R (R Z6890 u25 25) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z392,Z3668,Z392,Z392⟩,⟨(R u96 Z1236 96),Z4726,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1978,Z6035,Z1978,Z1978⟩,⟨(R Z2757 u50 50),(R (R Z7084 u25 25) u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R u9 Z637 9),Z3869,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1458 96),Z5122,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2176,(R (R Z6305 u25 25) u89 89),Z2176,Z2176⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7306 u75 75),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4170,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1607 96),Z5388,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2336,(R (R Z6530 u25 25) u89 89),Z2336,Z2336⟩,⟨(R Z3235 u55 55),(R Z7448 u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3514,(R (R (R Z7692 u25 25) u89 89) u118 118),(R Z296 u66 66)⟩,⟨Z1122,Z4502,Z1122,Z1122⟩,⟨(R u116 Z1863 116),Z5743,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R (R Z6948 u25 25) u89 89),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121)⟩⟩,⟨⟨(R u9 Z469 9),Z3719,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1349,Z4808,Z1349,Z1349⟩,⟨(R u119 Z2020 119),Z6064,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2840,Z7128,Z2840,Z2840⟩⟩,⟨⟨Z680,Z3974,Z680,Z680⟩,⟨Z1512,Z5170,Z1512,Z1512⟩,⟨(R Z2212 u41 41),Z6390,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨(R u116 Z3098 116),(R Z7331 u75 75),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z941,Z4234,Z941,Z941⟩,⟨(R u96 Z1649 96),Z5441,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),(R Z6688 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7507 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44319 ok44319)
