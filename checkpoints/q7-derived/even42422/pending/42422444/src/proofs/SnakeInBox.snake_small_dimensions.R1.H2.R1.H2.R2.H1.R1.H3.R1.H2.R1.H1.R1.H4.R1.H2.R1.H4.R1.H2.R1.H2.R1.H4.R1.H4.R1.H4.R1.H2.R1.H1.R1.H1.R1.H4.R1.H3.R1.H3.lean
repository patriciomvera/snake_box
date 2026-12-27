import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s33350 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3449251) (lf 1098968476817408036) (lf 1138821)) (node (lf 810742502202318980) (lf 9371909854331165917228) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 46734412161093) (lf 141298250874916) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621361844068098120) (lf 7382286350) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 95118293082253) (lf 9371909838938003128336) (lf 8707809052178392956970) (lf 95118293082253)) (node (lf 25841409253391) (lf 8043708257722201391158) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 141301337882706) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135043461982617780) (lf 675621314945531924) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 117108257235077) (lf 7822230220953321111580) (lf 134148338385006) (lf 117108257235077)) (node (lf 103915996881045) (lf 9372026966613175435342) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319301) (lf 74774172975112) (lf 134704470319301) (lf 134704470319301)) (node (lf 1056889) (lf 7748326147769501958166) (lf 1056889) (lf 1056889))) (node (node (lf 102815008776339) (lf 9372026940224896368670) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001260109979) (lf 141296640376844) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855819) (lf 1062926485121990668) (lf 138003407855819) (lf 138003407855819)) (node (lf 3309875) (lf 8707601877799440515098) (lf 3309875) (lf 3309875)))) (node (node (node (lf 188425) (lf 7379382255796850196496) (lf 1062947375842476070) (lf 188425)) (node (lf 89464347826477860678565896) (lf 9297996778346138517550) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1761487) (lf 115459526115366) (lf 1761487) (lf 1761487)) (node (lf 8389501005) (lf 945853783786012686) (lf 8389501005) (lf 8389501005))) (node (node (lf 5301985295) (lf 6420223625954293252120) (lf 909824988646293554) (lf 5301985295)) (node (lf 3288670225) (lf 8043708259921224646714) (lf 3288670225) (lf 3288670225)) (node (lf 14027448523) (lf 141303619682414) (lf 14027448523) (lf 14027448523)) (node (lf 140754200461528) (lf 765693303332323348) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 47832447049751) (lf 7822347314543632957468) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 9372026971011221946454) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907539) (lf 9224254817156718952456) (lf 65427317907539) (lf 65427317907539)) (node (lf 3383707) (lf 882787994900414486) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280084) (lf 7600959370658021179432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 129753177489422) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 1062930883167813646) (lf 14832853197) (lf 14832853197)) (node (lf 3293509) (lf 7231925402294775332890) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92919001391241) (lf 6862945479326081286160) (lf 1098989367538040870) (lf 92919001391241)) (node (lf 837765199746654346) (lf 9150539919346505515054) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 972891882211803272) (lf 1157536166317735978) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7584210991) (lf 111057654333454) (lf 7584210991) (lf 7584210991))) (node (node (lf 936845490254913676) (lf 9371864807339775852568) (lf 9224281871739832057924) (lf 936845490254913676)) (node (lf 168228903354419) (lf 8855365006862502707272) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432137) (lf 74769340940296) (lf 14027432137) (lf 14027432137)) (node (lf 140204578660539) (lf 765693308432629780) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1253401) (lf 6715371534432717832222) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 141303619682337) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 738667307118739468) (lf 5973385241) (lf 5973385241)) (node (lf 3408153) (lf 7748434234160559046678) (lf 3408153) (lf 3408153))) (node (node (lf 52228882915343) (lf 9371909852132142661672) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 141297177247764) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 1098960780235292686) (lf 14967070927) (lf 14967070927)) (node (lf 3293523) (lf 1098962979259269146) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1155085) (lf 9150404794865009737744) (lf 137447141720102) (lf 1155085)) (node (lf 95119232770189) (lf 9371873829932193398836) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 141299190513714) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753663295664) (lf 129749754937358) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 46731190542357) (lf 7600815248872875294748) (lf 1062960570653573194) (lf 46731190542357)) (node (lf 64324987412501) (lf 9298086866831360507980) (lf 64324987412501) (lf 64324987412501)) (node (lf 119861130453138) (lf 8707529810309797806088) (lf 119861130453138) (lf 119861130453138)) (node (lf 139105067180253) (lf 945837292588253204) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7969822190145161560200) (lf 9297978755151535980574) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 67623924949035) (lf 1157506477490077708) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398278171) (lf 7453160222693544607756) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260709) (lf 909809596020375574) (lf 3260709) (lf 3260709))) (node (node (lf 270365) (lf 9371765739143089799212) (lf 270365) (lf 270365)) (node (lf 1564861) (lf 1157518573057687578) (lf 1564861) (lf 1564861)) (node (lf 1827033) (lf 801730896981164046) (lf 1827033) (lf 1827033)) (node (lf 3309929) (lf 765702103988781092) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 9463472261) (lf 3187075) (lf 882798990016725030) (lf 9463472261)) (node (lf 98967590576260) (lf 9372062976718496792620) (lf 98967590576260) (lf 98967590576260)) (node (lf 178126521466949) (lf 1125990077601628196) (lf 178126521466949) (lf 178126521466949)) (node (lf 1007725) (lf 801734195516096526) (lf 1007725) (lf 1007725))) (node (node (lf 112710479093893) (lf 9372062961325334003728) (lf 93465871188010) (lf 112710479093893)) (node (lf 104465417232554) (lf 8855401025763917086774) (lf 104465417232554) (lf 104465417232554)) (node (lf 130306960629957) (lf 141301337997394) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826975031351) (lf 675621315885056020) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136348821) (lf 7822239228152575868956) (lf 117110136348821) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 9298122900026426048596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 7748398197666958622728) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105593) (lf 9224065673668950442006) (lf 2105593) (lf 2105593))) (node (node (lf 120409073901723) (lf 7600842277067709333544) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150620029082) (lf 141297310679054) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 76973733691404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3359031) (lf 765696601867206682) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319511) (lf 9371630615761105649680) (lf 909834881834975270) (lf 319511)) (node (lf 101166882300068) (lf 7896107279136445759534) (lf 101166882300068) (lf 101166882300068)) (node (lf 57730333745221) (lf 129753177489446) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930605) (lf 1098976173398310926) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26939175854093) (lf 7895981166252251250712) (lf 8707809056576439468082) (lf 26939175854093)) (node (lf 11879702697) (lf 9371900854828492554298) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 141303619698804) (lf 7583965263) (lf 7583965263)) (node (lf 8523849851) (lf 945837291111497748) (lf 8523849851) (lf 8523849851))) (node (node (lf 100615985504407) (lf 7896161312436369653788) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841239) (lf 9150666044325327929434) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384979) (lf 945830695518486536) (lf 14564384979) (lf 14564384979)) (node (lf 3326221) (lf 1062931982679588886) (lf 3326221) (lf 3326221))) (node (node (lf 121506572181645) (lf 9371846801737359360040) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091061) (lf 141303619682318) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 1125981278890524686) (lf 16980353237) (lf 16980353237)) (node (lf 3424585) (lf 9224173762259030786074) (lf 3424585) (lf 3424585)))) (node (node (node (lf 756688309946753156) (lf 9150341744470226436112) (lf 1062964968028782630) (lf 756688309946753156)) (node (lf 102266259726474) (lf 8855419035764380090414) (lf 102266259726474) (lf 102266259726474)) (node (lf 120410416455883) (lf 141298653577258) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523735119) (lf 111058593857550) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403094675) (lf 8855392002071987912728) (lf 107759522349124) (lf 10403094675)) (node (lf 100617462112403) (lf 9298113886230101524552) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027399313) (lf 909801896485699592) (lf 14027399313) (lf 14027399313)) (node (lf 138555311210682) (lf 7748434233061047418900) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 84628054252200188107210760) (lf 6862963501421172195358) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639129) (lf 1157507576733286408) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 882782497342078988) (lf 14564384981) (lf 14564384981)) (node (lf 3522841) (lf 9002812831175090257942) (lf 3522841) (lf 3522841))) (node (node (lf 52231030431759) (lf 9298239969427482083368) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819292319) (lf 1157522970835828758) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 765696601867108366) (lf 17114587351) (lf 17114587351)) (node (lf 3359063) (lf 801730896981180452) (lf 3359063) (lf 3359063)))) (node (node (node (lf 42334217805837) (lf 7600959357463881646096) (lf 7748515309948968140842) (lf 42334217805837)) (node (lf 130304007577765) (lf 9372026952319524274228) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 141300398407748) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528305913909) (lf 134148204118030) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1243039680132481045) (lf 9371702679952213475356) (lf 1126010965705211978) (lf 1243039680132481045)) (node (lf 101716973740197) (lf 9372026965513663807564) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158341) (lf 675614713446580232) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445872513900345131196) (lf 81371243282452) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 50031738724379) (lf 7822320294045380313118) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178115550791936065562) (lf 1157515273583230988) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 50033349713947) (lf 738667312084975628) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 945838392502534166) (lf 3211559) (lf 3211559))) (node (node (lf 1319069) (lf 9297996777246626889772) (lf 1319069) (lf 1319069)) (node (lf 2105535) (lf 1157540563290570778) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 1062939679260966926) (lf 1810641) (lf 1810641)) (node (lf 3457393) (lf 882795694300626980) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 10000375941) (lf 3416479) (lf 1062942977795899430) (lf 10000375941)) (node (lf 1384489) (lf 9150404811357684154414) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 93467145748518) (lf 117111747289221) (lf 117111747289221)) (node (lf 909387) (lf 93465468026894) (lf 909387) (lf 909387))) (node (node (lf 7526974222789667537028) (lf 7822122132363240767512) (lf 1098971775352291370) (lf 7526974222789667537028)) (node (lf 12752126127) (lf 9150566945342316298294) (lf 12752126127) (lf 12752126127)) (node (lf 8117504253868195217548) (lf 141303619682408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528440393833) (lf 6567734525950431543316) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7822230220957885309074) (lf 9371783744745506291740) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 9298239993616737894484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 7748434226463977652232) (lf 134704470204565) (lf 134704470204565)) (node (lf 3252619) (lf 7748371183765775745046) (lf 3252619) (lf 3252619))) (node (node (lf 8043492070650799079562) (lf 9371729708147047514152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124077) (lf 93469293232142) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 738671705165299726) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 84669374971930) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 7822122127965194256400) (lf 107759522054182) (lf 22541666230281)) (node (lf 828759099802157192) (lf 8855355985369596788782) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 99135754527527676485861384) (lf 17247879206) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104127393965) (lf 945863679390810126) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175837705) (lf 9297978751853001097240) (lf 1098976173398753330) (lf 26939175837705)) (node (lf 11879686289) (lf 8855419042361449857082) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 5534653800828964536328) (lf 5436448785) (lf 5436448785)) (node (lf 8389615675) (lf 1098959680723795988) (lf 8389615675) (lf 8389615675))) (node (node (lf 118208171532435) (lf 8855401011470265925660) (lf 118208171532435) (lf 118208171532435)) (node (lf 101167352135830) (lf 9372081016405773746266) (lf 101167352135830) (lf 101167352135830)) (node (lf 14430134423) (lf 1125974681821446152) (lf 14430134423) (lf 14430134423)) (node (lf 3457297) (lf 1125982378402299926) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615939732) (lf 9150512894450206359592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228341815) (lf 1157509776561881108) (lf 4228341815) (lf 4228341815)) (node (lf 16980353181) (lf 765694402843820046) (lf 16980353181) (lf 16980353181)) (node (lf 3244363) (lf 909811794506760218) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900812294652559497) (lf 9371720687753653223440) (lf 1126015363751493670) (lf 900812294652559497)) (node (lf 59926403964941) (lf 9372026949020989390894) (lf 59926403964941) (lf 59926403964941)) (node (lf 119860593524939) (lf 909824992068845618) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129856946281) (lf 115456103563278) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 9371909843336049639448) (lf 1098986069003452484) (lf 12013723795)) (node (lf 102266796671155) (lf 9371909869724328706120) (lf 102266796671155) (lf 102266796671155)) (node (lf 185823505580115) (lf 74774172778504) (lf 185823505580115) (lf 185823505580115)) (node (lf 114852675792889672658419804) (lf 9002812830075578630164) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 119307280507029) (lf 7895990176750040891422) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622837) (lf 1157532865501102088) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 1062926485121253388) (lf 14564368585) (lf 14564368585)) (node (lf 3375389) (lf 8707745990788493377558) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614550765582) (lf 6862972516317008347180) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325151) (lf 141297311399958) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 945840589646282766) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 90166933110820) (lf 3318163) (lf 3318163)))) (node (node (node (lf 86321394720907) (lf 7600977371862391160848) (lf 9224254835848416624682) (lf 86321394720907)) (node (lf 130304812884109) (lf 9371783759039157452854) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082885) (lf 141300801011786) (lf 114912724082885) (lf 114912724082885)) (node (lf 1675407238955171892) (lf 137447141720078) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 117108257235091) (lf 6862972507520915324956) (lf 9224435001823744327762) (lf 117108257235091)) (node (lf 103915996995733) (lf 8855401038958056620110) (lf 103915996995733) (lf 103915996995733)) (node (lf 51132995510293) (lf 738665108229881864) (lf 51132995510293) (lf 51132995510293)) (node (lf 2089087) (lf 81371780202516) (lf 2089087) (lf 2089087))) (node (node (lf 1270064576834289691) (lf 8043708244528061857822) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 138001394393259) (lf 882794047046451212) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357895706) (lf 1062926485121449996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522857) (lf 1098960780236013590) (lf 3522857) (lf 3522857))) (node (node (lf 1315079681447624741) (lf 8855355984270085161004) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1515697) (lf 1157559254988521498) (lf 1515697) (lf 1515697)) (node (lf 2105561) (lf 1125990074983677966) (lf 2105561) (lf 2105561)) (node (lf 3277173) (lf 8707773020082839044132) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 13221666949) (lf 3539325) (lf 1125993373518610470) (lf 13221666949)) (node (lf 57727112241189) (lf 7822257252446690033710) (lf 57727112241189) (lf 57727112241189)) (node (lf 116561924366468) (lf 111055640772641) (lf 116561924366468) (lf 116561924366468)) (node (lf 614443) (lf 93466407550990) (lf 614443) (lf 614443))) (node (node (lf 7527046286980976582788) (lf 7379409281792660979736) (lf 882803390882021426) (lf 7527046286980976582788)) (node (lf 7583703087) (lf 9372026953419035902006) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898083468) (lf 141303082762348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 113643749955258445950812216) (lf 6567779561946705330196) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 8855337961075482624028) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 9298140915524447191126) (lf 34638307680295) (lf 34638307680295)) (node (lf 9002984002601856041108) (lf 9224173752363426136072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3449251) (lf 9002749780780306956310) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539877081226) (lf 9150404808059149271080) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8389107757) (lf 111059332055054) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 882786895388639246) (lf 8389369933) (lf 8389369933)) (node (lf 3522881) (lf 84670314496026) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110510650499205) (lf 7895918111459421437968) (lf 945866977925742630) (lf 110510650499205)) (node (lf 102816082665643) (lf 9150512897748741242926) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399305) (lf 1157522972178006058) (lf 14027399305) (lf 14027399305)) (node (lf 138554371571884) (lf 1098986069003108366) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 82209907429036952849072136) (lf 7896107267041817853976) (lf 1125997771565678642) (lf 82209907429036952849072136)) (node (lf 16174686353) (lf 9372062984415078187066) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 666607512983814152) (lf 14027448525) (lf 14027448525)) (node (lf 69827243499579) (lf 7453250299084138692628) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 963857191877664914) (lf 9298239962830412316700) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3825655833) (lf 9372081032898448162936) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 1098953083654619144) (lf 5973401685) (lf 5973401685)) (node (lf 3227925) (lf 765694407407386646) (lf 3227925) (lf 3227925))) (node (node (lf 17044242358287) (lf 9298113868637915480104) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 141297177133076) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 945838390622994446) (lf 8523604055) (lf 8523604055)) (node (lf 3162451) (lf 84669778165786) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11476885643) (lf 7895990169053459496976) (lf 134148204118054) (lf 11476885643)) (node (lf 90673421238059478307602444) (lf 7822239241346715402292) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 1157554858552557618) (lf 1679437) (lf 1679437)) (node (lf 111225898279994892218925104) (lf 129749620686862) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14161436819) (lf 9372080980121890029592) (lf 9224317903835385970762) (lf 14161436819)) (node (lf 1482805) (lf 9372026963314640552008) (lf 1482805) (lf 1482805)) (node (lf 120410819158163) (lf 5534689829625983565832) (lf 120410819158163) (lf 120410819158163)) (node (lf 114852675792886373586534460) (lf 882786898207604756) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 119307280490633) (lf 7822230222052832739358) (lf 119307280490633) (lf 119307280490633)) (node (lf 1531963) (lf 141296371875848) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 1125976880843964428) (lf 14564270233) (lf 14564270233)) (node (lf 3359007) (lf 909809595080851478) (lf 3359007) (lf 3359007))) (node (node (lf 8191210140627843104918) (lf 8855220876281263800364) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 466993) (lf 141297311465494) (lf 466993) (lf 466993)) (node (lf 729169) (lf 84670314397710) (lf 729169) (lf 729169)) (node (lf 3473761) (lf 90167872634916) (lf 3473761) (lf 3473761)))) (node (node (node (lf 112710479093899) (lf 8855364976076177129488) (lf 909820590599782442) (lf 112710479093899)) (node (lf 8707709976289488486540) (lf 9371846809433940754486) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871749) (lf 111058593857569) (lf 130305886871749) (lf 130305886871749)) (node (lf 138555110105300) (lf 6272568606372032331796) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 86321931657349) (lf 8855220867485170778140) (lf 1126029657402867816) (lf 86321931657349)) (node (lf 134702322573461) (lf 9298140911126400680014) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530437) (lf 882780298319020040) (lf 119311307530437) (lf 119311307530437)) (node (lf 140754602934462) (lf 6272586621870053474326) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 120407060603027) (lf 9371900839435329765406) (lf 120407060603027) (lf 120407060603027)) (node (lf 138001528610987) (lf 141296640262156) (lf 138001528610987) (lf 138001528610987)) (node (lf 122610245066955) (lf 765688909849247756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162419) (lf 738675003834531866) (lf 3162419) (lf 3162419))) (node (node (lf 99517413531813) (lf 9371873825534146887724) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105521) (lf 1157562553523453978) (lf 2105521) (lf 2105521)) (node (lf 66528037642313) (lf 111055640772622) (lf 66528037642313) (lf 66528037642313)) (node (lf 3252619) (lf 9224281854147646013476) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 1204357) (lf 3473785) (lf 90167873224740) (lf 1204357)) (node (lf 98967590600869) (lf 9298140892434703007788) (lf 98967590600869) (lf 98967590600869)) (node (lf 1459212463857270853) (lf 1157554857613033508) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1621361844068098088) (lf 134148203528206) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 112710479126669) (lf 9371927853336512643088) (lf 945849387618811946) (lf 112710479126669)) (node (lf 61026049810471) (lf 9150512902146787754038) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 1157554860700041298) (lf 130306155323589) (lf 130306155323589)) (node (lf 69827109511255) (lf 8707538824106122330132) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 117110136316053) (lf 8855247889082935050268) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460773) (lf 9372062995410194464846) (lf 134702859460773) (lf 134702859460773)) (node (lf 117112149942421) (lf 1098953083654029320) (lf 117112149942421) (lf 117112149942421)) (node (lf 1056881) (lf 8707556839604143472662) (lf 1056881) (lf 1056881))) (node (node (lf 120407194820755) (lf 9372062969021915398174) (lf 120407194820755) (lf 120407194820755)) (node (lf 138001260044443) (lf 1157562552583929868) (lf 138001260044443) (lf 138001260044443)) (node (lf 120410684874907) (lf 76973196771340) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326259) (lf 738675008666370074) (lf 3326259) (lf 3326259)))) (node (node (node (lf 319497) (lf 7600743184681767469072) (lf 97863917256742) (lf 319497)) (node (lf 97318121808009) (lf 9371783754641110941742) (lf 97318121808009) (lf 97318121808009)) (node (lf 14362984648) (lf 141301337702438) (lf 14362984648) (lf 14362984648)) (node (lf 8389500973) (lf 97863514603534) (lf 8389500973) (lf 8389500973))) (node (node (lf 43433863667727) (lf 6715371531134182948888) (lf 9002920932959310135346) (lf 43433863667727)) (node (lf 7583703081) (lf 9298086856935755857978) (lf 7583703081) (lf 7583703081)) (node (lf 14966972619) (lf 10805493870) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410180837560) (lf 801722100888158228) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 87421443301523) (lf 8043708243428550230044) (lf 87421443301523) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 9298276023513268551766) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003799) (lf 7748542312855034740744) (lf 65426781003799) (lf 65426781003799)) (node (lf 3178765) (lf 909809593067290646) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736280076) (lf 7896107275837910876200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 141303082745870) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 81371242594318) (lf 16980353243) (lf 16980353243)) (node (lf 3342661) (lf 7453286331179692605466) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110511187435657) (lf 7379454313390888255504) (lf 111058593857574) (lf 110511187435657)) (node (lf 102266259734699) (lf 8855401021365870575662) (lf 102266259734699) (lf 102266259734699)) (node (lf 1663051) (lf 1157540564364312618) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 1062960569982205966) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936845490254913672) (lf 7822347312344609701912) (lf 8707809066472044118084) (lf 936845490254913672)) (node (lf 168229171789875) (lf 9371873840927309676616) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948557) (lf 765686706262360072) (lf 16174948557) (lf 16174948557)) (node (lf 139654890217690) (lf 9224137730163476873236) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 13745439023113) (lf 7895963155152276619294) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639513) (lf 1157502079175065608) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 76968364195852) (lf 8120901705) (lf 8120901705)) (node (lf 3424537) (lf 801723204023762966) (lf 3424537) (lf 3424537))) (node (node (lf 34636696838159) (lf 8855419032465845207080) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325087) (lf 1157515274254319638) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 82471291109390) (lf 17114587355) (lf 17114587355)) (node (lf 3342675) (lf 84670315085850) (lf 3342675) (lf 3342675)))) (node (node (node (lf 24740957921293) (lf 9371765723749927010320) (lf 8707664936990316838954) (lf 24740957921293)) (node (lf 130303739125925) (lf 9371909858729212428340) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710733) (lf 1157562555134066738) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007157) (lf 1099008059235991566) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 7822176177757792567324) (lf 9224434997425697816650) (lf 46732801155093)) (node (lf 64324987297813) (lf 8855392030659290234956) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 666607519023661064) (lf 1744981) (lf 1744981)) (node (lf 139105067180221) (lf 8707809040083765051412) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269787) (lf 9371765731446508404766) (lf 1269787) (lf 1269787)) (node (lf 67623924949019) (lf 1157507577001721868) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909905947) (lf 675616917301673996) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309861) (lf 9224281846451064619030) (lf 3309861) (lf 3309861))) (node (node (lf 270361) (lf 7527109346167288709164) (lf 270361) (lf 270361)) (node (lf 1564857) (lf 1157522971104264218) (lf 1564857) (lf 1564857)) (node (lf 1827025) (lf 882795691481792526) (lf 1827025) (lf 1827025)) (node (lf 3285391) (lf 7453286336677250744356) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 10000343173) (lf 3219847) (lf 909820588183601190) (lf 10000343173)) (node (lf 30239724216359) (lf 9372080991117006307372) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 1157562554194542628) (lf 117111747322053) (lf 117111747322053)) (node (lf 893003) (lf 882798990016725006) (lf 893003) (lf 893003))) (node (node (lf 112711552835717) (lf 9372080975723843518480) (lf 93466408058922) (lf 112711552835717)) (node (lf 104465417232554) (lf 9150548930943806783542) (lf 104465417232554) (lf 104465417232554)) (node (lf 130305886822541) (lf 1157562557281550418) (lf 130305886822541) (lf 130305886822541)) (node (lf 1684415537923153974) (lf 9224047658170929299476) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 117110136283269) (lf 8855256896282189807644) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 9371909876321398472788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 9224137723566407106568) (lf 134704738771093) (lf 134704738771093)) (node (lf 2105585) (lf 738672804811276310) (lf 2105585) (lf 2105585))) (node (node (lf 120409073868947) (lf 7895990182247599030312) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150619963546) (lf 141297579147278) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 1125976880844750860) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522871) (lf 801725399423041562) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 6198808649475800924176) (lf 945863679390810150) (lf 1122313)) (node (lf 96768365985928) (lf 8855337970971087274030) (lf 96768365985928) (lf 96768365985928)) (node (lf 57729259970569) (lf 129751030005798) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 97864454127630) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898509) (lf 9371720692151699734552) (lf 945853785665323058) (lf 44531361898509)) (node (lf 11879702673) (lf 8043744288718243676218) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 1157562559563251828) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979483) (lf 81370840088596) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118208171548823) (lf 8855392004271011168284) (lf 118208171548823) (lf 118208171548823)) (node (lf 855785096552530070) (lf 9298239996915272777818) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14564384919) (lf 8707809033486695284744) (lf 14564384919) (lf 14564384919)) (node (lf 3375377) (lf 82470754369558) (lf 3375377) (lf 3375377))) (node (node (lf 121508719730837) (lf 9371864816135868874792) (lf 121508719730837) (lf 121508719730837)) (node (lf 12684992669) (lf 17247944718) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 693636807732150286) (lf 14832803997) (lf 14832803997)) (node (lf 3457353) (lf 8707745992987516633114) (lf 3457353) (lf 3457353)))) (node (node (node (lf 900803498022609028) (lf 9297915697060171284496) (lf 115456103563302) (lf 900803498022609028)) (node (lf 1417261) (lf 9371927869829187059758) (lf 1417261) (lf 1417261)) (node (lf 113813212455051) (lf 1157559256062263338) (lf 113813212455051) (lf 113813212455051)) (node (lf 8523735087) (lf 1126010965704917006) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 9298113859841822457880) (lf 1126007667170279492) (lf 12013707411)) (node (lf 102816485367955) (lf 8855401035659521736776) (lf 102816485367955) (lf 102816485367955)) (node (lf 16174948497) (lf 945830694041534472) (lf 16174948497) (lf 16174948497)) (node (lf 139654822838458) (lf 801722104512135188) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 84628054252200188107194376) (lf 9371720695450234617886) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622839) (lf 1157509775756574728) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 909804095508955148) (lf 14564384969) (lf 14564384969)) (node (lf 3162395) (lf 9224173760060007530518) (lf 3162395) (lf 3162395))) (node (node (lf 86440483642843358226989070) (lf 9372026945722454507560) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 17114325175) (lf 141297311350806) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 801725399422943246) (lf 14967038111) (lf 14967038111)) (node (lf 3424599) (lf 882795691481808932) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1206988891270283277) (lf 7822320286348798918672) (lf 8707746001783609655338) (lf 1206988891270283277)) (node (lf 130304007577741) (lf 9372080995515052818484) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 1157559257807093828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727329169461) (lf 7919747086) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1243039680132513813) (lf 6862963500321660567580) (lf 1126010965705277514) (lf 1243039680132513813)) (node (lf 101716973740181) (lf 9372062994310682837068) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 7453160220494521352200) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445872513900345000124) (lf 1098959680724336660) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 50031738740763) (lf 8855337962174994251806) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648939) (lf 141296639721484) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626072694811) (lf 765688905285812236) (lf 67626072694811) (lf 67626072694811)) (node (lf 3309863) (lf 945838393039405078) (lf 3309863) (lf 3309863))) (node (node (lf 1319065) (lf 9371783753541599313964) (lf 1319065) (lf 1319065)) (node (lf 1548473) (lf 141297579786266) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 90167335747598) (lf 2105565) (lf 2105565)) (node (lf 3482023) (lf 9002893903664964468772) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 11074117765) (lf 3441021) (lf 93465870680102) (lf 11074117765)) (node (lf 26940786663461) (lf 9371765740242601426990) (lf 26940786663461) (lf 26940786663461)) (node (lf 116561924391109) (lf 141298653020198) (lf 116561924391109) (lf 116561924391109)) (node (lf 909355) (lf 1062942977795899406) (lf 909355) (lf 909355))) (node (node (lf 7527046280383705464964) (lf 7895909108658213191704) (lf 93466408108074) (lf 7527046280383705464964)) (node (lf 12752117930) (lf 9298140897932261146678) (lf 12752117930) (lf 12752117930)) (node (lf 8707800064226900869260) (lf 17247944808) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528306077785) (lf 7453178241490100633620) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7822230218758660702340) (lf 7600959364060951412764) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 9372026969911710318676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 801715507442368520) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3318163) (lf 738672809240461334) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263826) (lf 7379517376979811090472) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8389107771) (lf 141298653020174) (lf 8389107771) (lf 8389107771)) (node (lf 8389369947) (lf 81366410756110) (lf 8389369947) (lf 8389369947)) (node (lf 3375425) (lf 1062934181702844442) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852274697) (lf 9371648630159615164432) (lf 1098986069003108390) (lf 40133852274697)) (node (lf 1400875) (lf 7896134300734210031662) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 141303619682342) (lf 14027399365) (lf 14027399365)) (node (lf 138554573168844) (lf 107759119400974) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 44531361882121) (lf 9371765728147973521432) (lf 1062947375977168946) (lf 44531361882121)) (node (lf 16174686381) (lf 9298140900131284402234) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 630578721601978376) (lf 7583965257) (lf 7583965257)) (node (lf 68727731871803) (lf 81371779612692) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 118209782145171) (lf 9298122869240100470812) (lf 118209782145171) (lf 118209782145171)) (node (lf 104465954168982) (lf 9298276037806919712880) (lf 104465954168982) (lf 104465954168982)) (node (lf 14967038103) (lf 1062924286232985608) (lf 14967038103) (lf 14967038103)) (node (lf 3490065) (lf 7231889371298733047830) (lf 3490065) (lf 3490065))) (node (node (lf 8117414157133615939724) (lf 9298086847040151207976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341791) (lf 88520618459156) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 801723200399654926) (lf 6376087639) (lf 6376087639)) (node (lf 3391821) (lf 909811795043631130) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10403029131) (lf 7379481334988652527632) (lf 7382827046) (lf 10403029131)) (node (lf 59926403915789) (lf 9298276001523035996206) (lf 59926403915789) (lf 59926403915789)) (node (lf 113263389532298) (lf 1157536166854606898) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129722695761) (lf 1098993765584617486) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161207443) (lf 9298239960631389061144) (lf 107760059269188) (lf 14161207443)) (node (lf 100067639189650) (lf 8855419050058031251528) (lf 100067639189650) (lf 100067639189650)) (node (lf 185823505596499) (lf 1098953083653832712) (lf 185823505596499) (lf 185823505596499)) (node (lf 114852675792889672658419772) (lf 9224173758960495902740) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101715094462601) (lf 8043564129339985739806) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416524441) (lf 1157540562082611208) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 76973196034060) (lf 16711885013) (lf 16711885013)) (node (lf 3391773) (lf 882787997719232534) (lf 3391773) (lf 3391773))) (node (node (lf 122606218076311) (lf 7527055302971760164908) (lf 122606218076311) (lf 122606218076311)) (node (lf 516153) (lf 1157559254720086038) (lf 516153) (lf 516153)) (node (lf 778329) (lf 84669374873614) (lf 778329) (lf 778329)) (node (lf 3375457) (lf 1062939679260983332) (lf 3375457) (lf 3375457)))) (node (node (node (lf 95117487743115) (lf 9371864802941729341456) (lf 7748542331546732412970) (lf 95117487743115)) (node (lf 6936768500368374268044) (lf 8043681236124437119030) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323595) (lf 1157554860163170378) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104933028021) (lf 5682272796012252938260) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626131) (lf 7600842270470639566876) (lf 1098993765584846930) (lf 99516339626131)) (node (lf 134702859460787) (lf 9150548944137946316878) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327135043605) (lf 738665113061720072) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827243729007) (lf 1125981278891261972) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 87421711769747) (lf 8855364983772758523934) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001394393243) (lf 1157532865769537548) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439179) (lf 76973196230668) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391789) (lf 82471291830294) (lf 3391789) (lf 3391789))) (node (node (lf 160531650773029) (lf 9371864818334892130348) (lf 160531650773029) (lf 160531650773029)) (node (lf 1515681) (lf 84670314455066) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 93461307244558) (lf 2105553) (lf 2105553)) (node (lf 3309941) (lf 909817292064899108) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 13221798021) (lf 3359103) (lf 882803388063301670) (lf 13221798021)) (node (lf 57727112241161) (lf 8043618181331607306286) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430101705) (lf 111061479538726) (lf 14430101705) (lf 14430101705)) (node (lf 1941613) (lf 1125993373518610446) (lf 1941613) (lf 1941613))) (node (node (lf 25840603766799) (lf 7600770210677578252312) (lf 7748542335944778924082) (lf 25840603766799)) (node (lf 3288703017) (lf 9372062982216054931510) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 1157559260491448428) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445145505848) (lf 7231862348601457147924) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 30238650343447) (lf 9298059818845317169180) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 9371927891819419615318) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 7453367386077380771848) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3482023) (lf 9224110709665224228886) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 9371765736944066543656) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 141300800765966) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 909808493555515406) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1125984577425555482) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325701) (lf 8043492064049366286352) (lf 111057654333478) (lf 92919001325701)) (node (lf 96218878664843) (lf 9298086850338686091310) (lf 96218878664843) (lf 96218878664843)) (node (lf 14564270217) (lf 1157532867782803498) (lf 14564270217) (lf 14564270217)) (node (lf 1135039063399170220) (lf 107760058925070) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907429036952849055752) (lf 8855337958876459368472) (lf 7748542345840383574084) (lf 82209907429036952849055752)) (node (lf 8855234388183685070992) (lf 9372080998813587701818) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448521) (lf 675614712372772872) (lf 14027448521) (lf 14027448521)) (node (lf 8255135803) (lf 7748398204264028389396) (lf 8255135803) (lf 8255135803))) (node (node (lf 963870386017198226) (lf 9372026939125384740892) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8120639543) (lf 17247830049) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 9224470989938833129480) (lf 5973401673) (lf 5973401673)) (node (lf 3277077) (lf 765694407944257558) (lf 3277077) (lf 3277077))) (node (node (lf 34636696870935) (lf 8855401018067335692328) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341871) (lf 1157554856539291668) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 82470351585294) (lf 6376054815) (lf 6376054815)) (node (lf 3195219) (lf 1098962979259219994) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13624369291) (lf 8043564121643404345360) (lf 7919747110) (lf 13624369291)) (node (lf 97318390292645) (lf 9150404814656219037748) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 97867340300338) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057660081) (lf 7382827022) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 6715326497336932417564) (lf 111058057232458) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 9372062992111659581512) (lf 31339638579221) (lf 31339638579221)) (node (lf 119861130461395) (lf 666607514191822856) (lf 119861130461395) (lf 119861130461395)) (node (lf 139105067245805) (lf 9224254823753788719124) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 119309428007049) (lf 7379517371482252951582) (lf 119309428007049) (lf 119309428007049)) (node (lf 33539064487963) (lf 1157559253780561928) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711884953) (lf 666609713215078412) (lf 16711884953) (lf 16711884953)) (node (lf 3408159) (lf 8707773012386257649686) (lf 3408159) (lf 3408159))) (node (node (lf 999903581619609754) (lf 9150368781461153497132) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1056825) (lf 1157562553255018518) (lf 1056825) (lf 1056825)) (node (lf 663585) (lf 1125984577425457166) (lf 663585) (lf 663585)) (node (lf 3514795) (lf 1125990074983694372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112711552835723) (lf 8855391997673941401616) (lf 9002920928561263624234) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 7896125297933001785398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 111059332415562) (lf 112713566560397) (lf 112713566560397)) (node (lf 138555110105268) (lf 6567716511551922028564) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 99516339658901) (lf 9371729701549977747484) (lf 137447141654632) (lf 99516339658901)) (node (lf 101716973625493) (lf 9371927887421373104206) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771155) (lf 909801896485896200) (lf 134704738771155) (lf 134704738771155)) (node (lf 2105473) (lf 6567734527049943171094) (lf 2105473) (lf 2105473))) (node (node (lf 102814874558603) (lf 8043744273325080887326) (lf 102814874558603) (lf 102814874558603)) (node (lf 138001528610971) (lf 1157554856002420748) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003676356819) (lf 7453286323483111211020) (lf 138003676356819) (lf 138003676356819)) (node (lf 3195187) (lf 6567779565245240213530) (lf 3195187) (lf 3195187))) (node (node (lf 95119098552453) (lf 7896161321232462676012) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105505) (lf 141298250334244) (lf 2105505) (lf 2105505)) (node (lf 66528037642281) (lf 115454224154638) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309943) (lf 945846089083928612) (lf 3309943) (lf 3309943)))))) (node (node (node (node (node (lf 1204363) (lf 3506553) (lf 1125990074984284196) (lf 1204363)) (node (lf 94569275629700) (lf 9371927868729675431980) (lf 94569275629700) (lf 94569275629700)) (node (lf 178125984563269) (lf 141298250924068) (lf 178125984563269) (lf 178125984563269)) (node (lf 1621361843598065704) (lf 7919157262) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 112711552868493) (lf 9298239956233342550032) (lf 9002956957358282653738) (lf 112711552868493)) (node (lf 61026049810447) (lf 9371873831031705026614) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724033677) (lf 141301337931858) (lf 114912724033677) (lf 114912724033677)) (node (lf 69827109511223) (lf 675621315348185108) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 99516339626117) (lf 9150395794262824747036) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859460757) (lf 9372081009808703979598) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470319253) (lf 1125974681820905480) (lf 134704470319253) (lf 134704470319253)) (node (lf 2105599) (lf 693636813369327638) (lf 2105599) (lf 2105599))) (node (node (lf 102815008776331) (lf 9372080983420424912926) (lf 102815008776331) (lf 102815008776331)) (node (lf 7010609527555859234970) (lf 141297176444942) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855771) (lf 1062926485256241164) (lf 138003407855771) (lf 138003407855771)) (node (lf 3391797) (lf 9002749782979330211866) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188431) (lf 7895891089861657165840) (lf 1098976173398310950) (lf 188431)) (node (lf 101716168319113) (lf 7600959373956556062766) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 17247830054) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 1062947375842476046) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 6862945483724127797272) (lf 909824989183164466) (lf 1187857)) (node (lf 7583703057) (lf 9371873833230728282170) (lf 7583703057) (lf 7583703057)) (node (lf 122059751022794) (lf 17247944814) (lf 122059751022794) (lf 122059751022794)) (node (lf 140754200232120) (lf 882786895388786708) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 100615582834835) (lf 8855364982673246896156) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407757334) (lf 9372062999808240975958) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65427317907479) (lf 909801898902110216) (lf 65427317907479) (lf 65427317907479)) (node (lf 3244301) (lf 945838390623125526) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736230924) (lf 8855337967672552390696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058221) (lf 10805428238) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 1098959680723648526) (lf 14832853149) (lf 14832853149)) (node (lf 3375433) (lf 7748434236359582302234) (lf 3375433) (lf 3375433)))) (node (node (node (lf 110512261177481) (lf 7600815242275805528080) (lf 1126010965704917030) (lf 110512261177481)) (node (lf 95669055742090) (lf 9150548926545760272430) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107537483) (lf 141298653528106) (lf 6107537483) (lf 6107537483)) (node (lf 69826572574767) (lf 111058056986638) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674638256168252833928) (lf 8855364980474223640600) (lf 945863681269973060) (lf 7674638256168252833928)) (node (lf 168229171806259) (lf 7896161336625625464904) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432081) (lf 801715503818194952) (lf 14027432081) (lf 14027432081)) (node (lf 139654890217658) (lf 7231925398996240449556) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 48929945346069) (lf 9150341752166807830558) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639157) (lf 88519812956168) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 765688905285615628) (lf 5973286937) (lf 5973286937)) (node (lf 3473689) (lf 8707664925995200561174) (lf 3473689) (lf 3473689))) (node (node (lf 52228882882575) (lf 9150566937645734903848) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325179) (lf 88520752676886) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 1125982378402168846) (lf 14967070879) (lf 14967070879)) (node (lf 3391829) (lf 1125984577426145306) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42333143965709) (lf 7600896307069098344464) (lf 801734199542693930) (lf 42333143965709)) (node (lf 130304812884139) (lf 9150666023434607001652) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535388872717) (lf 141300398358596) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727597867093) (lf 129750291808270) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801187861) (lf 7895963154052764991516) (lf 1098989367538335818) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 9371900864724097204300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610195) (lf 9002677715489687502856) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664527069) (lf 945837292990906388) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 32437673631771) (lf 9371783745845017919518) (lf 32437673631771) (lf 32437673631771)) (node (lf 67623924883483) (lf 1157509776025010188) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626341195803) (lf 693631310979350540) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326245) (lf 945838392099880982) (lf 3326245) (lf 3326245))) (node (node (lf 270353) (lf 7600896322462261133356) (lf 270353) (lf 270353)) (node (lf 1564849) (lf 1157532866709061658) (lf 1564849) (lf 1564849)) (node (lf 2105567) (lf 909817289648668686) (lf 2105567) (lf 2105567)) (node (lf 3408241) (lf 801730901007810596) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 11074084997) (lf 3375485) (lf 945849385739436070) (lf 11074084997)) (node (lf 3691323431) (lf 6863008546213539004462) (lf 3691323431) (lf 3691323431)) (node (lf 112713432342661) (lf 93461307244577) (lf 112713432342661) (lf 112713432342661)) (node (lf 892971) (lf 909820588183601166) (lf 892971) (lf 892971))) (node (node (lf 112711552966797) (lf 5829873772398985314328) (lf 1062942977930657834) (lf 112711552966797)) (node (lf 11812593834) (lf 9371909859828724056118) (lf 11812593834) (lf 11812593834)) (node (lf 130306960629901) (lf 141303082745960) (lf 130306960629901) (lf 130306960629901)) (node (lf 1684412239320891446) (lf 693635709025861652) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 6641530511650192507012) (lf 9371765730346996776988) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 9150566961834990714964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 7231925392399170682888) (lf 134705007206597) (lf 134705007206597)) (node (lf 3187075) (lf 6567779563046216957974) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868939) (lf 8855220874082240544808) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224218816401005428890) (lf 10804838414) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675162) (lf 675621309442588686) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359035) (lf 882790193923670042) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1677860873) (lf 7379400270195359711248) (lf 107759119400998) (lf 1677860873)) (node (lf 101166412497032) (lf 9150485876150976970798) (lf 101166412497032) (lf 101166412497032)) (node (lf 12101532535098593321028) (lf 141303082745894) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 68726792233005) (lf 1125997771565187086) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175854089) (lf 7379517368183718068248) (lf 9002956961756329164850) (lf 26939175854089)) (node (lf 16174686383) (lf 9298122885732774887482) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 141304022384758) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979451) (lf 1062930883167961108) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118209782161559) (lf 9150539909450900865052) (lf 118209782161559) (lf 118209782161559)) (node (lf 104465954169010) (lf 9372026973210245202010) (lf 104465954169010) (lf 104465954169010)) (node (lf 14967038163) (lf 945830695921139720) (lf 14967038163) (lf 14967038163)) (node (lf 3408145) (lf 1098960780235423766) (lf 3408145) (lf 3408145))) (node (node (lf 6936696433977169445004) (lf 7896134297435675148328) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091053) (lf 141304022384654) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 738672804676943886) (lf 16980353229) (lf 16980353229)) (node (lf 3490121) (lf 7748542322750639390746) (lf 3490121) (lf 3490121)))) (node (node (node (lf 900812294115631236) (lf 9371702673355143708688) (lf 1098993765584617510) (lf 900812294115631236)) (node (lf 24741897609229) (lf 9150666020136072118318) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221707) (lf 141298653642794) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449731119) (lf 115455700910094) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 8855401009271242670104) (lf 1062957271581818948) (lf 14161191059)) (node (lf 102816619585683) (lf 9150548940839411433544) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728595) (lf 74773770125320) (lf 1728595) (lf 1728595)) (node (lf 2072701) (lf 8707664924895688933396) (lf 2072701) (lf 2072701))) (node (node (lf 84122774184073) (lf 7379481342685233922078) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622761) (lf 88519813152776) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 945832893064790028) (lf 16711885015) (lf 16711885015)) (node (lf 3244315) (lf 7453367393773962166294) (lf 3244315) (lf 3244315))) (node (node (lf 86441664234464075638292494) (lf 9372062974519473537064) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819226783) (lf 1157554856673509398) (lf 12819226783) (lf 12819226783)) (node (lf 17114587343) (lf 882790193923571726) (lf 17114587343) (lf 17114587343)) (node (lf 3359067) (lf 909817289648685092) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1207006483456327693) (lf 7896107262643771342864) (lf 882798992835510314) (lf 1207006483456327693)) (node (lf 130304812884133) (lf 8043618185729653817398) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 141300398473284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1675407239156768820) (lf 137447141654542) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 86321931657363) (lf 7895981168451274506268) (lf 115456103743570) (lf 86321931657363)) (node (lf 134702591025331) (lf 9372081008709192351820) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158293) (lf 6567734519353361776648) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445872513899808129212) (lf 1062930883302752276) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1270064574955225115) (lf 9371864810638310735902) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 138001394393267) (lf 1157518572118163468) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072629275) (lf 801717702841647116) (lf 67626072629275) (lf 67626072629275)) (node (lf 3424553) (lf 82470754910230) (lf 3424553) (lf 3424553))) (node (node (lf 1319057) (lf 9371846803936382615596) (lf 1319057) (lf 1319057)) (node (lf 1548465) (lf 1157554856941944858) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 1098968476816801806) (lf 1810593) (lf 1810593)) (node (lf 3506545) (lf 9224254832549881741348) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 13221601413) (lf 3473789) (lf 1098971775351734310) (lf 13221601413)) (node (lf 31338833174565) (lf 7527109347266800336942) (lf 31338833174565) (lf 31338833174565)) (node (lf 112163609419908) (lf 141299189956646) (lf 112163609419908) (lf 112163609419908)) (node (lf 1007691) (lf 93465870680078) (lf 1007691) (lf 1007691))) (node (node (lf 7527046286980976582794) (lf 9371648634557661675544) (lf 1125993373519167530) (lf 7527046286980976582794)) (node (lf 1450033) (lf 9371927874227233570870) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 141304022384744) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528306077753) (lf 693635713857699860) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7822230220957683957892) (lf 7822320292945868685340) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 9372062998708729348180) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 8707664918298619166728) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3350935) (lf 8707601875600417259542) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539944263818) (lf 7896026211044618059816) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8389107765) (lf 141299189956622) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 765693303332175886) (lf 8389369941) (lf 8389369941)) (node (lf 3408193) (lf 84669777625114) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926016521) (lf 7379409277394614468624) (lf 107760058925094) (lf 40134926016521)) (node (lf 32438747504683) (lf 8043708253324154880046) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564270277) (lf 17247944742) (lf 14564270277) (lf 14564270277)) (node (lf 138554573168812) (lf 1062957271447273486) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 44533509398537) (lf 7600959361861928157208) (lf 1098976173398802482) (lf 44533509398537)) (node (lf 11879653521) (lf 9371927876426256826426) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 8707493781512778776584) (lf 5436416017) (lf 5436416017)) (node (lf 8523833435) (lf 1125981278890672148) (lf 8523833435) (lf 8523833435))) (node (node (lf 118209782210711) (lf 9371909845535072895004) (lf 118209782210711) (lf 118209782210711)) (node (lf 104465887019158) (lf 9372063014101892137072) (lf 104465887019158) (lf 104465887019158)) (node (lf 999917878962176150) (lf 9003074032256896827400) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3522833) (lf 7453250300183650320406) (lf 3522833) (lf 3522833))) (node (node (lf 8117414157133615890572) (lf 9371873823335123632168) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228309039) (lf 141297176592404) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 882787994900283406) (lf 6376087583) (lf 6376087583)) (node (lf 3457357) (lf 8707809043382299934746) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11476770955) (lf 7527055287578597376016) (lf 129749754937382) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 9372062977818008420398) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119860459298954) (lf 1157540564901183538) (lf 119860459298954) (lf 119860459298954)) (node (lf 111225898279995991998988336) (lf 115456640434190) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12013756563) (lf 9372026936926361485336) (lf 1126007667170394180) (lf 12013756563)) (node (lf 102266662445202) (lf 9150566955237920948296) (lf 102266662445202) (lf 102266662445202)) (node (lf 120410953392339) (lf 74774709649416) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792889672658288700) (lf 7748515297854340235284) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 119307280507017) (lf 8855220868584682405918) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622825) (lf 141296371826696) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 1098955282677088268) (lf 14564368537) (lf 14564368537)) (node (lf 3440925) (lf 9224254824853300346902) (lf 3440925) (lf 3440925))) (node (node (lf 855771900802187414) (lf 7600842279266732589100) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 516145) (lf 82471291199510) (lf 516145) (lf 516145)) (node (lf 761945) (lf 1062934181702746126) (lf 761945) (lf 761945)) (node (lf 3408225) (lf 90167335764004) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112709673787531) (lf 7896134284241535614992) (lf 909820590197129258) (lf 112709673787531)) (node (lf 8707709976289488486564) (lf 8855337975369133785142) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 141300801060938) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905641074869) (lf 6051207677487115059220) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117108525670547) (lf 7822203199355556839452) (lf 115456640663634) (lf 117108525670547)) (node (lf 99517816152213) (lf 9371909873022863589454) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 765686706262556680) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 115457138711704186097745982) (lf 6051225692985136201750) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 87421711769739) (lf 9371873817837565493278) (lf 87421711769739) (lf 87421711769739)) (node (lf 105015911276715) (lf 1157536164304470028) (lf 105015911276715) (lf 105015911276715)) (node (lf 138003542139091) (lf 76973733101580) (lf 138003542139091) (lf 138003542139091)) (node (lf 3457325) (lf 1125982378402889750) (lf 3457325) (lf 3457325))) (node (node (lf 160532187643941) (lf 8043708252224643252268) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105529) (lf 84671053348890) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 97859890626574) (lf 1712289) (lf 1712289)) (node (lf 3342709) (lf 9002920925262728740900) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 909824986230177830) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 8855274920576303972398) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695945) (lf 111059332055078) (lf 1695945) (lf 1695945)) (node (lf 8389533805) (lf 882803388063301646) (lf 8389533805) (lf 8389533805))) (node (node (lf 43432789811215) (lf 9297870665461944008728) (lf 909824988243640370) (lf 43432789811215)) (node (lf 3288702993) (lf 9372080996614564446262) (lf 3288702993) (lf 3288702993)) (node (lf 61029271330891) (lf 141303082827884) (lf 61029271330891) (lf 61029271330891)) (node (lf 113643749955257345633878072) (lf 7748371182666264117268) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47830836387863) (lf 9371846795140289593372) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633258023) (lf 9150666042126304673878) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834291348) (lf 882780300735184904) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3514795) (lf 765694402843951126) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 7379535391378320605224) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107381) (lf 141301337702414) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 945837291111350286) (lf 8389369885) (lf 8389369885)) (node (lf 3178821) (lf 7453250302382673575962) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110511187370117) (lf 9371657637358869921808) (lf 1062960569982205990) (lf 110511187370117)) (node (lf 102815948431499) (lf 9371873826633658515502) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455598217) (lf 909820588183601185) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523751535) (lf 1126007667169984526) (lf 8523751535) (lf 8523751535))) (node (node (lf 114908697043081) (lf 9298059816646293913624) (lf 8707773037675025088580) (lf 114908697043081)) (node (lf 1466419) (lf 9371864833728054919240) (lf 1466419) (lf 1466419)) (node (lf 16174948559) (lf 693629111150690312) (lf 16174948559) (lf 16174948559)) (node (lf 140204713140443) (lf 765693307895758868) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 963870386419859607) (lf 9372062967922403770396) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120639541) (lf 141303082745889) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 666609712007069708) (lf 8120901719) (lf 8120901719)) (node (lf 3293461) (lf 7231925400095752077334) (lf 3293461) (lf 3293461))) (node (node (lf 52228882915351) (lf 9150548923247225389096) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341855) (lf 141297177182228) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 1062931982679457806) (lf 6375989279) (lf 6375989279)) (node (lf 3227987) (lf 1062934181837635610) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13624500363) (lf 8855220860888101011472) (lf 137447141654566) (lf 13624500363)) (node (lf 130304007577771) (lf 9371765743541136310324) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132458688581) (lf 141299190448178) (lf 51132458688581) (lf 51132458688581)) (node (lf 140753663525072) (lf 134148204068878) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 1220629) (lf 9371657643955939688476) (lf 1126010965705162826) (lf 1220629)) (node (lf 29140480991253) (lf 9372081006510169096264) (lf 29140480991253) (lf 29140480991253)) (node (lf 117661972979858) (lf 6567707497755597504520) (lf 117661972979858) (lf 117661972979858)) (node (lf 139105067245789) (lf 909808495971876884) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7969822190145161576596) (lf 7600878300367170224158) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638576115739) (lf 141296371941384) (lf 34638576115739) (lf 34638576115739)) (node (lf 9150562459341049888920) (lf 675616912469835788) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3178789) (lf 909809595483504662) (lf 3178789) (lf 3178789))) (node (node (lf 999903581619609750) (lf 9297942734051098345516) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1056817) (lf 1157515274522755098) (lf 1056817) (lf 1056817)) (node (lf 106390194915959185433296928) (lf 90162503909390) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3539297) (lf 7453250307880231714852) (lf 3539297) (lf 3539297)))) (node (node (node (lf 86321394720901) (lf 9371900831738748370960) (lf 909820591136653354) (lf 86321394720901)) (node (lf 8707709976289488437388) (lf 8043699250522946633782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629963) (lf 141300801126474) (lf 130306960629963) (lf 130306960629963)) (node (lf 136355885252788) (lf 7231799298206673846292) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 117108525703317) (lf 6715425576528734748700) (lf 129750291824748) (lf 117108525703317)) (node (lf 134702591025317) (lf 9150666037728258162766) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330785989) (lf 945830694041731080) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056895) (lf 7231817313704694988822) (lf 1056895) (lf 1056895))) (node (node (lf 120407060603019) (lf 9371909846634584522782) (lf 120407060603019) (lf 120407060603019)) (node (lf 102816351084699) (lf 141296640311308) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003676356811) (lf 801717706868277260) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227955) (lf 7453223280784909303834) (lf 3227955) (lf 3227955))) (node (node (lf 99517145063557) (lf 9371900847131911159852) (lf 99517145063557) (lf 99517145063557)) (node (lf 9445588753034933305504) (lf 1157518573728776228) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 62129453998121) (lf 6979633166) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408249) (lf 9002956954059747770404) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 9799024772) (lf 3539321) (lf 801734195516096550) (lf 9799024772)) (node (lf 98967322140804) (lf 9372026947921477763116) (lf 98967322140804) (lf 98967322140804)) (node (lf 178126521434181) (lf 1157559255659610148) (lf 178126521434181) (lf 178126521434181)) (node (lf 909421) (lf 137447141064718) (lf 909421) (lf 909421))) (node (node (lf 95118293049477) (lf 9372026932528314974224) (lf 9224317886243199926314) (lf 95118293049477)) (node (lf 61026049777679) (lf 9371900852629469298742) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 1157559258746617938) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528440148023) (lf 9002686729286012026900) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 117108525670533) (lf 9371756723147742019612) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322458773) (lf 8855401042256591503444) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 7453250292487068925960) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105597) (lf 9002704744784033169430) (lf 2105597) (lf 2105597))) (node (node (lf 120407194820747) (lf 7379481348182792060968) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227824150620029098) (lf 88520752545806) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407790235) (lf 1062926485793112076) (lf 138003407790235) (lf 138003407790235)) (node (lf 3424565) (lf 9224110711864247484442) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319503) (lf 9297843639466133225488) (lf 1125997771565187110) (lf 319503)) (node (lf 828759099802157192) (lf 7822320302841473335342) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 57729796874309) (lf 129749620146209) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930637) (lf 97863917256718) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9346855575561) (lf 7895963151853741735960) (lf 9224281861844227407922) (lf 9346855575561)) (node (lf 11879702701) (lf 8855392020763685584954) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 141304022384750) (lf 5436465225) (lf 5436465225)) (node (lf 2056315) (lf 909808493555662868) (lf 2056315) (lf 2056315))) (node (node (lf 118207768879251) (lf 9371873816738053865500) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957911) (lf 9372081014206750490710) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856315822102) (lf 9224281838754483224584) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3293453) (lf 82470351716374) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 9298059825442386935848) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058205) (lf 17247879182) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 81371779465230) (lf 14832804045) (lf 14832804045)) (node (lf 3408201) (lf 801725403449671706) (lf 3408201) (lf 3408201)))) (node (node (node (lf 110512261243017) (lf 7895963147455695224848) (lf 115455700910118) (lf 110512261243017)) (node (lf 102266125508746) (lf 9371909855430677545006) (lf 102266125508746) (lf 102266125508746)) (node (lf 1486237360290627659) (lf 1157554858015686698) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129856700463) (lf 1098989367538040846) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10134659219) (lf 7896161310237346398232) (lf 945863681806843972) (lf 10134659219)) (node (lf 102816619602099) (lf 8855392028460266979400) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948553) (lf 882780298318823432) (lf 16174948553) (lf 16174948553)) (node (lf 1144052860663316666) (lf 7453286327881157722132) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 84628054252200188107210772) (lf 6420241643651337650206) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639145) (lf 1157506477221642248) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 801717702841450508) (lf 8120901657) (lf 8120901657)) (node (lf 3490073) (lf 801723204426416150) (lf 3490073) (lf 3490073))) (node (node (lf 52231030431767) (lf 9371927866530652176424) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819292335) (lf 141297310810134) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 738675003700232206) (lf 14967038159) (lf 14967038159)) (node (lf 3424597) (lf 765702099425345572) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42334217707533) (lf 9371783738148436525072) (lf 7453367404769078444074) (lf 42334217707533)) (node (lf 130303739125901) (lf 9298239976024551850036) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132458639373) (lf 1157554859760517188) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867061) (lf 1126029657402867726) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1243039678521868309) (lf 9297915703657241051164) (lf 111058594152522) (lf 1243039678521868309)) (node (lf 93091568025198314593222676) (lf 9371927886321861476428) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327672045651) (lf 5682272789415183171592) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664527037) (lf 945837293527777300) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 50029859676187) (lf 7600959365160463040542) (lf 50029859676187) (lf 50029859676187)) (node (lf 94905178124558541550600218) (lf 738678858970333196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626072694859) (lf 738667307253137420) (lf 67626072694859) (lf 67626072694859)) (node (lf 3162407) (lf 8707809041183276679190) (lf 3162407) (lf 3162407))) (node (node (lf 1319071) (lf 8043618180232095678508) (lf 1319071) (lf 1319071)) (node (lf 1564833) (lf 1157536165243994138) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 945846087204503566) (lf 1810649) (lf 1810649)) (node (lf 3441009) (lf 7748515306650433257508) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 13221568645) (lf 3391869) (lf 93465468026918) (lf 13221568645)) (node (lf 1324087980348211239) (lf 7896026214343152943150) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111478853765) (lf 93469293232166) (lf 117111478853765) (lf 117111478853765)) (node (lf 1007727) (lf 945849385739436046) (lf 1007727) (lf 1007727))) (node (node (lf 6346382602072256233604) (lf 6715317487938654404632) (lf 9224434979833511772202) (lf 6346382602072256233604)) (node (lf 104465417232554) (lf 8855419040162426601526) (lf 104465417232554) (lf 104465417232554)) (node (lf 8707854109071898132676) (lf 17247879272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1684415537855774774) (lf 6272586620770541846548) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7822122132367603810436) (lf 8043618171436002656284) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 9150666041026793046100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 7453286321284087955464) (lf 121510330671253) (lf 121510330671253)) (node (lf 3219847) (lf 7453223278585886048278) (lf 3219847) (lf 3219847))) (node (node (lf 6862900449933387776138) (lf 9150368779262130241576) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9224227823600260169882) (lf 17247289358) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 693635708220506126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522875) (lf 909811792090546202) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4899151881) (lf 7600761199080276983824) (lf 1062957271447273510) (lf 4899151881)) (node (lf 101166882300040) (lf 7600977388355065577518) (lf 101166882300040) (lf 101166882300040)) (node (lf 12101532535098593320968) (lf 10805428262) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 139104396091565) (lf 909834881834975246) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44531361898505) (lf 7600878297068635340824) (lf 97863917699122) (lf 44531361898505)) (node (lf 11879686313) (lf 9371909862027747311674) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 630578715562180616) (lf 7583965261) (lf 7583965261)) (node (lf 8389615707) (lf 81371242741780) (lf 8389615707) (lf 8389615707))) (node (node (lf 100615985488019) (lf 9371900838335818137628) (lf 100615985488019) (lf 100615985488019)) (node (lf 855785096552530070) (lf 9372063002007264231514) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122609976631447) (lf 9224317867551502254088) (lf 122609976631447) (lf 122609976631447)) (node (lf 3440913) (lf 82471291240470) (lf 3440913) (lf 3440913))) (node (node (lf 8117288054694580748428) (lf 8855364989270316662824) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091037) (lf 1157507577538592788) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 82465922400270) (lf 14832738461) (lf 14832738461)) (node (lf 3539273) (lf 8707773014585280905242) (lf 3539273) (lf 3539273)))) (node (node (node (lf 900812294652502148) (lf 6862963493724590800912) (lf 115456640434214) (lf 900812294652502148)) (node (lf 59926403964965) (lf 9298239972726016966702) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410416439435) (lf 1157562554597195818) (lf 120410416439435) (lf 120410416439435)) (node (lf 69826438094895) (lf 1062964968028782606) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10403111059) (lf 9298122867041077215256) (lf 9224434994127162933316) (lf 10403111059)) (node (lf 837769598330101906) (lf 9298122893429356281928) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 185823237144659) (lf 1062924286097997832) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727732084845) (lf 801722104914788372) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101715094462613) (lf 7600842271570151194654) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622745) (lf 1157518571849728008) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 76972793380876) (lf 14564384921) (lf 14564384921)) (node (lf 3293467) (lf 7748515298953851863062) (lf 3293467) (lf 3293467))) (node (node (lf 86441664369572614550798358) (lf 9372080988917983051816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325167) (lf 88520753266710) (lf 17114325167) (lf 17114325167)) (node (lf 14966972575) (lf 909811792090447886) (lf 14966972575) (lf 14966972575)) (node (lf 3391835) (lf 945846087204519972) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1207006484530167821) (lf 8855337954478412857360) (lf 9002893906963499352106) (lf 1207006484530167821)) (node (lf 130303739076749) (lf 9297996782744185028662) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 1157540566511796298) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1675405039931916340) (lf 134148338384910) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 99516071190675) (lf 9371720694350722990108) (lf 1062964968163213394) (lf 99516071190675)) (node (lf 103915996995749) (lf 8855392031758801862734) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972254741) (lf 693629116385280008) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445872510601273245884) (lf 9224434967738883866644) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1270064576834273307) (lf 7896134291938117009438) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 103916399583387) (lf 1157522970164740108) (lf 103916399583387) (lf 103916399583387)) (node (lf 104575551798932480008470554) (lf 882782497342275596) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3457321) (lf 1062931982814380054) (lf 3457321) (lf 3457321))) (node (node (lf 1351717) (lf 7600977387255553949740) (lf 1351717) (lf 1351717)) (node (lf 2105533) (lf 141297579835418) (lf 2105533) (lf 2105533)) (node (lf 1777873) (lf 90167872618510) (lf 1777873) (lf 1777873)) (node (lf 3178869) (lf 7748542328248197529636) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 11074183301) (lf 3506557) (lf 93466407551014) (lf 11074183301)) (node (lf 22542605918217) (lf 7600896323561772761134) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561655931012) (lf 141300398063654) (lf 116561655931012) (lf 116561655931012)) (node (lf 1007659) (lf 1098971775351734286) (lf 1007659) (lf 1007659))) (node (node (lf 7527046286980775231620) (lf 6198817661073102192664) (lf 7748515314347014651954) (lf 7527046286980775231620)) (node (lf 3288719377) (lf 9150666024534118629430) (lf 3288719377) (lf 3288719377)) (node (lf 8707854107422429315212) (lf 129753177505900) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 113643749955258445950943320) (lf 738671705299648532) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 7822230220957885309060) (lf 7896107269240841109532) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772796967) (lf 9372081013107238862932) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406036) (lf 9002812823478508863496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3416479) (lf 738672809643114518) (lf 3416479) (lf 3416479))) (node (node (lf 8043618171440365453450) (lf 8855256902879259574312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094009373) (lf 111055640731662) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 801722100888010766) (lf 6241820701) (lf 6241820701)) (node (lf 3473729) (lf 1098962979258679322) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134926082057) (lf 7526983229984559317008) (lf 1126007667169984550) (lf 40134926082057)) (node (lf 3154485291) (lf 8855364992568851546158) (lf 3154485291) (lf 3154485291)) (node (lf 13490495625) (lf 141304022384678) (lf 13490495625) (lf 13490495625)) (node (lf 131957301805228) (lf 107759522054158) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 82209907429036952849072140) (lf 7822320290746845429784) (lf 97864454619186) (lf 82209907429036952849072140)) (node (lf 16174686377) (lf 9372026955618059157562) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 630578722004631560) (lf 7583965201) (lf 7583965201)) (node (lf 8523833403) (lf 7231889370199221420052) (lf 8523833403) (lf 8523833403))) (node (node (lf 819742003801809042) (lf 9371927859933582409756) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3825655849) (lf 9372081028500401651824) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 1062924286769856520) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 7748398205363540017174) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 7896161319033439420456) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 1157522970701611028) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 909809593067159566) (lf 6376054863) (lf 6376054863)) (node (lf 3490125) (lf 945840591525789722) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13624254603) (lf 7600842263873569800208) (lf 1126029657402867750) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 9372080992216517935150) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119860593516682) (lf 141299190399026) (lf 119860593516682) (lf 119860593516682)) (node (lf 111225898279995991730552880) (lf 1126015363751493646) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161240211) (lf 9372062965723380514840) (lf 945866979804856394) (lf 14161240211)) (node (lf 102266796662930) (lf 9298239987019668127816) (lf 102266796662930) (lf 102266796662930)) (node (lf 118211795902611) (lf 1125974681820708872) (lf 118211795902611) (lf 118211795902611)) (node (lf 114852675792889672121417788) (lf 8707745989688981749780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101715094446217) (lf 9371729702649489375262) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622809) (lf 1157554855733985288) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 76973732904972) (lf 16711885001) (lf 16711885001)) (node (lf 3490077) (lf 7748542320551616135190) (lf 3490077) (lf 3490077))) (node (node (lf 999887088878043286) (lf 8043564137036567134252) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 499769) (lf 82472030093334) (lf 499769) (lf 499769)) (node (lf 761937) (lf 84669777526798) (lf 761937) (lf 761937)) (node (lf 3440993) (lf 1098968476816818212) (lf 3440993) (lf 3440993)))) (node (node (node (lf 95118293049483) (lf 8043708236831480463376) (lf 8707773023381373927466) (lf 95118293049483)) (node (lf 8707655931444491223180) (lf 9150485880549023481910) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849541) (lf 1157559258209747018) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104664330421) (lf 675621310516346900) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283283) (lf 7895990175650529263644) (lf 1126015363751723090) (lf 117110136283283)) (node (lf 134702322573477) (lf 8855419053356566134862) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400518164) (lf 801715503818391560) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153061709118423230) (lf 693636808537489430) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 102814874558611) (lf 8855392005370522796062) (lf 102814874558611) (lf 102814874558611)) (node (lf 138001528610995) (lf 1157540562351046668) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003542139083) (lf 1125976880844161036) (lf 138003542139083) (lf 138003542139083)) (node (lf 3506477) (lf 1125982378402955286) (lf 3506477) (lf 3506477))) (node (node (lf 160532187676709) (lf 8855364991469339918380) (lf 160532187676709) (lf 160532187676709)) (node (lf 1450145) (lf 141297579900954) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 107756703236110) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211639) (lf 909817292601770020) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 122889) (lf 5756068777307456864272) (lf 945853783786012710) (lf 122889)) (node (lf 57727649128457) (lf 9150422825756193669166) (lf 57727649128457) (lf 57727649128457)) (node (lf 1761481) (lf 141300800765990) (lf 1761481) (lf 1761481)) (node (lf 7584194605) (lf 909824986230177806) (lf 7584194605) (lf 7584194605))) (node (node (lf 43433863553039) (lf 9371657641756916432920) (lf 8707773027779420438578) (lf 43433863553039)) (node (lf 7583703085) (lf 9371864826031473524794) (lf 7583703085) (lf 7583703085)) (node (lf 61028197556239) (lf 1157562559026380908) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905641107641) (lf 9002749779680795328532) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 47832447000599) (lf 9371864809538799108124) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633258007) (lf 9298239994716249522262) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 882780301137838088) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 801723200399786006) (lf 3547567) (lf 3547567))) (node (node (lf 51129237069845) (lf 9371783751342576058408) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107373) (lf 17247830030) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 81370839941134) (lf 14832853205) (lf 14832853205)) (node (lf 3260741) (lf 765696606430642202) (lf 3260741) (lf 3260741)))) (node (node (node (lf 110512261111941) (lf 6420223621556246741008) (lf 111058056986662) (lf 110512261111941)) (node (lf 102816082649227) (lf 7896161322331974303790) (lf 102816082649227) (lf 102816082649227)) (node (lf 119310502109321) (lf 909820591874850858) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211023) (lf 945866977925742606) (lf 7584211023) (lf 7584211023))) (node (node (lf 936836693155217544) (lf 9371846792941266337816) (lf 909834884250943556) (lf 936836693155217544)) (node (lf 32439284441139) (lf 7822347338732888768584) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 738665108095483912) (lf 14027448465) (lf 14027448465)) (node (lf 139105067032763) (lf 9002776801278559600660) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 963870386419851410) (lf 9372080982320913285148) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3825541145) (lf 17247879201) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 675616911396028428) (lf 8120901717) (lf 8120901717)) (node (lf 3326229) (lf 7453286328980669349910) (lf 3326229) (lf 3326229))) (node (node (lf 34636696870927) (lf 9298122875837170237480) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325111) (lf 1157559254585868308) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 82470754238478) (lf 14967070935) (lf 14967070935)) (node (lf 3277139) (lf 9224434971037418749978) (lf 3277139) (lf 3277139)))) (node (node (node (lf 909820593553113227) (lf 9371729694952907980816) (lf 1126034055449444390) (lf 909820593553113227)) (node (lf 103915460059301) (lf 9371864822732938641460) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551710789) (lf 1157559256599134258) (lf 59928551710789) (lf 59928551710789)) (node (lf 140753663525040) (lf 137447141605390) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 29139004497941) (lf 7379454319987958022172) (lf 1062960570116702282) (lf 29139004497941)) (node (lf 64324987412517) (lf 8855365009061525962828) (lf 64324987412517) (lf 64324987412517)) (node (lf 119860996235410) (lf 7453151213295266594824) (lf 119860996235410) (lf 119860996235410)) (node (lf 139105067245757) (lf 9224281845351552991252) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7969822190145161576584) (lf 9150404802561591132190) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 32439015923739) (lf 141296639524876) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 6272568601973985820684) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 9002920917566147346454) (lf 3195173) (lf 3195173))) (node (node (lf 270367) (lf 9371729710346070769708) (lf 270367) (lf 270367)) (node (lf 96718788214909369626001440) (lf 141297579245594) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827037) (lf 765702099425329166) (lf 1827037) (lf 1827037)) (node (lf 3178857) (lf 8707628904894762926116) (lf 3178857) (lf 3178857)))) (node (node (node (lf 95117487743109) (lf 9298122862643030704144) (lf 9224281857446180896810) (lf 95117487743109)) (node (lf 1433647) (lf 9371864823832450269238) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 1157562556744679498) (lf 121509793849485) (lf 121509793849485)) (node (lf 138554908508340) (lf 7453160227091591118868) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 99516071190661) (lf 7379508363183486566428) (lf 1126029657402884204) (lf 99516071190661)) (node (lf 134702591025301) (lf 9298239990318203011150) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206611) (lf 1062924286098194440) (lf 134705007206611) (lf 134705007206611)) (node (lf 1056893) (lf 7453178242589612261398) (lf 1056893) (lf 1056893))) (node (node (lf 120409073885339) (lf 9371927861033094037534) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001260109995) (lf 1157559254048997388) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003676356763) (lf 909804097522712588) (lf 138003676356763) (lf 138003676356763)) (node (lf 3277107) (lf 738675008263716890) (lf 3277107) (lf 3277107))) (node (node (lf 99517413499013) (lf 9298122878036193493036) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 1157536165915082788) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 129749620146190) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424633) (lf 1062939679395774500) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p33350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4566224858aa2af20443c251558aae1a928a9c7bd0e9b1fe43a643d78a7e165c27b87c50f8e1c5c38c87fd0eaa1a741eb81a4a2a314fc27b4b69855e0e940fc8b6796d22d9c1fe4c0b855e0e940fc82729813302460583fca29f07ac0af85f107f945360d282e70eaa20043c3514b83f20e941855149874a0abc1fe5147881611025d9cbb3176a0ff28a2c5c50b15450e2d686eea283303c60983fc82bf07ac0af41d583ce0f0c0ea51058736441289fc81d0f19444e1bf8248a20b1bfc2ce83df034a1e54408875299531c0c32b83df0fd21fac3cb4c5390221f92621c0cb000d1f2640e87c8967f0c1c1044ab38e161c1c3828b050c8a2bfa35dc2832225060e2f585e507f60fa40c1858d01a6076235bc5eb0bca036406a858c8d6b17cc2f58007001e002424c46b187f20fbc00d801504f91abe2f983fb07f2021406046a98e0e1c1435486b10d6e1aec59846a98e0e1c143548ab50d5e2aea354c6b50d522aca3b3c75d0ecd1ec638587090f611c5638a87a2966714c409f4b15801a081254bc00f0829299600780069037005c00347df8e161c242fe85ff152d1ec62fe85ff16391df63fc87b0877b1c1c38283bd0d851cde3ce88090ef11c8e629856917c51c4e0fa87118e2a1d92345c45908110ef639187070e0a1b141de837f0d1632143098c428e1f1c2c383913c8deb005423d84188d171c1c38286c5077a0dfc2f585e50e46162c38587090be20fec1fc83ef0d1619e433d910f05f206c428a83ff0dea1c3c139863506fe4412387c70b0e0e0fe41f78057002a11ec3198275012d1bd637a8c488d17157c3458ca118921c3c26887b90e1a1e74306914119311c3e27486f58c1a450a345c68b0c26312a345c55f220a1c2c383863308b211e43098c3b0ca713a4320c4d10c7f102488887b88c03006400344d38e161c1c38743bd877a134a2dcc10b09cf03dc00344e590121cda269c02717290ef6391855f0d4e1c1c38286c506b20ef426984e482df06740b744e5804e2e72269c7090e0e134c26884e30cf2009c5d444d38e121c1c3e087130f020b14161831d05b219ec65443bd8bd617942c582bd07de0fa41c2855f0c7e2fbc59f835900ba1a2c37d864109a6299427184e509ce13a4276914318d22ef400c8417084a2c5416291390ef21df42dc870d0e221f7c3a68171077a1bd440d87210fa6177464786530c012c5618d913f17a1134e33584d309a21ee43e0870d0e261fbc3c08671058a1d2c170831b180a2ef45e88669802e44fa269c66905861e0438987c109a61a0c652464186b21a2c33182bd0e161c1c38283f507de19043358b3714ca13a4334914314d6187c1858a0b03f2273c533c5fb191d299626887c10e261e04162831d194919ae33386650c970b0c89b84d08c931f443e046418cc61c2c38487070e0a17c42f58b35167218748a183ff09d2144c58a463f8bd617942c58359057a0fa4345855f0e161c2438283f90c961e0438987c109a213a4324863f166a19041488a548c7f192430384e30cc61c2c383870507ea0fbc334866514d62cdc185830d0c7e005c582844914c9192630384e30cc61c2c38383f507de18f4324866b0cd219945338aff06160c34224801714cb18cc20c8c668cd7138c331870b0e121c1c1fa83ef16662bf4335844914ca18cc1858c67161f006c20c464b857a0fbc1f4838506b217ac2f2858b05861d2c32547bf8fc61efa325c2d90cc61c2c38487070e0a181c3258b0f0c7e19048a38a55167208e43358635228a2c528a3c2d90cc61c2c38387050be217ac3348667162e2c1452b85130a2e112411c80190c66451a587c70b0e121c1c3828b350cce2cda325c60705b2198c38587070be217ac31e864b161e19a43338b11149e144c28b8239003218d48a3c20918052c3e16c86630e161c243838a4d166608e43358635161e4516601912f04111a2e3458c848e1f098c31a468b857a1c2c38483f507d20cb4644831d058a1dec38787f719021a44345863d152d2a0e38587090e0a2a6c54b86431505450e3858707193244f463451418e161c1c319845908f231a42748408a27f031c003513d88f218ca89dc44d000d44e626982c5226f1f043e88780a22f08640fa4bff863a449a391c7070e0a1b142c0911706fe1c8c5ff861118a52ffe2c087070e0a1b1488b837f0e46181c5ff5135802e44b2899c0e3177d44c600b8114a25f17c42f5801700361472896c007047a0822895c01b040d44a60ce80eaa24f0c6c5ec51258a0219e2891c0cd000d448618e82c497ff0d6438587070c2231cc31a824b04c62ffc88d8c7705be1d2c88fc1f7223b1de43aec8090eb9446e384870707ea0fbc33d911906111d2e16f82c28e47445c1ac855f0e161c1c5f78c752236116488e8bbd0c16326431a824b04ce2df40ce816f00de1d2c4048722a23b31d438587070be617ac1fd83f507de033488c860b193218d41318267061606cc24880190a06045288dc70b0e0e18cc3058c98a2331c2438385050cf11dfe3f1877ea22f445c0138ba6a22f18443098c40a22b1a2452a510f8e121c1c17b867a93bb1c2c383910f13b9444e1438b92a22320243ce510f8e161c1c315862d149d27764ee862713b144360688006a2170674037510997de31d42b48c84a20f14c4270476990161da2882c6070c26311a881c2c70cf5) (ReplayFast.packedGroup 6 0x266c1a082a30bb60374603876d0d3a1ff43ff87170e32203c3f386590bae12dc36c8863073602148d2476d8eda07bc2ed80dd0e161c1c31986350e0a1c2454d85f10bd60fec1fa853d0a7e150c2a38a8d150e29e445984d70816058428e803d000e446c03d82d7047a46323b6cc070bb60374382870b15321c544cd82a30e122a6c1a080f90c361bec2f883fb07ea462434e85d90a8e196445987e702c21c64015876d0441301e2ed80dd0e161c1c31980f90e0a1c2454d8a9d0be217ac1fa83ef0cc619943338a8714ba1474189847909a61ede622861918e1176e382870915361c544cd8341099a1c2c38386330c6a03e454e86fb0be20fec1fa87b7150e301c8c4918f0d3a199c52e85db16aa460443180311166040c0b051818be60fec1fc91808bb71c143858a9905461c2454d834101f2186c37d802b04421db43b787190e361f9c3a286590bb612cc25b814b14f2218c02188b2a31f1c143848a9b0a7a150c546841f14f14626382870b15320a8c3848a9b06821c1c319863501f2186c37d85f307f60fe43ff88030e321c6c3f3876f0cb2088425b802b10c6460604280c48f6f199429f85950d3a13d43db87fc980f1c2c383863308b218d412580f90e0a1c2454d8a9d150e2ee42828503192231943338a1394261022201c40314271e8c38881f68e2b1c2c383863308b218d412580f90e12084438a86790cf6138c28082d903e307e40f847a18ec61d963e887a08e2b1c143848a9b0e160844383863308b218d412580f9153a0fd41f78a1314ba07e41898c910cca2a1c28181f1980231940f887650e2a1022509c7050e122a6c38380f9153a199c64840f98e0a1c2454d870b15321c1c2fd899b233e1c143858a990e122a6c2fd899b07f20fd411791a10e0a1c2454d8707153a1c2c54c85fb13360fd431a914b14ba199c62f80f90bf229e401f80471426134c619918122f2463c5384a138e0a1c2454d8707153a29743338c0705ba2efc066810d000e01dc5099188a34303e4382870b15321c2454d85f914f217ec4cd80d905ae0b4c385870707f20fd431a863303f208c401f8007047a01ec60540f98e0a1c2c54c8709153617e453c85fb1336186c3838a9d0df60fe41fa91a1234e0af431a863301f2102c54386650b2a468c11881ef03f229741ca833d05ca1b643c388011025468e382870915361c2c54c85f9086e29e207cc7050e162a643848a9b0bf229e42fd899b0e0e2a742f985f10bd60fd41f785130882468c543803f008e07e433283130196043c07c915a8e931c7c3a451a7a3421c143858a990e122a6c2fc8a790bf6266c30d8707153a1bec2f583fb07ea0fbc31a863322962974333839523460ffc245840b150e14fc2ca86d910261c643e384f701ba03948d2c1b51219468e382870915361c1c54e8a5d0cce321c3858a990bf229e42fd899b0be617c42f5851318d6110454384eb007e011c5df81170226023489751a18e0a1c2c54c8709153617ec4cd8707233f18d48cec7090e0e0fe41fa867b03f208a28cdc40b0cf146665e086911771465e183867aa32b05a48c9c6b317f146462ce81a4a31f32ac625836118bd4636383870b07f20fbc8c3c2730c69300e6238b7b049a300a8c2c70b0e0e18d2167c70507de17ac1fd81b5121a2dfc5df819d059e2fc2897c5eb07f60fbc8c24a1396fe1c142f583fb07de284c897890d230b06d406481b2a25f1c142f283fb07d244bc538918517e206740b28bbf12c6031c0ec51858e0a17c41fd83f507de035406780c9061a05745df8a5d01be22ca897d18717e206745df80cb230630ca509cb7f0e0a17cc2f583fb07f20fbc1678bf1036624345d4916f0182258c431816500c6026c53889e10472284a167c7050bd60fec1fa83ef231a2efc0da890d230a001c8978c070626462452e82dd18be0df4167512f8e0a17c41fd83f5225e0034543816101c222ca8c4cc4b16fe1c141fc83ef2312301a8c6c1630e0a1c2c54c8707153a2d0437d83f907de037407c890d0b3a0e6c0d087570e3a205c36c861b0c52278413e8279002e462e02c800681f31c140d3918d01f2462c459518da30a001a8c5c7050be60fec1fc83f50016005c5ad80c510c600c4113899aa31309cc12689e0a30f1c142f885eb07f60fd40bb80cf01ae0324486815d0a2e2efc45980e1150d460661991812306461406b8006a30b30cc38283f907d201646258ba905120a04509518387de0fa41de8388a3031c142f885eb07f60fd41f79181001a005c897801302c22efc0da8a871166038448651819866317c38283f907ea0fbc603830b14ba0b745df800b16b6089c10b899aa2ff0e0406a82d6a2fb1c1c38286c4a2f717cc2f88015001211028bcc7070e0a1b0c2c283bca2ef0b8c0fb51758e161c1c31951738e0a17342fb417d8b4a05f40d94185878606140ed51718e0214f42d985dca2bf457c0d2516f87d217940ed417b82f605dc003516d874e07a40798179036145ae3c282e6a2d3014c00341958aa2145a0c9c195000a064a4b3c5c122ca259a5b8cb7116e60ff28b3c40b0b4e12428b2c59f0b4210628b1c79507bd259e25d84350bed25364b3809f013a25324b3c967013628928b0c1f90461457e2ee875310221f528aec8110ee5456e0f485af011a06ca3dbc8110f891dde2cc862d04b211bc3bb87db0f6d)) (q (ReplayFast.packedGroup 6 0x3e43838a9d0be617ac64686290c4e278453f896309320184042808d10c624342ed8341067a266c0f88a5c92c71c143858a990e0e2a7407c8709153605dc53c85f9191a189c53f862913c2198c04585430be20fec1fa83ef0a22258c0308085011a01ec431890d0bb619ec1a08343133622cc0fc816102ba0c2406886b492c71c143858a990e122a6c0bb8a790bf22ee43838a9d01f232343138a7f0c5227842f985f10bd60fec1fc83f507de09f413c8b79092a06d402e890d033a2fac4b188b302c2057406786b492c707bc382870b15321c2454d817714f217e42a186fb0686037c34e8a5d100607e438d899b0ede0a8c01b822081171c143848a9b02ee1c1c54e8a870cca022c20b8003002a006454682ce81171c1c3828a9d0e122a6c54386650e162a640bb8a790bf203e42f985eb07ea0fbc8c78a7f091e126402b8061151a326c31489e1010a022c0468863121a258c1a0833d133629748a581f918860c4a8c7c6270802319a2ccc1f9062505de07c87050e162a643838a9d0b3229fc313817700561c2454d83f907ea32342fd822f133516660bb802b0be617c48a387050e162a643848a9b0b32266c2fd834102ee00ac07c8707153a1bec2f985f10bd60fec1fa8a870cca14fc2ca869d0ffa1c5c3e2918f0c5227848c08863006222cc0b0815f01ba031c27b83ff091e126402b808b000d463e3838705153a1c2454d8a870cca03e45468c9aa31b033c0034a8d8e121c1c33c4a8580ae001a2edc7070e0a2a741cd859d0e162a6425b82a503ca1c2454d86fb07f6176a4b1c7070e0a2a741cd859d0e162a6425b82a503ca1c2454d86fb07f6199429f85db8d3a1ff43ff87170e321d4c39787d7034602dc2ee8163038245bc4b1459982ee00ac24ec3f907ea08ba0bbc0f90e0a1c2454d870b15321c1c54e85f30be20fe41fa85db0bf6266c0bb8b57088208c4314862713c229fc0fc840b14ba1a043338b5a82ef1c143858a990e122a6c2ed85fb133603e43838a9d0df646948d48047008a00fc459886303c6151c25b817714fe1664313918d00c202ec396872f0e621ccc38b87190e361c743d987430fb21fb423681490bba195424e8a8508362a342928c9ca31b1c143858a990e0e2a7431380f90bd60fec1fc83ef16f60194033890d13c244bc0d9918b04f105de382870b15321c2454d85db0bf6266c0228863008e22cc01f91a9234a03e42f985eb02ee468c24c4a7180b6001a0bbc7050e162a6425b87091536151c0f180f90e0e2a7437d85eb07f60fbc03080bb0e5a1cbc39887170e321c6c3a98773101e1d0c3cb87d90296052406e81c7121a023403c81b113c2001c06b80d502ee18a41cc82572312316453883610da5071e08c87070e0a2a7437d85e507f60fa42ce839b0bba068c1ef81c702c607644b145db81f21c143848a9b0e162a643838a9d0be617c42f591ab0c52189c4f08a7f235e46b48c6848f0932015c0308085011a218c48681e5054a16741cd842d0e5a1c5c3a981a3034a03742ed85150a7a151c54688b309ae1ad48c751af8e0a1c2c54c8707153a189c53f862913c203e43848a9b0be20fec1fc83f507de0d041a1833d2352266c4598a5d03f205840af80ff04fa031c03d8006a35b1c143848a9b150e1c1c54e8665235a19e45ad51ad8e0a1c2454d8a870a7e1c1c54e86650df61a74401871b0ede1ffc38c872f0e162a648d5862714fe18a44f080f907f20fbc8d2842d04fa07bc64882210d0207e44cd442d80c2021443181e5085946ae07c8c8ca3530d041a1899b008e22ca8d2c2a3054a266c0228862a31f03e4382870b15321c1c54e85f30be217ac1fd83f502c22d5c08080f10c52189c00389e114fe01ec24c518d81f21c143858a990e0e2a742058a9594fe189c64645db82c603e4382870915361c2c54c8707153a1bec2f985f10bd60fec1f780dd0a3a06c4331890d0d3a301c0ce87ff0c52189c38c89e114fe1cbc24c808510c60a94216c4b7017503e6382870915361c2c38385f10bd618cc2ed80f90a7e150c2a38a8714f222cc20585130a2a040c33d40f98bb61c2c383863301f2186c382870915362a7437d85f10bd617948c680dd231e198c3328667150e2974289810302120ffc23c840b1166243453c81e30b3a0e6c21687170ea6203c0d086d702c6162c54a856b18df15b4637442d8e0a1c2c54c84b30f4e10b28c7d18d01ba03e430d87050e122a6c3858a990e0e2a7437d85f307f60fe48c7890d03c216741cd8c070db20f641a08343101e205c4cd88b30e2e1c743f287570cb2069425984b700c229e443180470189463e8c680dd0e161c1c319863501f2186c382870915362a6437d918f0d3a1ff43ff88050e2e1c6438e880f0fce1d1c8d288b303c6052c015918110c6469e15284b70cb146963838705153a1bec07e80fb150e29742ca91a1872a1b628c7c343067a22cc07d8a5ca31b176c38587070c6618d438285eb07f60fbc8c4918d121a02340da518d81f2186c382870915361c2c54c8707153a1bec2f883fb07ea16741cd86d9180e203c1ec834106861c5c4cd88b30fca058432c8047096629e28c4c7050e122a6c3838a9d0be217ac33186650a2e2a1a603c39b0b3a1a7436c876d8ffa1c56408880e8bb71c2c38386330c6a03e430d87050e122a6c54c8a9d0df617ac1fd83ef0e2a) (ReplayFast.packedGroup 6 0x2bb433381c2837f07f400987050e122bac3838aed0be217ac1fd83f507de06fc33186670cca297c57281f9229a04240d88517061a014c06c8006a29b17cc1fd83f9018602620dfc7050be60fec1fc81bf018621ca30ec1e1229906fe0fe801322ea1c143838aed0e162ba42f583fb07de02940df81f913e60264049862900a6326c18381b0837f1c2c3828ae9096e0a940f281fd00c207bc3848aeb0e0e2bb437d85f107f60fd452f8395067a070c460816101ba0b9c3c287870e2e1c6439687950eaa02dc1ef81bf2322247a0dfc7090e0e1c141fd81a701fa45bc340896d037e2fc20e1c7090e0a2bac19e870715da0e540fe801303de17ac1fd83f507de0fa40e180dd01be247c0d880530c3a1c5c3c282e5057a05ec0038a9f019e0afc197808a8c3b1c243828aeb067a1c1c57683950e162ba415281e50df61e541ef817b000e2a7c0b983b312d9070e384870515d6151c19e870715da0e543858ae9096e0a940f281fd00c207bc37d85e507f60fa417387850e2e1cb43a08795016e051c1ef8119038607744b641fd83de1c243828aeb0e0e2bb43858ae90bd60fec1fc83f507de18742fc85fb157a26ac603887303fa07948b581f914be0e548c081b5123e08bc19e802b008e23042a380df02960b9c8ab8740a3031c243828aeb067a1c1c57683950e162ba42fd89ab0bf22af406e82e70f0a1c5c3a0849d0056011c4608547029545ae0fe87050e122bac3858ae90c3a17e455e85fb1356301c43991750e0e2bb42f583fb07de27cc3148b7b1936018c48f81b518870c1c00b820883fb1c143848aeb0e162ba430e85f9157a17ec4d58c0710e645d43838aed0bd60fec1f786670cca297c57281f903fa27cc41e891f021206d2603c5f307f60fe402280c495370e0c1de4a95985a0cb418e808a8c3b45d4382870b15d21c1c576861d19192a1e29e869c94ff101453cc7a103e52976384870515d61c1c57683f507de198c333866514be2b9418980dd0212040c48f88c103c216741cd81a50a8e0d0c0a589e18ea620443a047e98e361fa24cdc6a70e0a1c1c57685eb0bca0fbc1f4838b0b1e2a7c3598ae69307151c603497d87f20fbc4be81ff001209f24bec5f307f60fe4003890d03f2013403980c0921b0fe41f7827d00aa09d241ec19b049618a4031809916f5071e08c808b023610b406e83390e161c2438387050df617ac1fd83ef038e198c48689851302260c2fc8c070d3a23743ff81b50e321f9c32c829f054a252c040883c921b04642f283fb07d20772483c69d08621eae40187eb0f55218e38487070cf5071e08c808b023610b408f80dd0bca0fec1f481c703ba1c2c38487070e0a26144c0898312f217e43328c908f2f038c07089068bb71f9c38c87a9085d10b638587050bca0fec1f484b3059f07744c041c78be217ac28e85170e161c142f985e507f60fe41f481c703ba25f44c084d7053e0a944a5883d0186030403981f18012001a0e3c3ff0bca0fec1f481dd0e161c2438286fb1302260c2fc84310cb21ea440087e682ef1c2c38283f907ea071c2fc85ff02ee272a0e3c70b0e121c141fc83f5166a17f44e68177800e006c007823081f30fe41fa8229045e0034003408b8e161c2438387050df617c42f58a9d15322a6c0bb8a790966150c2fc808b03e20b3c45981e3068610b44f0829f0c5219643f387190e861ea407c814b0bb610c207cc0f900c21c1416788b302ee29e42f983fb07f200ac01980c510c503e6382870b153205dc53c84b30e122a6c2fc8707153a10b44f086290df60a7c32c87e90e361f643cb87e70e321d0c3f287170ee61d4c0f880f91936199c52e8399059e22cc1a181e30116150c1fa83ef04b207bc18980dd0212051c0e3890c885b1c143858a990e122a6c0bb8a790bf203e43838a9d085a2a523b8c055000d176e1ff80dd0a3910b6382870915360b3c459834303c605dc53c85430e162a6425985db0ee201840468085121a218c152842d0e5a1cbc39887170e321c6c3a987430f2e1f640e381488ee3176c382870915361c1c54e8a7f0cce297416788b306861c2c54c817714f217e42a184b301f217cc2f583f907de126413e83ff03de07e4218899b0f5e0a8c110871f0ee129fe382870915360b3c459834303e21c2c54c817714f217e42a184b301f21c1c54e86fb0be617ac64d869d0c4e200c53f871b0f56176c2188a8707fe12622edc705059e22cc0bb8a79005600cc8c08862859f022c382870b15321c2454d817714f217e42a180f90e0e2a7437d83f907de310c8c482cf01ba040c07e8a5d121a0e5419e869d0bb61ff413e871703de45aa167c7050e162a643838a9d03e203e48c48c9b0c4e29fc621808b0be217ac1fd83f50a3a145c0ae86b101a6001c03d82cea313310c0f8808b02ee03e4382870915361c1c54e85f10bd60fe41fa83ef0cce2974081851d23120c3435880d912c60b5c20a807b047a09e2621c7050e162a643848a9b02ee29e42fc80f90e0e2a744f0862919192a1e03087050e162a643848a9b02ee29e42fc854309661bec1a1869d0ffe1c642ed81e30e5e24340408863054a02ea2edc0610e0a1c2c54c8709153605dc53c85f90a861c1c54e86fb180e176c3138863010a29fa4b1c5f107f60fd4886815c83e3198c04584e30e0a1c2c54c8709153605dc53c85f90a86))) (q (q (ReplayFast.packedGroup 6 0xfa40ee8981016e24ec07e80fb00f201dc58980810c76281c332862d193502de0ef805500c21c1c382870b166e1c2459a86fb07f20fa42ce839b23161d4c38b8795234a281c05b89cb06820a6c1ef83b9039102de38287090e162cd4023804115b2221c14e80b6a34b1c1c382870b166e16740ef806123161d4c38b872d00aa00ac1fc83e900e601ec4438081096202ec14b81c98512294205bc70b0e0a1c1c59b859d096a1bec2a181e10faa17742dd8b210f2a1cb41cd85f107ea02ec05b802b0066072446a83df02be0cec096808aa3471c2c38285f30bd60fec1fc83ef0922113402d844b165a03040d9916f1602221c49d8981013a059c5c551a18df617cc2f58753101e462c36c8061232f186c24c51918fb61d1a55ec5fd1579463e1db83dea3170e6c0d25189819a13728c0c6672341317e288867895d3317c61983f507d22f4c195809093531c2c38289a90bf22ba24d4c70b0e0a26a456c516187f20fd48b043698bf60da28abd1570fa545ae2ee874310021f5a8afc71b0e61455e40e8758a267061c003512780321062882c14b13c2069259ec70b0e0e1c144c286271301202e3bd87f790161fda13ac27515192cee267913705812a565e68c5907ea0fa41978c9d13570c7c0454275923e09d21ebc5f10bca14d44d5890c84eb2b9c045850501021c2c38385f10bca0f5c13a853515290f5e3848707232d09d646083d7018e002c040870b0e0e18cc13a4aeb80a645ba13ac62b04ea03d2573c3f507d20cb254ac90d135618cc3154a5d829a031c09d49ab8e161c243828a5c81eb1c2c383870501ea26ac59b499b80ba09e248fc7090e0e0be433d462b98b232741fa83e915291276062888687af198c06e80810e121c1c38286fb0be617c41fc83f507de0fa42209175123e453c07d80c7093a2b9c315830701fe040c575862716722b7449f899b162e17e40f0806108020f5a315c7090e0e1c143408101040e2bac313862b04ea282a575c70b0e0e1c1459b827501e92b9e2f985f108821c2c384870515ce323459a8ad915d317fc4e5491f87f20fd411785f30be2110438487070e0a25b4573862716722b7446c89cf0bf2247a573c5f30be211043848705191a319c5ab842b15b626a62fd89a881f71c2438380fd01f61a0255ec03516a92a7e46b868711a1297e38387050e122ce43858b370be617c42208add0bf200cc5aa4a5d93e6189c59a8687164127ce38487070e0a2ce43438b26935718ac505499b8e0e1c143858b370be60fec1fc83ef018a09f44458a0b00ce18ac5bd40f58e161c1407a496d8e161c243828b3511aa272c56c85ff123f00dc5aa490d98c2449c61a40f58c4e18b450340f38e121c1c07a80f30d0123062888a8c8f430a44124478d8e0e0fbc38483f5057f0c2433d41fd8cce44ca0dfc4090f4207d2048c31b011502060df91750e121c14575870b15d20fe41f781fd04fa02444d585fb010245ec004807f157a2d5401a8872810302040df917503fa09d6486800681031c243828aeb0e162ba404889ab0bf62cec151834122ea0fbc1fc81bf03fa09f4030870715da17941fd83e900060afc13a80dd0192031c5f58bcb03b225b40dd9105123e02040768873009223041b4c03116a909d6384870515d61c2c5748091135617ec62b81bf18020fd41f78bb9061209d215fc7090e0a2bac3858ae9012226ac2fd85e507f60fa406a80d10f1a2faa048c1bf22ea07f448683ef07f209f4382870915d61c2c57485e507f60fd41f482310012001c0488abd0bf20afc5f5836918ae03443c6cbcb03b225b4395c1b9173d0da615f87090e0a2bac3858ae903fa06fc1fc83f50462024455e85f9167612cc2a1917507de09f4004890d000e01843838aed0df617941fd83e9057a0da418480dd01ee03cc0638ae5123e2f2c0ec85970736457c4b681c5173d0da60df917507de0fe40fe827d00c20fd4118802b14ba1c243828aeb0e162ba40488abd0bf2324459d8c010a86002448680070e0e2bb437d8a5f0d020e5419e82dd0d3a2ee43fe80f50e2e247c3a99190857f06fc384870515d61c2c57481fd07f20fd41188091157a17e4600917507de09f4004890d000e032406a8bb90612315c13ac2dd14bd02468ba83ef07f206fc13e8009121a1c140038061005609d4119870915d61c1c576870b15d217ac1fd83f507d201140238873012223040f282a5096e02ec2a383430e561cbc39087190f1a1d0c0a5814901ba04640d8816301aa05ec0bc8309065e2a7c5738a5f01160e4c15f86b306d107f60df91750e0a1c24575870715da1c2c57485eb07f60fe41fa83ef13e618a464685f90bf62af44d582310056011401f8873107a247c0fe8c03225e462c0d941fd8e161c145748873096e45d43838aed13e618a459e8399053e06fc37d80610126297405d805500ae014c396899b0e2e203c36941bf83fa004c0df820503fa0984384870515d61c2c57481bf135617ec8ba8c450c1a32320e1c5fb192106fe0fe806103de1c143848aeb0e0e2bb43858ae90df606fc55e84b30bf2070c4f981f914be199c4318c9083870a7c314839904b219646298772837f07f403081ef0e0a1c1c576870b15d206fc015804510e6079415284b701761cb438b87730386297c0fc89f30c520e6412c41c38e0a06fc02388c1008a21cc3848aeb0e0e) (ReplayFast.packedGroup 6 0x17cc1fc819d23262c84095812d1302022c1db81cb07be02a48c751938faa1d6c38387050e162cdc2ce81e1016e1c2459a86fb0be60fec1fc8687011604a44c085bb0bba0734055918f8182221a092c7050e121c2c0928b348acb1c14384870b166a0cf43838b370cce1bec3fe869d0e82449446a82d90faa15944318bbe824b049c0928b2122631a1c045461d807a00ec4d445658c3a1c1c382870b166e1c2459a866705b202dc1fc83f507de0fa42b2914f17a6002c34082750a2203c43c4d1a3000d159638287090e162cd419e8707166e199c16c839b0b3a07840cd80b70df617cc2f585e507f60fe41fa814d018e031444380650102463c56c89a9096a08c42ee81ef002e44c400382e723461e1c28187190eaa204c0d086d502c615943c4518f8be617c422080190816045230ec7050e121c2c59a833d0e0e2cdc333839b0b3a02dc1fc83f516c22d8c30e814d03de2d0c118821d1395449619e81e10a8e037c0a3510583c6167406f918a9937059c8c94c89a3322efa5c4c7450fd61dba575c1e322092ba61cd91a0900f1c2438391248f2f033c8b4471f90021d0a0fec7070e0a1c2c59b8709166a17c42f583f507de07f226bc5e507f60fa406880d503b10b2600882278192001a0b9c3fb15d504c62f583fb07de05cc0d840b78e161c143848b35044e0b2438f800701a2033c05b8981025e04c40458b210d0e2fdc61a8c61077a460c656821f86c62ada05bc7070e0a1c2c59b83ef0592089c38f8007019e17ac1fd80c7036224ec1cd80b711aa135c33180d102321c2459a83430a8e078c37d83f907ea0fa43cb87170e821e543fe81490d3a00ac117832d1396022c10f918e8f2f1c1c382870b166e0fbc16482270e3e001c06785eb07f6031c0d8893b0736167405b88d509ae198c06981e300c21bec2f28753101e068c36a81670f131a9c2c68b2c8e3f1c2c383870507f60fe41f4805500a6201c144916f14a2260404d888700ea01cc040863b01ea311c0e48c2c89af1c1c382870b166e1c2459a85f10bd60fec1fa83ef018e034406980cf061a145c0d88a6916261e5c3338bbe8593089c382870b016e23542f283fb07ea0fbc1f4871f0f12201c0038b8919122ba426b82c90619135e38587090e0e1c142f885e507ea0fa4887832b0cf2022c08f8b2109ae14d2574cb890e161c24383870514d219ec38387050e162cdc3848b350cce17ac1fd83ef15d13226382870b016e235438f8789100e089c0038b890e0e2cdc3848b350bd60fec1f78c8914d2199c64d8ae9977e2ba406f80d5036224ea64dc0b70e3e1c1438588d50f12201c11380071712218c644c70b0e0a17941fd83f507de0fa418482c98592035404581d9023626025c4c70b0e0a17941fd83f507d2032406581d90656260408d808a96830fd41f7830b01960c4a113c0b707f20fd40098009044e45ec4b641fd8a3a0c4c58981fd14d1201e38387050e162cdc2f585e507de0fa402a805300ae2e3c1de838b0b1e2eb455b878b8d662cb23c4c71f0e0a1c2c05b88d50be617941fd83f907ea0fa40ee8981023a046c0dc8b2101160cac3c4878b000e004c0048227018625b4443809d08362c023c5c05500a62f840e48bde8f131c2c38285eb07f60fbc16480cb01aa29a40d88bb101be24ea38fcbc7004e2e220e4c70b0e0a0fe41f48281039119ae06c830c8c5b078c0a580bb072b1d0c400872e86472c4c0848a68816f018405b80ed072a046438587050e0e2cdc3848b350df617cc2f583fb000e1e2402a805300ae18b406e916f127626040f0859d0736462c3aa87570e321c743e38817064a0c8c64d86d9011609d430d812d091e2c841ff85110a7a13dc58943258e0e1c143858b370e122cd433286671626040c53440ed82321c2c3828707166e1c2459a86fb024603b4093812501a2034c067898112762c84045853d0d0e0cec1db8bf7191231840b381650cd62adc34c9183100e0c9438f878a8f130e5405b811900c21c2c38287090e0e0fec1f783e9000e015402980570c5a45bc49d89811682326c191808b025a2c842dd878902ca2adc8818384a3530a1461847898e0e1c143858b37073616740f086fb07de0fa40d187510eae1c8438e8759102e073c36a83b30d4e0e2c55b43238e0e1c143858b37073616740f086fb0bd617941db832303461d443ab87210e3a1d6440b81cf0daa16d4353858f16590c8e1db87050e121c2c59a833b0e0e2cdc1cd859d0df617ac2f283ef07d2059c0b28b2d156e163c1c286a7077a0af436a8323101a20743c44c9b8e0a1c2c1fd916f130217ac2f28bf102ce2cb42c783bd18652d06382870b07f645bc4c08707166e1c2459a85f10bd617941fa83ef0cc619943338b1314d2145c1868531027e1384163858f156e0ef40b28bde872b17c41fd83f5002200240b040b787f20fd41f783e9016e453a076c5eb07f60fbc0768395019e06c2316c7070e0a1c2c59b8709166a17ac1fd83ef00a601e403b81b1010218ec13a8a0701fa18b45898665193502de0048061016e001c1cac3fb07ea17c40ae80dd0e0e1c143858b370e122cd437d85eb0bca0fa406480cd01e203bc07681d9162629a4340893b1302165433283951682462c5f8875702ce1c745968817234b163435386d4816f0fec1fa85f102ba037438387050e162cdc3848b350bca)) (q (ReplayFast.packedGroup 6 0x3d413c82a108320a72150c7c50ea616740f0918b08d213da14ec0b70e161c141fc83f507de0fa407088d5024a010c003888700ba01945ba845f16e10a5e30d85f30bd60fe41f7805900b609e412ac49501ea02020e4c12b001a07bc0548717101e1e143b987070e0a1c2c59b839b0b3a02dc3848b350df60fe41f78297053a09545348667067a460406f86d505ca186c46a8125000e0a8402c81c904f2281a150c2bd0d4e1c1c382870b166e17ac2f283ef07d20e2455b86b306c60d845968be100ba163a092c3fb07ea03742f8815d024a033c076819d17ed0a76095800d016e17cc1fd83f90182013212ac1ef01521c5c3b987050e1607e450381c98e0e1c143858b37073602dc2f983fb07f203044438063053a2dac12a8b5f0466072214bc12b03de02a438b87850ea61c1c382870b166e0e6c2ce81e1016e1c2459a85f307f60fe48c581cd14d2463c3858705014a018c0e58a06839b199c19e82e6839700340fc804c825702a438b87530e0e1c143858b370b3a078405b8709166a17cc1fd83f9018a221c0578b130256198c3338a690396462c0318a0703f2073456c896d0206048a0e6c0b70e0a1c2c2f983f907f603144438707166e16740f080a90e2e1d4c09586630e122cd43338a690396462c0328081015e2c4c2f8914683971c2c38280af162617cc1fc83fb016e031444387b30ea61c1c59b859d0be217ac1fa80dd0396058428e88d507fe102c040806509620734237412b8e161c140548717015e2c4c2f983f907f602dc0628887101e1d4c3838b370736167437d85f107ea1b5436c861b025603740b088d501be29a40e584410816020403281cd81ea2d0c0fc80311395072e382870b07f60fd42f880dd02c2235406f8a690be60fe405b80c5110e2b644b680ad03f2018c503412b8d4e1c1438585f307f20fec05b80c5110e1c1c59b839b0b3a07842f585e5231606840328163010212642058ad902461444281858d190e15ac59641238e0a1c2c2f983f907f602dc06288870be20fd40b08b4700662352057c7050e1617cc1fc83fb016e0314443880f0f8a1d4c3838b37073616740f08709166a1bec2f586650a7e1b6430d80ab231613dc03283ff09320202055c70b0e0a17c41fd83f501ba038405540ad8e0a1c2c2f983f907f602dc06288870e0e2cdc1cd859d03c217c41fa81a51686037401980ab82c22352054c7070e0a1c2c59b839b03c202dc3848b350be617c41fd83f90e8202a453480ab11aa151c1a18149028e00ac07080c51626221c018803313962b6405681ef03f2281c0318441053a0ffc205808109621dda056c3f907ea08c2055c7050e1602a453487090e0e17c41fd83f50156057419281030cf22f4a055c7fd016e1c14384870b166a1bec2f983fb07f202b4590853d0156221c0629199029a01044e5834116f22ee434d819d232502ae38287090e162cd40568b210a7a1f543ad8707166e16740f080b70df604ac1e983410676272c0458123025205344c085bb0bba074405780ab168504ae3fe87050e1602a45348709166a02b4590853d02561f543ca875b0e0e2cdc1cd859d03c202dc37d83ef07d20f7c0e580ef064a053407f86990d0e022c0948981000e16ec1dc83b30bba294455b82c7047e0e140b19193039a02bc5a141cb8f2a078438387050e162cdc1cd86fb0ffa1c2459a853d02560f7c3ea85f107f60fd41f781610246072c006861d0626198c34e41cb87f60fd42f88161014a1c14384870b166a14f437d83ef009a072c0038963024a0c34331869883971c14384870b166a14f43838b370b3a078405b86fb039626042dd85dd0962020421b91a283971c2c38285e507f604a404583b1030a2ada091c3fb07ea17c40b087050e121c2c59a853d0faa1c1c59b859d03c21bec023803b15b212d42ee91710b762cb44c08123226645ba095c0b70e161c142f883fb07ea0fbc150829d052e272c5038a5103f2302c11d812b02c20c2401d8962825705348b040ad8e0a1c2c0548a690f2a1c1c59b839b03c202dc3848b350df617cc1fd83f90256049c096898101160cec1db83df015a0534062888705420a744e59161140d02b6382870b015229a405b85f30be20fec1fc83f502c2463c05b870b0e0a0a8414e82971396281c528803b181608ec00340a98f2a1d6c3a087070e0a1c2c59b839b03c202dc3848b350df617cc1fd83f90cce0cf489288d50396174c29e853f0a862c845898ad907aa1e24095812d1302022c1db83df0182221c05480ac8f1302dc2f883fb07ea05745e9810104ea1596288878887ab17c41fd83f5024e03c40ae40a98e161c142f883f507aa0a8405489cb03a2011c4c0812b02bd02b6382870b0e122cd40e5854315b214f459085d30e82449446a833d0f2a1d6c3838b370736078405b86fb16c604ac096898101160edc1ef81d1054202b44e580471685072e382870b0e122cd43a0912511aa0cf43838b370cce1ff439681e10df617c41fd83f50d321a742b280dd01ca05840ae8b130056187409280070396466444391ad235602ea8d6c0b70e161c1425884b501022b6420591a2a3571c2c38283f907d20a7414b8a0714a208ec14451998082010c4d441cb87f60fd4382870b0e122cd43a0912511aa17c42b280dd02ba0cf43838b370cce1bec3fe86990f2a1d6c1cd81e1016e) (ReplayFast.packedGroup 6 0x2b60ae88d48157110c0548119016e1c2c38387050bca0fec1f481d9130202ac59681670b6a2d9405688d50236022c05880df14d203b43618bf881db1c1c382870b166e0fbc1f486a70d662adc163838881631c14384870b166a0d0c2a38707166e0e6c2ce81e1016e1bec2f983fb07f206843a987170e821f540a585dd005602cc24e40ad8e0a1c2c1f485e5015204641fd81d9130216d40b38707166e0e6c2ce81e10be20fd41f7815d01ba0c940d08bf10ea21c843e685710d4e1acc55b891f071102ae05481190e0e1c143858b37073616740f080b70df617cc2f885eb07f60fd405580ad11aa057406e832503422fc43ab82750e3a205c36c80ed232d02b605587050e160fa42f280a902320fec0ec89810e0e2cdc3848b350bd6047408d8b21011602b40588b1309aa1b142c640b18e121c1c1fa83e909c619940708bf117621a0417c832e815b02a4382870b07d2179408c83fb03b2260408d811d0e122cd42a380ab0abe1c1c59b839b0b3a07841ac812b162619940708bf103422ec434082f90eaa2f8c38c91390f8e13d2055c7050e160fa42f280a902320fec0ec898107de06f40b28ab7015a0724589815f11aa038405886a707160174055800682bf1c2c38281c916260fa42f280a902320fec0ec898102ca2adc0de85f107ea0fbc0af815d001603740dd80b100ba1a9c1c541c98e0a1c2c054811907f617c41fa812b11aa0574382870b07d21794054811907f607644c0812b11aa06e419281010376113413a8ba8837702b4003412b8e0a1c2c1f485e5015204641fd81d9130217c408e8b2109aa14d205ac76d0d3102b6382870b07d21794054811907f607644c08165156e06f42f883ef015a0e24353858101b603740588b1301e2235408e8535164102c638387050e162cdc1cd859d03c202dc3848b350df617cc1fd83f90cca14fc36a880f1026205c38b87190e3a1d043ea87c70eae177427b918b08ca02042248b010956129c4438ad9018a301c021802b139623541a0814a81571c1438583e90bca02a408c83fb03b226040b28ab7037a06ec38387090be20fd4058812b162602d40ae80ab11aa003c08d81fd01161a04163832e816b1c14384870b166a14fc05481190e0e2cdc1cd859d03c202dc37d85f307f60fe41fa83ef07d2037400580c5229e02bc44388d50e2e0d0c3a087950faa052c1ef80b50bb904ae382870b07d2179408c83fb03b2260438487070be217ac09581010216006446a811d1642135433d851282571c1438583e90bca04641fd81d913021c2438385f10bd60fd41f7815d11aa047459084d50b1a145c1bf82be816302a408c870b0e0a17c42f583fb07ea005c006801b02ba235408e8b2101562c4c26a851481571c14384870b166a0fec1fa80a9023217c40ae88d5068617cc1fc80b7018a221c3838b370736078437d80af01561c5c5b08b470f2a02c41ef41238e161c1400c800f081a104456c8b130156048a056c1190e161c142f883fb07ea0b34065808b02ba02b2092c3ef07f209cc3858707010218ec07a8c0281db0e6c2ce86fb0bd617943318807234902b608d88d481531c1c382870b166e0e6c2ce81e1016e1c2459a86fb07f20fd41f780a90e2e1d4c4078125015a186c8c086d90dae29a4331866516820c4c58980dd021606840b180ed140e09cc00386a70e0e1c143858b370bd6179402e823d039103b638387050e162cdc2ce81e101521c5c3a983f5024a1bec3848b35101e02b430d918114d20fbc1cd86d90cc60c4c06e918b016e17cc1fd83f900c6463a056c12b024a02a438b8753016e1c2c38285f30bd60fe41fa83ef07d209f424c8495140e087c1728b67049e2db402e80ed0d6a02bc0568b1308162b62076c1e10e0e1c143858b370736167405487170ea6069406e80b716c604941fa83ef01da034446a8309220a29a2172c21f0e0a1c2c05b83ef07f2049413e8a070bd617cc095849507f6018c1288253110e2ff45e180c500ba1ad412380cf01a2460c5fd421f8e0a1c2c05b83ef07f2049413e8a070bd617cc095849501521c5c4078707166e0e6c2ce8709166a1bec1fd918116f61b646018a6900c6198c02e8b41110e1ad4062412b824a02dc385870507f20fbc040917504fa281c07a806916f50496383870b024a04ac31941c9956e163c3c5412b8e161c143838b370e122cd41cd80a90e2e203c2ce86fb024a186c36c86651626198c8c08a69039204ac00680b70be217ac20591a309ce1472092c1c90256003405487170f8a1c1c382870b166e167405b8709166a17cc2f583f907de087c24c849507fe102c58986650a7e13dc07088d5024a011c35a899b04090a7602e8006843f02a438b812b03920a74040800d016e1c2c3828707166e1c2459a85f10bd60fe41fa83ef043e198c3338a6905ca037428b830d01b20b9c5bd86cf01ea001c5c18279047a1b12173c0b70e161c14150c5f307f60fe415042e58e0a1c2c3838b3701521c5c04087530b3a078405b85f307f60fe4150918a843f02a438b8081101e1d4c38387050e162cdc1cd859d016e1bec2f983fb07f21b5410f82a180ca463a10fc6a70e0e1c143858b37073616740f080b707de0fa40d18b7f02c6443c1c4821f16dd0a76040800d101e1c1c382870b166e0e6c2ce80b70e122cd437d83f907de2c4c332853f0db2)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1438580a9127644bc1f785eb07f606d43838709024604ac2b2868082571c1438580a912760fbc05b85eb07f606d40848a8c82471c243838105020e1a02056c7050e1617cc1fc83fb016e031444380ab015a2d6a058c7050e1617cc1fc83fb016e031444380ab0bd60fbc054893b036a09d45ad8b7f015b029c5d440ab87de02dc2f583fb0e0a1c2c054893b036a1c1c59b8709166a19943338322815302dc38387050e162cdc3848b350be60fec1fc83f507de0fa40548119015a03148a7888711aa02ac04080651686050c0188b61139609d45bf866714d202c4059c63b01ea2dea058c3f907de07e4057d17504f902ae38287090e162cd41fc83e907de0fd40548119015a453c46a83430a8e17cc1fd80b7018a221c0558707166e0e6c2ce80b1016619943338b1314d202bc8b38ad912da00cc5a1812b00c603742cc8a06816702c42f980b7015617ac24881230e0a1c2c1fc83e907de0fd40548119015a453c46a83fb018a221c0cd8b5b16fe050c019803100c62efc56c89cb140e459c8b08116816317cc05b80ab0bd6124424a861b0e0a1c243858b3507f20fa41f783f501520464056914f11aa0d0c2a383fb018a221c3838b37073616740f086fb0be2179433188070db2203c38b87d50ffa1a6429a8b210a4614945bb8b5301661772056c0ab0152046438387050e162cdc1cd859d016e1c2459a85f30bd60fd41f4802b015a2c4c05780b111aa151c1a1812b02ee02048b3849515b2186c19981c682ef078438387050e162cdc2ce839b005602b458980af02ee068c05b82a082ef1c14385802b015a2c4c05888d50e0e2cdc2ce839b015e1c2459a8547068604ac06f8a6901ba02ac0548119016e1bec2f985f10bd617941fa83ef0ea61d5c38b871d0f4e205c0e686630a2e147418683ff01b207f4040840b092a2b6430d81c70dae0b1c3538ab70d662cb42c784d5164204744c0842d030e05dc21841fd839a02dc0fe82e708b245d45bd41fd8e0a1c2c3838b370b3a0e6c01580ad162602bc05888d50e122cd42a38343025603742f885eb0cc60fd406f8a6907de145c18680ab016e0fe430d86cf01ea06ec173827917060df42c286c6839b1d5c38e88170e0a1c2c3838b370b3a0e6c37d86d50c121b620ddcbe708c62d92095c1e103f902c605780ab0152046438387050e162cdc1cd859d03c202dc3848b350df617cc2f885eb07f60fe41fa83ef02ba0c9408180dd14d206843aa87570e321c743c38817039a1b640f7861b04fa0952057c0ab0152046405b870b0e0a17cc2f885eb0bca0fec1fa83e902c607644c08167165a162c09588d502ba0c9488c850316fe31ac63b849108c20202056c0ab0152046438387050e162cdc1cd859d0e122cd437d85f10bd617941fd83f507d2199429f80af02c607644c08167165a163c2c586a7099a1b5440987190f8e13d406e80e1015902be38287090e162cd429f8707166e199405580a902320e6c2ce81e1016e1bec2f985f10bd60fec1fa821f11aa057406e81a10eaa1d5c38c871d0f8e205c27b86d907fe1244040827508d22dfa055c0a902321c1c382870b166e0e6c2ce8709166a17c41fd83f50156058c057802b01622c4c10f88d502ba03240dd421f8a7e07841a180e103fb052c4f081a0837702bc055805b0307002c00340b1815e02ac385870501622cb42c1805b02c602a43838b37073616740f080b70df617cc2f885eb0306299428a851301ba198c13a81a109321d5c30d871d102e1b620c1c58702321c2c38285f107f60fd435b80c9030605744c081bb11a902be055870b0e0a02c45968587015204641fc83f507de0fa48a788d5015e1adc0c189810377046c076c15f011502be38587050156058c05780ed162502be38287090e162cd41fc83e907de0fd40548119229e23541a185470be60fec05b80c5110e1c1c59b839b0b3a07842f8866501c202bc0d087170eaa1d0438c814b0f8e00cc27b8ad907fe1102076c0ab00b6001c27187050e160fe41f483ef07ea02a408c914f11aa17cc1fd80b7018a221c05580b1165a160c0768ad900662d0c5a9806509a202043dc81230e1a2d443ce8408821717c42f2853481db1c2438385f10bd6103c28a8513021619ea058c0a902321c1438585e507f60fa405885b5059d02c62af80ab00b6066c38387050e162cdc0588ab7032e1acc06a80ec8163157c055805b02c602a408c80b70e161c1438385f10bd60fec1fc83f507de06ec06a837d03fa057405888d501c22c4c22a821f08f21474887918683fb157c055805b037603541be816308861c1c382870b166e0e6c2ce81e1016e17cc2f583f907de03740d087510eae1c8438e87cd102e15bc26681fd04f2281c003801700321264092421f8156016c05b85f30bd6115424c8123000d07f6055805b0e0e1c143858b37073616743848b350df617c42f5861b0db21154331866508f2144c58941bb8156016c0b180a90232066c2f283fb07d2115c0dd80b1019207260ee8190837b0cec1da83de816302a408c80b70e161c142f883fb07ea05745b080b111a906ee05481190e161c142f883fb07ea03740ae88d502be022c08f84211641057e1fa83e9065503b6055816308861c1c382870b166e0e6c2ce81e10e122cd437d83f507de15c43e687210ea220340d086d501ba198c333830d14d1) (ReplayFast.packedGroup 6 0x1bec414889511b2079425b82a50b3a0e6c32c8c5323410b3e1a1898282170b3c22b858302160cf62f985f10657110421142cf8bca0fec1f4844903910a6605780ab0be617c42f585e507f60fd40de910f04c62b9c045862b0542001c06780d70532057448685350102126443181f906460b3c192c437009d0b3e38285f307f60fe40628325059e2202192c7090e0a1a1c08f89cd111200c45a443238e121c1454f42cf81521c243828b2506d22702150c1ff10c50a6606780d707ad087e08f8bd8837b0fe41f4878d030f0df43d040af8156198c38487070e0a17ac1fd83f907ea0fbc1f481b305420b3c192838b0712443c33d8679123e08a416c82c70596138c0458007030e092c057823904fa1164208861b037a087c61282e7041623ea0dec0a90e121c1c38286fb139a23a44e7899103c216741cd8299037a1b6438a8794843f02a438487050bf617f449e8a55064606741058bb4830f17cc2f59185030e03d404084110931061e2f583ef07f606cc05487090e0a061c10f8c8c864b02a41de832b0e161c1c31a832486570ef461280a9077a1c2438386790cf60b3c2f583ef07f606cc055870507f20fd41f4919d16d616e45d9819d043d0c966188c250ca230b2167c2cf077a2f7a167c2a107de0fa41c4910f059e0204057917501ea2fb2167c3e907de0a841c4910f17ba02ac384870708b219ec33c8bdf17d60b6416584e30432001c20881bf17c906ee0dd8937122205ac46e41bb837625940b38ab485430a8405582cf04910c8e1fc83f507de0fa45b9840316cd0b9e5bc8beb033a2ee2167c3f907d20a42150c5eb07de0fec0d980ab0e121c1c2f985e507f20a84173917d0b1a072c167867b0cf21364003800d03fe0b94062817685cf0a8438387050d8a0fbc1fc910f04e617ac1fd81b30e161c1c38285e50b1a1adc16a82f905ca020431d812501ea061c47742e58be617ac8c2880709310b3e1f783f904e602a43838705157627ac314918518050a862f583ef07f606cc05587050be217941fc83e905420b3c887827305ca0b9c55a891113d6059c092896503b2135c54682cd000e247c208851485cf0fbc88785eb07f606cc38282e7126e45bc0dd42e787de0fe413987070e0a0fd41f48169127e23bc3598c4f1706093460442e587de0fe413987070e0a2d945f08bf917ba09345058a050d6627aa167c5eb07de0fec0d987050be60fe41f482cf03962ad4060916f10ce25940b38b8b01360a240bd42cd81a6441a0e5c1cb059a0d8c1b28c38859f1c1c382893f126e244435981cb059b313c1af8c62857f05ac5fc42a18e0e1c1436341fd8e0a06ec0e5cbe117f20d845f140ad8e0e1c14505894b140a326c4f540ab8bd60fbc1fd80ab03661c2c38385f307f20fa406080ad039601740bb844d08960a3c12a863503f909562f583ef07f606cc05487070e0a095449f862911dd09561fd916f0be60fe406080a90e0e1c1412a86291116295c5828063013e2d7a12ac0a90e0a27e44ef894b140a191c0b38bee83fb0fe41f4828f0be60fec0608705188e2dec5d18c99050a217c47d806313bd05de3858707010218ec07a8176839717cc1fc83fb018217ac1f781b30e0a461424a808104ea03d40c38b7b00ce20ca0c3cbed16f606745dd40fb8e0e1c1449f86fb0bd6179436c86d30b261a9c2c78936815b02ac1fd916f0be60fe406085eb07de06cc00080a90e121c1c38285e507ea02b402e823d030e02bc24888070452162c36381cd01f607f40e5821f927a17ec47441fd81521c2438288890bf621320e6c4370099072e2f585e50b160fec8b7870501f6072c0dd8b651716029c5a541cb81521c243828ab90bf6267a0ddc16902ca25fa0c3c5f30bd6443c1318495010218ac2f583ef07f606cc05487070e0a189c0dd8b3d127e059455d40af87f20fbc05740ad815617ac1f783fb03660fa41fc8273221e0e1402f870b0e0e09e4319844d0e0a1b1c147817b15ce022c056820b182630c41428b8e815b1c1c384867b0be60fe41fd80c10e0a302c056884c82f71c140c388fa815b0fe41f483ef04f202ac02f870b0e0e18cc2258705089a09cc88783850d8e0c1c6058ae7011602a415284b703ca17ac1f783fb03660fe41fa83e9051e05ec056818703962f7c0ce8bb283971c1c382820b0d76271c4e7899f0d66329a0c3c7070e0a295c5259195144505f60b48bf8815b1c145af8b6b16da2e0c5b2828106ca288a055c5f30bd60fec1fc83ef052e016c02c80c1015606d4056808122ea05da0bdc0a90e121c1c382893d127e2444474892711f60cec1c983b10bf6191c65441778e0a0fe41f78b7b04f204ae033883300d22142033c06500ce23ba056c5eb07f6016c02c85f307f2030438587090e0e125454691670c6a02b433d40fb8bca17ac2c485f307f20fec060870516f231c45aa8b9f190232540538567110502b61fc83ef04e6302c88781cb15ce022c05689a9016f3094649831d18ad02b605487090e0a2b6c4448abd139902ae2f985eb04ea230424840a98e161c142f985eb07f60fe41f780b7015224ec0da912f015a002c05580fb04ea001c8d180c1016310dc02540ab87de02dc2f583fb0e0a1c2c054893b036a02b400580ab036644bc3838b37000e05ec0be8ab7165a1acc3638caa815b02ac05b80b1015a2dfa058c0b1016e)) (q (ReplayFast.packedGroup 6 0xe444589cf00c20a9425b85fb068202ec03d87330a621f6c5938805150d00ee1fd83f500ce17c4382870711b205740158073018a29ac49f86630e122ce405486fb0be617ac56e84b30bf2150c03d80d30076273c15183410d3a1ffc40188010fd61f9c3b786590442186c4be8a0b01ea094c5768b79091e015c35a403b8e0a1c1c46c8a6b00760104003888b01da0b9c02b80550f6d03b6383870500a601645bc8c0b00c6282a03dc7070e0a17c42f5851500f62c5a039c7050e0e24fc0f080670cc61c2459c80a90df60fec2f883f507fe201c0398add096617e42a18bb9190203ec01580ed08620f4c1ec833b06820d0c3d287ad0f522a744e788d9103a1f6c400804102ba1d64402872f1116046409681290d2e02ec5938985033a14840e740fb81521c1c3828709167217e41fd85f30be20fe41fa816116aa236401980f38186222a039c80707fe1c1438380c514d624fc0f080670cc61c2459c80a90df60fec2f885eb0bca0fd421b816111b200e41a1854700c200540798aed229a12bc2cd9161139e17ec1b48bb916aa320434e888b02861ff43ff80731796204440080070f661f5c067846b0bba2fac22185630b162cc2079c7090e0e466a076c4b30bf2150c48340c58e121c1c16c867a80f72ee463284eb1901019e03d8066816b144400c841680f701ec48f82750e0e1c242f985eb151a144424880b50e0e1c141fd85eb0bca0fbc1f4805d089a016c1c281db03662aec36381fd127d02b607780ff000d01ee13a87070e0a0fec2f283e9002201ec0568007019a032c06381d9015d02d633d85b90cf102b613a807b0591024655e8adc80cf09d401c801100c21c1c3828067015a015402b807900ea02445058b3f018a02d4622824f1801031605a9185191902d638387050e122ce413a80a90be617ac1fc83f50bf617e44e78add046210dc8c2848e8123198c05487090e0a1bec1fc83f5012224f44778833053e0e6431481e5096e03ec40788150e2e1c6c39687e50eea02ec8d38259005617ec0f7823111d1024613a80dd0cc602a438487050df617cc2f581e10b3a0e6c0d280910eaa186c3148719091e28243e383ff0a2245444fe40ad8cc600e4033801101ba018438387050df617ac2f283fb07de0fa400380f3019a032c06381d9230a02d450588ef073607842ce81a50eae1c7440b86d50d4e0e242c680ac816b0fa42f283fb03b202a43838705152a18a4057c9850e0e1c143848b390be217941fa83e90a6a0cbc593808b0d0e04845ec40918b3a462c1d986d880cf014c16440398e121c1c048803904ea317c0854039812202bc05587050be617ac1fd83f907de06d401c80cf00ce020405980c10255019e033810a81671c2c38380b30101019e384870707ea0fbc06280070822006c184868080730fbc2f583fb036a024405780ab0072022c05a80670216057c062c7090e0e035433c8411000d019e1fd83f50be205741f785eb036a1c2c38387050be60fe4040863b01ea2eec5e68b7b00ce03b409280c516ae050c4144125801e10dc20a40ed81ea320c5dd87050be217ac28a8c6709d624bc03489fc816b024405780ab0e161c1c2f283fb07d2035c403810b010218ec07a8b7b18ce11846398583039100e61fd83f50be2057404880af01561c1418a80b501ae201c085808101ea03b445587070e16042c31d808107de17ac1fd81b50e0a03b45dd8a95179a2dec8878143028a019c003801d038e214401c89ec821717cc2f59185093103b638587070c762a5488782d706fa049205ac3fb07ea17c40ae83ef0bd606d4048866301521c2438285e50a6a02d408581a10c5203b449e8147126906863848705141228040a3c687043d03b62f885e50a6a198c04883ef0bd60fec0da83f502ba02d408580af02c61c2438280ed164a047c8c28bcc82171c1c38289f3043e2c9a076c5470672078c05487050df617c42f581a10b3a0e6c16780e10db217ec2fc880f102e1c5c38e87fd0eae1a640d1868714022c2c4e08ad100c601a428a8c07081621ca05ac0a90e121c1c38286fb1156225446b88d911a20c8c1cc859d067618a429e80b50db1024605780ab0cc61c2438387050df617c42f585e507f60fe41fa83ef021609e4139861b024606d41508007019e035c076815d0122225446b88d90b3a0e6c36c880f0e2e1ff40a3808b067614d446883230a7a1a620a3c0ab015e0fbc1fc810b04e60a8400380cf028d03b605780ab07de0fe408582730542001c067910f01da0fbc1fc8273221e2f245ff8bc681230fbc1fc810b04e6443c05580af02460a8400380cf01ae02442f583fb036a09e430d866301521c2438387050df617c42f282990116047c29a8b27164a24d416780df0bf6298c60589c085330fbc1fc8273028f443c0af4091975e2edc57380911769048e064881a821702bc0b180ab0cc617cc2f885eb07f60fe41f7829901ba09d40648007002e048c005801904fa0314248861b021604641da844101521c2438281470762235c2fc88be876b1c24383810101fe1a020a3c0a90e121c1c38286fb03c60ed40d08b391116051c56e43b581521c2438286fb127a24744198147868617e40a391a6834316741cd86d903420ece40b87db0ead051e0f187090e0e1c143f287e70e2e1c643a181470baa151c59c8ae912790ec605487070e0a) (ReplayFast.packedGroup 6 0x1a4462541438de63132098cc490e0a17cc2f2805700a631042528b930d760ef424f8a3d0de6313a096c70b149a1c1c52983f907de186c314827d13b504a60f080e1067e052a083c1070756039208bc703054617f432c411185620302085c5c30df103fe5089115148903ee19482d7078604da07ac4c10b4217da079c4c9018103b633b85a90dd503960f481b481c7036427040df87361b5a062c11700060442053c5df0bc61252048c54b0b8e12ec2fb408387e20f8c148407d8bba455c0e8407b819a141426f40738a9e0572033c63304f1010e53c8406808300443b8403b8e0e1c143848b39015201cc2fd89cf00760fe41fa8228807700ec0208023171d010600f803a807f2ea45cf8691175500ee01f803b16b61c1c382870916722d543488b5c807f00fc06e81ef0e0e1c143848b39015200ac02080c500ce011402189cf11b217ec1a0807b03c6151c5c4814a80cf010421b8083018a00ac01f801701ba00ec38387050e122ce405486fb07f20fa444581e500e617ec4e7804711b2024461983430a8e052c3168ba90e8e01f43ed87ed00ce1952048c7050e0e01043848b39015201cc2fd89cf008e236444581e5086e020c062802b007e005c06e86fb07f20fa434a8693029618b43a387430fb620043f6872f017201f432a829114ae0a1c1428c2d09a6304a03ec0610e0e1c142f985eb0c3603b424c893f00ca2bb203dc341044101ce6478b9f0e0e1c141fc83e900e50106015803b0e0e1c143848b3901521bec1fc83e915ba12cc2fc8543085e32443d687db0fda2e7c020888b054a195c039cc2500cf0a1c03d40418e0e1c1456e803f002e0fec2f983f9018201040398066808300fc00b85f30bca033402080070846015c2524073802e105c20a8075010a16e4104406781521c1c3828709167217e401d85f10bd631942898067162d010605487070e0a1c2459c8add0bf200fc00b80cd0a62001c0208bca80cf02a438387050e122ce42fc840109d22bb46408075224500fe01d87070e0a1c2459c80a907f617cc2f885eb07f20fd41f7803f1116030c060800d00ce2b742fc8c9100fa105c20a851700ea0214003866b0411019e01d87070e0a1c2459c80a9086e011403e81c3139d00fe01d87070e0a1c2459c80a907f617c42f583ef007e003403381b5127e01cc21b851d00fa2c5c6488bbf16fe03942fd806314d6273c0fc8a0a80e71c1c38283ef0bd60fec01f800d00ce06d449f802b015212dc052870916721bec2f883f515ba012c2fc854302ba0b9c21780cf0f5a001c3ed82970fda469a033c02b015212dc15281e50e0e1c143848b3900c202ec39a87310f361fac3ee87af0e8a019c56e85f90a8610ba033c02b00761c1c3828709167202a437d83fb0be217ac2f283e9086e147458b853f191201f45d48c9118d617ec27889cf0bba011c46c8067068601cc0a4407d8e0e1c143848b390076322403e8c650d2231b201fc091002600fc01d87070e0a1c246448b38807f1c1c3828061014e2b741fd83f50be2058446c80a500761c2459c80a90bd6038c49f80e1162e1474079803e814f1c1438383fb07ea17c40b088d900761c2459c80a9006603d45ad807d168d0246382870707f60fd42f8816111b207bc01d80a90bd60fbc0da80a7127e038406f8b1714d6147407d806300ca282c57681f9081602444e740fb87fe1c1c3828709167202a41fa83e9168603d40188add139e102c5b480b2814f2d845a380a7170903d62a384b7054a07942fc8033017610c439a879b0f5d038e01d87070e0a0fec2f885eb07ea0fbc06e816103622364029800701ae03540ca830d162e038c53540f381ba00ec383870507ea0fbc49f80e101be2c5c535840b062607e404c40ed87f617ac1f7912f03660a5c00340af822644bc08b4083805600ec38387050e122ce405483fb0be617c42f583f90bb2175c25b84af11162bb40608045008602140418061139e2364505893f06820e5c57580e1015d031605487070e0a0a8c15289cf008a222a03ec03b0e0e1c142f885eb07fe13cc03e40af81ba01f628e8b1680f70a4452b407383ba07144c240678e0a1c1c46c83fb0be217ac1f78797036224fc0708b170a2a034c298800702e604e201dc0670e0e1c143848b3901520fec2f885eb07ea0fbc01d81b1036a014c03d816111b201cc56e85f917722d54019814311162f2c03e918c80e71c1c38283fb00ce17c403d83ef0bd600ec0da81b100a617cc220917b100e01cc003407b87de019c2f583fb007606d40d880530e0e1c14004800701ae01ce09880cf01aa02ba01fc369139d00ee382870700ce0fec2f985f107f20fd4039803b02c2236452f80f2807701cc3828707018a29ac49f81e100ce1c2459c80a90be217ac1fa83e9005600ec1a1854700f617e42fd8add139e00fc02280391116018415284b70c5a02ec0708731162e1fac28a874502920464076800702e6261408d8333153903b61fa83ef000a036404781f9061101ee38387050e122ce401d8547068600ac039893f03c2019c33186fb07f617941f48bb900f61a740708805162e1f6c3a38149023200e40048041000e035c26c81d917d62cc40b3898480831c1c382817300a626143958bea807700ac03987070e0a24fc0f080670cc61c2459c80a90df60fec2f883f511b2057401d8043008e))) (q (q (ReplayFast.packedGroup 6 0x17ec5d1919f132105162fc89bc82872c643568b1a825730b464e831d18b102ce383808b14da1aac537403b8d721acc01d40ab80260812040c0150829019e38587070e0a0fec2f985eb0bca0fe41f783e900020204055812b051e019c36286c3028606140598057089e113406081b30c6609e40bb81c50e161c1c38280670d8602cc2268633010202ac3068c988167019c0a183bd0166307a033c081015602cc033805b0c2631d2033c12b010202ac2f980670e161c1c31a815f028a015c1fc83e9051e112c22783ef07160fec0b541458bd60fbc1fd805703660fe42f980c107d20e2c8b7828f00021c2c383818d089a0514142817302f6069442b88f3142e070c0318b82828b17ac1f783fb03662fbc0a281a311d625240b389e6831b17ac1f783fb03660fe42f980c107d20e2c8b7828f0e161c1c0bb818d038b0a140d281bb146e28ec42b883d11e506ee321885d013a25520d2c9d90c8627520c6c5eb07de0fec0d9814516fa068c4f188eb00ca213a0afc70b0e0e019c31a83ef01020fa41c583f902560a3c05980ab17ce06d463a8c7f00be31cc142815f06ca277403c8a1480cf0204385870707f20fbc0c681b500ae112c033418d831a0fbc04083e907160fec8b783f9051e02ac38385eb038a015c0d981c702f606940b98131147628d40dd8a16834b1c1c6538145034905ce0bd870b02e6190c52441c7831a0fbc04083e9071604ac05582850d52329a0e2c3ef01020fa41c583f9051e02cc0558c7500be01dc0af418d81021c2c38385eb0bca0fe41f7858f089a015c033416b818217ac0d9817702d6009c5b58251185905ae1fd916f031a0a044e989d7128e27444ee816b17d906363838c37031a2f7a0e1c2350d5a28ea0ddc6ad057d04ae09581bb010202ac38587070e0a0fec2f985eb07f20fbc1f48b9b00ae016c225844f01822d7c0d98b8b0c661b0c13c8ba3175a0e2c0bb8251031b0d940c686ab13d106ee22181b58be61794252415f97ce31fc1b285eb0bca163c0af86f318f9069650d86ab1441057e38280a902f6191c552412b81660204055870b0e0e1c141fd85f30bd60fe41f783e9051e2e9c5cd805700b603045af81b3034a18d45d18251025606d4361844d02ee057c4f841b597161c141f783e9175a0e2c1b289d113d6193c4f2412b8e161c1409589dd0c9e19144fb41a580b62e2c1fd916f0bd60fbc02b81b301021c2c383870507f20fa413c8633089a1b0c5d6838b03761bcc5d541a396fa094464c418d93ce1ab4501417382e605f63278647015105ce385817b0c86287447c86b902f905165f78365194d02ce0408619015502062f985e500ba129402e805901020ef460f87050e0e0204362823f0e16017402a8059077a08f45c785f30bd618d424a83fb22de0fe4060814502e606345bd8b7d0166277424f864510f1063602a83f907f617cc060805922de1c1438380810d8a08fc02e85eb0e1608f431a8495077a2e3c0a2817308c630b20b9c85510e2028c41b41458e0a1c1c04086c5047e1c2c02e805500b20ef411e8b8f0be617ac31a849507f645bc0c68b7b16fa051424f817313b90636382870701021b1411f870b00ba015402c83bd047a2e3c2f985eb0c6a12541fd916f07de06cc618849f0262026c517806511e505ce04d8130828b127c0b9408180ba17ac02c85e50b1e0fec8b783ef00aa06cc1fc85f301820fa4252808117ce2e6c63a82910e161c140a28c1f050e217442b864310bd05163858705028a027404f89550c86255a040c05d0bd601642f2858f07f645bc02a83f90be603041f48081031a127c5f78ca70ada0a440d1883b0146216a0d1c09d013e254a0c6c70507f20fa45d38b8b175a15b41488bab0de602a43238a4a810301742f285f3094a17ac02c858f07f645bc1f7805503660fe406087070e0a02045f78b7d174e329c2b68af912462bec43b89710d5a018c04d8aa113ea08e451a408180ba17ac02c85e50b1e0fec8b783ef00aa06cc1fc85f3018202045d68bf9031a08ec11e8131028a21940b2882e831b2e0c38587070be617ac31a8495193e118c0b941458262026c4798167146904c6385870512ea25cc322894e8103015402e8059000a1c2438283f507de04c42b6856717d2020426f8503100e2fc40a2803b16061b3c3338bed14c2134c18941458e0e1ae43558ab3154608fc51d40818ada2d9438385f30bd612445f2846101021aac57041318e161c1c3828af715f22bec32286ad146a08fc55040ab8e161c1c0558131188e18cc23c8c410c2231220a1c7070e0a1b140c686c282630fe409883ef0c3609e405580010e0e1c141f48c49028a016c14781a3034a113436182550286313a0d2c70b07f20fd41f783e9024a31148a08b4f045e194435d821b1319068e000844b0343107420a414598920fe41f7861b04f22db42f985eb188212542318415028a10740b9c0810e161c1c0af8ade828b0514622415f8c8627bc3148ae0815704c40554147944a2b0c3228ac082630fe41f4828f07ea0fbc8a08131189902ae6228c3b0e161c1c2f985eb07f20fd41f783e916da02ac620849108c218cc6238c4922820a2c32886bb1461051638587070c66311c04083f907d23124328864f051628c2055cc450e121c141fc83f507de0fa402d8c49051e450462686bb077a313c3798a550156) (ReplayFast.packedGroup 6 0x5ec20f81a502fa127c0fe8c711902115c2af818718ae02dc89c4187838e061a0d2c41f07ea0fa46528c31191e06941968c5d063a07120d2c5e500ce0fa41fc8291049217ac0e3837d194e163422b861518e905ee0b983e907f20a44385870502f605f45218643148d05ee0b9803f07d20fe414883f5194a30c464781cf014605ec1968c5d063a06920bdcc8500ce0fa41fc829104920fec2f585e5038e0df4653858d22de2fbc2b5897a82e7019c1f483f90522092412283fb0be617c42f283f502f608a4117919d09a600341308007018208840b981a3883e14d4093804a82e705cc0d1422187f20fec2f9806707d20a4412283f504520984060822f001a001c269919d04921074210804b0346070c1968123230630d46168c2504621944110412380ce0fec2f883f5019e048a0e1c0670196258a0d1c7090e0e32946188c8f194232643488b230d9e2a6c653417b80ce00fc1f483f90522092438285f10bca0514164841f0a6a05ec0a38c2519260a1c51e86f3153632520a3c1470e161c2411f818c82f70fa41fc829100ce0fd46188c8f034605ec105821b043207145ac8c0503860cb2164c70b0e1226b45788af302e6299a0a2c03f07d20fe4148870507ea10742108145184a323c649828701fe291c19686f3038e325211fc1a3047e05ea150c03f00ce091402286af054225bc04d88748247048c0ae42bf808a0a8604f80a3107107f638481fc847f191411f41a38e161c240d141a58e161c240d240f980ce03e2061c027007d011638587090e0a0fec2f983f91466290c5238a4512a2190c04e8c8f10b2073c2fc80c3008a28a214fc5e50bd616343858709146e28e451a898902d617ec64a421f8d8a0e041de41fd83fa087c4c785f9130d0a661be82d6852f0a5c140828718910a5e8d48c1284b3019c1fc83f50452070c11741458e12051412c42558bca17ac2c683e907f20a441fa833304aa0a1c07f41c78e0e1c141bf86c4828b1c240e387b102890a2e0138c3084b3071c56685fb134500fe01f87070e0a0a2c36286c306fe0e0c1de8c31046a08e42c08611183d08e62af85eb0bca162c12c8c22846b30541ac87090e0e0b14161815f05b219ec61982e10e962ed45fd80c7226906f62f885eb083a103c19e800d001608d20bbc3e907ea0cb420f853102be08e40e28176816711641f483f5065a019c38587070be617ac6188c5d191e0c740e28425083e45ec2068499067a18d4269800b049606f4059428f8de630c462e8c8518ea0c74147428b975a183c5d3418780ce17ac2f283f907d2061c2c642758de6022c0c68c2506422f2a0b5c16b18de2fa20b5c56b0ace2f9a0a1cc85191e329438485f10bd609d465080190d22144c63484e9161904ae384870501522cbc2fd89c6816731745de8c691942301427982e1080500ee1f483f5065a0fbc09580d701a60e240af803b02d630da01dc0b300760a7a095c29707d20fd4196812b019e057c0458143186e1bcc61a414387d20fd4196815f028605ae0148bda8287022c379816a82570a5c38283ef07d20e240958c37182a2f7c61a8c2306c61bcc2b58ab482570fbc1f48389052e0fd4196870b0e1204ac64a8cad17f2322c63f8c630ad20c740458a91151e190c2fc8a81083a29ca095c067048e0fa41fa832d00061c2c384870707f617cc2f885eb07de0a64145829f016e057c32880c7025606c431984d304ce0c24248867b0a2e105c20f8143054231845e08bf717020d8c0ce890e85431c2438286f30d0e2cba14fc707011602cc3568a92853300ec0598299063a2fdc2b68c7c85331c8c62a429787d20fd419683ef194e30c46528c5d18ea0c741478c8501ae0e245f7836301650a3e04587090e0e159c5498a910d5a1a0c89c42558bca17c429a8705186e2f7c6188c35178e0954611428b8e161c1c0548b2b0d5a2ac213ac5f10bd6145c3848ca52212323c5de8c85194213b43488b0c84b31c2438387810fa21f0426884e30cf230cc30384e9185a1c3c60b41478e161c140a341438e0e1c140a1803b155e1aac55642558de615ac2918b1a847708ec56a85fd138908fe2ff8afc82871c1c3828143155508ee385870915a62ca42ff89c283fb1c2c38481fc847330dc64a81c518c60c6c5ed4235a23614720b9c70b0e0a05cc519403f807e2e4a118c7090e0a02a459285f915a108863858709163a1a1454441c78e1608820afc1c7178e243418f8c14807f1c14383815f0d86157c362835907f20fd41f48289171e2eac1de91790b0e0e045ce81b5065a2e545d3831d22720a0c01f8683150508864dd87b1159506363848705015226a40c685fd15b5073e3858709039d087e2fd85fd145907f6526898d0bfe28aa0bbc177192507462248632839f29144c585fb1485072638587090e0a285c5118a1f143a28343428643194907163858709038a1f7c53a85fb14ed071e486831d06422f220e2c70b0e12265c4cc85f91325070e006910c834b2a244ca85fb1515068e4d789b10bf226820c6c7090e0a26a44e640ff8e121c1407f417b8e161c2451c8a370bf228920bbcc8f1796315c37989aa82e72bd43228af081ff03fc0b986850d06283a0b9c7050e1203fc0458687148d05ae0148bd882bf0fe41f48bad174e2eac14786f3007e1aec5c7403f81521c2c38487070e0a29545cf803f0ca2)) (q (ReplayFast.packedGroup 6 0x51e0f381d6828b079c0ed41438e0a1bda099c7070dd904c638386ea825b1c1c374403d80aa00f2095c5a522d9048e1d5915a81ff017422b40f98a22449a05bc79307bd02ce1ef879b0f3102be0138dea81531a3c37886ca80cf184c303908e807f0a341f28292807b099c123403b80121e5a01cc3f907ea0fbc1f48067007e00ec01c80a9052208a411780af065a00340af800701ae02cc01e8297070a072c50640b380760fd401c83f9045e019c114800d000e035c05483e9052209242699183185a181c61840af807200ec06980f8815300ec06c80f9007100f601d87070e0a0fbc1f486c50d8616141c24039807202bc01f403987f20fa401e803f051200ec1fa83ef007202a414b81fd083a313461a832d18c245e41c380b3195902a601c83f907d200f401f82890076019c2f985f10bd60fbc06c8297194a07f420e841f000e050c26e917b081e127c2208c7d00160034229851d04e60b9201cc3f907d200f401f828907ea00e4196829703fa107c07f403987f20fa401e803f051200ec033870b0e121c1c2f985f10bd60fbc06c80a9052e07f40a1841f000e05cc26e917b081e1104005800d0a3a09cc01c8635016e1a0c0968c9881530fe41f4803d007e0a2420e829703f901fe23d8452807b0fe41f4829100790116348868c807b00ec01f80670e161c2438283fb048a00f461a8c93194a0a1c0fe841d0286127c63e845301161abc8b781bb015100f601d8045007a03fc091841f22f207f4612403d87ea0fa4199832d007614c40338249048a0fec1be80d922de01fc01e4123807603fc20f853103fa323c13a8c9480ff00ec06c80670e121c1c2f985f10bd617941fa83e9094a108426e80ff000e0ccc163807f0186026e33d851c8117160c22b404580ce092401d803f07f60fd41f48045065a022c6188c2502fa026c09181470706107c8b78bdf026206e45e380d3027d026e6188067083a04cc0a2408b87d20fd4196803b007e019c8bc8287230605dc6478c5d01ae137418e81c5037a001a022c03f038e01146188c25186e048c379841d031901161fd803f00ce09241be916f0076036412283f507d20a1c647804501160ccc298803d8272001c21184dd007a103c19e408b80ce091401d80d907f600fc124837d22de0a1c6478045038e1c242f585e502561384045858f08a61abc04d8683226104ae01d841f0a6207141908bd081170fec033824906fa45bc01d80d9038e17ac2f284e10542114c2c74045807e0a1c0338709083a05140c680070d060114045821b04322d640068c048187001c08081388137022c105895f01362182045c9450136212203fc70f0d6101161fd85f307f201fc060403b807e0fe41f48291008a147c01d82970256022c1fa83e9065a096419940b386c20722045c03f07d20fe4148804500760a5c04580b301861c243828c25186a050c05b80a882871c2c3848989147217ec51b40b78e161c243418643149902a60548a550bf62642059c03f00760a5c1f483f9052210740fe80af804e3092045c28b007d00ee022851f07d20fe414880670be617c42f583f5048a092405b808b045208bc8ce84d304c207e40fd80070846068c02384370932144c22980af01660cb409e80db0706062c01d40b38166022c1fc80450a3e019c01f83e9052209240e3837d04b209543078cac8167022c1fa83f9045e02dc022851f0846019c1f48291048a08a413085eb086e134c2f9849908a632643058c748117019c1f483f9052209243838705011602cc0a186c30706460c0bd414387d20fd4059832d011602dc01f83f90522011428f8123025703fc0138c3482471c24382817d050e309461a8c370de602a458185fb136902ce04580b700ce00fc1f483f9052209242f585e5038e0df42c6845701660a1c14f849f18e231fc63e86f302d604aa059cc25186a308c60f8c370ace1bcc095408b816e019c1f483f905220924022851f07ea32946188c850a462f44091832d18ba460c18e8383019e022c6538007027e02cc0c48453051d048e0228ca5190a148c5e880b700ce0fa41fc82910492147c384870707f6071c1be80d1030e329c8b78bef000e115c09f856b2206050a05bc06707d20fe41488249048a1c1c38283fb0be60fd41f7841d016e08a4117826103f207ec89680c10096070c091838923061b0c618817b847208d205bc067007e0fa41fc8291008a02dc013813387ea0fa46128c35031a1a2437981c5186e444c19640b780ce0fa41fc82910492011438483f5194a3214647818d0d061a240e2832d038e0df40c38ca717de15ac11d4045807e0fa41fc829100ce1c1c38285f10bca0fd41f780b7052e05ec114822f001a001c0d18045084214d40998259019e0e1436281cb0391011601f829707d20fe414881810089068e1fd85e507d2076c06781dc830300fc1f483f905221c1414b8a470e1229143858a430e0e06d420e8a290bf230946478c930de632543618587077905ee01f80b7052e0fa41fc829102e6107c0fe8c8f0c2631120b9c3e907f20a44383870507ea291c0e78c25191e324c37980ff192a087c19640b7807e0fa41fc829100ce0fec2f985f10bca0fd4122824902e602dc114822f04c207e40fd80c1225a05ec0d1849b057d05ee1fd85e507d206040ed40b782e6126c033803f07d20fe4148824906b2) (q (ReplayFast.packedGroup 6 0x39213dc049009e1324088427784ee0fb413d4395868a081a05cc3950171071622d845d03891d061a382a9045d075606c874305ae07541e181450a5e1d023a1c0d9079204d40a287418b8a138239fc56b09a1020623d80808e7b09b4134831088c70f2c23140ed875203b239dc7650fc11cd611a87a284c3015413082468e6704b40bd85df0b4605dc365473187a217440a2472f8b4604ca396c1330cfd1c9e13087268e5712f4342472984c618da393c245048e1664055472585560302391c2ad0c691c8613082630931050e2e186c102851c7e1e783c50c9d1c762ab855303751c6e1e383bf0c9d1c661e786d08e2f006c02e86f704120814123839d0e091c3e02e86d30df7006c20c84550bd615442e0859f09760e32374cf1f019e3e2a07ac5bf01e9179613186388b97172c2f240ab8026098405586e90df60822386c059048d1c2e13f82448e03091c122820504121bdc1ce87008df70e7437d47098706065a383c3830d911c1632a82450e030f0437dc2a906211be62d780e48def08241a682048de3003411282048ddf1344376c66d07791bae0068225040d1ba6130801301560d3410446d9898e061a36bc5a707191b5612f83ed07c20a4412146d380ba114a24bc4b90949124e24b85e909251b462e681768d9f1604270454b84920e7c12240f58a9603d2363c4910c6d02561328371048d024e133803d012a024c1d0817f002206c235dc477086a0e3235cc3470d691ade12486b5048904d61e481350b96068a35ac2af073e0c42358c4d1046a1f0a357c51318861452356c019021d1aae31a8637075216b409846a98c7218d4352c4c3030d1a8e263817c8d4315242e3838c8d3b160422a469b85ee0b4234cc54d02e501b623c8452805b00b40364697875a18c409946958ab60d5c0b046938ab605720c2c5cb03091a262c08455000a137a2fbc48b0101166602a82450782091a201c5a10b4e137a01cc0390b310ff601c840286e700e41b940f5807203d2048c03901210e3e01c8966851700e4145438d807217da188c03907f90c3e1c683e1071d049e18883eb061d01ce09380728d0b061c0be82ad0d07097412246818ce21344336c6490fe519ae1b284d08ccf13a414f466591b60474447466189aa162a32fc383048d02660d8809881270154049465d8ad2134232cc4e9080d195e3bf82c08cab0174123464f80ba092203fc05700fd02ae13080aa8c8f006420a464585c607d2321c24d22ed18ee1c1803c8c5b1d8c0f9462b84ce015412246298e2a070a313c059070609221ecc37d04910d2e1a58172838f07940e381c522be1c7c05c83d90295187600080c1017e0ad402745fb835e06941d381128be701742f282488be3032c17a82d48bd7006c20a45e5879a05122eec58501ae137a2ecc71522c5175e0698f468bab3d1c2e9c029204516e627184da8b6b161406b84e08b370c7c1624599874a0a9c1fe45658d9a1592218c6cb0d8a168c21845898d2218122b7c6770d9115b618e820e8acf0c7416045658d2219b22a0c459024914fe2748eb08a7b0bbc1bd45258aaa0572290c0231a5913de1a6822e89e3147c21144e785ee0b4a26bc02319a1134e17e82068963131408844af9d5e03247ca449f9d6203247cb449d81b20b5a247c0271bcd11be3b2840881330264000809488d71c440f944638b9205da227c6c90d8a0f2c08544418d961b0c1d1817a88630ea40bd433581b20b52198c33507c60cc2216c35f2241103e1ac9120881b008c67943fb87f6137a201c5750af617da200c6c902f60f840bb43fb800610621fcc21b00dd0fd6378868e87df13b426743e9863e0f4a1efc2310f450f5e0078437082d0afe15f87fa87ab0534005804e87a70b7c16043bd8d2219ba1bdc36d05a90dce1b9837a876f0b84160437b86f60ff2180c30104110ed633783b383961de21d8c3c903450e1e22f84eb08110da68bb84cf06cb19243b14341884a101219ec3ad02f50c9616e8324867713b41708b3a867313ac14f432f85be0c9688f82c0864713a42674321829a043a173c2f7059d0b9616c824b04110b3e1c082c981aa0b5215fc649099d0a8600d8208853f18fc267429780a603240d38196852700946fe428f847e1fa40e340c3818e030a045c05b011504a62a0812881f7034407d428d801e0c920e6c00f0399037e37f80de85170d348a442898e021a6a05dc1e50175052e0f1814a8293078c0a442758dfe1b6212cc6ff0da1095637f86d6847f1c0c32a423b8f361e3a11cc7910f0508d63c8873e84631e4439442218fa21d3a10fc7d10e79086e3e8872684171fac3da41fd90021f2a0fdc8010f8d077640887ce83b720443d941d98fc61fc20ebc7e30e75073e3fc8724839720243f741c98fba17720e3c7d90bb907163eb85dc83871f542ee41178fa6177205cc1e50171019e3078066820f12cc08b4087810e041a085c705021503b638380ec837b1c248aa411183da0442079c1ed01e501ce0f580728377006c20b418583ce06120dcc4c122cd06d6383914283670d348a540bf83da02fa0d8c1e9036103060f680c0835f07a40d741ad83d206b20d2c1e90365068e0f381dc831b079c0ec41878e1619820c0c70b0cbd05f6385865c82c307ac0b0415d83d605720bdc7070ddd05de38286f882e71c24352416b8e121a8a0afc7090d41) (ReplayFast.packedGroup 6 0x26b406980c71da926b67a780cd1cf926ae4d580d3018e3aa24d5cf25019a39da4c8c99101a6033474049a99d72031c79a499f933e031c0678e8e933f39e40648ef893373e4c0648eac9333181c83c49978c0e40fa4c9c141084a252a4c8cf65018e3b824c7c98f01ae034c77f498f9f5a033c7ab498d931a03340638f10931b39d40698e9c9317262c06680c71ecd262e77180d31d0526064c080d701a63c0a11dc23b06cd26260638eba8cbb13a432e498588d2236e46d912893071f2408b43df80523a9a037c3df00dd26067b380cf1f6925fe4bf80cf01a23e924bfcf0101aa3d024bec21f22511e8610c87a091f713ac27488fa82f305e40d7497b9d960344740497589ca1de24b9c1ad074225c61d5824692df012c02782b5097d25b602480f3009d0886275822092cf1d2440c468b8f461a2c3b9422189d23afa0b8c17104421e024b2c0251e9d258e2c3845692bf0b740fa44fb89f6136a42cc71110b1255e06a8efc92ab2554835861321992556303860d20d9254e73a80cb1e19192e2af864a91f7254c06588fa92a73a1c0688ed08403089417d820092a33a640638f0c929f39ec0678e9092970294025491192223dea4a4cf7f019e3c4a4a3c14101d1251606380cf1d2924fe7d380cf1e8d24f67a180c71d9524ee78f80c71d4524de0638ece924f3ab40638f289247247c859861320c5247e303860d20c9247676680c71e8924460678f0c921f3c5c0678f828c8b0864322490d8c0e3ab22ebc5d72155241e7b680c71dd123ee0638f4891f310ac10e8a7e91e713a402141bf89d60b740df48ef85c613b4477476f8ede03a21b2c3650c8923be074876f0c8923ae388864491d3092c46ec37f048d1f8e3f1804c91b71cd420448d98c0e184c84048d78c12183c87748d5836a1b22237c45908dd23462a48514891b12341c6447580ae11d41c684a108a507a62518474811f07a40f6808e906f114c2e0858c906720cc30588369183049c189837f068a127245fd137099d22ae1e38038825704ac04b41a9802212340d48096911f05fc447447f877e0c4223ac47508fd2256251852d0655223e1d081b091171afc1d181308c0b087430248899106221e4288e449107184430c8e1491030b0408f80e890f336cc6d8835f1b5521de1718e6890eb181c3078e6690cf137443384e090e7181c7214871879a068a430c8611b4a0b7471448678b3e1472432c1f50caf195c3b0427184e209ac188486384960d6432a486185be0b8c6cb485f9c3e186470445ff8eba44440e581f5080e17fc337485d876619c242dc56906be192a42cc2390efd215e0148d8c90ab00a46df48518c263832427c0d905a50a0e1418e0e909b0dfc01e4849804632fa41ec2a705211a2e2af868a9077167c2d384549073008c66548378c32384a419ce430c1a3832417c37f06691c2e125870a9053160434e881d8d42115a40bc23703e520460148db0901f008c66742c986fa0b2228dc0291b6d146628d85e70a3120361c186ca8f27203420487a30f3e1c440ec879303ed2036312862103ee19c4404c1d90ec1201e40386150c12390a403ce4b0c16399a345c68b08a920161b1856b227111fe23f838c900736b40638d908cdb19b4337480186c615ac32547ff805236e23fec0570b021a743d9847f08811fe6229845708b2157c32047f189d213ac6d247b18abe1ec2147c1e5051d1f762d387dc8f5f015c3d7470580ba1c12049c055012502ae1e080aa8d7710cc35d46fb8df6114a3e9c4b90fa50e561a383948edb11e43b6423f818e060a116c4b7047d08ae11683f104550f6602c83d881bf167406f479987561e6233ac5530ce9197e02c865e8fdf036426e469386ae1a4a0a1c3c502851a5e2d68696810f16ac043474184c6080c104800100060034122874105a51fae21584068fcf081400082468fcb001c02580c9019e1f8e1a9815c897f12fc06047df80ba11523eec5150bde12623edc3ad0fb316a409947d788f204923eac30304051f4e25d84148fa3140426e87cf8006105a3e6c3c705520a423e5c0d105a50616002814d14ba061409b42898a8617e414447c78b4604c23e2c34f02060c323e0c2b70f191ede009826f040909d62ce82748f6b098c12142a580ae115211dc23b103108fe152823e851f0a9425b828e8d1f1bcc34747b380ae120422a47b188b211523d7c47b002a01fc22a838f08291eb61a283328f530a9c13e47a78f4e3a7c2758fea8f4f13a42768e9a8f4b0dac16a8005048d1e8612681f28f3b15540b0479b8b4a06923ccc08d0df119d61a8867502d51436283850d07191e5623c84548f27188c338479188aa12e422b478f8db61b223c6c4bd030d1e2e28191268f1305a4161402d805a039a3c3c4e907791e1617b867e8f07035416a834505ad0cae2f085e306551dfe16e877783ee0b0c1258359048d1ae61df82090d72081a3bac435082d1a8625c840309c21a8426f477389d613423b8c24d225207dc3b7c1d70ec11db603685c108a91d6e36d86c90d8a0f3c085475986b2192a3abc25303e51d56275864a8ea70bdc103475180a2012c00682288e9f002c025474b86b20b0a3a3c4eb0c811d0e0138b4c8e4b092c0fb4661897e1c92017c21f0eca03a401784068c0b10ac34884070e761812264c01304de082222ec59f0b7e198222dc18f0b4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x298432f90d886370c6c18f904e8caf195c4af445f870e117c305860714dd263e0148a9c88bf2b9c275806f05ba220422f8a2e870f0e1c305898e870f2bcc4f88ae715ee1e8c1c38a2f8c0e28ba57bc06f15ce001442c4af59e56033c7ca4af38c162712550c0250052364a53cc0290db925ee80e80cb1d4d24f649e80cb12f5253e014894e94d329e45504a0f941e29a2578c0271cad2bb657680cd01a63a22576cf6b018e3b9a573cae700522b9c0128ae98c0e3802573c607141a181c56d4ae19e62031c75a4adf9d62031c7964ad5804a2e32552cef1018e3dca543cea101923e2251ecf9b01923ad250fcaa51f21251675380c91f1d01be03789450c0e02ba4a2c6071fa924de74b80c71e1501be303806e853f3c8c068901c80df28f449b84eb128a01bc14f8a1f005200143068ad501a22a1c79c4ad598b641943938d7c959b42840688f5c943f00143068a1e926f181c49b4a7b804e365a49dc93b01a2032c73b4937853e1b7401487218e423a140658f468e43034449b46dda046032c757429f8c0e0a7a172c0271c190a7e4a28a3d053e13ac03780050c1a287c1728a90853f181c14f46999e3a031c750429f95aa0af44a28163147a133456f81190a460c7c06d83310c121834014800507fe404c82e8acd08d20a7c01084e309d2340482c8c43060e19f433f86eb02e61a6436e85ef0e4229ea56fca0d15b52b7676e80c71eb92b6e75780c71e552b564a28a3d000a2b54275806f0c0e328c6c487270c1a424a56acad500522b660128e0495ab2b44569c0271b86031c6d34ad19d66031c7974945928a181c48780291fa92abe7e180d5216d25163038944943f2b34809493f927e034450f494595a228f44a280050c1626645578523067211a40148acc955f2a0c0138aae945f3ec481f80cf145d26663068609000a266484a8f9f1526161c291845508b20ce2568d05b1f86033c0148f72928b181c4a24a79819603547464a7794f23b3c0648fa6928b2514257802914ed26d62af89b4959b30bc3938d7295872aac7004abd803e340255dc4e9057d2ae6010802519812ade00f8df2956b00946f94ab39d56031c793430184be0c02558cdbb018e367a557cf951c02033c5554aad803e33a2555c0251e552a960648eaa95473cd40678f9c80df000c0374aa19d4603247c54a9f8a4622fc2cd4a9d9f1e035480e4a9b9ef203547e44a959e36033c7c34a939f3e033c79c4a91804e385253aca75019e03447d44a8b951603440638ed2951f365c0638db2951b009c6ca80c71b612a2e7a580cb1d152a264a28a76950f2f3c3938d62950736fc0678dd6930b009c6d142e5800600142758027150601be4c282e500dd2a0e5d287271aa52a060138daa94f3032c06a8e9494ef3a140648f0494eb3c2406a8f4a94e7009c6e74a1d804e36da4e2c9c501a228724e3c9c701a2032c73f4a6fa14203547d84a6d86aa05ca535c0271bc929a677280c71ed1299e0138e3e94c7008c6844a618c1a182c8394a5f99fa007c6fd4a578cfa1f6e3ed867a94ab13bc7b44a538d8629461e28176949b00a47574a4b8b5a1262524c303041125fe014897e947b28f4303904b148f009c7284a45804e38823ffc0270ffd14d62f185ef0a6a108a521c3510d3128f63038a388b73102421085b8947700a48094a3981a6276c51bcf2b146b009c6df4a3380523e52518c60b132e28be0148f5c945b00a47034a29805237d2512cf77004a39c2485c19d1215288e3bc81cb0779253e4a780d1019603547394a1b804e40724a9c37902ed25464a980d112a1244648880d11435288671280272041287e06a8f04943b3bfc06a89c494373bd406a8910942f009c79145d78bae03647b449b588b21f7a2a2c9b51e31082e10580cf01a63eda105cf0501ae3da20cfc21912bd00be27982e105861e043bc821f0eca00bc0e5912901d203ac20384090cde067c2a284ad04151cd639a91288e8b009c72780d31b79082e1a1814908da082c3a24a159d7a031c79c4a119e72034c8414a0f819a034c7424a0d804e282e6d180c71b7d282675380c71e45281e0138dc6940b0e741864a03804e3652500c8d721e127f630390f693f30e840d649f78c26437a3d5c0251bfd10be3d5842e891b121c24649f585c613cc46dc46111b527ce2798eba93e3182c4cc49ef871a0ff427f84da932f182c4cb44ef804a3942214c42909de101a4f6c0251bf527ae7bc80c91d2d27a61ac8fc91ace0d7c01e8fc6858b1184204417182e20b123f2c7e50099279e3088619211927960148eac93c7161c22a49e1805240f2406c7190b0e20324efc25300df11a40ce806f081107a60f4857d0aee11d24eec0292039220619c84090f4608d411c8880857f148c18f82bf00891fee32487fa933318344cc49cf8052273a0f4c45703d211524edc02513b300a470049d7804a380a4eac0291ef1274e00287650c921ec620487b109a127460148fcc939f00946fc49c38c0e404a3ccc7990325253e4e1894e939b13b426846a383021a8c4e5c2b9056e01324e3cf3f018e3b1a4e2cf3f019e3e8a4e1c0c9018e3bea4abc9c301a2255a4e1cf3d019e3e824bfc97f01ae034c06c8efa9383270406580d51d2527067d180c91d8d26f684d80d51f5926d60678f8493633c3c0678f7c931326c4069898893633cdc0668e78935b) (ReplayFast.packedGroup 6 0x3f5216dcaa3019e2832136cf0b019e3de20e2cf15019e3e020e0c1c1005209b42fa806f0f5607061ff81c504da17d40e0846505b6033c23384eb01ba01bc00180050c7e107425084a30e920c744de8027174221d43938d5112e6067434580230aee333c1c68155009e012c11184be88cf01bc0138e6088cb071413681c10bea01bc16d80c714210b6e037846c838317d403783ff000a3ca44938c291856309c6ff80cf0e4e3e4c31f8d7115ce1284251816d0fbe12642d686c912a61b0a0b6c19d09d6157c2bb8773071a1ef43dc85370e9a1394888801f02da44a4073840903820b6c0a4846508ce45aa345c7df09321f742d689090d861c6c0bb4293985e1c0482a426d838a09b43458119057a037406d802900de00144cc82930c7e184c57984a32022405c2c38abb0f83294c80a426d8d1601bc014826c8e6f128c529426d82320af4001826d0e6e058c06d8a930c26405c8078abb15e6405418386db040e19fc33d850b14d91cde3098a8684db0af4757905520b6414c257901301920c7c2918abb06be185c82c913920ba310c36d855f04da1b0c36483c507091a2e0e2806f000600144d484eb15061f040e486130c7e183c20e84a109461a2c0138e191722386c18e87370abe15dc3b9838d0f8608e40118567145e330c16c806102aa0824088804a8e6f001422a8a5308b2385c2048737076d1a2e0138e1283932a44275800503921f0c34547c1819e13ac0378003000a2a4c5518af50c2618fc6078af31be6107425084a30e6a15dc224838d003e2b340aa804f00961f04111863704de030239ac7b308aa294c6b58459202a1024170873495f3454c0b74af5888601bc002901306be00bc30b905920ba1b6c31f84a314a6112431c863304d21e32529c6db14a61e3a31fc4eb08a6115c22c855f0c7d2a8e7c486131f292a4e82a861320212a0e4d480dd057a036c0b18a0d146b28d43098a15804e36c2506caf513ef184c78e49a98d3228343098a8c8fd71b6c33f46998d32184c56d4749804e39922fac0050e02098c1f383f705220912236c0271b7910a60138dc8839308e43098027150610b473541c583de01bc0e281c900522a4a213d07d0c26439a0edc9f720ed07260e2806f0c3218440148a14838b07bc03785f51526071404780271c85071603789a909d61b4483a8aa320fa41dc61e8c3f14c22be43e187a30ee61fac20384090852157c2b08563084e070c0e481db0e9211b40ce81c50f02087c89480e705b605220e2c31d22420edc0e24af9a0fa0c7411c80230ace0edc68382d920f61bac36d867f0cf62b762a981728da313ac03786170c261c2c86f90e721d2033c7d8842d06be1e0401787650c9243942038773099e1b6c212855f0a3e1b0c3c78423078a1b424d4cadd0c2626a2549d03f207a184c519900a8beb01bc00286190c2217d42758a151526023c7b78c97019e1c9c7de8d850ad2118431fc63f0ee52a4e27586110c32424c4f38a930ad21dcc3dc87c3222208e4204856708c20b642648d78942b415404790128beb184430c8a15011e17d2517ce191a8a28bc2b345f580de17d23e4cec1018e3cea2facf6f018e3bb2047c0050e02023c2fa86848d8f0d8c39f81fda26e44820e2d07b06b21e3a08bc5270f9207f40e280cf17ea2fcc08b41c597aa2f5c0e245ed9f1e033c791408f87fe000c002870104c617b42fa808f0d8d2bde670801f1b412bce80c860f20252b9e82b860f20a92b365a6870119e925d64ba80e895872b0c843860f21052b0e30b861321ed2abe2d18632953b21d47304a6f8c2e184c87f4a61a0fe183c83c4a3b9476185430890fe9477438c30790de9467306c3808fcc9463376c3078dd68353099c0d44a2f85b21322106c20d0581200616e84eb100128460138da0937b009c6ea4701800600141318700923f009c6e248e98b5614523f0c01f1a091dbe745860f1d091dae3b586150c1e3d723b5cf630c223dd2385c6130c323d72343c5530a2918960bb86c28c0710ac4d245d78ede07d222fcf6101a24292037c5d70052175c03780d901a6117c0138db28baf01bc06c80d308be3c7c105c0251be901be30389bd08be082c573806f0c0603444ed85d68c3f1c2c0f94603800a408c85590b7215e13ac10c89d30ec61dac3f0891f03e6092c30f8625048a180c19c827f0d0e083a2ebc16301ba001406d8f6d0bae3cac10c84eb0c12274c7ba87630c1a07cc4748f38937b181c4de802908be182c56649bd8c1640fa431d0230b73009c71344ef804e387a22fcae700de001416e845f01a613bc18d86090f46181c4318ac30b7226d60148f748b73160434e845708b216e24ccc0251c01218e3038a308eef181c87444ef88be133430686071476284222fc06f15ce0b7422f831b0f861e8c30384ef0ba6412c87a90ed063a086432b45d389d613444da840889df181c305899721ae439c275831d08121894192445f8c1a181c54890128637001438882390eed082e10580d701a6117c3038a3284170c6c105860709dd117e3038f04870f1c4411c81f710c60b0a105c60704150c6e18d844315ce01bc00284eb13a61d8c3c08607070e1dfc49f8aaf0a460ce431281f30ba603547ca82191f710e1e303860d15ce2664849431b95ce01bc1c3845f0636182c4de431b8232037415e80db06360c9412586090c16)) (q (ReplayFast.packedGroup 6 0x344149856193c23d6a149c6111ede00a414945458d361d4c1e3834706650f7e0348561019615141ef8611149915162a289c68ac301a42b08119018e29ec49d45618ac201a44ee861114f115860348f3f0a8b18443904527884e01a403780050a4e034406a88dd06fe092c2b085ed0bea06f427585450c3e1f0c2e984cf0a463eca30fc71113aa45dc0f98f9704323eea2a2c9c50a8a1c442e945ed9f5e18447de45619382184453b4527884e01a403785610ac617d42938f8b0b37009c6e54527819e0e0c32f81bd0496166c4c785d30e22149a2e9c4eb0f861e8c222c773088a10222cdcf3f0c223d1a2b1d09f0c2242ca2b0c94f14d1151648891771e0d149e014902522ee2a6a257c6110c2a42e2132c26506de091a24fc6390c660acc36c878d0a6a061a213c427093e00a455a449f8c26276a236c029204104ae3d9848104de04ac2644427884e03442368a151e3911b60688613146d119630986171ee9109e034842707a2401a213c61310c50f460138e088767008c662431b8db609b63c786c50d52042e1f2810a83830bdc26441178c3203de3089064812f247406880cb1d0501a60348029012e01a408b802f01ee09b410c8167804e393207bc069005e009c72a409780d2045c01780970bea123a04bc06f005e1d14034c06f005e045c03480dd057a0ffc002809703de0b7418d904f2092412c82387f50c22183c0b3903920a2413404a81bd0db60d6407b82c306121de41f8875d0e4a1aa204bc06f005e025c08bc117005e07040e2435b85b20b6e36d80f6839319ec3758adc838b009c70741c1822e00bc0b6c613148d059e27983bc825f288c1db4117805e40340178613209503be240863880d301a4014802f13da01a2074c267007a1ecc24086bf0c71025e61090490e023f3a034c02f15da01a44c68a0f13562644309821904da2622034c02f00de262c50786130bea2622017c02f005203a407784eb005e000c002812f05ba045c18e8567064a1e04125821f0eca19244e9826d01d610243b98219033601a422c8445012e35fa08bc2dd09d6045c18d87c30f461dcc26785d30812101c2b085630ad214ec256852718f231ec4c1411785ba13ac18d87c30f461dcc26785d30812101c29d85b30b2212b408b8f61019e3eca097c0ef005e07040b6831d038a072406e82bd02c6036c27583ff0cc60b841db8519024e1e0452c821f0c9204bc075877302ce25620e4c02f01d203bc01384eb0d8e03740e0806f000a07241ad863f1bd237b46f884a305b50d6e03780051fea3fc47fc81bd0db60d6489087810eca19242048407099e1164212851f0c661cac21141c989d61b1c2b486110ee63ffc80090050f8606f411c840e838b00bc0e080ef02da0c744a481c50a8a0b841db83b30f0d07160e0890f00de071407780e909d603740028611136218fc30784a305b62a52074c0ef005e070401484eb000600141ad82dd03920c742b383250f021de4125821f0eca1d7407580e90812101c4af819b00d2050422c84250422085c10c8097009e32ca0e4c3d10432072484543d189d606fc4af87630c92274c3b98445084d0d6e0e4820f804e377a0e4c61303921864368416d804e37ba077c02f01de05b4107802904da08640138ab084db0014136912106b2091c124824b04fe0cee0f987670ad909b63bd87790ed21d7430f856c841f00bc0148ad3005d05b6014826d02da083c5464337868e0cb217fc3d102ed083e18e842d0c261dec3bc89070ed21d7410c8817041d09b601487c90c262a920b6c029133e184c54440ef805e07040148027100500be0e0816d01de13ac017826d05ba220418d87c30f461dcc26785d30a461114821426d89d601bc7ec8fd3063e148c267833b0f761f0c7eb87f70472166c1ac81bd1fb61a3c7ea402f81de13ac0b6806f005e0b7418d87c30f461dcc26785d30812101c2af851f088a10942f69043207a40ec2118801066e411482086db14a61734361402f81de13ac06e816d03820af4037800504da3f647e98fd51fa2183c7ed8611146618fc25182db1fae0b841de802f0fe625f44f442db87fe001436d81bd06b203dc16c864b14a503be0b681c101de0bfc56c831f0a460b6c40280251c0e1194012835b13ad119629184e9117e0fa21adc06f1bfe148c18f86db037a0d642cd91390ef6157c3fb83f50d850b6e291831f00de266c2578a1f0c1e2aec51e849f037a0d64308913905b6251217fc06f13d63f647e98fd51fa20c7c2918abb100a18447eb8fdb146606f41ac913905b7157c39b80fe837b00143ad824881df05b40e082bd00de0ffc0018005126e2b444938adb1566183c19b8adf15c2025436d82db0c22282400f80ef018e336c07b830907e2020c1a6834f0d5218ac13d40f78cfe19ec41d868681df39dc5e28ce90db6000c1ad80ef01ee0bfc33c81bd06bb013c02582b504510d6e36d8003000a19fc33d80f10a1605cc0f483f106aa09ec354433789d20b7c1de831b0fe90b6e6c980c71b5d0a6e18f8523167505b60b68257956a00943098e0082db070403780050d3213ac16d846505ba200423689d30c7e1d8c3c084a10946257c0fb82c305820cdc14d835f06ba0d6c8088c0d1822303c80c8df322c61cd48ae816d04ad11b6275846d0e93402c345c611202511b642d84678c2640fa232cfc70c26) (ReplayFast.packedGroup 6 0x1052450c6cf0b02001422b41db93e2076a3a8c00b021d079e3a88ad503cd1d4601481e783ce1d4241fc0cb05391d464a28b868e87098c102465785be219224ec37f05ad11ae1bf849c87ef182c51d43f388d619120f5c987107e00cc45041e787e6079c0f543f387e6009c49f43f38e862e321f3c2dd0cad07b623c841483d70fcc0f683f703d61d420f3c3f303ce0f9c0f5841f027204f4068832c928b009c0128bc4927f008c5a24743803e1d0a49ec5090a1e0e3249dc2af045d24de2d38516925b0bdc33e41358036088c09a8050900703641e188029103153c0ae46b5803644ac35a8208825b04b40bd85750b5222022a7c54f0aaa137245fc555117d202e2a485a90719051e1e4813b028d16b61d48130831b202c09d818c8ae3105428a44938972124424985ad0c6907760e181dd0ae1176e2ed810682eb05d40a241ad835a002c4804927856209ca48fc3bf0665247600282d492230aac12242278016089a3eec4cb0fb9243e12d822304091ce60e787388f930bdc3e4433787920cda09ac2b10409042616380e31102042409a819289ff13fc26f447f868a11fa484c4ed05c225d41db46b189da1ac489448ab868a23744559112920f1b6c3c786c50b86167c2c54901821a044c2d581a491f7008c69348bf820605723c4c78909a1220606c84de8b1f1684224858e90c70004122485b80ba091240ec2f704051eb624e87ad0669063e02c8971031d205e29f902b206613b4752453f902e14fc754481789e613ac826480d864e0d3c09b480b81aa03440c64809800a444a401c3c905ad200612f82468b6316c40d247dd857203023e4c6b905a91efe33f86790aae1ec61a881728f5718dc31983ad0ef716a4098476f903a115207ac0f5082d1d9e0128f1c8d3f1a7c2ad813b02720f2419647458f2245cc22b40f5883203d426f47378b820e3236bc417082a152436b473585020a14825472b89d227ca2b0c5610dd11c9e1838206820b1e442d784988113022408286f88e4b36540058cc2851f1c0c14741db8e42076a391c60d14dd0c0600b83008e43182c4f34201802e0802058c00f01611c0602d89e28dd3016c4b1426580b209921e6c3cd05211a660d3818e84af095c34c46dd855e0eb413c46d189d6366a34cc025139e00a4347c6111c010e7e1cf83848a4f1b6c36142578052095c293805d005e00940108ddd0d1e001a293c05d005e009401080071982002c0048d930a4e350a347c00d19811a361318c428d0f181c709452789d60b742939128870f13a41c3467380aa1c9a325c0291be50e1e02e82df070e19163e187a30f6118b60138e4a8c3f3f6c0138df08bdb1554027412b80060014095458d84c6151636d86348a4f075c10f8761093f1e043bf44318d9a092c31c43f58fee0fd2213c80b0d190da636d863886cf44fc1b343399aca03246ad41d19cda184472540ef8c0e417204bc26701dd023e30790da805f0014266806f005e109c047809706d20ce431f84a309421a140e8820b0862009c71644318c1e218a19cc4cd000a109c19c88dd22260a9c1bf809709d60374017808f06d218fc20e84210946128438c829101061b2c36283e107ce1c6c2af857705a21dcc1c682d906261ee4339867709ca251c2ae433981aa03442668427012e023c03780050c7e128c293833908b2127c218433989d60ce4204879f0f7e15142918ef70e7e3cc22a2d0610e7e3e62293c4cd011e001404b863f0946035406884eb005e109c03784310a8a127c22c83390812148c3cf85270f7e1cfc48f449f8fbe127c2d1858c8a8b034451280290c1e3dca105d0270c1e408a0e8c0050c7e13ac06e8545041607442e989d30fe617b40138e2910c20ef471145ed804e38aa2e9c0271bc1158640686268a8b001431f84eb01ba0ffc8108fc91bea02540748d6d004a3c7c37480cf033a06b40e88519024e4094171890083a3294c36d81d088db1b6c31943698bea01bc002863f14420da4218cae7004e2a721b4c0d10006001446e837f2226096c2a28719052210c438d82d08417009c712409780d2025c10580d101960da422fceaf0c1e3ad2105c20b00522a2c307872084171b743079026812f01a4213808f08be01bc002820b019623741bf824b012e06f45508951127624f447d821913a618b204bc9e5012d082e034846d005201a4105846d9276009c547445f80de17d404b845f0196279222fc46d012d023e034808f08be03442b0876b0ba6183c4ed45d3805241122b1cff90c1e3fca2b0c069011e117c06886110ed61854014905c8a4f29d4307893e88bf12bc853860f21410f7e3078edc86d300a43b7408f884e01a403783ff000a149c0b183df01ba023c2b180d111ba0dfc889824b054e158413381bd12e6146427585d30bda0da40148f591ac2117c7af8219033a1a44471892d06aa08a21b4d0431e46410429183688bdb274478745d389d615a43b987b92222102423086111ac600a46b945618ac218447b7802920a9158e04780dd02c6036c2b185ed0ba642947f190a3213a4074171821903ea20243c345d38ba6184438890b51fca408c32290ae8bdb001404a84eb037a1b6c1bc82931fc6427480e82190bda091439186a88bdb3144001824b04ba099c0f98043062235ec3b184250856067410d8d0f00d6054c4a542938c22218a047c08f0ac6))) (q (q (ReplayFast.packedGroup 6 0x155c08f41fb8b4217048ac41218ab61a4c09f85c5071902ee1b487eb0db619e431a8a0d073a0d4418487b10e3a02ea08fc1fb0242047c44d8899111a078444e41fb8cca07ec2dd811d080622b445788b10dfa129c2de41fb92ba256c4b081e18b6e129c37f85bc81b7036c89d40bb8b42130c0c382b7040a1edc00080b38922161c50040638db619e43f5835102e61fac36d8679060a283436d86790a9a155c2ad853706d2168431a84c30c36198c35381430d8a223c0c38295056e0ab415c81e1141202cc56789ff119e26fc43f8933067e00dc031839701c22baa059c6ff04b2204c40a881903f6457c27a80bb112623b447288f703c60e6419f80b3077624d205dc0e1117222a441288a700c612d405d41e19612078458589fb136e28fc46389290dfe0e6419f83bb0bb2037a506c35113fb05cc2f08a52860b27f43f582f9060a0da436d8635098619e452985a1071a156c2ab854d016a46240a186c50636162c2268a009413165c2ca89329403061c1f2868507090c6e2d0818b02fe161c08780110921050e0a1831a93fb0da436d8635098619e4395c5e10e551ec636d86790f621faa4f9c5c10aee12841c6485d90ba0b0a4eac43f0376155402545dd88d622ac41742c980b20df41ec82c9048d0bb617682f3062115be2c285dd059e0e042b7418d8b8a0632323c58108a109466a082511bd101b623c806d0eda191a39fc6070c1e3bba335c56b15f21cfa218c9d5086219aa323d1270c8e12ec49e466b8cd645da45fc34f117d27c64f786731e3927be3098f2a8257015c009812b000d02ae01e80ab0c5526761bc831092a71d0c2178728923b0044009830891670dfc48e9112914b128c2508019127a228c35d8418913f05344184841800a00044a9408780b2021c00344039166048444f421d843a100a418c001009507860f281e110611cae0b983f1030d0d5e2ad835702e506b61028203002e06b2019c99d114a00cc42042218e56088484249ed9d923b442748ec4874f1afc3974089874e0222475c2e3077a086447587f493d744a433882350fe927a6238838c93cf009c66146758aa619d41a582d289bf140426f49478942251a496c4e7069624b2178c2f106f5279629689e389fa0e324eac4ed05c61a024c6c0cb00320bd44ea448784de121c1b4474b8d7e26320cdc0eb03361d2c0cb45cf8b9e21c24f0c14d026d264602b899093bb0be416949db805e33f24ebc2f505aa275635c82d293a7131431b45598ab215542f785e7082e12420f4c05703d111fe1ce847e93a3170425c838c938f096c18883c5079e092235bc2a907e20f9435b49c58a66128c21149c185c2288c2b349ab86fe1be616a89ab05ad0e8600180051335022e2e7808a832306640c883a10df126f602d85830edd26ae1a2864f0caa1c6c01c49a9868a0cb41f0830a932b0b1c2274727802e1c9a4a1c0591283098c3a18247048a082437b82a9133d235e1a9822e9147006420a8417097224f244bc40b029a02c409a84c500ea03023c1c05d1051069e02981a7052e225c0c8408780b217742c2865f0706021c0cb470991ae27f4500462980b6161c38445fb8bf6043a1fdc58109bd0b2606a82d50f0600e20d8c05922fe22ac164415d868e0c4207ec0cf14e103961f183e101fa057407281b1007605821eec3770d960f2c16b43db87120c3c1e0824483cf13f41fd41c783ce139a0a5c1c707b60f7405cc0b9029517e61aa8310873714148c44275873609d22dec1e10b3a18a406f442f856e1b62144c5f9085e0a22255c0030829077e2e28144813b077c255809d0b7a01f2195c5330655225e1e181a28237225c08d88a70242228a08dc11b023a265244bc943112e047c4a0416b82d608ac11782af18851cd66fd87352019267e1ce83c10621266e0368795071e07b24ccc4f907191c1e2c38706932311ec37d498f89760e324c6c4d50cfd262e49e84169313009c70c4147828e05123d3c7a71fce3ff42798e9c9307009c70e497d8aee1152395c72b20d213b475b4221844241ba201c40305ba0b8c85844039dd60b7c76540bb806a02ea1d5c633056609ca0d6c3ed07e20c3207ac0cd0032140c07a41098b0a45fc08482ce80ef0014000814d021a01dc1d581ac86df04e409f85550805063e1b7818e92eb17d414e4971818e053409c496392c6345c1718cdc92c70b7c16e8ce492b3330c02a8cae92a7140407a495181960b5a3e4c3eb069a240207ac0f509b9079e0f387c881eb079c07a46d783ce1b5a49ec1e71279202e0f3880a8e8b079c3a2476f83ce1dba455c1e7115511fe0f3847e8d6b079c35a448d83ce1232339c1e70ce5253e0f389ee83d3079c0f4482983ce20a223ac1e708e909c60f382708a1b079c28647af83ce1eba39ec1e70e791ae60f386b88d43079c35046b783ce1ada382c1e70e0902ae0f380aa8e2f079c38b470f83ce1c3a35dc1e70d751bee0f386fa8073079c01c43fd83ce0ff21b9c1e706e502460f38090871f079c1c7494b83ce45ca145c1e705150e360f3838c8623079c188494788e2251c4a4c00108a5251e2198471082925160f384790832104c000843508661db43ca838d0b4618cc31c82b30db1244600491688e6f0304088891088070d240b041a183ce034c00784370a62108c0d08417059a100c25c84f90e6d24fe23c806d0002) (ReplayFast.packedGroup 6 0x15944ca439f810a12c20b0c3ad0c621ea2056c34f015a0582016c235033a00b21cec0530d310bae0c6831105d60c9c16943998f22115423e838c872f1bd423d84d90fbd0e16277901c86cf37d400f8cf686cb0d940148ab886cb0d946d7802319750d96013802515590d2e0148a1c867f181c30490fa863700a46d94305804e412a078c0f101610bfe3488523063e109c1f442f1804e3972165c31d07cd0b1e7d580cf1ea10ae618e865685670d944e642b180523d32151c02912ad0a6618e82190cad0a563c480ea851f00946fb4123822603140648122851700bc4c042898ae60e32110c4e300620882142c67b0cfe154c1a54275804e382a12ac005027508ee359823b04a909ce00b80cb13ad069e06481a684e3241c01840b98cc602e2136c25f138d09ae27689c082d70d540b540bb896602ea134c00f13a9096606b89bc84a30344406422d81aa0a620f5c44307ed07962e0858e83c7003448741e186d620020c6c0cb05e106261d183a68297168c44541438ba20bfa09ec5f7091609bc3db842f0c6d04a6006829c8243006c4a985ea823f0f74312411d800e012c02b861c82370b746f54111807e0aac2cc8290821f0944126824f1aa1042e12682531c25041e26589d281c33dc47e090d104ae43ca06dc8551c0102ee2a18288817327b427684f3212d02de37189268167142c01840a39c8a027e013903e80c70d9c05b403180c600c43f586db0cf20d44059409d8b8a0f0c0c4814480fb017c00340518b92294201cc5270b92294a01bc6c90b861b1201ac4b913a2252c2934033932a113c1df832c80631b6c31987eb00c60e9433c83510c36198c353817306ae290c3df85ef0bc214dc05d803901b6042c090807d090222843748123022200c401a805104da063452982ff02ee1b041f2871f079609cc09e811b060e00dc01981eb10f20a1473c8d5f033a3be201bcce71962067466c403585161c7c6054031824608440288031006a078c01b80a3013a041c05c85b7094e047c04f88848173249405c8afe813f078c2db811f1272293c2cb80e1013e052a083c931163e02e6094896701bd027643d892b16222c1c57784b50dfe0272051c037067e17f40838d2919de344c68e87ed04ae46440a44035828612d401a88911192232c46388c30e0602762db85bc806b12d40f2803511a623340f088c4806b00d425a85fd0bb500c60918031028622dc45e88b9117622d40f2822c80fb1fac36d867906a2018c1d281210bde179c0878491078a09c2018c1e3024609643988031158e21ac5628abf1592289c4b487030b3a01f2018c59701c200c44378acb15ae2b04515896b0dfe01f61dc811d013900c6381803110a621a441a84a90772028c43681e30b6e047403e403185460cfc018894d096e02e212cc82d1232244c48b891b045a2452085c7eb0db619e41a880bb02e61784528810a845b12dc0f0c5b704b1042e36d863300c61fac3c2867914860d4405d803902e617842f383a50d9209ac240864f021609ca0c6c26d03c2210c4d389a3134a26842ce818c83c3078413484b50dfe09d42de88150fd208b44dd85b7135d0786423884503c2212a136c8e111be20ac47188e511ce16dc25381e5023d09ae3f7858b132a45fa134c9b9137e26cc4e48597031b16dc1474143904a207c411882103c2209a06dc6db0f7e1fac33c8a4306ae0d440b9863301b61b24224810f0fde0634227917e821f1fac03183a50db619e41a88121038609bc48e808d0612462408780c90319036e05d86db0cf21fac1a881730bc2294205dc6db0cf21fac1a881730bc217bc2f387bf148618cc03186c50a4e09ac0a180bb089207ec3e8849081771fac36d867906a2018c3198a4302e6179c2f086c50a4e1efc135814306ae036c1f2826904ba0abc158839f00a21fbc17c82cb0b1644f422680ba81b71fac36d867906a2018c3198a4302e6179c2f086c50a4e1efc135814306ae0e94188847f06f20f0c1bb813d04e6048418381ff0386228406d426b8a4e1b6c36287eb00c60e9433c83510b0e0e041b9812104d6070a0a1c481028646242c542598a72047e37f8595023d070e2f385ef0921063636486c50b86162c2f3817283170acc0c3417f8b42162c2f1849082870e94137827106ee0c2208fc1c30e2a096201cc3cf007102ce15981870bde05ca031c7eb0db619e41a8817306d2047c29387eb0db61b141ce86350986018c00282cb03162802031c6db0cf2155c2ad85e106d2047c29385a10d8a018c26686350fd602cc17c878507020ddc2c582ed090211e422682b70572014405dc01d000d02ce36d86790aae0da408f85270fd61b141ce806306a202ec000891d0166048605a81bb061102ce1b485a10db618d426180b2817717842d0839d099a18d4261835101760c2410282b706e644ec2c540bb8ab617842d080bb0b1612042fd411f8db619e40a183690db618d4261872b14a502ee2bf817f071a156c08740638db609b436d867906ae018c36d863506d2130c05d83e5030d02ee3f582f9073a1b6c33c863506d20d4418882ad13fa130c2d080bb031605fc356831a81770e14500862b000200142fd40638fd61b6c33c863500c6147c1b484c306a2186c3538a0d0b421b0444780bb0fde0b1c165838106fe0ddc090818d027a07ec08f8f690c263cda08fc1730a6e)) (q (ReplayFast.packedGroup 6 0x63417c834313ba24041bb834905f50fce017818305a213ac2158219004e042c1f9442b89d6009c6a789df1cb10b464c280270c263652127c0310db619d433d82f9049e0a0e2ef857714a5093e36d80310a2a23442f785e10876294c211844906d2062c319404389d60674021806b1326039a0f4c763093d06f6007899a82cf01740b34159818e0102004c4fb03d20564004859d02cf26ac1bf88dd2226032c153829101060f8438d854305a206f4189400982b211fc0b387af049e114c20e8a4708fe00fc10c87af050600241158987004e38c42158cca8013002488687fe849f1164240864721064314877806f049e0ee447c8d2c8c8f120446c447f88061ffa0acc15903d301742ce415983d211fc22a8453094210744f98a4502b216762ce8a4682b31cdc0b38219004e1cec2b281590e9d180e3d0911d0859167601386131c1d11fe522847f21da43d410c82cb00523b945078023030634b223fca450e76059c013859d0c0611e423f46038432431c16580291daa26b40c1459d843201a40c185659caa0b2c6ce4521894615f407f447f8c0e393a0f4c7af0c8e114c522841d03d21d1403483b90f1214820f4c7af03d217bc074868508fe08ac2b28219004e38c4728859d0c06332a3c4c61314c51d16862861320d1191e240847f0e7515960118d2888ff0ee42d8847e89f713ec323869d0842159227dc4fb0e5a00143a2472d8d9e1cb4296852908e51d1627d82a50b020b3422b879109ff108426d883b0b5e112e2258364854b16040f487fd0f660a942f0875089f71604166807b09f61ddc00080050d9e13fc20f852d071a10843a284508eef160427d84570f221084251894e89f714a427d475182ee0f841e288d4825b034c3c1411f800215241ee82cd0842107c29687ad08a2047c1b68473025a202c282c5050e8b13142ed83648e77009c41c472d87f61b3c2c0852d0e591cd618e88648e5f009c408472d880216a42ad472b804e2152389c71d0cc9013e21b804e874f0e9c38987f48723199438a871c80c70e44031471d8c223e5238ac6650e07184437f43fd81a60ff2280c50107ad1bfe0138dd68dfb00dc0bb46f580aa07c2235c37b105e265423546ad8d5a1272376c0c70c011b9e0148a808d8310941c5c58907150f261e4858903051afe0138dd08d6700a477c46ad86fe22ac16a45cb804e3732097c4ed05c204ba09bc1370b9604ea023c307188602d402381228d3326342f8404f801e0f540278155085d19e609283d7112e08fa336c5ef092912fe007843707ae0494217852b04d215542118075026a12fa32cc4370cb1048e00d851102462c3a331c42507a9162644f858907a9196644f83d50792162615a834704510f260c1800b071729744f0853302e90cce32c873b0b110bee0a68332840329744b883c9065a0bec03b820083130bdc2738335050a0efc0c486bf0dce1d041c54071802e0bd43314049801625c40a6823f14ba0f2402489a9065a04341f8807112d9129625284228ccb29cc7c74663909e1ae419a465794ba25c41e4832d0c4b0bec37545fd80de001a27fc57509fd10f621f843c889f20bc1bf846b0cee113a2fcc4550f22292a2ebc2dd0bad176e3f1804a8aa315542a8804a8b5f126424a850109f21d1422040798b5e01e40d245d989aa23420dcc1b90c71046e08d8da28b8f007c6ff45c5804e36d22e1c147027116c6017806f00d242a2263c45d0b3e451409f4279875a09e439787de875f0ebc2d8441387da0a421d1c3a30fb10a1e25e84c7127d079e20981e683031e3449f818085071cd414382828b7b034c59945bb8bbe178428b4565800a1b3a26cc4fd05120e3422a84d9000a1382209c4f9086a104a0f3c9470aca0a2425181e68b33169c4cc43518b3205cc1f583510e59166633e85990cf116de27c82888b3b393c3288e4c8b330ea4099444b8946112c224848108e610ec3b784db000615544b7459785421bdc50245958a92278a2c7c58f0a5a14a429c84a108362794209458f8a5a14a429c8565928e0a24228401380262a12242c4850bd502661f682af0131156e364805180a21b0a200c44100a210022abc00f023910f621e838c8a9b14e427e8647131e10522a1c2770f52092229cc47713d114de10c82ca8a5f1b4c4f987de89eb11cc1cc84f508a5148e36987df09eb128414444d98b7e171c22841e783ce0e3225dc413083212ec4a44483890610f454b43ef8a460b8c27686ed07dd132e13182a087fb0e341fe852f09c1130e09388c108d60fac1d48032896f18446b944b589da0b84340435d803210dc1eb810306b912ce21b80b48963009c81b447d804a009c79842898af20a22239c47d08e60e32254c2310f85087610e8962894f008c695410f804e398a085c10f1a8a042c6ef448b804e38d223fc0271c610d0e17c82d482930d0c0a4444d803e34d2217c417126e1052213c2af0bf1100e06889aa81c3038485a41eb83d628ec3048776874b0dac1d243f784fa090a1d2c3a504850fa60138d4a864713a4336832287cf05343a8434d89420d321e1c5790ae626643f7434d88e6114a155c3230ff601120bac14d113e013c15a822907c60d340ba810c81e700040278049055603ca1bdc0d9025a0ea41bd4089800600041c082cf0e02161c04481968777016c2c381988773002454243a785b2) (q (ReplayFast.packedGroup 6 0x75c10f87610f0205f610681f4815f00240578d4b02db18446a940af815e059e2b484610e8e15a43298da50c82182c27180311b4102be0b180091b3613ac4ef8e43015e157c0bf80431c8e02fe17186b08087010c13840af801213ac4ef8e43015e391c17189eb0ee21b34706837f0d9102be004878f06fe221a048c2dd0529010e36d836906da0dfc1d5403b8b020014001869d08ae010c23b84db0122105a004c009007616040138029059a36b201dc0090076123a004c0af0012015e02b8777054900260578009007602fc0138dd10e0211ec7188069077220e205fc0271ba2022471040af807602bc05f87010b0e1ba43ff80d70d4102fe05780090dcd02be01d80af02c202fc06785870dd21c04350816c8233184c72840bf819e161c37487010d420712057c00900761afc2c082cc807700ec05f80af0e0211ec35b803b0d8202fa01dc0bf015e161c37480890076128c0d383f2807702fc057811900760d2208cc0cf011a00ec199408d8e0218a4046865e815f02fc3d780ae810300541c78080815f02bc05f80271b9a00bc1dc85d2817f02fc08c80270c05046605f811902c2083a08cc0af017e281a044c05b01aa022205fc0af0232059c1b9870102c21ba425c805b057a103401f8a65017e0d9402d87010dd2128c29c8a650d7611e423b816104ee12e42c3852b0dda001c0be822b0322104415d8143037d0ec60678a6486e71b9c34380271b9201743768d8f1ba608641658dd882cf04640b386e90b0e016c1b983b10b99103638086e909461aec23b84790972161c3e7850d0ea211021b9c70108ee11e437484b900b6161c067808902c2299413b80bf094600fc37680070a721aec0c884110a56050c0be822b057606fe22086cb0d3e0dcc2ae834f0cf9059e05781bf0d0e02bc0148efb02ce3be20dfc0af0d0e02bc2064119823210ac0df8119005210a401386131b7d10a6374805b0b0e00bc251842914290ec606a83b08b9b009c18d43b187020ec42e686ca876345fc1c083b1033110a61c1862710e206620dfc119015e1b9a08cc0af0232172c0b0824e823302bc08c805b00ba1a1c214411982321d3c38081bf0efe08fc1a4477f88b2009c3bf86131aa51dfe013824d0c26368c08d84eb14251d5e27582dd142506fe08c874f0e0211640b08333047e009c6ca81bf043238423a7c0af0d0e1d1411f80271b92137c6c743b3804e0eca3a2c0270ba7008c65e416182c21c02044c089000d046605781190ba6016c34345d380b6103208cc0af0ba604644ab80070b9602244c145d3805e001c05785d30d0e0224392c6130b711a1e01386131bad174e057840d0e0202241e881618c4e197c0b08706881b10a4201859a815f133405742a78c261032124c249048e0a9c14883e10a8502be05785d28b8b14842e240af801202bc0048023004e32fc3eb86868d8300bc0118027077232fa2e9c5d300121ade0138de28ba7002405786130012083c2e98257005e00240b18023004e36b465f8521071614bc23986878c0e37a2323c4e300621e9a2e9c5d30012009c6f386470f5e378a323c009005e0ee442445d38012174c00480271bbe180e3098dea8ba7059c2e945c58a7214ba122c027197d021604282448b2b335411f8dc289f7032c4d544df89d6216432240cd819a1e0a24fc2190ead056e44f823e808711c42d384790b02010c00285ae8087160426f86cf0b2a172422040098012010c0ad80e908fd11260118ccc8013010c0ad80e900120ee43d7802f08910916088824488a7008c0138cc682b7010c29084530a5e11cc0ad847f8046009c6688607199d114e021816702b614842298023004e0d946638cc50a5610d466684230432335445182cb1971114e021815b0a4200240b183ff005e0d9414e852b083f00740a885c282b7010c290800902ce107c0ad852f08e614e4224c0271c6e181c71a415b8012010c0b3841f0a4201740b185ef08761cdc0ad8003001e0e2c215c0290b89056e025804d02b61adc114441f8a4201740178183083e14bc22c8473004e11242158da2889313ac20487a30e2208e43bf8d4713be3892215c6071b41107e02e802f0306058c1c583f38052009c6dd8d8d1b8614dc6d9438b8a5605542e140438716010c004834907721ebc01780b7804e02da1c5c04300121ebc13a802f07720cca021c0430692010c19943498046009c3098cd08667008c4f3404380861f5c178c02704ab0954168c6130c1a398212ac6871c29010e021824f804e382c05bc6131c6d010e0048163005e010c1278219004e09547048e1904ae0ae405b8e1684ab184c7138e6b0c06354a05bc02b1c1238646d882cb063a1c946ca8865000e0e2c0a682d9083e095408683af0509010e004804306660b4427580b7004e0bc41a48d5711d635521a4c7710c2621da178ce1911d6385a05bc00906660b4421584eb06921e8c3228409080e000422c8425016e20c40268141042223bc17840b78fba18dc05b863286931c440138d4f1c22190c72e4333805e060c005824f043200a4013834907e609346ab8d55066634fa1f9c219001600bc3098e691b7e1b044794349801600bc70c8db11c2e0cce3608332849f009c708810b8c26396a021c009005e13340b1824f07e6000417d82d108560864013810b03e61d8c10d821f008635443068d4485f7) (ReplayFast.packedGroup 6 0xe440ef8e1900b2008c003800f19a901e6013805300f20af4004816e83bf01e40138053001200541c8831d03be01641c186270cbe09fc125832f03ea39743ad824903e211220fac2190675077e15e8e1104320ae410d8e1709660cca0d3c0291e69014e029800900c7009c119888880a7009c03180fb00f2002400a839100a6069c02c80871c9a086401180071996002c2b241a79c1e161401482cd1b61014e0048015072207d402981df0c76014c0d341f580f2002400a839103ea0164313865f04fe092c1098215043207cc01180290ebe1da42b68594842b060c22442138cbe092c313827f04260c943ab831d08c2355a109cd9f043207cc3af87690ada369a0fac6111c29077e0f880231985067e1c1819f0c4d018e0138079001200541c886a7172e2e647068e2f00b2021c71f80631b36008c0c18cc880c70b7427581dd0ec61e044af81f7042a084c03141dd8eca19242048407099e0774268406385820b0c18c806283bb16cc2c8853b095a07720ccc45b0331067e14b839d0afe21c203cc00900f2067c0dcc02702fe387a0cfc009002a0e440d88027106501e60048015072201e40cf802703723884043885e8373388c10c885f00b2197c31d824b1a8e07cc01180290ec633146d9876503060ec46cb8e1d09d60b120cfc027001200541c881b1111101e600484ef001200541c881b100f1059e1c1875b0c4d04262c2856f059e45fc1c081090d920d1418986e306f50056004801502ce009c0cf81b9043218440148a0b059639aa0dcc6111cb5067e30880291c4e03446df4167833e009c720821902ce366c063851a833f009c70f80d106950056011801482370b34298857b09ba170c1b7879d07c6077a00ac0270012005466480bb8c22334200ac0bb002a009c0b18009028e0d2c30880da80f701ec1cd834305f21d2a05dc027002a058c0fa811b001e06e40d08437000e0cc418d8841024e218411586f507ae13f427c81af02be176c3ee8857052a067447f88fd120a240c18e83170175046e01381b90236366470e82dd1c760c7416087790eba067c719411b837207d4013822b004e00540fa86f5023608f41298276852b00a469f42778c222152129c2dd02c60b34298857b09ba170c271814111b6353c10c85d6847b1844713411b804e07d46d38d9f1b2e0c7410c88650c22046a115c619043738247088d950a6e38620dcc1f5004e00540b18883093a20bc1a285dd000201541bf81d503561eb444083e50371083616685310af60e2c43341f5804e00247248d9b03ea387c16e831d10ca086472041f58012009c00a816303aa221c0d5834a837f140c1eb41b9845225b20d5c82f0a6205ec26e844f0985051e1668531029a05ec2bd814682f714c44b840f38d8a168c0bd4043805233aa020c731027d00560218015004e010401380150012186471f40419c1e01540f88838802b010c0048027002a01040798055034f07c40c8c60b101d03ce0048832808320cc02a8190802b009c021800901e6015401e884d06b206442b481f1004601040038cc51972005416e8755198d06460f8818d80463322079c0270012222203cc027110d010e0218079004e03ca0b7c0231c82387c1a58cc9043210dc1e48d9b02cf0b2c72440f3801203cc0b3816d8c161844730416780460024721834b02ce33241298a650ec6196410d8d9b0a82442a0b3ce43093e3902021c043015f009c0048e3f009f18447284043815e01e40048027009e010c0b386111cd2396c71382991cd5059e0b1803104e2138c28883590ad213443de874d02de18446d140438012013c2b480430c22220c72d8e6906fe127410c82b305aa0d146d1835d09ad010e0b1803104e2010c1bf841100f9013e0b18e4902ce387c0148db702da391c15c80230422013c664416d9c9200c42888e410a6e366a0b3ce491c82391410c816705aa0b5c13882d9074e391a0b3c37f10a101e603c8009004e38bc07dc6111c6d01e603c80ae81e7352c3058d50815f00241f4802702d901e605780f300f203ec013816681f7118400485690ca6190427180fb004e008c014817f031a08643058ccf1b7a002c0a681131cca0b6439a418d8c1639620bfc60b1c4905f612b8f6e81f7058c013802301f60d0c3058e6281f70dfc30c805f0306330a03cc4610012058c03c817d004e38840118029199636e40c1805f1caa03ec18e8e5307a60b7c3c088650eca0844331840482fb118400480271c9a008c665818300be0dfc16a82d9222e00a43b18db90eca0d041e4407982c615a4329817d004e008c014864109c600c47148cd31b82060c005814d064239bc08985fb03561e6c03c831d135229f20bec5690ca6009c0be86111cd105f64ee82f90db60a12079c00914ce02bc0b18009004e008c1a58cc90306017c079817d01f639041e48e4304321094129846914fd05f67248e1f063a391c27482df05722cec108851f009103ee0c1803104e21b6c1e4823d037103ce02f814d0016063417d80fb06fe240472382eb05b213a43c98e4304ba090c15480f2815f002401380af1b3a353471f89f51ca605f44ef88db1c9e0b6416e80310db619ec33a8e2082fb27d472984e30062059e3058e4e815f009c00480af02ce351c6a58d3d05ba15a43b987b90f861d7411c817c82cf009c0b380271c3e366c16e84eb2252))))) (q (q (q (ReplayFast.packedGroup 6 0xe0603d8f5d21ce436c81f853700463b7411f8d2480930134001800100f601241c08de51052183c6f84381809201340008381074e0e74001800110520fa43078e7087d3183c00180011052371429882590ede137472f85790a6e170c0808da8874f01ec7248db71c8237e429b80231b3608fc664438180520e04024804d073b183c00180011052381a1c0c04900f60796114860f1c950126026804903ca009c3078003000220a47ed41e580f60e02024c027009a0094024860f000600044148f310a6209643b784dd073a15e42e185550a460a240f284c108450126012807b1e46012404fc60f20890126298804d000616d427084dd0af6170c2aa8048809b027c02683a714720fa2206c027155510160148f5287d30fa4736829d07fb185c70a43e987d2009c14e861720250fde013903087d3009c82e43a7809a0e9c1f4860f01a6381c1f9c0291b890fa61d3804d0c1e034c23e43c980523d521d3c09f009a0e9c307829d0757184c70d43a78c1e027c026829d073b184c0139018871f0b74753409f809a01ec153807b009a0a3c307809e8717009c814437b87023792153ce4b0c1e3912147c0272089027603d89ce810f0d2c6fc407d8c2e2982029c0271c5d013602680530b020b3403e800508ae1e4427f869c80fb014c2c082cd07f61b3c294852d0ab6202c25084510e5a13042824053854e01ec026822900fa021c1bd828f0a620b342bd85c30a9e0e04024c53109ba138c166857500f6014c814903f2076410c303903d013a147482080490c0a33ea1bdc07b066d01f603d8337051e14c42da807c866f0094114404d80ae0134153c07b0452034c0128054845337e41608de480ab3c3c1608f22809b015c03d83370a620b343cb80070af615d402a85c30a9e0ff402682291f9a0a9c7ee422980a602f681f80998c26402a026c7970a6201240a98439017a108c0268497013208a219bc07b00ae0cdc1bd4381804e3f321bdcdf900a6379219bc05700f60094147cf0f00a63c8a0bdc4330909049e1708fd681873a5c16f8eb08093034c298817b14ba0e6c19b804880f7049c03d828f0186051c0b640c3824e030c3088dbe86df153c28e41478a62034c16685b50af6170c2a78147013a03d4433409d8db60d0c04e414781a60b342bd85310b6a170c26e8017028e053c0818334868700cc1424335840e24ec10441218036098c09087430c6a0adc3524075886e04940588007098a01d430e43318c161854867431f84c602ac249872883fb098c431874280f701ec14782c1024e07f2179c6190c2a41c2167c6190c22185484a428f80f6090e013820c8423184430a9004841b184430a8e6c824f009c03d40c3805201ee15c807b018603d41a040c3841a0ae409380d9105e127401980c30db60bca061c2b9024e0dfc06c849d0f5a0f1c121882f00660ea403d846b0f6a18c4460878b051d01ee15c812701b2110c18f81d5042216f429882cd06521fbc09c857b0aea153c1c680c300f6113c08d84390846125c25e846d0e41030e06c831f03aa04e42a785750af60e343f783ff0886219c16780c3020620bc19a805f02961c8432d848d0c650bce06c882f093a0dfc2ee82f705e61eb402a83e5078e0fda18fc5850b6a0e048bf84630d9508461bd868e841b0d0c30c8ab4837f186468541278d1e049c15c8025037e184481880f51e5506fe106801f004a18442218f2b1a0214c406982cd001a16d4003857b062e182c4a781bf20a908361ff801f004a18447958d010a62034c00685b5000e080410641bf8872121c211805f097a1632093c2b906de0e2c6fb80f5024e14041b2412785720dbc1c58df701ea37f47028e030d22049a07ac53101a606842da80f50235049e6fa8ddd1c060b7c702833106ca36bc0df831f024e219452d82110d260a321c5c36f003e0dec3089031034234021bdc02506850dbe1b7868e813b14c416685bd0b6a1cc404e86c486df0cec1b9836f0572110c30586190c220dec2da839b0722009400f90551d5e3cac8098d0100620b7406986f509c6236c6b9437b8a620dec0128f2886f700c426a803886e71844811436f857218441b7853115550dbe1ff85b5004a007c7958d0101a6051c10643438c223caa1a0c61120610cee3088fd4865f183c700418981b20622192c0c707910c8627c854c863713e426c423b8b2608ea05cc3ff0171067e064819e862f17841c542798d2e09e217dc4370aad026615a809885f311e43d542eb86a61f22091c12318850b1e23884ba83031b640c0428b85160b1a167c0d105d503962d580e480f7036403d42cb8b3e1762023c0470e4d0b2623c86388293151c0a442c5818e27820bcc5a502f10b060f78014857713b42184033868a00ca15cc6150c224172152c60f1b7d08b611682c9078e0f62147c28f1e410a663f08e06852f37740128f0a852b09dc004827f802a29aa13bc015004e07f63088dea81e30054004864704e213441ac81fc81af03c41eb408781ae021a129c439084509262718758847b13ac0f487650c921112115c6110c1634ca10dc1430d8908560118d22817327b405c84eb2159084e2d3851483eb44a439c910a83e3008c69c41df8046346a021c023008505be0118cde80f311843294015801200541c8805301aa033c06483f280a7014c30c807880a7009c0298009002a) (ReplayFast.packedGroup 6 0x17d445f8074824f1844093813980521daa093c2c10d96103c801404d83d643f418e804d2241036e2b4800f086e058c20b812509c6184415c80e308b21344829905b09061ef43be84470936108c36b845d0a6600e479582bf20b1011606d8569001e10dc0b18049082e049427186190c221c84167845909a2424c84482c10f761ef418e8fe10fee1df407d84472122126c2788044802b18442578fe5002a408a07dc0fb00621b6c16c81c88213005411e8ef2815f02bc14940f182fe009c1b940af82c602bc0068109009203c4034800700be013c09c8126828f147c10041398c22186416c856902c6051c09c80ab02da159c3c080270c921974734416da20201e46c44139a126424409c9088828f0b6407d8242824f0b64024856902c6049a09cc4e90ddd049e30886190136404c07d80ab20b201e46b940fb8062092413840f181e203ea084c16d004e038a078c0270681038630a861121ed013e024804f00921844182405f89920824131805e815f185405781d1004e026a057c0af01c204240178569024e051c0788138828f18447f240f18ad2182c0b180490c223f548018fff01e21b6c138823f0686061209cc611200201e430c8fe10dea35a2093c2c106e60b042b48127027213a432e82df0f7218442ff90528273184482c4127858200bc30c861101c6404c01886f509c635cc2308640821304241608340815f012409380af1f9d049e16081018092184482540e18202038430885d481c3049c0248163027215a412b861101c23dcc78b8f6d09d20b7c37741398092184452a41278212049c3089098824f049c30890d11ea6434c17f90c8824f01244b28e308203012408082c1021218447f28f1704ae3fea084c6111fd10406308860b0682408c0b18049020209c4018835920963cac82d84e3153d04060be90ee81eb3b7c29b90dc81df3b6c86a90cb0a6e3fb2071c6110c16415206dc6190d1503660148f0e81a7182484a40c3a07a184482a40a38422158a04dc2b9013d02661c78fcc811740dc307903080f72b9c30480ee80e3194454c406f81860b74093405784462c52024c04900f6015c06c80e3011601bc2988101059a04e43f78071031215cc1b7406f80de026406d406f80f6015c06c80490356026403786131b6101be03780990c1e28b204cc04900ae01ec06c81ab004a01bc232809880df015c06c80a300f5015e03d806f00ae034c29886cf0202012404d8e6d0c2e182470a8e61015b098c0ea409b80ae034c03d8049002614c43678101021202b402e81d502520a74166881b04b6098c13c889503fe15cc2e1835709ba153c04d40ad80f601bc02b80d30a621b3c043c60f0755015e03d80f500de036c307806f010e371430980571b61021e0378a2d00de015c309864a80df01ec0c6807b0092021c02e805700de14c40698101015901be0378147004a0682037c07b010e015c02e804902c601bc29880d3015b0b34094881b112a15cc2e186950a9e13740ea80ad09ea1f6c28e406f810e012403d805702c6075413181a3004a009c0378f2883ab017442d86550782104c1ed406f80de06ae094836483470fdc04380570c1e12c202bc07b00ba012402b85810f061a7422b87910bea126421085a709b506860138ef68133009c78e40878132021c013811b8c2e046a043c099010d051e12c807a813b0034538409980f6015c2c082cd01320274002845508ae1e4421084db1076112c24c409d8b021b3c396842108a1026603d858100ae01243bb8001000a1b3c1fd80390ab619dc10386dd041101ee03d8099013a36dc1538099009201ec722814710e502a630490bc8133009c04c407d80fa298430990e88133026403d809f813e40fa04cc07b009202640a389972079026603d809880930124054818d821203d607a8364815301ec05480491bf200a46db81a1031902a601380a881eb079c2c78947001e10dc211841709461662071c9470b1e0f0c07140a9809202a42c781e708f611e407a81091556181c57341098b1e251c06982cd0b6e137207ac03b0d9d02a6054860f00f640fa054c07b208a012403d80f5066e0152024c109034602a40d5804900520a920d5c60f07f902a608480a9034606ac70d804907e506ae3098e6c83470424054832f1c0d022e0ea88030116160c16681a2823f01740c1410981520424024847d0c1e1032084c1090c2e042401380a90237184c82e41098152021e0138af280930124043822d01b2094c14e41018b060b32054c08700920364051c82907f61b3c2c0811e81330094791408780f60dec03d80a300f60794024807b010e042404c408780f602a403d80870133183c147408780f60124043853103aa0e2c3f784e301b20b0481d810103560262080c2c10a6201ec08d8cfb07361814820408780f6021c03d8025142d02a60139042809b0d64054404980f6013402481011c3e28a46d9825904a50406013810084a7000c00082888203094c12c8253004a0124026800300021dbc0808f1e84a7012403d8a1a80930134001800100f601241298e45073a0e046df439d84a601244ec425380920134001800100f6094c7f980251e2e0e0612c828982021dba129c02704a504062bc857300060402129c04d0002000c0248025070209643b78f2b0ae615e4080c5310b8613742a78101051211d400e84a104a5)) (q (ReplayFast.packedGroup 6 0xa544d884e31fee3fe41b08a9e8123003c21b80350cca24443068ff10906105420b848900ea1564014838d1e1e054c030408580b20ec406c404f808200e40578041011e003c21b80350072199404c83b1000e069c25587cf009e0244042873681330b0402c807c808300e4233808f001e10dc01a80390cca0104058900b00b20ec400387cf09c6410c04c829b1e4502c601c80350cca023c064860101470164805408f8072023c53580a2811f00e4051808f015f0b0401386171c95023e051808f007229aa047c039006a1994051808f058205a2047c0af01620b0404780f481630b0429b83df01e902be11380a780b20b92051c0a30072119a051c0a3006a00e4053866500b2089c8148c1d18323f3475384eb207e07a430781dc814f00e480540a3807201060249038807300e405180a70cf210dc0dd85eb0b4e0104007803500921c0c06783b100e601d425f815502a602ba053c0390146010401a8619086e06ec2f585a7001e029c039872e814f1acc21b81bb0bd6169c007867302da01240538495092e14d2039c059128619cc03940a3808200e401a80a30e2a0ec402c800f019e10dc1928049082e01d40aa8153085e02be030850d09061c82051c041052a04e2030c0cf00c102462a887e4808300e401a80410e3a1864007861101c6250c80940418c320102030c53303a6108c09f85c1065a0efc0728192808300d4389803900c201041d84061820202440308039001e10dc20b812509c6027c308905320b2416c15f8f2a813f003c21b84b30a0e176c26280c107e20ad4292828c812300d438981010072003c21b80910f9e033c271809f1ace0ce46ae8d7505ba0a6a04fc4370bee038a048c007122201646b54073892a013e2f784c50fc90116024900c80731864024804500d200e40278073012200340038059013d0246048804500e6013c01c809f00b2089c30a86110212084204fc0270c2a386a048c04901c2013e024804500d200e4027800d000e01cc02c8027110501ce01c80350e05013e13b8038808b00e402780450c2e01ca022c04f008a00e4048800d0c2a41c41e480592319024601c8045009e185417980ef00b2089a039c0271c79013e30c8045007200d414a800d04ea01644a18007019e013c3038404809f00a41454045807200d42e540398c320d0401c804900d2011404d804900d2244434580590cbe001c125800d009e14fc03784b708c2284c19d404f8706189c32f81670f52063c36f821a808b060c020c0590d1500e638e8035808a00d470f8035008a286a01ac041006a00e40078437008a013c20b84e3015e01cc05181eb099603b40904073808a013c01c8437006a0104007841709c602bc092807321ce3fdc30381e321c21a9426581210b1a0242039c04f02c600e421b80350082003c20b81250b4e0c7414a867300e6027c02480a7092e162c2008422815f051c36380f0813f132c09080918bea0ea43e2807480e704940f186a50ce6003c21b84170b4e138c02484b30b1a125405387d3098a162c21181cd0162156c28f822500e619dc267912d0f760fd43654041806a009c4444035822e00e40078437008a013c024903b2086105c092809f09c6265c81e8483006a410402082bf1f9a3c8c4a080538cf212fa020d03b03de0bfc16f8f23077a0c943f987f51d4e087c3248239012100d62d38507006a1b6c28684230b7e156a01cc0450072407401c804509dd00e6057804100a6011402780db028605f401c831d009201a453580271c82392c0b886d10d8d05f602281468073010418e8045009e058c057805301b6050c024806914d6009c72081711b3609ac723803910e639120b8c00d0dea01140b1804f029a0c0432b89010a3e0c1c1558e4682870b040a18169a1d6183c8734143863a03c41b1856b0d8e2014013817109d6147c0db89711b3503c6160862c81b7011402782571439014e02280530083058c0248045008240a4034804f04ae3c8c0578fcd062e003400381e30dea027c4cb903d0e86098c02f8039044a1aa41d483af0dc20c3428983e6808303c4022804f04ae3c8c024806902c6410c04f8997207640f401c904109d20b7c34885ff077a1bbc191817d0ef21fcc0b4851f07a6087c075831501b500e601886db0686131c2938039008103ee27583630cd5036e52e8ea6815f011408b817f030a036c07d8143009201a40068007009e184c02280ae828f009c72440af84ae058c05790db21ce0c7413582ab028e3b720a1c117008a05fc0c280db024f184c7f940fb81b6184c0228ff30c26013c12b804900d201140b1812701f601f2093c04521c903ee07d870a81b7013c02290751fba050c83d804f04ae011479a907d01b6049a0a1c04900d23f7412b8f3502c601f407dc04903b603ec36d855f0686156c3618143027d06160228117058201f20bfd0670c2642fa0bec3b50585049e027804520fa195c18e812f1d71045e02280bc81e3011481440db863a147c15540af9eba184c79a404f808a012481c804914cd011602280af001e10dc20b811706e6184425780f105823f9426585f502420ea403a86db0f8901160278045015d01360138806808b01142b4800f086e058c06d8417024a138c308860b08b213443dd87bd0f861fdc3be8239088e126c211851f08ba013424186d70a661724093816d8996) (ReplayFast.packedGroup 6 0x32c0c2405f81ea017c085803500ba08fc089410b8082017c22940a9866202a4860405f8216032c02f80f505ea0614090410b80be03d408585f501a5042e07a805f02ea034a02fc73b01ea00bc02f82f5002e44b416a405f805e03d4085805f01a603e601180f9004e185466b414b84b6081415482408217005c08580f48233061c35285e90b5a179206ec0270271021635c82d48107144c2fd405f809209cc02f80851489017e07a805f06fe17c202fc0f5002e017c085808501b9017e04280f50ce600d400b8119005e020c01a80410ce6005c0dc894304c61d0c4a0805f09ee0adc394831f0c6a116437084910982108c28f80270cce38a208cc03502a5042e017829c81eb09cc0428725010a0f4206ec0411305021606e80850215037604280dd01ea01a400b829d14cd037607a8085002e010406e90bb005226b414e410b857a005439d40f5810a1672063c1191c1d0216063810b002e021411982bd002a052c34689431282009c011895919a603d465e414b857a04c600a80270321020e3938307066a0bac0418626810b0104042410b818e186415e80150665031e00b810b018e04c4034829c818f031c0148a348263031c089c0410855042e1a580c7818e005c15e810b01a604c2086c0271a89042e0638017021a044c5388007008205ac18b807705b20c1c0a5818d004e159c3bc81cb0c26042c3c38e68831b009c3098e6a829726242b380270ef238440a58e1682d70d241994113857a035a086c041049d01de0a680c7002e01dc089810d0b561aba0a9c04108a504c614e818c820b0e0c08241218602078c312831082071c9c18386db006219ec28581c902d503ce0178f36819303cc365407d81920eea020c041058201f404c40bb8c3218447f0407d808201f408185c50175040e00c85090ee902ee34c8035004e008c05d818c81af00d40c6407d808201f445282f1128e251423c893d0afa114203ec07d0d3200d4057c619031901f634c819280eb0adc117404787d617ec0d2834f022901060208047008201f403a830102a604c40904075809a010403e870f0e2e0e7c03a805d0dda0d9203ac10301ae034a020c0750f5e01f403a805d033e01b402080ae833f01d403e8019107d065e19f90f880eb065c03a834a832f185403a8611136901d60cb80c700ea06320cbc0c700ea05e630a812282e305c42c482c482af009c043410381960f5c0bc807502ae040c169891f05a9064e01a833280eb053403a418f804e203a0c6c02301f3009c664407d80fa019c23c80f901c5062601a83648247009c0c44047808e048a0c4c02319ad06161ba82d48247310c3938123055e235a0c0c01908ee11c421e898a80bf000402f4075801e01d20bfc01b0b2d05f61c9823a82f3251c17d4123860e048a0bac0490b6101a6024806882e300040ba416d8b4e16ba04cc169013237aa0b4c02702cf02647ea401180221e5c0cf415581961ab20a9c4890a1e449a071c94505f2060407183ed0ef5052e0e58786828f007c69c4143828618540df41439a4e185c68340e3a27a0a1c071413990ea04e209fc20d054d021e0438e150c2e39b209cce6d0c12398208fccd70c12333a08bc05d0379016e02d822681cb1d7407241058b0e1c0402d8105032d0206710802f1c3901fe002807f08f6020422a411188e614ba05fc569017d042600e829c8203017426f40f793e60e62069c11f0069019e03380d281eb15a403c40f1875e27e40bc86c881df00c436d80370a1903960f9821d03ed038e164818b227903862718031017101f6167807c81a71c8c846872301a5036e2328f3881331844071809904fe038404cc09901b6038c2018009052d03863088fcc8133012407180e1006a002407280ef0a423f247e58fcf00d202647bc82571e160c5c29784730c0e3f4a077c0e1006a038c00486131f8d039607180e1006a003c21b89470f5e039402e829d0b8a1cdc076c5510f9d039601a87d70c0e184c7ef40e38c1e187a070c0e1003e008c6ee40e1848a33c200ac4430029036e309820f1f8d03661f083ed05220e92048c3e3012102be05380ae80771e0c1cb803a817b1c64365409187e20c9c04840938f66099c240862b0222024a058c3590df102be0ea87a904fa193c1f28388814f01741f083ed0522152a051c64f107a195204cc08d02c1024617682d2811f11e434e8689063600042f1832080c700f424087b304ce052c31c403980c6008c30a8443057a00e401382c119ad021622182bd0072114a031c0630c2201ce00f8e0080c7110c15e8039009f1844680404180b20324300403580820e1400ac619006a003c00a84370bd606ec2d3804100c601cc07b4035809e010401a8085054600bc4bf40858c3201040278015001a001c031805907a1018e0278041006a166a030c049148900560208014809f0dcc020c035007219940318041019e0d2a020c0390082013c21b800d0bd606ec2d380350cca01cc031891100ea15540248085085e027c0a98061071a120c0ed40858cf20d2a031c04f086e010400685eb0376169c01a80390cca01cc05e404f807200d43328041009e018c024808500d2033c1584085801a029c003404f807200d43328041010a119c0274085809201a4814404f801a028c0034041806a00e43328049011e10dc020804f1fde02147ee80910f9e))) (q (q (ReplayFast.packedGroup 6 0x3d606f80f5010103e622c87df0abe188425a4081818200540248043006e01340948027010103ce42d865507820a4415481ac8183037c02480150086017c00d870f0e2e11dc097845904960cf407980f509da0b840fa80c10e0e1d12060c0c101fa0d9207ac0f90c0e03d207ccd8304d63622079c01500be0124097804c81bf00540248043006e037c079817502521cea079c049218a181c86140df8092005402f812f0e75032630381471cd1030608686070c1e3efa05cc2e1017100560308037002a035a05cc85d05861b343c0846f0bc90276170802f09e6102432987a30abe08d411c819a802b005401b80230c2200d469c4015818201240218233006e032406f861b04c602e401180f30c22027400a8d1e813b13b4170846100f2236c20487a30f3e08e40ec809d076d03ce0118037002a184469640b98092010c01b80b90c2a008c07980790ad2005468c865f19d903ce00a8d0c817300dc01180b881bf00dc09840c9806e010c06480230c22037c4a0800d196d037e0118027046600d44ac40c9806e008c30580f28183030401b80d68183030401b8023004e005466940c1806e010c00d805f019203041708037009200a407c84ed0c2a182c0118119063a159c48487810ef2087c0e580eb0cde19c406f89670291046600a8d36813b0c6404e82c281f300dc3058015094d03d66c0826b1b0d03ce00a8cb4818300dc021801b00be0304064c263099605fc37b86d50619030601b80230c16005468a40b9802a344204ec17d0ce1018633980438086018401b808702561ebc009895480c3018401b83d080c3010c02480c1025600dc02f816b010e04bc28c80c901720184017809d007e184c01790b7216a42bc7138691050200945208f47062e057a030c03700c1032602f8043018204ac01b8087009205ac09789828183010c01b8053010e0304009c069002503060298037010e010c4c8895480a700dc491404d806e0eca021c037006a05aa01bc05f0092013401b805300860dfc13185f50f6a0b5c3e687e680a70bdc029818d05b6000400281c680a70bdc36d867b00620704173827106ee0db402980f506d2109c090875280a744ac1aa86b48087010c0b580c9009a00dc060805f00a603cc017853d016e0ddc1ee82d505ae157c16c89950d9a009c3f880290d023702079c04d006e030421540c9809a00dc0b581350183014c06880f30a7a02da021c04d006e012402f801b008611e41d0817b0192459437083dd0e7a0b22021c0370036012402f80c100860cca060c483027a0302064c2e9072a0b4a01bc04d006e0bc41bf89ab00ba03e43278003029604cc06481190e321b4a099c69b0ea61c6c0ae411981f20dfc06481b50e3e1bf201bc04d03b60dfc07c803705ee0b5434d88b3000a000c1e3814b02ba1d4a01bc04d03b603e41bf80c9023205dc399803682330f2c1e78809093903e6177825f0f4903ce1bb8190809b055c02682f701e601740f0874101f204cc001811882670bdc0c540f3809a055c17b874101f203cc099802f05aa0dac08cc2f705aa0464273413382ae013407c8049042a01340ab804901f2008c0c94119850a0e8c09985e7125903e617b8741001a014c104825f02a6295a079c04d05ee055c3a080f303be013417b81570e8203cc01186151a4103ce00d82a102e644aa026c157009a098c2fa80a9023203e402e885b0caa078407982030e0a0d4c1a3813706c903ce17480f30d5503e60ab804d01f20466131800d03c6082408c86aa81530df4386404d8152055c024811f009a1c240cac02f0251047e0138023023d02a60ca800d02ae02a402e910d0856055c02f8673009204ba054c1570ce60654054805f0092003421b812507ae10bc2d3866c832b065400d8452832b055c0f5829d01a20d920c8c0d10321064e30a8d2e83230ca416b418d80360e840e3418b8ea608240b9ca5706aa0cd20a9c15302e506160138023197105ee20a81950831054e2f3855302661e1209ac0490ffd04be0068947018310dc1eb842f04d2155406040af804e38e2029c2e90dd5010e00d80490086014c05740438036012402f812f02f6010c21b83d7085e16ec2a484a4825f006c024805f008610dc092842f0bde156413480c1826a0302021c6190085014e029910c821b3f143048fbc81e70ab44cf40b786221cf402b4087810e05ac01a80b7086e0f5c024805f0052071401389471b62386470889c5063a143470b812f1b29036e4e2850c816f021c086808702d600d406d80b705e200d402f8a030092017c0e28029004e36c470c8e0b1c220c7409780691c2e0c5c01882830a2902de01480b681b7017c0438a0302d6021c01a8049005202dc0138e0b1c36383c07d8dc8816f0124006809d01fa02da063c419082e10fc29c40b781e63cca043c16b010e00d43eb802705a1021e05b816b006a021c00680690092017c30980db004e09540638da31cd6396c275842d04d61e04734821f0db600c40e482d92252354a06dc02702a5021e0b58035001a01a4538830f00d200fc024805f0052185c3098ac30196021c06d8d8b1f8a13ac0ce8281062e0d7c50c88e911e1054e5388dd682431b6c01880f506d211b40ff867b0aa614542f4818a822711e437d410b8002000c41440f58386084a065c6170c263bca02fc049021603d4090805f05ea) (ReplayFast.packedGroup 6 0xee43de87b9039e139488880e7080e0504212811d009617a40528571035e01ac11b88f480b700bc1dc800b0306016c0a6831701061ee48888407084a27140ad83d5023a05c40428107020606cc03b4083829a002c26784d10a3e157c4b885c30ba2177c2938082812b184c30690550c321f5c81f407589c613a404a404199ea184c680401580260a52007c041048600540078edf1de6032c39f8ec301c6017403a40158486005410c80c121ba1f5c0cb400f801e090c47d80c9083a005400780cd08f21b4c0ab40cd886a107402480670e1203fc369855f0816168409c82b306a2007c69d40c9801e090c47d811f01c607b40008074801f10dc00782430c5a07b406e40c18432085c6984075928e01d205ec6c30b521102042c01705ea02143e540b5801202ce1bf80af8022026204fc64f017a03fa03ec7010b0e1ba41c186270cbe173c03e8798808f0af402380b31e15011e15e8189008e027c1b240479e560af402380af13ed02ce00889ef1e3902ae15e8010813f3cac0248f2513e2003404f8f21005e0a744fb4039906e1152008c039002200d41b340978062410204ac03120b100e60088039006a33ec049c01f1bf1014601d805081170334034d04b0c0e412201bccdb0576340a00cc4790bde0a1c163846d0a2d004602e81ef0022408c10586070a42408407480371ada058400c80690fae0d9a034cf8b1d460674024901f203600bc0708df50c8a009411a8f1f01ce14ac0a085c28033012480f805d00da406c01780d306cd004602480112096183c30390512092006403487d714bd01a60f780e902c200dc024902b00d207bc6fd80251e4a0c5c084401980920174036902b00d2034c52f401180321ebc019801100e20404031c90d1d5d00ce03180930dca025a008c159006601ec023807104ae00440214071a062181c81740479e52181c79540439f2a181c7c9403380ba06a4049401980ba07bc03885210ac200cc4a385c5014e1cdc34285e7086a00640238043011501366b986071ae1011e21a800f01da2992021c7d70f2a251423c855f09c6141c31b84d1049603943dc4019834a02d400c893d0f9e0454023830a806701c42b0804900ba00cc6b78f8d2062181c81780370bde1a1402680431d4a11b42a281e9033a116412583f8809b00dc059804c806f1484088403383de01c42b08521009201740348101015600dc7578e8d0c0e095c7568e77012a0b6c0188a530db60c241a78033059604ea055c06901a601c4290805d011601340188a5309c6142c4f987f88117021c00f8ae91bfd021e67f86071a0101c602e807b00e2022c040c94701c601d63b6850d128901c6034810108be034c029406f9f36183c7ca405f9aee183c6b940538532183c55e8e00809b01740268069070e034c681801f1c05013681990351bee40b417f801f1e4208fc67c404383de01740378817006e07a442c821f0c8a35bc8948f8c806f3ac41c38ea4802b187c009c03700ea00540098075002a19cc09587af12a900de03a8015025600dc3398922802b010c026807504c600dc00a805f00a601840408027004633443078cd680c3098c38b865510b601742c682db055a0bf44cf405384c6020432a805d0bea1e0c12c83db07da0302021c037010e00dc00a8075009a017c0b58043004e382401b86171c59010e02183e50fae003402486db0062014c35481c90aee07e428a843b0bd9014e29383c50f1d010e00680430191013603a801500be01840268053015601c404f812900d23b5a055c05f00c2005403a805300ba01c4006809f01bd01c602f818500c301d40268053004e008c03080690252035a030c05f002a01d40268053004e008c055805d00e21584030897308fe0034040804303c61a8c12f83111c6a38ec7198e371b9a1c6c18e8651121501c6013807500a60174026801508fe0034040804303c6027c351825f04da0c4438d8e3d1c6a38ec7198e370de60c7403840d799a2181c0c740ab815601a40948cae815732bc04f8d4880c3148400d894701ad014e030804d806e01d4055805301b605d4094804c81b700dc4c140d78b8a14343ba40ab806e005403a83b3013f251c09283d7086e036c04f4075806e035c07a801501f202ac03a8023006e00d40a140f981ea00dc01a8049002a017c0b580f9003604840bc40f984c61d0c4a1820909ee0adc18183e5055215141c487b481eb008c01b8035045501d636d84c90f6e09bc07a863505fa01d207ac6db0f6e09bc24386350446061a064c73d149202da060c3eb045e1f52030c037010d010e11284d2802b010c339803700860304057801500be01840648ed702ea04a40c240c9802a017c06440df8bfa181c76c40c98c0e2612030c0c100860174024801500be04bc08980610c0e2bda060c05f006e005401a816f00be005401b80350c22008c671405180ba1a742c087910bf21b240b6805109b502060f1800d10b61954378899f04110186671801f1b4500560308043002a00dc04080af84c603ca040c081021e017c0408043002a030402e80c9001a17f405740c98c0e07c2060c049025e03242268e628103020406080df0086005407a80f901fa04a4034848a81fb063c07cc4ed00ba03e408680fd001a17f430390c904d6434a086c2e1049619541ac862310b903f617084ed03ea114c04e86070dfd)) (q (ReplayFast.packedGroup 6 0x2f200cc00700160034002800f00e226ac008809900360a72007c00b000e0064017800f000a0174031881b000a002c00383ff001a006426680568033003c00680050016001c0458062801f003c0068005000e002c02e806900a21774057400f80020ffc0068005000e002c02e84cd005e13ac00c8645046200440b38673020a0134021802d08d2171a006c00500f5002e005860d0c26001c391800920a9002e00380670012270c8084007808200160118001800e0004002801301350006000800b000a34143078d0080030004007800d000d003e005800500f5003600689748017004c003c0250052001c01380491ca1001e01f8029001e0004025805d000a013c09c8cd10066045c6a98e37005e001c0058da301f613ac01e8e26809f009c012403f805200fc0124029804a009c01480490c1e003c0b1800100960174002813919ae395c6e28033022e08fc6ac8e3d1b5200bc0ce84eb0c7e191411a84a301ce050421085c2805300a4012c00f0002012c02e8099000a01ec019805f009e183c6828117206e00940249050804b183c703807b02c600bc0128f31047e3ad40ce84eb0c7e191411a8317094612840758399071a0b64171883b0b4619fc82f404f9c022aac000804b000a01ec68081172062417404c800f0156082c019805f00ba034411f845f0092412c275803d816219aa007c001013200f415e8011001e183c3958049000a0264025800100ba003c307803d004e04e46688e51022e08fc71b81011b4500f601e800f0c1e16e40008005045a01aa01ec00f0c1e0004002804f1f29003e0008005001e01bc01e804f845a082a01ec00101560262007c005001e012402c804f00020014032803d00d7009c518406580960264002800100ca009c6d48e3d020238b2032c00515e100fe002803e80b30014025800100ba00a40138123047e3712027c00501b900f606a805907b20df40548265007a09741e681988097001400bc09b004e04fa002c0050012000400b804f010e0034032805100d201ac4c8871703c6012c11286eb069e09ea028c67300a10196004826100a201a4032806b832a01c2032c00904c20144034806500c6013432a824b001a1c3c04f84590abe15f42c380c70086138c88584a909a10196004826100a201a40ca80710e1e027c2be818080b701f40b080cf0119013e0278005001202cc000404f800a0004027871f0145013e00280090002017402788dd015d01160228fd4809f01240028009002e000402e805b009e26ac1bf807f0d8a0eb42a1404f80020014004804e80b7002402bc019009f01140b34019801226ac034802f00e100260098008802f000400280e900ba005c0b08019022e02bc4d5837f09f6177488988dd01e2013c01b8055a09600bc818404f80ba23741bf871f0dfa18c435e87de806f03a436286cb0db618c4317857d102e146436985f30cc2013c31e892b12ee2b8c553803710f5013e572892f10fa25e4554803780ca05946b240358e3e05da00cc001000a005c02e8cf1009e33e4047847900da1e5467e897d0abe006401a80ef006d013e008805d135617744ed403586fe004200bc001000a01744ba82630226042c00680170caa237467c8cfd00c2336c1ac8cf709d602e4681400580020014009803507c60fc4020804f052208940fe4035800a000402a80130082013c13185f50f6a015c14883c7093a00d202ac005002600041b88379008202dc027404b86e22672002c001052a0014027403180223f32002c0990022001481d804103620dfc15e8099009209c481c9041006225ec14f83ef208500c60d8804920720dfc1389041109a08a404c82d705aa036416c834506260d7481480310bfe00943dc8055062e020a002c61101320104022804b06fe06c44268005072235cc16b82d501b20d14024904b04e215a482c831300f20d74818404b808a06c40258390809f013c67d404b858221346b981b106fe05542ee82711d5e412c05f9058808b0b040084041932e030a000c0010082004c00482c1008a049c7ee40458002010400982c1017501060ab8000807f009c736403189c613a404b40018082012c80986110c0e402c80880010fae4022000c04507fe404c30390110c22402c57984cd000237cc018805b0ecd00c627184e900624052000d01315e6000401f802f0c22402c75084cd07fe181c8088221077229c46b58f89033a01dc03585df094601d203bcdf3062e1d9a035cea1005e184480583b91ad629c47c4819d099a0ffc3039011044211cc03584510aee01d628a81af1242193447a406b88e600bc250838d0dc201d43d1806a80eb12841dc8d6b14e23e240ce8df3046a00940738f1d0282170c20d811c80033a8457990130c0e404401786112016000431f8df3004a3c742518075062e03da03ac4a30112161c380900708b202743e0404b8c26185c82e860d20aa0104024904b012a40c403a802f0c3240fc01f8e01004a0ee47958d7300b63abc0258001001a19140b48711049a190c0fb835b20b1012e309861720ba186481f860d20aa01248258095206201d470080251e56016c757802f077235cc5388f95062e067402585df094614540d78921014223d2025c02f14e20c5c239804b0ee6133c2af851f08a2170c2508141071a039c37081d70f3e01ae20384250c66272c3c6404b94e2) (q (ReplayFast.packedGroup 4 0xc000801f0d1e37e2004c0050c220032001c0030012006a001c007000625d404c829d01a20092001c007001200cc02e800100560204001801d0026014a001c029000200ac003800900ba0204017800f014e006401680030066009c2398399071a1e6c3e3883b002209740188145062209440a780c480631c6c1ba895080530004015800700120174040802f001e029c00c8049005a000c01980910df21a141ba8029062211cc12e8683055214ac40e841e805b00b40128098805f128c195402d800e002400780ac8053017400387df155e00e2008c639000d002601480090806001c008802d04c60262016c029080604b402e8007048e02d4334806101e500a6004800a804f054429585c280330d34003400f8002009c011801900b600240078ab68047000401180010056014a013c0010046009c3a480290362026a014c09b0032009c0148031201500a600c80270c2201143a4400f8012003a00dc0050035009e3098619207d00960028010803300640008013001e2ada00dc11b15e5006600380010056004c131865f00a5002e005800f8c260036039800080172adc0004007800e002c0068561001e0014038803b0a42251c2e284350036006400184ab0dae07ec211401b801e00140388007001600342e284350a4200643e780350a0e) (ReplayFast.packedGroup 2 0x9001600340018001000a001c02e802300b603a44d584fb06fe177446e911312e60e8412e8055006e1c7c148400d80060004003800b0bea26ac011400b800a002a001c0050019000600080050006011c78f400180420002006c0930001000e0018017002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33350 : (runProg 6 (evenMask 217) (s33350,get4 s33350 0) p33350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h71 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
  have good : Claims4 f s33350 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7561 u119 119),(R u65 Z20 65)⟩,⟨(R Z930 u81 81),Z5498,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1723,(R Z6380 u116 116),Z1723,Z1723⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7103 u71 71) u83 83) u119 119),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z287,Z4893,Z7668,Z287⟩,⟨Z1160,Z5682,Z1160,Z1160⟩,⟨Z1960,(R Z6632 u116 116),Z1960,Z1960⟩,⟨(R Z2998 u114 114),(R Z7182 u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z500,Z5120,(R (R Z7849 u119 119) u123 123),Z500⟩,⟨Z1350,Z5834,Z1350,Z1350⟩,⟨Z2170,(R (R Z6814 u83 83) u119 119),Z2170,Z2170⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7300,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z656,Z5309,Z656,Z656⟩,⟨Z1511,(R Z6096 u123 123),Z1511,Z1511⟩,⟨Z2338,(R Z7022 u116 116),Z2338,Z2338⟩,⟨Z3560,Z7406,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4741,(R Z7583 u83 83),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1015,Z5540,Z1015,Z1015⟩,⟨(R u115 (R u99 Z1808 99) 115),(R Z6422 u83 83),(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,⟨(R u53 Z2742 53),(R Z7121 u71 71),(R u53 Z2742 53),(R u53 Z2742 53)⟩⟩,⟨⟨(R u3 Z319 3),Z4938,(R Z7708 u119 119),(R u3 Z319 3)⟩,⟨(R u32 Z1218 32),Z5727,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u99 Z2004 99),(R Z6692 u119 119),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R (R Z3099 u116 116) u123 123),(R Z7215 u83 83),(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩⟩,⟨⟨Z531,Z5165,Z531,Z531⟩,⟨Z1380,Z5859,Z1380,Z1380⟩,⟨Z2201,Z6847,Z2201,Z2201⟩,⟨Z3341,(R Z7322 u83 83),Z3341,Z3341⟩⟩,⟨⟨Z694,Z5374,Z694,Z694⟩,⟨(R u96 Z1548 96),(R Z6150 u71 71),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2376 112),(R Z7048 u71 71),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3639,Z7434,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z184,Z4788,(R Z7609 u83 83),Z184⟩,⟨(R Z1089 u81 81),Z5569,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1870 u116 116),Z6464,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u53 Z2791 53),(R (R Z7146 u71 71) u116 116),(R u53 Z2791 53),(R u53 Z2791 53)⟩⟩,⟨⟨(R Z403 u71 71),Z5028,Z7747,(R Z403 u71 71)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5764,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R (R Z6735 u71 71) u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3147,(R Z7236 u123 123),Z3147,Z3147⟩⟩,⟨⟨Z565,Z5196,Z565,Z565⟩,⟨(R u32 Z1431 32),Z5942,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),(R Z6887 u71 71),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3433,Z7346,Z3433,Z3433⟩⟩,⟨⟨Z739,Z5407,Z739,Z739⟩,⟨(R u96 Z1600 96),(R Z6228 u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),(R Z7065 u71 71),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3704,(R Z7483 u119 119),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z247,Z4846,(R (R Z7632 u83 83) u123 123),Z247⟩,⟨Z1127,Z5631,Z1127,Z1127⟩,⟨Z1931,(R Z6528 u123 123),Z1931,Z1931⟩,⟨(R (R Z2891 u116 116) u119 119),(R (R Z7163 u71 71) u119 119),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z472,Z5080,(R Z7810 u123 123),Z472⟩,⟨Z1317,Z5794,Z1317,Z1317⟩,⟨(R (R Z2135 u97 97) u121 121),Z6759,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3192,(R Z7272 u116 116),Z3192,Z3192⟩⟩,⟨⟨Z617,Z5256,Z617,Z617⟩,⟨Z1484,Z6036,Z1484,Z1484⟩,⟨Z2302,Z6924,Z2302,Z2302⟩,⟨Z3493,(R Z7375 u123 123),Z3493,Z3493⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5453,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1643 96),Z6304,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2473 112),(R Z7084 u71 71),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3799,(R Z7508 u119 119),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3866,(R Z7568 u83 83),(R u65 Z62 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z5507,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6398,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u53 (R u49 Z2686 49) 53),(R Z7107 u71 71),(R u53 (R u49 Z2686 49) 53),(R u53 (R u49 Z2686 49) 53)⟩⟩,⟨⟨Z291,Z4902,(R (R Z7674 u116 116) u119 119),Z291⟩,⟨(R (R Z1195 u71 71) u83 83),Z5694,(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨Z1967,(R Z6648 u123 123),Z1967,Z1967⟩,⟨Z3018,(R Z7186 u123 123),Z3018,Z3018⟩⟩,⟨⟨Z504,Z5131,Z504,Z504⟩,⟨Z1354,Z5841,Z1354,Z1354⟩,⟨Z2177,Z6822,Z2177,Z2177⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7306,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z660,Z5332,Z660,Z660⟩,⟨Z1515,(R Z6108 u71 71),Z1515,Z1515⟩,⟨Z2342,(R (R Z7032 u119 119) u123 123),Z2342,Z2342⟩,⟨Z3572,(R Z7411 u83 83),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4750,(R Z7589 u83 83),(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R Z1037 u83 83) u116 116),Z5545,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z1832,(R Z6430 u83 83),Z1832,Z1832⟩,⟨Z2749,(R Z7125 u71 71),Z2749,Z2749⟩⟩,⟨⟨Z356,Z4960,Z7713,Z356⟩,⟨(R u96 Z1232 96),Z5737,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),(R Z6704 u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z3107 53),(R Z7220 u83 83),(R u53 Z3107 53),(R u53 Z3107 53)⟩⟩,⟨⟨Z544,Z5172,Z544,Z544⟩,⟨Z1398,Z5863,Z1398,Z1398⟩,⟨(R u99 Z2217 99),(R Z6863 u116 116),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3380,(R Z7327 u83 83),Z3380,Z3380⟩⟩,⟨⟨Z715,Z5381,Z715,Z715⟩,⟨(R u96 Z1558 96),(R Z6160 u71 71),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2386 112),(R Z7052 u71 71),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3654,Z7443,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4796,(R Z7613 u83 83),(R Z188 u67 67)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5577,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1899,(R Z6480 u119 119),Z1899,Z1899⟩,⟨(R u53 Z2801 53),(R (R Z7150 u71 71) u123 123),(R u53 Z2801 53),(R u53 Z2801 53)⟩⟩,⟨⟨(R u65 Z437 65),Z5038,(R (R Z7755 u116 116) u119 119),(R u65 Z437 65)⟩,⟨Z1283,Z5772,Z1283,Z1283⟩,⟨(R u112 Z2074 112),(R Z6740 u71 71),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7241,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z590,Z5211,Z590,Z590⟩,⟨(R u96 Z1445 96),Z5968,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),(R Z6891 u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3439,Z7350,Z3439,Z3439⟩⟩,⟨⟨Z744,Z5413,Z744,Z744⟩,⟨(R u96 Z1604 96),Z6252,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2433 112),(R Z7070 u71 71),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3716,(R Z7490 u83 83),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z267,Z4860,Z7645,Z267⟩,⟨Z1134,Z5649,Z1134,Z1134⟩,⟨Z1943,(R Z6556 u119 119),Z1943,Z1943⟩,⟨Z2962,(R (R Z7167 u71 71) u119 119),Z2962,Z2962⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5087,(R Z7814 u119 119),(R (R Z483 u2 2) u9 9)⟩,⟨Z1335,Z5813,Z1335,Z1335⟩,⟨Z2144,(R Z6766 u83 83),Z2144,Z2144⟩,⟨Z3206,(R (R Z7279 u116 116) u119 119),Z3206,Z3206⟩⟩,⟨⟨Z628,Z5270,Z628,Z628⟩,⟨Z1491,Z6048,Z1491,Z1491⟩,⟨Z2313,(R Z6955 u119 119),Z2313,Z2313⟩,⟨Z3500,(R Z7379 u119 119),Z3500,Z3500⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5462,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1647 96),Z6324,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),(R Z7090 u71 71),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3829,(R Z7527 u119 119),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3875,(R Z7573 u83 83),(R u65 Z66 65)⟩,⟨Z989,Z5529,Z989,Z989⟩,⟨Z1756,(R Z6403 u83 83),Z1756,Z1756⟩,⟨(R u53 (R u49 Z2693 49) 53),(R (R Z7112 u71 71) u116 116),(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩⟩,⟨⟨Z295,Z4914,(R Z7682 u119 119),Z295⟩,⟨(R (R (R Z1199 u71 71) u83 83) u119 119),Z5699,(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨Z1972,(R Z6664 u116 116),Z1972,Z1972⟩,⟨Z3054,Z7191,Z3054,Z3054⟩⟩,⟨⟨Z508,Z5147,Z508,Z508⟩,⟨Z1358,Z5848,Z1358,Z1358⟩,⟨Z2182,Z6832,Z2182,Z2182⟩,⟨Z3322,Z7313,Z3322,Z3322⟩⟩,⟨⟨Z666,Z5339,Z666,Z666⟩,⟨(R u32 Z1521 32),(R Z6122 u71 71),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),(R Z7039 u71 71),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3613,(R (R Z7417 u83 83) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z158,Z4761,(R (R Z7593 u83 83) u119 119),Z158⟩,⟨(R Z1041 u116 116),Z5555,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1844,(R (R Z6436 u83 83) u119 119),Z1844,Z1844⟩,⟨Z2780,(R Z7130 u71 71),Z2780,Z2780⟩⟩,⟨⟨Z365,Z5000,(R Z7720 u116 116),Z365⟩,⟨(R u96 Z1241 96),Z5743,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z6715,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u53 Z3114 53),(R Z7224 u83 83),(R u53 Z3114 53),(R u53 Z3114 53)⟩⟩,⟨⟨Z551,Z5179,Z551,Z551⟩,⟨(R (R Z1410 u83 83) u123 123),Z5868,(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨(R u99 Z2230 99),(R Z6873 u116 116),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3395,(R Z7331 u83 83),Z3395,Z3395⟩⟩,⟨⟨Z720,Z5394,Z720,Z720⟩,⟨(R u32 Z1573 32),Z6176,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2390 112),(R Z7056 u71 71),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3665,(R Z7464 u119 119),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4812,(R Z7617 u83 83),(R Z192 u67 67)⟩,⟨Z1105,Z5583,Z1105,Z1105⟩,⟨(R (R Z1918 u97 97) u117 117),Z6502,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2841,(R (R Z7154 u71 71) u119 119),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),Z5046,(R Z7763 u119 119),(R u65 Z446 65)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5778,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6744 u71 71) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3179,Z7245,Z3179,Z3179⟩⟩,⟨⟨Z595,Z5229,Z595,Z595⟩,⟨(R u96 Z1452 96),Z5992,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R Z6896 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3451,Z7357,Z3451,Z3451⟩⟩,⟨⟨Z749,Z5420,Z749,Z749⟩,⟨(R u96 Z1608 96),(R Z6280 u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2437 112),(R Z7075 u71 71),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3756,(R (R Z7495 u83 83) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z275,Z4868,Z7651,Z275⟩,⟨Z1141,Z5662,Z1141,Z1141⟩,⟨Z1951,(R Z6608 u116 116),Z1951,Z1951⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7172 u71 71) u123 123),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z489,Z5104,Z7826,Z489⟩,⟨Z1339,Z5824,Z1339,Z1339⟩,⟨Z2154,(R Z6793 u83 83),Z2154,Z2154⟩,⟨Z3211,(R (R Z7288 u119 119) u123 123),Z3211,Z3211⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5287,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1501,Z6062,Z1501,Z1501⟩,⟨Z2319,(R Z6966 u83 83),Z2319,Z2319⟩,⟨Z3515,(R Z7392 u119 119),Z3515,Z3515⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5477,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z6340,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2482 112),(R Z7094 u71 71),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3847,Z7541,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3879,(R Z7577 u83 83),(R u65 Z70 65)⟩,⟨Z993,Z5535,Z993,Z993⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6417 u83 83),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u53 (R u49 Z2700 49) 53),(R (R Z7116 u71 71) u123 123),(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩⟩,⟨⟨Z299,Z4927,(R Z7693 u119 119),Z299⟩,⟨(R u32 Z1210 32),Z5704,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1976,(R Z6676 u119 119),Z1976,Z1976⟩,⟨Z3075,Z7204,Z3075,Z3075⟩⟩,⟨⟨Z512,Z5153,Z512,Z512⟩,⟨Z1371,Z5855,Z1371,Z1371⟩,⟨Z2186,Z6838,Z2186,Z2186⟩,⟨Z3333,Z7317,Z3333,Z3333⟩⟩,⟨⟨Z670,Z5360,Z670,Z670⟩,⟨(R u32 Z1534 32),(R Z6139 u71 71),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2362 48),(R Z7043 u71 71),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3619,(R (R Z7421 u83 83) u123 123),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z180,Z4778,(R Z7605 u83 83),Z180⟩,⟨Z1070,Z5563,Z1070,Z1070⟩,⟨(R u99 Z1851 99),Z6452,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7134 u71 71),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z378,Z5015,(R Z7729 u119 119),Z378⟩,⟨(R u96 Z1247 96),Z5751,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),(R Z6731 u71 71),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3121,Z7230,Z3121,Z3121⟩⟩,⟨⟨(R Z560 u67 67),Z5188,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1419 32),Z5872,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2243 48),(R Z6878 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3415,(R Z7339 u119 119),Z3415,Z3415⟩⟩,⟨⟨Z735,Z5401,Z735,Z735⟩,⟨(R u32 Z1580 32),(R Z6212 u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2407 48),(R Z7061 u71 71),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3697,(R (R Z7475 u116 116) u119 119),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4820,(R (R Z7627 u83 83) u119 119),(R u65 Z237 65)⟩,⟨Z1121,Z5591,Z1121,Z1121⟩,⟨Z1924,Z6516,Z1924,Z1924⟩,⟨Z2866,(R (R Z7158 u71 71) u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z452 65),Z5056,Z7802,(R u65 Z452 65)⟩,⟨Z1307,Z5785,Z1307,Z1307⟩,⟨Z2116,Z6748,Z2116,Z2116⟩,⟨Z3184,(R Z7253 u119 119),Z3184,Z3184⟩⟩,⟨⟨Z606,Z5240,Z606,Z606⟩,⟨Z1466,(R Z6016 u119 119),Z1466,Z1466⟩,⟨(R u112 Z2286 112),(R Z6900 u71 71),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3460,(R Z7371 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z773,Z5427,Z773,Z773⟩,⟨(R u32 Z1636 32),(R Z6288 u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2465 48),(R (R Z7080 u71 71) u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3761,(R (R Z7499 u83 83) u123 123),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z282,Z4879,(R Z7663 u119 119),Z282⟩,⟨Z1145,Z5671,Z1145,Z1145⟩,⟨Z1956,(R Z6621 u123 123),Z1956,Z1956⟩,⟨(R (R Z2993 u114 114) u121 121),Z7176,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z496,Z5111,(R Z7836 u116 116),Z496⟩,⟨Z1343,Z5830,Z1343,Z1343⟩,⟨Z2164,(R Z6808 u83 83),Z2164,Z2164⟩,⟨(R (R Z3262 u119 119) u123 123),Z7295,(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨Z651,Z5297,Z651,Z651⟩,⟨Z1507,(R Z6080 u116 116),Z1507,Z1507⟩,⟨Z2332,(R Z6978 u119 119),Z2332,Z2332⟩,⟨Z3553,(R Z7398 u83 83),Z3553,Z3553⟩⟩,⟨⟨Z920,Z5487,Z920,Z920⟩,⟨(R u96 Z1656 96),Z6348,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2645,(R (R Z7099 u71 71) u83 83),Z2645,Z2645⟩,⟨Z3854,Z7545,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R (R Z7562 u119 119) u123 123),(R u65 Z21 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z5501,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6384,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7104 u71 71) u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z288,Z4897,(R Z7669 u119 119),Z288⟩,⟨Z1161,Z5684,Z1161,Z1161⟩,⟨Z1962,Z6636,Z1962,Z1962⟩,⟨Z3005,Z7183,Z3005,Z3005⟩⟩,⟨⟨Z501,Z5123,Z501,Z501⟩,⟨Z1351,Z5836,Z1351,Z1351⟩,⟨Z2171,(R Z6815 u83 83),Z2171,Z2171⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7302,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z657,Z5311,Z657,Z657⟩,⟨Z1512,Z6100,Z1512,Z1512⟩,⟨Z2339,(R (R Z7023 u116 116) u119 119),Z2339,Z2339⟩,⟨Z3561,(R Z7407 u119 119),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4743,(R (R Z7584 u83 83) u119 119),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1027,Z5541,Z1027,Z1027⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),(R Z6424 u83 83),(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨(R u53 Z2743 53),(R (R Z7122 u71 71) u116 116),(R u53 Z2743 53),(R u53 Z2743 53)⟩⟩,⟨⟨Z320,Z4940,Z7709,Z320⟩,⟨(R u32 Z1219 32),Z5730,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u99 Z2014 99),(R (R Z6694 u119 119) u123 123),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R Z3101 u123 123),(R Z7216 u83 83),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z539,Z5167,Z539,Z539⟩,⟨Z1381,Z5860,Z1381,Z1381⟩,⟨Z2205,Z6856,Z2205,Z2205⟩,⟨Z3372,(R Z7324 u83 83),Z3372,Z3372⟩⟩,⟨⟨Z695,Z5376,Z695,Z695⟩,⟨(R u96 Z1549 96),(R Z6152 u71 71),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2377 112),(R (R Z7049 u71 71) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3641,Z7436,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z185,Z4789,(R (R Z7610 u83 83) u123 123),Z185⟩,⟨(R (R Z1090 u81 81) u117 117),Z5573,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1871,Z6468,Z1871,Z1871⟩,⟨Z2795,(R Z7147 u71 71),Z2795,Z2795⟩⟩,⟨⟨(R Z404 u71 71),Z5029,Z7749,(R Z404 u71 71)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5767,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),(R Z6736 u71 71),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7237,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z567,Z5202,Z567,Z567⟩,⟨(R u32 Z1432 32),Z5956,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),(R (R Z6888 u71 71) u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3434,(R Z7347 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z741,Z5408,Z741,Z741⟩,⟨(R u96 Z1601 96),Z6240,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2430 112),(R (R Z7066 u71 71) u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3706,(R (R Z7484 u119 119) u123 123),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z261,Z4848,Z7638,Z261⟩,⟨Z1128,Z5642,Z1128,Z1128⟩,⟨Z1934,Z6532,Z1934,Z1934⟩,⟨Z2946,(R Z7164 u71 71),Z2946,Z2946⟩⟩,⟨⟨Z475,Z5081,Z7811,Z475⟩,⟨Z1327,Z5798,Z1327,Z1327⟩,⟨Z2136,(R Z6760 u119 119),Z2136,Z2136⟩,⟨Z3193,Z7273,Z3193,Z3193⟩⟩,⟨⟨Z618,Z5257,Z618,Z618⟩,⟨Z1485,Z6040,Z1485,Z1485⟩,⟨Z2308,(R Z6928 u119 119),Z2308,Z2308⟩,⟨Z3495,Z7376,Z3495,Z3495⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5455,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1644 96),Z6308,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2474 112),(R Z7085 u71 71),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3823,Z7514,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3868,(R Z7570 u83 83),(R u65 Z63 65)⟩,⟨Z941,Z5508,Z941,Z941⟩,⟨Z1749,Z6400,Z1749,Z1749⟩,⟨(R u53 (R u49 Z2687 49) 53),(R Z7108 u71 71),(R u53 (R u49 Z2687 49) 53),(R u53 (R u49 Z2687 49) 53)⟩⟩,⟨⟨Z292,Z4903,(R (R Z7676 u116 116) u123 123),Z292⟩,⟨(R (R Z1196 u83 83) u119 119),Z5695,(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨Z1969,Z6652,Z1969,Z1969⟩,⟨(R (R Z3021 u51 51) u57 57),Z7187,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z505,Z5134,Z505,Z505⟩,⟨Z1355,Z5842,Z1355,Z1355⟩,⟨Z2178,Z6828,Z2178,Z2178⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7307 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z663,Z5334,Z663,Z663⟩,⟨Z1516,(R Z6112 u71 71),Z1516,Z1516⟩,⟨Z2343,(R Z7033 u119 119),Z2343,Z2343⟩,⟨Z3579,(R Z7412 u83 83),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z4752,(R Z7590 u83 83),Z141⟩,⟨(R (R Z1038 u83 83) u116 116),Z5547,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z1834,(R Z6431 u83 83),Z1834,Z1834⟩,⟨Z2750,(R (R Z7126 u71 71) u123 123),Z2750,Z2750⟩⟩,⟨⟨Z357,Z4965,(R Z7714 u119 119),Z357⟩,⟨(R u96 Z1235 96),Z5738,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),Z6708,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3108,(R (R Z7221 u83 83) u116 116),Z3108,Z3108⟩⟩,⟨⟨Z545,Z5174,Z545,Z545⟩,⟨(R Z1407 u83 83),Z5864,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u99 Z2224 99),Z6864,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3392,(R (R Z7328 u83 83) u119 119),Z3392,Z3392⟩⟩,⟨⟨Z716,Z5389,Z716,Z716⟩,⟨(R u96 Z1559 96),(R (R Z6164 u71 71) u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2387 112),(R Z7053 u71 71),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3656,Z7448,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4797,(R (R Z7614 u83 83) u119 119),(R Z189 u67 67)⟩,⟨Z1095,Z5580,Z1095,Z1095⟩,⟨Z1901,Z6484,Z1901,Z1901⟩,⟨(R u53 Z2802 53),(R Z7151 u71 71),(R u53 Z2802 53),(R u53 Z2802 53)⟩⟩,⟨⟨(R u65 Z440 65),Z5040,(R Z7758 u116 116),(R u65 Z440 65)⟩,⟨Z1286,Z5775,Z1286,Z1286⟩,⟨(R u112 Z2076 112),(R Z6741 u71 71),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7242 u116 116),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z591,Z5221,Z591,Z591⟩,⟨(R u96 Z1446 96),Z5972,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),(R Z6893 u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3441,Z7352,Z3441,Z3441⟩⟩,⟨⟨Z745,Z5414,Z745,Z745⟩,⟨(R u96 Z1605 96),(R Z6272 u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2434 112),(R Z7071 u71 71),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3719,(R Z7491 u83 83),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4861,Z7647,(R (R Z268 u2 2) u5 5)⟩,⟨Z1137,Z5652,Z1137,Z1137⟩,⟨Z1946,Z6560,Z1946,Z1946⟩,⟨Z2965,(R (R (R Z7168 u71 71) u119 119) u123 123),Z2965,Z2965⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5091,(R Z7817 u123 123),(R (R Z484 u2 2) u9 9)⟩,⟨Z1336,Z5815,Z1336,Z1336⟩,⟨Z2145,Z6771,Z2145,Z2145⟩,⟨Z3207,(R Z7280 u116 116),Z3207,Z3207⟩⟩,⟨⟨Z634,Z5273,Z634,Z634⟩,⟨Z1497,(R Z6052 u83 83),Z1497,Z1497⟩,⟨Z2314,(R Z6959 u83 83),Z2314,Z2314⟩,⟨Z3505,(R Z7381 u123 123),Z3505,Z3505⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5463,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1648 96),(R Z6328 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),(R (R Z7091 u71 71) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3830,Z7528,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3876,(R (R Z7574 u83 83) u119 119),(R u65 Z67 65)⟩,⟨Z990,Z5531,Z990,Z990⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6404 u83 83),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u53 (R u49 Z2694 49) 53),(R Z7113 u71 71),(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩⟩,⟨⟨Z296,Z4915,(R (R Z7683 u119 119) u123 123),Z296⟩,⟨(R (R (R Z1200 u71 71) u83 83) u119 119),Z5700,(R (R (R Z1200 u71 71) u83 83) u119 119),(R (R (R Z1200 u71 71) u83 83) u119 119)⟩,⟨Z1973,(R (R Z6668 u116 116) u123 123),Z1973,Z1973⟩,⟨Z3066,Z7194,Z3066,Z3066⟩⟩,⟨⟨Z509,Z5149,Z509,Z509⟩,⟨Z1359,Z5849,Z1359,Z1359⟩,⟨Z2183,(R Z6833 u116 116),Z2183,Z2183⟩,⟨Z3326,(R Z7314 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z667,Z5353,Z667,Z667⟩,⟨(R u32 Z1523 32),(R Z6124 u71 71),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2351 48),(R (R Z7040 u71 71) u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3614,(R Z7418 u83 83),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z159,Z4767,(R Z7594 u83 83),Z159⟩,⟨Z1042,Z5560,Z1042,Z1042⟩,⟨(R u99 Z1845 99),(R Z6440 u83 83),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7131 u71 71) u116 116),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z366,Z5001,(R Z7723 u119 119),Z366⟩,⟨(R u96 Z1242 96),Z5745,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),(R Z6725 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3115,(R (R Z7225 u83 83) u123 123),Z3115,Z3115⟩⟩,⟨⟨Z554,Z5181,Z554,Z554⟩,⟨(R (R Z1411 u83 83) u123 123),Z5869,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R u99 Z2233 99),(R Z6874 u119 119),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3397,Z7333,Z3397,Z3397⟩⟩,⟨⟨Z721,Z5395,Z721,Z721⟩,⟨(R u32 Z1575 32),(R Z6182 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),(R Z7057 u71 71),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3672,(R Z7466 u123 123),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4816,(R (R (R Z7619 u83 83) u116 116) u119 119),(R u65 Z225 65)⟩,⟨Z1114,Z5584,Z1114,Z1114⟩,⟨(R (R Z1920 u97 97) u117 117),Z6504,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2852,(R Z7155 u71 71),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z447 65),Z5052,(R (R Z7764 u119 119) u123 123),(R u65 Z447 65)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5779,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6745 u71 71),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3180,Z7247,Z3180,Z3180⟩⟩,⟨⟨Z599,Z5230,Z599,Z599⟩,⟨(R u96 Z1456 96),Z6004,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),(R (R Z6897 u71 71) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3452,(R Z7358 u119 119),Z3452,Z3452⟩⟩,⟨⟨Z763,Z5422,Z763,Z763⟩,⟨(R u32 Z1628 32),Z6284,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2457 48),(R (R Z7076 u71 71) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3758,(R Z7496 u83 83),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z276,Z4875,Z7660,Z276⟩,⟨Z1142,Z5667,Z1142,Z1142⟩,⟨Z1953,Z6612,Z1953,Z1953⟩,⟨Z2985,Z7173,Z2985,Z2985⟩⟩,⟨⟨Z491,Z5107,(R Z7827 u119 119),Z491⟩,⟨Z1340,Z5825,Z1340,Z1340⟩,⟨Z2156,(R Z6802 u119 119),Z2156,Z2156⟩,⟨Z3222,(R Z7289 u119 119),Z3222,Z3222⟩⟩,⟨⟨Z645,Z5288,Z645,Z645⟩,⟨Z1502,Z6064,Z1502,Z1502⟩,⟨Z2326,(R (R Z6967 u83 83) u119 119),Z2326,Z2326⟩,⟨Z3528,(R (R Z7393 u119 119) u123 123),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5480,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),(R Z6341 u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R (R Z7095 u71 71) u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3848,(R Z7542 u119 119),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3880,(R Z7578 u83 83),(R u65 Z71 65)⟩,⟨Z999,Z5537,Z999,Z999⟩,⟨(R u99 Z1796 99),(R Z6418 u83 83),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2734,(R Z7117 u71 71),Z2734,Z2734⟩⟩,⟨⟨Z308,Z4929,Z7705,Z308⟩,⟨(R u32 Z1212 32),Z5706,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1977,Z6680,Z1977,Z1977⟩,⟨Z3077,Z7205,Z3077,Z3077⟩⟩,⟨⟨Z518,Z5155,Z518,Z518⟩,⟨Z1374,Z5856,Z1374,Z1374⟩,⟨Z2187,Z6840,Z2187,Z2187⟩,⟨Z3335,Z7319,Z3335,Z3335⟩⟩,⟨⟨Z671,Z5362,Z671,Z671⟩,⟨(R u32 Z1535 32),(R Z6140 u71 71),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2363 48),(R Z7045 u71 71),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3620,(R Z7422 u83 83),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z181,Z4779,(R (R Z7606 u83 83) u116 116),Z181⟩,⟨Z1071,Z5564,Z1071,Z1071⟩,⟨(R u99 Z1853 99),Z6456,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2786 u114 114),(R (R Z7135 u71 71) u123 123),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z379,Z5017,Z7741,Z379⟩,⟨Z1250,Z5752,Z1250,Z1250⟩,⟨(R u112 Z2061 112),(R Z6732 u71 71),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u53 Z3125 53),Z7231,(R u53 Z3125 53),(R u53 Z3125 53)⟩⟩,⟨⟨(R Z562 u67 67),Z5189,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1420 32),(R Z5930 u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2247 48),Z6882,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3417,(R Z7341 u123 123),Z3417,Z3417⟩⟩,⟨⟨Z736,Z5404,Z736,Z736⟩,⟨(R u32 Z1581 32),Z6216,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2408 48),(R (R Z7062 u71 71) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3699,(R Z7476 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4821,(R (R (R Z7628 u83 83) u119 119) u123 123),(R u65 Z238 65)⟩,⟨Z1122,Z5595,Z1122,Z1122⟩,⟨Z1925,(R Z6518 u119 119),Z1925,Z1925⟩,⟨Z2882,(R (R (R Z7159 u71 71) u116 116) u119 119),Z2882,Z2882⟩⟩,⟨⟨Z455,Z5061,(R (R Z7804 u116 116) u119 119),Z455⟩,⟨Z1310,Z5787,Z1310,Z1310⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6751 u83 83),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3189,Z7256,Z3189,Z3189⟩⟩,⟨⟨Z611,Z5248,Z611,Z611⟩,⟨Z1472,Z6020,Z1472,Z1472⟩,⟨(R u112 Z2287 112),(R Z6904 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3462,Z7372,Z3462,Z3462⟩⟩,⟨⟨(R Z774 u71 71),Z5428,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u32 Z1638 32),Z6292,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2469 48),(R Z7081 u71 71),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3763,(R Z7500 u83 83),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z283,Z4885,Z7664,Z283⟩,⟨Z1146,Z5674,Z1146,Z1146⟩,⟨Z1957,(R Z6623 u123 123),Z1957,Z1957⟩,⟨(R (R Z2994 u114 114) u121 121),Z7177,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z497,Z5114,(R (R Z7839 u116 116) u119 119),Z497⟩,⟨Z1347,Z5831,Z1347,Z1347⟩,⟨Z2165,(R Z6810 u83 83),Z2165,Z2165⟩,⟨Z3264,Z7296,Z3264,Z3264⟩⟩,⟨⟨Z652,Z5298,Z652,Z652⟩,⟨Z1508,Z6084,Z1508,Z1508⟩,⟨Z2333,Z6984,Z2333,Z2333⟩,⟨Z3555,Z7400,Z3555,Z3555⟩⟩,⟨⟨Z921,Z5488,Z921,Z921⟩,⟨(R u96 Z1657 96),(R Z6352 u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2646,(R (R Z7100 u71 71) u83 83),Z2646,Z2646⟩,⟨Z3856,(R Z7548 u119 119),Z3856,Z3856⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7563 u119 119),(R u65 Z28 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z5502,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6388 u119 119),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7105 u71 71) u83 83) u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z289,Z4899,Z7670,Z289⟩,⟨Z1164,Z5686,Z1164,Z1164⟩,⟨Z1963,(R Z6640 u119 119),Z1963,Z1963⟩,⟨Z3006,(R Z7184 u119 119),Z3006,Z3006⟩⟩,⟨⟨Z502,Z5124,Z502,Z502⟩,⟨Z1352,Z5837,Z1352,Z1352⟩,⟨Z2172,(R Z6817 u83 83),Z2172,Z2172⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7303 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z658,Z5312,Z658,Z658⟩,⟨Z1513,(R Z6104 u71 71),Z1513,Z1513⟩,⟨Z2340,(R Z7027 u119 119),Z2340,Z2340⟩,⟨Z3564,Z7408,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4745,(R Z7585 u83 83),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1029,Z5543,Z1029,Z1029⟩,⟨Z1818,(R (R Z6428 u83 83) u116 116),Z1818,Z1818⟩,⟨(R u53 Z2744 53),(R Z7123 u71 71),(R u53 Z2744 53),(R u53 Z2744 53)⟩⟩,⟨⟨Z353,Z4941,(R Z7710 u123 123),Z353⟩,⟨(R u32 Z1221 32),Z5731,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2027 u71 71) u119 119),(R (R Z6696 u119 119) u123 123),(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,⟨(R (R Z3103 u116 116) u123 123),(R Z7217 u83 83),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨Z541,Z5168,Z541,Z541⟩,⟨Z1385,Z5861,Z1385,Z1385⟩,⟨Z2208,(R Z6859 u119 119),Z2208,Z2208⟩,⟨Z3375,(R Z7325 u83 83),Z3375,Z3375⟩⟩,⟨⟨Z697,Z5378,Z697,Z697⟩,⟨(R u96 Z1556 96),(R (R Z6154 u71 71) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2378 112),(R Z7050 u71 71),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3652,Z7437,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z186,Z4791,(R Z7611 u83 83),Z186⟩,⟨(R (R Z1091 u81 81) u117 117),Z5574,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u53 Z1879 53),(R Z6472 u116 116),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2796,(R (R Z7148 u71 71) u119 119),Z2796,Z2796⟩⟩,⟨⟨Z405,Z5032,(R Z7750 u119 119),Z405⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5768,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),(R Z6737 u71 71),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7238,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z569,Z5205,Z569,Z569⟩,⟨(R u96 Z1440 96),(R Z5958 u71 71),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),(R Z6889 u71 71),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3436,Z7348,Z3436,Z3436⟩⟩,⟨⟨Z742,Z5409,Z742,Z742⟩,⟨(R u96 Z1602 96),(R Z6242 u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2431 112),(R Z7067 u71 71),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3708,(R Z7485 u119 119),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z262,Z4851,(R Z7639 u119 119),Z262⟩,⟨Z1130,Z5647,Z1130,Z1130⟩,⟨Z1937,(R Z6548 u116 116),Z1937,Z1937⟩,⟨Z2958,(R (R Z7165 u71 71) u123 123),Z2958,Z2958⟩⟩,⟨⟨Z478,Z5082,(R Z7812 u119 119),Z478⟩,⟨Z1329,Z5801,Z1329,Z1329⟩,⟨Z2139,Z6761,Z2139,Z2139⟩,⟨Z3201,(R Z7274 u119 119),Z3201,Z3201⟩⟩,⟨⟨Z621,Z5267,Z621,Z621⟩,⟨Z1486,Z6044,Z1486,Z1486⟩,⟨Z2311,(R Z6933 u83 83),Z2311,Z2311⟩,⟨Z3496,(R Z7377 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5456,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1645 96),Z6312,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2475 112),(R Z7087 u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3827,(R Z7518 u119 119),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3873,(R Z7571 u83 83),(R u65 Z64 65)⟩,⟨(R u3 Z944 3),Z5521,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1751,(R Z6401 u83 83),Z1751,Z1751⟩,⟨(R u53 (R u49 Z2688 49) 53),(R Z7110 u71 71),(R u53 (R u49 Z2688 49) 53),(R u53 (R u49 Z2688 49) 53)⟩⟩,⟨⟨Z293,Z4904,(R Z7678 u119 119),Z293⟩,⟨(R (R (R Z1197 u71 71) u83 83) u119 119),Z5697,(R (R (R Z1197 u71 71) u83 83) u119 119),(R (R (R Z1197 u71 71) u83 83) u119 119)⟩,⟨Z1970,(R Z6656 u116 116),Z1970,Z1970⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7189 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z506,Z5137,Z506,Z506⟩,⟨Z1356,Z5844,Z1356,Z1356⟩,⟨Z2179,Z6829,Z2179,Z2179⟩,⟨Z3318,Z7309,Z3318,Z3318⟩⟩,⟨⟨Z664,Z5336,Z664,Z664⟩,⟨Z1517,(R (R Z6118 u71 71) u83 83),Z1517,Z1517⟩,⟨Z2344,(R Z7037 u71 71),Z2344,Z2344⟩,⟨Z3589,(R Z7413 u83 83),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z4758,(R (R Z7591 u83 83) u116 116),(R u3 Z146 3)⟩,⟨(R (R Z1039 u83 83) u116 116),Z5548,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨(R Z1839 u35 35),(R Z6432 u83 83),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2754,(R Z7127 u71 71),Z2754,Z2754⟩⟩,⟨⟨Z359,Z4992,Z7715,Z359⟩,⟨(R u96 Z1236 96),Z5741,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),(R Z6712 u123 123),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3109,(R Z7222 u83 83),Z3109,Z3109⟩⟩,⟨⟨Z548,Z5175,Z548,Z548⟩,⟨(R (R Z1408 u83 83) u123 123),Z5865,(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨(R u99 Z2226 99),(R Z6865 u119 119),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3393,(R Z7329 u83 83),Z3393,Z3393⟩⟩,⟨⟨Z718,Z5391,Z718,Z718⟩,⟨(R u96 Z1560 96),(R Z6168 u71 71),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2388 112),(R Z7054 u71 71),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3658,Z7461,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4798,(R Z7615 u83 83),(R Z190 u67 67)⟩,⟨Z1101,Z5581,Z1101,Z1101⟩,⟨Z1906,(R Z6488 u123 123),Z1906,Z1906⟩,⟨(R u53 Z2803 53),(R (R Z7152 u71 71) u116 116),(R u53 Z2803 53),(R u53 Z2803 53)⟩⟩,⟨⟨(R u65 Z441 65),Z5043,(R Z7759 u119 119),(R u65 Z441 65)⟩,⟨Z1292,Z5776,Z1292,Z1292⟩,⟨Z2083,(R (R Z6742 u71 71) u116 116),Z2083,Z2083⟩,⟨Z3158,Z7243,Z3158,Z3158⟩⟩,⟨⟨Z593,Z5225,Z593,Z593⟩,⟨(R u96 Z1450 96),(R Z5978 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),(R Z6894 u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3445,Z7354,Z3445,Z3445⟩⟩,⟨⟨Z746,Z5416,Z746,Z746⟩,⟨(R u96 Z1606 96),Z6276,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2435 112),(R Z7072 u71 71),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3733,(R Z7493 u83 83),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4862,(R Z7648 u119 119),(R (R Z269 u2 2) u5 5)⟩,⟨Z1139,Z5658,Z1139,Z1139⟩,⟨Z1948,(R Z6564 u123 123),Z1948,Z1948⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7169 u71 71) u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z486,Z5096,(R (R Z7819 u116 116) u119 119),Z486⟩,⟨Z1337,Z5816,Z1337,Z1337⟩,⟨Z2146,Z6782,Z2146,Z2146⟩,⟨Z3208,(R Z7283 u119 119),Z3208,Z3208⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5284,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1499,Z6056,Z1499,Z1499⟩,⟨Z2315,(R Z6960 u83 83),Z2315,Z2315⟩,⟨Z3510,(R (R Z7384 u116 116) u119 119),Z3510,Z3510⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5472,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1649 96),Z6332,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R Z7092 u71 71),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3831,Z7530,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3877,(R Z7575 u83 83),(R u65 Z68 65)⟩,⟨Z991,Z5533,Z991,Z991⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6408 u83 83),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u53 (R u49 Z2698 49) 53),(R (R Z7114 u71 71) u119 119),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩⟩,⟨⟨Z297,Z4920,(R Z7684 u119 119),Z297⟩,⟨Z1201,Z5701,Z1201,Z1201⟩,⟨Z1974,(R Z6672 u116 116),Z1974,Z1974⟩,⟨Z3067,(R Z7198 u119 119),Z3067,Z3067⟩⟩,⟨⟨Z510,Z5150,Z510,Z510⟩,⟨Z1360,Z5851,Z1360,Z1360⟩,⟨Z2184,Z6834,Z2184,Z2184⟩,⟨Z3328,Z7315,Z3328,Z3328⟩⟩,⟨⟨Z668,Z5357,Z668,Z668⟩,⟨(R u32 Z1532 32),(R Z6128 u71 71),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),(R Z7041 u71 71),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3615,(R (R Z7419 u83 83) u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z160,Z4774,(R (R Z7595 u83 83) u123 123),Z160⟩,⟨Z1044,Z5561,Z1044,Z1044⟩,⟨(R u99 Z1846 99),(R (R Z6444 u83 83) u123 123),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7132 u71 71),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z372,Z5013,(R Z7727 u119 119),Z372⟩,⟨(R u96 Z1244 96),Z5746,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z6726,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u53 Z3119 53),(R Z7226 u83 83),(R u53 Z3119 53),(R u53 Z3119 53)⟩⟩,⟨⟨Z557,Z5182,Z557,Z557⟩,⟨(R (R Z1412 u83 83) u123 123),Z5870,(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨(R Z2238 u123 123),Z6875,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3399,Z7335,Z3399,Z3399⟩⟩,⟨⟨Z723,Z5396,Z723,Z723⟩,⟨(R u32 Z1577 32),(R Z6184 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2405 48),(R Z7058 u71 71),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3675,Z7469,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4817,(R (R Z7623 u83 83) u119 119),(R u65 Z226 65)⟩,⟨Z1116,Z5585,Z1116,Z1116⟩,⟨(R (R Z1922 u97 97) u117 117),Z6508,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2864,(R (R Z7156 u71 71) u123 123),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z449 65),Z5053,(R Z7768 u123 123),(R u65 Z449 65)⟩,⟨(R (R Z1305 u81 81) u121 121),Z5780,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2110,(R (R Z6746 u71 71) u123 123),Z2110,Z2110⟩,⟨Z3181,Z7250,Z3181,Z3181⟩⟩,⟨⟨Z600,Z5231,Z600,Z600⟩,⟨(R u96 Z1457 96),(R Z6008 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),(R Z6898 u71 71),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3454,Z7361,Z3454,Z3454⟩⟩,⟨⟨(R Z771 u71 71),Z5423,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u32 Z1629 32),(R Z6285 u123 123),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2461 48),(R Z7077 u71 71),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3759,(R (R Z7497 u83 83) u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z277,Z4877,(R Z7661 u116 116),Z277⟩,⟨Z1143,Z5668,Z1143,Z1143⟩,⟨Z1954,(R Z6616 u119 119),Z1954,Z1954⟩,⟨Z2988,Z7174,Z2988,Z2988⟩⟩,⟨⟨Z492,Z5108,(R (R Z7828 u119 119) u123 123),Z492⟩,⟨Z1341,Z5827,Z1341,Z1341⟩,⟨Z2159,(R Z6806 u83 83),Z2159,Z2159⟩,⟨Z3235,Z7293,Z3235,Z3235⟩⟩,⟨⟨Z646,Z5291,Z646,Z646⟩,⟨Z1503,Z6072,Z1503,Z1503⟩,⟨Z2327,(R (R Z6969 u83 83) u123 123),Z2327,Z2327⟩,⟨Z3531,(R Z7394 u119 119),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5483,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),(R Z6343 u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R (R Z7096 u71 71) u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3849,Z7543,Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z3881,(R Z7580 u83 83),Z87⟩,⟨Z1005,Z5538,Z1005,Z1005⟩,⟨(R u115 (R u99 Z1797 99) 115),(R Z6419 u83 83),(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,⟨(R u53 Z2736 53),(R Z7118 u71 71),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z309,Z4935,(R Z7706 u116 116),Z309⟩,⟨(R u32 Z1215 32),Z5707,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1991,(R Z6684 u123 123),Z1991,Z1991⟩,⟨Z3078,Z7208,Z3078,Z3078⟩⟩,⟨⟨Z519,Z5156,Z519,Z519⟩,⟨Z1375,Z5857,Z1375,Z1375⟩,⟨Z2188,(R Z6842 u116 116),Z2188,Z2188⟩,⟨Z3337,(R Z7320 u83 83),Z3337,Z3337⟩⟩,⟨⟨Z676,Z5363,Z676,Z676⟩,⟨(R u96 Z1546 96),(R Z6144 u71 71),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2364 48),(R Z7046 u71 71),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3632,Z7426,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z182,Z4783,(R Z7607 u83 83),Z182⟩,⟨Z1076,Z5565,Z1076,Z1076⟩,⟨Z1857,Z6461,Z1857,Z1857⟩,⟨(R u53 Z2789 53),(R Z7136 u71 71),(R u53 Z2789 53),(R u53 Z2789 53)⟩⟩,⟨⟨Z392,Z5019,Z7743,Z392⟩,⟨Z1254,Z5760,Z1254,Z1254⟩,⟨(R u112 Z2064 112),(R Z6733 u71 71),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3134,(R Z7234 u119 119),Z3134,Z3134⟩⟩,⟨⟨(R Z563 u67 67),Z5191,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1426 32),Z5934,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z6884 u71 71),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3418,Z7343,Z3418,Z3418⟩⟩,⟨⟨Z737,Z5405,Z737,Z737⟩,⟨(R u32 Z1582 32),(R Z6220 u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2410 48),(R Z7063 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3701,(R Z7479 u119 119),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4822,(R (R Z7629 u83 83) u119 119),(R u65 Z239 65)⟩,⟨Z1125,Z5597,Z1125,Z1125⟩,⟨Z1929,(R Z6520 u119 119),Z1929,Z1929⟩,⟨(R (R Z2887 u116 116) u119 119),(R (R Z7160 u71 71) u116 116),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z459,Z5072,(R Z7807 u116 116),Z459⟩,⟨Z1315,Z5788,Z1315,Z1315⟩,⟨(R (R Z2133 u97 97) u121 121),Z6753,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3190,(R Z7268 u119 119),Z3190,Z3190⟩⟩,⟨⟨Z614,Z5250,Z614,Z614⟩,⟨Z1478,(R Z6024 u123 123),Z1478,Z1478⟩,⟨Z2292,(R Z6919 u83 83),Z2292,Z2292⟩,⟨Z3488,(R Z7373 u119 119),Z3488,Z3488⟩⟩,⟨⟨(R Z775 u71 71),Z5429,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u32 Z1640 32),Z6296,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2471 48),(R (R Z7082 u71 71) u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3764,Z7504,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z284,Z4888,(R Z7665 u123 123),Z284⟩,⟨Z1147,Z5675,Z1147,Z1147⟩,⟨Z1958,(R Z6624 u123 123),Z1958,Z1958⟩,⟨(R (R Z2996 u114 114) u121 121),Z7178,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z498,Z5115,(R (R Z7844 u119 119) u123 123),Z498⟩,⟨Z1348,Z5832,Z1348,Z1348⟩,⟨Z2167,(R Z6811 u83 83),Z2167,Z2167⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7297,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z653,Z5302,Z653,Z653⟩,⟨Z1509,(R Z6088 u119 119),Z1509,Z1509⟩,⟨Z2335,(R Z6988 u119 119),Z2335,Z2335⟩,⟨Z3557,Z7403,Z3557,Z3557⟩⟩,⟨⟨Z923,Z5493,Z923,Z923⟩,⟨(R u96 Z1658 96),Z6356,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2647,(R (R (R Z7101 u71 71) u83 83) u116 116),Z2647,Z2647⟩,⟨Z3859,Z7549,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3864,(R Z7567 u83 83),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R Z933 u81 81) u114 114),Z5505,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6392,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u53 (R u49 Z2682 49) 53),(R (R Z7106 u71 71) u83 83),(R u53 (R u49 Z2682 49) 53),(R u53 (R u49 Z2682 49) 53)⟩⟩,⟨⟨Z290,Z4900,Z7672,Z290⟩,⟨Z1167,Z5692,Z1167,Z1167⟩,⟨Z1966,Z6644,Z1966,Z1966⟩,⟨Z3009,Z7185,Z3009,Z3009⟩⟩,⟨⟨Z503,Z5126,Z503,Z503⟩,⟨Z1353,Z5839,Z1353,Z1353⟩,⟨Z2176,Z6821,Z2176,Z2176⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7304,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z659,Z5330,Z659,Z659⟩,⟨Z1514,(R Z6106 u71 71),Z1514,Z1514⟩,⟨Z2341,(R Z7029 u123 123),Z2341,Z2341⟩,⟨Z3566,Z7410,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4749,(R Z7587 u83 83),(R u3 (R u1 Z100 1) 3)⟩,⟨(R Z1036 u83 83),Z5544,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1830,(R Z6429 u83 83),Z1830,Z1830⟩,⟨Z2748,(R (R Z7124 u71 71) u119 119),Z2748,Z2748⟩⟩,⟨⟨Z354,Z4946,Z7711,Z354⟩,⟨(R u96 Z1229 96),Z5734,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),(R Z6700 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3105,(R Z7219 u83 83),Z3105,Z3105⟩⟩,⟨⟨Z542,Z5171,Z542,Z542⟩,⟨Z1389,Z5862,Z1389,Z1389⟩,⟨(R Z2214 u35 35),Z6862,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3378,(R (R Z7326 u83 83) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z702,Z5380,Z702,Z702⟩,⟨(R u96 Z1557 96),(R (R Z6156 u71 71) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2385 112),(R (R Z7051 u71 71) u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3653,(R Z7440 u119 119),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z187,Z4793,(R (R Z7612 u83 83) u116 116),Z187⟩,⟨(R (R Z1093 u81 81) u117 117),Z5576,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6476,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2797,(R Z7149 u71 71),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z434 65),Z5036,(R Z7752 u123 123),(R u65 Z434 65)⟩,⟨Z1281,Z5770,Z1281,Z1281⟩,⟨(R u112 Z2073 112),(R Z6738 u71 71),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3155 u117 117),Z7240,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z588,Z5208,Z588,Z588⟩,⟨(R u96 Z1444 96),Z5964,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),(R Z6890 u71 71),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3437,(R Z7349 u119 119),Z3437,Z3437⟩⟩,⟨⟨Z743,Z5411,Z743,Z743⟩,⟨(R u96 Z1603 96),(R Z6244 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2432 112),(R Z7068 u71 71),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3710,(R Z7489 u83 83),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z263,Z4858,Z7644,Z263⟩,⟨Z1131,Z5648,Z1131,Z1131⟩,⟨Z1942,Z6552,Z1942,Z1942⟩,⟨Z2959,(R Z7166 u71 71),Z2959,Z2959⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5086,(R (R Z7813 u119 119) u123 123),(R (R Z481 u2 2) u9 9)⟩,⟨Z1333,Z5810,Z1333,Z1333⟩,⟨Z2142,Z6764,Z2142,Z2142⟩,⟨Z3202,(R Z7276 u123 123),Z3202,Z3202⟩⟩,⟨⟨Z622,Z5269,Z622,Z622⟩,⟨Z1490,Z6046,Z1490,Z1490⟩,⟨Z2312,(R Z6946 u83 83),Z2312,Z2312⟩,⟨Z3498,Z7378,Z3498,Z3498⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5459,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1646 96),Z6320,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),(R Z7088 u71 71),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3828,Z7524,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3874,(R (R Z7572 u83 83) u116 116),(R u65 Z65 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5526,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1753,(R Z6402 u83 83),Z1753,Z1753⟩,⟨(R u53 (R u49 Z2692 49) 53),(R Z7111 u71 71),(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩⟩,⟨⟨Z294,Z4909,Z7681,Z294⟩,⟨(R (R Z1198 u71 71) u119 119),Z5698,(R (R Z1198 u71 71) u119 119),(R (R Z1198 u71 71) u119 119)⟩,⟨Z1971,(R (R Z6660 u116 116) u119 119),Z1971,Z1971⟩,⟨(R (R Z3025 u51 51) u57 57),Z7190,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z507,Z5143,Z507,Z507⟩,⟨Z1357,Z5847,Z1357,Z1357⟩,⟨Z2180,Z6831,Z2180,Z2180⟩,⟨Z3320,Z7312,Z3320,Z3320⟩⟩,⟨⟨Z665,Z5337,Z665,Z665⟩,⟨Z1518,(R (R Z6120 u71 71) u83 83),Z1518,Z1518⟩,⟨Z2345,(R Z7038 u71 71),Z2345,Z2345⟩,⟨Z3596,(R Z7415 u83 83),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z4760,(R Z7592 u83 83),(R u3 Z150 3)⟩,⟨(R (R Z1040 u83 83) u116 116),Z5551,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R Z1843 u35 35),(R (R Z6434 u83 83) u119 119),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2775,(R Z7129 u71 71),Z2775,Z2775⟩⟩,⟨⟨Z360,Z4994,(R (R Z7719 u116 116) u119 119),Z360⟩,⟨(R u96 Z1238 96),Z5742,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),(R Z6713 u71 71),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z3113 53),(R (R Z7223 u83 83) u119 119),(R u53 Z3113 53),(R u53 Z3113 53)⟩⟩,⟨⟨Z550,Z5177,Z550,Z550⟩,⟨(R Z1409 u123 123),Z5867,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2228,Z6868,Z2228,Z2228⟩,⟨Z3394,(R (R Z7330 u83 83) u123 123),Z3394,Z3394⟩⟩,⟨⟨Z719,Z5393,Z719,Z719⟩,⟨(R u96 Z1561 96),Z6172,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2389 112),(R (R Z7055 u71 71) u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3660,Z7463,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4802,(R (R Z7616 u83 83) u123 123),(R Z191 u67 67)⟩,⟨Z1102,Z5582,Z1102,Z1102⟩,⟨Z1912,Z6492,Z1912,Z1912⟩,⟨Z2807,(R Z7153 u71 71),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z443 65),Z5045,Z7762,(R u65 Z443 65)⟩,⟨(R Z1301 u81 81),Z5777,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6743 u71 71),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3163,(R Z7244 u119 119),Z3163,Z3163⟩⟩,⟨⟨Z594,Z5227,Z594,Z594⟩,⟨(R u96 Z1451 96),Z5984,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),(R (R Z6895 u71 71) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3447,Z7355,Z3447,Z3447⟩⟩,⟨⟨Z747,Z5417,Z747,Z747⟩,⟨(R u96 Z1607 96),(R Z6278 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2436 112),(R Z7074 u71 71),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3735,(R Z7494 u83 83),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4864,Z7649,(R (R Z272 u2 2) u5 5)⟩,⟨Z1140,Z5661,Z1140,Z1140⟩,⟨Z1950,Z6604,Z1950,Z1950⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7170 u71 71) u123 123),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z488,Z5101,(R Z7823 u119 119),Z488⟩,⟨Z1338,Z5819,Z1338,Z1338⟩,⟨Z2151,(R Z6787 u116 116),Z2151,Z2151⟩,⟨Z3210,Z7286,Z3210,Z3210⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5286,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1500,Z6060,Z1500,Z1500⟩,⟨Z2317,(R Z6961 u83 83),Z2317,Z2317⟩,⟨Z3512,(R Z7388 u119 119),Z3512,Z3512⟩⟩,⟨⟨Z883,Z5473,Z883,Z883⟩,⟨(R u96 Z1651 96),(R Z6336 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2481 112),(R (R Z7093 u71 71) u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3842,Z7539,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3878,(R (R Z7576 u83 83) u123 123),(R u65 Z69 65)⟩,⟨Z992,Z5534,Z992,Z992⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6412 u83 83),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u53 (R u49 Z2699 49) 53),(R Z7115 u71 71),(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩⟩,⟨⟨Z298,Z4921,Z7690,Z298⟩,⟨(R u32 Z1209 32),Z5702,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1975,(R Z6674 u119 119),Z1975,Z1975⟩,⟨Z3073,(R Z7202 u83 83),Z3073,Z3073⟩⟩,⟨⟨Z511,Z5151,Z511,Z511⟩,⟨Z1362,Z5852,Z1362,Z1362⟩,⟨Z2185,Z6836,Z2185,Z2185⟩,⟨Z3331,(R Z7316 u119 119),Z3331,Z3331⟩⟩,⟨⟨Z669,Z5359,Z669,Z669⟩,⟨(R u32 Z1533 32),(R Z6137 u71 71),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),(R Z7042 u71 71),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3617,(R Z7420 u83 83),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z161,Z4775,(R Z7596 u83 83),Z161⟩,⟨(R u53 Z1046 53),Z5562,(R u53 Z1046 53),(R u53 Z1046 53)⟩,⟨(R u99 Z1848 99),(R Z6448 u83 83),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7133 u71 71) u119 119),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z377,Z5014,(R (R Z7728 u119 119) u123 123),Z377⟩,⟨(R u96 Z1245 96),Z5749,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),(R Z6727 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u53 Z3120 53),Z7228,(R u53 Z3120 53),(R u53 Z3120 53)⟩⟩,⟨⟨(R Z559 u67 67),Z5186,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1418 32),Z5871,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2242,(R Z6876 u123 123),Z2242,Z2242⟩,⟨Z3412,Z7336,Z3412,Z3412⟩⟩,⟨⟨Z724,Z5397,Z724,Z724⟩,⟨(R u32 Z1578 32),Z6192,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2406 48),(R Z7060 u71 71),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3677,(R Z7470 u119 119),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4818,(R Z7626 u83 83),(R u65 Z227 65)⟩,⟨Z1119,Z5586,Z1119,Z1119⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6512 u116 116),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2865,(R Z7157 u71 71),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z450 65),Z5055,(R Z7799 u119 119),(R u65 Z450 65)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5784,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2113,(R Z6747 u71 71),Z2113,Z2113⟩,⟨Z3182,Z7252,Z3182,Z3182⟩⟩,⟨⟨Z605,Z5234,Z605,Z605⟩,⟨(R u96 Z1458 96),Z6012,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),(R (R Z6899 u71 71) u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3456,Z7370,Z3456,Z3456⟩⟩,⟨⟨(R Z772 u71 71),Z5426,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u32 Z1632 32),(R Z6287 u123 123),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2462 48),(R (R Z7078 u71 71) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3760,(R Z7498 u83 83),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z281,Z4878,Z7662,Z281⟩,⟨Z1144,Z5669,Z1144,Z1144⟩,⟨Z1955,Z6620,Z1955,Z1955⟩,⟨Z2991,(R Z7175 u83 83),Z2991,Z2991⟩⟩,⟨⟨Z495,Z5109,(R Z7829 u119 119),Z495⟩,⟨Z1342,Z5828,Z1342,Z1342⟩,⟨Z2162,(R Z6807 u83 83),Z2162,Z2162⟩,⟨(R Z3260 u123 123),(R Z7294 u83 83),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z650,Z5294,Z650,Z650⟩,⟨Z1505,Z6076,Z1505,Z1505⟩,⟨Z2329,(R Z6970 u83 83),Z2329,Z2329⟩,⟨Z3533,(R Z7397 u123 123),Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5484,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),(R Z6344 u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),(R (R Z7097 u71 71) u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3852,(R Z7544 u123 123),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4733,(R Z7581 u83 83),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1008,Z5539,Z1008,Z1008⟩,⟨(R u115 (R u99 Z1799 99) 115),(R Z6420 u83 83),(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,⟨(R u53 Z2738 53),(R Z7120 u71 71),(R u53 Z2738 53),(R u53 Z2738 53)⟩⟩,⟨⟨Z310,Z4936,Z7707,Z310⟩,⟨(R u32 Z1216 32),Z5724,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1993,Z6688,Z1993,Z1993⟩,⟨Z3094,Z7212,Z3094,Z3094⟩⟩,⟨⟨Z522,Z5164,Z522,Z522⟩,⟨Z1376,Z5858,Z1376,Z1376⟩,⟨Z2189,(R Z6844 u119 119),Z2189,Z2189⟩,⟨Z3339,(R Z7321 u83 83),Z3339,Z3339⟩⟩,⟨⟨Z678,Z5372,Z678,Z678⟩,⟨(R u96 Z1547 96),(R (R Z6148 u71 71) u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2375 112),(R (R Z7047 u71 71) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3637,(R Z7430 u119 119),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z183,Z4785,(R (R Z7608 u83 83) u119 119),Z183⟩,⟨Z1082,Z5566,Z1082,Z1082⟩,⟨Z1859,Z6463,Z1859,Z1859⟩,⟨(R u53 Z2790 53),(R Z7145 u71 71),(R u53 Z2790 53),(R u53 Z2790 53)⟩⟩,⟨⟨(R Z401 u71 71),Z5020,(R Z7744 u119 119),(R Z401 u71 71)⟩,⟨Z1255,Z5761,Z1255,Z1255⟩,⟨(R u112 Z2065 112),(R Z6734 u71 71),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3141,Z7235,Z3141,Z3141⟩⟩,⟨⟨(R Z564 u67 67),Z5192,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1430 32),(R Z5938 u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),(R Z6885 u71 71),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3420,Z7345,Z3420,Z3420⟩⟩,⟨⟨Z738,Z5406,Z738,Z738⟩,⟨(R u96 Z1599 96),Z6224,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),(R (R Z7064 u71 71) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3703,Z7482,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4825,(R Z7631 u83 83),(R Z244 u71 71)⟩,⟨Z1126,Z5624,Z1126,Z1126⟩,⟨Z1930,Z6524,Z1930,Z1930⟩,⟨(R (R Z2888 u116 116) u119 119),(R (R Z7162 u71 71) u116 116),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z471,Z5078,(R Z7808 u119 119),Z471⟩,⟨Z1316,Z5792,Z1316,Z1316⟩,⟨(R (R Z2134 u97 97) u121 121),Z6756,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3191,Z7271,Z3191,Z3191⟩⟩,⟨⟨Z616,Z5255,Z616,Z616⟩,⟨Z1483,(R Z6032 u71 71),Z1483,Z1483⟩,⟨Z2295,Z6920,Z2295,Z2295⟩,⟨Z3489,Z7374,Z3489,Z3489⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5430,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1642 32),(R Z6300 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2472 112),(R Z7083 u71 71),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3793,Z7507,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z285,Z4892,Z7666,Z285⟩,⟨Z1148,Z5679,Z1148,Z1148⟩,⟨Z1959,Z6628,Z1959,Z1959⟩,⟨(R (R Z2997 u114 114) u121 121),Z7180,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z499,Z5117,(R Z7845 u119 119),Z499⟩,⟨Z1349,Z5833,Z1349,Z1349⟩,⟨Z2168,(R Z6813 u83 83),Z2168,Z2168⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7299,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z654,Z5306,Z654,Z654⟩,⟨Z1510,Z6092,Z1510,Z1510⟩,⟨Z2337,(R Z7010 u116 116),Z2337,Z2337⟩,⟨Z3559,(R Z7405 u116 116),Z3559,Z3559⟩⟩,⟨⟨Z926,Z5497,Z926,Z926⟩,⟨Z1712,Z6372,Z1712,Z1712⟩,⟨Z2648,(R (R Z7102 u71 71) u83 83),Z2648,Z2648⟩,⟨Z3860,(R Z7557 u119 119),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33350 ok33350)
