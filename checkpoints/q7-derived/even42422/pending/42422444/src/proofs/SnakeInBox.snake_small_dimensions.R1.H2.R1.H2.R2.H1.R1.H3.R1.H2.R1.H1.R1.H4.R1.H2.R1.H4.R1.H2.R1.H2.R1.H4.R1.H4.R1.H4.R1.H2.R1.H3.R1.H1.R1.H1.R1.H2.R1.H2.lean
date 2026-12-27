import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s33304 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375385) (lf 137449758998564) (lf 90117)) (node (lf 89462576903014139050622984) (lf 6420169582758764707864) (lf 675621314945531924) (lf 89462576903014139050622984)) (node (lf 128656686547147) (lf 9150422816960100646942) (lf 128656686547147) (lf 128656686547147)) (node (lf 958501) (lf 9371873829932193398836) (lf 958501) (lf 958501))) (node (node (lf 95118293082253) (lf 3522881) (lf 111057654333473) (lf 95118293082253)) (node (lf 16174686353) (lf 9371756720948718764056) (lf 1071939182068793366) (lf 16174686353)) (node (lf 14027432081) (lf 7822239234749645635624) (lf 14027432081) (lf 14027432081)) (node (lf 140203773255855) (lf 8855364999165921312826) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117108525703317) (lf 3309943) (lf 74770146344968) (lf 117108525703317)) (node (lf 4094124059) (lf 7600815248872875294748) (lf 129749620391972) (lf 4094124059)) (node (lf 1777753) (lf 9371756731943835041836) (lf 1777753) (lf 1777753)) (node (lf 140204310192311) (lf 9371927891819419615318) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663781805736280076) (lf 6346436645261274316816) (lf 747674507313201164) (lf 85837127663781805736280076)) (node (lf 1056825) (lf 7896134290838605381660) (lf 135247849619506) (lf 1056825)) (node (lf 14832738461) (lf 9371765740242601426990) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345000124) (lf 141297176576020) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1630345) (lf 3359007) (lf 1157560355305472038) (lf 1630345)) (node (lf 4094009381) (lf 7379409281792660979736) (lf 8781397857995132813332) (lf 4094009381)) (node (lf 130306155323533) (lf 8043735266125826129950) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129453998121) (lf 9371783759039157452854) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9961593105863934074890) (lf 3342667) (lf 141303082745960) (lf 9961593105863934074890)) (node (lf 93089501971846011145191444) (lf 7527172385566955733016) (lf 108856349065242) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 7822320299542938452008) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 9298239979323086733370) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10256777044238889312274) (lf 3441021) (lf 1107960283042971656) (lf 10256777044238889312274)) (node (lf 4094124077) (lf 9371720694350722990108) (lf 1107996566926999588) (lf 4094124077)) (node (lf 16711885013) (lf 9371783753541599313964) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812229816) (lf 137449759055994) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664234464075638292494) (lf 7379472327789397770256) (lf 675618013994729486) (lf 86441664234464075638292494)) (node (lf 1450145) (lf 9298239962830412316700) (lf 1098989367538040900) (lf 1450145)) (node (lf 14967070879) (lf 7822338317239982850094) (lf 14967070879) (lf 14967070879)) (node (lf 140204578824383) (lf 88520753217558) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 40134926082057) (lf 3244331) (lf 108856349327393) (lf 40134926082057)) (node (lf 3154436111) (lf 7527028270378879615000) (lf 9224317874148572020756) (lf 3154436111)) (node (lf 100948774286038799349235726) (lf 6862963506918730334248) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 9150512902146787754038) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361882121) (lf 3424597) (lf 1108019656671526945) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 7896161310237346398232) (lf 137447141310490) (lf 93696104730989123407855654)) (node (lf 1098999269854716114) (lf 9371873823335123632168) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104664576181) (lf 9298239987019668127816) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84628054252200188107194376) (lf 6641512492847125954576) (lf 945830694041976840) (lf 84628054252200188107194376)) (node (lf 12684992669) (lf 8043591149838238384156) (lf 1108016358136594468) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 7896134299634698403884) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067032763) (lf 1157506477490077708) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319069) (lf 7527082309176361648144) (lf 1098956382188896270) (lf 1319069)) (node (lf 179226167328839) (lf 6420241643651337650206) (lf 945864780378947654) (lf 179226167328839)) (node (lf 729169) (lf 8855419035764380090414) (lf 729169) (lf 729169)) (node (lf 3227907) (lf 141300532297754) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1812045835) (lf 3309875) (lf 134151224066116) (lf 1812045835)) (node (lf 7583703087) (lf 6641611576436974796824) (lf 1062931982679572502) (lf 7583703087)) (node (lf 5436465229) (lf 8043564134837543878696) (lf 5436465229) (lf 5436465229)) (node (lf 69826438094895) (lf 9372080996614564446262) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1812127763) (lf 3514795) (lf 666607514057605128) (lf 1812127763)) (node (lf 3825639449) (lf 6862900449926877265948) (lf 1098969576328445988) (lf 3825639449)) (node (lf 103367511432038939215052822) (lf 6862972516317008347180) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1684412239320891446) (lf 8855401038958056620110) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 50031738707987) (lf 7600761199080276983824) (lf 639588117464072204) (lf 50031738707987)) (node (lf 12819325087) (lf 8855274910680699322396) (lf 1125991174495567910) (lf 12819325087)) (node (lf 8389369947) (lf 7379508373079091216430) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 78069889245198) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 161631833538599) (lf 7822320286348798918672) (lf 1107963581578117134) (lf 161631833538599)) (node (lf 99135754527527676485861384) (lf 7896017198347805163550) (lf 1126034055449444456) (lf 99135754527527676485861384)) (node (lf 1777825) (lf 7822257255745224917044) (lf 1777825) (lf 1777825)) (node (lf 3178765) (lf 4563697697) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1409359877) (lf 3490073) (lf 91268122705958) (lf 1409359877)) (node (lf 828759099802173576) (lf 7379400274593406222360) (lf 747678904554389524) (lf 828759099802173576)) (node (lf 59928551710789) (lf 7600959365160463040542) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 8043744285419708792884) (lf 16040911015) (lf 16040911015))) (node (node (lf 94568470151309) (lf 3260743) (lf 1157555959674814538) (lf 94568470151309)) (node (lf 1378133375302656018) (lf 7600878297068635340824) (lf 909809595080851478) (lf 1378133375302656018)) (node (lf 1728595) (lf 9297978760649094119464) (lf 1728595) (lf 1728595)) (node (lf 9372026984762365821102) (lf 7896161328929044070458) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 116558702772373) (lf 3449251) (lf 1062924286098096136) (lf 116558702772373)) (node (lf 8254873651) (lf 9297915703657241051164) (lf 137447141310500) (lf 8254873651)) (node (lf 5973401625) (lf 7600878308063751618604) (lf 5973401625) (lf 5973401625)) (node (lf 9372063017957968232630) (lf 9298239996915272777818) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 990879889489035404) (lf 7379454313390888255504) (lf 909804095509397516) (lf 990879889489035404)) (node (lf 1564861) (lf 9371873816738053865500) (lf 1071967769371164722) (lf 1564861)) (node (lf 6376087631) (lf 7822257252446690033710) (lf 6376087631) (lf 6376087631)) (node (lf 69827243729007) (lf 945837291111456788) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 1368215) (lf 3490079) (lf 17247535154) (lf 1368215)) (node (lf 7315234829) (lf 7895918115857467949080) (lf 945837291111596052) (lf 7315234829)) (node (lf 8707854109071898132620) (lf 9298122870339612098590) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 8043681236124437119030) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938927759) (lf 3359055) (lf 141303753916520) (lf 96217938927759)) (node (lf 103366442524820) (lf 8043681219631762702360) (lf 129749620129818) (lf 103366442524820)) (node (lf 64327135158293) (lf 9298059825442386935848) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846332147) (lf 7822338331533634011208) (lf 16846332147) (lf 16846332147))) (node (node (lf 118208171548823) (lf 3359103) (lf 7305658325498614562824) (lf 118208171548823)) (node (lf 4094074909) (lf 7895990175650529263644) (lf 1098993765584617508) (lf 4094074909)) (node (lf 16711884953) (lf 7896107278036934131756) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979483) (lf 74769206878216) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 122606218043535) (lf 8043555114444149587984) (lf 945833992576516110) (lf 122606218043535)) (node (lf 46734412161093) (lf 6346436652957855711262) (lf 1108000964973576260) (lf 46734412161093)) (node (lf 17114587343) (lf 7896134300734210031662) (lf 17114587343) (lf 17114587343)) (node (lf 2105473) (lf 1071945232067444758) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10268844169) (lf 3375405) (lf 115454224400417) (lf 10268844169)) (node (lf 61026049777679) (lf 9371702677753190219800) (lf 9076861015148939018260) (lf 61026049777679)) (node (lf 114912858300559) (lf 7822194198753371848744) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091565) (lf 9298113876334496874550) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 82209907429036952849072140) (lf 3424599) (lf 5460866824533992112136) (lf 82209907429036952849072140)) (node (lf 855785096552431766) (lf 8855401009271242670104) (lf 1062964968028782618) (lf 855785096552431766)) (node (lf 1761367) (lf 9371900844932887904296) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 7896161338824648720460) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7969822190145161576596) (lf 7600743184681767469072) (lf 1107960283043233800) (lf 7969822190145161576596)) (node (lf 4228341815) (lf 7527091322972686172188) (lf 1126035154961088548) (lf 4228341815)) (node (lf 138003542139083) (lf 7896161321232462676012) (lf 138003542139083) (lf 138003542139083)) (node (lf 138004481663163) (lf 141296639967244) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 3020234789) (lf 9371756716550672252944) (lf 7305658328797149446158) (lf 3020234789)) (node (lf 127008023060679) (lf 7600833264370896437278) (lf 1062960569982451786) (lf 127008023060679)) (node (lf 106390194915959185433296928) (lf 9372026949020989390894) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3318163) (lf 10805379098) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033287691) (lf 3359031) (lf 137449758998596) (lf 5033287691)) (node (lf 3288670225) (lf 7527055291976643887128) (lf 1125982378402283542) (lf 3288670225)) (node (lf 5436448841) (lf 9371729708147047514152) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090831) (lf 8855337977568157040698) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5570256915) (lf 3285391) (lf 7305577260705321746440) (lf 5570256915)) (node (lf 8120639513) (lf 7822131141761518780444) (lf 108856349179940) (lf 8120639513)) (node (lf 135804250415255) (lf 7822203208151649861676) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775538359) (lf 9298239990318203011150) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 85232590957988797898440714) (lf 9371648630159615164432) (lf 666609715228344332) (lf 85232590957988797898440714)) (node (lf 17114325175) (lf 7600959364060951412764) (lf 9076707902657212792870) (lf 17114325175)) (node (lf 6241820701) (lf 7896017207143898185774) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792886373586534460) (lf 891790796242821134) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 127005875314855) (lf 8043699229632225706000) (lf 909805197034340366) (lf 127005875314855)) (node (lf 972891882211819656) (lf 7527091324072197799966) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1925351) (lf 7527172400960118521908) (lf 1925351) (lf 1925351)) (node (lf 3293455) (lf 108856349065249) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 2483134469) (lf 3277083) (lf 1157536166049300518) (lf 2483134469)) (node (lf 828759099802173576) (lf 8043483061248158040088) (lf 945837291111481364) (lf 828759099802173576)) (node (lf 100344827939109294114947140) (lf 8855337962174994251806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1108016365720617126) (lf 9372080995515052818484) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 918828892453732493) (lf 3424585) (lf 141301337882706) (lf 918828892453732493)) (node (lf 29140480991253) (lf 9297978751853001097240) (lf 8707809041183276679190) (lf 29140480991253)) (node (lf 1522266157712302098) (lf 7600896320263237877800) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 62129856946281) (lf 9150548933142830039098) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 3187075) (lf 74771354386440) (lf 1237015)) (node (lf 12752224443) (lf 6715389547731715719196) (lf 1098987168514752548) (lf 12752224443)) (node (lf 8120901705) (lf 9371765739143089799212) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393833) (lf 9298276037806919712880) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 17044242358287) (lf 7895963147455695224848) (lf 1125976880844406796) (lf 17044242358287)) (node (lf 2105535) (lf 9371900838335818137628) (lf 130849266532402) (lf 2105535)) (node (lf 8523604055) (lf 9297996778346138517550) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711704186634747966) (lf 1098959680723755028) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1122313) (lf 3227943) (lf 10805379122) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 9297870665461944008728) (lf 81370840334356) (lf 90673421238059478307602444)) (node (lf 44535523106831) (lf 9298140884738121613342) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 9371846809433940754486) (lf 1941613) (lf 1941613))) (node (node (lf 927837191354318991) (lf 3162451) (lf 1157559260491448428) (lf 927837191354318991)) (node (lf 1499191) (lf 7600977376260437671960) (lf 91264028819482) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 7896125290236420390952) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315731) (lf 9371873840927309676616) (lf 16846315731) (lf 16846315731))) (node (node (lf 118209782210711) (lf 3473791) (lf 74771354501128) (lf 118209782210711)) (node (lf 8389107741) (lf 9371729701549977747484) (lf 130849266532388) (lf 8389107741)) (node (lf 52232909905947) (lf 9371846803936382615596) (lf 52232909905947) (lf 52232909905947)) (node (lf 1702428837122097210) (lf 1157533965012746248) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 999903581619609742) (lf 6641611572038928285712) (lf 747675606019506190) (lf 999903581619609742)) (node (lf 4899512325) (lf 6862945487022662680606) (lf 135247849914436) (lf 4899512325)) (node (lf 778329) (lf 9371873826633658515502) (lf 778329) (lf 778329)) (node (lf 1056881) (lf 1157562553255018518) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13490135177) (lf 3506477) (lf 10805379140) (lf 13490135177)) (node (lf 1071953480082833550) (lf 6862963498122637312024) (lf 1071939182068449302) (lf 1071953480082833550)) (node (lf 131405532717199) (lf 6641611585233067819048) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399415980) (lf 9150548930943806783542) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7674566190327676371080) (lf 3490139) (lf 7305541231908302716936) (lf 7674566190327676371080)) (node (lf 9076653869361651826838) (lf 9372026936926361485336) (lf 91262820859940) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 9371909852132142661672) (lf 47834326425623) (lf 47834326425623)) (node (lf 1117027414004367540) (lf 9371909871923351961676) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 32437673631771) (lf 9371630615761105649680) (lf 7748542312855034740744) (lf 32437673631771)) (node (lf 4228309039) (lf 9297978754052024352796) (lf 891803990382641190) (lf 4228309039)) (node (lf 138003407855819) (lf 9298122878036193493036) (lf 138003407855819) (lf 138003407855819)) (node (lf 9372081034554964132026) (lf 1157559254048997388) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3557138469) (lf 7896026197850478526480) (lf 78069889384462) (lf 3557138469)) (node (lf 1646665) (lf 7379481342685233922078) (lf 1098993765584797778) (lf 1646665)) (node (lf 2105567) (lf 7379517383576880857140) (lf 2105567) (lf 2105567)) (node (lf 3449251) (lf 141303216979994) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 3391803) (lf 1157554859894734918) (lf 1155085)) (node (lf 11879702697) (lf 6715425574329711493144) (lf 82467935895574) (lf 11879702697)) (node (lf 5436416017) (lf 7600869298665473605672) (lf 5436416017) (lf 5436416017)) (node (lf 140203907735759) (lf 7600977394952135344186) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 29139004497941) (lf 3441009) (lf 9002677715489687502856) (lf 29139004497941)) (node (lf 16711622839) (lf 9150296715071022415900) (lf 130849266090020) (lf 16711622839)) (node (lf 135804116164807) (lf 7379508371979579588652) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775440087) (lf 9298122900026426048596) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 33537051025429) (lf 6641539514444890226704) (lf 1125976880844062732) (lf 33537051025429)) (node (lf 516153) (lf 8855337961075482624028) (lf 1098969576328986662) (lf 516153)) (node (lf 14832853205) (lf 7379517380278345973806) (lf 14832853205) (lf 14832853205)) (node (lf 139105067180221) (lf 141296774479886) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1384489) (lf 9298122862643030704144) (lf 1062927584633618446) (lf 1384489)) (node (lf 1486230763086635018) (lf 9297978755151535980574) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 893033) (lf 9371846808334429126708) (lf 893033) (lf 893033)) (node (lf 3457297) (lf 6979616801) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 4630814725) (lf 3440925) (lf 141298385092646) (lf 4630814725)) (node (lf 163830319906826) (lf 6420178589958019465240) (lf 1125981278890655764) (lf 163830319906826)) (node (lf 114912724082829) (lf 8043699237328807100446) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121032745) (lf 7896044233139708969014) (lf 8121032745) (lf 8121032745))) (node (node (lf 43433863553039) (lf 3195211) (lf 1157559258746617938) (lf 43433863553039)) (node (lf 64325255864357) (lf 7822257240352062128152) (lf 9224434968838395494422) (lf 64325255864357)) (node (lf 119861130461395) (lf 9150422822457658785832) (lf 119861130461395) (lf 119861130461395)) (node (lf 111225898279994892218925104) (lf 9150566947541339553850) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47832447000599) (lf 3342715) (lf 74773770305544) (lf 47832447000599)) (node (lf 16778756283) (lf 7822194192156302082076) (lf 111057654333476) (lf 16778756283)) (node (lf 14564384969) (lf 7822257251347178405932) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955257345633878072) (lf 88520216551438) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52228882915343) (lf 6420241635954756255760) (lf 666610812592488462) (lf 52228882915343)) (node (lf 2105533) (lf 8855419025868775440412) (lf 1098987168514752580) (lf 2105533)) (node (lf 8523603999) (lf 7822320302841473335342) (lf 8523603999) (lf 8523603999)) (node (lf 140204578889967) (lf 82472029421590) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 40134925950981) (lf 3424553) (lf 141303619682354) (lf 40134925950981)) (node (lf 129754989985965) (lf 6641584554839210524696) (lf 7748542319452104507412) (lf 129754989985965)) (node (lf 61028197556239) (lf 9372080983420424912926) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727060930605) (lf 8043699250522946633782) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898509) (lf 3293523) (lf 1157559260625666158) (lf 44531361898509)) (node (lf 65424633258007) (lf 7822347312344609701912) (lf 115454224400410) (lf 65424633258007)) (node (lf 119311307530389) (lf 7896134297435675148328) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528305913909) (lf 9371900862525073948744) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 48932092846101) (lf 5829855753602429288464) (lf 1071931485487251464) (lf 48932092846101)) (node (lf 16980091067) (lf 7527082315773431414812) (lf 1071986461069115428) (lf 16980091067)) (node (lf 50033349713947) (lf 8043699245025388494892) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204713140443) (lf 1157560353292206088) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 270365) (lf 7822203192758487072784) (lf 909805195020763150) (lf 270365)) (node (lf 1630279) (lf 7895963155152276619294) (lf 1126030756914511940) (lf 1630279)) (node (lf 761945) (lf 8855401021365870575662) (lf 761945) (lf 761945)) (node (lf 2105585) (lf 4563673114) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110512261177481) (lf 3162419) (lf 130849266237473) (lf 110512261177481)) (node (lf 1450033) (lf 7822194189957278826520) (lf 891795194289356822) (lf 1450033)) (node (lf 8781650092566125297806) (lf 7527055300772736909352) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 9150666024534118629430) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 3408225) (lf 639585917232857096) (lf 1543675923)) (node (lf 3825655849) (lf 6346391615862070296604) (lf 945847186716147748) (lf 3825655849)) (node (lf 65426780905495) (lf 9372062974519473537064) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511255) (lf 9372081008709192351820) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50029859659795) (lf 6420169578360718196752) (lf 1062924286098735112) (lf 50029859659795)) (node (lf 8523341871) (lf 7600896313666168111132) (lf 1062940778772856870) (lf 8523341871)) (node (lf 1126021967399051466) (lf 9150666019036560490540) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 68727732084845) (lf 141296773922830) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 30239724216359) (lf 7600896307069098344464) (lf 78072305451022) (lf 30239724216359)) (node (lf 57729259986953) (lf 6715425577628246376478) (lf 1099008059235991656) (lf 57729259986953)) (node (lf 2105565) (lf 9371765743541136310324) (lf 2105565) (lf 2105565)) (node (lf 3383707) (lf 91262015537185) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42334217707533) (lf 3408193) (lf 1157562556476244038) (lf 42334217707533)) (node (lf 11879686289) (lf 7600869289869380583448) (lf 909809593067536406) (lf 11879686289)) (node (lf 16174948559) (lf 9371756729744811786280) (lf 16174948559) (lf 16174948559)) (node (lf 140203773485231) (lf 9298077849736501100602) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801187861) (lf 3539313) (lf 675614715459846152) (lf 46732801187861)) (node (lf 12416524441) (lf 6641584557038233780252) (lf 108856349327396) (lf 12416524441)) (node (lf 9076798002144061571270) (lf 7896017206044386557996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421687) (lf 9372026969911710318676) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 51131384569883) (lf 7822131135164449013776) (lf 76972793561100) (lf 51131384569883)) (node (lf 499761) (lf 7822338307344378200092) (lf 115454224400434) (lf 499761)) (node (lf 14832804045) (lf 7896026214343152943150) (lf 14832804045) (lf 14832804045)) (node (lf 139104664395965) (lf 1157560353694859278) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57727112241189) (lf 9372080975723843518480) (lf 675621309711040532) (lf 57727112241189)) (node (lf 129206509478091) (lf 7822257243650597011486) (lf 129206509478091) (lf 129206509478091)) (node (lf 958573) (lf 8043699249423435006004) (lf 958573) (lf 958573)) (node (lf 3211543) (lf 141303216980004) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 141304022384676) (lf 155653)) (node (lf 89464347826477860678582280) (lf 6641530511643681980440) (lf 81366276587540) (lf 89464347826477860678582280)) (node (lf 128657491853515) (lf 9297996769550045495326) (lf 128657491853515) (lf 128657491853515)) (node (lf 565285) (lf 7896161325630509187124) (lf 565285) (lf 565285))) (node (node (lf 112710479126669) (lf 3547567) (lf 111061479784522) (lf 112710479126669)) (node (lf 32439284441139) (lf 6863008534118911098904) (lf 1098960780235669526) (lf 32439284441139)) (node (lf 16174948553) (lf 7896026211044618059816) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762366017742) (lf 9150512904345811009594) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136316053) (lf 3375481) (lf 74771354304520) (lf 117110136316053)) (node (lf 67624059232283) (lf 7822176177757792567324) (lf 130849266237476) (lf 67624059232283)) (node (lf 5973401685) (lf 6863008545114027376684) (lf 5973401685) (lf 5973401685)) (node (lf 135805189939383) (lf 9298239994716249522262) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663781805736230924) (lf 6420223621556246741008) (lf 747674508521160716) (lf 85837127663781805736230924)) (node (lf 401441) (lf 8043708243428550230044) (lf 137447141310514) (lf 401441)) (node (lf 16980353181) (lf 7379535394676855488558) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 88520618557460) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1237135) (lf 3408159) (lf 1125991177113255974) (lf 1237135)) (node (lf 3020201997) (lf 7526983234382605828120) (lf 9002758786880050085908) (lf 3020201997)) (node (lf 130306960629901) (lf 8855392005370522796062) (lf 130306960629901) (lf 130306960629901)) (node (lf 66527500509225) (lf 7527172402059630149686) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9961593105864873598986) (lf 3391821) (lf 130852689133672) (lf 9961593105864873598986)) (node (lf 93091568025198314593337364) (lf 7600959361861928157208) (lf 111055640756250) (lf 93091568025198314593337364)) (node (lf 51132995625029) (lf 7896107275837910876200) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731607728) (lf 9372026955618059157562) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10256777044239291965458) (lf 3473789) (lf 1125974681820889096) (lf 10256777044239291965458)) (node (lf 4094124061) (lf 6641611578635998052380) (lf 1126010965704917028) (lf 4094124061)) (node (lf 14564368537) (lf 7527172396562072010796) (lf 14564368537) (lf 14564368537)) (node (lf 1153058410315055288) (lf 1157502079175065608) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 86441664369572614550798358) (lf 7527046280379342618640) (lf 675618016410648590) (lf 86441664369572614550798358)) (node (lf 2105521) (lf 9372026939125384740892) (lf 1107996566926999620) (lf 2105521)) (node (lf 14967038159) (lf 8043699246124900122670) (lf 14967038159) (lf 14967038159)) (node (lf 9445881521099733975230) (lf 141297311350806) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740061028098951421956) (lf 3260715) (lf 108860308766788) (lf 9740061028098951421956)) (node (lf 7449468967) (lf 7600815246673852039192) (lf 1071938082557460500) (lf 7449468967)) (node (lf 100949364644900102929432590) (lf 7379472340983537303592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091627) (lf 9298086854736732602422) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44533509398537) (lf 3490133) (lf 1157560360539963508) (lf 44533509398537)) (node (lf 93696104730989123407855638) (lf 8855392002071987912728) (lf 108858631045146) (lf 93696104730989123407855638)) (node (lf 990910679573217428) (lf 7896161319033439420456) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 134706483601589) (lf 9372026963314640552008) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 84122774184073) (lf 6715299469142098378768) (lf 74773770567688) (lf 84122774184073)) (node (lf 16980091053) (lf 9371756723147742019612) (lf 1126030756914511908) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 8043708252224643252268) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578857179) (lf 1157507577001721868) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1319065) (lf 7822230214356251344912) (lf 1107963581577854990) (lf 1319065)) (node (lf 118211393167559) (lf 6641602572536254922782) (lf 9002956972751445442630) (lf 118211393167559)) (node (lf 1056857) (lf 9371927869829187059758) (lf 1056857) (lf 1056857)) (node (lf 3260675) (lf 111059332055066) (lf 3260675) (lf 3260675)))) (node (node (node (lf 106507) (lf 3326259) (lf 141303619682372) (lf 106507)) (node (lf 3288703017) (lf 6715398552731947221016) (lf 1071939182068531222) (lf 3288703017)) (node (lf 5436465225) (lf 8855220874082240544808) (lf 5436465225) (lf 5436465225)) (node (lf 1648379043718479918) (lf 7527172404258653405242) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 3422740499) (lf 3539297) (lf 6124985639985762959368) (lf 3422740499)) (node (lf 8120639541) (lf 7379409283991684235292) (lf 1107976775717404708) (lf 8120639541)) (node (lf 119311441748167) (lf 7379481350381815316524) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684415537855774774) (lf 9150548944137946316878) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50031738707979) (lf 7822122127965194256400) (lf 9002650696090946486284) (lf 50031738707979)) (node (lf 17114325179) (lf 9150422815860589019164) (lf 891803992664358950) (lf 17114325179)) (node (lf 6241869853) (lf 7527082325669036064814) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419772) (lf 88520216051726) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 100617059377319) (lf 7896107262643771342864) (lf 1125977980356034574) (lf 100617059377319)) (node (lf 118761216090310) (lf 8043591150937750011934) (lf 118761216090310) (lf 118761216090310)) (node (lf 2105553) (lf 7896044232040197341236) (lf 2105553) (lf 2105553)) (node (lf 3293453) (lf 10805084196) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 2483101701) (lf 3522841) (lf 141298384797734) (lf 2483101701)) (node (lf 101166882300070) (lf 7526974227183351070744) (lf 81367216193556) (lf 101166882300070)) (node (lf 42336231399437) (lf 7822320294045380313118) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781959) (lf 9371909858729212428340) (lf 16577781959) (lf 16577781959))) (node (node (lf 112160656195725) (lf 3293511) (lf 1157559258209747018) (lf 112160656195725)) (node (lf 1378133375436873746) (lf 7822239225953552613400) (lf 8781559988681230073878) (lf 1378133375436873746)) (node (lf 50033618231379) (lf 9371765736944066543656) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372026984762097385646) (lf 8043735281518988918842) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 116560313385109) (lf 3473785) (lf 1098953083653931016) (lf 116560313385109)) (node (lf 67623924949019) (lf 9371702679952213475356) (lf 909835981346619428) (lf 67623924949019)) (node (lf 5973385289) (lf 7822239236948668891180) (lf 5973385289) (lf 5973385289)) (node (lf 9372063017957162926262) (lf 9372026973210245202010) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 990895282853224596) (lf 7527028265980833103888) (lf 945832893065232396) (lf 990895282853224596)) (node (lf 1564857) (lf 7896161312436369653788) (lf 115455700910130) (lf 1564857)) (node (lf 8523604059) (lf 8043618181331607306286) (lf 8523604059) (lf 8523604059)) (node (lf 69827243728991) (lf 945837294265974804) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 1630359) (lf 3522847) (lf 141300532297778) (lf 1630359)) (node (lf 26941055082509) (lf 8043492068447412797464) (lf 81370840186900) (lf 26941055082509)) (node (lf 1062970472298815628) (lf 9371909846634584522782) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16846282987) (lf 8855337975369133785142) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124972175) (lf 3457359) (lf 137449758998632) (lf 113810124972175)) (node (lf 134153036562613) (lf 8855337958876459368472) (lf 130849265975322) (lf 134153036562613)) (node (lf 64327672045637) (lf 9371846801737359360040) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662547) (lf 9371864833728054919240) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282175639) (lf 3383707) (lf 7748380183268449107976) (lf 12282175639)) (node (lf 8389107765) (lf 8043564128240474112028) (lf 1108000964973576228) (lf 8389107765)) (node (lf 1794139) (lf 8043681230626878980140) (lf 1794139) (lf 1794139)) (node (lf 69827377979451) (lf 747672307484598280) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 855771900802154638) (lf 8855211853688846254096) (lf 78072305106958) (lf 855771900802154638)) (node (lf 5167980613) (lf 6420223629252828135454) (lf 129749620686916) (lf 5167980613)) (node (lf 14966972575) (lf 8855364992568851546158) (lf 14966972575) (lf 14966972575)) (node (lf 1056895) (lf 1157559254720086038) (lf 1056895) (lf 1056895)))) (node (node (node (lf 11342585993) (lf 3391789) (lf 115457378631748) (lf 11342585993)) (node (lf 91277957943850287122137102) (lf 6420241640352802766872) (lf 82465788215318) (lf 91277957943850287122137102)) (node (lf 122609439695047) (lf 7895981175048344272936) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057627309) (lf 9371900852629469298742) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 82209907429036952849072136) (lf 3539287) (lf 630578717038575624) (lf 82209907429036952849072136)) (node (lf 1107989974287311014) (lf 9298122867041077215256) (lf 1098993765584617498) (lf 1107989974287311014)) (node (lf 65426915254355) (lf 8043744278822639026216) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664330421) (lf 8043735291414593568844) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7969822190145161576584) (lf 7822104113566684741648) (lf 1125974681821151240) (lf 7969822190145161576584)) (node (lf 4228341807) (lf 7822239228152575868956) (lf 91264028917798) (lf 4228341807)) (node (lf 122610245066955) (lf 8043735273822407524396) (lf 122610245066955) (lf 122610245066955)) (node (lf 9372081034555501134042) (lf 141296640262156) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 29139809902597) (lf 7379517363785671557136) (lf 7453232281387094294542) (lf 29139809902597)) (node (lf 14430052551) (lf 7822194193255813709854) (lf 1071967769371410506) (lf 14430052551)) (node (lf 1827037) (lf 9372062977818008420398) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 17247830042) (lf 3326211) (lf 3326211)))) (node (node (node (lf 221195) (lf 3424567) (lf 141304022384708) (lf 221195)) (node (lf 7583703081) (lf 7600842268271616311320) (lf 747680006079299606) (lf 7583703081)) (node (lf 7583965261) (lf 6715425583125804515368) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735783) (lf 9150485882748046737466) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5570453523) (lf 3309935) (lf 7748299118475156291592) (lf 5570453523)) (node (lf 12416639157) (lf 7895918118056491204636) (lf 111055640870948) (lf 12416639157)) (node (lf 122609976631495) (lf 9371729710346070769708) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204444672231) (lf 9372026966613175435342) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 85232590957989897410068490) (lf 6198817656675055681552) (lf 675616914483101708) (lf 85232590957989897410068490)) (node (lf 12819226783) (lf 7822320292945868685340) (lf 8707809049979369701414) (lf 12819226783)) (node (lf 8389369933) (lf 8043591159733843034158) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245805) (lf 891801246435426318) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15503532199) (lf 9371864802941729341456) (lf 945833994053369870) (lf 15503532199)) (node (lf 118761216090248) (lf 7600878300367170224158) (lf 118761216090248) (lf 118761216090248)) (node (lf 1990887) (lf 7600959377255090946100) (lf 1990887) (lf 1990887)) (node (lf 3326223) (lf 141300532297764) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 4630618117) (lf 3293467) (lf 1157540564095877158) (lf 4630618117)) (node (lf 101166882300040) (lf 9371648634557661675544) (lf 81370840072212) (lf 101166882300040)) (node (lf 100344827939109294114947084) (lf 9150485867354883948574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121098345) (lf 7379535399074901999670) (lf 8121098345) (lf 8121098345))) (node (node (lf 1171471) (lf 3457353) (lf 1157554860700041298) (lf 1171471)) (node (lf 64324987412517) (lf 9371765728147973521432) (lf 9002956946363166375958) (lf 64324987412517)) (node (lf 1522266157846519826) (lf 7896044225443127574568) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 111225898279995991999184976) (lf 9298122885732774887482) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 17044108140563) (lf 3219847) (lf 891787497707962376) (lf 17044108140563)) (node (lf 137451705696443) (lf 6862963500321660567580) (lf 1107994367903711268) (lf 137451705696443)) (node (lf 5973286937) (lf 7379535393577343860780) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950943320) (lf 9372063014101892137072) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 34636696870935) (lf 8043537100045640073232) (lf 8707773006888699510796) (lf 34636696870935)) (node (lf 1548473) (lf 8855401011470265925660) (lf 134148204068914) (lf 1548473)) (node (lf 6376054815) (lf 9371783754641110941742) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186634616894) (lf 1157559254585868308) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13745036271621) (lf 3260711) (lf 17247830066) (lf 13745036271621)) (node (lf 130304007577741) (lf 9371657641756916432920) (lf 1062930883168206868) (lf 130304007577741)) (node (lf 61028197556295) (lf 9371927861033094037534) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194637) (lf 7600977392753112088630) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 3195219) (lf 1157560360003092588) (lf 1187857)) (node (lf 65424767508519) (lf 7822338305145354944536) (lf 4563812378) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 8043699242826365239336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 7896161336625625464904) (lf 2007157) (lf 2007157))) (node (node (lf 963870386419859607) (lf 3506559) (lf 891787497708077064) (lf 963870386419859607)) (node (lf 12685107381) (lf 6715425576528734748700) (lf 134148204068900) (lf 12685107381)) (node (lf 52232909840411) (lf 7600977387255553949740) (lf 52232909840411) (lf 52232909840411)) (node (lf 1702429936633724986) (lf 74773770280968) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 8191210140627843072142) (lf 6715398548333900709904) (lf 78068681310222) (lf 8191210140627843072142)) (node (lf 5704884293) (lf 7379454321087469649950) (lf 137447141605444) (lf 5704884293)) (node (lf 778321) (lf 7896161322331974303790) (lf 778321) (lf 778321)) (node (lf 2105599) (lf 2416189466) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13490266249) (lf 3359023) (lf 8657895492) (lf 13490266249)) (node (lf 1071961176731410574) (lf 7379472332187444281368) (lf 747680004066017302) (lf 1071961176731410574)) (node (lf 8781650092566125297862) (lf 6715398561528040243240) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218401956012) (lf 9298122883533751631926) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7674638256168252850316) (lf 3539291) (lf 7748263089678137262088) (lf 7674638256168252850316)) (node (lf 1107989974220062870) (lf 9372062965723380514840) (lf 91264028819492) (lf 1107989974220062870)) (node (lf 65426781003799) (lf 9371927866530652176424) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041812513849524) (lf 9371927886321861476428) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 50029859676187) (lf 5829873768000938803216) (lf 909801898499457032) (lf 50029859676187)) (node (lf 4228309023) (lf 9371765730346996776988) (lf 909818389160558630) (lf 4228309023)) (node (lf 9224371956933029675210) (lf 9371909854331165917228) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 1125988426924900364) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3020201989) (lf 9297978747454954586128) (lf 891790796243107854) (lf 3020201989)) (node (lf 48933166964805) (lf 7822203200455068467230) (lf 1108000964973756498) (lf 48933166964805)) (node (lf 1826977) (lf 7527091336166825705524) (lf 1826977) (lf 1826977)) (node (lf 3482023) (lf 141303619682330) (lf 3482023) (lf 3482023)))) (node (node (node (lf 15944059559947) (lf 3522875) (lf 1157555959406379078) (lf 15944059559947)) (node (lf 11879702673) (lf 6862999526919656341528) (lf 82470351814678) (lf 11879702673)) (node (lf 7583965201) (lf 7822230227550390878248) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735727) (lf 7822338323837052616762) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46731190542357) (lf 3457393) (lf 675614713312362504) (lf 46731190542357)) (node (lf 12416622761) (lf 9297870667660967264284) (lf 134148203626532) (lf 12416622761)) (node (lf 118211661586583) (lf 7527082324569524437036) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775440055) (lf 9371909876321398472788) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 51129237069845) (lf 6862900443329807499280) (lf 747674506507878412) (lf 51129237069845)) (node (lf 516145) (lf 9298059818845317169180) (lf 1125991174495862822) (lf 516145)) (node (lf 14832853197) (lf 7527091332868290822190) (lf 14832853197) (lf 14832853197)) (node (lf 139105067049149) (lf 1157554856136638478) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 26940786663461) (lf 9298239956233342550032) (lf 1098956382189453326) (lf 26940786663461)) (node (lf 1486237360156401674) (lf 7379535385880762466334) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 958569) (lf 7600977391653600460852) (lf 958569) (lf 958569)) (node (lf 3490065) (lf 10805379108) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1171593) (lf 3473693) (lf 1157554857747251238) (lf 1171593)) (node (lf 163831125213194) (lf 6641539518842936737816) (lf 747678906567671828) (lf 163831125213194)) (node (lf 130306960629963) (lf 8043708244528061857822) (lf 130306960629963) (lf 130306960629963)) (node (lf 7047028777) (lf 8043618185729653817398) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789794827) (lf 3244363) (lf 1157560358258262098) (lf 43432789794827)) (node (lf 33538661720085) (lf 7896044216647034552344) (lf 91262015537178) (lf 33538661720085)) (node (lf 133055269994707) (lf 9371783751342576058408) (lf 133055269994707) (lf 133055269994707)) (node (lf 132507192107185) (lf 9298140900131284402234) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 47832447049751) (lf 3375485) (lf 1062924286098178056) (lf 47832447049751)) (node (lf 16778772667) (lf 7895981168451274506268) (lf 1062960569982205988) (lf 16778772667)) (node (lf 16711885015) (lf 7896044227642150830124) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554777) (lf 88520619204628) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 52231030431771) (lf 6641602564839673528336) (lf 666610814739972110) (lf 52231030431771)) (node (lf 1515697) (lf 9150566931048665137180) (lf 1126008766681628740) (lf 1515697)) (node (lf 14967070935) (lf 8855337970971087274030) (lf 14967070935) (lf 14967070935)) (node (lf 140204578889951) (lf 1157516373765963798) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 22541666230281) (lf 3457321) (lf 135247849472033) (lf 22541666230281)) (node (lf 1062952877965025420) (lf 6715371531134182948888) (lf 945837292588253204) (lf 1062952877965025420)) (node (lf 52232104501263) (lf 6420241649148895789096) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129722466349) (lf 9371864823832450269238) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 26939175854089) (lf 3342675) (lf 1157560360137310318) (lf 26939175854089)) (node (lf 65425170161703) (lf 7896134288639582126104) (lf 6979878938) (lf 65425170161703)) (node (lf 134705007206611) (lf 8043708250025619996712) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329169461) (lf 8855401035659521736776) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054144109948558278664) (lf 6198790635077291409424) (lf 1098953083654127624) (lf 84628054144109948558278664)) (node (lf 12685058221) (lf 7600869292068403839004) (lf 1108015258624950308) (lf 12685058221)) (node (lf 67626072694811) (lf 8855355984270085161004) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067229403) (lf 639588115115261964) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 270361) (lf 9371729694952907980816) (lf 945833992576598030) (lf 270361)) (node (lf 47834058006599) (lf 8043537107742221467678) (lf 1108019656671526980) (lf 47834058006599)) (node (lf 761937) (lf 9150548926545760272430) (lf 761937) (lf 761937)) (node (lf 3162371) (lf 10805084186) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261243017) (lf 3195187) (lf 130850541649988) (lf 110512261243017)) (node (lf 3288719405) (lf 7895981166252251250712) (lf 909809593067274262) (lf 3288719405)) (node (lf 8781650092566125265038) (lf 7600842277067709333544) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 9372026953419035902006) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1812111379) (lf 3440993) (lf 639585918440816648) (lf 1812111379)) (node (lf 3825655833) (lf 6420178592157042720796) (lf 91266444738596) (lf 3825655833)) (node (lf 103367511432038939215151174) (lf 9372080988917983051816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827109511223) (lf 8043735292514105196622) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 32437673615371) (lf 6641530507245635469328) (lf 1107960283043528712) (lf 32437673615371)) (node (lf 8523341855) (lf 7822257242551085383708) (lf 1071947978161815590) (lf 8523341855)) (node (lf 1810525) (lf 9372026947921477763116) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 747686058359308302) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1324087980348211239) (lf 8043618164838932889616) (lf 1062927584633323534) (lf 1324087980348211239)) (node (lf 57729259970569) (lf 6862999530218191224862) (lf 1108015258624950376) (lf 57729259970569)) (node (lf 1810593) (lf 7379535397975390371892) (lf 1810593) (lf 1810593)) (node (lf 3178761) (lf 91268122460196) (lf 3178761) (lf 3178761)))) (node (node (node (lf 42334217805837) (lf 3440961) (lf 945866983227408458) (lf 42334217805837)) (node (lf 16174686381) (lf 7822230218754297856024) (lf 945838390623371286) (lf 16174686381)) (node (lf 14027448465) (lf 6863008542915004121128) (lf 14027448465) (lf 14027448465)) (node (lf 140203773452495) (lf 9371864826031473524794) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801122309) (lf 3211639) (lf 7305586267904576503816) (lf 46732801122309)) (node (lf 16711622825) (lf 6862945485923151052828) (lf 111055641018404) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 8043591158634331406380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 9372062998708729348180) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 33537050976269) (lf 7895918111459421437968) (lf 1098955282677268492) (lf 33537050976269)) (node (lf 499745) (lf 7896125283639350624284) (lf 6979878962) (lf 499745)) (node (lf 16980353237) (lf 8855256906177794457646) (lf 16980353237) (lf 16980353237)) (node (lf 139104127525053) (lf 1157562552718147598) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57727112241161) (lf 5829873772398985314328) (lf 675621310382129172) (lf 57727112241161)) (node (lf 129207314784459) (lf 7896044219945569435678) (lf 129207314784459) (lf 129207314784459)) (node (lf 892997) (lf 9371864822732938641460) (lf 892997) (lf 892997)) (node (lf 3227927) (lf 134151224066084) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 141838208024580) (lf 3424537) (lf 141298384650278) (lf 141838208024580)) (node (lf 89464347826477860678565896) (lf 6715317487938654404632) (lf 81368424071188) (lf 89464347826477860678565896)) (node (lf 128657491869899) (lf 9371783745845017919518) (lf 128657491869899) (lf 128657491869899)) (node (lf 16577847527) (lf 8043735278220454035508) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552868493) (lf 3211591) (lf 141300801011786) (lf 112711552868493)) (node (lf 11289668611578937106450) (lf 7379517368183718068248) (lf 1107967979624628246) (lf 11289668611578937106450)) (node (lf 14027399313) (lf 8855256902879259574312) (lf 14027399313) (lf 14027399313)) (node (lf 9372026984762366017710) (lf 9298086856935755857978) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136348821) (lf 3408249) (lf 945830694041632776) (lf 117110136348821)) (node (lf 67624193450011) (lf 7895963154052764991516) (lf 134148203773988) (lf 67624193450011)) (node (lf 5973401673) (lf 7379517379178834346028) (lf 5973401673) (lf 5973401673)) (node (lf 9372063017957968363734) (lf 9372026971011221946454) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 121506572181645) (lf 6641584550441164013584) (lf 7453232280287582666764) (lf 121506572181645)) (node (lf 1056817) (lf 8855364982673246896156) (lf 108858631045170) (lf 1056817)) (node (lf 1826911) (lf 7527109347266800336942) (lf 1826911) (lf 1826911)) (node (lf 9445872510601273245884) (lf 81368424128532) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1368207) (lf 3440927) (lf 1157562554328760358) (lf 1368207)) (node (lf 7315234853) (lf 7600770210677578252312) (lf 9076545763175022510100) (lf 7315234853)) (node (lf 1062970472298815690) (lf 9298113863140357341214) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040960235) (lf 7822320307239519846454) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 3457357) (lf 141303216980072) (lf 11745239183)) (node (lf 93091568025198314593222676) (lf 7822320290746845429784) (lf 115454224138266) (lf 93091568025198314593222676)) (node (lf 64327135158341) (lf 8043681228427855724584) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011597390000) (lf 9298276008120105762874) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10671562903) (lf 3506557) (lf 747672308289945608) (lf 10671562903)) (node (lf 8389107771) (lf 6862972507520915324956) (lf 115455700910116) (lf 8389107771)) (node (lf 16711885001) (lf 7600959372857044434988) (lf 16711885001) (lf 16711885001)) (node (lf 1153058410180837560) (lf 1157503178686709768) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 86441664369572614550798350) (lf 7822194185559232315408) (lf 78067741704206) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 9372062967922403770396) (lf 1126010965704917060) (lf 2105505)) (node (lf 17114587351) (lf 9371864819434403758126) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099197104318) (lf 1062938032812687382) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9740205152083120300036) (lf 3309867) (lf 141300532297796) (lf 9740205152083120300036)) (node (lf 4228243471) (lf 7822176175558769311768) (lf 1098959680724336660) (lf 4228243471)) (node (lf 114912858300615) (lf 7527046293573482151976) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127639757) (lf 9371873831031705026614) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 82208726765350394861289480) (lf 3539285) (lf 1157562559563251828) (lf 82208726765350394861289480)) (node (lf 93696104730989123407757334) (lf 9298113859841822457880) (lf 1126008766681628698) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 8043735271623384268840) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028053) (lf 9372062992111659581512) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6789122479188201341064) (lf 7379382255796850196496) (lf 1062924286098440200) (lf 6789122479188201341064)) (node (lf 16980091037) (lf 6863008536317934354460) (lf 1108019656671526948) (lf 16980091037)) (node (lf 121510733439179) (lf 8855364991469339918380) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578660539) (lf 76968230133772) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319057) (lf 7896017190651223769104) (lf 1125977980355772430) (lf 1319057)) (node (lf 127007486189767) (lf 6862963501421172195358) (lf 1107994367903989830) (lf 127007486189767)) (node (lf 729121) (lf 9150666020136072118318) (lf 729121) (lf 729121)) (node (lf 3285391) (lf 141300800765978) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1812062219) (lf 3391797) (lf 135247849619489) (lf 1812062219)) (node (lf 3288702993) (lf 6862972505321892069400) (lf 1098960780235407382) (lf 3288702993)) (node (lf 7583965263) (lf 9150368779262130241576) (lf 7583965263) (lf 7583965263)) (node (lf 1648386740299874350) (lf 7896107285733515526202) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 5570224147) (lf 3211631) (lf 666607514997129224) (lf 5570224147)) (node (lf 3825541145) (lf 7526983236581629083676) (lf 1125991174495322148) (lf 3825541145)) (node (lf 135804250415315) (lf 7527055302971760164908) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672243) (lf 9298122896727891165262) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 85231410240267290920763402) (lf 7895909104260166680592) (lf 666609712409772044) (lf 85231410240267290920763402)) (node (lf 12819292335) (lf 9297996768450533867548) (lf 909818391173873702) (lf 12819292335)) (node (lf 6241820749) (lf 7600869301964008489006) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658288700) (lf 78073983172622) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11745435815) (lf 8855337954478412857360) (lf 891790798524825614) (lf 11745435815)) (node (lf 972891882211819656) (lf 6863008537417445982238) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1712289) (lf 8043618184630142189620) (lf 1712289) (lf 1712289)) (node (lf 3211535) (lf 8657600548) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 4630585349) (lf 3195163) (lf 891803990382395425) (lf 4630585349)) (node (lf 96768366002312) (lf 7822122132363240767512) (lf 81368424153108) (lf 96768366002312)) (node (lf 44535388872717) (lf 7896107270340352737310) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 9371927873127721943092) (lf 16577781927) (lf 16577781927))) (node (node (lf 112161729937549) (lf 3342663) (lf 1157560357721391178) (lf 112161729937549)) (node (lf 1482805) (lf 7896026202248525037592) (lf 9076707893861119770646) (lf 1482805)) (node (lf 12470404365078758055954) (lf 7379535391378320605224) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 9372022478413690945710) (lf 9371900854828492554298) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 116560313417877) (lf 3506553) (lf 747672307484622856) (lf 116560313417877)) (node (lf 8254873627) (lf 6420241642551826022428) (lf 108858631045156) (lf 8254873627)) (node (lf 8120901717) (lf 7896026213243641315372) (lf 8120901717) (lf 8120901717)) (node (lf 9372058511608756486326) (lf 9298276025712291807322) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 990895282853224588) (lf 7600815242275805528080) (lf 76972793823244) (lf 990895282853224588)) (node (lf 1564849) (lf 8043735265026314502172) (lf 1108000964973576242) (lf 1564849)) (node (lf 6376087583) (lf 8855274920576303972398) (lf 6376087583) (lf 6376087583)) (node (lf 69827243663455) (lf 141297177133076) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1630375) (lf 3162407) (lf 141300800766002) (lf 1630375)) (node (lf 33538124849165) (lf 8855148807692109463576) (lf 1098959680723894292) (lf 33538124849165)) (node (lf 1695823) (lf 8855419026968287068190) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 9150485880549023481910) (lf 16040943819) (lf 16040943819))) (node (node (lf 113811198713999) (lf 3490127) (lf 141304022384744) (lf 113811198713999)) (node (lf 1098981675520925844) (lf 9298059816646293913624) (lf 134148203511834) (lf 1098981675520925844)) (node (lf 64327672045589) (lf 7600977385056530694184) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846348531) (lf 7822347338732888768584) (lf 16846348531) (lf 16846348531))) (node (node (lf 14429659287) (lf 3408255) (lf 747672311913824264) (lf 14429659287)) (node (lf 4094009373) (lf 8855220867485170778140) (lf 1126015363751493668) (lf 4094009373)) (node (lf 51133398212635) (lf 8855337969871575646252) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727731871803) (lf 74775448289288) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 999887088878010510) (lf 9150359758868735950864) (lf 1062927584632979470) (lf 999887088878010510)) (node (lf 42336097181701) (lf 6641584558137745408030) (lf 130849266532420) (lf 42336097181701)) (node (lf 17114587295) (lf 9150512897748741242926) (lf 17114587295) (lf 17114587295)) (node (lf 1056893) (lf 1157560354231730198) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13490069641) (lf 3440941) (lf 141301337702468) (lf 13490069641)) (node (lf 855780697969049742) (lf 6641602569237720039448) (lf 82467935698966) (lf 855780697969049742)) (node (lf 131405532717255) (lf 8043555127638289121320) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127393965) (lf 8043744286519220420662) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 82209907429036952849055752) (lf 3359067) (lf 6124949611188743929864) (lf 82209907429036952849055752)) (node (lf 1107989974287310998) (lf 9371909843336049639448) (lf 1108015258624950298) (lf 1107989974287310998)) (node (lf 65426915254295) (lf 8855401018067335692328) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135043461982863572) (lf 9371900864724097204300) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7969822190145161560200) (lf 7895891089861657165840) (lf 891787499989942280) (lf 7969822190145161560200)) (node (lf 4228341791) (lf 7896026204447548293148) (lf 909818389160411174) (lf 4228341791)) (node (lf 138003676356819) (lf 9371900847131911159852) (lf 138003676356819) (lf 138003676356819)) (node (lf 9372081034555501134010) (lf 1062926485121409036) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 3557105701) (lf 7527091316375616405520) (lf 747675610448707598) (lf 3557105701)) (node (lf 127008023109831) (lf 8043555122140730982430) (lf 1098989367538286666) (lf 127008023109831)) (node (lf 1827033) (lf 9372080992216517935150) (lf 1827033) (lf 1827033)) (node (lf 3350935) (lf 129753177489434) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033385995) (lf 3506487) (lf 1157536168196784198) (lf 5033385995)) (node (lf 7583703057) (lf 7822203197156533583896) (lf 7453232285785140805654) (lf 7583703057)) (node (lf 5436448785) (lf 7379508369780556333096) (lf 5436448785) (lf 5436448785)) (node (lf 132507192058063) (lf 9298059835337991585850) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1220629) (lf 3342703) (lf 666607518621007880) (lf 1220629)) (node (lf 12416639145) (lf 8043492070646436053020) (lf 115454224252964) (lf 12416639145)) (node (lf 135804653068499) (lf 6715425585324827770924) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672215) (lf 9372081009808703979598) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1286173) (lf 6346391609265000529936) (lf 76968230076428) (lf 1286173)) (node (lf 17114325167) (lf 7896107269240841109532) (lf 9002956955159259398182) (lf 17114325167)) (node (lf 6241755165) (lf 9371756733043346669614) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245789) (lf 1157533965415399438) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282355879) (lf 8043708236831480463376) (lf 8707809036785230168078) (lf 12282355879)) (node (lf 1663051) (lf 7822239229252087496734) (lf 1663051) (lf 1663051)) (node (lf 1990891) (lf 7822320306140008218676) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 141300800765988) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 2483200005) (lf 3375389) (lf 91266444738593) (lf 2483200005)) (node (lf 3959808045) (lf 6198817661073102192664) (lf 1098959680723779604) (lf 3959808045)) (node (lf 100344827939109294114897932) (lf 9298059819944828796958) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584161833) (lf 7527109351664846848054) (lf 7584161833) (lf 7584161833))) (node (node (lf 25840603766799) (lf 3490121) (lf 1157555960211685458) (lf 25840603766799)) (node (lf 64324987412501) (lf 7527109335172172431384) (lf 1098960780235964438) (lf 64324987412501)) (node (lf 120410953392339) (lf 8043618178033072422952) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991998988336) (lf 9371909862027747311674) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 30238650343447) (lf 3244411) (lf 909801896485879816) (lf 30238650343447)) (node (lf 137451705696443) (lf 7379472334386467536924) (lf 1126008766681628708) (lf 137451705696443)) (node (lf 8120901657) (lf 7527109346167288709164) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445950812216) (lf 9372081028500401651824) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882915351) (lf 9297915697060171284496) (lf 9002956940865608237068) (lf 52228882915351)) (node (lf 1548465) (lf 9298122869240100470812) (lf 909835981346619460) (lf 1548465)) (node (lf 8523604047) (lf 7527172397661583638574) (lf 8523604047) (lf 8523604047)) (node (lf 115457138711704186097745982) (lf 1125988427461771284) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 22541129293829) (lf 3309863) (lf 141303082745906) (lf 22541129293829)) (node (lf 130304812884109) (lf 6346436649659320827928) (lf 1098959680724041748) (lf 130304812884109)) (node (lf 43435743043599) (lf 9298239963929923944478) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194605) (lf 7822338321638029361206) (lf 7584194605) (lf 7584194605))) (node (node (lf 9346855575561) (lf 3227987) (lf 1126029660020228204) (lf 9346855575561)) (node (lf 30239992635415) (lf 7896125281440327368728) (lf 130849266090010) (lf 30239992635415)) (node (lf 102762974726248130400518164) (lf 9371864816135868874792) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867093) (lf 8855392028460266979400) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1253401) (lf 3539327) (lf 909801896485994504) (lf 1253401)) (node (lf 12685107373) (lf 6862999529118679597084) (lf 135247849914404) (lf 12685107373)) (node (lf 67626341195803) (lf 7822338316140471222316) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204713140467) (lf 141296371826696) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1318945) (lf 7379481334988652527632) (lf 78069889269774) (lf 1318945)) (node (lf 5167947781) (lf 7527028273677414498334) (lf 1108015258624950340) (lf 5167947781)) (node (lf 1056863) (lf 9298113871936450363438) (lf 1056863) (lf 1056863)) (node (lf 2105597) (lf 141298384551962) (lf 2105597) (lf 2105597)))) (node (node (node (lf 92919001391241) (lf 3506479) (lf 17247830084) (lf 92919001391241)) (node (lf 8781505959783715618958) (lf 7527046284777389129752) (lf 82466727821334) (lf 8781505959783715618958)) (node (lf 8191291231262545068174) (lf 6862972514117985091624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413930401964) (lf 9371909859828724056118) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7674638256168252850312) (lf 3318163) (lf 630578721601978376) (lf 7674638256168252850312)) (node (lf 1515577) (lf 9372080980121890029592) (lf 891803990382395428) (lf 1515577)) (node (lf 65427317907527) (lf 9298239969427482083368) (lf 65427317907527) (lf 65427317907527)) (node (lf 1135043461982617780) (lf 9372026965513663807564) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50031738724379) (lf 6198808649475800924176) (lf 945830695518486536) (lf 50031738724379)) (node (lf 8523341879) (lf 7379535384781250838556) (lf 945847186716393510) (lf 8523341879)) (node (lf 999920078253867210) (lf 8855419034664868462636) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 9372076526007534436538) (lf 1157507577135939598) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 3557072901) (lf 9371765723749927010320) (lf 909805195021025294) (lf 3557072901)) (node (lf 57729259987013) (lf 8043564129339985739806) (lf 9076861049233799479378) (lf 57729259987013)) (node (lf 1810649) (lf 7822239241346715402292) (lf 1810649) (lf 1810649)) (node (lf 3514795) (lf 141303753916442) (lf 3514795) (lf 3514795)))) (node (node (node (lf 24740957921293) (lf 3350935) (lf 1157559257941311558) (lf 24740957921293)) (node (lf 16174686383) (lf 7379508360984463310872) (lf 1071939182068645910) (lf 16174686383)) (node (lf 14027448525) (lf 7896017203845363302440) (lf 14027448525) (lf 14027448525)) (node (lf 132507191861423) (lf 7896125300132025040954) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46732801155093) (lf 3482023) (lf 6124994647185017716744) (lf 46732801155093)) (node (lf 12416622745) (lf 9371657643955939688476) (lf 135247849472036) (lf 12416622745)) (node (lf 135804116164759) (lf 7600869300864496861228) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775308983) (lf 9371927890719907987540) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 33537051025421) (lf 7379409277394614468624) (lf 76970377641996) (lf 33537051025421)) (node (lf 516129) (lf 9371846795140289593372) (lf 108856349327410) (lf 516129)) (node (lf 16980353243) (lf 7600878309163263246382) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527069) (lf 1157555955648282638) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31338833174565) (lf 9372026932528314974224) (lf 1125977980356329486) (lf 31338833174565)) (node (lf 1486237360290619402) (lf 7527109338470707314718) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 860229) (lf 7822338320538517733428) (lf 860229) (lf 860229)) (node (lf 3522833) (lf 17247830052) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1237129) (lf 3490077) (lf 1157555957258895398) (lf 1237129)) (node (lf 163831125229578) (lf 6715326495137909162008) (lf 7748380189865518874644) (lf 163831125229578)) (node (lf 121509793849485) (lf 9371873817837565493278) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642313) (lf 8855274924974350483510) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863667727) (lf 3260747) (lf 1126015363751493665) (lf 43433863667727)) (node (lf 64325524299813) (lf 8043618169236979400728) (lf 3355738138) (lf 64325524299813)) (node (lf 133055538430163) (lf 7527172394363048755240) (lf 133055538430163) (lf 133055538430163)) (node (lf 132507191877809) (lf 9371927876426256826426) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256632915856673923090) (lf 3391869) (lf 1071931485487136776) (lf 10256632915856673923090)) (node (lf 1548349) (lf 8043555121041219354652) (lf 1071967769371164708) (lf 1548349)) (node (lf 14564384921) (lf 8043618180232095678508) (lf 14564384921) (lf 14564384921)) (node (lf 1153058410315284696) (lf 10805583908) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 52228882882575) (lf 6715389541134645952528) (lf 8707529813608332689422) (lf 52228882882575)) (node (lf 1515681) (lf 9298140883638609985564) (lf 111057654333508) (lf 1515681)) (node (lf 14967070927) (lf 9150485876150976970798) (lf 14967070927) (lf 14967070927)) (node (lf 140204578889919) (lf 141297310908438) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 40133852274697) (lf 3522857) (lf 141303753916466) (lf 40133852274697)) (node (lf 1062952877965025420) (lf 6862945483724127797272) (lf 8707809040083765051412) (lf 1062952877965025420)) (node (lf 61028197523471) (lf 6641602578033813061672) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389501005) (lf 7822347328837284118582) (lf 8389501005) (lf 8389501005))) (node (node (lf 44531361898505) (lf 3375445) (lf 1126030759531855982) (lf 44531361898505)) (node (lf 65425170161687) (lf 8855364980474223640600) (lf 129749620391962) (lf 65425170161687)) (node (lf 121510330785941) (lf 8855364989270316662824) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028083) (lf 9298122893429356281928) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 84628054252200188107210772) (lf 6346364587667236257808) (lf 891787497708224520) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 7822230220953321111580) (lf 1126029657402867748) (lf 12685058205)) (node (lf 67626072629275) (lf 9371864818334892130348) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067229371) (lf 1157503178955145228) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 270353) (lf 6715425569931664982032) (lf 78072305188878) (lf 270353)) (node (lf 179225630408775) (lf 9150341752166807830558) (lf 1126035154961088580) (lf 179225630408775)) (node (lf 1056861) (lf 9298122879135705120814) (lf 1056861) (lf 1056861)) (node (lf 3195139) (lf 8657600538) (lf 3195139) (lf 3195139)))) (node (node (node (lf 900812294652559497) (lf 3227955) (lf 141303216980036) (lf 900812294652559497)) (node (lf 3288719401) (lf 8043555118842196099096) (lf 945838390623109142) (lf 3288719401)) (node (lf 8781650092016033906830) (lf 7822203205952626606120) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574767) (lf 9298276005921082507318) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3422724115) (lf 3473761) (lf 7748272096877392019464) (lf 3422724115)) (node (lf 8120639543) (lf 6641539521041959993372) (lf 1062940778772611108) (lf 8120639543)) (node (lf 103366625961301253300994070) (lf 6641611587432091074604) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440148023) (lf 8855392031758801862734) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50029859659787) (lf 6862891436130552741904) (lf 9003083039456151584776) (lf 50029859659787)) (node (lf 12819325111) (lf 7896044218846057807900) (lf 1098969576328691750) (lf 12819325111)) (node (lf 6241869909) (lf 9372062976718496792620) (lf 6241869909) (lf 6241869909)) (node (lf 68727732019261) (lf 1157516373229092878) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 161631296618535) (lf 7527172381168909221904) (lf 1071934784022282254) (lf 161631296618535)) (node (lf 99135164195684672269221896) (lf 7379508364282998194206) (lf 1126029657402867816) (lf 99135164195684672269221896)) (node (lf 1777873) (lf 7527109350565335220276) (lf 1777873) (lf 1777873)) (node (lf 3211529) (lf 3355738145) (lf 3211529) (lf 3211529)))) (node (node (node (lf 81000833945388945089052676) (lf 3473729) (lf 945866981079924810) (lf 81000833945388945089052676)) (node (lf 11879653521) (lf 7896017195049270280216) (lf 82470351962134) (lf 11879653521)) (node (lf 14027432137) (lf 7379517376979811090472) (lf 14027432137) (lf 14027432137)) (node (lf 140203773452463) (lf 7822347331036307374138) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 675614717875765256) (lf 83418980732527781374738436)) (node (lf 16711622809) (lf 7379454319987958022172) (lf 115454224400420) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 8855247897879028072492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 9372081013107238862932) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 85835946946058649289785356) (lf 8043492064049366286352) (lf 1107962482066227212) (lf 85835946946058649289785356)) (node (lf 466993) (lf 8043699236229295472668) (lf 130849266237490) (lf 466993)) (node (lf 14832803997) (lf 9150404811357684154414) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345131228) (lf 81372517711892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57727649128485) (lf 6198808653873847435288) (lf 675621312529612820) (lf 57727649128485)) (node (lf 1053962173398221003) (lf 8043618172535514284062) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 892965) (lf 7822347327737772490804) (lf 892965) (lf 892965)) (node (lf 3277079) (lf 141303619682340) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 872488965) (lf 3473689) (lf 91264028819489) (lf 872488965)) (node (lf 97318121824393) (lf 6862891440528599253016) (lf 1062930883167862804) (lf 97318121824393)) (node (lf 1679437) (lf 7527172388865490616350) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 9371900851529957670964) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 3227975) (lf 1157554860163170378) (lf 112711552966797)) (node (lf 1378131176279400466) (lf 7527091320773662916632) (lf 1125982378402545686) (lf 1378131176279400466)) (node (lf 16174948497) (lf 9150404808059149271080) (lf 16174948497) (lf 16174948497)) (node (lf 8855513644349823500462) (lf 9371873833230728282170) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 98966516727957) (lf 3424633) (lf 74773770223624) (lf 98966516727957)) (node (lf 3959840795) (lf 8043537106642709839900) (lf 135247849619492) (lf 3959840795)) (node (lf 8120901719) (lf 7527091331768779194412) (lf 8120901719) (lf 8120901719)) (node (lf 9372063017957968363702) (lf 9372081014206750490710) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 846764701413179532) (lf 6862945479326081286160) (lf 76970377756684) (lf 846764701413179532)) (node (lf 96718788214909369626001440) (lf 9298086840443081441308) (lf 111057654333490) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 7600896323561772761134) (lf 6376087639) (lf 6376087639)) (node (lf 2089087) (lf 909815645347594260) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1630351) (lf 3473695) (lf 4563812385) (lf 1630351)) (node (lf 4094009357) (lf 7822131139562495524888) (lf 81368424267796) (lf 4094009357)) (node (lf 990906280989769868) (lf 8043744273325080887326) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846266603) (lf 7896107283534492270646) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892722831) (lf 3490125) (lf 141303619682408) (lf 13892722831)) (node (lf 134702859460757) (lf 7896107267041817853976) (lf 6979616794) (lf 134702859460757)) (node (lf 46734814781461) (lf 8855337967672552390696) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 9372062984415078187066) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985504407) (lf 3539325) (lf 747672309497905160) (lf 100615985504407)) (node (lf 4094074925) (lf 7822203199355556839452) (lf 1071972167417741348) (lf 4094074925)) (node (lf 14564270233) (lf 7822320301741961707564) (lf 14564270233) (lf 14564270233)) (node (lf 2056315) (lf 666607520298729480) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550765582) (lf 7895981161854204739600) (lf 78069889187854) (lf 86441664369572614550765582)) (node (lf 9445588753034933305504) (lf 9372080982320913285148) (lf 115455700910148) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 7822347324439237607470) (lf 14967038111) (lf 14967038111)) (node (lf 9445881518900173848766) (lf 1157554856673509398) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740205152083657170948) (lf 3326251) (lf 141300800766020) (lf 9740205152083657170948)) (node (lf 7449468943) (lf 7895963151853741735960) (lf 1125981278891212820) (lf 7449468943)) (node (lf 131405666967755) (lf 7600833269868454576168) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091597) (lf 7896161326730020814902) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 82209907356971112272592904) (lf 3359063) (lf 1157562559697469558) (lf 82209907356971112272592904)) (node (lf 135801968320663) (lf 9371900836136794882072) (lf 111057654333466) (lf 135801968320663)) (node (lf 1098999269854716052) (lf 9298113868637915480104) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 139104933028021) (lf 9372081006510169096264) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7969714099905612644488) (lf 7526956208386795044880) (lf 1071931485487398920) (lf 7969714099905612644488)) (node (lf 1564735) (lf 7379517370382741323804) (lf 1126034055449444388) (lf 1564735)) (node (lf 138003542139091) (lf 9371873825534146887724) (lf 138003542139091) (lf 138003542139091)) (node (lf 138005018534075) (lf 76974471544844) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 29140078370853) (lf 8043591143241168617488) (lf 747675608032788494) (lf 29140078370853)) (node (lf 13893181639) (lf 7379472335485979164702) (lf 945866979402203210) (lf 13893181639)) (node (lf 663585) (lf 9298239972726016966702) (lf 663585) (lf 663585)) (node (lf 3293443) (lf 141301337702426) (lf 3293443) (lf 3293443)))) (node (node (node (lf 122891) (lf 3424565) (lf 141303753916484) (lf 122891)) (node (lf 7583703085) (lf 7379481339386699038744) (lf 1107967979624366102) (lf 7583703085)) (node (lf 5436465169) (lf 9297942731852075089960) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735787) (lf 8043681238323460374586) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3422773267) (lf 3244399) (lf 666607516205088776) (lf 3422773267)) (node (lf 8120639529) (lf 7600770212876601507868) (lf 4563812388) (lf 8120639529)) (node (lf 135804250415303) (lf 7600842279266732589100) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775538391) (lf 9371909873022863589454) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 85232590831888008332066826) (lf 8043483056850111528976) (lf 666609713080860684) (lf 85232590831888008332066826)) (node (lf 12819292319) (lf 9371783744745506291740) (lf 8781559997477323096102) (lf 12819292319)) (node (lf 8389369941) (lf 7822230230848925761582) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672121417788) (lf 141296774184974) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 127005338443943) (lf 9371846788543219826704) (lf 7748542316153569624078) (lf 127005338443943)) (node (lf 114362699792520) (lf 7379517371482252951582) (lf 114362699792520) (lf 114362699792520)) (node (lf 9445732885817342951584) (lf 9371783757939645825076) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3244303) (lf 17247535140) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1409392645) (lf 3244315) (lf 1157533967026012198) (lf 1409392645)) (node (lf 101166412513416) (lf 7895909108658213191704) (lf 909808493555646484) (lf 101166412513416)) (node (lf 59928551661581) (lf 8043681222930297585694) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 9372026952319524274228) (lf 15503777959) (lf 15503777959))) (node (node (lf 112161730035853) (lf 3408201) (lf 1157562556744679498) (lf 112161730035853)) (node (lf 33538661834789) (lf 8043600154838469885976) (lf 945838392099880982) (lf 33538661834789)) (node (lf 1522263958689046546) (lf 7527109343968265453608) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1974385) (lf 8043744288718243676218) (lf 1974385) (lf 1974385))) (node (node (lf 954862087519273109) (lf 3539321) (lf 74770146426888) (lf 954862087519273109)) (node (lf 94905178124558541550665754) (lf 6641602571436743295004) (lf 1071965570347876388) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 8043600165833586163756) (lf 5973385241) (lf 5973385241)) (node (lf 2039929) (lf 9372063002007264231514) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615890572) (lf 7822176171160722800656) (lf 1107962482066489356) (lf 8117414157133615890572)) (node (lf 1564833) (lf 8855392004271011168284) (lf 129749620686898) (lf 1564833)) (node (lf 6376054863) (lf 9150422825756193669166) (lf 6376054863) (lf 6376054863)) (node (lf 69827243663423) (lf 1062938032678469652) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 891803995751956616) (lf 3211559) (lf 141301337702450) (lf 891803995751956616)) (node (lf 59926403915789) (lf 9150296712871999160344) (lf 945837291111743508) (lf 59926403915789)) (node (lf 44535523139599) (lf 9150566932148176764958) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846250187) (lf 9298059833138968330294) (lf 16846250187) (lf 16846250187))) (node (node (lf 113811198828687) (lf 3539279) (lf 1157555961956515948) (lf 113811198828687)) (node (lf 1098981675520925844) (lf 9371846792941266337816) (lf 137447141048346) (lf 1098981675520925844)) (node (lf 64327135043605) (lf 7822338313941447966760) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 8855365006862502707272) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782161559) (lf 3441023) (lf 9002758780282980319240) (lf 118209782161559)) (node (lf 8389107757) (lf 9297942725255005323292) (lf 129749620686884) (lf 8389107757)) (node (lf 67626206978075) (lf 9150485875051465343020) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243499579) (lf 141296371531784) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 999903581619609750) (lf 9371720687753653223440) (lf 1125977980355690510) (lf 999903581619609750)) (node (lf 5704851525) (lf 6715371534432717832222) (lf 134148204068932) (lf 5704851525)) (node (lf 778333) (lf 9298086850338686091310) (lf 778333) (lf 778333)) (node (lf 1056889) (lf 1125988427595989014) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11342651529) (lf 3457325) (lf 6979878945) (lf 11342651529)) (node (lf 1071961176731410598) (lf 6715389545532692463640) (lf 82470351618070) (lf 1071961176731410598)) (node (lf 131406606491851) (lf 9371720700947792756776) (lf 131406606491851) (lf 131406606491851)) (node (lf 1135039063399416012) (lf 8855401025763917086774) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 79724190736521) (lf 3391835) (lf 630578719186059272) (lf 79724190736521)) (node (lf 1107986675685179542) (lf 9298239960631389061144) (lf 1126034055449444378) (lf 1107986675685179542)) (node (lf 65426781003847) (lf 9298122875837170237480) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982863540) (lf 8043744298613848326220) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 17044376608779) (lf 9297843639466133225488) (lf 8707754990291166740488) (lf 17044376608779)) (node (lf 8523341883) (lf 8043600157037493141532) (lf 91266444836902) (lf 8523341883)) (node (lf 138003676356811) (lf 8043744281021662281772) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034555501002938) (lf 1157554856002420748) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 2751766533) (lf 7822239221555506102288) (lf 8707610878401625505806) (lf 2751766533)) (node (lf 1035945575865450695) (lf 6862972508620426952734) (lf 1071972167417921618) (lf 1035945575865450695)) (node (lf 1827025) (lf 6863008549512073887796) (lf 1827025) (lf 1827025)) (node (lf 3416479) (lf 141303082745882) (lf 3416479) (lf 3416479)))) (node (node (node (lf 614411) (lf 3522871) (lf 141300532576326) (lf 614411)) (node (lf 11879702701) (lf 9371729699350954491928) (lf 747680008495218710) (lf 11879702701)) (node (lf 7583965257) (lf 7527082322370501181480) (lf 7583965257) (lf 7583965257)) (node (lf 132507192058031) (lf 9371846811632964010042) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801122323) (lf 3375473) (lf 8781316786604770230280) (lf 46732801122323)) (node (lf 12416639129) (lf 8855148809891132719132) (lf 6979731492) (lf 12416639129)) (node (lf 122609976631447) (lf 6862999537914772619308) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204444672183) (lf 8855401042256591503444) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15944730714125) (lf 6420178585559972954128) (lf 76970377560076) (lf 15944730714125)) (node (lf 17114325151) (lf 8043681221830785957916) (lf 1071947978162110502) (lf 17114325151)) (node (lf 8389369885) (lf 6863008546213539004462) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245757) (lf 88520216346638) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1035927981531660455) (lf 8855391997673941401616) (lf 9076743918260092289038) (lf 1035927981531660455)) (node (lf 50033081294923) (lf 8043600158137004769310) (lf 50033081294923) (lf 50033081294923)) (node (lf 16242262246) (lf 7896107282434980642868) (lf 16242262246) (lf 16242262246)) (node (lf 3440913) (lf 115454224138273) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 4630683653) (lf 3391773) (lf 91268123000870) (lf 4630683653)) (node (lf 1342104577880981514) (lf 6346391613663047041048) (lf 1107966880112738324) (lf 1342104577880981514)) (node (lf 130306155323595) (lf 7600977379558972555294) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121032777) (lf 7822257256844736544822) (lf 8121032777) (lf 8121032777))) (node (node (lf 43432789811215) (lf 3539273) (lf 1098993765584617505) (lf 43432789811215)) (node (lf 31339638464533) (lf 7600896311467144855576) (lf 1107967979624923158) (lf 31339638464533)) (node (lf 1089990970954121427) (lf 8855274917277769089064) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 111225898279995991730552880) (lf 8855419042361449857082) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 47830836387863) (lf 3277179) (lf 945830694041714696) (lf 47830836387863)) (node (lf 137451705696443) (lf 7527046286976412385308) (lf 945866977925742628) (lf 137451705696443)) (node (lf 14564384981) (lf 7600896322462261133356) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445145505848) (lf 9372081032898448162936) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 34636696870927) (lf 9371702673355143708688) (lf 1125976880844701708) (lf 34636696870927)) (node (lf 1548449) (lf 9371909845535072895004) (lf 108858631045188) (lf 1548449)) (node (lf 6375989279) (lf 7600959373956556062766) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711701987074490430) (lf 82465788272662) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 40133315338245) (lf 3326247) (lf 141303216980018) (lf 40133315338245)) (node (lf 103365905588364) (lf 6420223625954293252120) (lf 1107966880113000468) (lf 103365905588364)) (node (lf 52232104534031) (lf 9372026940224896368670) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727060930637) (lf 7896125297933001785398) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175854093) (lf 3277139) (lf 1157562559026380908) (lf 26939175854093)) (node (lf 65424633258023) (lf 9371864807339775852568) (lf 111055641018394) (lf 65424633258023)) (node (lf 134704738771155) (lf 7822347321140702724136) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867061) (lf 9298113886230101524552) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13745439023113) (lf 5756068777307456864272) (lf 74773770420232) (lf 13745439023113)) (node (lf 12685107357) (lf 7379508363183486566428) (lf 137447141605412) (lf 12685107357)) (node (lf 67626072694859) (lf 7896125292435443646508) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204713140459) (lf 1157554855733985288) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 270367) (lf 7527055287578597376016) (lf 891790796242845710) (lf 270367)) (node (lf 5704818693) (lf 7822176178857304195102) (lf 1099009158747635780) (lf 5704818693)) (node (lf 778273) (lf 9371900848231422787630) (lf 778273) (lf 778273)) (node (lf 2105593) (lf 17247387674) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110511187435657) (lf 3522863) (lf 141303082745924) (lf 110511187435657)) (node (lf 1071961176664227982) (lf 7600833261072361553944) (lf 82467935780886) (lf 1071961176664227982)) (node (lf 8781587041621250719886) (lf 7379481348182792060968) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1135039063399170220) (lf 9371927874227233570870) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 7674638256168252833928) (lf 3375457) (lf 639585916293333000) (lf 7674638256168252833928)) (node (lf 3825655861) (lf 6198817663272125448220) (lf 909818389160312868) (lf 3825655861)) (node (lf 65427317907479) (lf 9372026945722454507560) (lf 65427317907479) (lf 65427317907479)) (node (lf 2023543) (lf 9372062994310682837068) (lf 2023543) (lf 2023543))) (node (node (lf 32437673615379) (lf 6346382602065745772560) (lf 8707809033486695284744) (lf 32437673615379)) (node (lf 4228243487) (lf 7527109337371195686940) (lf 91266444984358) (lf 4228243487)) (node (lf 1126021967399051474) (lf 9371927868729675431980) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2072701) (lf 78067741761550) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 7527109330774125920272) (lf 945833992576860174) (lf 1368103)) (node (lf 40136939708425) (lf 8855220868584682405918) (lf 9003083080138081812562) (lf 40136939708425)) (node (lf 1810641) (lf 7896026217641687826484) (lf 1810641) (lf 1810641)) (node (lf 3547567) (lf 141304022384666) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42333143965709) (lf 3375425) (lf 1157560357452955718) (lf 42333143965709)) (node (lf 11879686313) (lf 7527082313574408159256) (lf 891795194289618966) (lf 11879686313)) (node (lf 14027448521) (lf 8043591156435308150824) (lf 14027448521) (lf 14027448521)) (node (lf 140203773485263) (lf 8043699252721969889338) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46731190509573) (lf 3506545) (lf 675614714251886600) (lf 46731190509573)) (node (lf 16711622837) (lf 6346436651858344083484) (lf 137447141163044) (lf 16711622837)) (node (lf 135804116066455) (lf 7822230229749414133804) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 9298239993616737894484) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 51129237069837) (lf 7526983229984559317008) (lf 909804095509135372) (lf 51129237069837)) (node (lf 1056831) (lf 7600977378459460927516) (lf 111055641018418) (lf 1056831)) (node (lf 14832853149) (lf 7822239238048180518958) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527037) (lf 1107974028549603342) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 22542605918217) (lf 9372062961325334003728) (lf 9076861011850404134926) (lf 22542605918217)) (node (lf 120410416455883) (lf 7600896314765679738910) (lf 120410416455883) (lf 120410416455883)) (node (lf 860197) (lf 7896125296833490157620) (lf 860197) (lf 860197)) (node (lf 3178773) (lf 129749620129825) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1368201) (lf 3522845) (lf 1157559255793827878) (lf 1368201)) (node (lf 1417261) (lf 6862900447727854010392) (lf 747678908983590932) (lf 1417261)) (node (lf 130305886871693) (lf 7896161313535881281566) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528037642281) (lf 9150422830154240180278) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961448981879765196810) (lf 3293515) (lf 1157562557281550418) (lf 9961448981879765196810)) (node (lf 64324987297813) (lf 9371783742546483036184) (lf 4563697690) (lf 64324987297813)) (node (lf 133055538446547) (lf 7600959370658021179432) (lf 133055538446547) (lf 133055538446547)) (node (lf 1153054011731837136) (lf 9150666026733141884986) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10256777031044749778962) (lf 3416479) (lf 1098953083654012936) (lf 10256777031044749778962)) (node (lf 4094124085) (lf 9297933718055750565916) (lf 1098989367538040868) (lf 4094124085)) (node (lf 14564368585) (lf 8855274919476792344620) (lf 14564368585) (lf 14564368585)) (node (lf 1153058410315284664) (lf 141303619682337) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86440483642843358226989070) (lf 6862963493724590800912) (lf 675618011847245838) (lf 86440483642843358226989070)) (node (lf 2105529) (lf 9371927859933582409756) (lf 1071967769371164740) (lf 2105529)) (node (lf 17114587355) (lf 9371846805035894243374) (lf 17114587355) (lf 17114587355)) (node (lf 140204578824415) (lf 1157540563022135318) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 40134926016521) (lf 3195179) (lf 141304022384690) (lf 40134926016521)) (node (lf 1433647) (lf 7379454317788934766616) (lf 9002956945263654748180) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 6715389554328785485864) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315497005) (lf 7896134305132256542774) (lf 7315497005) (lf 7315497005))) (node (node (lf 26939175837705) (lf 3391829) (lf 1157562559160598638) (lf 26939175837705)) (node (lf 65424633159703) (lf 9371873814539030609944) (lf 134148203773978) (lf 65424633159703)) (node (lf 134704470319253) (lf 9298086847040151207976) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 9371909869724328706120) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84628054252200188107210760) (lf 6420151563962208682000) (lf 909801896486141960) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 7896017197248293535772) (lf 1099009158747635748) (lf 16980091061)) (node (lf 104575551798932480008470554) (lf 7822347323339725979692) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067163867) (lf 725160913262510092) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1319071) (lf 7379508356586416799760) (lf 1071934784022020110) (lf 1319071)) (node (lf 179226167279687) (lf 9297915704756752678942) (lf 909835983359918150) (lf 179226167279687)) (node (lf 761889) (lf 9371909855430677545006) (lf 761889) (lf 761889)) (node (lf 3219847) (lf 17247535130) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006739467) (lf 3277107) (lf 134148203773985) (lf 1006739467)) (node (lf 3288719377) (lf 9371720692151699734552) (lf 82470351699990) (lf 3288719377)) (node (lf 1712209) (lf 7895990182247599030312) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 9372062982216054931510) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5570207763) (lf 3490145) (lf 8707502788712033533960) (lf 5570207763)) (node (lf 3825639465) (lf 6715326497336932417564) (lf 1071947978161569828) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 6715398563727063498796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 9371900865823608832078) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738740763) (lf 7379400270195359711248) (lf 639588115316588556) (lf 50031738740763)) (node (lf 12819325103) (lf 8043618171436002656284) (lf 1107976775717650470) (lf 12819325103)) (node (lf 6241869901) (lf 9372080991117006307372) (lf 6241869901) (lf 6241869901)) (node (lf 68727329366109) (lf 141296774037518) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 161631833489447) (lf 7600959357463881646096) (lf 1098956382189158414) (lf 161631833489447)) (node (lf 99135754527527676485877768) (lf 7527082316872943042590) (lf 1099009158747635816) (lf 99135754527527676485877768)) (node (lf 2105561) (lf 7600896326860307644468) (lf 2105561) (lf 2105561)) (node (lf 3293449) (lf 8657453092) (lf 3293449) (lf 3293449)))) (node (node (node (lf 81000834017446539126980612) (lf 3506497) (lf 1157540566511796298) (lf 81000834017446539126980612)) (node (lf 16174686377) (lf 8043591147639215128600) (lf 1062931982679834646) (lf 16174686377)) (node (lf 16174948557) (lf 7527091329569755938856) (lf 16174948557) (lf 16174948557)) (node (lf 131407143362735) (lf 8043708259921224646714) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 99516339658901) (lf 3277175) (lf 74769206820872) (lf 99516339658901)) (node (lf 1531963) (lf 7527028272577902870556) (lf 6979878948) (lf 1531963)) (node (lf 9076798002144061472918) (lf 9150395803058917769260) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323383) (lf 9298140915524447191126) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 85837127663781805736280084) (lf 9297870661063897497616) (lf 1125976880844144652) (lf 85837127663781805736280084)) (node (lf 466977) (lf 9371864809538799108124) (lf 134148203774002) (lf 466977)) (node (lf 16980353229) (lf 9297978763947629002798) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 88520618442772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57727112224777) (lf 6346382606463792283672) (lf 7748308132271480815636) (lf 57727112224777)) (node (lf 119860593524939) (lf 8855274911780210950174) (lf 119860593524939) (lf 119860593524939)) (node (lf 958533) (lf 8043708256622689763380) (lf 958533) (lf 958533)) (node (lf 3326231) (lf 135247849357345) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p33304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x242443354ab8d5a17baa54c3c707c9517619d82aa952f05b40c88111006600d405d81bd01260024003800b152e0e2c1c994a306225274a2e8a1505e60bb40838a1b143a0a0c905545d86460b5417a82f905de2eb45d78283069251741504a9780120034005920d02da06440888037006600d4059800d001600c454b8088a94f183c2f74a978126529c1c6838f29524b9c1838a9704262852a54d48d0b9a149c0d682131765529ea5194a7142a09dc10954a7838652342ef85230a4e04345d9833b04ee0e9aa52c1c30289528e0df81aaa943147ca4fc47d07d52a5e1c78093035a0d841b585cd0b56523454b809914c952765d882f9143d526e40e83870faa21faa4cc57f0f09525e1ae8310a92b2f44a478a18a8c31efca305439a8721fe2a49c811292323a4421541787e2505c10d548f8386149c0a5548d8386052a3f2c7e512262262a45c60d0c1600baa44c89b1169521e0519485a8f6221aa41c6070bdd5206198946aa8ff028ca3ec83128f723f43f347978f5616443cb54798c0a17baa3bc8850f7e22641f854758f32181438654738c0e4cc2a38c8a511ea206aa37c7ab0b2a1e5aa36c7ab0f2d51ae3d6856f070e060c43c9469923e205aa33c7b10d2e22761c388f311ea21f23e2c003000205ac40887c5113a0fd2a32c8b5122b23f448a48c79256231aa31c92b1151518641f8218a8bf507441f545d90ca219c3e787d110f220641c385bd0305516e41987fd91d21ff2a2cc53b288932663dc87b71932323430e8c96a05740ac1de545787ea5156a0b821ca8a7019c120821c908f006c10847cd8f9a211a84cc5f321315146422944f800a1f1e3e487c6a89b0fd4a0b93fca817502c1de54318f9a20da9ffc83707823e7e3e6888c8e231c4431587b50f660e641c88f9f0d5a5102858c9130fc9424ea1881e09f3f0e44388862b0f721ed43d983991f3e424a826cfcb0be23f3a7cfc3910e2218ac3da87b307323e7c9ff502b9116235441a4f9f885a40ac0eb8391073e0b2c388862b0f721ed429590b10aa211341fb8f9f0c9e5134826909b289e1efc44283bd289642a2a27c7b70f6a22cc24884a120ce129486186a90d99413631587b90f6a1ecc15b944f0f7e216c14582ff0e9a17ac342823f03c220d43e4888b07820ef4267904d2121513e417888503be0f041de84cf1cb24242a26d0710be241ba858c3910e2218ac3da87b30bb217441cc90b10aa9512e1ea90669cb31ee43db86210c463962a24c49328860f02815c7110c561ed43d98399072240ac81790b18d625102815d03d0e22512485884891f6e17642e8852b20561552a24c62b0f721ed43d983990722424e8498682a05710b4226902b288b133c1e093e728872214a1cc913116542c6388862b0f6a1ecc85853ff86221d4244dc8fd11351c463da87b327fe1c44858d4050ea13ff63018ffca0730adc14547118e224ffca2186a9207217cc81947f792221fda849c5eb288141361ea904ca0eb184c72d4f49856e133ca1f4e5d803a0fa245cc8d51171390647488b68e2350e42ec85d10aaa4ffc0eb839f0722511435486ad0596397484d909521320adc7a48e410e2242427a4c7b90f6a0fdc32790929c831ee43db87b31cbe396432d8e409cbb075c1c8839f05963e7c2ec85d10aaa14ac3dc87b5289239747e990c321723d24858864f07ee41d4a258307287d41d686187b90f66177c2e884f920ea133c7278e550cb638faa25c4d300563eaa7a4c5f1214d39762ec85d10aaa3e7ca2481d707220e7c165852b1cba1f1442185f30bf217fc82e90a10f721ed43278651083e087c7df8f4900c2090c10c4e5d8f6e1ed442f88b7050e39742485449856e430ca23c5ff20cd51169ff94438f6a1ecca1a544186221d327cfc0eb1f3d50fe249828b287b22e446a8860a87709240f05439a7fe50de3da87b30d6250d6a02874c9cbb1ae435d8e5ca867077ca18c82f0f7e216c145542fa7da216aa16c2b51f5950ae14982888fc324443f054298f6e1ed425f86cca84f23a442f542587e6508e002889b284323f43e0541f809a0352a0ed3ed03b9506e36f8dcaa83301bc1f95417908a505646a889e9fdb3fb40fc9084a80701b41fa53ff8f6a1ecc2f686270c5e50143a794070a56500c7e790af00da50541fa889f0f9221149ff83072069505621c84331ee6009c8385413886650461fa940f8782502e9fc8898a807501c0eb83910746093ca0185fb20b950263db87b309e21c12a01c5d90a5617b42f487b70f66178c12194090f7e20bc44288e528161c1ca01940f1f821094822840920560c1c6c2540f88660784332866307821a4436f90a8a80717642e8855500561ecc3db87070f6a503c24a86cd0f72500c2fc8fd3214e3eac81c8691057e0c1c70e540f8bc6177c2e88021004e1164a06c3eb079d502e12194090f7e20bc15881e0a81301bc41f889904320fcc3dc87b50c7619046e35407a10e17ec823540587220e641885403a16617e486154018f721ecc6e08dc30cb60fd29ffd3e9215d4ff6035821ca7f7211410e53f9922622129fbc8fd10814fd67e890890a724252849c5f921254fce12193e927e307849f7c83f27db244c41753eb88660f029f4c06b048608729f3c0e909253f1e12190a49f3f039c7e342c781d6038c80982c71f3d4f96237826b0c421a5a9f1c1e30415) (ReplayFast.packedGroup 6 0xcc42b787190ed22414a6dc91f1239397e72f94d99fea180c82a50758fae202a72fc7b30f6e397c3dc9074a9af40cc18490ac8d1705543968fd68d131a2c2f48688a9ab177c1d2839f029200740a654d387320e443888314a9a301a41f854cfa0f210cc85f54cd8612532e075943e8f9352cca6387c9210d531e3dc87b50c4a193a3e4c7c9296552ee0038f73892622de00288b711d21f0a4e8c6050d0524469fb88b4911717d482b482d808a1f6e41689110fb51f263dc87b50f660e8c1c887c90bd2181430486070c9e1a24859824d20e2406c1d1839f07320e44011801b014a3e9c79b94af13a11f263dc87b70f660e8c1cf839907221a0c34585ed0c4a52ec7d394c720e210d47b980250036029480d8f37295e274485987050e0e132415881e1106a1f2444583bf07ae415a4e8c5df0ba20e7c1c886d709b20afc27f82d1151a07844e8803d299320dc7cfcf9f077d531e1d18391005a009c12654c5856a424aa5dc3a3072200a4011824ca9673fe482e54a98a6e12427fcc6031ff152763d985a90bcd526e2bb818ca92b158c2c381aa963f52541928321163d5256589832f16c9522e28387af05ba0d4436e9003870e1c5c0f2887a835706ac0c1470b8ba21ecc3854f81872217440d84c078b92301c25a4c538f56157439785c918a61e4a7bfc5c928da314e49488d6982704140c54c0984e2078c1084bd18f7e51ba5dec337176707040c54bad83820cdc1ae83a685430d94150480d901a15525d4c6a90bdd2a5e1998310945f22141df4a238d5a0b3250ec579084d1a963dc86a490cb3e047bf83a6909721e41c3480d8932126c3588558806b00d4006800b253d1fe63fc8099012e2f423fccc09012a365a3dfd4bb070d0f2e35c948b0e0e1abc1e584fa835b06fc0d6470b88aa116c31686848e13522c38246b98e1217ac38544d7925220521f3c50703550af63eb88e28543078c16441e58fa2241a0d5c5c9102e247c46c416599160d64629411f8aba047a0a3d49b02f9051648f884a823f161c6094035837a02f405d8035006600dc0c88a97028a024c088838b2946051c50a82fb145e000c000800b00120bcc50d82ed143a1ebc13b8165101a1efc3fc811f0a0e1324a4e8a2113f60e7c1c982d503ca06ac35986b90d6e289c518857d0a3e1e0439e8741093e130213bc349054107960de80bd017600d4019803703222a5c0a2809302220e2ca518147142a0bec51782f3143628844fd839305aa0024006803100060004193831f142e0594043880d14461efc3fc811f0a0e079451386b90aca135a0f2c39b0716024c28f81e507ce28620f2c1e50499051e1ce839305aa0444004800d001600c4001800105ea0be417782fd15ae2ecc5d78bad177a149c0a38101176e1ae428681ab064e0c7c5d48165010e20345da87bf0aca1fe426b811e83571ebc15288650f9e21e44828387057a1c52043c1c10b02021c0c641458062002c0068009037a02f405d8035006600dc0c88a97028a06ac80182769827140c24585c90962301e46c88bf923e22fa46fc7d511be17221f3c099144a11dca544277832200cc018800b000e003400481bd017a02ec01a8037152e05140d589fb03822854603833d07ce062c2c0858304ee288c5188a17065e53121f3c191006600c40058007001a00240de80bd017600d401b8a97028a06ac4fd8c07067a07045108a15022204145138277142e304c1d38271292a02645128477078e0f9a609c7b50f6e1ee45188a2f145a159c19786b50a1a18e425a8231118224244264277867a09dca5b4c078062002c003800d001206f405e80bb006a00cc01b8191152e05140d58a1513f6286c6038c13296607040c583a70b02160c13b8a231462285c19594c49827064401980310016003400481bd017a02ec01a8037152e05140d58a152966304aa62c56b0c8208c420a8851114f23844534c13837a02ec0198191152e00c40058007001a002405e8035006e05140d58a1b180e27ec0e08a21142a04441d3827704fe09c450b8a2d292a0c9c3d88099144a5314609818d0ab615f42c08583144e288c51886bb0c8208c43b4884f11ea248a609c1c1030a304aa62c7b1064e000c00085850b52168c5198a2906b21974a60811d0ff21efc40694c3842a0592a60c2d70dbe52fe1c3946d297721dc494c92b1251304e23b85e70a3e042a603c0090016000c00087a90f661ed43db8a33146228bc19586b705c60a9443287cf10f20e1c1a7835502ca0474406836b92261fe20d5c0310016003400481bd017a02ec01a8033006e064454b81450222024c0df81ab035a0dac2e685cf0b56301c53380991545303699685392645301e01883ea85430c7c16b8283070e52ec1504bdd923e2192122c211005a0fa20a2c1110126070c0a2948d0a0217342ea85df0a46149c294851d035a2ecc6068c0b18262b8c3d780ff17ba1ae4171824509ae15942b38c07182a0d141d3818d068e021c5e38327297b0a941c394bb90ca247c43c44d78f5e12d445f87cf11b224142e484d70e29091613b8271178e525419382a510ca1f3c43c8245070d52e62928722901f23f440754b79fce3f8c1d354b58c4e195254bc00b000e003454b9174a9670e5410954b184ee0cec11b5003942a0e341095001a002400c1d354af838652342ef83a6a95b060c152881910cf)) (q (ReplayFast.packedGroup 6 0x24ac4104f37828253e40c14f358dc6216c47dc91311f51c1e07587b70f6a1ecc35387050e0e1b3c26482b1051a123ca1e828689ef1edc3d984f69e630ae472f4efb8f6e1ecc305870689ef13dc38248339066509c1434ba59e5e0f6ca6349f78f721ed43d98f3113ee3c52569c53729991b0e3118cd6820b0e8c1cf8212814b062c3d985e30bbe0e8c1cf80a50d862e941f58ed7020a2b4c016821127ea18dc85090571e6e406c0fd83db19552b4e05281051dae1b0c5d2818b07460e7c56941058f721ed432785ed02092b4e10985e30bbe0fac3d993f515a618dca7890a11db3187c6554ed78f6e1ed408080ff0da9357e01f8f34974b1ed43d985e30bbe0e941d1839f174a009c01580d5291a27e456a87b50f661edc78b87b91e2a178c2ef83eb1d8e18746aec03d1e692e963da87b30f6e3c5c3dc8f150bc6177c1f294f11d8d1b0e00e8021003e02940c587b90f6e1ed43d985df0ba20e7c1c881050bda1a9c355864f09f20b4476b8e5f285a041c31b8f1307a71b7478241078f6e1ed43d98f170dba3c1a082c7b70f6a1b3c08286cc814b1acc0c587b90f6e1ed43d981071e2a3c5c5d3846b037215b40528021003a006c3618cdb05ce187c3da87b30ba20e441d281b318721edc78b87a90bc6177c1f18f7120aa41bc7d18ec7033a0f4c2e4871903ca236a4fbc63b1abd1b0e052801f07460e7c10540a5820e062c052808b18261b0a052c7b50f661edc78b87b91e2a178c1d283a31db2035466d80a5014e187c6e686891dda197c85246c38f6a1ecc3dc8f150bc60e941d1839901ae08f44fc8d5f00f218ec7a741078d66062c3dc87b70f66178c2ef83a507460e7c1cc8391020e042438486c3295e08240158023025a04ac1f280d51cbe022c5d28c131e263b14a738efa8d87062c1d183990092022c6098ed7047a3cc2083c18b0d8653d408389f70092022c6ae4f318f721ecc7984d5d8f721ecc1d183991f4d27de38485e3074a0e8c1cf8399072252bc0158023025a04ac06a8e5f0bbe178c1f286b30f6e1ecc1cf820f174a3b1466c89f7007e3cba5d2c5df0bc60f943dc87b305ba2e9479794f119ae00fc4fa4ba58f721ecc3d48ec319562dd475f86370c3e141ca6e470987460e7c1cc8391003e00a4a5746c3897e1acc0c587b70f66177c2e883a3073e0e4408186c3174a35740168029004a13ec38482cd1cbe084c2ef85e307ca1ecc3d493f50c6e2b4c16e94f119562dd4a768aaea9e318747979055298f0f5c8374ad38f6e177c2f183e50f663b145698cd900823cba6aec5e30bbe0fac1cf83a304121edc3d993f50c6e531c7628ad319b218846ae54c7873e0e8c10493f50f661ea4a638cab16ea2abc17394ed8c3e53b2a63c39f074608243d987a90a2218747fa90191e6a07dc5858a4905d253729fac7b90f6e1ecc7898ad119ae3b0c3118d5d80823cd25d2c0ed07460e7c00f94f10416007c00e839f07220b2472f87b70f6600842ef85d109f61ae4a16801b074a06cc0c587b90f6a1ea42f185d9074601740698071011e087c6ae8ed70c9e531c313862904aa116c2a994f708d64fd436e8ec515a62e94787851303760cc4a4a53f58f6636fc7738f010cbe4fd2a16d03d285a4082a7bc7b90f6e1ecc3d48f131e0a30dc5d18ec31e16141c0db833108d252526aec7b90f6618dc6ae8f05186e335c761811b0c463e8aa78c02129d3178c2ef83e29f4f3b5c11e8f318c6e19046ad4ed98bc60e941d1839f009653c41044ed7a06a0e7c1c8801f003a406c1648fa7056a397a3fac7d70fe93b5601d8f348317062ca74818b0f661edc76b87b51db21ee476a85d9074a0e8c1cf83991a7a18e4850861d0c3e3aac65a821300b227ac7988b7f011a0632a77c7b70f6a177c2ec86cf0daa1aac26154ad837252b2a75c2a517ba200a122c5e30bbe0e8c1cf80530489535e0168210a18b0adc72f4f1f8e9a42b20c5c7b70f663b5c3dc8ed50f6a0e641c8865703163c7c3278627296232d4189861f29ae39ea78fc7b50f721ecc3db8ed71db237eca7a86b70c9e189c31494ef2189304e3da87b929d6195a0c5c7b50f7218c43d987b71dae3b6476a87a90bb20e941cc807129ee00c4a7d8c131bf60cac17194f5214e3c7c30e861f1d5632d402c805b13d62adc13684730a2a03343f687ef0f9e1f4448e88050ed205042b780ed03162dfaa7ac7b90f6e1ed436785ed0c9d304e03887b50f7253dc01894fb0c621ecc3db85d9074a0e64a7e864f0bda189c31486cd29ea304c5bf54fd873e0e6415554fb8f6e1ecc76b87b51db20e7c1cc86b30d6e1ad46fd8ecd055e03b4082810316fe2adc0dc856f0662060c28a82e9028253e640b891f100553de3da87b90f6e1ecc76b8ed507460e7c1098cb50c3e193c313862929de42b2a7ac7b30f6a3b643d485d90ba20e641c881b90ade0cc43b489250faa20740c083170ab239ec0aa8ed2a9e71f4c47954f1804a0352a77c7270f661ed476c85d90ba20e641c883170ab239ec3968ed2a9db1454a6e54eb87460e6411b54e987460e6411c4f3182da087c31c807501223d3a6aec7b90f6e1ed43d98f171e26357431b80851dad3cbe7978f30912723d44494f2f9e5e0f5479a484787460e7c423483d8fae20f2a73c6370752415aa72c5e30bbe0faaa71c6030409538613684730d31537e1958768a9bb) (ReplayFast.packedGroup 6 0x543c9fa41a18f6a1ecc3dc8f150ade06e402587b71e261ea42f183a50746034c79e8f5913ea004423380050b9211043e585070a223e7a0cfc04b0bc61764a7d87b50f661ee478a83310ade1edc78987a9073e0e6476c87691c1e1acc15541058bb2109a05dc7b90f661ed478a87b71e260cc405d87cf123a15bc3d481050c621da435a8ef90ece1c9c35988170372177c2ec83990722131c076831302fe0c3475141058096178c2ec842b0f721ecc3da8f150f6e3c4c1cf8399020a1acc35b8e0f033e03b4156419f8f661ee43da8f1501761f3c0c588170ade06e402583a307323cbc03d823b1ab504163da87b30f723c540c5833101761f3c48e856f0f5218f43b44103885227dc0c540bd8076335a05dc7b30f7206e402587b71e26178c2ef83a50746200c05d8ad10a2a0ba409f803101ae27d401e83eb1d8502ee3d987b90176383c48287b71e261ed42ef83a5073e0e4405e81492a0e040c7d58ef90a1a041416e8e5f059a1a9c3664105874a0e7c2ef81492a0e3eac1c887b30f6e1ee478987a90e2a1b5c1668e5f07a61aaca1440bd920a012c3d987b70f723c4c3d485e3074a0e8c0cf8f050a0e02f44fa80d71b92050c02a8cd705ce3d2c7c6871702de068205ec7b30f6e1ee4789819f1e0a141c05d8e0f11b2208c3da8f150ade06e402587a9020a21e41b882e705ba335c72f86d5024e050c61b85930b92069c05e80b91e4521e648287b30f7202ec70787b71e26067c7828507020a21e43da8f15066206e43d4839907220e1ca6a95070e2a1b7472f8127186e0d34a8046d5874a0e7c2ef814d00621ecc3db87b91e26141c46c87ed0f6a3c542b781b90f52016c76184710b92032c2c980931f0230da082c7b90f660e7c1cc826919ae0aa40a18104833f1ecc3dc88790f6a3c5419881b900961edc78987a90bc60e941d18129025e30dc72f82dd06a60e1c0cf814301ae27d4134810519ad067e3d987b90176383c41181b900961edc78985e30bbe0e941d1839f029a1b544fa80d31b92024c7c68f4b02de067a36ac04b0f721ecc134826519ae52c46ad40bb90f2208c40187b50f661ee478a83310372012c3db8f130f52178c1d283a305c621ec56886d50b62141c2888f051d863cdc094812f186e397c1a98387034e024c06989f51dae02ea79bc3a3073e0e641c88051295d3b5e3dc87b30bbe0e7c1b98269016e335c0d3805b186e04a4a4640bb8f661ee43db8f130daa144476185071e0a16c4401887b15a20b8c43c88230f6a3c5419881b900961ea47a18129025e30dc72f8353070e069c13480bb19ae016c79146d58f661ee43db8f13100621ec56886d501da53526e4c05500ae1b0a0d0c8d910461ed43d987b91e2a15bc0dc804b0f6e3c4c3d485e3074a0e8c36e8e5f024e30dc2c985c90342024c05c80d313e91b563d987b70f723c4c17187b51e2a1adc3d489050e2a1b5c38c880310f62b4414686d529de3e4a36ac7b50f661ee478a87b71e261adc146839f072237247d586d5097e0f4c72f8709059137263d987b70f723c4c1d1839f028653943618029042121ee17181b90a2a03c409e483b91ea20ea402c1bb1e6d1c2e1cf839905510f4e3d987b70f723c4c2ef85d11f5a13f41e9412d8d561b32095c387027e21ec062c9091009013643d83868097031409594ff0f661edc3dc8f130bc617441d283a30722035400e804d009606cca7e40c58f661ee44fa812d0ba2006c1c883a5003a06cc61b801f004204ac56883a3049a372404a80c51eba3d541218f390c0a3dd2062c7b90f6604b400f83a30722006c06280531d8609346e4802129e21ee43d985e30e161a22096c0c50f661ee40968ed7048a0312096c3a3073e535a062c7b30f7227d40958ad1037601c466b803b04d254349fa950f0fa21fbc06680c508ce024c77583c70259543e01d87b30f6e1ee478982e90a2a06ec2f185df100a04fc08883e90f721ecc2e883a507220f1c0138eeb1e4a06cc04b8c36aa1b04ac2f185df00420f8c02e550b837605040669509900a24243f754ff804e006c01285e30bbe0e8c1cf821107d24fd279cc7b90f66177c2e8839f072213fc1688f050232397a461c7d511853b5e5d28ec2825b1ecc3dc85e307460e9406a89f50bbe11c41f28ec2825701c43da87b30f723c543db8f130f52178c1d283a329fe5354092801d025604b40118ed701da30dc72f86b91e0a03545d181b705ba0d4c28385930dba27d42b78331290206ac0618f38aa0f1ed43d987b91e2a1edc78986b50d6e3be40818e0e90df1f5c4375505848e4072a81c3171d4521a64958868aa030c447514ed78f6a1ecc3dc8f150f6e3c4ca6a81011dae3be435a9500a9ff0e8c1cf8399072253fca5755018f661edc3dc8f13025604b472f86b91e0a1b7486154ff8f721ecc3db8f13009e0144092801b29fb1b0c61b8fa31ee206447e554fb8c6210aaa7bc8e1101153d61308698a9e353b4a7883d51f8f3f1c80c54f1a01e090c83954eda0ba090c8054d5f8c42357aa6fd06f210a10cc8524f2f8662060a76cc6b729bd2e965d28f2f208a0f6482a46c38f721ecc76c861d0d853b663dc87b31db23b0a76ac61f1da9539e3dc87b50ca1531e41088d6a87b178c1d283a3014e034a82bc5c90fe3201448488da8fa71f4c3f84fa78fae234a092c5d1074a0e4409281ae9043))) (q (q (ReplayFast.packedGroup 6 0x3b1c30e83a50bc6177c1d1839f01aa27e40f6802b0296357456a41ed8f661ed43eb81078bc6177c08383c707d2041c3e78659078e012c3d987b503da27e4239826d037a1edc78b87a9074a177c2e883910062007402980510366336c56a8c390c3e0b9c28a869711e623d448588070e2e04fc36b8702820f1ecc3da85e30bbe3bb4083824500560fa2122c7b50f663bb408381ed13f20e942ef85d1073e0e440a581b315aa30e404b8f250076091466d4107820e012c23287b30f6a07b44fc826d037a1edc78b87a9074a17441c88031003a014c0d98cdb1872187c04b8697019623dc1e5c8e10fe507b61d285e30746507a083c7b50f66012c3db85df0ba20e8c1c886590cbe373412a870903da00a400f802d15aa39841e581068f9f178c2e883c708b51c2e136847301911c0e08b84fb89fe3c1a083c4ff020d04963d987b509f63844092870a89f7049414694ee824b1ed43d983a50bc60e8c0928027004203543e889f8824b1f3c3d987030f6e177c2e89429024a13ec35c819f0e091f3e3da87b3074a178c1d18023003a00ac3e747038f6a1ecc1d285e307461aac3538703024a008c00e87cf81aa1f52092c5d10bbe1c0c27c87b50f660e7c1c881248e071ed43d983a50ba20e443ec41258f9e0b3461c8e61024a1c0a3eac7d513f11f6601580270f9e06cc61c43e587ca1f5e5d28ec68fab012c3da87b30bc6177c1d1839f04260fa466d8d5f1d8d1f463da87b30f6e3c5c02583a50bbe0e8c1cf802d00560084105814b19b63b5456a47cf8f6a1ecc3db8f170bbe17441cf839109fa0b347838e5f0dba046c7d646fb8ade3cbc3e78768820f1ed43d981070df63c1a383c70709421b323e7c9250e93238440e47478d4e17ba381c1071e0e2b5437dc1191f591b563dc87b50bd2183c3038651203a4064348901a834306845cf8b6702be2bd20d0c1a1180a054c74e46b59fa21a447e5463d8c7a0c34183903e8d171f5c415463d9fae0c247db440f913a1a62205c04b0f6e1ecc753861f193506860aa8151186504163d981051661044e3038682820b1ed43d98dcd1b861a2c6c9410382aa3f5a05ec30d1b2502ee05d896900f626ba05dc07700f22c82052d01921520adc819404b8f721ecc2ec83a50732012c052818d1745029602587b50f661ee478a87b71e26178c1d283a3073e0e641c880bb0222040c06b94af13ea2b4405e818b00ee3c8c09b803b1e82335c0528f510d6e383ca58865713ee3d3a05ec5e3009602f40824103817a012c2f185d90206109c0c5410383721ed43d987b91e2a15bc198803102263be40d081030302012c1d1839900f6356c11d804b080e304a081c7b30f7200c40898ef902062b443da8f150ade0cc40d087b71e261454174820901da177c2ec840b0d66131a205c81d0faa249440b87cf120a1ecc3dc803102263be40818ad10f6a3c542b783310f6e3c4c28a82e90f521c642f88768841306e41044103834202f405d81110f6a1ecc3dc8f15066215bc0dc804b0f52178c2ef85d9074a0e8c1cf83990292541c076817f103a1f5449287690c6208f408141a1817a02ec088804b0f721ecc2f185df0bb217441d2839f072206bc61b815102a63a8c78585590aaa1d243a381a115a20524a8394291ea2418c84584270816062a089c0bd017604443da87b30f723c54198856f0f6e3c4c3d485df0bb217441d2839f07221ad4286840f035e30dc0a98f0b0ab2155439384890eca24843e888c1096603b40798112881f1ecc3db87b91e2614343da8f150d6a02f405d8111066215bc0dc804b0f52178c2ef85d9074a0e7c1e98ad1029203b40bf8819103a1f443ea88c1124a12d43b48427031602942078f5087a714340dc82e901e608260a094f902fd067e1cf839105921834166411382922b4205ec3ed017604443dc87b50f6617441d2839f072206bc61b80bd1e16054c0cf8ad1022a397c0898fd70c5e288c3a541138f6a1ecc3dc8f1507320e44089419f8f661ee41c885d1017604441d281af186e16340a987b51e2a0cc42b781b90bbe0e7c1cc814901da05fc40a87d9119a150c089c7270e5a540a05ec0bb02221ed43d987b91e2a0cc42b781b900961ea42f185df0bb20e941cf80bd02262b440a480ed2a0e05fc7e9881d014a1f5449294fb0ed1044e05e87b30f720e442e880bb02220e940d78c370f6a3c543db8f130bbe176408b81151e0a397c089819f1df212542ab84fd0c5e1bec3a6419f85d21454198856f03721ea41cf83910d6a03cc0bf881704120b32089c0bb0f661ee41c885d102220e940d78c37022a045c08987b71e26145405e852b0f6a3c54198856f03720bfc0cf81a11df21ad4079817f10323edc3e8943f118212ca05ec7b30f720e442e880bb02220e940d78c3702a23a8c0cf80bc83431ecc3dc83910ba202ec08883a5035e30dc2ef8117022a3c1472f849509fa1c0c0d042098f9e1b5c4828714833f0e641c8862f062d02f63d987b90722174405d8111074a06bc61b819100960e8c1cf8399033e062c200943d13ea01dc79e801b004a52bc7918209017a2b420cfc3ed0f721ecc1fb819f1dd5068637d85ee833f1ecc3dc83910ba202ec08883a5035e30dc0a780e1032a064402585e307460e7c1cc819f1236247449087d90f9e1f4445488d90342006c01280d7295e08244fa8ad119ae) (ReplayFast.packedGroup 6 0x394266cc7b70f661b0c66c4d458f12199244ec7b70f6622725ebc7b90f6e36b46d5861d1b2d2e8e8528fa320661e247984b2d8be242ca4fccee70cba3b8244ec89d13f21b6c36c8d7893f31ecc3db889d1cbe1b746df48e59226239244fd3ff03c1222e77f872b1e011b5626483c08d6b3c4466a86231d8119fe80d90b3056e40d2083c72f0e5a041a0c5c5f11115040e0c585d90ba215641cc8391062e1ed433f8103211e3f1418690850d6a35746e146b5a1120e8c1c8824f03ce18345d1840a820719fc1cc8391062e17a43dc87b5074601bc4fc86b50c9e19442038087043e086442288d5113e0fc4a0c81031ab614f412784330c1e3f0235ac9f90cfe17642e8855907320e4418b87b907461ad4307860b049e370c6be8789216642a47ea8691061a398a35ac9f90cfe17642e8855907320e4418b85e308a61ad470786d50be2537a36ad0af086641c235acc13061a3f3c7e084330d6a1b524fcc06f0cfe0e641c883170bd21ee43da83a3165a42dc3278651080e021c10f8219108a235444f83f1020627e4a674b2d8cfe42fc037839907220c5c3dc83a3165a087442288d5113e2f5c30790ad049e1a446c64bd78f721ed42f185d108a6533c7428e810c6e0fc2596c67f217e3f5c2ec85d10ab21ee43db83a507460e44596860f0c1642b412790c70d2237040258dc502be1b6436d8bd71b7235ec09881ae965b42fc2f185d108a6533c36a869121591f2609884fe8dab01bc3dc87b50cc623ac77488e50c82518233fc6090c0a19fc8478fc520224234186806b043a20fc489882f03c20adc816467f8bd21ee43da806f0daa19fc3278651080e087c10c884511aa227ca0c853d1f9617d47df467f8bb217442ac86d500de19641cc8391062e1ee43da8b2d043a211446a889f209a14f46c5944d28323a5c74d867f080e18dc3e44b2d861a413236ac06f0c0a18242f487b90f6a409486386d50ca2087c10c883f122620bc0f082b7207d1b5685685f1216d062e11f839907220c5c2f487b90f6a2cb436a806f0316193c3288407010e087c081889f11aa211431e821a8dab17642e88559211e3f14844830d048604148088d5f1c1d062e59685d90ba215641cc8391062e1ee42f1818b1b9235147088243020a383c2298d5f0daa3ed4731c53d1d2d38463dc87b5215e356c68e8e970c723a6a707c7b50f6639fc74387291d0935163dc8c13042a0c341218fcf1f6a183c6af86b51f8210cc6a2418b80de2cb411f85d90ba215641cc8391062e087c6e4863d0436211446a889f1c1e040c043818a9c1f01bc75187b90f6a1ecc1f78e9d1d2e3a6c3308637215d3726596839907220c5c3dc90bf216e090c812860f1abe42b4a6786910c7a3a02596c23f07320e4418b85e90f721ed43d985e30bbe0e8c1cf86090c0e1a242168b2d0c9e1944203821f07c6082c6e4908f1f8a42148088fed061a32626e4c63d1b912cb611f87b90f661a24216860707320e4418b85e30bb2383c21285d90ba215643da85e30bbe0f8c5968e6303163844842906d210e411c1ea8d130c8239b2708ce111d85062e3da818b1cf21ca473b4e118f721edc708853d1d2e3a64733863b0c3a4282731c5df0bc60f8c84790ad20f242dc835840907aa398a596c5d90ba2156410a8ec7061a3f147e78fbf08122cb40c54ec78bbe178c1f1908f215a41e485b906b08120f546914e0f843e08fc3dc87b30d1210b431e8e0f280e3b0e0378dc90436211446a889f1d470fd429e8e119f9e10247df4e0fa11e42dc6e4840920d5372603794169b871ecc0838dc30e5a364a6bec7b5217e304c6ae4d5f8bc61744304860f08a535766c587291b212cb668a872f1a7101fe007807e82070fb42ec85d10ab250641f88d5b02060416330865f0095040e3dc81050cb63634596872f0205356e7e8853d217d304e7e8830d217d2e8e3c4908c95ab025c04c8bd495a317a42f185d113ea181c22a4a239b2e3ac432e8eae93f3183c12749f781c206443f3c0a3000a50843f349f58f721ecc1d183910d121a0c304824c901706e407982e50281052e0a083df0296202a4b4c03d04ca01d4a85491d8d7e17ba483c7b104d6188434c48f384f2034a475c66307e2505447548a98b3e1e9a44ecd7d283636ea44bc4870502035243dc3450f0521e623e85730bcd1a5e3d886969057070c09481b2903b1214069418f8382063a40bc3310ecd202609782ef04891fce2e585cf08511fc628c85a308ee179a3ecc6250d191f5e1d4846908291f562e494c7034d1f4628583a907b91f3e0dc832302aa05fa3d4c1a30a823e9c41547098a12045c09e4703837a01dc2b6818289f706e41968075030512b635584bf09390f961748515078f17243f8813c848b14740a44107820e1ed43d985e30bbe006c01383e483db53240ef419d8c161abca04414b9106225a092c0f30ad22012083c1250f6a1ecc3db8f1700961ea41d285e30bbe17441c881071d8e11bc30e8511029600c4010801d036630e48538f7120de3e8c0ce824515aa012402789f919b609b404b82e71dda116c32c869711e623d448581ed0e2d09160db87b50f661edc78b85110096187423781250f52177c2ec85d105d2045c78384ff0dae1c5c483890d1212238446d88090b92050425680ed098e3bf20f6c6d709b213ea0a5c04b0f6a1ecc3db8f17020e)) (q (ReplayFast.packedGroup 6 0x178c2ef801f07d123fe0fd81de911742a42fa9066908319942f585e90f6a1ecc2a8874a906f23a447f46cf91d2245a332c0bd012617a43dc87b507460e4436786070c1e182c12a88410992387433281f1106e227481090a900ce07744178913107e086410f8651165920de367860b0c1e0e7c1c882ca8ccb02f4367860f0c0e3874420809307220e8c12a860b073e36e4332883711161c4486382cb280a40f46d5c309108d222e367860f0c1602f404983910746181c12a88411c3a13241cf888a906f1edc3d99019204236ac6dd88369b571ee43db8c5b1b5a187c6d54dbb8f721edc36c865b1b8920de0258dcb0c3e31a2332cdb9017a1b3c30786071c3a2104264809307220e8c12a860b0bd617a43da87b3085a0f140f390192152227415881e1106e20bc43a891311da20fc33294530f120bfc78f4db9817a1b3c30786071c3a2104264809307220e8c12a860b073e222c85d49f5911642a2420c6cf0c1e0e8c1cf884100420842420c0bd0d9e183c3038e1d01260e441d182550bd617a43da87b30bb2174442083cd0792079c80c90a513ea10e4842840529a636e24fcc9190e6527d630590a90c0e42943079019017a024c1c883a304aa1ecc4fc4841817a024c30783910746181c12a860b0f6636fc4209019214a27d485449f99b6227d63c487112159222e165889c8d9f02f404985e30bbe17441d183911116182430684f904a61b3c6dd89f5048e27e421e9077113a07a41f181e693f302f444586090c1a1b3c4fa82471b760e8c1c8809304a617442f1845b0bbe0f8c5eb46cf8ba217642f485e3017a024c445860908b6177c30684f907460e4412989f90d9e10143d985eb0f6a50146dcc74d0aad27e630686090f721edc3d98ee11dce3b8c4fc90bb214a1b6c30f8e3f03d232e26d4d06f087a42924facda92175222e2f585e90f6a1ecc1cc839128820e641c88313017a222c3028e1d01260e8c12a85d10bc6116c2f485d90c7a155c6c384050d9d079e3db81e6911718441c8839f0596177c2e884f9017a024c2f585e90f6a1ecc1d1824d15a227d4a02874d111636e47088241113a19fc184903c91171ecc2f585e90f6a50143a68391073e0b2c2ef85d109f2222a6adc7b90f6e356a445c7b70f6617642e8863d0aae3a547488e1911161b6c8634e2d9922187c7414db9a0f236e48634e119c224082715c3a3073e00741084dbba0de42a426790909b1b178c2ef8e5c98cb403c21e901c8d9f36ec6c6907283cf079c3678c650c3a315a70ec2412a09384680784cf2025383e12090189b930e441cc83169b870f046e0d3f9107d36ee21c843d20d936e6267909e9b5341cc26790949b1b10d484441038c160e441cf82cb0c0e0f2427986c31b1a32140814d9d8bb217442ac4cd98f721ed40258f090e563a5a511c7b90f66288a445c7b50f66222c0838e950e523a4a47eccd9110d239e47e88e69b1f508c1fa488b8f6a1ecc4458e8e83cf1ee43db81e69b1b40948568d83190936160f087c7800a1f1c41a4d83a07e0ad47d84d7d861653126afc8871abb1e2466cc8fd11ce19924fcc7b90f6627e46d44c978446086a631c06f289902f63d985eb0bd21ed4a1a80bc98ab13446bd4ba38f6617ac2f487b528691b0e6af8f9b285a0ae480246b58d861ee43db86b50e56326474f86231cd11ad63dc87b70f6a1ad2361c7b70f66012c3618cd90c423b12442c73328ca124a420c7b90f6e325a367c61f0c4236720f3cdc518c6188c6cd4103974642a205ecd5d18aa183405e839907220c5c08187b30c7a22146be86cf0f12364c0f3840a8d9f17ac3db87b51faa40f49fe80e7108223f442e8289051a511c36790c29afb17ac3db87b51fa240dc9fe80e7108223f442e82890be60a3436790b8910b31543068d5d0c7a183c05e839907220c5c6be8d830f6e1ecc2f185df20ee1e244424d838f72178c2ef8d830f121974a2583e31cd1360e3db87b30096184c7534d7d817a040c2fa905c9abb35e405e4c979b76317c30f8db88c331ee43db8e9f0db638740f48619192d315608180bd07460e441278399062e1ee43db839f0c7a35746c78d8d0c3e187462a8d8300a608426aec103017a17d4a76488580963a9c30e83e31cdd1ae608287b90f663a0432e8e86817b3dc4012839907220c5c08187b90f6e1ecc1d1824f017a182c85690a51f963f1c80c906f061a4ff46ae8d931b1a20fc158865b12261ae444286d4817b0e8c1c88103049e0e6418b90ad0f6642947e58fc721521e2405e4d7b8782321e002888512261ef233fc391073e0b2c2f487b90f6a1ecc6c98d911b1a35bc3948d8b07ee193c6c286370cfd211e3dc87b70f66361c6c98d8f1b1a35bc36d865b2175040e0818847190d28be4898a2e990b1ee43db8c851cb238ac30f8e2c9af317d48354d5da15a3f2c18693f127f9211e2288609072218141cf82cb07320c4c3dc87b30d1208fc2f587b70f6a18f46ae88471af23ed480293fd01ce210447e885d051217cc14686cf203d211e30487b90f6e387470f861f108e31ea6bcc6050c12008c6afd42d056e0afc7ce4d5da0323f2c052903301ce424a643c6090c0e18147b88d5d1ed932163dc87b7190a321c30e8c7c9abb3d747bc8f7b0f721edc1cf839907220c4c7af82cb056e0c2470e8e1f1cbe187c30e86d903d9356e7278c830c3e) (q (ReplayFast.packedGroup 6 0x15362a3854d0bcd38fe00a921a9c5b1d4c3c283890f4d38ae9aa824123ad387e358849e9c3b10cca3b93ea9c2352242484e0f81ca49c26e5d2bf0952481248bc539122d37160f388449b7722dc247463580de18d26dcc5f125fd18d61f888eb114218d46d6c7cd04311d4617482bc8e9f1d442f6874e9b57091c10c4da98016513a6c6c027005646826c3c36b0245360e15b86889aeb20a41c34d6f8482078215dd3f104310ace15d82b30579356e00c800b224d326614982868dc31b8431181de990b090410c4c6592561e52629c435281e0fc2609c7fd08152ec6a278861050d2e8e00487ca965b1aa431587550ea61e843b783a695a3160c1a2818e93eb17c44fa4a2fa1e6003492b4a1d81d64b9a4fbcfe1057927d62fe85fb25fd245e1fa9489122d25a6130804c8edb1aa43b687529257237c49943c987920efa48fca2f0f79245e29c93e6922710d41e049098d2a241ea7988d891eb0d54a60414b8a26052a3d4c1b70f5106ae0dc81aa828f06e40a348f383725252474c34f18a5238e238896887cb06ec1f246fb83721bea470c329295923763d694dc85430bb415048db837251aa092c50f02490f4e2b483d291ab06e4a40480b8a1e202a3e8c4690fa11c260dd87088faf15943eb48178f5a205a468c7b129e9220e0dc8f2e8e331ebc38c47178f5e1c5a389c7af0e2506060dc818082ff06e40bf417d837205f20c1c1b903051e4e3d587928f2b1eac3ca47918f561e42063c1bd018d1c563d787148ec71eb43b140cd837a0332064c1bd01911a4e3d886928d331ec434c41418376050209dc1bb027504f60dd813c827f06ec09f47658f5a1d923b4c7ad0ed11d863d687608ecf1eb43b346958f621a52439c88310e5215e4418856903f220c40f48ad91c2234244ac8e1115921d647088949053238441447cb90ea1f2a431c87510c51ffe43a87fe9027235440947e391aa1f8a3efc8d50fbd22ae47a88aa914b23d4452484f91ea213a464c9091191230648488c091232424448486b921221aa467c91f119d228e48f88a290e3247c43848cd92562332408c8e910211f7648987dc8b93238c2e448d991ba172246bc8db0b9121fe46c85c890fb235c2e4438790fe0e1a3ddc87d070d00163dd80048f971f2c00247bd8f7a00120d1c1b7034506960db81a4819706f406541a7836e069a454c46f120d20ae2d3882a913b1ecc45448978f6e52e243dc7b510f522060e288f2903b071440e424583860912385c1bd0e151f3e2b187ce90ef1ec4a7044f7817a13da42fc1c12935214e23e8a1c90831ed4a4c42f385e6517206bc1c501ad03460e280d081ab071406a40d3838a034a0c4c1c10311061e0e08186831b07040c641b3837e06ca0d7c1bf035d1a8e3dc86a28d431ee4350469f8f721a7a41cc7b127c905360e1814c8293070c0a447858f6a1e12392c7b70e491e9e3d987a68e471edc39147218f6e1c8238fc7b70e3d1c763db871c836306fc0d847a58f661e923d1c7b30f451e0e3da87828f031ed43c0477f8f6a1dfa3bec7b50ef920be0e288969013070c40440878682021a3f5c90910711fa6145867f04350af61c385c9057a22023e1c5f70bfa4f22388c877070d1ad61c3888311011a26145821d0cff524442f4665819e023230cc3f52912124a22ec5f50bee17c4980445781d63d2212bc45d0b9e115a128c251071a095a308c06513ed183e495885289ff03ac247445b8d6217ba205c7c300090f269fc885a878b14ec24843a590ea1faa0f5d47f03c1079e46a87e8833f13641e041038a764f9a05ec3a3073e0e641c880bd0126040c303860f0c1609541d282cb0d862e8c70e83110c7a35ba081c19f03d6040a0cfc10303e202f404985e30ba20e8c1cc8391049a2e8c18983a503ce067c22d8e1d078a31941e481dc878b1ed43d98d871b6236bc6ba872b1b0640920f3cba3074a0e641c883130c0a184431e81e6874b38ac08141e787220e7c16587b70bbe174436184ff1cbe386436c8e1e820702f404985e30ba20e8c1cc839102061824307845b04a62e8c18983a5122e079c34443a58206182405e83c507320e445d183130206183c2e885e3017a024c304845b0c1a1edc1d28f810c7a1ae420590bb0c3238b404e8c010c3e2ec21e2c2472149040e33280bd01260e8c1cf8391049a0f145d1867f0c0e182c0818e1d13e919fe1cc8391062602f433f8e1d0ba2178c049845b07460934344c63d1b52361a33fc3a3072202f4049824d0f721ecc1cf86050d12184480c8e0f20de0294165842d113e132444e43c9905e244c41f83c920f210f485f43c987320e4418b83a501263e041e48c13061a10f47e043c99c3a0e8c1c88093049a2f3c04d821c878b0e8c1c880bd012609341cf83990792184470e81e70cfe0f143059021059640f438883131b56431a33fc3a3072202f4049824d0792184470e94e903cd18461d18391017a024c12687b90f6618143448ad1204240f4a0288410482431c184867e87930e8c1c880bd012609341cf86d7059618443038e1d03ce0f2444e46118dae02f4049861115a2210431e80bd01261b5c3088ad1108250141c8839f05960e8c12687b70816356c6c681e7190a326459686db0d6a18847354d5b88161b5c1c8839f05961edc2ef85d10d8613fc70f86d91ab52cb612090248f831f0400249178c1e) (ReplayFast.packedGroup 6 0x167c3a287a29e270db47894f938e9e1d5435487848d071a0c3468f8d84ea1a927b3c59b1ecd3e060ce87649ef7120c3514f7986aa0af27bad38507ae4dea7b8c53709253c4e2d48f12808f04dc02346198a6e186248bc4cf122d3db62a88e1e9ecf146443c4f6388720fd27afc4a7241504c61b381310b4e06ca3f2c3f50fca028a7aec8bb091d3d6603387ca9eab11e433a82750d4519562f486550ca211fc3514f518b4e06b27a7c12307821ffc4464f4b8a2e3d262d183a69e8718143cc87049e8315442014f3d86c216840d746dda7da4fe41df86dd03bd3ce615a80e30f8e077a133c63904cd3cbe28d87229dc316e42e185c50e560d3c7704f2585f61c92791c0f10a1204f278fc12702910b8e17186b70e29099e13386949e1b16947864f0f8b4e04c41b381ae9e1b0da438087a29dff14a417e814c9df70a0406b4ec58a520522753cba90f093a96a7c813c9d4314a43924e5f947231cc0798af89b931b0419f85ef0c561e0a6e2c6ad28f136b62b9857909392eb6316841d0801012e0258ec4965b012c596454d8096153243cc04b10f11fc602587f08bcf012c5d643a78096179a18dc04b074d0c6618c838906353676295842d0809364e3838c309b23054c5b24d799b22364c3948d8a99b30d6c3ca4c638ffa0472602c59906b60af25ebcaeb022a283a502cadf022e28125e2c9290f292e9656c8bcd02aa2f12445c181108f1c2c3dcc7d310351ede17485150e2e1a5c3dad4f31215190648a93f70436190439841ed861a08720c5c4d9057e07b2025c04b031642842fd90548f67038c15a82868e0f3a6c0a88b9c89e713cc24f46c38a7a0c3463146b983ca235a32bc067014118f66e280a28bc72fec5f28119143d17663948c048ba300f4a8544f7886a502ca68445983461a2c2e4418b8096062a1f8c06f28aa0e621d1c1f903b9012e02594d8814b01bca2b404b87460fc4025806f0c4e029411f87b90f6a1ecc2f986510c9e087c2038219108a5054a0c852b0a721d2c3548fd2820f01bc083404b809635e21f8c04b1af20e8c1f890990c4e029411f87b90f6a1ecc35494e70c9e1d2c10f84070a5650640378dac87e3189ca1b43a39e5e17d4823439f8c4a17ba083cdad07e1012e3938f2f1b3a3724025810719b2184c1d141078f721edc3da81070e523a843098ea480971c9c6e48f2f1b3a0e7c02543a38f6e1ed4786872b1d310e7e30987b70f663c3c0838ea68723064405140bd83f2077a052c0bd0c520292163c4950981041612481dc817b041431380a5814a02f42f74105820a41ac2fa90ac820b3c7c082905d1e3e3fe20ced4db10fd04161c8888b0e4e0e8c2ec85d1033a154c08282c721090e461d186d70f120e440168e5f00561b0a1c8c39f072200b416542c7814a0e8c0ce80bd0f6e1ed4082902d20fe17cc383908a820b0e7c05283a31df60e4427b82c903ae02f43d987b70e0a1324158819d1e3e1ee43da806f08b242548178309058e1a243f4828b020a087c4308657282a101c1cc445980de14dca6690371f3a039424988b511360fd40829400873301bc1f840a5873202942f14399814a3ce431e86b90d4e0e6422c90668d7300b41d1463d814a418a2f1c6011fcd0e6635486a7073241aa22cd00b073e0e4416590c520510e663c49066814b02942ff8ffc814b3ce41d18f1f07320e4435486a7014a0c4c31e85e30ba20e7c1c88027005600b422c82d10d71029635386ab0d523ce41d1839f0722029484d909f0f1200ac01682d10d86397a052c7b50f7217b4327841f0d4e1aa4328821f074617d45d2802d01491ae635c8846974b17d481985f501d642b418487e91e4a019c0138f3c944724a4a3645dfa9e624c21d1cf231e5e177c2f183e31e3e17442298f3914462f5c2198ba520aa180c1d14bd7a10a41b41ea9046974b177c2f183e31e3e174479784531e72288c5d28bd70036177c2f183e31e3e174479784531e72288c2ec82471e823bfc1ea8f709e83177c2f183e31e3e174479784531e72288c5d2824700363db279ccf1f29650e8e1d1839f07320e447fa94b707aa3faa79bc629083e1002455c8ab1261288e3dc87b3144604146cd865b1b3d3cc603182189e473c8c8374f2f87321ee43da86290ca20e8c327841f046d3c9603183090fd13c8e2fa90449e3f02f43dc87b30c4a1a1278bc8a30fd93c4e34087a69e230bc43914f0b837a236446b87d3018a032c1be81409e1306240c6833d02153c162b8855885f3016c17c814c9e03147c28b83ce9dff3d8c7b385e69dd7321c1de4d8381ce0c1c6c14ee39f463e841d34ea381d63a8a770c76511cf536c425463b91ce226c9fb806f0872091c31d82189db3514410d4ed78132032a76ac2b901c60a2a763c40b1022059a762c33b04de0e9a761d45104313a8e15b82869d3f11fc3524e93894a488a748c52302913a1e0f287189d0b039426982bf02453a0e26783be9d030d643dfc7bf0f2939fe121824725a639e601291b49b5b36b4450463b87e218ec3314e6d860e1a2231fc00d221918d603786350c6618fc33182190f9a23b2735d427081539a6734800d00124832734d111002e4382733c7550e960ce43c24e6385e21c8233fc21b05a719fc14442cf85a60e2c1674e5d81ce0c1c81c4e598a56101ca0c47a98b1a1ea2728c4bd0939393e29584c91c3d))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c3628b41021e2e3418f82e101ea143c78d875f160e35e45cc826d009a03140a0803104251d7e01d82691fa6050233ac5db072e07041bb8b9d0f0a06fc576834d145617941d08b9b0d4a2e6433a8321163a0e5c1d082388ceb07040e2896704da145417487af0d6606d433a475d8222075c168475b873a0e849f146758d6a243c2f1c6130e310dde0df81c115da0d34515832506ee2e6c3ab82e90a2a178c3a787ad038207144b385d3036a17941d0838f0d4a2e6413684730d6a243c33a871728ce1b5c32c87a68ceb07041d085e50d4a184c5cc45e38f5a07040e28967037e2bb406185d3036a17941d0838f216a178c3d181a10b3219d43528b9904da1a443df4675837e070457685990f5a07144b381b50cea2e6413684730d6a0af4487875f0e3119d60df81c115da16643d681c512ce06d42f283a10d4219643ca892f126624d40f286b50e32097c3af8b2b11be19d42338b828bc71b5c06190b50f5a07040e28967036a17941d086a521562e64136861f0c721ad45838b1d121e1c5417186b305e62d021bbc3250f5a1d5c0df81c115da0d340e289671456030c2f0839d036a17941d083770e9e068485a86a50e461c948558b990dae1acc348826d0f2224b449a94db0d6a1d94170856716821b245c643778eae17842e9839d071e0ddc3d387a30e4218ac354875286ef0c943d681bf03822bb41a681c512ce28ac06181b50bca0e840e186d70dde1bb45a78133022a0b6c7d787990d422e6413683070e220c1643482c28187174c1c787271aea1e8c18286ef0dda030c18681bf0386176c1cb87270f0607140da81c10bca0e845fe89db1d362d7c54e8e8f1c361eb42b783310a12164c16d83530d4a3a5c13684730579030e39385d3071e1e8c36b87a50bb60e5c3c181bf036a070c297853b0a6a0ddc5038d910f5a030c0a990450bc62fec28488d71192137a061c7ad037e070c09981c5036a0704570895d168a2d7408a82db06a6142426f8fa51196231c3ae90750e2221f4061813e86ef06fc0e0875a860b35d42ed83970e4e1e0c0df81c1060a0ddc3adc15f02aa1cb457943778e4e174c1c787a30dae1e940e281c116c60ddc3ad904502a62574239846716c219c45ac475b940e145417485db072e1c9c3c18d910f5a14d429781c5036a07042f283a111be243435287150eb60af4600815312ba09b45b04c01838a06fc4b9826d17fd0dde2ed83970e4e1e0c6c88a070ba60e3c3d286590f461b5c826837696c706fc0e08c0102a62d8a6c8c1bf03823642826c1c5038241140a9835712ba2c94239867316c141160e281bf12e611cc2338bff0ce22fda503c1bf0382070c5038153143d0dde1b9837106ee14d429781bf036a07042f283a10a2a237c48688f70d4a1c543ac869517fe054c5b043058e4e174c1c78d750f4a19643d186d70bb60e5c3c181c5037e06d42f283a103861a94826830517fa276c74d8a9d1d323a5c3d6833105d214541368473208a1fd483a86b5032e064c823c70b02de04f2182c1c5037e06d41818305145605446178c3112fa411c616504d838a06d40e081c316be2e745cd896714222e641818305208f1eb4174851504da11cc35a9045921e23e438a87590d2940fe5cd8151185d40ee0a8856f186128ae0df81c1038628ac0a88a10a06f1ebc17485150d721c5a6bac5db072e1c9c3c181c5037e07042f283a1034240cc39489db1aea40dc136903ca06f07045af85db072e1c9c3c18e9b0ade0cc40df8bfd0b320d6c3d581b50bca0e8481b86b5126a51b436b903b207b1a9474b503b836a070c54e81c513b617841ce8473057a14543918e98a06f06fc5fe859906b6070c54e81c513b61eac2f0839d036a0b6c17482e11c363a646f28d791d2e11cc39190210dae1bd4745946d1d1e140c4954d798bca0e843524d758bb60e5c3938783037e07040d090330e522d7c74d833117fa16641ad81c513b61eac2f283a10cb21a8474b865d04da11cc6bc81c3153a07144ed81bf17fa06d41d0838f049e094c0498d751c36078c64a803b05ca40d606587d30f7535d608a82db1aea069a819c1bf03821cbc3958d928e5306fc0e087291b233644601425586da19f412a860d0f4d1db62b9876ca05f40b490a84a7260940b625284a9241932160338c849e6706e40de81b712a6015c5714f2ba05a3ccc0fc8f2aa05b07dc0ff9014a053091c3314fffa0760a4c7ff50258a0a163c2e4502185ee1b24392501f84f2035a80ec0eb1ee5406e03587caa03301a421c83f51ff6226401a90b101411f9621c82490fc9404e19d82a8a023000c0c8811c8c7b18f410e500f880611d4202500b8c4e1aa43b58752a00b20ac28e8129071605227fec66d08f21a8a7fdc4391b1d3fe645083f49feb16b43d14f4b8c5e399a6d6c4750d6236b43588e1f1e9612727f6c4a709213fae316840493a31e644e84fe78c063fea7ebc4d1056a532a7e6cfbb0bf63f327eac17f0346208440a4fd3818a01327e8cea503053f3e2cc835b03493f2e19887649f8f03745d84fc586960e1a7e0ce6b05153e6e23d8f9a9f7f09b423986969f6f0ba428a813f1f6b54240654fb1812a0d5c0d34c0988da159446b42ed85da30227d6c2e90e290f1607483c49f5718b422884009f4f146c38e4fa389a2123a7cfc58317653e762ba87829f3709cc05680d28e8b) (ReplayFast.packedGroup 6 0x35e45b0847303261e0c3c28f930d6618bc0ed8b630d8a1b1c5ad8b35021e157428780f510fe3e1c45f85390965076e0e0817502a635e45b0858d037e06540d087ab038a257423985db072e064c3c286b30f063e4c3178a0705d2145430981b521061c6429686b88327064c0e0817502a635e45b0819501861d3c0ccd0b5217a1a448554193838a07040ba815312ba35e45b08473037e06540d087ab0326163450380c30bc20e740da83970bb619643ca893303361e0c6c8856111be14545b181990e49066e1cb85db0c563e4a0ccc6b3125a536c49981b5038215843b288df0656143c59a86c916b506560e0817502a617941d081950d4a2d820cac193038205d40a98a07018617841ce81bf038606540cd819916c61d6c1f58b45026604547d787990e45066632c81c50382054c4ae8b25012a11cc13687b102b205742c68a07036a14540cc88df10fa172442a88f710421fd412586971f62032c30f811503be00cc3e34199838217840e281bf072e17942ed856116ca1e0c39b81990c0e19ec0588f6f0c3a0f8c5aa419b82ea054c0e08195164a07144ae858d140e174c1cb85db071e1e9c3d2819b0dae2d8c28a81db0ac22d943c287370d6606647d686fd0dfe240c5ae8b451042046c7d84195832605d42c68153140e174c0e083970bb60e841c781950f4e1e9436b819b16c614540ed856116ca1e1439b86b303323eb437e82550dfe240c5ae8093168a208408d81a683b705d4503851505d207140e0815312ba11cc13687b1032616340da83970bb60e8415e88df121a1c54359878504722c7a0cdc38f0382054c503839d037e0e5c1d081c30eb60fac5a28133022a3e947d486911dc506560e281c102a6257423987b10b1a281c0da86590cf219f43408b59012e06640ca8b630eb60fac5a28b5d022a14243ea41958a2a06520ccc1c1072e176c2b0855d16ca2d6c0cbc91d0f0906560e281c112ba11cc13687b10bc206d42f288df10fa172447b94630fea1a5c22180cb0c3a0ee401883e916a9064e0e281c102ea054c4ae815902ba281c06181bf06e60d6c0cb819306ae0d4c0d08b25168a1e443ad8b6116c611cc7db803b0066513c57d883503c6076c12790230f32243a0bac23d0bca0e840ba903c82ef166466c4175838608f454e83771d32145417485b303822d7c0e289db037e2ff41ce81b5074209b4239817702e605c40ba950b006200ec1098c9482ef070c54e81c513b606fc5fe819703260d5c1a98fb71b16386c018803b05da32520b9c19508e609b415e838702e605dc1e594f70e16064409e419584da066c0cc8195070e0f2ca7b904686ef16cc11e81c3153a07040e289db037e2ff406185e10d6e0ddc17282db05c2325470d8de51af21d6c74b81a108e6166479281c3153a07045af81bf17fa06d435986c90d8e3a2c38385690a1e3e022d9c23d037e2ff406181c1072e17942ed83a10f621eac3d68f211d2e068438387370d4219ac7534377847a1fbc35b837703862a740e08b5f038a276c0df8bfd018617841ce81b5070e212ca7b94db0bc6325401d880b1d1616cc39245e3847a1fbc35b8377038a276c0618d790bc611cc74b47ef837e2ff40e0835b06a606843ad8e1a8d6f070411e8b5f037e2ff41cb85db06520cc46f28b9b0e0d178e0e18a9d03822d7c0df8bfd0bc206d41c3884b29ee536c79285b31d1615a428780f3057a065409e45b38d661b14383856f0ec90dde0e289db04da35e474b423d818607140df81b5038228ac1bb8151064625f411e85b10b8616e428785090a2a30846138c2f06e20fac0d085b30d6e178c35a46b78bc206fc17282e117762f8c3648f248b6717841ce81bf126a249c3c986d70e421acc36286b687d717841ce86ed0e450dc60df81c106920d3c5f7875b034108f60df837702a207144be83231456030c1ce81b503820e5c1b88bbb007609a417283eb034216cc61687b108e6232c1a48bef0eb630bc30f823d2a16033407680f10fde2f8c0f287190d660aba11ec1bf03820e5c1d0807100ea08f45d248cb85ca09a401d83870ebe0f2c59545b3838a06fc4be81b50bca0e8435086710f22306c0588bd508ce2b541a58f1920690fae51582e5038a06fc0a8897d04d200ec19181b50bca0e843d5834f0ebe1ad41c3816f126a0f2c06685b308e61e5461686590d410dc60df837702a207144be8a2b018606d40e083970bb6232c1f5837105b60ba41708bef185e2f8c6bc8c2d08e61d6c0d08b4f0dae1bd461385910f2624cc46f903b17371b1c3c24b4f8bc20e74391475b8bc20e74377872287d70ddc0a881bf07d60d2c1a48bd50eb62fba487c39d071e0b2a127c3a1071e093a3c8c5e5074219cc35043eb86ee05440e281bf12fa0fac2f1c26d0f210fae1bb8151119606fc19180c30bc206d435a892707d62f8c2f18c2f1e4a1acc363903b0d6f1d9461845e386ee05440df81b511960c8c6bc8c2d0d6a249c48783970bb61adc3c286b30bc50fae0da837702a2232c191804d018a28ac07883eb02811ade1bb832302a2030c0df81c1207630c440b87650d6e18e43598be305e62e92595c16f0199232e0df87b10f2335e461643eb86ee06fc0a88a2b038a25f401e8c0f006217842f283ea8ceb01c4215437794560e740e281bf036a07041cb85db0742070c5768967069a0ddc5ce87850cea)) (q (ReplayFast.packedGroup 6 0x68427c83768b6742ac85190830cba196c3614533874217941b980330d4e0b8c3518e9703862a740df8bfd073a183437886f304163a3c0998c95022e18547d0452d8ba60e3c3d287a30dd618943a344f983822d7c1ce839707420e3c0e186c50d8e043c7458de501f221921bbc39d0bc2114c39183730d6607045af856f006618c41988769123624a449381bf17fa166478e82130fde07144ed81c3153a0e740da85e507421b5ca368ff30cb21a8c74b826d0c2a197435a8c951b160b6c10581e306ed0f0e10983c31d31114e10981bf0382364a214c34f0f250fe6036853920390fae0a88b40878706fc0e0903e86ef084c0df81c11c362f940a98b4486e70dcc7f3906086e717cc2ff9050865718342f742f38c0a1d1a171c605073d095635784f1093d093e2288fea847b09b434a423b8c8617ba11cc26d08e62422109cfc90bea3eea0edc5150ea1066e3c486e2833318a40cbc41f08050656071944e83271ee4066418b807a344a0bac2e50ebd041e21c8247020d030e17485152005014e029872d0e5630ca029c5d917f900ce7e685e1073a07140df81b503820e5c2ed81c3018605d40c9815f02aa27ec4a98d7915de1ec42398053032a196401981a103360d3c3c1879515e624b44948561064a536c43e87650a2a1acc3928af08067065432c8053038205d40c9815f038a06fc0aa89531af22bbc23987b102c2058c0da83970bb6065c019818b1f7e23dc46f85610aba2bcc57487830f0a1cdc48e418b82ea064c0af8155032e065402981c1038a06fc4a98d7915de11cc3d880c30bc20e740da83970bb6062c36b87990f0642d45798561064a18e443f88d7174a536c0f287650d661c94578861f05c62b5c1798adc831707040df85e1073a1c8c3098af0806707040e281bf12a611cc13681c313f617841ce86070c12181433e867b0e462b6c0588ae715e202647bb8f6b1ede3d6c30e861f0dba062c3de80331f6d06560df81c102ea064c0af81551af22bbc0e189fb0ba60e3c0ca81990f4e1bf437f813315d62b7c08c8fa91f4a1a447d04199832a17a40e081750326057c0df81551af22bbc06183970bb63e4c0cc419580a607040ba819302be07140df815512a635e4577847304da1ec40e189fb018617841ce83970bca176c0ca878515e6158419281db03421d3c1a790b5217a18dc32d8ae515ce084c284851515d62bc439086e7084a0fe42f74213837e070c0e089fb0bc206d443e82bd12520b6c174879315be2bc436b8e6283b707040ba819302be06fc0aa85db072e1e1457983250ac2014c0e289531af22bbc23987b1018606d41d0819710fe536c3b3863904722e920cbc1c1037e070c4fd85090a2a2bac1f58af0832b014c0e081750326057c0e281bf02aa254c6bc8aef08e609b43d881c313f6030c0da86b3032a2bcc2b083250eca249446f850f0a1214545748aeb15e21b241f58add03420b84770419580a607040ba819302be07140df815512a635e4577847304da1ec40e189fb036a0e5c2ed87830d52065436386cb15e22ba42f782e90a2a157439b88df03420d3c1808386832b176c1cb878300a607040ba819302be07140df815512a635e4577826d0f62070c4fd80c3036a17941d0838f15ba0c7c170819503423e4c1a7862f070e1ad41e589350f2a197456d825301261c2c038842904762b9403c8ba4832b176c1cb87830d521cdc2f7405382ea064c0af81c1037e05542e9838f0b0e162c29985310b122bac0d08ae7049e07040ba819302aa057c0df858915ce162c0d083970bb619ec0298325063e2bcc56e8dc90f09014e0c9817502be05540df81c10b1606842c48ae70d022b6c1a58659038627ec2c38aeb07d62bc417481c512a635e4577847304da17840da85e528ce187430f8ae315ae0f0c02983e8832707140df85e50742064c4b982131af205d4503819516c614540da81bf0382064c570856303b6065c0d0858b11be23dc48682e9038a25cc5ff823d0e3217e443b423d837e064c0ba819516c6184c5ff419782ea281c0ca8b63037e07040c98ae10ac6174c0da85e507420e3c0cb823d0d421e9c5ff86d70c2640da11ec5e507421a940df81930cb2076c0ba8a07032a2d8c28a81c115c2158c0da819711be23dc5ff8c010c261a5a0cbc175032a2d8c0df81930ba60e3c2c385330a6216245fd8bf7047a2ffc12a86770cf60cac0cb87a30dee17ba0cbc799032d0cae0df83c3089a2fcc30e9082832f17842e983970bb613e43588753032e127212ac5d3071e093e3d387a50dfa1bdc127862f0bdd093e2e985e508a613c483d423d8bca0e8433886a0832b076c0df819302ea070411e824f032a161c2c58bfb07d606820edc1bf032617941d087b103b5093e0df819303822b840ba8a070bc20e74287850917f22fec1f581a11af2300412787230e4a408437a86c517b62f946c8832b01e20b841aa88da849f06fc0e2897303822b842f285db00e201dc2158bf4847b06fc0e289730bca0e84109c47303b506560ba81bf0382064c5708563036a237c43f8925117e06520edc6a517fd06560ba81bf0382064c5708563140e030c2f0839d032a1acc3924195837e070457083970bb6070c7e58c030f0a1b143638bf9021e03cc25a85fb1f1d064e0ba8a07038a06fc0da81c1072e176c0e181530b1a25740ca81a10f56) (ReplayFast.packedGroup 6 0x200a0b8c72f085104ae28a82e90255014e2b787688067084c01981c5037e06d40e081c306e61acc805819700a60f0c3d7830306ee2ff454e89db054614540d0859902e60cb4194817902e20cc468e8de51d361b2c3268e8b1cee0ecc60488c1096905ce02981bf06ee2ff40e0821300660dcc80582a303420d6c0cb83c303862a741748515038a276c18187af0d6618c40da81731a3a099403a804d0f76079442787190bee08c20b9c05306ee06d410981bf17fa07144ed830303862a740cb83c30f5e0ba40e0803306e6402c15181a106b614540b98e970b321acc31886490c96114c73b856f0ed211b40ce43778606065c02983c30f5e00cc1b9900b0d66084c31881c5037e06d40e085e5074228ac0a8832305d225f415181a1069e0ddc2d9838f08a640cc81d8fcb1236249c35189290d6a196412f879517aa16547aa8c1a871f084c02981b5006618c40cb83c306060c8c51582e9038a06fc0a8897d03820dcc80582a303420d3c1bb85b30c8e192460c809100ee0c347a943778f5e184c192c26d08e6103a181c19700a60f0c3d7803306e6402c3598213038a06fc0da81c103862d7c4b38a1115da145417482a3034216641818321064a0c7c58e8b9d1682193432486cb16fa16cc5c68c090c263a1a181c303037e07040298aed042600cc1b9900b054606842cc8b5f069a065c1e181c314220ba428a81c512ce1ebc3598631036a0ddc132826d073a2c742d984530c961d8c5be94db08da15ac43f43778f5e06d42f283a1009a1c440f289290e321e54309865908210c0e0df81c1042600cc1b9900b00a60a8c0d08b5f15da0d340cb83c30386284417485150f5e1acc0da85e507420c0c1859033071e0ddc1ce804d03ca1c6430984118d4616ca1cec1c1038a259c5af8213006609941368b1d0c9216ca1c7c1c30382284435f86c1171a2d0408780f51f050dde019862500a607040cb83c30bc217942f7860706ee185c1f18b6e86ef084c02981c116be0c2c81842a38ba60e3c1bb405380660dcc80582130ba606fc0e0838f00a60a8c39781a106ef1e943d183018d4e0b8a151c03306e6402c15190aa80a7065c019837320161acc1098631038a07045038b630a2a0ba4029895d06020ddc5ab82a30e32241448594db29e621dc5b086471b2215843b04377837e0704570858d038a257450382e90a2a1ebc0da846d0abe237c48682a30e310c060df81c100a62b842c681c512ba084c503819716c60ba428a87af06e61acc0198631036a14f4297830116ae11b446f887f121a228c38c85f508210c06109852f037e07040298ae10b1a07144ae8a07032e2d8c28a87af06e61acc0198631036a0c04482890d29b6237c2398b610c8e192c6c88b1f0ed10c060298213140e065c5b182e90a2a00cc1b9900b0d66174c0df81c1071e1c5438c86d70c261e8c5b081a10c8e1ca2029c213140e065c5b182e90a2a1ebc0198631038a06fc0da81530ac625cc0298d91060214f429a837717ea191c5ff8613072f11cc483887686ef11b403b887f1146104a180c1bf038a25cc019837320161acc109863103820a8c38c890b29e621dc5ff86470c9202445fa8ba500f23d4a151c5f520d1014e0df81c50426054c4b98563140e065c5b182e90a2a1ebc019837320161acc31885d3036a07042f283a1071e0cc43b488dd123624844928613125207945ff87150d461b5c32c87a30342014c2c5879511be0d642338bcf1eaa2fda0cbc03306e6402c35982130c620e740df81c1072e0e841c782a30602281c1bb81530ac614b40d081971b221ca419887611242219c46084f917f2143c07984b50c06400227cc6b3037e1b245ed80f105c20a943019068832f06fc0e082130066402c180837702a614b40d0858b0f5607144b98563140e1acc0da81c30d8a1b1c0878bf917b6143c07982e1032d0dde1098301140e00cc80586b30c6207140df81b50382070c4ae8ae10a5a16340d087ab06ee1b14363810f16b62cd42ae850f05c203d40cbcf950a7a14ec7c384b30c52065c46288bf1e7e41d443f80c102810dde0df81c115c20d6c2c685e1073a3644394856106ee1d82180c03320161acc10986310bc20e740df81c102aa057c29681a10e5e162c1a7830115e60c943b18377923624a43c983718dae1c8a180c1bf038607044fd86c50d8e043c5748add01ea3e52151c5e1073a1c8c109837709f216cc3d88a2b00660dcc80586b3038a06fc0da81c106020544191897d06e209b429681a10bb240cc18586c50d8e30845f180f305c20a8a2ecc1bf0382084c019900b02a214b40d0837106461b5c51586b30c6206d42ec845320761da448d892712521ad43c982db0b222fbc37a8c268bb306fc0e081c30d8a1b1c0878c2101e63e52180c3730dae084c1bb84f90b661ec45158033201618c40e281bf0382259c576852d04da0d340d085990bb21e4c496893529b60c0435981b503821d8c35a8b9d05c21b1c5a045d9837e07041098033201614b40d08aed069a28ac35981b5060640cc18586c50d8e2e345a082e101ea0a8e4258bdd054513e6019837309f22d3a2d9c1bf03822e640a88c2c8a67182c1f14377837e0704109803306e6402c29681a106ee17dc5a786a70a6613e417185ef1d2e18a42d944f98bca0e8435382e30d450dde0df81c1042600cc1b9900b0a5a))) (q (q (ReplayFast.packedGroup 6 0x35ba7a9c5f5270d3d2e3018c1a9cef1dac3284dbb8c061d5a383c6a91ced0ebe38384d1075e36ea3fec7fd02be048a0adc4d102b64f9a331c24303ba18843314f49a9d605027a1c603254d3d062fa93be823b06dc0dd811c8c7b18f4383c3b707621c1a31ec06b0c7a0ebe1d787b29e7f18b41794f358c520caa26bc4d728d91d5e2fa930c8d9f1284a1386cf05121d5c398432b8d4e0caa791c6290c5a1a82790c83502093c7e3b5864e913b17fc30192f2829f14e4a0140fd829e03f2247d439091d19562f5876b20161d3432a838d11393c762fa860325dd3c6e11f81ec9e3317fc2fa92949df717d4977485590aa1cca023c017008d3b8e03583071ae913fe45984fe9dc3180c762c5f526693b0e2fa93369d4f180c750c5f525b53a663138ba89d2f1f1ca1d4e878bea4dba5ecc76b17b2402a73bc76b0da5398e15b943a9c23218c72e4dc98bea4d923a3c6290e8d37162ff8dad8bea4cca6cec5f52379364e2fa93189b2301b403291e682d706440b54d878c0636162fa93248e2b14e470887149b0717d42ff85fb27b135e62fd932e9aeb0ad47e04b5d901e509c5ae4cd9848e087264ac5ff0bea4912643c60318a717d49534b2b856a2caa619c06f06123f02618c5f5258d2cae1848b2a985f14dc18480a4985b231c2704c278bfe4d1a610c5ff2525306e2fa925e98330c24033854c981f17fc9b64c0980de0fd2602c0691ff5300603792c683db01ac0f64bff861a514a22dc62b08b52fe6032819117f2102a3b3c0670ecd2ff629d830b169f01940c88b4f08152fee83a893497f31ff40914bf78c5e10121ffc5d70b9e11f42ab83fe97eb1be42f74bf3a8da069c5f7c68b12692f9631794aa97c717fc8b14be1826e02d44a54bdd8d524d125edc53d07e52f663a58bd586c61e9a5e7c6d30d9a2e7617b8f2e888b18bc22247578eae2e725ddc62f08b52e7614686d297370c1c15a93f297330ad46c24b6f80d651449f449d183f227425b1c8a5100d1536a28945289770ad45d8442383220c1c30a44218842108a10cc2250431011e1ed8046892f0e9c2a684bb092d27463e3810491eb27441454767a89e23d2222c7670a9e15242224b61848e3b0a5aec16b02360a2a5a7c81102d52cd618393e88ecf10143b38402965b0ad4a1d4b2b8486424a0cdc2b903352c960fd81dc8e2b01b438a449189521242465c06d086a232c7fc4b1f85e21c9257dc43528212bc645288d891b7236c1454aed8926048c0af828a95cb0c2410e48c580d6231210dc06b04352b8e46084b28f67321c3d94ae1a02a080c80b883d0b912b7e00c801322ed2b7656a9174953b004c54e46d5885a1b5256ac011001e4832515c3d514552a7600b916694571294383c7b328861c1a10dc195060e086a493d075124d2846101883d11f1281e02f944e8d831b04a1780bc93a305ac409886092cf521c1de491789b20ae47a7490f887a092430849098032005c9044907887a091c0c886148437211410d4903896e125a47ac845190923a6a3d80a291c70194a2748dda5820c1c9c140bd856a02f237dc2b50df5236e6c3885a8df7048c3fe836b111222cc37d48cb80ca1f2a462c307043522de44688bb0df5220e1ea911890f74bbc0fd92d090ef0f5c1de415b9166532c1b5815b0245219615c8f3490ab218c48c48419176124231cc53900da18e240bc8410ea51fbe005801521cd1ee60359102878313441e047b389a20efa3c8c089011a16045d9442388460e9a3b4c59d1e09111620c83a7088a10023b3c44b08311d8e17a851d291918de0db86368ebf00ec4df441d86ba0c6a20cc41908390fae3af83eb15ba05545f143eb82be0faa3afcb351bca054c5ed475b86723e7a3a8c405201e3d223a7c5cb0b9a131a3a2c5d70bba131a39ec7990e951cae6eb8bd9022e29c20d6c5a103591c6638c8be1022a29f2394c2ef02911c6608d8119143508d62ba877c846708d4119831a8e2b14e41f9470781ca3e8a37fc24307451bee9f38d9d07811b7618693e88d9715c42bc84028d93148438e46c185261eca35cc4470832100235bc3c11b3a124a34ac5510a5a36b420246918a7201b4a12467d80d60c1c735942a883b10741d3465f8aa214b40cc841d1e951936a46948f0c9714741e7463d81ca134480d8f5c8c7322dc24841db8376076a31bc7ab1809185e3d588f4872f1ec41cb412b837604aa192c1bd064908e60de8238818706ec0614175837a05d230ac0670c79184e0358d82829706ec0a545f98b1623a20cbc2d9032d17960dd90368bc7118c81245e1837a30222edc06d122d17660348c52806700cc59645d38a26238a1f2c7af07c916ce19886fa837f09840df456b81be3fb22b0c62b1b890a8e1708f22847b1b1c15141e385f6078a0bcc51502f1083e239823c841b083c1cd820c8a6b18ac4e8452f85de3c7a296c62f1e8113e6356947488a71ab47a144298ade205a208c56f1105103e1b78ff487870bf475043a1890e3bea1cec2fd1d890e3e1b1874485f3149c17c43778b0621ea1b9c47b01a50c0e288861d0e2d0a8e19f82f704e31e042ea872484df15d43c0421384de09320f1c5210e49071619c873d0f01070e0dd82e1109507061308696837f197c34b41a184e20d940f1824c832f0d6428481190dbe076409f82c510d220020bcc2e90e2d05ce0a084b5117e) (ReplayFast.packedGroup 6 0x513c35dc8611da9184e5eb8b4c855b0afc0ef427d84fa0ab22efc4d31ee51716a2793fa8b6f1894a41457d83223b1a25dc307120d110e0788aa4842f0c1c10b4383905a077a1bfc06506e90dee3d582bc86eb036c5d143738872053a1b4cc57130600f451b436598ce32fc04e8bbe8683025404c8c16867b036c00b87ca85a30b44a294337961e27fc07a8b1885df090430942eb9cd60a22168d3ef1add0ab67f185f720a109f630185f51fe509ce0708b4e84cf1ab439e421381ca3e3a103c0411295080e07184ba836b000415d41a18b06063a0c3c1870291062629584ac830f1474291849a830b09f406b41438d460c04352412f861a0c2494e412d8a2e15ec1d3411d8b2a1eac136865b297d04060d78023036103fe09682ac811b0fbc2af887f119e150a019c01b006501261dd84428067023401985c7070606e40de81b70062012407f89531e6601547c88ad715de18840808ae706e63e6c13c8adb15b204743f588f110721a6412382291e7504761c1837f0406081412082231e75040631081bd036e06e44a985c70b8a0e0c1bf810115ea0da408e81bf10722b6c32c827304a504761b482ef11ee23e443a883d07be080c1dd81d715d604bc38082d0820318842e385c507060dfc32d869711ee23e443a883d29c60f82044c65b0d2e177c3ca4049811a02240248367024e16ac0d94049837200cc0db808d037a01244a94089811a00cc0dc81bd036e0224024895302622592044c08d006606e40de81b70042007c028804912a6257c4b0808906ce0eec1098f6912b2090400f900c81ff02341b381272945023601981bb037206dc7d489fa809f013c7fb82231e9900ce7d480328103122c2a04033803600ca027c22504523d12019c1b5009202040da82ef037a06dc4b6804f011a20240c3818912f60e241ca8337068a0cf42be857712e625fc4b889791f1225f410a86bb09161cb44b7909d212e00cc129408d809e06f40db808112da06d417782b1028603fc080808d034225bc10a8973066e179c0c681850b0225da046c1b7037a25c44b681bb037225ac0e38fb31eae3e5c035811d01c240443fd947b101e530c04f404f837a06dc040896d036a06ec158808d028603fc4b8801f009e25ac0e38fb31eae3e5c7ec806b023a09040f0945b202102360de81b7011a25dc2c0808112da1e445de8389072a25cc10a896f003e09320c2c1bd036e25e402d820712ea0ea47b08241200d02360408407011902060da82ef0682021c040826705d60d942ea8185003a05221b2c1bd036e25cc4bb8bb3020225e4028897507523ee4183902685d70d04a4b4267837a06dc0c3885f031a03b407f810112fa160c4b8897912fe099ca4b897284cf1aec2e285bf06fe0dec39687651242219c46082a50c0612d20dac1bb037a06dc49c81b501030d0404088810bae06320dac1bd036e06ec49c85c707060dfc1ba85b7036a00c450b8c13143e085450c81a106ca09cc129824d142a19640eb82eb06360d1419e8a311436071c10087eb1f6624bc478830d0f2a099c519867314590bae0db81bb142e0bac50d81c71f660c1c7ee488181022202041c0831f6d3ea600d801d06ce528a08ec0e10239059e29c81669f23121c7d44f89901206242bb84989f0b3e148248f89095e425a7c2cf911f0a12a482f4f91894a129c7c84c13866e525a08ecc1302391076175841c85a70c1c16988c49fa703a4a2748fb848607723edc307108a218446281d183a20a22370c8fb27da4fe426782b70dc23a0a395ce5d00d639aa023c8ff03f61f6c02347198e321caa7e6c5710b3e0e9a0b5c06501c205aa7e5cc0d255e4a9429b92a2981b303429e853b262d1d4636587509f9315cc1fb85589f8322646a2c8e51a893a4e749935526ba12a490d4e939f823a4c90e4fc1895e129c9b64faf863e3eba7ddc583031921be43789349f6f16040c64faf85be1c427d6c0ff1765215e42b89349f530a040694fa58d5612727d1c5250e391b4e35486d30d9a149417b87229f43194c32783430af61e023a8c5170ea11cf6315873c9f3f0f647754f958ae2145c2cd83a69f2714a417e87229f1f14ec5a74f8780be3a5a7c1c5ff221518f62fa863c875f03941d74f6f8c164cd235bc88d11761ada24bc6b1092d19f6073867c8c2f164430b471581d21c521ffc47707fd2bee0348afa872f06f41cb42398f6208e2192c7b106491f9603487e48d2b18bc34a465f8d62197a2d9c7ad0b652b560098ad4837f11940df46b98c5a1ae2325c5270c953d0e1e580c88c7b3d0c0b1c16301d618f20b1cf6f02c6003400c85f5004244627c0c00d00323dde2fa91189edf058c7a0c0190ead2d76120868887f30904a62416382c62d7401683f897fb1aa431394a687f30fe407585f517f90cd619a831097fb3b8c9b24b5d96ba0fe618383f896bb058c7a047478ed61d2a1fcc53900da03ac1fc87c116ba102a0b1c163005a1d1c07585f5278a134c15c8bf902c600948f2474782c618343a38bfd0bf617fc2fa8be527c23cd49ee4747804a18342fd85ff0bea47c43a391f282c7058c7534d758bea4dca46dc5f523991ff62fa936282c703ac771415d82da3dba0adc4d101d60ad43fe815b02c6057446d47fd856a1344075840b203a1ff46ba4bfd81d62ff27b7c28d02193dae23481aa9ebb1daca5a4f5b856e)) (q (ReplayFast.packedGroup 6 0xd0c1a28b0f067233bc0a8834d02fa20944648507071215a42b18cf719f616a42e685230a3e293467881170776138436b86d91a021ce43d145a986860cfc1a28b0f0ac633ec2ad85a9074d05f628387af037206940d18093012e044408b899b149a034c06a805500e200c402b8c3d19e2188c23183bb07be223c449946911b205f42b480ed1d2233da394c1b9125a24cca34882911be06040d2846700e2024c7a245a986860ce419f8cef069a0d145878151063a0e542cd859f19f2340436c85a928de24b44999469105206940d18093012e044408d8117133633b452680d30e5201c4076817c8b530d0c19f83950cb2196c3518cfc83530e9c2c2811103522f0c0a8834d0346209441488c9126616a467a8f75091213bc67c849f0a0e137c41e86d91a0116a62c285a90b3a168c6808cfb19f21cbc36c87929eeb0e9c2c281a3105224cc7b3856319f620b441e8cf91a021b64a3786590cb61a8467e4f679faa03b426141a98f5e16140dc81a90b4216b42d585a71e7633ec6808cf519f2158c1a7872f0a0e1b648d78793005624cc962843111bd1c8636287209a5f04441a18339067e33bc1a681a3104651a434588210bba117c2eb8345161e06e418e856d1faa060407680771336121c242847b19fa33c467a87b10bc621f467c85110a2633fc52686c51a5e13d42624f3b82a205545e18cfb0b4206c2150c31d104651a40c080710d1620841a1833f01f2128479980ed07260e54150814d00ae33c42858f670b921ec467e84871e7615fc7b4c64708553d9e1a1833f072a11a42378f6199e63d5e67e8f138c8e3a7a150c5dd0a52149c28e80d719fe33c467c80550f5e30f42f182e719ea1c447cd825d19b90256677834d02a206dc1c9831d072a068c0d2811101260524a52839d048a1774280852719fe33e467887af023633b404a899b00aa034c61e807105ce188c0c088190e92207c0f283870bc61c5c12e8cf50dae1b6466e8f131a0102563d78cef069a05440db831d012a11c466e887f28d2060405b82bd05ce0a8461e4f4d88d221fca34818100e201dc7a2c0d313353cee79980f919e6208c4109469030201c406b805719e211a41d4850b1f7a21f2799cec7149a03cc67b4ec781f203c452c4b8d812a097c0654b799d8e2e345bc855d16f92e362af856517193b1e2b4856d0ac63b2a750c1b708ce025c6acc5970fa9355617e8529291915e62bc847d074d34be29482fd0e412ee636f8792975f2ebc5dc8a47023628ea5dcc115022e320a5d7cbb9142a04645d740498b1e0122696c1bb0a2a237a2b8c5711a3f12542ab4c678776046427049698f6225a260bc6ed1e5d135623984d492f70b844bd4c1391220f7c2fa83dc8ba303d42e84bd7822e04fa2e8c47105c217425e6c1c71793212c5e0c14504612ece199835f06352e96219824301490aee03782ba974703a47b94b4f81ce036c905486590ca3b524d4c9a925e521ee43d81f703fe4d3a5a6d20903f6484a577c5f7226d2b9e0fc912707aa44a2571c1f921c5220e889888322212b6e898913307aa44da56ccf7507b20f6c9ba4ad783f244da516c5f72299287e9ab85f725a5286e191832d065233ba50cc1c711c1285e6618565196126b6111801128a23cc24d5c48b2096047a4d4c5ff25cd25fe81792fd265212bc908497d85f6082a14fc97d05220a7c9c9497da48a0a4c915497b81ea05024bbc38d072a0c424b9c38d046d25c675092d2845306041148223267925be32c879492c30e1c3a4817e8843108411b49598b0e122c2818ae311ad254e2c48461011923ce0fd8f288e1f03540c5c18b015602b45e0418b979202a4673414b84c23f1209ac5010b9a17740dd84c9026a03c40798cfb19de33dc6788cfd0b0e055429087b10b92235c67f881f20ea079444882e90c3a0604181807112a604fc26c83de826b14042ee814b0e1e00c409a8d5512c21ec406a80d700e206ac2c9858f179a02ac6a14135806214042ee81bb0b0e04d447985c900e2207c06b87cf0316267a09ac1350f62347c6ac81550a42043c7be470f8a0206ec387858712b217243d883811a3e25b60aa820892b3207c83a87cf02820b84677470f8a0217340dd8d1d19f634ac6aa82e10f6208240a08151100e41d45d287d30bc606c46a18093015626a426ac26d0195052e28081bb0f5e0ba4387814129ee031448688d70b0e34ac6aa861d060613540a5470f8f5e1c3c26485010b9a1774018895300e206ac47985930b1e2f344b08d43015603524a9c1bb0062035c4a9895912c2158c2c3896d0f5e21fca34896f01e233c401e899a92df0f94088811702fe06bc5d2496d9a5e00f44d649619a5600f44d4495992b234b423989a092b300f423789aa92a734a401e89a69243036c007816f0af923e60f08123a8b6048a478c4391f820fd2440c583068a2eca43cc879221e447c14a90e090f321e489d829f21c921e6149829121e11da624d8769093d18660758069086a186213ed3ff03b904b613e812c8ea309f43a8483d84fa3f32416c27d1f29107613e841c884309f4210449784fa125a222c27d08891a5613e8694883309f420c423384fa08ca407c27d1ecd012e13e804a901309f443c47f184fa1fc23fdc27d29390e9e13e83a6863709f418d47918f560d540264765810a407a39ec3270d691cb612185c48e03) (q (ReplayFast.packedGroup 6 0xd1458781b900b601644cd808f074e06a40a5817f030201cc03b8cf3017216143d582090b4216744078bc319ea33e47e7817d08ce208467f887d0a06142467b825f949a1b141e14209863a0cfc1a1833919de0d1458781b900b601644cd808f074e06a40a5817f030201cc03b8cf3017201c42c28cfb0e5e08242a0854307da1fcc42987770ee233dc25492ce84130d0c19c833f19de0d3c1ca88d3115a1fd449984d50f2a33f432c86228173003c03883a70b0a02e412f8bc30b4216b42d38cfb1a0233e41a7872f0412234c456887312660c3c5dc8fc684bf0e9c2c2834d012e33d43f887fb0b3a33e46808cfb0f561cbc10488d3119a22b4345887d1266068c2668792841315042a1848b07da214c67b414b99de2c3c1d381a90b0a20544948821119a02dc0958bc3069a025c0d18cf50fe21fec2ce8cf91a0233ec397879309a61502095c5850b4216b42d58cfb1a0233d41a785a8816f205446688211252207c6778b0f035216140dc83eb19f220945e185a10b5a16ac67d8d0119ea1eac1a7872f0f26119c2a084cb0b91023e19f834300b2266c1a28b0f067233bc18e83950712173428085250a32149c05b8cff19f2293417480bf0126023c402814100ee201c67980d58fa61354067ccfd0183191c35240bf9e7605fc40c80c5027a1c2408881b31785023e19f83430a4e29342928cff05d21ebc28c8cf9068a2c3c05b85010b9a06e419c8cef07260c741ca83890126023c03b80bf018233cc067817f0f9e054467d8bc3035e04441f2858f0b2233d468087391f91033e40c874928d203141c3887f0e120d2c2c78bc319ba02bc67a408f8a4e293401d8c3d0062149467f82e90a3233e405b85010306205440c881b0c1e03143e9813d0e16046467e8ced05da08447bd8cdd03ae19641a5825f049501661a28343067e2c3c0dc833919de0c741ca838905f2293404785cd0a02149428c80b719fe33e43d782e900b200c406b80d500e2060c40c8749103e03143848bc3015202ac66e8cf50296163c67e85c908c2223a02cc2e90f5e0824402815100e23cec5e180d7015206bc02c8cdd022230f41a5825d0255023e19f834305f2293402d8345161e0ce418e8395074e023c40e80d7012600c402c8c3d05ca0acc07680cf1e650ace6778b0f035208240bf8509102a33e441083ea835305440aa8bc30b4233ea067c343067e0e5404780d700b230f4018805b05f22934263833f0672016c1d3834506862c3c0dc8cef07260c741ca83890ede1ddc36286bf19fe10ac0d48cf30a2a1ebc172858507c61a9467e802d08d609ac30f82c915c217941598cec811f016c1d3833f06860be45268071011e00c402c80cf187a0b941a1833f063a0d14587812519ee0ce467783891e76060440a88191252208446680c50e522f0c2d394a319f20444284813e8e5316141a18339067e33bc1a681a3034a045c67c85a30e5233d21f5c58519de169c2cd8bc307d620961a681a4811f0d0c1a2949f011d0be61c9839500ae523c01180d480b70d141a1833f161e0ce46778393063a0e542ea857f0af615d46798cfb02aa13bc40c881b018a1f4c02d82f900ae209217ccb0f19ee293417c808f01ad0be60188059101630f202dcb0f19e60be46778cfb02aa02444cd807708da016c087916480b7016c412c10d0299016e018805b019a09a461e42f981da3ccc0a682f90062015c61e899b00ee11b413480cc89df06040bf807701da3ccc4cd8057029902de28f85271e65029e1a1833f000a05f467a833919de0d341a28b0f02a20e542ad85b90ad2158c67b8cfb0b3a20b41d38cf90a46147c5268cf1022e0ba40d18825018a2f5c018803d1336029c06a400586860ce419f8cef069a0d1458781510712173c2ee80050ada158c6798cfb1012120423f847519e2266c67e8cf50c3a025c0d2882729e63efc32c865b1a021ce43d2400588be0d0c19c833f19de0d1458781510f5e06e41c9831d05420014411882128d221f40bf85110a0e14540768cf119f2293423e82451a5e33ca002c45f0bae33bc1a681510f5e06e40d2800528d221fc288850719e233e43f8848519ea025c4cd400599de0d340a881a50346117c3d781b9063a06040bf805f01da003c06c8095000a29343f081db0a2a04dc05b88d9133601fc4498487090a33f4678861d07560f82150ccef02a21ebc0dc831d19ee143443f85c928d21a2c0bf80ed012a3cca0bec34306720cfc677834d068a2c3c0a887af03720c741ca817d19f213bc150881528d224a441088cd034a024c04b899b01aa00c43948cf70a1a0f4c43f8a4d08c6015c678472986860ce419f8cef069a0d145878151105a04b467d85a51a0216a639787950872150a277c33f068605f467c8345161e15a42d4851719ed0a8619f834302fa33e419c8cef069a0d1458781510f5e06e41c9831d02fe03b42778cf71e661434122809502220a84750899a89df0cfc1a1817d19f20ce4677834d068a2c3c0a887af07260c742bd882d0a2e04b467d85a51a021ca428a8a4d048a04442778f668e530d0c19c833f19de1cbc1a68345161e05440dc831d072a1ca44a9879519e6196432d8cfd0c47191c350417d86860ce419f8cef069a0d1458781510f5e06e41c9831d072a141c0be88210c4621f423284611ec1223e7898cf28c470e5418e8393067e) (ReplayFast.packedGroup 6 0x14745268f33021e491c3c5878d02f21ed4349418b8c6206e41ca838911be0a841cb88f713361a4c46886590cb633740c58252827714040dc851b0a5233e45268f330b22235c2e481ab018a207c038817f02a22f0c0d78111027600c401e80d71335033e0468343067e01646788345161e0ce4677831d072a15fc2bd857519e633dc67d850b019d02b61a1833f00b233c4288805b011a0d14587833919de0c741ca80ad074e15fc2ba8cf3019e33ea056c343067e061419c8cef069e0164678851100e633f4237808d068a2c3c0dc831d072a0e242ea81a519f214745268f33035216542cc8cf517863c3c67686db018605e41368261120a266c66e9469015a3cec0bf41a985d206e446b81db0356031413680710282266c01880d6834b164436c88df126624343c987130e4e1acc3be418586860cfc02c8cf100e633f4237805b0af604b41d38cf90a46164436c85e5149905f632c8343067e0164678807319fa11bc02d808d068a2c3c19c8cef07260c741ca83a70afe15ec6798cf70752142c0678d010d0233740e088f70e9221d43e783e101da3ccc018814c829733dc2808cef161e33ec0aa8cf119fa11bc0dc8a4d1e6604d43e78cf9103651a428d94f310fe33fc7df81c10b1a0f4c4cd80d580621c3a05cc343067e0164678807319fa11bc02d8345161e0ce418e8395071204b467c8523026a2932047ccf70a1611bc0dc81550b12237c2e488f7103e20e47df87cf030230f44cd8f3300e201540c2407380b60d0c19f8059072a023c68080b90cce19ac338807301aa1a92095c129048903561a1833f19ee33d4678833919de0e243b886470f4633cc2f783a90dee33e41e783bb26ea0306184939a80e70d0c19f805919e2023c680805b017219c467a84630cd6199c0398cff0a2202341a28b0f03720e541c4857b025a0e9c67c8523149a1a942c7877111ae1e8c2f788c90dae1be46338cec81730e541c487a50ee21a82047c343067e0e5404780c119e5023e02d80b9074e023c1a1833f00e633fc02c8cf1068a2c3c06a85990b222f0c67c812d0a3a33dc799810f07523c3c67686db246d03561a1833f00b233c4234805b067233bc1a7807319fe14440468345161e06e443e892901aa1964a3686d90db633e4676812d05423c3c5e140d5872a1a8a067c4690372055439789530b163d3467a85c90126207c345882503022f0c03b80ab133502e61a18339067e33bc1a7805919e201cc67f8511011a0d1458781b9072a15fc3bd857519e61a8467d84690cb21cbc05bc58b18c9023e1a1833f00b233c40398cff0a22016c1a28b0f03720ce467786d7016e0e9c2bf857b0aea023a05bc5d50dae0d0c19c833f19de0d3c02c8cf100e633fc288805b011a0d1458781b9072a0e2435186a50cb21dc432382e319e61abc2348f7f0b3216542c58591178633d467d8cf90aa613a422881b280e702341a1833f00b233c41a28b0f03720e4c1ca86a30d4a01cc3bb86471a021c941e1871f19e61404290851b149a3ccc17186e908d233e4676859105b604641e3408f99e633dc67d84690bf1023619f83430f621eac3d78cfd1a0233fc039c39507261a8c35286250cd61ddc2f786e50e3d016e1a1833f00b233c41a28b0f067233bc18e83950b9617340d4805b19e6023403987b10f5633f468087fb0b3e33d467d83ef1f863c8c1fe408d8b9a0d0c19f83930a16144467b8cff00ff1b14392407388d206a42c281b91e9a1724049868b104a2f0c2d085ad0b5633ec6808cf50e5e023202dc33f06860ce46778345161e06a42e685850b96016467881b9063a0e54203805b133601cc5e1834d00fe24d404780b70b92118c2378cf519fa1fec2ce86471a0233ec350872f12dd02de19f8343072a1ec4067408f8b9a16141a18339067e33bc1c9850b0a22141467b8cff19f21c842cd85a50dae33ec680872f0f2501fe18e8395103e1a2c0c0882500e2024c0694073835216140dc85a10b5a16ac2d38cfb1a0233d467c872f0f560d3c23185e30a0a237c439881f12660c3c0bf818117720374031828700fe1f8442c405b867e0d0c19c8cef068a2c3c0d4858500b233c40dc8393063a11c402d8073149a144c0478bc30b5a16ac2d38d0119ea33e43d583bb1826235a047c5cd0b0a172c1a6808f012e33d43fd85a31a0233e43d5811708b1023e0d2882710421f4c43e8385019501ce18e834506860cfc587833919de06a402c8cf100e605fc076839300b611c42c281b9072a02dc5e18095011e035441340b78b9a16142d085ad0b4e14bc67d8d0119f233b439787ab069e14144958bb8811f11c42e685850b9606e404b809519ea20843fd85a31a0233e43d5850510f901ce2388cef161e06a42e685850b9606e440a881f016e24a4466812b1786025c67a87fb0b46340467c87ab0a0a172202dccef161e06a42e68585006200f4526948d029a0444076817f102a02dc4948821119a04ac5e1834d034501661a28343067e2c3c19c8cef07260c7402d80591336023c1d381a9029605fc0c080ed00e201dc679807300620534799874f0eee10aa039c31d067e0d0c19c8cef068a2c3c0dc805b00b2266c04783a70352052c0bf818100e601dc67980b90b0a0e540be8d010b5a1fec5e18cf5069a069423388270fa613545c68cfd19ba19cc311417d863a0cfc1a1833919de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162423e8cf10902266c19c8cef068a2c3c0aa85630f6217742e7845f0bae06e41c480730f9e03b40408cff0a22187446f887d11ee23347df86590cb634043d287270ede02242a0408186860ce419f8cef068a2c3c03f8cfb00e61f3c0768059000a11d467a85890902266c2b187b10bba117c2eb81b907260c743628721182e131436b86e71a0213d41a7865b030e04747bf8139149901ce1a1833f00fe33ec02c800508ea33d42c4847d19e20d1458785630f62177422f81b9067233bc1c9881528d224a443f851119fe1c8460b86d702e23402002c34306720cfc6778345161e01fc67d81550ac6016422f831d071233cc00285870b12163467c8cf5178611ec23b899b19e201dc13681811116206c04987d31056033401e8a4c800b0d0c19f8cf3067233bc1a28b0f00fe33ec0aa85630f6201642e7845f03720c741c4807319fe00145e1808d0102266c03b808f03020f9c67c408187120cfc1a1833919de0d14587805908be173c2ee87b100fe33ec0028bc3011a020468081550ac6175c0dc848508f633c467a85110c3a0fbc46f887d12a623dc4668727037e14fc3d287a319ba12243028679123a1312047c7b1037201dc0c0888b28d2024c43f90050a2a2932046c563037203b43e7946910fe141c28a8cf9149a04a40d7408186860ce419f8cef068a2c3c03f8cfb02aa158c02c85dd0bae0e4c1a7872f0b16020467f86c50e421b5c3c9892d28d2233c3e7854101da022624484c48103162c1a18339067e33bc397834f068a2c3c2b187b100b2117c0dc8393063a0e240028bc3010203b4044893311be34b42838a4d025633e2044c7930f2a1b6436d865b0cba33e46768cf519ba02bc09840818b161cbc1a7856308be06e43e7808d28d21e4c43f86d70db614546768a4d024e0b3203fc0590bba175c1a28343067e2c3c19c8cef00e633fc03f87270ee21dbc39c8d01069e0224679856d01020b1c67c408d8ada117c0dc892d126651a446f87030a22266c2428cf08113117c240847d08ea266c6788cf504da18742ca808880ff0d0c19f807319fe01642e7845f0bae0e2403f848108fa11d44cd8cf119ea09b4288861d011a1df431884170d32154c4778489092a231c67c83bb0b1e136c36b86d90f463402046c0590b9e175c2ac8343067e01cc67f805900fe11f4678861d0902266c136847519ea173c22f8345161e06e419c8cef07260c741c483fb011e2474680834f0b2a196c002946717860b7417382e919da30f4526812703d20b2203fc343067e01cc02c85cf0bae0d145878cf30ada01fc68f808c811f1e9479f87a2811b1ddc1a1833f19fe01642e785d7071233e40408d010f4a1e8c179862d0ab1020628387b100b2117c2eb834506860cfc58781b9067233bc1a786d90b2206947bf861d0cb633c423b8cf480ff0d141a1833f161e33cc2b6807319fe1ec434780590b9e117c2eb81b9067233bc1ca83890efa01fc3d18d01069e194c31286290aa6125467c85070db216440028f7f1786196c32e8cf519ba02bc129407f8d1e3e842e785d70bd217b431286290f4a154c24a870480e701642ee839300fd016e23a8cf480b30cfc1a18345161e0e4c02c856919ee016c67f852100fd016e1a18339067e016c6808345161e01642b18cfb0ad233dc416856d19e616f42d7855b063a0e541c480a7178616841d3851f0a4629347ab8cf119f21b64677834f0c3a030c13682611336337405481b080b70d0c19f8345161e01642b18cfb0ada33cc2b48cf7072a20f428f85210a4633c467f8a4d1eae0ba41c48343067e0d14587856319f6167c39c87a50f46181436b86590ad233dc2dd861d06061edc485826129e6337434986790c62247411a4059868a0d0c19f8b0f067233bc1c9831d07120164678805b011a01cc67e80ad1a0202041d387730af61de42ba87a50e4a33ec32c8cff0c3a05f40478cf481030d0c19f80ad1a020164678807319fa11bc02d8345161e0ce46778393063a0e541c485010172020428d852919f2293479981350e721e943d186590dde33b408c82db027a02fc403802529e6082c41c8c3c81030d0c19f80b919ee14040568d0100b233c40398cfd08de016c0468345161e06e41c48cff0c3a033c46f85c910fa243447b881f119a04b467c80810f4a1e8c32c86d70d2e0df438b4081868a0d0c19f8b0f067233bc393873919f60554040412d868a0d0c19f8b0f067233bc18e83890a3a2934799810f0f9e04b439c8cfa819f0d0c19f80ad1a02016c1c480cf0cb21e943d387350e721cdc67d858719f21bf42f740cf86860cfc02c8cf100e633f467f861d017202b4680805b011a0d14587833919de0c741ca8389019e33e428e8a4d1e66043c096873919f616240a5412d8f46491c36b8179120a48aca34830b02fd033e1a1833f19e233fc30e8345161e06e418e83890b0e163c2c98cfb19ea2f0c39c840f0f4a181433b868119ba0984a458bf519d902e61a1833f015a340402c8cf100e633f4237805b071204b429080b90a4633e467f8739149a18743d287a30cb21b5c3db85e504c2163c66e868119e902b61a1833f00e633f402d805919e2033c1d380ad0a4233fc30e8184815b016c06783a70a020d0c19f805919e201cc67e846f011a0d14587833919de0c741ca8389027633fc30e80ad0c621dc40c5859119f2) (ReplayFast.packedGroup 6 0x439c0039168801f003c00490ce858b017c49042b381b603848ff42a180d23d8a130c871061d097e1318327070d094e16d8119027905fe0a9817e848b0ccc20e42358b3a11d41d3420981ca1ef20f4c5f526e104c6302813083cb019c66c41e3886a0ef20edc6af093a126c2a284e5074d070621e81bf9b820ef20d8c2431e61011602281dc835f1e6431585350d061a7474f41a9919224ba0d2c62f0d52529a0cfc687015a044a0cecf090211066e3b18108832714740844045813201120c5c5510939061e0748061000e102a0c2c19f09b2222441b819a82fb039462a417998c6102a0b8c5c10b763f420a8d4f90305052e19c831282930ce47dd41478646054408b8fd4827703cc2b48ea502fd033e2c587ab03720c8c067413989f601d40c9413584fe050c79241318f3218ac342412d85b20764162412b88e22e32094c4630091049e238846f13460a0469d411d8f560c7c067c72f0f7d031e454803f0c422842061c599013a19845f940bfa8da215c12540b986a6165c0d340af807a0b6c289813e815b0db43d140a985220a5495640a7856e2ec204ac5f72585023e1ae831a811b11c4289803d05c203c4a8540899e160e041c280819f6a050203fc39900de508a039c6ab097e126a029c33100a5016e2ca846311bd01660dc856f033a10a202ac50b0752301a002c343067e0ce41a28393063a33bc58781b900b2117c2ee800519ee15a4044805b1336121c242847b090233f46788cf519e61ec41d4807301da3ccc0a4814d011e00c402a88d9187a224c31083e080e70d0c19f805900b6266c2428cf1000a33dc2408cf30752121c67e87b108f60c741c9833919de0d1458780890ad2173c22f85d7037201cc2e488d7103e23043e784b119f612242aa85570e7e1002039c343067e016402d899b08f633d42428cf1090e33f41a28b0f000a33dc2b485cf08be06e419c8cef07260c741c485950b1e16242cb8d0119f233ec5e18739182e3c343d287a319fe33b432c86d705ba18741a4830328ce2414130946919ba05fc0548f3a80b7001402c833f06860d14587833919de0e4c18e838900fe016c2da807319e211f423b848319e633d467e80770e0616542c7858904da206c6808cf919f61f4c39c8c170e163c3467f809319da0b7479d8349028d01ce1c4831d07260d1419f8343067233bc02c800500fe016c5878cf70ad201cc79d817f1032206c0f288a5010233f40468cf508ea33cc03b86330fad023602c85cf067e0d0c1c983890b2a163c2c485971a0233e467d8bc30e72305c09887a319fe33b436b82dd0605020618e834506860cfc587800519ee15a419c805900fe0e2467780731e7605fc40d88a5103223041c9805b011211e423f8cf519e616542c480770752340467d87d7096a1ce431886b3046901ce1c4831d07260d1419f8343067233bc02c800500fe016c2e7845f0bae2c3c0dc809300e633d42ca858f0b12340467c8cfb0e72305c78687a519fe33b432c82dd0692020467e847f1f561562040c26d0c3a519a039c47508f233cc67e8077108e1c0a02dcb0f011233dc2b485cf08be175c0dc8073021e020467e87b1035621f42e4807728c6207c679817f0f9e11f40a88f3b19f633c45e18093035e04a44068cf907da016c1dd8440810302cc5878cf70ad2117c241847f19e233cc04883a900ee3d1c0d54073961e022467b85690bba01cc0a68a4d01021ec47938cfd007a120c67840818bba117c0dc81ab0b9201dc40f8cf302fe11f479d8cf1012602047854073961e33dc2b4845f037200c40468cfd0f6223642e487d3103e1354039817e811b02cc67b8b0f090611fc6788cf301220ea403b916880ff02cc1c4831d072633bc587808919ee15a42ee845f037203b47998149029a00c40468cfd090611e423f8cf119ea33cc04883a9011e01dc7a3807f0b91023679983930bba03b40a68031029204441c4831d19de022467b856908be06e43d8808d00ee33cc23e847519e233d4047887d11b220844638893012a2f0c0948cf907760f7425384dc811f163c2cb8cf902522f0a046c26d0f6233dc2b485cf08be175c0dc807f019a17243f69469030205440aa8f3b178633ec0948cf9101a163c2248cf4811333dc2b485dd0b62142c286850f0a0633c467f8a4d19f211f423b84850906305c6798cf5133633f4680834f0cb60224277870302a203b40958bc281132054494837128d9001602c8343067e001467e848319e20224288851304be33fa044c34506860cfc5878059000a33f423f8cf30ada11e467a84871336120c67885cf08be06e418e808901da1c0c40d881f0fa602342e485e30b2a162467c8d0119f61ce42b8408d868a0d0c19f8b0f00b2001467e847f19e6121c4cd8077090633c422f87af070a33fc06686c503c600fc61e408987120c7419f8343067233bc1a28b0f00b2117c0028cfd090e266c23f8cf300ee15b41c985dd090633c4040807f08f233d42eb81b90e8a130c3628cff0f5e17242f1858919f2125467d407f903e1fd40c080c700e7024c79d400580b2177422f834506860cfc58781b9067233bc1c987b100fe33ec2b18005090211f423a899b19e233d42c4807319f2178c28283bb103e235c3e7889101da02041ef861d0e8a1b1467f4081806200f40a68a4c80e70d0c19f807f19f60164002847519ea)) (q (ReplayFast.packedGroup 6 0x185a067c10f06f2098c6588c6f18fe32cc6578aff1482046407c8503091604ec91c853d248102fe1ca839b04e1013e027823b01771a941ca877e809f08f405b86d70d661c6c3628143026a17bc1c68259072a09ec13a82810c860d2c34f83771f3a19643338f3f0cd2024405d87ab017e013c6728cf3162e3114699835903720ca416f8bd0809f2de436b80cf062e013c08e40cf96f22df46fc8cb31d960bec4f4404f809e033a08ecddd191e39cc5ab82fb13ad013e3d5834f0e5e51bc496892928d207bc57f804f1671033e6568b771be639c416f834f019d02fe0488b790dae0c5c05f81c5023e0fbc08e89d91bbe39f45ac81a1192104761f7858b0f560d3c397946d125a24a4a3481ef023a013c59d41ef86420554114411f823e01ec03c895d12b6255439781c7264507160f781c5069e0d646c541c58f5651bc49681c528d22d7c6f28e8b13b603e427d41ef93da2e0c6ff8cbb1db6068603c81a0838b24c43e9892908c207bc0278b071326071463041ef88c22d044e38d6b038b01ec04c80c8809f013c7d740bf8f561b5c05f8b1d1a3a33ec6268d4303720d3c2ca8a231f5d02fe36b858b03de1bd405f81c505f902fe4cf8d171a063104670809906aa076405f42fd8b160d3c397946d125a24bc467886b0a860fbc67a8c4719ce342416f81d905060b020f7c58b0f5607bc1a7872f038a51b449688cf0a8615041f78d41091634fa0f7cd1b133e33bc5898d190a0611b450d807701f206aa0e2c58b0e5e05545878af712ae06f41f0411d960e0fbc58040bb81222de408e86f50932071418b80ba838b32d45bf82fd1bf502ee05d81c503de34020e2c35b023e07141f78b9f1dea0684669435b9bce08546b642fd93d634f476682fb85be071c07c827780ea23820f7c9af1642355c6a98d4d1a8e06f423680f909160fbc83e8958838b2e2476f8cc1034303e416f8a18823f464c1129176823b07bc18b811d023e388468882151b01047e08f8c4f19360854634411f81222de408f8e7b1a7a08546d2411f85ae02ec0d081d9230245cc08f8283038e34720d0cceb166236dc0e380f911c1047e8c2917307de071c6a3411d812231e46fd8e0d1bb235b470080bb03b20fbc8c240b7816e1c8c38f85d50d7a17bc32186a50d3e0e54315835a816f0e6c1c982d505fa0bdc17d82f10d4a1a8c31886430c8e192432c85ef0d7a3e8c38e85d50a02146c2908781038a1c9c39a86b10e76068405b811d023e379c63c8df11bf638346ec8e071c160c841a4826308d2157c1d485870916412c15e411f86e2047c7188e3b1cae392c54982771ca90dc665a8cd3199232ac6688a4904ef11a41d480f51355047e13181c7023e09dc7468e6f1d3a3a5473d848b07524bf213bc2831fbe4b9c9798277095e03b407888811721047e5578ab7153e2b1c14183a925cd04760dd8a931502292454f81c705063f7205bc371016e047408f83d30dbe3ffc86043d3837628ec5458a8f038e122c7f7411f864e16443d583d304c6185c1f08e1b1c2a385c5418469075203d408f43e18f560d3c5e28fae87a71eac1e38795126624d435a825b07a60f761ee855f0aca33121eeccb30aba32ba1e9c7ab11be016c2348cad1eaa31621e3c34f06aa31ea08ec5910f560edc3ca8933078e047463b8c6f0abe11a446f43c7837616fc2e38a7114ee29ec1d48384823b098c2c883b70f2a24d43d586b5064229cc020811c876f0d3c1aa8dce823b16443d58795125e24d406286b5027e0c8408c8dce816f1eac05b8263023a38246fb8a7d1bc6162c2af846903760d3c19082bc816f1eac6418cb1142e291c665835508d206ec05b411d864e098c0e383b71c323934546834f0b1606ec08e43b78f560d541db8e8f1cea2a6c2c5855f08d206ec15e43b785060e5e77d92e686e31eac1b88e271bde3acc5538e65194606ec07a8263038e09da1b8c7ab0b220dc46e88ddb18da29d41aa832104c606ec3df437186e2323463e8ca1072e32921b8c32704c6071c1db83711c4a0e0455243b79c522aa41c0c1bb0c2d0dc62c8848b26563fbc36f8e13069e04720d0c3d303422de41b883811e66286c0dc83b714b6312c6a78d1b008225b21dbc7ab0b220edc23483c711ae296462480c5008205021e9cd111a02355c6a98d3d1a4234c46a6828309160ea49bc41a183420e066828d2719e234a468983971a5506863d581a114b635246258d371a9e33e40dd80410aca11a42c5905712f506863d58591076e11a40d080ed07020f1e23487ab075215941c28a4f1a1e06ec08f43858b221eac1aa86df20ca3dfa0d0c1a100e20e121dbcd351a72341c68a8cf3072f122c36f828327190e162c887ab08d20df41c0cd0b14b2352c1aa86df0376157c7bf437d88d23e143eb856515e10dc65888b17162a043c5908b7916362c641aa84691f0a1eac2c886df1efd0d6e3c087830d7a0e7a1a5c57f0c8a1e0a1a1c7411f390aae17b86c705550c8e1ad879286073ccc18143138d52189c3a3413984ca04e2187c62d0c0e0f3c2bc840086071b4477f833685f317ac36841738a1e05ca179c6ad0bde182c1f44167837206dc0b342ed81ca134c2478e8485d3000c00082b51cd90b9e18380a485bb0ed41db8714859b000c00083090cfd0b2615f88f8858f005c00685f521d9003e007801700260034864400f801e) (ReplayFast.packedGroup 6 0x88c3d5859106f9016e7c2805d016e02ac0fd805b06d102ae9ef924309524f3a02dc0ab00b6085462540b7a28e43bc257915c8157016c10a811f188600f44c0405b991a28f401e8986809f25fc2fb829e800b02dc00286ad009e0e541cd805b0e4a175411d878480b7001405b876b0ac21a7a027c005016e15843514005816e1b5c11e804f0bda1a9c35786e70dca1ba41e180bb0c62191c32480bf0d4619640678389063a0e4c19c83450ef61c942e685010a421494087813b01aa001402d80ab01f203d450740ab815604741418e65026a39d208ece37026a389a055d229245a1294913405b9f0a047407c805b015604d61d49227246a48bc149902c815715a40558d31155e38c403d815104a502ae2b4859101563414709807b069e135c0c140ab8ad2052c496892f28d203140c1817f00f6294a02dc0f90156016c55081351c4502ae55b8e3b1cf60b84129811906920a0c182880080b715a407c87ab0b22016c6838a871c2a0b841a785d328da3dfc0a389cd125a118c5f494691c6602ac0c180711f21016e3d5856901f2052c30b892d125e24cca3480c500b605fc5588a55152a3d542ab825b0f9e368a08ec13d023a2dfc5058b4901ea04d209ecb75168e2d540aa8a08823b159423483a9023a284c5a98b6701ea0a0c913411d8f5616447bf834f06aa2d12002cf85068a0ce418e8005027a04740c08dfb150237646f8807b02fe2d8c3eb413d9bee2cfc53e8def0aca01ec07987d728e2060a06ac10f0cb204f406a8e02827b196409e8b4b17162e445068b5b02ab0b5c0a5835502320a0c497886b058504f632c813d034203c40b88154834306e45528ac715662a6423487ab0b2215b41a78f7e82e3196407881711d9a04d471a417181e20b842b6807b0306201440c8031018a084415182530e12009408881b317d904f66a48ec915823acc7238e890ada01ec17080f10506201491583db244d04ee1a2810f027a04ec6a48e0319862e2c56081c702e104ee1a28339035204ec6588c83160a324c65180f9034106a61a2831d000a37dc63a8dd7167e29f40d48dee827b0d140878339063a04f400280d51f0a06ac08ecb4316722cdc3d58591076e04720d5c1811bf631e45408dd91be206a603d82d9008204920c0c5690f5616441db946d125a24bca3480c5030203cc0bf818300f6374a0c0ca7714ea01ec1be417f81e6094a06aca7b1bea2cf46ea8e071bda06ec2b683550f56164406a413d821e04f40bf8b4b17222c0c5068b5b02960d543d581bb12522c641318fae82ff3e1409d8aff16162bf42b287ab0b220f1c06a413d821e04f40bf80f912fe15a409d81a903020b5c1708a3a835332d464d8c8b1956068614183a9244d06060dc87ab0b220f1ca36892d126a51a435a822b030505fe0bf8caf19922914650856d00f61eac2c880f11ed505fe0dc8263038e05c45638617151505c607892130be6485209ec1b9021e05c4799811f02aa04ee4bf829f03f207fc749801f10f1047e5278a5f14aa296452987ab0b220d5408ec56501ab11a47bf40cf817e1a8c32c80bb0c92191c1e1823d0dae1e04137855b0baa15ec2c18f250e4a043c1c582d5019e04740b880d513fe293452d8a5914ba3ccc09e40d58376047c6a98b1b19f235246a78d0d0f560d541948f330a1e162ca368f7f02ea24b4497893508c2269ca3480c50d6a05fc405825d01a9047e284813b1a022c3c676814b1e66047a09dc10f02762c6458e8337027b122c09e413b8a120ca4799813d0276055668581351a9904ee09d848b1a1d04ee284811904a604ec4008929062a052c6ab81551a4105c661e8c4f187e312c57b8a3518923b1c28181358296047e5fd8252823b02ec323864904de1e042ad85d50af6160c06782d50716043c2e586d7023a04d463c8af918ea31ac6398e5f14721eac196807b0b22140c08c811e826b04d45838b05160627f424580f5027b484491f8293245104d619386590c6201ec09a80f90306205440c881b1252031445287d7027a28ec5238a4902970d543cb413d8a1e04f40888baf0366009c1f18ca304a631f209ac1b9198a32046618cc9148a162c1aa81190a121eac07881711efd047605d86470c9209bc3c0855b0af6160c06782d5021e19643188263023a1eac09a8327038e052c0dc807b046221440a287491096060c1aa80f901e22a2a0a5c1c7064e098c32c897f169628341c08b8a826b1b5c09a8b41167e2cf45018b330b16140c2458355023251b40d484de826b1eac16a838b0dae06e4196807b026a06040c18315076e052c35a80f3126a38142c5946c829729fc0aa8a72826b1eac16a838b0e920e1c0a583b6823b043c08e8e0d1c0e382c5a18a811bb2140c2458587065a01ec07981191f16047e0b881aa823b098c0e3811d173e2e445cb8a13091603d4908411d864e01ec11888510e92060c07c80f1158d033e08780cf1da232d45bf8dfb1a7a3b4c76681c7023d033e16a8659023a100c067411d821e33cc58b8d351a7231147638d371a0e06e4194848b0c2e48440fe923a819f043c067811d026a2ce45bd8a0b16920c9c1c0413583720cb409a8df71ba637d453b87910a0603cc0628252826b0cb40dc87ab038e04d471b8ec91d9e0d5407c8c0d12c104d60dc86171c7238d408fc0f90916484208eccb118de31fc57f83270372))) (q (q (ReplayFast.packedGroup 6 0x33c6248cc31902332462e898f18e614143d581bd05ae0c9c15e861707ba19842ce8cb6819f0ea407d813d019d049e0938164827b1eac804904320a6416c6278c69132e09241ec80791eca3cb43328f46824f0d541a88c6881f706dc0de905912d6260c4cb86610b562632067c56508d2161402a80ed073a00740a640cd8b0a3274657898b18de316465a8c7f1962311428581bd08e20b5c19383510f560af430b83dd0cc2167465640b18b0a1acc1ca8259019e033416c80fb027a1eac1aa81511a4633cc4d18d37024e339428581bd03b2052c0b8855d1a7216842ce80b1068234cc1dd91c882e3237c15e886d051e0b020a8c3550f5616142b28151134234a467181bd08da140c7bf88df0cc221b4692812d0b56046c5e341518aca0b6428584690752054402a88df01de0af4076817b10da01c41ce818f022204b45864151837a401c0ec8998827711a428585650276015209ec2d91aa633ac6988d3d135e3404281835103b211a41d48565037a052c8048c0702770a6c15e40fb8b0a04ec07d8eab1b4a04f46fd40fb85b205441d48171038e35b44e4835103b2402407d4171875211a40a58fe51fc207640778079137505462b282d913ce37c475f8d9f037a11b419381c70a060d440ec8fdb057904ee16c85850f560d5409d81510aca05c44da89bf13c6076419381c70a064b4c7ec82bd109610345e041718aca0b642858469075205544d881d90296401c077822d0579055619381c713ed05464ee89c1136e04f60e381d9029504ee1aa87ab05b2161407d813b007e04f46b181d902960884238850b037a16141c382bd079615740958df90b422f7a09ec03f037a0b6419381c70f221fac30d8204827737a46ca81c703b225c207dc1bd0aca11b403c80ef01f6140c6f78327179903ee03c846d037a236446f87d3114a097c06484131ac2024c04c83ed04ae37aa077c5650a1603ba066c0cd137a37646768dd31bae37440de87ab0aca11a403c850301df236445287d6819b0b7c09d8d0d1a0e3414688899d19be140c2b28469007e1eac0de83590bc223647bf8055057a1fac3e980ef01f60a6c10080cd1f0e032a09dc2df064e071c09e87ab027635cc6b889b30aca11a41d4850b037a0af4981878f261104f64ea8e311c7611c401f80790fae3c5c066413b8f560d6409d89cb139a142c2b28469075227da09dc3590f5606f4388884b12520514a368231048601e40a58e22819f033c7258d0b1c6a35dc4e78dd50f560c9c0e3807906b206f416f8bc8819f033c09d8cf71ace07640e4814a8277033c16c8585027a35246a68d3519d2269428287ab06aa11a40ec81bd007e052c09d8151051e0c7c1608d1910da0f2c46f8b8d0abe00745e58f3d1a9505461aa87ab0b0a0af430b855f0cc2352c2ce8d3e827b0c9c0e3814b03b236dc09e89b882974b4c96d83d525a904f61aa87ab05b206f401f879110961fac0a282010462076403c8da0819f0b646938eb91d5227846f683270f560d5403c81bd179902be02e80af019e04540a5813b027a2a920a5cd0b1c4a37540a3c1c7110504f609d8eb91d66065c6cc413b91062b9c89681d919d2071c6b340cf819e04ec09e803b028e220c573912d228607641d48ce5038e358a0a3c03b0a1e051c6b08ce31b3e03d419387ab06aa05d20a3c1d9224e180c886413d85ca06ec09e89a1136a26fc4f389e3064e0d4408c879110d604b209ec04111062b9c896914303b20ea44db413b827626744de89cb038e0104441413b8a1e00ec09d8dd11a0a35c471880f5064e0d643d581748277220c57391430752374c0e38d06819f033c5318a71150e250c5278a8d150a2a4c1ac82df0aca11a40de83270a060dea067c0cf127a250449f8945128e071c0ec83a925a5033e16c81bd019e29d45338aa7155e294c55083510a061eac1938565026b11b415e40cf807e220c573912d228607641d48a68815f017406780af146a292451d8a39148e290451f893b064e1eac1aa82d70a06159423481bd057902be28780d5015e30fc63f8c6b18fa047e03c85d081ab143c0dd89851316265c4c480f50aca11a41d487ab180d02be16d850f0376035423880af023233446258a1718ea1eac1aa811d864e0af206ac2db0a1e06ec6218c6d193a32ac193856508da1eac7bc40af88e200f405788831002201c06288690fa6033406a8c4f00f232d206ac2db0a1e06ec3d583550f221784161828f18dd033e6248cc3190233245228ca1131e31cc08c81bb05b602bc19380c50f21013e302869f0d4609fc140827507361bcc305860d0de21bac36b876b07861c9428085210a4a013c06785cd071a0402067c05d0e4e17ac09980cf023a126c06a411d976e2ebc664898f0b320c8c5f78fb081ab04cc08a80d503b22a2c7238e25139e2fb41728bd72a1204aa08ac115040e278208ac03f00762a9206ad0f5224e44bc896912b145644a2067c05d1b3231745368d7717a626e401f811521f643f41ea90f8817733240ec8e4a809f18143518977009d02de0708b6e81570e34188405b9b5a4c12027c6050d3e191c351839b0ed61c9429085250a020f0c13f828104ea09ec37986f10dd6013c34f876b07861a8c1cd87250a420e54155810a809f17ac3b5863107360e5430686050dae0abc24d8e93009e016c121897f1ac635a46b68cdd1ac2) (ReplayFast.packedGroup 6 0x16443d5812700760b942f4814102ea031419085e11bb637a4323869f084a0d0c336840480eb1acc03a8115011a1d7c53a408d85be01dc52989451412071c07c856904ed01de16f803b01ea279c4da89a10f560d6419381c7297901d63598075128a26fc06689a080eb043c03b808d1bda29d459b82e5065a01d4092408d838e43840468b6b01ea2822046c0f9088501de0878a5319e234c46718303162a1eac1ac832902e90156027838d07361c8c2e680b10e3e1acc28085d5027a04d47c9828100ba03ec13d8f2f007a04742f585e900aa00fc03b808d021e051c323869b0ed6024406a81650606439c876815107aa529c874416580f2071c03a9121223a448c3c48b7e828f043c2f5869f0c0e18240a88147060505468768ae321c102360278f9301f60474046411f85be2adc52a8a6906b2097a03bc03d009e3e4c07d811d027a0e6c79781350502017439185d50b9a140438f86b300aa17ac2f48077011a047a093c0ed1101047e087803f050209ec2f585e9023e035404886470d3e181c304888315ce456487682250605047e0388f6919e601d459c4077807e09ec140805d080e023404880d500f201dc58740d5a196435486781f907aa4334a5390d0811b042c4404055871a02c413d8281009209d41ca808d05ca010406a80cd1392270c4d889c50b220d6402a80ed01e622044ad40558f56050402a8801138224a406740d5934a266c4cc89a7135e03d44bd87ab0b220d64400892900aa268c067c6470d3e1e0c32c80ce80ab11a42b28054809b1eac1ac804c819b0b9419381c7017e3d2407680f11102258a05fc0f529d625ea046c28104ea09ec1ca8259071a25344a0894b127a24fc16f8327011a1964335869b12a21e0c2c883590e4e0532046c69f0f4e191c4a889470f5616441ac84690aca0af2024c1bd0376250449e8945038e3fc479483d903f63fa40168fd8807b04f409a804f023a03ec7c980bf019a0e6c1408f2f0e461c7c2ea85cd007a06f40dd893a807b1acc140827504f60e6c1ca8259071a05940468049080e11a408f803d0c621a6c3d380d5024e31e461e87ab0b2201e40774127824e054206ac93b01aa16444cb412780f2049a0a8c56508d2313c51a87ab0b2203d402a41278aca11a42e887d71492228c3d5859110fd047e6258a4718ea047c4c8404984b20e5413d8275050202340b28049148e32c463a89910c8e19d42e84049850209d413d839b072a09641c68165007a191c34d8c6f18b22904622898b0f4e0b8407a832708e2174465a85d3015e01c457f885f07b900f634f87830cb219ac33686070c121c9c0bd803d18a231c463c8049130900f6393815102f605940938c4f187626041ac803d0f2a2fec4bd415182f6290c5248a3712760126231809906b201244558794824f0c9c02e816505c2049c6608997077600f42e8914f045e444a093c17b0e4e05341658126829b1eac3df408d82ca291462e8c731892330c1708327011a32bc323869f0f061964335866d0e4e33240bd87ab1d0102364c7803d08e231cc1708c4900f2542c04680ed11022c0a066c04f1f26047409a813d017e059407d86a50d463ff432386490cb219ac3378607029a17542e6851b02a203346578cc9148a31746398cb71892330c23487ab06b2164412d82e107760c9c35a80af126a22bc1ee8795087e1c9c1f68558819b3e4c08e815102ca03ec0668c6f18b229046568c45196a32c417080f504b6118c19387ab06b202bc30b804d0ad231fc0628aff05e21c241a28bb506ce0c6a066c4690aca05c40c08cd11896317c63a8cb90f560d642ca80cc8303159423481810776311c6608c5b18e20c9c12d82e1015d06061d4817fa72e17dc97c417b8b1e164466041718aca0ea42348a39148628d45248a37148e165412d83270f560d641dd88d7057a4be44608297053212d20a8c1bb148629145208a4707520eec820414d8c623e4c08e816501f61c8c38e8f1107260b543598775074e0534234817102a206dc0dd85bf142a28ec5228a490b4e0ea41c28a4682e31eac2de8cc918f229241d480f502e6410c1ec905282a311a42c2816502a2159402a80ef01da01c40c78e5f01ea03e44fe41518b0a049c6648c5d18e63124193825b02a20af20b2c50b0a2629120a8c56507ba32042cd8617142d05362c28127195e31bc62c8a41195a311463f8cb50a1606ec231825b064e185c3d582bd1962166c1ee413d809e149444b839b0d46181c1f1413584fe1a8c304897c817f013c07d8f93147e31b40dd82e1017e32743238e9f1f1a1a7c12c839504f6315c32c866b0cda310c6558c9f064e1eac1ac8711125215fc3c18595019f1c9c3ca40bf809e3e4c51f811d1942143c0dd80fb0aca02fc35286a31ffa1924335866f019d047636286c881f70bdc363871e819f310c64f8cab18ae31b451f859508c21eac1ac80cd84b60b8408e40bf871a09641cd827b04ea0a0413f8f2f0e46225c62b8c4319461734280852918da262451f82e1064e06f423680af195602c633587a6815f1eac1ac85910579013e36b86eb0de21814306860b0de61a8c34f8259073609ec13a828104fe18c4323804f047a02fc359871b0d8a1dd41f183a70b0a02bc05880cd024e033c6218c6d194232ac63e8ca313120b5c19385650f56140c0de8134819f049c066858508d2)) (q (ReplayFast.packedGroup 6 0xea42b28173053a483203dcd3d1a9a0ea407a9231243607e4906404d8a2606ec08e80fb1f2603b408781411002200c40380c520ea24a445188bf1126013469e8d471a9a0ea42b287d1096a0eec3598fa71aa501361ac804d063e01ec0468d151a2e11a42b280ce811b18c406a8d330fae01c40a4407b9a7e035468c40798c6201d407d811d00ee010428982e5037601ec0e383270296220c0ec8079011e013404680c501da0502047c11d01760bc438f877706360d7410a8e8c811b0c9c0dd87ab06b201340e180c5028a050411880f100e208545688b5b16960ce4178808e80f7010428982e50376047407d807b1bea381c6fe84690f560d642ca808d019a0af41968881167903362ad856d167a2ef410a8de0811b1eac0dd80ed02822004a7b8929070e1e5419087270632378203dc0410a260b940dd8631023a03ec7c980cd1002200c40380c520ea24a445188bf112601ec076810f011a0d64026832101a637cc6ee80d58b2a1e54393831881a711a42b287d7019e01c40a48dde811b37ec70083a90aca1f4425a83bb0d663e9c705407b81a637ec3eb807b0119034e026832d064202343eb8b390eb63772066c0410a260b940dd80fb10160504076808d019a220459d40cd8a26050407681bb01f6220406640af88c602ba066c46316722d0c057c7ab0b2a03ba046c07115a22cec5a18b3906b21eac2b284690b2a089c15e407581f6047403b80410a260b940dd8075011a35b46b38d631aca1eac23485650b2a235c07780c500e201ec0a08b23012303b4568408d8082144c17281bb023a071c193888300f236846db8da708d21eac2ca808d028203b40788b27068a160c0c7807104620514425834f177a3622046c7ab064e071c40194f7018a051412f88d704620d3c2b680711b12052459340799f26017419381c70126200c0a280cd046101d628981bb00e901de02085130376098c12e807599d233946738cdd19d6024c234856520ea033a019cf930066098c12e8a4a8067047407d8f93006629b45308a6f14d2292c535850b05be1eac23483a90aca16540aa807701de0d541a7807b14c6299450082f10bcd00ce08e80fb1f2600cc0468f2b00f2071c52a807514b101e653d807914ed0236058888307b60f5c986407988d20ea4058807700ea071c5408a790f561654077807100f2035c4a040758aca11a42858a4d14be295c16f87ab06b2165409d829d057900ce08e80fb1f2600cc5268a5514b2297c52b82df08d2142c1d485650f560d642ca807701de0af40388329063e27fc0a48a508067047407d8f93006629ec5408a7714f20ea43d584690b2a01d407780779fc2401c0fc904e80eb033402e40339f260b7c19381c7029607640468075158e2a2c55c87ab06b20bc401986b51e5e22bc03b8ac0811b07647c98ab715622a1c3d582f10066047c7978895156a01de120812880eb142c7c98469075215947f092f91fca01d45498abf05e20eec7978acc80eb0d6431b80af057a16142ca8abb1512289428d87c880ab04d402780fb00921a94324813d023a191c35186090cde19ac32c86311ffa00f47c98055006201dc16f808d00ea299c5298aa5155e2a8c5508327038e15942ca846101a63f64019809081a70d643d58f93009a0af43f5850104023c44048c1d915090236131825d19c501d60dd8f9301f60474018807705be01d47548d231d5636540498327018a013203ac1bb1f2603ec08e803100ee0b7c03a8093018a02346cb8eb11a4a0c9c026408d812641d42b2850f0376118404680cf1b3d023604988071076143c0dd82df011a033c69881c70122080435981d90e3e0bc471840cf8f5616542e4407580ba349c03a80cd80e202fe00d80d2811b06ec83a808d01263ae469383590e79024e287897a811b1eac2e1897b1d7101de6f68a751ac237c46788deb1bd2143c0dd82e504ba0d643d584610b2a15942e482bd20ea0cb41908141166e376c076875a80ab18c402a8ded14ea35846f88deb1bd2143c0dd87ab08c216542b2887f0b92228c3fa8077137e0e84038808c80ef097401d8ed680ab18c402a8093017e098c03b40bf9a4e26846988ce31a4a348c28780f50076026423085950aca022203bc327038e02c47bb81bb05be045401d80770a1e279c4da89df13ba12ac3d5835908c2165415e40b1a2224bfc0fd92d2812718c41d080710126098c03a40938376349c6988d251a46143c3d584610b2a159443f88a3011b0ecc20a407585be0c9c0e3823110a2213442788a710ce01d475c8eb11d5603d42308565054a17fc20a407583761eac3dd83591b3236546cb850f0aca11842ca88de80ab0b7c5338a53155e2a8c550825d06b20c9c0e387ab00aa25141d0882f00e2024c1188849028a183c425824b11e63fc202ac46104ba0b7c0de809900f23d0c12f4049807a04f409a804f023a03ec7c985eb071a09641ca839b04f609d41408f2f0e461c7c02e85d50b9a140435980490162015403a808d05be02fc5338a53155e0c9c0e3804d10ce049c15240bf817e01dc08a40bf819a024405f89a0819b0b7c75c8d991a4e3acc3d58359032e0c9c0e3825f1c4a0134a7b87eb027e1d7410040bf92f620040628929012234a46988ce30b221eac1ac85e1019e348a048c2df064e071c05f408d816237b453a8d611bde26fc6f88cf106b2) (q (ReplayFast.packedGroup 6 0x1aa4366871b024a045421087070d521dac36682f70066189c195864f0e36049408a820b06760c6c3ce874d010e0c4c2b9823506c22ecc12283470dae18c435987270b0a166c09380b9025200f40618077022235540188237010a0144064879312621f4ca79811d182a22a461a411d823635fc717812b13a50326730811b187101de2818077037215a4064811d1872373478a809d0f6211946ac411d8f561e4c4978933119220a446f84e1086211940d38c348193390c7768daf0f2621bc09640c38a06047448d8929104221a44638793018603240db811b034e031c270812d086236c2064c7ad15ea30dc0998c1c81871eb47228b530266396a01ec33b05ee0c6c1a386b30186044401e811d123624a441087931dce30ac6df809d034d00f66de8c291e0e00f477240c386761acc1ce8d5501da08dc038808500a203244f88dbd1d7a3c0c729826d0185032608e85b312462e04594896515d62db43e9809d04ba11c4064412986760bdc18d83470d6604d40948c1f1de23bbc7238b8b036e1eb4029826b05b20cc44734135826a0b6409c8793172236dc77e8ef9066204b443581b912d104e6496892f29b621ac0968b27085236d209ace4b17da35dc01e8e3c82530cec17b831b068e1acc088839d01da08dc038808502522d2c2d98e488253046c16c897915d23094611826d11a902e605c8cc319022edc08d8128817304d43c9892d1266536c414811d199e32245df8365197e046c05c413599a2336c6608cd71616140c3d6813388ca0162094ccc9176e317401e8cb6824f1dac313864f0e0e1aa43b586cd05ee00cc04381092025049620b841b074e153c3cd831280f3054403c8b4c822b1aa43b586cd0c4e193c08a87530e9a1db42cf86ed1019047e28180c6823b159c3b040c78f5a159c06341158066043e1c6833481f7189c3a9874d0b3e15542ea85d70ae61c8c327879904f61a8a063c87f29b61d82025c36d0095030e16c81d9018d02ae3a687a10f3a1a8c2ee8722810715cc2cd83a6809b184c502811b023227ea019cf5d009a00cc313876b0ca211fc35486cd0e0e0bdc3918143071a2a5c3a64077970e2e9c5798b2f16a20d5406140338d521dac3668f5d009a0c4c38386270e9a00cc199848905ee0aa429485cd0ae6155420f819c809b3d74313876b0ca211fc35486cd0e0e01342b9859f074e1c6c08f85ee809b3d74313876b0ca211fc17b86a920160ccc1b1831b0d36013408a8bd88067189c35480330bdd01362e6804c80af17dc9e040338c4e1dac35486cd00661d4c3a686eb023d00ce354876b0d9a189c3288f5d08fe1c1c199803301f63e4a019c03309921aa424d870706661dac36686270ca23d7423f82f70c621c9c041838d06c60d840a18ffd06261c8c2b985cd0aaa107c42f835d099204cc02b807681072a5c3834077a4ba17dc94740578a02149402b811b0232289451089fb009e28c202bca0500ae164c08b8077150a2a2454887ab08c6016202bcbeb17ce2fc4027c58f08c61eb402c40339eba189c3b5865108fe1aa43838033072a0ccc351874d0cd617ba019c7070d521dac366803305ee0aa2019c6270ed61aa4366870705ee00cc280804f06260454391404f806616e42d885010e0e0a9c0768f5d0c4e1dac328847f0d521b3417b86310d661c9c2b983a70b3e16842cd804f1de2307c7798761123624a439186d70645013e23f85010ae60e9c2a7859b0b4208d42e085b905ee1aa435987270a16143c0278761124624943e98749084e01c420880571f5a020c52d8a291576253404b82650191015e5b685ef0a66225a027c2f71d7a3544565889705e63eb402b8031172a04e44f840338e0e0a9c0878707054e03b47ae86270ed6194423f86a90d9a0bdc31886b30e4e04742b983a70a52146c38d849b0bde047c3a685550156107c32c86090d3619bc42f803306360d1c1b0804f024a15a42b38b94824b0494259404f9b66013c7788c1f1de6330c5608d4904ba0cbc2cc82e50299049645e88c3125224943b08c2902ee3c1a055c0ab0d45047e313876b0ca20e3c3358654823b1c1c15386270ed6194435486cd05ee0c4c805836306361a6c3d381158dd617ba087cf5d0c4e1dac328847f0d521b342e6810f009a0c4a087c5cd1eba189c3b5865108fe1aa4366870705ee167c3a6872301f702ac0a140f98162450c0fc912681eb182c27883ce81e303a429c8c0481df066c24d40d790aa3b5206ac0e50bbd034e0f282471a8a20fa067c6af093d03361eb84331dd5031693785f524d502ee4848e3f25a501262e7862d009102be120945f1909024e04980e701c64942049d27501c24ad2048c2b703bd023e0338218811b1abc171407b899e512203cc1f703fe487a03bca93023628ca03ac1ff053d01568fe85f52401013e0db81bb144d01363cd879f0e460e6c3514049889e1a0a01ec357018500ce13f820a800b001402780fb023a04d409e803d00921a943518ffd0c62191c32486590cd619bc303860900aa00cc0dd82e50a26010403a8079009a33cc6808cf719ea11a42b280af019e01c483a880b02820244587404d81f6047403b80410a260b940dd804d00f61eac1ac808d1a6a34fc2348595011e0af4194831f16321d6c68c408f8ada220458c408d8f5606ec04994f7070e0ca418f808d162e1d6c68a408d81ea) (ReplayFast.packedGroup 6 0x1845f1400f82320154226810b0d2a00ac07d860717ee15242a7862d080206dc1d3864b0a56065c010802703723cdc09e80d1001e469c86d91df22c2061c7208490801f003c0de91031b962f848b741bd80ca0b1406a8561231d06e608c8055032611345fb862d080214ac0108027024e45149da91db257a00240dc4119837a0154226810b0d2a00ac07d81930c0e2fdc2a4854f0c5a10040db83a70c9614ac01381ad004200b4919921b21ce466c9028f3700ca0644068800f22d248c410487cb016a07ec9f688bb1272077c08c8492837b042c0c98027038a06f48ce41c58216064c0ec81c5240d0766010810b058e01540c9844d17ee18b4200852b00ca03540e281272491071608581bd827a325202ac10b00560154226810b0d2a00ac07d819317ee14ac01381c5037a468a0e2c44d02161a5401580fb03262fdc29581c5249e06f62fa81bc838b11340858695005603ec0c98bf70a5601940de81c3894e0cf442041bd805649fc0de813d117612449414047a3d60afc02340fd8012037c24688b111761fdc07e8374837b0084015924d21f20dfc6c641bb805a303a0c9c631089a2fdc2a7802b0d2a18b420081b70c0e064a0dcc06501a906de30385dd08fe11f429a84fd079d03ee06f80fb01ca47e20d9c1b30022001c88841b3a2ea002c867410b889a042c79b844d0c0e042c5fb86b9032718b40c98682835f019c03591a68357019c03591a88353019c03591a4834f00640069116834307dc058410b8c0e11340858021005606340cb8bf70a9206720c6c2f50c99042e2268607031a0e4c0cb810b0c9600ac010948c833711343168400832f181c2268f010c5a065a0c6c44d0c0e18b40c68f01032f00ac34a8bf708021b2c2a784c1025213f409e8126831b1134316810b021a192c222818d10be16041fe41938e8617ba0c7c191048223e20c5c5f32505060e034944e83030adc183803e82f710f46e181e482ef0adc18482d082eb0644164417384922cb4a3e814a8273038409c40d1890203420b8c41f1f55059e0338241283a1ef20b2c439048e02920aac5fb24c1054698385fb2675053618680d2829701941c84149848e108a0a3c00b21f10516008916081730ad405c4143a7ee07920a0c06f15c903be077810c827f15141d3413d8c0e1aa41cf413b80c626b209cc0650af904d6073872a8267038c5cc412d81c23b8a095c06716c104a6226830e824f18140d7412580d223c2090c0e117f1047e07287b2823b03a4348411781d218e205fc0e7017d04560368166821f01b45ed410181c62caa076c0eb050d021e076808681f703a415940f38d62062a065c0671b55032628f8578818f039c47a40c380de363a05fc307050902e615c935e80834fe402083be815701ac600409d8a360e9a020d3ed06d6048402081de8133168c2d2868c8113039c18385c4810f005400b8adc810b145c0c9408188f21a3203ac60323b9017612191b080b335e497f40538bee49ca028c07510f1013e2959412809701ac0758fd30fb500fe0338b5c807730b443e40338d52189c019803b04f600fc7fe85ee807f00cc01d870706761aa43b586cd05ee09ec18d805106c60c4c313804f00961f643028723173a175401f40518c4e1dac35480aa809f0db41af874c807f173401f404b806600ec383833b0d521dac36682f704f60c6c31385ef0d46175c2e785dd0e461e743788313007f0cec24d82371e6e155201ec5a517a900ee3b586270c9e1c1c019833b0d521b3417b86310d661c9c01e87231f262e7436985dd0b9a1404028804b010a020420f8f6d010e027401d94b1009e19644b987a68077021c0f8805d007600fc0dd804100b2014c05f80990b1e118c063808913e502665c280b91dd102260dd858f018e2e846e3856901e6026404440bf97263c0c05cc80b124e10a2029c9ef171e3bdc7778edd08e21eb4029405980820b9431088a922aa441c89b914311ee058ca7b813e807f07c402e80c308e200fc5068ac3158a2b0455c87b100a7163c02c403f88e206f401f8acf1592014c55e403f807e11c413481bd0f621884454915b22aa441c8a188f709460f2c43a88df01960f7c298843b288900ee043803b01862a945568aa715562a8c0de80c8813b09e405f876481031c1c354876b0d9a0bdc01985dd0baa02e42138363046500ee0dd808701f600ec1b78100807700ec75a89e11d663ab475b8d9918161ec42b78080807715a4079803b13ca3aec7608eaf1b3630443d6808186ae045c750403b8f6200ec4da89df12ea11941ab809d13c606ec2c781170fa900ee13582e500761fe4239808081f7257c5b88b6916da2dcc5b580c988e6014e2c7811e809f043c02789891952328c6538c9f0ade0322027c04f01f611c43d6805300b2248ca79820f199a163c65e404f932226340278994821f2c0457e895516062c14584858f08c606f406340fb998e333c65f8cd50ad203262c782388187253449b8949128a013c4a740858ed600f438386a90d9a2e74313864f010a1d4c1fb80b98e0e00cc354876b0d9a0bdc24d80fa810b0144354876b0d9a1c1c17b803d0e4617341b187a70cf60e7a03bc0e705a501463b586270d521d34366870705ee00f43918b9d0c9e00cc08786a9062617342ea870700660cec11b841f0936155201ec76b0c4e193c38380330676))))) (q (q (q (ReplayFast.packedGroup 6 0x2d60fb8da91e4100f60798f6d0d621544317825509d600f202bc0b51776015c01381d903b717dc8f541d997ca18bc2f786a90bee4f4c9c593d1056e398c073942f193102d63178ba9177602d4007860127ad02d63178ba90c024f0a01ec03d0af61d4c05a874a81b7038406d412584920492027c4ad009e01ca056c2b7015907161218132837300640dc404f8992013a0e1c5371b1d067e301819e837b35ec7278d8e8377151c72841b98016440a0dbd3ed27f21e6431581df03ba0ac411f84f90daa1a32024c4f10d5e09543b4849b1e0a008402441b381d6133c37088b31ee106ae0e68bb083473574418419b990e066a0d0c6032561067e2fb92ba833b314c94f419ba57617dc94f4197894200ca0c9c43d049209f20c7cc31256d06369f5843311f9061e25b8108821b18143cc84530a42043204ec59b013905e6301937e82df037414882ea82d714ac184845682a7074c0ea82cc827f180c9ba413b8c064dda09bc6af093a1d44067412987b240ac59240b18c1202c2093c2470b8904660d585c4822701bc10e410d8e0a2c7c386410b868a3eea084c6af03b6152c24e40ff848e090c8e540498b9e012207ec191056a031a07dc62d0802100c223807c81f317ac17c86cd067e1e0a01ece67007a38b205ac0070169036e15f818e81ab0c340f6949302d502d6278803c81631aac1cf40ad80d2090415d8d6f05a207ac1908835069a5054a278c09073216342af81a30f52208c0758260801f00ac00740a98bfe07a204cc5f52345020e00c800d21e501e62fb9142808f03e405881a103fe4d5a007c44d001e3fac5d68f37000e1224023405181d201ac2e2400f889a3fac0288027000e003c29584c900f2008403384c90a5606cc7b9901d1c1d01e68b080630042363486d80e52975017e2fb9256808704340c68108801f321c2268607001e18b400380510992010c02f804d8a76013202fc0130bea465a028c0070912003c22686070c5a0f3c01083ff1fd610042b980490aad0136074830d0206221445a878727ee3c6c3464043800e003c01386030bea497c99b91bd061a084a003c0070086361a024c5cd0b365032021c00f089a181c31680270056020c02480990a9615140d6802d0802010c01085dd09c6192c02f81db0936149416780971e6e0674784804d0d5602a40cf8f370c5a1a6c32380ad07120e2c07f82110e322ebc03c805102de45ec2f99178815b1e8c126868c815300ac16780210c0e02b434681130d36191c1268389071602a2056c0ad0f461a1c1c4838b071a191c054c0ff04221c645d7887900f202a443d4099889a18b41fe8083093213ac27180c91f4a360a024c0830056010c271849b0d563c62021c44d1fd6152c3168401001e181c03e880908fe03d40cf4007800e010c0248083889a181c7808feb0a9612540944049801e1134303862d0092173c04180f501aa1002041c44d0c5a11f420040498056020c024927c81071134015862d249a003c943802709320ff47d284eb09c63d4418c80d101924a0c1d3927f0eb216042bf8c0316ca054c74d407d8a9604fa02fc44d0c0e18b41e784e31fd6020c20040498056152c2a283a709c6126c355818a8087001c015927a800f1134303802700923cdc06d91d723164e9c021802d079e4d5401083d12282001c05a81fb07060ad49bc40438092036c0cd844d1e6e462c303862d0086032404c823f2572038409d92fc8087009c02480db0336475c2268f372316017c9d3840709ce00b49d4935500420afc8a088ff000e02d40fd88350fbe1f8c021807d026e05b4042922e8193106c06440db81b618b42268f370222003c3038027005a00847f584010a9615140d6841703b60e9c271864b079e126c0ce8525059e1aac07e868d02261a6c323824d07120e2c07d40fd82220b3c05687a30d0e0e241c5838d0c8e03ee07f82110e322ebc02880b081b71134303862d1e023fac20086cb0a96032620b83a680930124226862d0802003c22686070c5a036c1e7847d1fd6152c06481db012f025c34140db801e1134303862d09e213ac2718feb0106035623f819e81a3237404dc30d06124aca024c44d00923faa04bc0ad0f461a1c1c68e9e80ab0c2407183f88093066c2b98047801e181c2ab859f0091003e226862d004e042c016802b00421a545fb84010a56064c007804724f6025c91e91570012015204bcf37231648bc95c82c523ad011e00781930d2a00ac0239291027a3082023c00f032611345fb852b0d2a00840858027008e4374882915721d60b1479b90d2808f008408582c7001e064c303844d17ee15242a7802b0d2a18b420081b7074e192c2958027035a065c01680551e6e04f40688c9517ca04dc0dd8097008e47ba04bc097095e465416292ca80ab049c96491ed27aa48f49b580db00ca064415f813702f1003e0c98607089a2fdc2a4854f00561a543168401036e0e9c325852b004e06b40cb8021005a042c07d80550232003c2538187024e026c86f91ad239e47dc09b84d301fa0bb204dc4a7058e026c09b81b92211026e5138ab90322026c06a92cc830f046400784a70042042c02a844d0d2a00ac07d860717ee15242a7862d080206dc1d3864b0a56009c0d681971e6e04f40688187012e04dc7c181b980ca070a04bca271572025c4a54187830e17d48d541878386) (ReplayFast.packedGroup 6 0x7e49448241026506760108208832f3d4c9bb415f80ca090405281b10b8a057c6c740f38d6206ea03bc1d303aa01da061c0f30186006402341198322245a079c0f30186002c01e8119032e45441208307022620fc9f683a322a9065e08c80f3018600640eb8e2b05d2007493d411981e6030c00c937881e7030c01e80f30231052e0a59485078102be0e981cf015d03ce0798197086a14e412082e6832f03cc0058019000644fc0b3c307007e0ad400e927881e700649bb84350a7203cca22938103ea22640a741198232030c2b081670032000c0c0821682cf006402541618bee454a08cc0c3003200f408c800b00324e54010913e82330804079c37311324fb40e78104818703cc0ed80f30232067401e80f302ce10d4061400589f2114c15881e1047e04c43468479000a11542ce82668233039c0f540a58482046485880a302ae05640524119907e22640b094528187090406181b102be0462079c0f3007a08142fb819703e103ce0ce823701e507d69be820b26f503ce0748065007a03cc10387bd03ea18140db81f90441082e0fc820a840f019448780b513a2454c00e928883df07bc9e540f38e4e04ec10380e900ca1ef4370908101e5081e30193a281e703a4471890110c220d403284cf040e14c4079423781d214e4465419d846e06740ed416182c2302211bc03d033a3644120808903d5065e3008117032e47ca0cec0ed033a01947e988350bfa019412083a301124e3a111c3070a99067601e81dd044617dc0ce86010c064eba111c0651fa6211441a824107464e1c59a867d279604f49e642218c064e72104c1ef277d08162fb91e883eb17dc9e541f38bee4efa0f4c5f7275d067601984a1022d059e2fb93c681e70adc731809120723a8c37181f307c100f634a803c808317ec99c403d807a010497e8041007a3612003cbbb0d62001c10281e901e500f601e819e82b71d9c21e82250486019c3b381b11eb2059c3de89d11d2e08841a988ed03ea42c481483250cad039607580e524a90106020815b033904ae111812a8363019c12087e682b701040cf412780ce049a020c62f007a056c0748209036208dc11e801b145e058c15a84d1222222dc02087ff10c622cc5764237804608da11ec02302b5072e22e932e83630824074803d00d604d4a278845166a072c0d8423b847617d46bc42399836495a11bc02725f2058c92c4231a4be17cc9324215a382084e2f991bc82b7085410480e7007a18bc118824504260c1c0ad8239046e1584981800d047909168da8163001a467c00e90d6847b498c00e911c847736e49804239a60e499c006801d224108c6073803d0c5e01ac183815b20363f4c45b884510c2132459a828b0562514c1184237a7d210f441f93f927da23941de83b10cc64bfa11ad1b50026457a119d307002645f2118d1bf09f2470a117d3030bea4cc2116cec5260d089e6ce91b4842b082401e821525f200ac1169256842b082401e8163044e003410a9113005643ca113c03d0412039c11782290302089a117c209043b039c035821c845b003c5cd9302844f089c0078205268108ae007802b24c508a68db800f237d089e9898561261d0876183872c843317d410885ee842b008400e925884233dbc9864209807a0e5a0e5c5f503964cc20efc5ff2621072e2b0933483634c0c2b0930680c34bfc2f99304807b018401e8551033207fa076c603008d00f601e805680a717dc0d8404b8bee4dea01ec03d00a618bc076804a82b7384410440ed81d2056c15a84d10d6e50c443181df039603b2025c0530422007403c804b00a50846025801901b717dc93e408f80321fba029c03d00a6023c03580db0032002c00d913081b70ee408f8ad900362b6a03cc019001601e2029c08f0046014a047c061007a084410c80190c5e036c10e9431044e023c8ec86ff0ac24772047c7cd28620e94120814b0746023c2168f372755036e268821501b607e48ec421981d2406c10e4211842200640058218844f1f341d2806b23c2064412080a3011e10b479b93b4843b134431788b6843349c400e91308423180c02380e911c620d412083a326f5083e30185fd276906c6301937a80c30184301820e80c3084410c860300c2039c34a937880c3088c0308011289e21140d888c526f24df42a8824e843300f4317801100c203a43e582091fa6211430182170bee088c0d885612759085e2fb93b0842b0824a1882ac842713440c886fa8423180c0238603042601ac10891872316039c0c083070aa2463c01f80cf056a13d48b542118bee0844073937a8427180c074806b041e084612080110bee088c503937b108a085a107c5f72319011600c81f710ee0f5c022420b8c0a06da104c4cf116d081e2678ba2840b182c5f241ff8c0617dc2fe93aa808f17dc8ec403d83ba00f400c800b004201e201ec1dd001e00f40eb80210c06011c0ff82018bee4eb20ffc06b1fa620d447d41fd8c0618048ef41fb804207720f8c5fd23e107be0fc816683931d9c0e4816683db019405a403d807a015a0f5c5f72715015e2fb8603274d00f602b81dd0a5a07a43038f6d007a13ac27180c881e7154431784450cbe066420185cd01e507a62f5855103d218bc202900f079a112c24b41e989c6240a0eec6030bee4e5a0ecd39726ea4e64360927681e71e9c1c48363102d)) (q (ReplayFast.packedGroup 6 0x10b405980f52942022a06dc02b002e001c01680db029b472c02291b881b704cc003819b002e00b40a280db0992387c295827300ca0384a278835032206b40108251041a048407f8bab060e21ec89a4145a4b601149364121a6ce4e240b3931c81b7038409080db26d20ae49a64133800e005c0168021021a014c97d810f801a4452086d2d700324d4a06dc053263a4c8492d824902e9031600491fa80b304cc0cd4017818a005c0a2802100560164016825501b60434087852b048205340018173001a40649be4173a27244040c887e4818b005c010802b00b200b406d8173018a014c51741738362066c04c805302e607e6981800d223907ae14a92e083af48241499222835b3d440d68e1e83ab46cc00c91d0828b00840a24149887205220a2c059028a06c20a3c147145d057e16391310012489a024c2c7224e002490d401787da005c3058048811f023c734408795aa021c0eb9168802f00ac00b4145833600b404c8145018f031c00c800d221d05160a282ef260e002c8a44145803200341779120818f4b9c00591308133356c0af4017818e005c04c410fa3a2003486c4071a82a043a00bc059018e05140cd8071000600040ea91b5236647148e18017061614f476a886110ba204ca0a891502d2043c3988409042616ca0eac0c700b2006403b91d0828b08d400c8144836306c486b801921b506c6005800d2369053687b800d24e10436892800d2695031e02c80c7021a495400c92708123000c15b81cf03aa20cc048410d82b608e2063c10d00b2031c0d892f125ee053497a41b180324df49c09383029b10e40a6819a818f043402c815b018e4d0c21c81490335031e000819b03220c2c29e80c70f8a0ae421c9340833b00b4010815f8c7e4b4a0a8c02d02a104ce29e80d4821b0164099815f021a02bc973410d821a0154984410d80aa04349de415f8266016400c800d02be0084887415f8032181c0af86ab073e01540d8415f80aa309a063c1910616031a099c133005a016496981518042356a099c059003200340168132816302c411d413380424432063c53d018d026604c91a0824b039c926405983d60164029822703d6049402c805303360674978843902bd049606d805881b3036490540ab841e054202cc1a3024a01640fa84f100e600ac0f5806903f602ac0fc85f50266495a055c0690bee02aa0fdc0590c1607d4355839f039727d40ff81ca80b301640d1cf1d26f617dc973405980b20496076822680b307ac0928058831303748fd413381c60ad474b9302824b17dc2fa930902ee4c1a02cc1f503d60ee402c8607024a51cc0d18210824b01a43558603027e04cc279852b275a4ecc09293b082674a5c0db81aa80b301a40fa81eb005601640c493310266497a0c4c02b03d6180c0c493b082670924099418980d206ac07180dd25024a1c8fe8189024901660fa86ab073e01640fa86ab073e00ac03481eb0bfa4f6c0d580e302ee4a620d1d337087209240d18e6283f3497c99b8101266107d60f4805b80b617cc2ff92fe83d3180430181e8837708c430181ba817b02f44d441f183fa08520f7d27101c24aca02fc5f500bd07ae01681e083cf236c8e341e19d4e287a0edcea70bee4d5a0ecc30902c9001e244800683af006454e411581d204520e6c0e70fb502260358088819b003406641b781ce066a03cc07925a506d698481b18bf64cf20cbd30301a64c1a0c9c5fb25b9062e30193b880f318049ae406d80da03a403c41818bea4be20bcc05324ad044e37084fe80a717dc029800b0032058402240ab8c06044a029c03d0bee014c0cd80ab024502fe73580be82c3006c8a1415b80ee066a0acc5390335053e0fb800b1e7104fe79c81cd040504c62198243113d048e0738119a89e1f6a089d27d036248c2086c241056e074c0da41058bee0882079c6271eba39dc203868f11d5030e8058e591eb90116022819a817b18040bc40b58d1e40a2049c433029d01e63e588a1029d01160768045017a01e2022c093008a10d40af4045807a0114073813a8147180430193a08127011407380bd018600f405a81f7032e028c0ee802b01b6024a05ac0b501b628b205ac0b501ce44e40738ad7014502d60739134814701941248439020a20d40f39415014605641504045833a02f4061803d016a01943de93ed0fba1f2c44680f3008a06049bb40f380ca06040b040b5818603cc09f80db016903ce05e8aee816b019405a85f72721036e303845a817b030c029815b022606dc00c80bd003a036c21a80e70d6203cc0c882b502e63d3c264849b00e6046408693ad0d824eda08cd3b10d824eea079c43501e649f494281f90232132427684e5032609f41d39281047e020631587990c0a02040984119a4fa01cc0c540db886a046406d40bd8186014c08981b70032007407381d70322008415a81d9272e01cc05e84c90245075e01092768377180494141b782b6014c0738065018606040fd41ab8f7a4fb415b81ab0121044e0ad8053036e005400c8241060e044c41f93ed074648c208cc0e7023105ce21c8172836f067402941b18522080a0cec0e700ca088a0c0c4350379059e94580bd2795056e029803d02b60064073816682b7014c0738065007a1ef40ce815b03de00740c08605036206da0c0c0e700ca09040c0813325190676073819c8363) (q (ReplayFast.packedGroup 6 0x47c097801700ba1abc770405d8d2a047c00b80d70a5603ec0808ee11d4e183402e40fba1e6492c1eb806b01ce022480d8eeb0cc227e206bc49f093a13243a8862901ae038c2fd92a900d603ea06bd0f324960f5c03580e7123d005e3c480d70a56005c2f686ab0286101206bc0d70e66492c48c80e72035005e24f849d002e1d4208fc025023d005e3148016828710b40c281ba802f127c264801702a900de0498037003a3e0201bc01d006d04c697b8129a55e03d48e24075a36603748cc405d9b8a01d411d40378126364c0498029004600dc097805d221e4a748d992d107ae070436e405d83520174073929b21fe469409492a680bb011402e85c4806f00dc97b803d25a100de08f803d221a4a6c01b91b0823f4b9410e92ae81a7485c8cc843d01a5045e5a781b9253901d6355807481f70ee448f83d71105024e01a92fb01f6495c9738093022e007c9694117820200f49844093a5ce038c34a930902020c249698093000200948da8e7f087a03960bd861502361a22049d2e701c603940494103899205ea07dc01d2222008c01491b503f64b4a072c06b253d024e88892ff1f3e10f473c4035845e059c049803501f6040c0d180e500ce18f400d919e8207495c97392d309a20ad40808131261200f497d40fb803e00d2072c3af1e95036e21e8d7a8127007401a403980d606aa01ac03526064c9c0fc8093007102861d9811681274aac036c173022d00e601a9303264e00e49318103255500e601a931d006a44740fc932725e24aac98183d701d6406c4468e83268217fc99f86a7117601ac205830700524b7c01e93430a76061a01ac035086601bc01c809303363e04036911724ba0384066409380de4bf492b84d1282614e494f4039806a00e4014819b00de024c88b910f03d64432049c00d0866033403680e725d901fe219806f1dd60eac03f4039806a10cc97e91110336024c036889927f24fb41de803911f600a49694035828600d40509317222a04ec92d800d02ad02860509117034e497495283d701c206748dd802525b200f406d932c8143039407d800d145e06c405090fe81f706a40df80e901f6047c05083d721ad06fe87f924b02af0f5c08f410380d60eba072c02502060394887816321e50396081806b01ca00341014103a49618f494e4035a5f64bf492b929f09a200d4969803d0402040c9844035a5fa009401a414382864bec98b9115001a0f5c0ff80232371050e01181a9040a06fc88b91bb034e4a941eb843d048e0ef44b3819d110e055c0a141bf840a0824103910f21ae43fc183843d01ea07941d881be841303a4075929c840f00340d480290405081688891b5253e4b9c01bc247087a03d418381e5107e4fe4858803684071f049fb8203253a4b4401e86dd25ed080e3e093f71d4e00f41218b35255e04bc2e24201807a1b7498441ff887a019c77580eb25d503ee51790f3233e0f5c07d4035a22246d492b843d00ce00d20d6d10f2246443408090f281bf06b497680df241507f650e92fc83f704a497f417da5ce4c2402291b4829714ac067c4f5019d00d601a817c814310f4123814a806b10f41238035078252140504037877a00dc32b41eda64605dc99041eb860e14e45d241c5801207120f4c5db0335075e00492188373039c0dc41c5811217140dcc0dd240506b606e80eb242106ae031916c830f1b3c1e240fb887a019c77540c9819203ea081c911020501f631686b9026e061c03e410980fa12e4084419d887a0194775418183024c32094c43d049204a20c8c0910355063e3e38f5a83170ee42ff82190d5a2f720bcc2b715a505d6313930082e70ecc08e41679b0a4bf20a8c151000e361a0a8c007274e17dc97e414d82f249aa003c027000d01860f48060828b075c14881ea827701bc035818e82673a1c9ad40a99736066a03cc0a900f1017e02f927d0c06497a095cee1042e4c1a051cd7526c1005e3c4886480274c24009917e800f001c00b80a3001e027a051c017000e003c3e180a30d5616da090c60304010436761930881b70c3405b4007800e068a03ac6290bdd001e01680db000e01d4086934325be08ac1dc805504510436113810d024204ac099813b0056492a09dc0e7005600845178c188267092407182b521260c2c643412b833a022c015925282434b4c090802b24ad048612480e3056a424c185929e821b4b94086802b24d104365cd92ae80eb00b4003810d00ea062c301812100564a02090c05526b504360768603021a00b4095802b0042022c935924d024243e2095c12b005600840a3412b800600840a881b9049235f2086c02d000e180c086412181ce07b207ac0e701e904369b0810d00564a1a086cb9b258103fe071830900ce1c0207ac307024d036e0168007002e036c97591b925ae4c8c02a802b24b5036e00b813b01b6005c301802b24f1036e0168007002e036c30180e3274a4d4c60c91d481b7043400c939f02024e92045c0e3008b0c2409340078d2a005c003808b005a0112059cdc926a5011600b804500560512022c045263a4bac8bb92d700c60712022c14d008a4d349b3918501c604aa04fcd9325f5022e56f918900224bea003c133005a036c003819b002e00840158145029a0954295813902da1ac4278849b00ca03843e0947b289e20d40c8802b002e048407f8611013e) (ReplayFast.packedGroup 6 0x10603e8040809700240cd404380360b1a020c6ab0c5a093c2288fab02e21ae42a585450832025c25b849b013a03e2016c62d005900ee8a590f90202451a016c6b9016900ae071812480430ad4a19401f847e02041d340138126004a00bc083028d003e012801680130b740364005844e00240b3802d000a060400f800f00b600f4010802b0492010401d843900b218d403d4041807a019c03092eb25f603ac0c7818b0bf6189c98d402b807a019c978931d260607e412080eb0f8217143b3889b05fe087c0618040803f043400f8021018e01540158a2e80774bec010810e803f007c08680359832068a00fc00901d63c740fe400f80b6003c09e823a801f003c0338009003e4c8c120819b1f9603a45ff830d00a2211442188131172509c0b483c501ee1284907804b25d5007e007805b001200ec0cd8fcb01d20084021803504820354015801e8087019c0c187cb106a211445d8043295201947af92e680874bdc0da8f5b06024d2201dc00f001200ec0cd8fcb004200ac021403b80b600140cd811d00ce03a401d80a1009900ee30386d7060200ec0da404da60e063c9734043818e28bc183804c807714dc03487cb0816070c7b988bb114220442168437085e008401594a907e612842818565008605b40cd8139022a3e6401d407ba602003488d4005801200140b3406584820502002c02d00ca001403d92f5086a07a203dc0eb00d210d40ac807b1b1e4c1c1da83b109ed001603280a90006016c3cc80050a560c4c11d40058f3218143158069086a0fb41dc83f515f6226426493ed000902a60d18435021a0904617406580ca00f404f406580ca068c0f680a901d602ac0cc8f370a5610b403d822c8157019c055818f045902ae00981770465019604f80031e7e016a02ec62d0d5e51e2026c06501f900b600b89708013001c00b804d00064b5497c8003000e00240169315007a4c2c974805d03bd00b6003848901564c4c2ff931100e64ba427a8055005902ae003817725d1013600b823b011a0132054c0ab02ee06d2026c1a3045a25c4177819a808f001c97c402da4ba001c92c40178346011c00b8d9d002e011c8da4017802e00b402380030162016a014c4d907923b5200bc02d008e005c6c3804d0bea00a492f404d80ce0eba00bc047015200b498492fd002e4bec30c84d10052495a00bc02d008e02a498480030c5a182494f8017260e5164267842d009902a60168047000618240e58e9900b5012e183816902ba0a22023c0470032012c0ad80478c06011c05481a2816b042409b40ad80d6048a054c19f01ce238c0e640a5a89e3b6443081d080bb4c3c004805d095901663138439048e019c079821f0196041c41f840711ca02d478f402d805a060401681dc8023004402c4093803200448c8400980124c3a047c1f3261501fe03580e728a2231202cc06328a2016203ac1dd030101660318c96806f17dc30180632319002632c80370042016401b8009011e089c0a8806181e2066a004c037001201d403081a500b501d604f803d12e1018698c85f10be64c6c5fe931e8013000c00480070301002601b802101be016400492ed24164bdc0af91b3253a019429d87cb117615ac973400980b20184908911723764a9400480f480c3016406f806100ea14ec035808f00fe1f2c45d856b02f901fe07a919880eb469487f9203025e06a412381c480c300d40944059804e00de0018180806b075c891401f818a43ca00ec61b25fd005e0308f350475000e11780350006005c01b822700b2007477d805d1c3e13241da85d8803b00d40018017003a00dc113805900de10cc00f81bc80b3091c35892e700ba387c264817b1226063417f88870f0e1d5431d8174806f005c00e8003044e091c01b925500b24bda01bc43300de00dc1238075061205041f883ab107e4fe40f14075816e49a201bc24724ae4b9c98480370612039200ec0350006005c088801d00ea36740cd8efb00ba0c1c0818e1e80eb1c9c037843309124b9c8da824700ba387c264817b282638749f5818d069e0c1c2af88870f5223a202ec52b02ca0c1c0cd401d8006005c01a8029086602a400e811108660174067852b181222649fc887721ae448c0ec910e80bb0174063809903620034891817722410176037843300fe029402e804f03e2091c361819a80bb01d402e82470125029603791c525ee4d2497280a5015902a69739309236a0c240cb814b02c9024e88792f51abe21da02ec0dd0612034a00bc003006a008c00d806f004a01740498017145e031c05480988127053497380a925a50176037805d012603340d6409380ba01bc00fc01f009e227407181ba803f007c071818880bb495c973930902024b4a01bd25701c64b9a00fc0d924a9005e0cd8433002e039c0de4017a21e033408b804f0179000e0498d93006e024c01a80170d2a017400680030002007c21e8247183602dc097817b0c2a241c08d8689253902de95784bb25ed007e86b801f233e47140ea81012361017600686950036009451791230132011608081a2802f00dc0498035002e06a402281311eda132405b805d01b6247c1ea91bc816f495492580f5233d0116097804500ba049c6ce4045a4aa492c8cf80e70089017607080e32539005e01a80370126006c34a801724aa4bdc94e812f016e009496840178d2a)))) (q (q (ReplayFast.packedGroup 5 0x45c200ec06322fd005601e8013027e0432008c1b7002a25c430192b1060e004200ac051002e017c00e801b002a00140f386030d2a028c0db92b101a2019c483935b005a4d7c05c806501fd005600e801b03ce005c02f800501761a5405181b70612019c04580ff002a0bac034922100fa051200ec01700a2001c01780990d2a01e40208003015a068200bc01700a2005c02f82b50052002c3018007009606dc619808e8017014c15a80071e82002c89e801b036e001c060801c8053001c00b8757008d005e014805f03ea005c00180530c0617dc0908045276500a603c80b300de00ac02f81b70d56005c01480b300624d6c893801b03ce052495840318032000a015c05f036e016c0fa801700de00940158031001a0124027935a80571aac014c097026500960a78002803f001c04a40178336005c0d1806b000a039c1838077014900769a8803f23a5005e012801d00520c0430181930336007401486030d5600ac0218073095a13b4272801b002e027c048801f0ab100ae18085fb01024982014c01d0336180c09d8029013a494c96892e3032a015a014c13b0346039c014925b24ce00ac03d4029860e04ec003805926164c8404183b10051016615a830701ce0a2c015c00710b621849fc9415289e3d040218073095a132429583bf075a506200ec19b000e00ac02c813b25f24b9c96992fb24ae0c1c15a8071260e00a400e802080e30c1c18093010ac24c24145853d10c22174320807080b300ac0cd806b00b20274935934b04360654183822510c23b549ac808d26bd016603581a30322028402c806d250a023493f406d834601fc03582b500d9028600585f702c1023e003808e813f12f4728857701dd027600d8098812f10cc6c78d7b099214ac24f40938d5612dc368851b093500fe01f81a281230ba40d14083826a068a040c12d034501ee72e81a280db01b40e38f3880db01ac05f4051800e0142034c0152449013603b804c80cb074c3f44061801e076a015c02b03dd004696980112305016e082809e80b3089403f81a280af0c1c35d4015802a05ba02ac0270009012e97c8053273500ce02a8605025600cc30185f51b0e015c025931880af180c0028d870bea181c6dd803d049e068c0b59336806701540e58605025600cc02980570bee4ecc02c8105034603ac0bb8309012202948ec8171006d016602985f72766181c0bf86050256133c0bc81a28067181c02a817f0396181409581f525fe4bf4267805900b600cc25081130345016e97d860702fe181409592ff261206cc0d1405980aa001497e803d049e068c0b5930880ab18240f040518ffa4d42026c06b0231) (ReplayFast.packedGroup 3 0x8c002400780460006007805f00220004003800b0102007a003c007254202047a092f8800300040e54013800a093c00140018022005c02f8013002a000400e8603035d00760098015007a0ad40db801d027e006406882d123c5007609f86030136073c0104001802e004402f8013002a00f400d817100020094301803a8003004c00d8015007a06dc000801d0c0601b4960401d802600540db860301361ee40fb8020802b00140b880028027004c01c80370027004c00a8153027d00560db80050006093c2a580c903ea01743558093096e04ac146849b179e029c0858085010d004e01e81b70026005400e806300da)) (q (ReplayFast.packedGroup 2 0xcc0d18005007a004c31684511f5615cc2ab859f0d1a08fc044800d0046006c8794009834600140cd83070a7200240138075000f3f5c01192568003068c003800b0001001e0d180610bee001c0db8011002a4ecc8fa8019039100560db800701da02bc01a40118022014c00781e08023001400381a28017) (q (ReplayFast.packedGroup 1 0x66a001c003001e25c2001c00102ce001401381a30006002497d803d26120c240028075002614ac00340038012015403a819b0346058c02d80010006) (ReplayFast.packedGroup 0 0x600042fb8603274e068c00180eb009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33304 : (runProg 6 (evenMask 217) (s33304,get4 s33304 0) p33304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h77 h82 h85 h89 h98 h116
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have good : Claims4 f s33304 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,(R Z6398 u82 82),(R u1 Z4 1)⟩,⟨Z1010,Z4907,(R Z7182 u116 116),Z1010⟩,⟨(R (R Z1920 u69 69) u97 97),Z5265,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z5631,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z287,Z3619,(R Z6605 u116 116),Z287⟩,⟨(R u96 Z1247 96),Z4990,(R Z7358 u98 98),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z5356,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2833,Z5728,Z2833,Z2833⟩⟩,⟨⟨Z498,Z3856,(R (R Z6782 u77 77) u89 89),Z498⟩,⟨(R u21 Z1474 21),Z5080,(R (R Z7526 u82 82) u98 98),(R u21 Z1474 21)⟩,⟨Z2242,Z5442,Z2242,Z2242⟩,⟨Z3044,Z5856,Z3044,Z3044⟩⟩,⟨⟨Z695,Z4784,(R Z6960 u89 89),Z695⟩,⟨(R u32 Z1638 32),Z5166,(R (R Z7695 u89 89) u98 98),(R u32 Z1638 32)⟩,⟨(R u112 Z2389 112),Z5531,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3207,(R Z6180 u82 82),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3460,Z6444,(R u67 (R u65 Z118 65) 67)⟩,⟨(R u21 Z1100 21),Z4927,Z7223,(R u21 Z1100 21)⟩,⟨Z1966,Z5293,Z1966,Z1966⟩,⟨Z2647,Z5662,Z2647,Z2647⟩⟩,⟨⟨(R Z323 u3 3),Z3670,(R Z6656 u116 116),(R Z323 u3 3)⟩,⟨Z1328,Z5012,(R (R Z7402 u77 77) u82 82),Z1328⟩,⟨Z2136,Z5375,Z2136,Z2136⟩,⟨Z2890,Z5748,Z2890,Z2890⟩⟩,⟨⟨(R Z536 u3 3),Z3876,(R Z6804 u82 82),(R Z536 u3 3)⟩,⟨(R u32 Z1521 32),Z5101,(R Z7544 u82 82),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z5463,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3101,Z5951,Z3101,Z3101⟩⟩,⟨⟨Z746,Z4803,(R Z7058 u98 98),Z746⟩,⟨(R u96 Z1655 96),Z5188,(R Z7745 u98 98),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),Z5552,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3252,(R Z6270 u116 116),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z161,Z3521,(R Z6533 u98 98),Z161⟩,⟨(R u21 Z1160 21),Z4943,Z7277,(R u21 Z1160 21)⟩,⟨Z1999,Z5316,Z1999,Z1999⟩,⟨Z2754,Z5684,Z2754,Z2754⟩⟩,⟨⟨Z366,Z3710,Z6701,Z366⟩,⟨Z1382,Z5036,(R (R Z7452 u77 77) u98 98),Z1382⟩,⟨(R Z2183 u98 98),Z5396,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2979,Z5784,Z2979,Z2979⟩⟩,⟨⟨Z591,Z4738,(R Z6841 u98 98),Z591⟩,⟨(R u96 Z1559 96),Z5122,(R Z7562 u82 82),(R u96 Z1559 96)⟩,⟨Z2318,Z5482,Z2318,Z2318⟩,⟨Z3141,Z6036,Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4829,(R Z7092 u82 82),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5208,(R Z7776 u116 116),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z5577,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3321,(R Z6316 u77 77),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3560,(R Z6558 u98 98),(R u1 Z199 1)⟩,⟨(R u32 Z1210 32),Z4966,(R Z7315 u82 82),(R u32 Z1210 32)⟩,⟨(R u48 Z2032 48),Z5335,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2807,Z5707,Z2807,Z2807⟩⟩,⟨⟨(R u1 Z417 1),Z3763,(R Z6750 u82 82),(R u1 Z417 1)⟩,⟨(R u32 Z1425 32),Z5062,(R Z7498 u82 82),(R u32 Z1425 32)⟩,⟨Z2214,Z5420,Z2214,Z2214⟩,⟨(R (R Z3023 u51 51) u57 57),Z5824,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z637,Z4760,(R Z6891 u98 98),Z637⟩,⟨(R u96 Z1601 96),Z5144,(R Z7596 u98 98),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),Z5511,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3179,(R Z6129 u98 98),Z3179,Z3179⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4861,(R Z7135 u98 98),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1844,Z5241,(R Z7841 u116 116),Z1844⟩,⟨(R u112 Z2483 112),Z5601,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3372,(R (R Z6361 u82 82) u98 98),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3437,(R Z6411 u98 98),(R u1 Z37 1)⟩,⟨(R Z1036 u82 82),Z4911,(R Z7202 u82 82),(R Z1036 u82 82)⟩,⟨Z1930,Z5269,Z1930,Z1930⟩,⟨(R u113 Z2614 113),Z5638,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3647,Z6616,(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1279 u17 17) u57 57),Z4994,(R Z7371 u116 116),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2083,Z5361,Z2083,Z2083⟩,⟨Z2837,Z5732,Z2837,Z2837⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3861,(R Z6788 u77 77),(R (R Z507 u66 66) u73 73)⟩,⟨(R u21 Z1484 21),Z5086,(R (R Z7530 u82 82) u98 98),(R u21 Z1484 21)⟩,⟨(R u48 Z2249 48),Z5446,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3048,Z5864,Z3048,Z3048⟩⟩,⟨⟨(R Z719 u77 77),Z4789,(R Z6993 u98 98),(R Z719 u77 77)⟩,⟨(R u96 Z1643 96),Z5171,(R Z7708 u89 89),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),Z5535,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3222,Z6205,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3465,(R (R Z6496 u89 89) u98 98),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u21 Z1105 21),Z4931,(R Z7241 u89 89),(R u21 Z1105 21)⟩,⟨Z1974,Z5301,Z1974,Z1974⟩,⟨(R u113 Z2713 113),Z5667,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z334,Z3680,(R Z6668 u116 116),Z334⟩,⟨(R (R Z1354 u82 82) u89 89),Z5016,(R (R Z7406 u77 77) u82 82),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2146,Z5380,Z2146,Z2146⟩,⟨(R u113 Z2924 113),Z5754,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z545,Z3880,Z6809,Z545⟩,⟨(R u32 Z1531 32),Z5109,(R Z7549 u82 82),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),Z5467,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3108,(R Z5973 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z768,Z4808,(R Z7075 u77 77),Z768⟩,⟨Z1723,Z5193,(R Z7752 u98 98),Z1723⟩,⟨(R u112 Z2435 112),Z5560,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3264,Z6278,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3527,(R Z6541 u98 98),(R u67 Z172 67)⟩,⟨Z1167,Z4951,Z7285,Z1167⟩,⟨Z2007,Z5320,Z2007,Z2007⟩,⟨Z2775,Z5691,Z2775,Z2775⟩⟩,⟨⟨Z377,Z3719,Z6714,Z377⟩,⟨(R Z1407 u89 89),Z5043,(R Z7469 u77 77),(R Z1407 u89 89)⟩,⟨Z2189,Z5402,Z2189,Z2189⟩,⟨Z2988,Z5796,Z2988,Z2988⟩⟩,⟨⟨Z614,Z4743,(R Z6846 u98 98),Z614⟩,⟨(R u32 Z1573 32),Z5129,(R Z7566 u82 82),(R u32 Z1573 32)⟩,⟨Z2329,Z5488,Z2329,Z2329⟩,⟨Z3151,(R Z6064 u98 98),Z3151,Z3151⟩⟩,⟨⟨(R u50 Z896 50),Z4837,Z7098,(R u50 Z896 50)⟩,⟨Z1799,Z5214,(R Z7803 u116 116),Z1799⟩,⟨(R u48 Z2471 48),Z5583,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3326,(R (R Z6326 u77 77) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3572,(R Z6566 u98 98),(R u1 Z207 1)⟩,⟨(R u32 Z1218 32),Z4970,(R Z7319 u82 82),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),Z5339,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2816,Z5713,Z2816,Z2816⟩⟩,⟨⟨(R u1 Z424 1),Z3823,Z6755,(R u1 Z424 1)⟩,⟨(R u32 Z1432 32),Z5066,(R (R Z7513 u82 82) u89 89),(R u32 Z1432 32)⟩,⟨Z2225,Z5424,Z2225,Z2225⟩,⟨Z3029,Z5833,Z3029,Z3029⟩⟩,⟨⟨Z643,Z4767,(R Z6907 u98 98),Z643⟩,⟨(R u96 Z1605 96),Z5149,Z7610,(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),Z5515,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3184,Z6133,Z3184,Z3184⟩⟩,⟨⟨Z971,Z4871,(R Z7146 u116 116),Z971⟩,⟨(R Z1869 u116 116),Z5249,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2511 113),Z5608,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3388,(R Z6365 u82 82),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3446,Z6420,(R u1 Z41 1)⟩,⟨(R Z1040 u116 116),Z4916,(R Z7208 u82 82),(R Z1040 u116 116)⟩,⟨Z1945,Z5273,Z1945,Z1945⟩,⟨(R Z2626 u116 116),Z5652,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z299 u66 66),Z3654,(R Z6632 u116 116),(R Z299 u66 66)⟩,⟨Z1315,Z5000,Z7378,Z1315⟩,⟨(R (R Z2108 u33 33) u57 57),Z5365,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2841,Z5740,Z2841,Z2841⟩⟩,⟨⟨Z512,Z3866,(R (R Z6796 u82 82) u98 98),Z512⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5090,(R Z7536 u82 82),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2259 48),Z5453,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3054,Z5869,Z3054,Z3054⟩⟩,⟨⟨Z735,Z4793,(R Z7000 u98 98),Z735⟩,⟨(R u96 Z1647 96),Z5177,(R (R Z7719 u89 89) u116 116),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),Z5540,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3233,Z6221,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z141,Z3501,(R (R Z6510 u89 89) u116 116),Z141⟩,⟨Z1121,Z4935,(R (R Z7251 u98 98) u116 116),Z1121⟩,⟨Z1984,Z5305,Z1984,Z1984⟩,⟨Z2734,Z5671,Z2734,Z2734⟩⟩,⟨⟨(R Z350 u69 69),Z3697,Z6680,(R Z350 u69 69)⟩,⟨Z1360,Z5021,(R (R Z7413 u77 77) u98 98),Z1360⟩,⟨Z2158,Z5384,Z2158,Z2158⟩,⟨(R u113 Z2936 113),Z5767,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z557,Z3884,(R (R Z6829 u89 89) u98 98),Z557⟩,⟨(R u32 Z1535 32),Z5114,(R (R Z7553 u82 82) u116 116),(R u32 Z1535 32)⟩,⟨Z2308,Z5472,Z2308,Z2308⟩,⟨(R (R Z3130 u53 53) u57 57),Z5996,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z774 u77 77),Z4813,(R Z7082 u82 82),(R Z774 u77 77)⟩,⟨(R u50 Z1728 50),Z5197,(R (R Z7757 u98 98) u116 116),(R u50 Z1728 50)⟩,⟨(R u48 Z2457 48),Z5565,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6292,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3533,(R (R Z6546 u98 98) u116 116),(R u67 Z176 67)⟩,⟨(R Z1197 u85 85),Z4955,(R Z7303 u77 77),(R Z1197 u85 85)⟩,⟨Z2019,Z5327,Z2019,Z2019⟩,⟨(R Z2782 u114 114),Z5695,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z401,Z3739,Z6722,Z401⟩,⟨Z1411,Z5053,(R (R Z7490 u82 82) u89 89),Z1411⟩,⟨Z2204,Z5407,Z2204,Z2204⟩,⟨(R Z2996 u114 114),Z5806,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z621,Z4750,Z6856,Z621⟩,⟨(R u32 Z1577 32),Z5136,(R Z7588 u98 98),(R u32 Z1577 32)⟩,⟨Z2338,Z5497,Z2338,Z2338⟩,⟨Z3155,Z6092,Z3155,Z3155⟩⟩,⟨⟨(R u50 Z901 50),Z4843,(R (R Z7118 u89 89) u98 98),(R u50 Z901 50)⟩,⟨Z1818,Z5225,(R Z7820 u116 116),Z1818⟩,⟨(R u112 Z2475 112),Z5588,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3333,(R Z6336 u77 77),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z247,Z3591,Z6584,Z247⟩,⟨(R u96 Z1232 96),Z4979,(R (R Z7343 u89 89) u98 98),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z5344,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2821,Z5717,Z2821,Z2821⟩⟩,⟨⟨Z471,Z3828,Z6761,Z471⟩,⟨(R u96 Z1446 96),Z5070,(R (R Z7518 u82 82) u89 89),(R u96 Z1446 96)⟩,⟨Z2229,Z5433,Z2229,Z2229⟩,⟨Z3033,Z5841,Z3033,Z3033⟩⟩,⟨⟨Z677,Z4771,(R Z6945 u77 77),Z677⟩,⟨(R u32 Z1628 32),Z5153,(R Z7620 u116 116),(R u32 Z1628 32)⟩,⟨(R u112 Z2375 112),Z5522,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3193,(R Z6148 u116 116),Z3193,Z3193⟩⟩,⟨⟨Z989,Z4892,(R Z7158 u116 116),Z989⟩,⟨(R (R Z1894 u33 33) u53 53),Z5256,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2523 49) 50),Z5616,(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,⟨Z3395,(R (R Z6377 u82 82) u116 116),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3454,(R Z6428 u116 116),(R u1 Z45 1)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4923,(R Z7214 u82 82),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1954,Z5280,Z1954,Z1954⟩,⟨(R u50 Z2643 50),Z5657,(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z310,Z3663,Z6644,Z310⟩,⟨Z1322,Z5005,Z7391,Z1322⟩,⟨(R (R Z2131 u73 73) u97 97),Z5370,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2866,Z5744,Z2866,Z2866⟩⟩,⟨⟨Z522,Z3872,(R (R Z6800 u82 82) u116 116),Z522⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5095,(R (R Z7540 u82 82) u116 116),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z5457,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3078,Z5883,Z3078,Z3078⟩⟩,⟨⟨Z739,Z4799,(R Z7039 u82 82),Z739⟩,⟨(R u96 Z1651 96),Z5183,(R Z7738 u98 98),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),Z5544,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3248,(R Z6239 u82 82),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z157,Z3510,(R Z6524 u89 89),Z157⟩,⟨(R (R Z1143 u82 82) u85 85),Z4939,Z7265,(R (R Z1143 u82 82) u85 85)⟩,⟨Z1993,Z5312,Z1993,Z1993⟩,⟨Z2749,Z5675,Z2749,Z2749⟩⟩,⟨⟨Z357,Z3704,Z6692,Z357⟩,⟨Z1376,Z5029,(R (R Z7446 u77 77) u98 98),Z1376⟩,⟨Z2166,Z5391,Z2166,Z2166⟩,⟨Z2962,Z5773,Z2962,Z2962⟩⟩,⟨⟨Z581,Z4734,(R Z6835 u89 89),Z581⟩,⟨(R u96 Z1549 96),Z5118,(R Z7557 u82 82),(R u96 Z1549 96)⟩,⟨Z2313,Z5476,Z2313,Z2313⟩,⟨Z3134,Z6024,Z3134,Z3134⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4819,(R Z7087 u82 82),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5202,(R Z7765 u98 98),Z1765⟩,⟨(R u48 Z2461 48),Z5573,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6309 u77 77) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3553,(R Z6553 u98 98),Z186⟩,⟨Z1201,Z4959,(R Z7311 u82 82),Z1201⟩,⟨Z2027,Z5331,Z2027,Z2027⟩,⟨Z2787,Z5702,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z3759,(R Z6737 u89 89),(R u1 Z408 1)⟩,⟨(R u32 Z1418 32),Z5058,(R Z7494 u82 82),(R u32 Z1418 32)⟩,⟨Z2209,Z5416,Z2209,Z2209⟩,⟨Z3005,Z5816,Z3005,Z3005⟩⟩,⟨⟨Z631,Z4754,(R Z6869 u116 116),Z631⟩,⟨(R u32 Z1581 32),Z5140,(R Z7592 u98 98),(R u32 Z1581 32)⟩,⟨(R Z2345 u77 77),Z5503,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3163,(R Z6116 u82 82),Z3163,Z3163⟩⟩,⟨⟨Z941,Z4851,(R (R Z7131 u98 98) u116 116),Z941⟩,⟨Z1828,Z5235,(R Z7834 u116 116),Z1828⟩,⟨(R u112 Z2479 112),Z5597,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3341,(R Z6349 u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z263,Z3615,Z6600,Z263⟩,⟨(R u96 Z1241 96),Z4983,(R Z7354 u98 98),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z5351,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2828,Z5723,Z2828,Z2828⟩⟩,⟨⟨Z478,Z3832,(R Z6769 u98 98),Z478⟩,⟨(R u96 Z1456 96),Z5075,(R (R Z7522 u82 82) u98 98),(R u96 Z1456 96)⟩,⟨Z2236,Z5437,Z2236,Z2236⟩,⟨Z3038,Z5849,Z3038,Z3038⟩⟩,⟨⟨Z681,Z4777,(R (R Z6953 u82 82) u116 116),Z681⟩,⟨(R u32 Z1633 32),Z5158,(R (R Z7690 u89 89) u98 98),(R u32 Z1633 32)⟩,⟨(R u112 Z2385 112),Z5526,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3203,Z6164,Z3203,Z3203⟩⟩,⟨⟨Z993,Z4903,(R Z7173 u77 77),Z993⟩,⟨Z1900,Z5261,Z1900,Z1900⟩,⟨(R u50 (R u49 Z2527 49) 50),Z5620,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3424,(R Z6388 u82 82),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R Z6400 u82 82),(R u1 Z5 1)⟩,⟨Z1014,Z4908,(R (R Z7188 u77 77) u82 82),Z1014⟩,⟨(R (R Z1922 u69 69) u97 97),Z5266,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z5632,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨Z288,Z3620,(R Z6606 u116 116),Z288⟩,⟨Z1255,Z4991,(R Z7359 u98 98),Z1255⟩,⟨(R u112 Z2073 112),Z5357,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2834,Z5729,Z2834,Z2834⟩⟩,⟨⟨Z501,Z3858,(R (R Z6783 u77 77) u98 98),Z501⟩,⟨Z1476,Z5081,(R (R Z7527 u82 82) u98 98),Z1476⟩,⟨(R u48 Z2243 48),Z5443,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3045,Z5858,Z3045,Z3045⟩⟩,⟨⟨Z697,Z4785,(R Z6961 u98 98),Z697⟩,⟨(R u32 Z1639 32),Z5167,(R (R Z7696 u89 89) u98 98),(R u32 Z1639 32)⟩,⟨(R u112 Z2390 112),Z5532,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3208,(R Z6190 u89 89),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3462,Z6446,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u21 Z1101 21),Z4928,Z7224,(R u21 Z1101 21)⟩,⟨Z1970,Z5294,Z1970,Z1970⟩,⟨Z2648,Z5663,Z2648,Z2648⟩⟩,⟨⟨(R Z326 u3 3),Z3672,(R Z6658 u116 116),(R Z326 u3 3)⟩,⟨Z1330,Z5013,(R (R Z7403 u77 77) u82 82),Z1330⟩,⟨Z2141,Z5376,Z2141,Z2141⟩,⟨(R Z2891 u116 116),Z5749,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R Z538 u3 3),Z3877,(R Z6805 u82 82),(R Z538 u3 3)⟩,⟨(R u32 Z1522 32),Z5102,(R Z7545 u82 82),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z5464,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3103 u116 116),Z5956,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z747,Z4804,(R Z7062 u116 116),Z747⟩,⟨(R u96 Z1656 96),Z5189,(R Z7746 u98 98),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),Z5554,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3260,(R Z6272 u116 116),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3522,(R Z6535 u98 98),(R Z162 u3 3)⟩,⟨(R u21 Z1161 21),Z4944,(R Z7279 u116 116),(R u21 Z1161 21)⟩,⟨Z2002,Z5317,Z2002,Z2002⟩,⟨Z2762,Z5685,Z2762,Z2762⟩⟩,⟨⟨Z372,Z3713,Z6704,Z372⟩,⟨Z1383,Z5038,(R (R Z7455 u77 77) u116 116),Z1383⟩,⟨(R Z2184 u98 98),Z5397,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2982,Z5785,Z2982,Z2982⟩⟩,⟨⟨Z593,Z4739,(R (R Z6842 u98 98) u116 116),Z593⟩,⟨(R u96 Z1560 96),Z5126,(R Z7563 u82 82),(R u96 Z1560 96)⟩,⟨Z2319,Z5483,Z2319,Z2319⟩,⟨Z3143,Z6040,Z3143,Z3143⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4831,(R Z7093 u82 82),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,Z5209,Z7779,Z1796⟩,⟨(R u48 Z2466 48),Z5580,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3323,(R Z6319 u77 77),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3561,(R Z6560 u98 98),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1212 32),Z4967,(R Z7316 u82 82),(R u32 Z1212 32)⟩,⟨(R u48 Z2035 48),Z5336,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2810 u51 51) u53 53),Z5708,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u1 Z420 1),Z3764,Z6751,(R u1 Z420 1)⟩,⟨(R u32 Z1426 32),Z5063,(R Z7499 u82 82),(R u32 Z1426 32)⟩,⟨Z2217,Z5421,Z2217,Z2217⟩,⟨(R (R Z3025 u51 51) u57 57),Z5825,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z638,Z4761,Z6898,Z638⟩,⟨(R u96 Z1602 96),Z5145,(R Z7599 u116 116),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),Z5512,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3180,(R Z6130 u98 98),Z3180,Z3180⟩⟩,⟨⟨Z967,Z4862,(R Z7136 u98 98),Z967⟩,⟨(R (R Z1865 u98 98) u116 116),Z5242,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2484 112),Z5602,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3378,(R (R Z6362 u82 82) u98 98),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3439,(R Z6412 u98 98),(R u1 Z38 1)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4912,(R (R Z7204 u82 82) u89 89),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1931,Z5270,Z1931,Z1931⟩,⟨(R u113 Z2615 113),Z5642,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3649,Z6620,(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1280 u17 17) u57 57),Z4995,Z7373,(R (R Z1280 u17 17) u57 57)⟩,⟨Z2084,Z5362,Z2084,Z2084⟩,⟨Z2838,Z5733,Z2838,Z2838⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3862,(R Z6790 u77 77),(R (R Z509 u66 66) u73 73)⟩,⟨Z1485,Z5087,(R Z7531 u82 82),Z1485⟩,⟨(R u48 Z2253 48),Z5447,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3050,Z5865,Z3050,Z3050⟩⟩,⟨⟨(R Z720 u77 77),Z4790,(R Z6994 u98 98),(R Z720 u77 77)⟩,⟨(R u96 Z1644 96),Z5172,(R (R Z7712 u89 89) u116 116),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z5537,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3223,Z6207,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3467,(R Z6500 u89 89),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1107,Z4932,(R (R Z7242 u89 89) u116 116),Z1107⟩,⟨(R Z1976 u98 98),Z5302,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2718 113),Z5668,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z335,Z3684,(R Z6670 u116 116),Z335⟩,⟨(R (R Z1355 u82 82) u89 89),Z5017,(R (R Z7407 u77 77) u82 82),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2153,Z5381,Z2153,Z2153⟩,⟨(R u113 Z2927 113),Z5760,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u67 Z546 67),Z3881,Z6811,(R u67 Z546 67)⟩,⟨(R u32 Z1532 32),Z5110,(R Z7550 u82 82),(R u32 Z1532 32)⟩,⟨Z2295,Z5468,Z2295,Z2295⟩,⟨Z3109,Z5977,Z3109,Z3109⟩⟩,⟨⟨(R Z771 u77 77),Z4809,(R (R Z7076 u77 77) u116 116),(R Z771 u77 77)⟩,⟨(R u50 Z1724 50),Z5194,(R (R Z7754 u98 98) u116 116),(R u50 Z1724 50)⟩,⟨(R u112 Z2436 112),Z5562,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6284,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3528,(R Z6543 u98 98),(R u67 Z173 67)⟩,⟨Z1173,Z4952,(R (R Z7293 u77 77) u82 82),Z1173⟩,⟨Z2014,Z5321,Z2014,Z2014⟩,⟨Z2776,Z5692,Z2776,Z2776⟩⟩,⟨⟨Z378,Z3724,(R Z6717 u82 82),Z378⟩,⟨(R Z1408 u89 89),Z5045,(R Z7471 u77 77),(R Z1408 u89 89)⟩,⟨Z2192,Z5403,Z2192,Z2192⟩,⟨Z2991,Z5797,Z2991,Z2991⟩⟩,⟨⟨Z616,Z4744,(R Z6847 u98 98),Z616⟩,⟨(R u32 Z1574 32),Z5131,(R (R Z7578 u89 89) u98 98),(R u32 Z1574 32)⟩,⟨Z2332,Z5489,Z2332,Z2332⟩,⟨Z3152,(R Z6080 u116 116),Z3152,Z3152⟩⟩,⟨⟨Z897,Z4839,Z7099,Z897⟩,⟨(R u67 Z1800 67),Z5215,(R Z7804 u116 116),(R u67 Z1800 67)⟩,⟨(R u112 Z2472 112),Z5585,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3327,(R (R Z6328 u77 77) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3575,(R Z6568 u98 98),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1219 32),Z4971,(R Z7322 u98 98),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z5340,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2818,Z5714,Z2818,Z2818⟩⟩,⟨⟨(R u1 Z426 1),Z3824,Z6757,(R u1 Z426 1)⟩,⟨(R u96 Z1440 96),Z5067,(R (R Z7514 u82 82) u89 89),(R u96 Z1440 96)⟩,⟨Z2226,Z5430,Z2226,Z2226⟩,⟨Z3030,Z5834,Z3030,Z3030⟩⟩,⟨⟨Z644,Z4768,(R Z6922 u98 98),Z644⟩,⟨(R u96 Z1606 96),Z5150,Z7613,(R u96 Z1606 96)⟩,⟨(R u48 Z2362 48),Z5516,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3189,Z6134,Z3189,Z3189⟩⟩,⟨⟨(R u67 Z972 67),Z4875,(R Z7152 u116 116),(R u67 Z972 67)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5250,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u113 Z2512 113),Z5609,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3390,(R Z6368 u82 82),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3447,Z6424,(R u1 Z42 1)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4920,(R (R Z7209 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1948,Z5274,Z1948,Z1948⟩,⟨(R u50 Z2639 50),Z5653,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z300,Z3656,Z6636,Z300⟩,⟨Z1316,Z5001,Z7380,Z1316⟩,⟨(R (R Z2109 u33 33) u57 57),Z5367,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2861,Z5741,Z2861,Z2861⟩⟩,⟨⟨Z513,Z3868,(R Z6797 u82 82),Z513⟩,⟨(R (R Z1514 u85 85) u89 89),Z5091,(R Z7537 u82 82),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),Z5454,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3073,Z5870,Z3073,Z3073⟩⟩,⟨⟨Z736,Z4794,Z7011,Z736⟩,⟨(R u96 Z1648 96),Z5179,(R (R Z7720 u89 89) u116 116),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),Z5541,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3234,Z6224,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z152,Z3503,(R (R Z6512 u89 89) u116 116),Z152⟩,⟨Z1137,Z4936,(R Z7252 u98 98),Z1137⟩,⟨Z1989,Z5306,Z1989,Z1989⟩,⟨(R u50 Z2746 50),Z5672,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z353,Z3699,Z6684,Z353⟩,⟨Z1369,Z5022,(R (R (R Z7434 u77 77) u89 89) u98 98),Z1369⟩,⟨Z2159,Z5385,Z2159,Z2159⟩,⟨Z2946,Z5768,Z2946,Z2946⟩⟩,⟨⟨(R Z561 u73 73),Z3885,(R Z6830 u89 89),(R Z561 u73 73)⟩,⟨(R u96 Z1546 96),Z5115,(R (R Z7554 u82 82) u116 116),(R u96 Z1546 96)⟩,⟨Z2310,Z5473,Z2310,Z2310⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6005 u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z775,Z4814,(R (R Z7084 u82 82) u89 89),Z775⟩,⟨(R u50 Z1729 50),Z5198,(R (R Z7758 u98 98) u116 116),(R u50 Z1729 50)⟩,⟨(R u48 Z2458 48),Z5566,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6293 u77 77) u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3536,(R (R Z6547 u98 98) u116 116),(R u67 Z177 67)⟩,⟨(R Z1198 u85 85),Z4956,(R Z7307 u82 82),(R Z1198 u85 85)⟩,⟨Z2024,Z5328,Z2024,Z2024⟩,⟨(R Z2783 u114 114),Z5696,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z403,Z3741,Z6724,Z403⟩,⟨(R Z1412 u89 89),Z5055,(R (R Z7491 u82 82) u98 98),(R Z1412 u89 89)⟩,⟨Z2205,Z5411,Z2205,Z2205⟩,⟨(R Z2997 u114 114),Z5810,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z622,Z4751,(R Z6857 u116 116),Z622⟩,⟨(R u32 Z1578 32),Z5137,(R Z7589 u98 98),(R u32 Z1578 32)⟩,⟨Z2342,Z5498,Z2342,Z2342⟩,⟨Z3156,Z6098,Z3156,Z3156⟩⟩,⟨⟨(R u50 Z902 50),Z4847,(R Z7128 u98 98),(R u50 Z902 50)⟩,⟨Z1820,Z5228,(R Z7821 u116 116),Z1820⟩,⟨(R u112 Z2476 112),Z5589,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3335,(R Z6340 u77 77),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z249,Z3596,Z6588,Z249⟩,⟨(R u96 Z1235 96),Z4980,(R (R Z7347 u89 89) u116 116),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z5345,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2822,Z5718,Z2822,Z2822⟩⟩,⟨⟨Z472,Z3829,(R Z6765 u82 82),Z472⟩,⟨(R u96 Z1450 96),Z5071,(R (R Z7519 u82 82) u89 89),(R u96 Z1450 96)⟩,⟨Z2230,Z5434,Z2230,Z2230⟩,⟨Z3034,Z5842,Z3034,Z3034⟩⟩,⟨⟨Z678,Z4773,(R Z6946 u82 82),Z678⟩,⟨(R u32 Z1629 32),Z5155,(R Z7622 u116 116),(R u32 Z1629 32)⟩,⟨(R u112 Z2376 112),Z5523,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3194,Z6152,Z3194,Z3194⟩⟩,⟨⟨Z990,Z4899,(R Z7160 u116 116),Z990⟩,⟨(R (R Z1896 u33 33) u53 53),Z5258,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2524 49) 50),Z5617,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3397,(R (R Z6378 u82 82) u116 116),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3455,Z6432,(R u67 (R u65 Z115 65) 67)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4924,(R Z7217 u98 98),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1958,Z5287,Z1958,Z1958⟩,⟨(R u50 Z2644 50),Z5658,(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨Z315,Z3665,Z6648,Z315⟩,⟨Z1324,Z5006,(R (R Z7398 u77 77) u82 82),Z1324⟩,⟨(R (R Z2133 u73 73) u97 97),Z5372,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2870,Z5745,Z2870,Z2870⟩⟩,⟨⟨Z531,Z3873,(R Z6801 u82 82),Z531⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5096,(R Z7541 u82 82),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z5458,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3081,Z5887,Z3081,Z3081⟩⟩,⟨⟨Z740,Z4800,(R Z7043 u98 98),Z740⟩,⟨(R u96 Z1652 96),Z5184,(R Z7740 u98 98),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),Z5547,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3249,Z6244,Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z158,Z3512,(R Z6525 u89 89),Z158⟩,⟨(R Z1145 u85 85),Z4940,(R Z7272 u116 116),(R Z1145 u85 85)⟩,⟨Z1995,Z5313,Z1995,Z1995⟩,⟨Z2750,Z5679,Z2750,Z2750⟩⟩,⟨⟨Z359,Z3706,Z6696,Z359⟩,⟨Z1378,Z5030,(R (R (R Z7447 u77 77) u98 98) u116 116),Z1378⟩,⟨Z2168,Z5392,Z2168,Z2168⟩,⟨Z2965,Z5775,Z2965,Z2965⟩⟩,⟨⟨Z587,Z4735,(R Z6836 u89 89),Z587⟩,⟨(R u96 Z1556 96),Z5119,(R Z7559 u82 82),(R u96 Z1556 96)⟩,⟨Z2314,Z5477,Z2314,Z2314⟩,⟨Z3137,Z6029,Z3137,Z3137⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4825,(R Z7088 u82 82),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z5203,(R Z7766 u98 98),Z1770⟩,⟨(R u48 Z2462 48),Z5574,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3317,(R (R Z6310 u77 77) u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z187,Z3555,(R Z6555 u98 98),Z187⟩,⟨(R u32 Z1203 32),Z4960,(R Z7312 u82 82),(R u32 Z1203 32)⟩,⟨Z2028,Z5332,Z2028,Z2028⟩,⟨Z2795,Z5704,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z411 1),Z3760,(R Z6738 u98 98),(R u1 Z411 1)⟩,⟨(R u32 Z1419 32),Z5059,(R (R Z7495 u82 82) u116 116),(R u32 Z1419 32)⟩,⟨Z2210,Z5417,Z2210,Z2210⟩,⟨Z3006,Z5818,Z3006,Z3006⟩⟩,⟨⟨Z632,Z4755,(R Z6872 u116 116),Z632⟩,⟨(R u32 Z1582 32),Z5141,(R Z7593 u98 98),(R u32 Z1582 32)⟩,⟨Z2348,Z5505,Z2348,Z2348⟩,⟨Z3165,Z6118,Z3165,Z3165⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4854,(R Z7132 u98 98),(R (R Z957 u3 3) u17 17)⟩,⟨Z1834,Z5236,(R Z7835 u116 116),Z1834⟩,⟨(R u112 Z2480 112),Z5598,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3351,(R Z6351 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z267,Z3616,Z6602,Z267⟩,⟨(R u96 Z1242 96),Z4984,(R Z7355 u98 98),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z5352,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2830,Z5724,Z2830,Z2830⟩⟩,⟨⟨Z479,Z3852,Z6770,Z479⟩,⟨(R u96 Z1457 96),Z5077,(R (R Z7523 u82 82) u98 98),(R u96 Z1457 96)⟩,⟨Z2237,Z5438,Z2237,Z2237⟩,⟨Z3041,Z5851,Z3041,Z3041⟩⟩,⟨⟨Z688,Z4778,(R Z6956 u82 82),Z688⟩,⟨(R u32 Z1634 32),Z5159,(R (R (R Z7691 u89 89) u98 98) u116 116),(R u32 Z1634 32)⟩,⟨(R u112 Z2386 112),Z5528,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3204,Z6168,Z3204,Z3204⟩⟩,⟨⟨Z999,Z4904,(R Z7174 u82 82),Z999⟩,⟨Z1905,Z5262,Z1905,Z1905⟩,⟨(R u50 (R u49 Z2528 49) 50),Z5624,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3425,(R Z6390 u82 82),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z3434,(R Z6408 u89 89),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨Z1015,Z4909,(R (R Z7192 u77 77) u98 98),Z1015⟩,⟨(R (R Z1923 u69 69) u97 97),Z5267,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2612 113),Z5633,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z289,Z3644,(R Z6608 u116 116),Z289⟩,⟨(R Z1275 u17 17),Z4992,(R Z7360 u98 98),(R Z1275 u17 17)⟩,⟨(R u112 Z2074 112),Z5359,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2835,Z5730,Z2835,Z2835⟩⟩,⟨⟨Z504,Z3859,(R Z6786 u77 77),Z504⟩,⟨Z1482,Z5082,(R (R Z7528 u82 82) u98 98),Z1482⟩,⟨(R u48 Z2247 48),Z5444,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3046,Z5859,Z3046,Z3046⟩⟩,⟨⟨Z715,Z4786,Z6963,Z715⟩,⟨(R u32 Z1640 32),Z5168,(R (R Z7699 u89 89) u116 116),(R u32 Z1640 32)⟩,⟨Z2401,Z5533,Z2401,Z2401⟩,⟨Z3210,(R Z6193 u98 98),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3463,Z6448,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u21 Z1102 21),Z4929,Z7225,(R u21 Z1102 21)⟩,⟨(R Z1971 u98 98),Z5296,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2708 113),Z5665,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u67 Z332 67),Z3675,(R Z6660 u116 116),(R u67 Z332 67)⟩,⟨Z1333,Z5014,(R (R Z7404 u77 77) u82 82),Z1333⟩,⟨Z2144,Z5377,Z2144,Z2144⟩,⟨(R Z2892 u116 116),Z5750,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R u67 Z543 67),Z3878,(R Z6807 u89 89),(R u67 Z543 67)⟩,⟨(R u32 Z1523 32),Z5104,(R (R Z7546 u82 82) u116 116),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z5465,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3104 u116 116),Z5960,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z748,Z4806,(R (R Z7068 u77 77) u82 82),Z748⟩,⟨(R u96 Z1657 96),Z5191,(R Z7747 u98 98),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),Z5558,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3261,Z6274,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3524,(R Z6536 u98 98),(R Z164 u3 3)⟩,⟨(R u21 Z1162 21),Z4945,(R Z7280 u116 116),(R u21 Z1162 21)⟩,⟨Z2004,Z5318,Z2004,Z2004⟩,⟨Z2768,Z5686,Z2768,Z2768⟩⟩,⟨⟨Z374,Z3715,Z6708,Z374⟩,⟨Z1385,Z5040,(R Z7460 u77 77),Z1385⟩,⟨Z2185,Z5398,Z2185,Z2185⟩,⟨Z2984,Z5787,Z2984,Z2984⟩⟩,⟨⟨Z612,Z4741,(R Z6843 u98 98),Z612⟩,⟨(R u96 Z1561 96),Z5127,(R Z7564 u82 82),(R u96 Z1561 96)⟩,⟨Z2326,Z5484,Z2326,Z2326⟩,⟨Z3147,(R Z6045 u82 82),Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4832,(R Z7094 u82 82),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1797,Z5211,(R Z7785 u116 116),Z1797⟩,⟨(R u48 Z2467 48),Z5581,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3324,(R Z6320 u77 77),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3564,(R Z6561 u98 98),(R u1 Z205 1)⟩,⟨(R u32 Z1215 32),Z4968,(R Z7317 u82 82),(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),Z5337,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z5711,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u1 Z421 1),Z3820,(R Z6753 u89 89),(R u1 Z421 1)⟩,⟨(R u32 Z1430 32),Z5064,(R Z7500 u82 82),(R u32 Z1430 32)⟩,⟨Z2218,Z5422,Z2218,Z2218⟩,⟨Z3026,Z5826,Z3026,Z3026⟩⟩,⟨⟨Z639,Z4762,(R Z6902 u77 77),Z639⟩,⟨(R u96 Z1603 96),Z5146,(R Z7606 u116 116),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),Z5513,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3181,(R Z6131 u98 98),Z3181,Z3181⟩⟩,⟨⟨(R u67 Z968 67),Z4864,(R Z7139 u116 116),(R u67 Z968 67)⟩,⟨(R Z1866 u98 98),Z5247,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2485 112),Z5603,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3384,(R (R Z6363 u82 82) u98 98),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3443,Z6413,(R u1 Z39 1)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4914,(R (R Z7205 u82 82) u98 98),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1937,Z5271,Z1937,Z1937⟩,⟨(R u113 Z2616 113),Z5646,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3651,Z6624,(R (R Z296 u66 66) u69 69)⟩,⟨Z1307,Z4996,Z7375,Z1307⟩,⟨(R Z2105 u33 33),Z5363,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2839,Z5737,Z2839,Z2839⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3863,(R Z6793 u82 82),(R (R Z510 u66 66) u73 73)⟩,⟨(R u21 Z1486 21),Z5088,(R (R Z7533 u82 82) u116 116),(R u21 Z1486 21)⟩,⟨(R u48 Z2254 48),Z5448,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3051,Z5866,Z3051,Z3051⟩⟩,⟨⟨(R Z721 u77 77),Z4791,(R (R Z6995 u98 98) u116 116),(R Z721 u77 77)⟩,⟨(R u96 Z1645 96),Z5173,(R Z7716 u89 89),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),Z5538,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3225,(R Z6212 u116 116),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3498,(R Z6504 u89 89),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1112,Z4933,(R Z7245 u89 89),Z1112⟩,⟨Z1977,Z5303,Z1977,Z1977⟩,⟨(R u113 Z2719 113),Z5669,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z336,Z3686,(R Z6672 u116 116),Z336⟩,⟨(R Z1356 u89 89),Z5019,(R (R Z7408 u77 77) u82 82),(R Z1356 u89 89)⟩,⟨Z2155,Z5382,Z2155,Z2155⟩,⟨(R u113 Z2930 113),Z5761,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u67 Z547 67),Z3882,(R Z6812 u116 116),(R u67 Z547 67)⟩,⟨(R u32 Z1533 32),Z5111,(R Z7551 u82 82),(R u32 Z1533 32)⟩,⟨Z2304,Z5469,Z2304,Z2304⟩,⟨Z3115,(R Z5991 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R Z772 u77 77),Z4810,(R Z7077 u77 77),(R Z772 u77 77)⟩,⟨Z1725,Z5195,(R (R Z7755 u98 98) u116 116),Z1725⟩,⟨(R u112 Z2437 112),Z5563,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6288,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3530,(R Z6544 u98 98),(R u67 Z174 67)⟩,⟨(R Z1195 u85 85),Z4953,(R (R Z7297 u77 77) u98 98),(R Z1195 u85 85)⟩,⟨Z2015,Z5322,Z2015,Z2015⟩,⟨Z2780,Z5693,Z2780,Z2780⟩⟩,⟨⟨Z379,Z3733,Z6718,Z379⟩,⟨(R Z1409 u89 89),Z5046,(R Z7481 u77 77),(R Z1409 u89 89)⟩,⟨Z2199,Z5404,Z2199,Z2199⟩,⟨(R Z2993 u114 114),Z5801,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z617,Z4745,(R Z6850 u116 116),Z617⟩,⟨(R u32 Z1575 32),Z5132,(R Z7580 u89 89),(R u32 Z1575 32)⟩,⟨Z2333,Z5493,Z2333,Z2333⟩,⟨Z3153,Z6081,Z3153,Z3153⟩⟩,⟨⟨(R u50 Z898 50),Z4840,(R Z7101 u116 116),(R u50 Z898 50)⟩,⟨Z1808,Z5217,(R Z7805 u116 116),Z1808⟩,⟨(R u112 Z2473 112),Z5586,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3328,(R Z6330 u77 77),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3578,Z6572,(R u1 Z212 1)⟩,⟨(R u32 Z1221 32),Z4972,Z7324,(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z5342,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2819,Z5715,Z2819,Z2819⟩⟩,⟨⟨Z459,Z3825,(R Z6758 u116 116),Z459⟩,⟨(R u96 Z1444 96),Z5068,(R (R Z7515 u82 82) u89 89),(R u96 Z1444 96)⟩,⟨Z2227,Z5431,Z2227,Z2227⟩,⟨Z3031,Z5837,Z3031,Z3031⟩⟩,⟨⟨Z671,Z4769,(R (R Z6932 u77 77) u82 82),Z671⟩,⟨(R u96 Z1607 96),Z5151,Z7615,(R u96 Z1607 96)⟩,⟨(R u48 Z2363 48),Z5520,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3190,Z6136,Z3190,Z3190⟩⟩,⟨⟨(R u67 Z979 67),Z4878,Z7153,(R u67 Z979 67)⟩,⟨Z1871,Z5251,Z1871,Z1871⟩,⟨(R u113 Z2515 113),Z5610,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3393,(R Z6372 u82 82),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3451,(R Z6425 u116 116),(R u1 Z43 1)⟩,⟨(R u21 Z1044 21),Z4921,(R Z7212 u82 82),(R u21 Z1044 21)⟩,⟨Z1950,Z5275,Z1950,Z1950⟩,⟨(R u50 Z2641 50),Z5654,(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z308,Z3658,Z6640,Z308⟩,⟨Z1317,Z5003,(R Z7385 u116 116),Z1317⟩,⟨Z2110,Z5368,Z2110,Z2110⟩,⟨Z2864,Z5742,Z2864,Z2864⟩⟩,⟨⟨Z518,Z3869,(R Z6798 u82 82),Z518⟩,⟨(R (R Z1515 u77 77) u89 89),Z5092,(R Z7538 u82 82),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2261 48),Z5455,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3075,Z5871,Z3075,Z3075⟩⟩,⟨⟨Z737,Z4797,Z7019,Z737⟩,⟨(R u96 Z1649 96),Z5181,(R Z7733 u98 98),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),Z5542,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3235,Z6230,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z153,Z3505,(R Z6516 u89 89),Z153⟩,⟨Z1141,Z4937,(R Z7254 u98 98),Z1141⟩,⟨Z1990,Z5308,Z1990,Z1990⟩,⟨(R u50 Z2747 50),Z5673,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z354,Z3701,Z6686,Z354⟩,⟨Z1374,Z5023,(R (R Z7440 u77 77) u89 89),Z1374⟩,⟨Z2162,Z5389,Z2162,Z2162⟩,⟨Z2958,Z5770,Z2958,Z2958⟩⟩,⟨⟨Z565,Z3886,(R Z6831 u89 89),Z565⟩,⟨(R u96 Z1547 96),Z5116,(R (R Z7555 u82 82) u116 116),(R u96 Z1547 96)⟩,⟨Z2311,Z5474,Z2311,Z2311⟩,⟨Z3132,(R Z6008 u116 116),Z3132,Z3132⟩⟩,⟨⟨Z777,Z4816,(R (R Z7085 u82 82) u98 98),Z777⟩,⟨(R u50 Z1731 50),Z5199,(R Z7761 u98 98),(R u50 Z1731 50)⟩,⟨(R u48 Z2459 48),Z5570,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6300 u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3542,(R (R Z6548 u98 98) u116 116),Z184⟩,⟨Z1199,Z4957,(R (R Z7309 u82 82) u89 89),Z1199⟩,⟨Z2025,Z5329,Z2025,Z2025⟩,⟨(R Z2785 u114 114),Z5697,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z404,Z3756,(R Z6725 u116 116),Z404⟩,⟨Z1413,Z5056,(R Z7492 u82 82),Z1413⟩,⟨Z2206,Z5413,Z2206,Z2206⟩,⟨(R Z2998 u114 114),Z5813,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z628,Z4752,(R Z6863 u116 116),Z628⟩,⟨(R u32 Z1579 32),Z5138,(R Z7590 u98 98),(R u32 Z1579 32)⟩,⟨(R Z2343 u77 77),Z5499,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3157,Z6108,Z3157,Z3157⟩⟩,⟨⟨(R u50 Z903 50),Z4848,(R Z7129 u98 98),(R u50 Z903 50)⟩,⟨Z1821,Z5230,Z7825,Z1821⟩,⟨(R u112 Z2477 112),Z5591,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3337,(R Z6344 u77 77),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z261,Z3613,Z6592,Z261⟩,⟨(R u96 Z1236 96),Z4981,(R Z7349 u89 89),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z5346,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2823,Z5719,Z2823,Z2823⟩⟩,⟨⟨Z475,Z3830,Z6766,Z475⟩,⟨(R u96 Z1451 96),Z5072,(R (R Z7520 u82 82) u89 89),(R u96 Z1451 96)⟩,⟨Z2231,Z5435,Z2231,Z2231⟩,⟨Z3035,Z5846,Z3035,Z3035⟩⟩,⟨⟨Z679,Z4774,(R (R Z6949 u82 82) u98 98),Z679⟩,⟨(R u32 Z1630 32),Z5156,(R (R Z7688 u89 89) u98 98),(R u32 Z1630 32)⟩,⟨(R u112 Z2377 112),Z5524,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3201,Z6156,Z3201,Z3201⟩⟩,⟨⟨Z991,Z4900,(R Z7162 u116 116),Z991⟩,⟨(R (R Z1897 u33 33) u53 53),Z5259,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2525 49) 50),Z5618,(R u50 (R u49 Z2525 49) 50),(R u50 (R u49 Z2525 49) 50)⟩,⟨Z3399,(R (R Z6380 u82 82) u116 116),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3456,Z6436,(R u67 (R u65 Z116 65) 67)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4925,Z7220,(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1959,Z5291,Z1959,Z1959⟩,⟨Z2645,Z5659,Z2645,Z2645⟩⟩,⟨⟨Z320,Z3666,Z6649,Z320⟩,⟨Z1325,Z5007,(R (R (R Z7400 u77 77) u82 82) u89 89),Z1325⟩,⟨(R (R Z2134 u73 73) u97 97),Z5373,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2876,Z5746,Z2876,Z2876⟩⟩,⟨⟨(R Z533 u3 3),Z3874,(R Z6802 u82 82),(R Z533 u3 3)⟩,⟨Z1519,Z5097,(R Z7542 u82 82),Z1519⟩,⟨(R u112 Z2275 112),Z5459,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3099 u116 116),(R Z5899 u82 82),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z742,Z4801,Z7048,Z742⟩,⟨(R u96 Z1653 96),Z5185,(R (R Z7742 u98 98) u116 116),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),Z5548,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3250,(R Z6252 u89 89),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z159,Z3515,(R Z6528 u89 89),Z159⟩,⟨(R Z1147 u82 82),Z4941,Z7273,(R Z1147 u82 82)⟩,⟨Z1996,Z5314,Z1996,Z1996⟩,⟨(R u50 Z2751 50),Z5680,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z360,Z3707,Z6698,Z360⟩,⟨Z1379,Z5032,(R (R Z7448 u77 77) u98 98),Z1379⟩,⟨Z2169,Z5393,Z2169,Z2169⟩,⟨Z2973,Z5777,Z2973,Z2973⟩⟩,⟨⟨Z588,Z4736,(R Z6839 u98 98),Z588⟩,⟨(R u96 Z1557 96),Z5120,(R Z7560 u82 82),(R u96 Z1557 96)⟩,⟨Z2315,Z5480,Z2315,Z2315⟩,⟨Z3138,Z6032,Z3138,Z3138⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4826,(R (R Z7089 u82 82) u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5205,(R Z7768 u98 98),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2463 48),Z5575,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3319,(R (R Z6311 u77 77) u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3557,(R Z6556 u98 98),(R Z193 u66 66)⟩,⟨(R u32 Z1206 32),Z4961,(R Z7313 u82 82),(R u32 Z1206 32)⟩,⟨Z2029,Z5333,Z2029,Z2029⟩,⟨Z2796,Z5705,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z414 1),Z3761,Z6741,(R u1 Z414 1)⟩,⟨(R u32 Z1420 32),Z5060,(R Z7496 u82 82),(R u32 Z1420 32)⟩,⟨Z2211,Z5418,Z2211,Z2211⟩,⟨Z3009,Z5819,Z3009,Z3009⟩⟩,⟨⟨Z633,Z4757,Z6878,Z633⟩,⟨(R u96 Z1599 96),Z5142,(R Z7594 u98 98),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),Z5507,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3167,Z6120,Z3167,Z3167⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4859,(R Z7133 u98 98),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1840,Z5237,(R Z7836 u116 116),Z1840⟩,⟨(R u112 Z2481 112),Z5599,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3352,(R (R Z6357 u82 82) u89 89),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z269,Z3617,Z6603,Z269⟩,⟨(R u96 Z1244 96),Z4985,(R (R Z7356 u98 98) u116 116),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z5353,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2831,Z5725,Z2831,Z2831⟩⟩,⟨⟨Z481,Z3854,(R Z6773 u116 116),Z481⟩,⟨(R u96 Z1458 96),Z5078,(R (R Z7524 u82 82) u98 98),(R u96 Z1458 96)⟩,⟨Z2238,Z5439,Z2238,Z2238⟩,⟨Z3042,Z5852,Z3042,Z3042⟩⟩,⟨⟨Z692,Z4779,(R Z6957 u82 82),Z692⟩,⟨(R u32 Z1636 32),Z5160,(R (R Z7693 u89 89) u98 98),(R u32 Z1636 32)⟩,⟨(R u112 Z2387 112),Z5529,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3205,(R Z6175 u77 77),Z3205,Z3205⟩⟩,⟨⟨Z1002,Z4905,(R Z7178 u98 98),Z1002⟩,⟨(R Z1918 u97 97),Z5263,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z5625,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3427,(R Z6392 u82 82),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3436,(R Z6409 u98 98),(R u1 Z36 1)⟩,⟨Z1021,Z4910,(R Z7197 u77 77),Z1021⟩,⟨Z1924,Z5268,Z1924,Z1924⟩,⟨(R u113 Z2613 113),Z5637,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,Z3645,Z6612,Z293⟩,⟨(R (R Z1278 u17 17) u57 57),Z4993,(R Z7361 u98 98),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z5360,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2836,Z5731,Z2836,Z2836⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3860,(R (R Z6787 u77 77) u116 116),(R (R Z506 u66 66) u73 73)⟩,⟨(R u21 Z1483 21),Z5083,(R (R Z7529 u82 82) u98 98),(R u21 Z1483 21)⟩,⟨(R u48 Z2248 48),Z5445,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3047,Z5862,Z3047,Z3047⟩⟩,⟨⟨(R Z718 u77 77),Z4788,(R (R Z6982 u89 89) u98 98),(R Z718 u77 77)⟩,⟨(R u32 Z1642 32),Z5170,(R (R Z7706 u89 89) u116 116),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),Z5534,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3211,Z6202,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3464,(R (R Z6493 u89 89) u98 98),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u21 Z1103 21),Z4930,(R (R Z7238 u89 89) u98 98),(R u21 Z1103 21)⟩,⟨(R Z1972 u98 98),Z5298,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2712 113),Z5666,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u67 Z333 67),Z3677,(R Z6664 u116 116),(R u67 Z333 67)⟩,⟨Z1352,Z5015,(R (R (R Z7405 u77 77) u82 82) u116 116),Z1352⟩,⟨Z2145,Z5378,Z2145,Z2145⟩,⟨(R u113 Z2921 113),Z5751,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z544,Z3879,(R Z6808 u98 98),Z544⟩,⟨(R u32 Z1530 32),Z5108,(R Z7548 u82 82),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),Z5466,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3105,Z5963,Z3105,Z3105⟩⟩,⟨⟨Z749,Z4807,(R (R Z7072 u77 77) u98 98),Z749⟩,⟨(R u96 Z1658 96),Z5192,(R (R Z7748 u98 98) u116 116),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),Z5559,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3262,Z6276,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3525,(R Z6540 u98 98),(R Z165 u3 3)⟩,⟨(R u21 Z1164 21),Z4946,(R Z7282 u116 116),(R u21 Z1164 21)⟩,⟨Z2006,Z5319,Z2006,Z2006⟩,⟨Z2774,Z5687,Z2774,Z2774⟩⟩,⟨⟨Z375,Z3716,Z6712,Z375⟩,⟨Z1406,Z5041,(R (R Z7462 u77 77) u116 116),Z1406⟩,⟨(R Z2188 u98 98),Z5401,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2985,Z5788,Z2985,Z2985⟩⟩,⟨⟨Z613,Z4742,(R Z6844 u98 98),Z613⟩,⟨Z1572,Z5128,(R Z7565 u82 82),Z1572⟩,⟨Z2327,Z5487,Z2327,Z2327⟩,⟨Z3150,(R Z6063 u98 98),Z3150,Z3150⟩⟩,⟨⟨Z894,Z4833,(R Z7097 u98 98),Z894⟩,⟨(R u67 Z1798 67),Z5212,(R Z7797 u116 116),(R u67 Z1798 67)⟩,⟨(R u48 Z2469 48),Z5582,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3325,(R Z6324 u77 77),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3566,(R Z6564 u98 98),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1216 32),Z4969,(R Z7318 u82 82),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),Z5338,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2815,Z5712,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z423 1),Z3821,(R Z6754 u98 98),(R u1 Z423 1)⟩,⟨(R u32 Z1431 32),Z5065,(R (R (R Z7512 u82 82) u89 89) u98 98),(R u32 Z1431 32)⟩,⟨Z2223,Z5423,Z2223,Z2223⟩,⟨Z3028,Z5827,Z3028,Z3028⟩⟩,⟨⟨Z640,Z4763,(R Z6903 u82 82),Z640⟩,⟨(R u96 Z1604 96),Z5147,Z7608,(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),Z5514,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3182,(R Z6132 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z969,Z4867,Z7145,Z969⟩,⟨(R (R Z1867 u98 98) u116 116),Z5248,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u112 Z2487 112),Z5607,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3385,(R (R Z6364 u82 82) u98 98),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3445,Z6416,(R u1 Z40 1)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4915,(R Z7207 u82 82),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1943,Z5272,Z1943,Z1943⟩,⟨(R u113 Z2617 113),Z5649,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3653,Z6628,(R (R Z298 u66 66) u69 69)⟩,⟨Z1312,Z4997,(R Z7377 u116 116),Z1312⟩,⟨(R (R Z2107 u33 33) u57 57),Z5364,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2840,Z5738,Z2840,Z2840⟩⟩,⟨⟨(R Z511 u66 66),Z3864,(R (R Z6795 u82 82) u89 89),(R Z511 u66 66)⟩,⟨Z1489,Z5089,(R Z7535 u82 82),Z1489⟩,⟨(R u48 Z2255 48),Z5449,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3052,Z5867,Z3052,Z3052⟩⟩,⟨⟨Z723,Z4792,(R Z6999 u98 98),Z723⟩,⟨(R u96 Z1646 96),Z5174,(R (R Z7718 u89 89) u116 116),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),Z5539,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3226,Z6214,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3500,(R Z6508 u89 89),(R u67 Z139 67)⟩,⟨Z1114,Z4934,(R Z7250 u98 98),Z1114⟩,⟨Z1981,Z5304,Z1981,Z1981⟩,⟨(R u113 Z2724 113),Z5670,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z346,Z3688,Z6676,Z346⟩,⟨(R Z1359 u82 82),Z5020,(R (R Z7410 u77 77) u82 82),(R Z1359 u82 82)⟩,⟨Z2156,Z5383,Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z5764,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z548,Z3883,Z6815,Z548⟩,⟨(R u32 Z1534 32),Z5113,(R (R Z7552 u82 82) u116 116),(R u32 Z1534 32)⟩,⟨Z2305,Z5470,Z2305,Z2305⟩,⟨Z3121,(R Z5992 u98 98),Z3121,Z3121⟩⟩,⟨⟨(R Z773 u77 77),Z4812,(R Z7081 u77 77),(R Z773 u77 77)⟩,⟨(R u50 Z1726 50),Z5196,(R (R Z7756 u98 98) u116 116),(R u50 Z1726 50)⟩,⟨(R u48 Z2456 48),Z5564,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6290,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3531,(R (R Z6545 u98 98) u116 116),(R u67 Z175 67)⟩,⟨(R Z1196 u85 85),Z4954,(R (R Z7301 u77 77) u116 116),(R Z1196 u85 85)⟩,⟨Z2017,Z5326,Z2017,Z2017⟩,⟨(R Z2781 u114 114),Z5694,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z380,Z3735,(R Z6721 u98 98),Z380⟩,⟨(R Z1410 u89 89),Z5052,(R Z7487 u77 77),(R Z1410 u89 89)⟩,⟨Z2203,Z5406,Z2203,Z2203⟩,⟨(R Z2994 u114 114),Z5802,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z620,Z4749,Z6851,Z620⟩,⟨(R u32 Z1576 32),Z5133,(R (R Z7582 u89 89) u116 116),(R u32 Z1576 32)⟩,⟨Z2335,Z5494,Z2335,Z2335⟩,⟨Z3154,Z6084,Z3154,Z3154⟩⟩,⟨⟨(R u50 Z899 50),Z4842,Z7102,(R u50 Z899 50)⟩,⟨(R Z1812 u97 97),Z5224,(R Z7819 u116 116),(R Z1812 u97 97)⟩,⟨(R u112 Z2474 112),Z5587,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3331,(R Z6332 u77 77),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3579,(R Z6580 u116 116),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1229 96),Z4978,(R Z7326 u116 116),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z5343,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2820,Z5716,Z2820,Z2820⟩⟩,⟨⟨Z469,Z3826,Z6760,Z469⟩,⟨(R u96 Z1445 96),Z5069,(R (R (R Z7516 u82 82) u89 89) u116 116),(R u96 Z1445 96)⟩,⟨Z2228,Z5432,Z2228,Z2228⟩,⟨Z3032,Z5839,Z3032,Z3032⟩⟩,⟨⟨Z676,Z4770,(R (R Z6936 u77 77) u98 98),Z676⟩,⟨(R u96 Z1608 96),Z5152,(R Z7619 u116 116),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),Z5521,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3191,(R Z6146 u116 116),Z3191,Z3191⟩⟩,⟨⟨(R Z984 u81 81),Z4885,Z7156,(R Z984 u81 81)⟩,⟨Z1873,Z5253,Z1873,Z1873⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z5611,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3394,(R Z6373 u82 82),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3452,(R Z6427 u116 116),(R u1 Z44 1)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4922,(R Z7213 u82 82),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1953,Z5277,Z1953,Z1953⟩,⟨(R u50 Z2642 50),Z5656,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z309,Z3660,Z6641,Z309⟩,⟨Z1321,Z5004,(R Z7386 u116 116),Z1321⟩,⟨(R Z2130 u97 97),Z5369,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2865,Z5743,Z2865,Z2865⟩⟩,⟨⟨Z519,Z3870,(R Z6799 u82 82),Z519⟩,⟨(R (R Z1516 u77 77) u85 85),Z5093,(R Z7539 u82 82),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2269 112),Z5456,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3077,Z5872,Z3077,Z3077⟩⟩,⟨⟨Z738,Z4798,(R Z7026 u116 116),Z738⟩,⟨(R u96 Z1650 96),Z5182,(R (R Z7735 u98 98) u116 116),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),Z5543,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3236,(R Z6237 u82 82),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z154,Z3506,(R Z6520 u89 89),Z154⟩,⟨(R (R Z1142 u82 82) u85 85),Z4938,(R Z7255 u98 98),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1992,Z5309,Z1992,Z1992⟩,⟨Z2748,Z5674,Z2748,Z2748⟩⟩,⟨⟨Z356,Z3703,Z6688,Z356⟩,⟨Z1375,Z5028,(R (R Z7445 u77 77) u98 98),Z1375⟩,⟨Z2165,Z5390,Z2165,Z2165⟩,⟨Z2959,Z5772,Z2959,Z2959⟩⟩,⟨⟨Z567,Z4733,(R (R Z6833 u89 89) u116 116),Z567⟩,⟨(R u96 Z1548 96),Z5117,(R (R Z7556 u82 82) u116 116),(R u96 Z1548 96)⟩,⟨Z2312,Z5475,Z2312,Z2312⟩,⟨Z3133,Z6012,Z3133,Z3133⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4817,(R Z7086 u82 82),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u50 Z1732 50),Z5201,(R Z7763 u98 98),(R u50 Z1732 50)⟩,⟨(R u48 Z2460 48),Z5571,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6308 u77 77) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3543,(R Z6552 u98 98),Z185⟩,⟨(R Z1200 u85 85),Z4958,(R (R Z7310 u82 82) u98 98),(R Z1200 u85 85)⟩,⟨Z2026,Z5330,Z2026,Z2026⟩,⟨(R Z2786 u114 114),Z5701,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z405,Z3758,(R Z6734 u82 82),Z405⟩,⟨(R u32 Z1414 32),Z5057,(R Z7493 u82 82),(R u32 Z1414 32)⟩,⟨Z2208,Z5414,Z2208,Z2208⟩,⟨Z2999,Z5815,Z2999,Z2999⟩⟩,⟨⟨Z630,Z4753,Z6864,Z630⟩,⟨(R u32 Z1580 32),Z5139,(R (R Z7591 u98 98) u116 116),(R u32 Z1580 32)⟩,⟨(R Z2344 u77 77),Z5502,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3158,(R Z6113 u82 82),Z3158,Z3158⟩⟩,⟨⟨Z936,Z4850,(R Z7130 u98 98),Z936⟩,⟨Z1822,Z5231,Z7827,Z1822⟩,⟨(R u112 Z2478 112),Z5592,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3339,(R Z6348 u77 77),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z262,Z3614,Z6596,Z262⟩,⟨(R u96 Z1238 96),Z4982,(R Z7353 u98 98),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z5347,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2827,Z5720,Z2827,Z2827⟩⟩,⟨⟨Z477,Z3831,(R Z6768 u89 89),Z477⟩,⟨(R u96 Z1452 96),Z5073,(R (R Z7521 u82 82) u89 89),(R u96 Z1452 96)⟩,⟨Z2235,Z5436,Z2235,Z2235⟩,⟨Z3037,Z5848,Z3037,Z3037⟩⟩,⟨⟨Z680,Z4775,(R Z6951 u82 82),Z680⟩,⟨(R u32 Z1631 32),Z5157,(R (R Z7689 u89 89) u98 98),(R u32 Z1631 32)⟩,⟨(R u112 Z2378 112),Z5525,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3202,Z6162,Z3202,Z3202⟩⟩,⟨⟨Z992,Z4902,Z7165,Z992⟩,⟨Z1899,Z5260,Z1899,Z1899⟩,⟨(R u50 (R u49 Z2526 49) 50),Z5619,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,⟨Z3412,(R Z6381 u82 82),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3458,Z6440,(R u67 (R u65 Z117 65) 67)⟩,⟨Z1095,Z4926,(R Z7221 u116 116),Z1095⟩,⟨Z1960,Z5292,Z1960,Z1960⟩,⟨Z2646,Z5660,Z2646,Z2646⟩⟩,⟨⟨(R Z321 u3 3),Z3668,Z6652,(R Z321 u3 3)⟩,⟨Z1327,Z5011,(R (R (R Z7401 u77 77) u82 82) u98 98),Z1327⟩,⟨(R (R Z2135 u73 73) u97 97),Z5374,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z2887 u116 116),Z5747,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨(R Z534 u3 3),Z3875,(R Z6803 u82 82),(R Z534 u3 3)⟩,⟨(R u32 Z1520 32),Z5100,(R Z7543 u82 82),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z5460,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3100 u116 116),Z5942,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z745,Z4802,(R Z7054 u82 82),Z745⟩,⟨(R u96 Z1654 96),Z5186,(R Z7744 u98 98),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),Z5550,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3251,Z6268,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z160,Z3519,(R Z6532 u89 89),Z160⟩,⟨Z1148,Z4942,Z7275,Z1148⟩,⟨Z1998,Z5315,Z1998,Z1998⟩,⟨(R u50 Z2753 50),Z5681,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z365,Z3708,Z6700,Z365⟩,⟨Z1380,Z5035,(R (R Z7450 u77 77) u98 98),Z1380⟩,⟨Z2172,Z5395,Z2172,Z2172⟩,⟨Z2978,Z5778,Z2978,Z2978⟩⟩,⟨⟨Z590,Z4737,(R Z6840 u98 98),Z590⟩,⟨(R u96 Z1558 96),Z5121,(R Z7561 u82 82),(R u96 Z1558 96)⟩,⟨Z2317,Z5481,Z2317,Z2317⟩,⟨Z3139,Z6034,Z3139,Z3139⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4828,(R Z7091 u82 82),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5206,(R Z7770 u116 116),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2464 48),Z5576,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3320,(R (R Z6312 u77 77) u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3559,(R Z6557 u98 98),(R u1 Z195 1)⟩,⟨(R u32 Z1209 32),Z4965,(R (R Z7314 u82 82) u116 116),(R u32 Z1209 32)⟩,⟨Z2030,Z5334,Z2030,Z2030⟩,⟨Z2797,Z5706,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z415 1),Z3762,Z6743,(R u1 Z415 1)⟩,⟨(R u32 Z1424 32),Z5061,(R Z7497 u82 82),(R u32 Z1424 32)⟩,⟨Z2212,Z5419,Z2212,Z2212⟩,⟨Z3018,Z5822,Z3018,Z3018⟩⟩,⟨⟨Z634,Z4758,(R Z6887 u82 82),Z634⟩,⟨(R u96 Z1600 96),Z5143,(R Z7595 u98 98),(R u96 Z1600 96)⟩,⟨(R u48 Z2350 48),Z5508,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3175,(R Z6128 u89 89),Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4860,(R Z7134 u98 98),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1843,Z5238,(R Z7837 u116 116),Z1843⟩,⟨(R u112 Z2482 112),Z5600,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3357,(R (R Z6359 u82 82) u89 89),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z270,Z3618,Z6604,Z270⟩,⟨(R u96 Z1245 96),Z4986,(R Z7357 u98 98),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z5354,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2832,Z5727,Z2832,Z2832⟩⟩,⟨⟨Z497,Z3855,(R (R Z6779 u77 77) u82 82),Z497⟩,⟨Z1466,Z5079,(R (R (R Z7525 u82 82) u98 98) u116 116),Z1466⟩,⟨Z2240,Z5440,Z2240,Z2240⟩,⟨Z3043,Z5855,Z3043,Z3043⟩⟩,⟨⟨Z694,Z4782,(R Z6958 u82 82),Z694⟩,⟨(R u32 Z1637 32),Z5164,(R (R Z7694 u89 89) u98 98),(R u32 Z1637 32)⟩,⟨(R u112 Z2388 112),Z5530,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3206,(R Z6178 u82 82),Z3206,Z3206⟩⟩,⟨⟨Z1005,Z4906,Z7181,Z1005⟩,⟨(R (R Z1919 u69 69) u97 97),Z5264,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z5627,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3430,(R Z6393 u82 82),Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33304 ok33304)
