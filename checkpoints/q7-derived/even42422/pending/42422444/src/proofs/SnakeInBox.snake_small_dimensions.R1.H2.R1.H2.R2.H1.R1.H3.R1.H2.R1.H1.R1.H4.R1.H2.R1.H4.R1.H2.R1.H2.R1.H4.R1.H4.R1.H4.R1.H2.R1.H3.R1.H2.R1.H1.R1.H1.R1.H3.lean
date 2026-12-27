import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s20644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379472334386467536924) (lf 57349) (lf 57349)) (node (lf 16174686377) (lf 1098960780235407382) (lf 16174686377) (lf 16174686377)) (lf 119311441649815) (lf 140204578824415)) (node (node (lf 112711552966797) (lf 10805084196) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819325099) (lf 1071965570347876388) (lf 12819325099) (lf 12819325099)) (lf 16980353181) (lf 3326259)) (node (node (lf 117659959279767) (lf 7748434226463977652232) (lf 117659959279767) (lf 117659959279767)) (node (lf 1630279) (lf 1126008766681628740) (lf 1630279) (lf 1630279)) (lf 9224444023324234301610) (lf 3441021)) (node (node (lf 15436529832) (lf 78072305188878) (lf 15436529832) (lf 15436529832)) (lf 122609439694991) (lf 1135043461982863572) (lf 8043465042451602014224))) (node (node (node (lf 2483200005) (lf 7379454321087469649950) (lf 2483200005) (lf 2483200005)) (node (lf 93091568025198314593337364) (lf 1071939182068793366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 5973401673) (lf 3195139)) (node (node (lf 927828394321764490) (lf 115454224400417) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685107357) (lf 1126015363751493668) (lf 12685107357) (lf 12685107357)) (lf 729121) (lf 3260747)) (node (node (lf 12550643851) (lf 639588119879991308) (lf 12550643851) (lf 12550643851)) (node (lf 99135754527527676485877768) (lf 134148204068932) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1135039063399170220) (lf 1135014318145765392)) (node (node (lf 102815948431499) (lf 7748308132271480815636) (lf 102815948431499) (lf 102815948431499)) (lf 14027448525) (lf 9150697582724241866934) (lf 6346391609265000529936))) (node (node (node (lf 110512261177481) (lf 7379481342685233922078) (lf 110512261177481) (lf 110512261177481)) (node (lf 16577405111) (lf 891806189405683748) (lf 16577405111) (lf 16577405111)) (lf 67626206978131) (lf 3211535)) (node (node (lf 1543675923) (lf 130849266532385) (lf 1543675923) (lf 1543675923)) (node (lf 12819292335) (lf 801734196724121642) (lf 12819292335) (lf 12819292335)) (lf 1990851) (lf 3440993)) (node (node (lf 12684861589) (lf 1071933684510392332) (lf 12684861589) (lf 12684861589)) (node (lf 8634004080183119200394) (lf 945864780378947654) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203773255855) (lf 981891931620196380)) (node (node (lf 130304007577741) (lf 765693305077186580) (lf 130304007577741) (lf 130304007577741)) (lf 981902380739748034) (lf 1702428837122097210) (lf 7526974227183351070744))) (node (node (node (lf 11476770955) (lf 76968230133772) (lf 11476770955) (lf 11476770955)) (node (lf 12416622745) (lf 1098976173398310948) (lf 12416622745) (lf 12416622745)) (lf 9224371956933029675210) (lf 3178789)) (node (node (lf 954862087519273109) (lf 9076473698983914684424) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1548465) (lf 945853783786160178) (lf 1548465) (lf 1548465)) (lf 2023655) (lf 3277175)) (node (node (lf 270367) (lf 1107962482066489356) (lf 270367) (lf 270367)) (node (lf 1062970472097464460) (lf 1099009158747635816) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16846332147) (lf 927848737299611694)) (node (node (lf 12819226767) (lf 8707754996888236507156) (lf 12819226767) (lf 12819226767)) (lf 134704470319253) (lf 139105067245757) (lf 9371657641756916432920)))) (node (node (node (node (lf 155655) (lf 7379481341585722294300) (lf 155655) (lf 155655)) (node (lf 1378133375302656018) (lf 765694407004733462) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 118211661586583) (lf 9445881521099733975230)) (node (node (lf 918828892453707914) (lf 115454224138273) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 138001260109995) (lf 945866977925742628) (lf 138001260109995) (lf 138001260109995)) (lf 14967070935) (lf 3522875)) (node (node (lf 84122774184073) (lf 74773770567688) (lf 84122774184073) (lf 84122774184073)) (node (lf 1468216364308684806) (lf 1071967769371164740) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 68727060930637) (lf 3473791)) (node (node (lf 10920940896786848227336) (lf 1107963581577854990) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 131406606491791) (lf 1135043461982617780) (lf 6346382602065745772560))) (node (node (node (lf 1543577607) (lf 9297915704756752678942) (lf 1543577607) (lf 1543577607)) (node (lf 103915996995733) (lf 891795196571336726) (lf 103915996995733) (lf 103915996995733)) (lf 14564384969) (lf 3293443)) (node (node (lf 9346855575561) (lf 134148203773985) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091061) (lf 135247849914404) (lf 16980091061) (lf 16980091061)) (lf 1827033) (lf 3195219)) (node (node (lf 14698143883) (lf 675616912335618060) (lf 14698143883) (lf 14698143883)) (node (lf 118761216090310) (lf 1099008059235991620) (lf 118761216090310) (lf 118761216090310)) (lf 62129856700463) (lf 878296495538143256)) (node (node (lf 1053944578930204810) (lf 9224047658170929299476) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 14027432137) (lf 66528440393833) (lf 7379409277394614468624))) (node (node (node (lf 109962438246537) (lf 7379508364282998194206) (lf 109962438246537) (lf 109962438246537)) (node (lf 16577388723) (lf 1062942977795899428) (lf 16577388723) (lf 16577388723)) (lf 12765696389844770185298) (lf 3457297)) (node (node (lf 5570224147) (lf 5460866824533992112136) (lf 5570224147) (lf 5570224147)) (node (lf 17114325167) (lf 93465468239914) (lf 17114325167) (lf 17114325167)) (lf 860229) (lf 3244399)) (node (node (lf 14832607389) (lf 765688907030675468) (lf 14832607389) (lf 14832607389)) (node (lf 51132458688581) (lf 9003074066341757288518) (lf 51132458688581) (lf 51132458688581)) (lf 9372026984762365821102) (lf 878294296917508126)) (node (node (lf 1062952877763674252) (lf 7748434233061047418900) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1744981) (lf 9372081034555501134010) (lf 6198817661073102192664))) (node (node (node (lf 13624270987) (lf 1062926485121409036) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 111055641018404) (lf 1531963) (lf 1531963)) (lf 8389369941) (lf 3522857)) (node (node (lf 47830836371475) (lf 74771354386440) (lf 47830836371475) (lf 47830836371475)) (node (lf 2105521) (lf 1098976173398458418) (lf 2105521) (lf 2105521)) (lf 62129453998121) (lf 3424633)) (node (node (lf 1319071) (lf 1098955282677825548) (lf 1319071) (lf 1319071)) (lf 61028331806795) (lf 16577880275) (lf 1135020368882270286)) (node (node (lf 7583703087) (lf 9224281845351552991252) (lf 7583703087) (lf 7583703087)) (lf 1098997070630109332) (lf 9445872513900345131196) (lf 6420178592157042720796)))) (node (node (node (node (lf 1589386) (lf 9371729701549977747484) (lf 1589386) (lf 1589386)) (node (lf 102266796671155) (lf 7748434234160559046678) (lf 102266796671155) (lf 102266796671155)) (lf 135804116066455) (lf 1056893)) (node (node (lf 81605370723245044522893318) (lf 134148203511841) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1548349) (lf 1098989367538040868) (lf 1548349) (lf 1548349)) (lf 14967038159) (lf 3227975)) (node (node (lf 119309428007049) (lf 1125974681821151240) (lf 119309428007049) (lf 119309428007049)) (node (lf 963883583378350274) (lf 115455700910148) (lf 963883583378350274) (lf 963883583378350274)) (lf 68726792233005) (lf 878287698908119056)) (node (node (lf 101166882300040) (lf 1098956382189453326) (lf 101166882300040) (lf 101166882300040)) (lf 8781650092566125265038) (lf 1684415537855774774) (lf 7526974222785304559632))) (node (node (node (lf 4764917767) (lf 7527046288075924013086) (lf 4764917767) (lf 4764917767)) (node (lf 846777897163571348) (lf 9224281846451064619030) (lf 846777897163571348) (lf 846777897163571348)) (lf 16711885013) (lf 3449251)) (node (node (lf 97316511015049) (lf 108858631045153) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228341791) (lf 1108015258624950308) (lf 4228341791) (lf 4228341791)) (lf 1777873) (lf 3342675)) (node (node (lf 119859250970780) (lf 765688905285795852) (lf 119859250970780) (lf 119859250970780)) (node (lf 1663051) (lf 1108016358136594500) (lf 1663051) (lf 1663051)) (lf 1648386740299874350) (lf 963877532842246168)) (node (node (lf 24741897609229) (lf 909808493555646484) (lf 24741897609229) (lf 24741897609229)) (lf 14027399313) (lf 1153058410315284664) (lf 8043492064049366286352))) (node (node (node (lf 1006739467) (lf 7527109338470707314718) (lf 1006739467) (lf 1006739467)) (node (lf 16577388695) (lf 1125993373518610468) (lf 16577388695) (lf 16577388695)) (lf 16846135515) (lf 3326231)) (node (node (lf 99516339658901) (lf 9002641686692668473352) (lf 99516339658901) (lf 99516339658901)) (node (lf 466977) (lf 1107978974740906026) (lf 466977) (lf 466977)) (lf 892965) (lf 3342703)) (node (node (lf 10551960982613844549654) (lf 7453286323483111211020) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 100344827939109294114897932) (lf 9224471024023693590598) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 111225898279995991730552880) (lf 900827138461597726)) (node (node (lf 11879702699) (lf 909808493555908628) (lf 11879702699) (lf 11879702699)) (lf 46734814781461) (lf 9372076526007534436538) (lf 6862900447727854010392))) (node (node (node (lf 1155085) (lf 81368424128532) (lf 1155085) (lf 1155085)) (node (lf 11585104751533025091626) (lf 130849266237476) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 14832853197) (lf 3260715)) (node (node (lf 84023517546408279848181766) (lf 74773770305544) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1728707) (lf 1098976173398753330) (lf 1728707) (lf 1728707)) (lf 15906726091) (lf 3219847)) (node (node (lf 29140078370853) (lf 675618013994729486) (lf 29140078370853) (lf 29140078370853)) (lf 61028197556239) (lf 16309182643) (lf 1144031966183538774)) (node (node (lf 11879702701) (lf 801723200399769622) (lf 11879702701) (lf 11879702701)) (lf 65427317907539) (lf 2089087) (lf 7600770212876601507868)))) (node (node (node (node (lf 4630585349) (lf 8855274910680699322396) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 909809593067536406) (lf 1482805) (lf 1482805)) (lf 9076770979996205891734) (lf 2105597)) (node (node (lf 96217938927759) (lf 97861098684449) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107757) (lf 1062964968028782628) (lf 8389107757) (lf 8389107757)) (lf 14966972575) (lf 3408201)) (node (node (lf 7969822190145161560200) (lf 909801898499457032) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1646665) (lf 1108000964973576260) (lf 1646665) (lf 1646665)) (lf 1135039063399416012) (lf 878297594512916496)) (node (node (lf 1342097980676988938) (lf 6272568606372032331796) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 5436465169) (lf 140204444672183) (lf 8043483056850111528976))) (node (node (node (lf 79791760605864921497911300) (lf 8043555122140730982430) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65424633258007) (lf 1125982378402840598) (lf 65424633258007) (lf 65424633258007)) (lf 16711884953) (lf 3424519)) (node (node (lf 7674566190327676371080) (lf 945866977925742625) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819325111) (lf 1126030756914511908) (lf 12819325111) (lf 12819325111)) (lf 1990887) (lf 3490139)) (node (node (lf 10478164998020239958036) (lf 909804095509135372) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1486237360156401674) (lf 1126035154961088580) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 140203907735759) (lf 900827138327379996)) (node (node (lf 130304007577771) (lf 1071938082556903444) (lf 130304007577771) (lf 130304007577771)) (lf 1522263958689046546) (lf 69827377979483) (lf 6346382606463792283672))) (node (node (node (lf 5033287691) (lf 9371873829932193398836) (lf 5033287691) (lf 5033287691)) (node (lf 12416639145) (lf 945853783786012708) (lf 12416639145) (lf 12416639145)) (lf 138003407855819) (lf 3490077)) (node (node (lf 98966516727957) (lf 675614713312362504) (lf 98966516727957) (lf 98966516727957)) (node (lf 1564857) (lf 1098971775352242218) (lf 1564857) (lf 1564857)) (lf 16577847527) (lf 3506545)) (node (node (lf 12819095695) (lf 76972793823244) (lf 12819095695) (lf 12819095695)) (node (lf 130306155323533) (lf 1126010965705162826) (lf 130306155323533) (lf 130306155323533)) (lf 9445818464107209818288) (lf 1135014319756378152)) (node (node (lf 12819226795) (lf 1098959680724041748) (lf 12819226795) (lf 12819226795)) (lf 102762974726248130400518164) (lf 114852675792889672121417788) (lf 8043492068447412797464))) (node (node (node (lf 86321394720907) (lf 801723200399745046) (lf 86321394720907) (lf 86321394720907)) (node (lf 138001394393259) (lf 909835981346619428) (lf 138001394393259) (lf 138001394393259)) (lf 16980353237) (lf 3195187)) (node (node (lf 118209782210711) (lf 1107960283042971656) (lf 118209782210711) (lf 118209782210711)) (node (lf 4899512325) (lf 1062958370958917700) (lf 4899512325) (lf 4899512325)) (lf 16040943787) (lf 3342715)) (node (node (lf 10773132750418941878276) (lf 78069889269774) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 131405666967751) (lf 68727329169461) (lf 6346364587667236257808)) (node (node (lf 11879686313) (lf 945838390623109142) (lf 11879686313) (lf 11879686313)) (lf 65426780905495) (lf 115457138711704186097745982) (lf 9371657643955939688476))))) (node (node (node (node (node (lf 90117) (lf 7600833263271384809500) (lf 90117) (lf 90117)) (node (lf 16174686353) (lf 1107967979624366102) (lf 16174686353) (lf 16174686353)) (lf 135804250415255) (lf 140204578824383)) (node (node (lf 774704907479523466) (lf 8657600548) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 138001528610987) (lf 1098987168514752548) (lf 138001528610987) (lf 138001528610987)) (lf 6376087583) (lf 3424565)) (node (node (lf 1253401) (lf 891787497708224520) (lf 1253401) (lf 1253401)) (node (lf 47834058006599) (lf 945866977925742660) (lf 47834058006599) (lf 47834058006599)) (lf 1941613) (lf 3506557)) (node (node (lf 15436529838) (lf 1062927584633061390) (lf 15436529838) (lf 15436529838)) (lf 131405532717199) (lf 1135043461982863540) (lf 9297843639466133225488))) (node (node (node (lf 4630683653) (lf 7600815249972386922526) (lf 4630683653) (lf 4630683653)) (node (lf 93091568025198314593222676) (lf 1098960780235669526) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 5973385289) (lf 3219847)) (node (node (lf 927837190414786698) (lf 10805379140) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16980091067) (lf 129749620686884) (lf 16980091067) (lf 16980091067)) (lf 663585) (lf 3293515)) (node (node (lf 14698127499) (lf 666609713080860684) (lf 14698127499) (lf 14698127499)) (node (lf 99135754527527676485861384) (lf 135247849914436) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1957999) (lf 878287699444989976)) (node (node (lf 837765199746654346) (lf 675621314945531924) (lf 837765199746654346) (lf 837765199746654346)) (lf 14027448521) (lf 9372063017957162926262) (lf 6420178585559972954128))) (node (node (node (lf 110512261243017) (lf 7527055295275178770462) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819292339) (lf 909820588183601188) (lf 12819292339) (lf 12819292339)) (lf 52232909905995) (lf 3244303)) (node (node (lf 3422724115) (lf 1126029657402867745) (lf 3422724115) (lf 3422724115)) (node (lf 12819292319) (lf 891806189405896746) (lf 12819292319) (lf 12819292319)) (lf 133056612319426) (lf 3490145)) (node (node (lf 14832345237) (lf 1098955282677268492) (lf 14832345237) (lf 14832345237)) (node (lf 8634058123378647646346) (lf 1071965570348154950) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 9372026984762366017742) (lf 1080971123422527516)) (node (node (lf 130304812884109) (lf 801722102096216084) (lf 130304812884109) (lf 130304812884109)) (lf 1089988771796639938) (lf 1702429936633724986) (lf 7600761203478323494936))) (node (node (node (lf 13624254603) (lf 76970377617420) (lf 13624254603) (lf 13624254603)) (node (lf 16711622837) (lf 1107983372787269668) (lf 16711622837) (lf 16711622837)) (lf 1810525) (lf 3408169)) (node (node (lf 1237015) (lf 9224047651573859532808) (lf 1237015) (lf 1237015)) (node (lf 2105533) (lf 97863514751026) (lf 2105533) (lf 2105533)) (lf 1892551) (lf 3309943)) (node (node (lf 270365) (lf 1125976880844406796) (lf 270365) (lf 270365)) (node (lf 1062970472298815628) (lf 1108019656671527016) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 16443662547) (lf 927848737702264884)) (node (node (lf 16040583343) (lf 8781541973183208931348) (lf 16040583343) (lf 16040583343)) (lf 134704738771093) (lf 139105067180253) (lf 9371873814539030609944)))) (node (node (node (node (lf 155659) (lf 7600842270470639566876) (lf 155659) (lf 155659)) (node (lf 1378133375436873746) (lf 8781415873493153955862) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 135804116164759) (lf 9445881521099197104318)) (node (node (lf 43433863553039) (lf 10805379108) (lf 43433863553039) (lf 43433863553039)) (node (lf 16845856947) (lf 111057654333476) (lf 16845856947) (lf 16845856947)) (lf 14967070927) (lf 3350935)) (node (node (lf 119307280507029) (lf 1071931485487398920) (lf 119307280507029) (lf 119307280507029)) (node (lf 1468220762355195910) (lf 1098989367538040900) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 68727060930605) (lf 3506559)) (node (node (lf 89464347826477860678565896) (lf 1125977980355772430) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8781650092566125297862) (lf 2023543) (lf 6420169578360718196752))) (node (node (node (lf 4764803079) (lf 6641602572536254922782) (lf 4764803079) (lf 4764803079)) (node (lf 134702859460787) (lf 8781541974282720559126) (lf 134702859460787) (lf 134702859460787)) (lf 16711885015) (lf 3318163)) (node (node (lf 82209907429036952849055752) (lf 137447141310497) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12684992669) (lf 137447141605412) (lf 12684992669) (lf 12684992669)) (lf 1827025) (lf 3227987)) (node (node (lf 14698373279) (lf 675616914483101708) (lf 14698373279) (lf 14698373279)) (node (lf 114362699792520) (lf 1108015258624950340) (lf 114362699792520) (lf 114362699792520)) (lf 69826438094895) (lf 878297595049787416)) (node (node (lf 1053944579064422538) (lf 801722100888141844) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 16174948557) (lf 113643749955258445950812216) (lf 7526983229984559317008))) (node (node (node (lf 109962438312073) (lf 7600869293167915466782) (lf 109962438312073) (lf 109962438312073)) (node (lf 135801968418967) (lf 1071950177184858148) (lf 135801968418967) (lf 135801968418967)) (lf 138003542139091) (lf 3211543)) (node (node (lf 5570453523) (lf 630578717038575624) (lf 5570453523) (lf 5570453523)) (node (lf 17114325151) (lf 1062942977796112426) (lf 17114325151) (lf 17114325151)) (lf 860197) (lf 3260783)) (node (node (lf 8117414157133615890572) (lf 7305676342096147333132) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 59928551710789) (lf 9076870049835984470086) (lf 59928551710789) (lf 59928551710789)) (lf 9372026984762097385646) (lf 878296495940796446)) (node (node (lf 1062952877965025420) (lf 801722104512135188) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 48933972369429) (lf 9372081034555501002938) (lf 6346391613663047041048))) (node (node (node (lf 1400971) (lf 78067741761550) (lf 1400971) (lf 1400971)) (node (lf 34638576115755) (lf 115454224400420) (lf 34638576115755) (lf 34638576115755)) (lf 6241820701) (lf 3162411)) (node (node (lf 47832447049751) (lf 891787497707962376) (lf 47832447049751) (lf 47832447049751)) (node (lf 9445588753034933305504) (lf 1107983372787417138) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 66527500509225) (lf 3449251)) (node (node (lf 1319069) (lf 5534689832924518449166) (lf 1319069) (lf 1319069)) (lf 44535523106831) (lf 16577880243) (lf 963886881576763476)) (node (node (lf 3288702993) (lf 1125981278891212820) (lf 3288702993) (lf 3288702993)) (lf 1098999269653364884) (lf 9445872513900345000124) (lf 6641539521041959993372)))) (node (node (node (node (lf 872488965) (lf 7379535384781250838556) (lf 872488965) (lf 872488965)) (node (lf 133053122248883) (lf 801723204023762966) (lf 133053122248883) (lf 133053122248883)) (lf 9076798002144061571270) (lf 1056889)) (node (node (lf 87420906365067) (lf 137447141048353) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094124085) (lf 1107996566926999588) (lf 4094124085) (lf 4094124085)) (lf 17114587351) (lf 3260743)) (node (node (lf 6789122479188201341064) (lf 8781541966586139164680) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1035941177416278210) (lf 1062964968028782660) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 139104396091565) (lf 878288798419763216)) (node (node (lf 1400875) (lf 1107963581578412046) (lf 1400875) (lf 1400875)) (lf 8781650092016033906830) (lf 136905775538359) (lf 7600761199080276983824))) (node (node (node (lf 9666409158693288476679) (lf 7600833264370896437278) (lf 9666409158693288476679) (lf 9666409158693288476679)) (node (lf 1098981675520925874) (lf 9224317875248083648534) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 14564368537) (lf 3482023)) (node (node (lf 114908697059465) (lf 1062958370958917665) (lf 114908697059465) (lf 114908697059465)) (node (lf 8523341883) (lf 1126029657402867748) (lf 8523341883) (lf 8523341883)) (lf 1777825) (lf 3391829)) (node (node (lf 119859250954378) (lf 801717702841630732) (lf 119859250954378) (lf 119859250954378)) (node (lf 50033081294923) (lf 1126030756914511940) (lf 50033081294923) (lf 50033081294923)) (lf 132507192090831) (lf 1135014318682636312)) (node (node (lf 59926403964965) (lf 945837291111481364) (lf 59926403964965) (lf 59926403964965)) (lf 16174948497) (lf 1153058410315055288) (lf 8855148803294062952464))) (node (node (node (lf 2885787659) (lf 7822257243650597011486) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925142) (lf 97861098684452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 122610245066955) (lf 3408153)) (node (node (lf 117108525703317) (lf 639585916293333000) (lf 117108525703317) (lf 117108525703317)) (node (lf 1056825) (lf 1125993373518823466) (lf 1056825) (lf 1056825)) (lf 958533) (lf 3375473)) (node (node (lf 10551960982613844549646) (lf 891789696731480076) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 130306155323595) (lf 9224480031222948347974) (lf 130306155323595) (lf 130306155323595)) (lf 111225898279994892218925104) (lf 918841536971112478)) (node (node (lf 97318524510351) (lf 945837291111743508) (lf 97318524510351) (lf 97318524510351)) (lf 64327135158293) (lf 2072701) (lf 7379409281792660979736))) (node (node (node (lf 24740957921293) (lf 945837291111456788) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685107379) (lf 134148203773988) (lf 12685107379) (lf 12685107379)) (lf 16980353243) (lf 3309867)) (node (node (lf 84023517546408279781031942) (lf 1062924286098178056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 46734412161093) (lf 909835981346619460) (lf 46734412161093) (lf 46734412161093)) (lf 15906726059) (lf 3244411)) (node (node (lf 3557138469) (lf 675618016410648590) (lf 3557138469) (lf 3557138469)) (lf 52232104501263) (lf 2007157) (lf 5756068777307456864272)) (node (node (lf 11879702697) (lf 82467935780886) (lf 11879702697) (lf 11879702697)) (lf 65426781003847) (lf 69827243729007) (lf 7822131141761518780444)))) (node (node (node (node (lf 1409392645) (lf 6346436652957855711262) (lf 1409392645) (lf 1409392645)) (node (lf 29140480991253) (lf 945838390623371286) (lf 29140480991253) (lf 29140480991253)) (lf 9076798002144061472918) (lf 2105593)) (node (node (lf 113811198713999) (lf 945853783786012705) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107741) (lf 1071972167417741348) (lf 8389107741) (lf 8389107741)) (lf 17114587295) (lf 3490121)) (node (node (lf 10671595659) (lf 9224281838754483224584) (lf 10671595659) (lf 10671595659)) (node (lf 40136939708425) (lf 1126015363751493700) (lf 40136939708425) (lf 40136939708425)) (lf 1135039063399415980) (lf 878300893047848976)) (node (node (lf 1342104577746755594) (lf 6567716511551922028564) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 5436448841) (lf 140204310192311) (lf 8855139796094808195088))) (node (node (node (lf 79791760605869319544422404) (lf 8855211861385427648542) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12416639155) (lf 9224443976037650251798) (lf 12416639155) (lf 12416639155)) (lf 9150562459341049888920) (lf 3211529)) (node (node (lf 7674638256168252850316) (lf 1062964968028782625) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325103) (lf 1108019656671526948) (lf 12819325103) (lf 12819325103)) (lf 1892547) (lf 3539291)) (node (node (lf 10478164998020239958028) (lf 945832893064970252) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1486237360290619402) (lf 909835983359918150) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 140203907735727) (lf 927848736091652124)) (node (node (lf 103915460059277) (lf 1098959680723779604) (lf 103915460059277) (lf 103915460059277)) (lf 1522266157712302098) (lf 69827377979451) (lf 6420169582758764707864))) (node (node (node (lf 5033517067) (lf 9371873840927309676616) (lf 5033517067) (lf 5033517067)) (node (lf 12416639129) (lf 97863514603556) (lf 12416639129) (lf 12416639129)) (lf 14698569931) (lf 3359007)) (node (node (lf 116558702772373) (lf 675614715459846152) (lf 116558702772373) (lf 116558702772373)) (node (lf 1564849) (lf 9076861027243566923818) (lf 1564849) (lf 1564849)) (lf 16040911047) (lf 3539313)) (node (node (lf 14966579343) (lf 1062926485121695756) (lf 14966579343) (lf 14966579343)) (node (lf 130306960629901) (lf 1062964968028962898) (lf 130306960629901) (lf 130306960629901)) (lf 1153054011731607728) (lf 927848737165393964)) (node (node (lf 11745452175) (lf 1107966880113000468) (lf 11745452175) (lf 11745452175)) (lf 119311307530389) (lf 114852675792886373586534460) (lf 8855148807692109463576))) (node (node (node (lf 95117487743115) (lf 945838390623084566) (lf 95117487743115) (lf 95117487743115)) (node (lf 16845873339) (lf 945864778902454308) (lf 16845873339) (lf 16845873339)) (lf 14832803997) (lf 3227955)) (node (node (lf 100066162573463) (lf 1125974681820889096) (lf 100066162573463) (lf 100066162573463)) (node (lf 5704884293) (lf 1071965570347876420) (lf 5704884293) (lf 5704884293)) (lf 16846250187) (lf 3375485)) (node (node (lf 12282355881) (lf 891790796242845710) (lf 12282355881) (lf 12282355881)) (lf 131405666967695) (lf 7852433461) (lf 6420151563962208682000)) (node (node (lf 11879686289) (lf 82470351699990) (lf 11879686289) (lf 11879686289)) (lf 119311441748167) (lf 140204578889967) (lf 6420223628153316507676))))) (node (node (node (node (node (lf 155653) (lf 7895981168451274506268) (lf 155653) (lf 155653)) (node (lf 1466419) (lf 1125982378402283542) (lf 1466419) (lf 1466419)) (lf 122609976631495) (lf 9445881521099734106334)) (node (node (lf 918820095555379338) (lf 17247535140) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16845889723) (lf 1107994367903711268) (lf 16845889723) (lf 16845889723)) (lf 6376054863) (lf 3473723)) (node (node (lf 13745439023113) (lf 909801896486141960) (lf 13745439023113) (lf 13745439023113)) (node (lf 47834057990151) (lf 111057654333508) (lf 47834057990151) (lf 47834057990151)) (lf 7584194637) (lf 3539325)) (node (node (lf 1384489) (lf 1071934784022020110) (lf 1384489) (lf 1384489)) (lf 131406606491847) (lf 1117027414004367540) (lf 5829873768000938803216))) (node (node (node (lf 4630814725) (lf 7895963155152276619294) (lf 4630814725) (lf 4630814725)) (node (lf 101716973740181) (lf 1107967979624628246) (lf 101716973740181) (lf 101716973740181)) (lf 5973385241) (lf 3227907)) (node (node (lf 927837191354310794) (lf 17247830084) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685058221) (lf 130849266532388) (lf 12685058221) (lf 12685058221)) (lf 106390194915959185433296928) (lf 3342667)) (node (node (lf 14698373277) (lf 666609715228344332) (lf 14698373277) (lf 14698373277)) (node (lf 114912455614601) (lf 137447141605444) (lf 114912455614601) (lf 114912455614601)) (lf 69826572574799) (lf 878288798956634136)) (node (node (lf 1053944579064430763) (lf 8707538824106122330132) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 16174948559) (lf 9372058511608756486326) (lf 6641539514444890226704))) (node (node (node (lf 92369178460297) (lf 7822203200455068467230) (lf 92369178460297) (lf 92369178460297)) (node (lf 105015642841239) (lf 945849385739436068) (lf 105015642841239) (lf 105015642841239)) (lf 67626341195859) (lf 3260687)) (node (node (lf 5570207763) (lf 1126030756914511905) (lf 5570207763) (lf 5570207763)) (node (lf 17114325175) (lf 909820588183814186) (lf 17114325175) (lf 17114325175)) (lf 893033) (lf 3514795)) (node (node (lf 12684861581) (lf 1107962482066227212) (lf 12684861581) (lf 12684861581)) (node (lf 8634058124478159274122) (lf 1107994367903989830) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 9372026984762366017710) (lf 1135014318951071772)) (node (node (lf 846773498580123788) (lf 7305712375291212873748) (lf 846773498580123788) (lf 846773498580123788)) (lf 1089990970819895490) (lf 140204578660539) (lf 7895909108658213191704))) (node (node (node (lf 1171595) (lf 891789696731193356) (lf 1171595) (lf 1171595)) (node (lf 12416524441) (lf 1125997771565187108) (lf 12416524441) (lf 12416524441)) (lf 6241869909) (lf 3424553)) (node (node (lf 30238650343447) (lf 765686706262540296) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515697) (lf 1062947375842623538) (lf 1515697) (lf 1515697)) (lf 8121098345) (lf 3342711)) (node (node (lf 270361) (lf 8781541968785162420236) (lf 270361) (lf 270361)) (node (lf 1695823) (lf 1126034055449444456) (lf 1695823) (lf 1695823)) (lf 16443662515) (lf 1135017070347386952)) (node (node (lf 16040452239) (lf 9076689878363098628116) (lf 16040452239) (lf 16040452239)) (lf 1098999269854716114) (lf 139105067180221) (lf 6198817663272125448220)))) (node (node (node (node (lf 1161938600137375748) (lf 7895990175650529263644) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 102816619602099) (lf 801723201607843862) (lf 102816619602099) (lf 102816619602099)) (lf 135804653068487) (lf 9445881518900173848766)) (node (node (lf 81604190059559036492267526) (lf 17247830052) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16845856939) (lf 1062960569982205988) (lf 16845856939) (lf 16845856939)) (lf 17114587355) (lf 3547567)) (node (node (lf 101715094446217) (lf 1098953083654275080) (lf 101715094446217) (lf 101715094446217)) (node (lf 1468220762757849094) (lf 1107996566926999620) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 62129722466349) (lf 3539327)) (node (node (lf 11879653513) (lf 78072305451022) (lf 11879653513) (lf 11879653513)) (lf 8781587041621250719886) (lf 1684415537923154006) (lf 6862891436130552741904))) (node (node (node (lf 1543626759) (lf 6862963501421172195358) (lf 1543626759) (lf 1543626759)) (node (lf 134702322573461) (lf 9076689879462610255894) (lf 134702322573461) (lf 134702322573461)) (lf 14564384921) (lf 3326211)) (node (node (lf 79724190736521) (lf 137447611514948) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091053) (lf 1071986461069115428) (lf 16980091053) (lf 16980091053)) (lf 1810649) (lf 3277139)) (node (node (lf 102265185861770) (lf 7453160222693544607756) (lf 102265185861770) (lf 102265185861770)) (node (lf 118760746303624) (lf 1126029657402867780) (lf 118760746303624) (lf 118760746303624)) (lf 1648386740367253582) (lf 878300893584719896)) (node (node (lf 1417261) (lf 81368424153108) (lf 1417261) (lf 1417261)) (lf 14027432081) (lf 113643749955257345633878072) (lf 7822131135164449013776))) (node (node (node (lf 900812294652559497) (lf 7896017198347805163550) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819292311) (lf 1098971775351734308) (lf 12819292311) (lf 12819292311)) (lf 14832853203) (lf 3277079)) (node (node (lf 1220629) (lf 630578719186059272) (lf 1220629) (lf 1220629)) (node (lf 516129) (lf 1071950177185071146) (lf 516129) (lf 516129)) (lf 958573) (lf 3285391)) (node (node (lf 1302559) (lf 9076563773175485513740) (lf 1302559) (lf 1302559)) (node (lf 42336231399437) (lf 9224444002425929318470) (lf 42336231399437) (lf 42336231399437)) (lf 9372022478413690945710) (lf 878297595452440606)) (node (node (lf 1433647) (lf 9076599806370551054356) (lf 1433647) (lf 1433647)) (lf 51132995624981) (lf 9372081034554964132026) (lf 6420178589958019465240))) (node (node (node (lf 1663115) (lf 891790796242821134) (lf 1663115) (lf 1663115)) (node (lf 67623924949035) (lf 6979878948) (lf 67623924949035) (lf 67623924949035)) (lf 8389369885) (lf 3195179)) (node (node (lf 84023517438318590189256710) (lf 909801896485879816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1630403) (lf 1125997771565334578) (lf 1630403) (lf 1630403)) (lf 16040960235) (lf 3473785)) (node (node (lf 1319065) (lf 666610812592488462) (lf 1319065) (lf 1319065)) (lf 61028197556295) (lf 16846315731) (lf 1135023667417153620)) (node (node (lf 7583703081) (lf 9224443974938138624020) (lf 7583703081) (lf 7583703081)) (lf 1098999269854716052) (lf 9445872513899808129212) (lf 7379409283991684235292)))) (node (node (node (node (lf 1409359877) (lf 7600896313666168111132) (lf 1409359877) (lf 1409359877)) (node (lf 133053390684339) (lf 9224173760060007530518) (lf 133053390684339) (lf 133053390684339)) (lf 8191327264458147414166) (lf 1056881)) (node (node (lf 96216999387275) (lf 93463052107809) (lf 96216999387275) (lf 96216999387275)) (node (lf 8389107765) (lf 1126010965704917028) (lf 8389107765) (lf 8389107765)) (lf 14967038111) (lf 3293511)) (node (node (lf 7969822190145161576596) (lf 9076689871766028861448) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1035945575462789314) (lf 1071972167417741380) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 132507057627309) (lf 878294295977984016)) (node (node (lf 32438747504683) (lf 1125977980356329486) (lf 32438747504683) (lf 32438747504683)) (lf 5436465225) (lf 140204444672231) (lf 7822122127965194256400))) (node (node (node (lf 1122313) (lf 7822194193255813709854) (lf 1122313) (lf 1122313)) (node (lf 1098981675520925844) (lf 1062931982680129558) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 16711885001) (lf 3514795)) (node (node (lf 97316510998665) (lf 1071965570347876385) (lf 97316510998665) (lf 97316510998665)) (node (lf 8523341879) (lf 1099009158747635748) (lf 8523341879) (lf 8523341879)) (lf 9445732885817342951584) (lf 3424597)) (node (node (lf 119859250970762) (lf 76970377641996) (lf 119859250970762) (lf 119859250970762)) (node (lf 1486237360290627659) (lf 1108019656671526980) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 140203907735783) (lf 878288799225069596)) (node (node (lf 59926403964941) (lf 81370840072212) (lf 59926403964941) (lf 59926403964941)) (lf 1728595) (lf 1153058410180837560) (lf 9297870661063897497616))) (node (node (node (lf 5033271307) (lf 9297996769550045495326) (lf 5033271307) (lf 5033271307)) (node (lf 8120639541) (lf 891810587452260388) (lf 8120639541) (lf 8120639541)) (lf 14967070931) (lf 3391773)) (node (node (lf 117110136316053) (lf 666607514057605128) (lf 117110136316053) (lf 117110136316053)) (node (lf 401441) (lf 891806191687614506) (lf 401441) (lf 401441)) (lf 958501) (lf 3441009)) (node (node (lf 10671546511) (lf 909804095509397516) (lf 10671546511) (lf 10671546511)) (node (lf 130306960629963) (lf 945866979402203210) (lf 130306960629963) (lf 130306960629963)) (lf 132507192107217) (lf 954870333990141982)) (node (node (lf 11879702671) (lf 81370840334356) (lf 11879702671) (lf 11879702671)) (lf 64327135043605) (lf 114852675792889672658419804) (lf 7526983234382605828120))) (node (node (node (lf 81000833945388945089052676) (lf 1098959680723755028) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 138001394393267) (lf 135247849619492) (lf 138001394393267) (lf 138001394393267)) (lf 14832853149) (lf 3326251)) (node (node (lf 100615985504407) (lf 1071931485487136776) (lf 100615985504407) (lf 100615985504407)) (node (lf 5167980613) (lf 945864778902454340) (lf 5167980613) (lf 5167980613)) (lf 16846282987) (lf 3277179)) (node (node (lf 3020201989) (lf 765690004797423630) (lf 3020201989) (lf 3020201989)) (lf 61028197523471) (lf 68727597867061) (lf 5829855753602429288464)) (node (node (lf 11879702673) (lf 891795194289356822) (lf 11879702673) (lf 11879702673)) (lf 47834326425623) (lf 69826975227999) (lf 8855148809891132719132)))) (node (node (node (node (lf 2483134469) (lf 6420223629252828135454) (lf 2483134469) (lf 2483134469)) (node (lf 64324987412517) (lf 82470351962134) (lf 64324987412517) (lf 64324987412517)) (lf 9076798001593970114710) (lf 2105585)) (node (node (lf 113811198828687) (lf 111055641018401) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107381) (lf 1098993765584617508) (lf 12685107381) (lf 12685107381)) (lf 778273) (lf 3195211)) (node (node (lf 12550660253) (lf 1125974681821446152) (lf 12550660253) (lf 12550660253)) (node (lf 57730333745223) (lf 129749620686916) (lf 57730333745223) (lf 57730333745223)) (lf 1080994218401956012) (lf 878304191582781456)) (node (node (lf 1342104577880973322) (lf 675621312529612820) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 7583965257) (lf 9372063017957968363702) (lf 9371648630159615164432))) (node (node (node (lf 92919001391241) (lf 9297933719155262193694) (lf 92919001391241) (lf 92919001391241)) (node (lf 101717107957911) (lf 9224480004834669281302) (lf 101717107957911) (lf 101717107957911)) (lf 1794139) (lf 3178765)) (node (node (lf 7674638256168252850312) (lf 1098993765584617505) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819325087) (lf 1126034055449444388) (lf 12819325087) (lf 12819325087)) (lf 1990891) (lf 3318163)) (node (node (lf 85837127663781805736230924) (lf 76972793561100) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 120410416455883) (lf 8781560015069509140550) (lf 120410416455883) (lf 120410416455883)) (lf 132507191861423) (lf 954870333855924252)) (node (node (lf 130304812884139) (lf 1107966880112738324) (lf 130304812884139) (lf 130304812884139)) (lf 1522266157846519826) (lf 68727731871803) (lf 6862891440528599253016))) (node (node (node (lf 9597722763) (lf 9371909873022863589454) (lf 9597722763) (lf 9597722763)) (node (lf 16711622839) (lf 1062947375842476068) (lf 16711622839) (lf 16711622839)) (lf 16846119123) (lf 3490079)) (node (node (lf 116560313385109) (lf 7453160220494521352200) (lf 116560313385109) (lf 116560313385109)) (node (lf 2105535) (lf 891810587452407858) (lf 2105535) (lf 2105535)) (lf 1958119) (lf 3211639)) (node (node (lf 8191210140627843072142) (lf 1071933684510654476) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 990906280989769868) (lf 1071986461069115496) (lf 990906280989769868) (lf 990906280989769868)) (lf 1153054011597390000) (lf 963877534184423468)) (node (node (lf 16040452267) (lf 1125981278890917908) (lf 16040452267) (lf 16040452267)) (lf 134705007206611) (lf 139105067245805) (lf 9150296712871999160344))) (node (node (node (lf 95118293082253) (lf 97859890610209) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819325107) (lf 108858631045156) (lf 12819325107) (lf 12819325107)) (lf 16980353229) (lf 3277107)) (node (node (lf 117658348617879) (lf 765686708007419912) (lf 117658348617879) (lf 117658348617879)) (node (lf 5167947781) (lf 1098987168514752580) (lf 5167947781) (lf 5167947781)) (lf 16846250155) (lf 3391869)) (node (node (lf 12215238824) (lf 909805195020763150) (lf 12215238824) (lf 12215238824)) (lf 122609439695047) (lf 136905641074869) (lf 6641512492847125954576)) (node (node (lf 16174686381) (lf 1062931982679572502) (lf 16174686381) (lf 16174686381)) (lf 119311441748119) (lf 140204578889951) (lf 7600815248872875294748))))) (node (node (node (node (node (lf 90119) (lf 8855211860285916020764) (lf 90119) (lf 90119)) (node (lf 1378131176279400466) (lf 765694404588814358) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 135804116164807) (lf 9445881521099734106302)) (node (node (lf 918828891648401546) (lf 108856349065249) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12550824107) (lf 1126008766681628708) (lf 12550824107) (lf 12550824107)) (lf 8523603999) (lf 3506491)) (node (node (lf 84628054252200188107194376) (lf 945830694041976840) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1468220762757857351) (lf 1062960569982206020) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 7584194605) (lf 3383707)) (node (node (lf 10920724719606218129416) (lf 1098956382188896270) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 122609439662223) (lf 1135041812513849524) (lf 6198808649475800924176))) (node (node (node (lf 1006706695) (lf 8043537107742221467678) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025331) (lf 1125982378402545686) (lf 134702591025331) (lf 134702591025331)) (lf 14564384981) (lf 3260675)) (node (node (lf 1187857) (lf 129749620391969) (lf 1187857) (lf 1187857)) (node (lf 12685058205) (lf 134148204068900) (lf 12685058205) (lf 12685058205)) (lf 1827037) (lf 3391821)) (node (node (lf 12550660235) (lf 7453151215494289850380) (lf 12550660235) (lf 12550660235)) (node (lf 119310502125705) (lf 1071986461069115460) (lf 119310502125705) (lf 119310502125705)) (lf 69826572574767) (lf 878294296514854936)) (node (node (lf 1053937981860438154) (lf 8781325800401094754324) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 14027448465) (lf 2039929) (lf 6862900443329807499280))) (node (node (node (lf 109961364504713) (lf 6862999530218191224862) (lf 109961364504713) (lf 109961364504713)) (node (lf 12282388631) (lf 93465468026916) (lf 12282388631) (lf 12282388631)) (lf 67626072694859) (lf 3293455)) (node (node (lf 3422740499) (lf 1126034055449444385) (lf 3422740499) (lf 3422740499)) (node (lf 12819226783) (lf 945849385739649066) (lf 12819226783) (lf 12819226783)) (lf 958569) (lf 3211631)) (node (node (lf 14832345229) (lf 1125976880844144652) (lf 14832345229) (lf 14832345229)) (node (lf 1679437) (lf 1126008766681907270) (lf 1679437) (lf 1679437)) (lf 8855513644349823500462) (lf 1144021518205829148)) (node (node (lf 1062946280693907596) (lf 7453286327881157722132) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1089990970954113218) (lf 9372081034555501134042) (lf 8043483061248158040088))) (node (node (node (lf 11476787339) (lf 945832893064945676) (lf 11476787339) (lf 11476787339)) (node (lf 16711622809) (lf 108856349327396) (lf 16711622809) (lf 16711622809)) (lf 6241869901) (lf 3506473)) (node (node (lf 30238650327059) (lf 801715503818375176) (lf 30238650327059) (lf 30238650327059)) (node (lf 2105529) (lf 1071954575231582258) (lf 2105529) (lf 2105529)) (lf 66528037642281) (lf 3408249)) (node (node (lf 270353) (lf 9224281840953506480140) (lf 270353) (lf 270353)) (lf 44535523139655) (lf 16846348531) (lf 963883583041880142)) (node (node (lf 8781505959783715651726) (lf 9224263830953043476500) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 990910679573217428) (lf 139104664527037) (lf 6346391615862070296604)))) (node (node (node (node (lf 1597579) (lf 8855220867485170778140) (lf 1597579) (lf 1597579)) (node (lf 133602945179827) (lf 7453286328980669349910) (lf 133602945179827) (lf 133602945179827)) (lf 135804653068439) (lf 1056895)) (node (node (lf 81605370723237347941498886) (lf 129749620129825) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9224227824150620029098) (lf 1071967769371164708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 14967070879) (lf 3211591)) (node (node (lf 119307280490633) (lf 1107960283043233800) (lf 119307280490633) (lf 119307280490633)) (node (lf 118211393167559) (lf 1126010965704917060) (lf 118211393167559) (lf 118211393167559)) (lf 7315497005) (lf 878285499884830736)) (node (node (lf 12416524425) (lf 1098956382189158414) (lf 12416524425) (lf 12416524425)) (lf 8781650092566125297806) (lf 1684412239320891446) (lf 7379400270195359711248))) (node (node (node (lf 4764852231) (lf 7379472335485979164702) (lf 4764852231) (lf 4764852231)) (node (lf 134702859460757) (lf 9224263832052555104278) (lf 134702859460757) (lf 134702859460757)) (lf 14564368585) (lf 3350935)) (node (node (lf 97316511015053) (lf 909835981346619425) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091037) (lf 1099008059235991588) (lf 16980091037) (lf 16980091037)) (lf 1810641) (lf 3293523)) (node (node (lf 119857371906186) (lf 8781325796003048243212) (lf 119857371906186) (lf 119857371906186)) (node (lf 118761216090248) (lf 1099009158747635780) (lf 118761216090248) (lf 118761216090248)) (lf 1648379043718479918) (lf 878304192119652376)) (node (node (lf 33538124898341) (lf 891794094777729044) (lf 33538124898341) (lf 33538124898341)) (lf 16174948553) (lf 136905775554777) (lf 7895918111459421437968))) (node (node (node (lf 1138699) (lf 7379535385880762466334) (lf 1138699) (lf 1138699)) (node (lf 16577454263) (lf 1107978974740693028) (lf 16577454263) (lf 16577454263)) (lf 14832853195) (lf 3293463)) (node (node (lf 46731190542357) (lf 7453115184498247565320) (lf 46731190542357) (lf 46731190542357)) (node (lf 499745) (lf 1098971775351947306) (lf 499745) (lf 499745)) (lf 892997) (lf 3309935)) (node (node (lf 34636696838159) (lf 801717704049704972) (lf 34636696838159) (lf 34636696838159)) (node (lf 59928551710733) (lf 9076897071433748742214) (lf 59928551710733) (lf 59928551710733)) (lf 1974385) (lf 878304192522305566)) (node (node (lf 61026049810447) (lf 9224173758960495902740) (lf 61026049810447) (lf 61026049810447)) (lf 64327135158341) (lf 9298289549712696230074) (lf 6641539518842936737816))) (node (node (node (lf 13624500363) (lf 81366276644884) (lf 13624500363) (lf 13624500363)) (node (lf 11585104751533025091634) (lf 129749620391972) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 14832853205) (lf 3244331)) (node (node (lf 84023517546404981246148614) (lf 945830694041714696) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1663171) (lf 945853785262669874) (lf 1663171) (lf 1663171)) (lf 16846266603) (lf 3187075)) (node (node (lf 1319057) (lf 675618011847245838) (lf 1319057) (lf 1319057)) (lf 43435743043599) (lf 16846315699) (lf 1135024766928781398)) (node (node (lf 7583703057) (lf 765694402843934742) (lf 7583703057) (lf 7583703057)) (lf 1761367) (lf 9445872510601273245884) (lf 7526983236581629083676)))) (node (node (node (node (lf 2483101701) (lf 7896044218846057807900) (lf 2483101701) (lf 2483101701)) (node (lf 133053390700723) (lf 891795194289618966) (lf 133053390700723) (lf 133053390700723)) (lf 9076798002144061571222) (lf 2105599)) (node (node (lf 113809185431691) (lf 93465468026913) (lf 113809185431691) (lf 113809185431691)) (node (lf 4094009373) (lf 115455700910116) (lf 4094009373) (lf 4094009373)) (lf 17114587343) (lf 3342663)) (node (node (lf 7969822190145161576584) (lf 9224263824355973709832) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1035945575865442498) (lf 1098993765584617540) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 139104127393965) (lf 878296495001272336)) (node (node (lf 32438613270539) (lf 675621310382129172) (lf 32438613270539) (lf 32438613270539)) (lf 7583965263) (lf 140204444672215) (lf 7895909104260166680592))) (node (node (node (lf 40134926016521) (lf 7895981169550786134046) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499191) (lf 1071939182069088278) (lf 1499191) (lf 1499191)) (lf 14564270233) (lf 3547567)) (node (node (lf 114908697043081) (lf 1126008766681628705) (lf 114908697043081) (lf 114908697043081)) (node (lf 8523341855) (lf 1108016358136594468) (lf 8523341855) (lf 8523341855)) (lf 1925351) (lf 3359067)) (node (node (lf 1286173) (lf 891789696731217932) (lf 1286173) (lf 1286173)) (node (lf 1486230763086635018) (lf 1126034055449444420) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 132507192058063) (lf 878296495806578716)) (node (node (lf 97318390292621) (lf 1062930883167944724) (lf 97318390292621) (lf 97318390292621)) (lf 50033618231379) (lf 2056315) (lf 5829873772398985314328))) (node (node (node (lf 2885804043) (lf 9371873817837565493278) (lf 2885804043) (lf 2885804043)) (node (lf 12416639157) (lf 909824986230177828) (lf 12416639157) (lf 12416639157)) (lf 16846151899) (lf 3473693)) (node (node (lf 117110136348821) (lf 666607516205088776) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564861) (lf 8781541985277836836906) (lf 1564861) (lf 1564861)) (lf 565285) (lf 3457393)) (node (node (lf 14966579351) (lf 945832893065232396) (lf 14966579351) (lf 14966579351)) (node (lf 130305886871693) (lf 1062960569982451786) (lf 130305886871693) (lf 130305886871693)) (lf 132507192107185) (lf 1135014319085289502)) (node (node (lf 16040468655) (lf 1071938082557165588) (lf 16040468655) (lf 16040468655)) (lf 102762974726248130400632852) (lf 114852675792889672658288700) (lf 7600770210677578252312))) (node (node (node (lf 81000834017446539126980612) (lf 82465788272662) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685107371) (lf 137447141310500) (lf 12685107371) (lf 12685107371)) (lf 14832804045) (lf 3162419)) (node (node (lf 118209782161559) (lf 1098953083654012936) (lf 118209782161559) (lf 118209782161559)) (node (lf 5704851525) (lf 108858631045188) (lf 5704851525) (lf 5704851525)) (lf 16040943819) (lf 3309947)) (node (node (lf 3557072901) (lf 801718802353258510) (lf 3557072901) (lf 3557072901)) (lf 114912858300615) (lf 8121131061) (lf 6198790635077291409424)) (node (node (lf 16174686383) (lf 909809593067274262) (lf 16174686383) (lf 16174686383)) (lf 65426781003799) (lf 115457138711704186634616894) (lf 9150296715071022415900)))) (node (node (node (node (lf 4630618117) (lf 6862945487022662680606) (lf 4630618117) (lf 4630618117)) (node (lf 64324987412501) (lf 1062931982679834646) (lf 64324987412501) (lf 64324987412501)) (lf 1777753) (lf 3162371)) (node (node (lf 783713206245908618) (lf 111059332055108) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685107373) (lf 1108000964973576228) (lf 12685107373) (lf 12685107373)) (lf 761889) (lf 3244363)) (node (node (lf 14698143901) (lf 639588115316588556) (lf 14698143901) (lf 14698143901)) (node (lf 57729259986953) (lf 130849266532420) (lf 57729259986953) (lf 57729259986953)) (lf 1135037413930401964) (lf 963877532305375248)) (node (node (lf 129204361732267) (lf 7305586274501646270484) (lf 129204361732267) (lf 129204361732267)) (lf 7583965201) (lf 9372063017957968232630) (lf 6198817656675055681552))) (node (node (node (lf 110511187435657) (lf 6641611579735509680158) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416639127) (lf 93463052107812) (lf 12416639127) (lf 12416639127)) (lf 51133398278219) (lf 3244301)) (node (node (lf 7674638256168252833928) (lf 1126015363751493665) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325179) (lf 1126035154961088548) (lf 17114325179) (lf 17114325179)) (lf 1925315) (lf 3408225)) (node (node (lf 10537312397) (lf 1062926485121433612) (lf 10537312397) (lf 10537312397)) (node (lf 8043708269824413548682) (lf 9224281872839343685702) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140203773452495) (lf 963877533110681628)) (node (node (lf 130303739125901) (lf 1125981278890655764) (lf 130303739125901) (lf 130303739125901)) (lf 120410953392339) (lf 69827243499579) (lf 7379400274593406222360))) (node (node (node (lf 1155211) (lf 639588115115261964) (lf 1155211) (lf 1155211)) (node (lf 12416622761) (lf 1071954575231434788) (lf 12416622761) (lf 12416622761)) (lf 16846119115) (lf 3522847)) (node (node (lf 116560313417877) (lf 7748308125674411048968) (lf 116560313417877) (lf 116560313417877)) (node (lf 1548473) (lf 909824986230325298) (lf 1548473) (lf 1548473)) (lf 16577781959) (lf 3252619)) (node (node (lf 1318945) (lf 1098955282677530636) (lf 1318945) (lf 1318945)) (node (lf 1062963875027697804) (lf 1099008059235991656) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16577896691) (lf 1135014320024813612)) (node (node (lf 105015105904783) (lf 7453376399873705295892) (lf 105015105904783) (lf 105015105904783)) (lf 121510330785941) (lf 139105067245789) (lf 9297870665461944008728))) (node (node (node (lf 112710479126669) (lf 4563697697) (lf 112710479126669) (lf 112710479126669)) (node (lf 138001528610995) (lf 1062958370958917668) (lf 138001528610995) (lf 138001528610995)) (lf 14832738461) (lf 3309875)) (node (node (lf 117659959230615) (lf 7453286321284087955464) (lf 117659959230615) (lf 117659959230615)) (node (lf 5704818693) (lf 1107994367903711300) (lf 5704818693) (lf 5704818693)) (lf 15772246187) (lf 3416479)) (node (node (lf 15436464296) (lf 945833992576598030) (lf 15436464296) (lf 15436464296)) (lf 131405532717255) (lf 139104664330421) (lf 6862873421732043227152)) (node (node (lf 11879653521) (lf 1071939182068531222) (lf 11879653521) (lf 11879653521)) (lf 135804250415303) (lf 140204578889919) (lf 7895963154052764991516))))))
set_option maxRecDepth 524288 in
private def p20644 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x59c05545538c2a154a2ebc6110bad176e30885da8bab18442ea45d98c221762344c68d0d111a6e36286b88d171b1434d465d8d8a1972310c68b0c411a0634586808ca31a2c328464f8d7a193a019c6eb006518fe37f86a68c771c1c35b46398dbe18fa316c6f10c75129636084a48c3f1afc25240338c7200ca006c61f00191886316800c873b1884006415182c205420a9c16102a507b61ce81ec8c2f185c60c46198c3230525b3c16f183d22960b78c108c3b0bc4606461b8c2a229205fc16f017d02e60b780b8817b05bc05e40bb82de02ea1a0c2ef068105760b4815c8ab718742ad45598c3a15621e1c2f107850f0617883c0878f18545b3431585da0c52188c2ed06210c4e1768312878b0bc41e2434585e20f1a0b6c2ef068904660b68118822b05b408a433f85de0cfa1a1c2ef068517be30c85ee8b6b186c2da460d8c2e18322d9c61b0b6516c630d85b08c17185c30546098c2e1822303c6170c0d181630b86048bdb18642f645eb8c3217aa2f4c6190bd1314e0308c52865b05bc19640f782da03da5d4c06f17511996375866498cf082c33e819a96af132c2688b56976b082c0ce867d976a19f2632c1550141318e02e80ad010d31860aa8bf098bf0f2421e83ba98bb131454c4c5b815a027a5bec06516f90e4e1f984470726001c0048c598676315e5d783bc87270fcc223839300162e4a5bbc4c909961314537439387e6111c5bb438d872612ac1c64c0b80ce302a62ac56d09851bde0178b768d47170c37b86a298a713cc0df81a898a301bc1778010989f00bc1ba8b92989b01ac0ed8b7c8c4f189c0064c4b83b6060a624cbd1042d311e0358c4585e20042621c0a9011d31065b686788c8f1af43234c3f87f20c32312c625001930f622d834498770c342c786e18d261b3636686e08deb1b3437a4c39861a30de5b6866c986b0c3429786c90d2130c6618830c985f30bc34846c98dbe1b22619cb85067530c634885f3185f1b7c3648530985b06c40cd4c2b848e0402614c3f50062308a5cfc5c3173e0ef2613c155020130961fc8c228ceb19d42e1868b0df1308e186868f801a1a3c378862097ab1bc45ea4c218be614c25bec15501491b1e37886c68967016c5be41ed8c2a07b42748552829712cc25682a70295307e0fd80ba983b14bc19b8c1b96f61b3a60cc48d0c19305e2498412821b043406e432d8766080c05e432b865612c41964c15855e17b2609c3a908e212d22a8c6150aa130461d880ba82d705ac0a54c0d8ad60f1a32fc29b0bb103de07b825b1819196e276854c852f0544224865b0cbd04f60b1829700e604f2607c56305e20f841e24c0d885a0452605c1db035530260308010820f033c23581068e07018c008464988da192432c85da8c6b11b414d86348cb31c0c3628658980f157c2614c0589e20d8a5b5c2ed0ac62daa31bc6370cbd04e60b18138980704a4008410782ca041a369c13f01b51aee03480108d6b03dc08b4649853604f214ac575052918ce31986488cb718dc35d46358bb61c0c31a86590271194e36987070cb5152e2a586b4820f041c329813c9803164433c86dd8de21b72377c3b90dde081a5ffc10901fd19562238bf28ca7195437f86528daf18cc36b46698c6e19a25fec06d0021062e26b818a914b07bc1cf8552852b0a542ed46fd8dfe1bf2446c88d09ae22922a5c6eb0e0115262a584b70a912fee033801097f301ac0084bf78ade0a2c10b4bf580b20cda5f9c26d1713032c5c44bf180ca04d25f7c3bd0d5b003435686cd0c4d2fb6145812c97d7136c18b4bdf835a2f7a5f4c409062d2f9e032801097cb111c1dd4be383f2064218bc2ed062d2f365e6813c97c304840084bdf80be021a5e5c4a517960f625eec12300212f4e0b5847517a52f6e0b582a105720baa5ecc56109852f5e02f801097ab1a3c1854bd3891612d25e4c61d1791157630e855c8b470bb4008459f8b3e12e42d14bd1898200425e7c05f01051ba6136820a8c6318c43744bcd894a195437f86be97971afc359c6ff0d651b0e31a86c30949192e378864a910b221444082ea97930ebc2ae4bc789de147a5e2c27f048615bc10b4bc38fbe15d43ee4bc183f20a940e246838dd61a0a5dfc56709852ef627e84c297770a941194bb989c6130a5dbc2a503f20baa089c16d02252ece06c8bb301bd2e361de8b8d0c952ed63668670976710cc08b4b7d866e2df40cd411782da045a320c6410de21a725d8c4bb00212ebe34f86aa8def1af437b4bad89b6130a5d5c4ff09852e9e27c8ba68c871b7c3214ba985de13fc1a24ba789b2130a311c68f0c461a7419b4ba58bf613642d24ba389fa0a240d54ba189ea130a5cfc6ab0de71b7c3794b9d924608b44a1464d8d9a193234ac6bd0d292e6e11b810097330cec5cbcb7d033918be31786748c5719cc314c00d0c5618a25b9cb7306112e56378864097270ef45c8c30d171f1a3c5c6c6f10d511a7e36f869e8cd7198433546af8d7a1aba5c5c6cd0d592e261de820b0ddf1abc35e867e8cc31bbc330463d8dde18f25c3c6cd0cf92e16006869f0dbe18925c1c0ad00ba028a5c0c05b06712dfe5bd833a96fb19cc5bdc6bd0d452de61b68b7786762dd61868b7396da1a725b8c05d00212dbe339819c96db1bc4347466f8dbe19ba5b5c409078d2da61b6830c96cf0e740f684e90aa1) (ReplayFast.packedGroup 6 0x5aa0e3c1c705c207226bbc02f06de308a6bac04b008a10a41d884b4883b0bb41778539074a0e2a20cc41d095210626b9c429082535c624d815c9adf10bc21383149adb129c257838e9ad70b14249859b0c19353e18b85470a9213d46884ca79a9e329c2ad4bc99792329c2ae4d698dfa198a378c4dd0de1359e6a7855b076601225dfc4e1177d359612681829ac70fd41dc4d61811e190c34883089abf0cbc18a4bcd89ba2f3204dc1f5013602ea6aec48d0b8a18226adc4ff05820ae45cb4d59892e0b143044d5789fe35245d48313062e304e2448c129913111c64441a789f2069a6aac28d0265354e23f816a9aa3109c20d4d4f875e156a6a6c4dd03ca060a6a5c41101fd352603783409a8f111c1de436187420e3a1afc361095e0d7a6a2c4970c15150624b85409a87099407d4d4189c6060a69fc105007534f62238c589a63019c0ed84f909ba34c46054d3b83560a7c0d34c138852304a69cc37106751b2e36686ca99c713f40ee8ce29a5f138c697459399a2164c2614d37837a09e613c81a89a5f05fc69781aa9a6b06fc6784d3380de13fc2718b971a6305fc697c1a7057209640b74d2d835605bc0d340f9858603e424a815c8c830dc419d864101212e6627f8b9882df07e414f82ea82d305bc0b48d2b83b6027a694c0570c41349e2b883c29a4b348c1d2855b07160e341018499013d348e1d2853d03ee156a690c4e30625347e25b8d1d8a3e146c1d5855a8ca303cc18686510d2d346e2138d19892212d25e6c5450a9a2f340bf4d17899226d268ac4590685344e2b782148b5715bc1094417882e0f8408a457581ea045212ac2550aea16aa688c493058a166c30445ed855a145c2f64d0f8872099c08c4d0d885210dc07f4d0b88720452684c1dd19cd341e2388477078932c6120818085bb0b746584c6985ba31a261fc2dd187d304e16e8c1297a70b745e9461585ba18525edc2dd17b512d616e84b485d70b7417541b98372069a682c02f0611340e21e836502d9340635783ba99ff06d466c4cfd8ada2ef232bc4fd051a06a2319c6330cad1bb636b86ec99f71bcc337819b0a221702632c06518c933e627e8ce299ef01ac09a4cf584da2ed2679c409068933c6030808699df017c09f808899db015c0474ceb827e037a5cfc5f3173d191e3238090973301bc0d44b9780de06aa446c36f005e2dcc5fa458d8be61632442c05b172e339216ec2dd1119143e02d8b9885c7016c17142e9851a314a173c4ed09850b8e287833685bb0ba417382e305ba132426588848ceb19d40ce4ce989e6130a673c4f3037e01840d34b8386ca2e0a66ec1ad19b9187e37e861e96ff2dfc3394ce580b60cda671c06b051a06aa670c33d08c118e6028863899bf0a1c0d54cdd868e1482384c6d70e11336e278806306ae0d0266cc0530331335e0298cd584da319a669c02b1989150e27685428a8315043064cd184ba16ca667c1f517ae02ea666c0bb017207fc0254ccb83ee1562664c1e703e60602663c56d08ba0f12662c68f0611330e05280a103ea02fa385c1cd0e1514161b68504998305640f080a4997f0fdc63d4cbd86e2073c2824cbb885a0462283c6c90d3e19bc02d8371039e141c0cc469b8c56066a343c26f08921a6c3434cb988ba324265bc239018e082a65ac2f117ad32ce1788be699630a940f882ea995f136c1894c9b8ba217242398c9a995b15842bf85ce995718ac0cc44cd899e13342628b20995303ec2168412994f0e941894c19835a30622e6c203014501de0da80768a1f1734352450d846e082a283c3370a1a14ba282c05b0a0e1414287852f0332329631786d0994706440be4ca186da109264fcb870c4d235646a8019002a26b246ac8e90046235263dc0c118f532762e785c9058a185a64dc2a90bdd32660cd867d0411325e01189aa890710f41a38b80852f120c14b4c9587be0f12649c43d07de32462b68344991f02bc041462386da188c5b44c8d85161afa645c3a50ab1322619d8baf0775321e2f885908c8f191c3394c858d5a0ee2283c05b0a0d320e2628a6c8a0f0cdc60e86a50a0e173631781988b97173425e85ca990313145524c7f839e0662183c36d060d31f636686a68cbb197434346c38ade183e27a82ed17590ad62c7858d0c1e0ad436185f898d330fc6344b75805e0dbc5ba833698f7041400a802918f303bc326862698ef009c3144c758c5219fc1034c738d4a0cda638c155013d31be0c1817f02b231b612c825298d7017c0a28082987f09ec61f4c698ac213d42e885cf0c0617841754c3f850a0baa61ec43901b9307e24082af02d53066134819a8dcf1b9c37e85d6982b0b0c0ae4c1180620c2a5dbc4c5176d30361f983f713e92f560658a52979b0e94100855c976f13442678a6c8e1708dc0c1470787de0d9418b46ff805218a2378c1e502fd177e2b085df0b9d18e601380a90026189431c80768dd715bc12382168dbf091c5fb46c38d861c2a362c56f05160852360cbd507391ade01786b68d7f017c09f81328d7b0bb45eb46b9869e0cda35bc36f06191a9e2c883bd0be210f42e8429782c20a5a346c163179919260b18648884b00c461f4107884a041a31ac1630c69197e0368c3c8c27184432f42958c260a5230ac25f176d16b630985ac8277058c09d45f78c1e17da2fcc60f0bf116ae30985aa8157)) (q (ReplayFast.packedGroup 6 0x135c744c4c914b53a1e2648a369d0b15942614d1f897217746c885c91a3e0b6c30b46758be619d2741c1ad0d351be637c85c286af17741ab4bbd859618321f3c56117790d5e2c385831a060f9a0dfc1bf06ae1472734c4c91cd13a062698aba9cff135c73ec4c9155139ee2648aaa9cf313245234bd989de2f62725c5dd1c96364267ac05319e939de2ee85869c6f111c6c48e37077939d6014810501dd39ce21e8d9095b3134c56c4e7189a639be2648aa69cdb13244c04e6b89922a2a733c4cf1ccd39a62678aa29ccf135c55146ff80321bfa732c4d7089f132454b437d839e06721bbc37706fa12d41aa844f06852f7e0538bde9cc7016c64fc26d193d398629585c29cbf111c136850e9cbb016c19d4e5b888e346e02c8d1a87cf10c41f34e5999a2161272bc4930c15315627a8c549cab189c32680f29ca71b346c44e5183ba13e469746378c6e1c32727c4fd03552e862b78ba09c9b35f416e4e4b8b8e392615f860c9a7f00a469f4e4783b634ba2e9c5d30432161a2d3c5a70b05391611f8dcc9c872e540484e41803e24ea71fc2371a810d6e1ac835a881b06cc0cc4387881a0e1c18b46138cb2184a71ec45f0685373e0e881d91b9d38ee01488d2995706cc6554e39815a0212655c02d039e32aa71bc6af0dc538d61ff8e33864e0c52609c16d18260d02718c02d1a51304e19e8d21182636fa717c2391b111bde1b786f69c5b09b40ce46898d1209c2715c0310d1e30425b9cb73066d38a6012801f1271389e71089349c3f007c70f4e258632012a711c5fb0ba1388600e801b1359387e0118922971f30445c78d629c3b24c400f8a3e9c370aac0d44e19808a22940254e17831219a436d4e1583ba36ca709c3f90472194264bc025192d384622f816c9c1f19cc0cd4c35839e0dd461a4e0d8c860242705c18304b205fa704c5f10a612e465c883b89c0f09040c14e0587e60c2a701c1db1b6538060bf818304b206426ffc02b06360c22600c23918011be634086f89be300c46f84dfd851206a26fdc4a7095e0e2a6fcc17b0226011246fc02b0062237a6fbc1f505d537d600b802111ad37ce1fa8031061937c61fa8b911ac51ab601886ad1ac530461fa8c109bdf08ec0c14ded83ba060a21bc3f30619044e0898115086e01226f5c42707cd37a625384ad0829379e0db81a886b70d6c25a4de587de36fa6f1c233054e036a684c3571a12336a044c2a7054a022417082a7054a02f40414de18192377e1fa8031172518ce01886329bbb35f41194ddb85820b726ecc24f03c6060a044c089075a020a6ebc2b905d537560c18c6d02fd374e15c8dd29b1f0b5c17082df04a6363a6e9c2bb1a8134660b68d931a31350e11f8d430301374615d81829b9f0bac1208dcc87db129c25483ec9b9b063c0c04dcb8bd614826e4c25b0229021e04282ab010d34d60a282ea837701840dd41c3838607041754d098916342469a83a70721371e0ee817e9ac703246b14dc58492084a68ac24704250f961f2843301b1340e237847706850cd61a583348077040c01d4459861a340c1de43fd88b234541fe816c9b5f10f46e143eb850e08521f4c411062909e61f584ad07d106ee0dd82789a0f032c6834d79857235e26bbc0591aed191e02b8646882f10b420b4651806219426a7c4db1a9d34be6978d4080ef014c03b4b7580b22dd2324c29b0c9107a60f48dae9a6734cc6a046358c2218d26c3c46d1b0d370e2b883448aeb096c2ba4d319a62353269bc4fd1a6d345627d8d1482d3019c0b44d2b80ce34aa5d2c567174937061438cf699bf01ac66f465f85e2197a309c46d0c25366e1558d9a8b6b10c42da4dbf89c60c5a20ec4970839077e16581de9ae30b2c6b84dbd89c60c5232bc06b0cad342e1338d0a9abb0afc6ae45ed88fa17b25cbc4ff172d36ee2b882168c33120430c4bab85de2eaa6dcc43d07de0d126dbc3a701752ee61768bb884f313f413c4db589ba075c0c14db389c209440c14db18aca16126d7c5290aa136ae2af8daa8e0b138426145418b9e172c2b385408d131a243824dad805a30ca6d5c4d905cd0e0e1c182b09b1317cc2c8406389e2018c1ab834298af030c6c44633818e18a2055c63301551bf662b833885c70dc40e782e28dcf1bf42ec461d8dce16b22cdc56b042e166c30e4da984922fda6d3c1f10395177e23885de9b4b36944dd83d114e536961e783d31359357e139821491370cbc1d783a90a4121ee1d18d5e90f321ec06580c910f121ee43d80c71135368e25d8be68fdb058c0b381610f0a00fc3f64da1891210526cfc26101aa10cc08c4d9d83b605fa297c1cf0a5d352627f8d489b3702046a945b584c615f42da4beb97d6304c6574d9984a235321d1c31507460c5a6cbc2a50461365615681f10389191e323819c9b270d0c1d0816c9b2313bc2b085dd0b9d346e01383711865341e33d86ab04120eec10c83c901bd077e24d860883a7077c0e982ea8cbb085412b821687fb0e842b68d070ada324468d83c487b70f6c1fe83c0856313dc0b64153856209c432e81529b1f06440c04d8d87ee2e7a6c5c3f71711362610d82089b0f0a6c2eb4d858aca084a64fcc9f0415360e2b782750b9136060c7804d1aff096c0c0409b874e026a088c18f022201326bec25f04ae06026bdc4bd054a0aa428f4d7985d609cc12941c988ea) (q (ReplayFast.packedGroup 6 0x6840b0816504aa058c3db889502ce072c3ba425d84aa22540d0816702c205943ba81630f6e13f40e542558a22059c0d0816102ca1dd40af889502c61edc29387d703ea1f44250849f05a20b3c28184f318a606a413b825d04ae09643ee87c904aa16dc13887df1786187427387db0a76359a12ac16102ca1f3c3ee81670eea026c0b187b70942127c16885130fbe2f0c14a87010c6216b412a84e70b161f6c29d86068a270aac24085ed0bd605ac09a8d4901ba1234763451182ce06840b081650eea057c44a81630f6e149c3eb81f50fa2128c25082d505a21f84288850309e6314c0d482770556097412b82590fba1f3c3e485590b76120428985eb0fb615cc27385530dda16b22ddc16102ca09643e4825d0fba095c27981670eea128424f82d1059e1f7c5e185bb0c3a231c27585830aca1f4c25c88a5047e31b22acc16502c2140c3e8849f059e0b342db82710fbe1a2414a427182ca058428184a305aa0b3c16685130fb6139c2a98edd04e114460b2816103421f8444a81630f6e059c3ba87d70fa214440e5c1cb035114460b3816102ca1dd40fa81630f6e13f427c819f0c321f2c3ef85bb1186144428587d50fb60eb42ac47d78356068c27981cb8556072a293c16502c605843db82db05820ae416287cd0356393c3e887e109e613e430c87df0b76231429585270fae322c3ed41a1912a068416082b900d606ac438c4bf0021068644a806b03411fae12984e102fd09de0d581a903ea0aac17541a1912a00440d0815f04ee096c0b1816702c212ec25f87350e2621c40a08df684ef042412d82c30fd60574035848f002212ec25f887103a20bac0a08277026521c6696817e8fd70b0c084825b0fd5068612d81a1058615d407a84a902ba1fae3f587f3897e2fea3f5cc0b066e0a1c12941a184b6058c0b081a11d961fac77843b387663b323f7c30311611fae23d87eb00c202d403e801117b612fc0d447eb82d601ac1508011097e386a23ec2f3076e22820d0c16103421d545fc41a1834201ac622835f86be228443983d511790d7e1af887107a622a21afc3cf07a221d20d0c16302c20d7c23e87eb0e6a00440b181610fe61fbc3f682f302ce1e14170806f00c2019c0d0889d10c602ec15282a9069e0ecc29088a68fd711f415382af0b0e16242af843919a111f61af847d19e206840b5848100d62f442c341a182c6059c0b087850e6a1fb43f987ef0fd600f417980110fca21c443f821b02e222643f381a11dd533c60b1816100c233c439a801099e3096c1af8cf117b633da678c1b7016a33c267bc06108fa314c5e8816702c2161c30c80110cae072c389447d82be096c67b8565041a3bcc23e806118a63b8c30c85811a16091400882eb097e379a779c16302c23bc639a8bf899ef096c118447d839233da1afc16302ce05841af806100221cd403f871286bf31440b1816106be13cc76583ad06ba11fc23e873517f62d9c766851a9d97059c0b0871317f1225e15582eb03f207ec0224895912a132444b4bc382ca05845e187ce9bb708346e18d0301ae04c4099806501f1375e153816a87bb0f7476546b584b61ad25d1c2571bad0e5e12b83971bb62e8a771c4fd051201840dd8de71dc62e8a0b9c17304113bbe0f18d649ddb09440c04eeb8aca0852774c46f091a12d206ac0d502293b9e27e85d09dcb30341fa8a849dc70b041754d038ae20f12669cd0319a53b6e205824b02013b4611d8d431db63b42770c69d1dbf1b1c6104edd8dae1a125c6cb8d01e5386e0358e1b02593b6e11e826101f5072e0fd807d03953b6609682c3042d3b5e2b882129dab072c27981aa9da715ac10b4ed18972084a767c28700d6068a766c20301753b2e2b183c49d930b040fb82ea868712e425b8343078a0d1423b8cd3884e346261ec31f19a5161661e85849d8f0f842304ec580aa0d3419c4ec38872099c2d94ec1827e04ba75fc12d091e04ca621c64318851bd606486f49d7b137c5544e9b80a224c2749c6970d6211626e7c4e11b9d0dde03683768def016437b4c35805e30d2356c0cb0d5934fe00a8d3e87fb13ec1fe46498c22192219bc067066d38d62708e9a99fb0bc467e4e0789c2381a710c4df1c6937b626e8dec9bfb007c7104de780c2379a6e2c5691b890e5e27e8dfc83d30e5c0f44e3d80da38f2708c06d1c2134c60358e9287d3137c1f4416982d234c275dc4cf1d393ae609f812c9d6f024421e82691d653ad621e81349d67053409a4eb1899224f2757c019004a3ab626488f09d570774754c4dd02fd31b66258d9d18160cdc15c8c6c979308045e44ea78ac2391e2778bb88d7705a40338e468b8f17742e3433789c2076c0b48e071b3a076c74d8d2c860f0bbc35d400786da0c1c5b482f5000e0cda5e3c5dd178d3a9626b8ea3899227ea1abc4fb06ad3a862ee851a86af15841ab4e9f846e05f273bc5611ced38f627d8e3c9c2313ec70846f5974e00c41fa86f519093a7674e8a4909fe2a3274ec4f309e2290a74dc24f03c2060a74cc4c914f9377e223836d1bbd2e9e17f82f9171d1bd617b8e2a8ba7157c5d345c1970e1bd410485d30b811c162af87049a1334240314d8b8472362a74bc5dd0a313a5626989ba837f13cc0df4e9389e606f413b81a89d23134c26b8a608cd719ac0bc4e8f892618121bbc4f106ed3a361fb8c849d17) (ReplayFast.packedGroup 6 0x67c03c80f101ee046c089801081a303440a5857482270bbc25f851b0a3e11fc1d5835c81ef0a5444781b110d101f601e80f504b60b0c08e807d05d609dc058850b02ba03442538dd680fb047407a825b05860b8415381410a1615d404c84b1017501e607882c302be01e412d807d016a34d203ec0f100f203d412d82c3033e057c0b3807d02ba04740a2813f16e21c74175811303f207cc38b81950e3101f6078807901ea12a409f8dc880f305940b38079015a0174138407981e20b0c0af80f7016a34d407880f700f201f407c816504ae09640088cb505da1cc439487270e5a05c44438889048208fc1fa8c0d1405068639481950e550526397801081ef03c4161819f02ca057c0b3825d008a1de40bd877b032a04743bf40f182ca03c40b080f700be1c9400840f782ce05840b280f10eea1c940cf819301ee04843e582950292050415082af054e1f443ef87cf032a1f340bd87c902e2223c4378bdd03920684449821f1b2222420a4c0f102c205943928be1033e03c40b08165032603dc09087cb02ce1dd4392815f0fa206543e6827704b238943e988a517ba2fc2090c2ab038903de0b3816102ca03c43ba819f03f607d43e587cd032a1f440b08165039603c60cf819302be096c07b813f0286050408480d101a603c401e82770a2205240e382db0a1604841af41c7833e03dc0788193027e0504288814902be096c13b803f01a6043c0a1816117b6149c1ab8559026a0eb45e980a5017503c607b80d102c2059c3d281ed0f6a034c3d685790e2604240a0813f019a067c0c981c717c203c43d081f90389071e0cf849f05a20b3c0b381610f3e071c3d0829502e2088c2ed41c784b6067c0c9849f05a20b3c0e281c705b607c428185db0e021a0c11082050fd507b607b80d10212050409f825b033e064c0b3816106c61c4c1ec87a103da010c5f08d95038a0b6c28541ed82ce05841b183d90f4203dc06987ad028204fc0cf81930946128401a87a9038a071c0fe81f90a06145c3d9879f03da1eac27486d905e61a2c19143d982ce05841b1871317c203c60b380f701a605843d680d10f4a1c4c084819f02ca08dc3d38195032e1e8c0bd879f02e221dc2c58bdd00ca1ec4435802d011a191432680f107de0edc1e0888886c703dc0698141028604fc12d819f0326057c0b0803f0a22052413b836302420d5c2934363833e0d7e2ac801105de048a1abc161024201b4289812309cd09de1608df6829300fc01e80d301a2050c09f80cd0326128c250849f02c200d42d6806d00ca0ecc40d882f106a20ac41d84e902920c8c34c86b30af60f620a4c2f31062048e1d6835c81ef16ec60f8123007e16ec224814901ee058423d816b05c20aac13b8837107a20bc03280bb076636dc1d6883b0a4220cc18888310a120c0c459414989021124091803f0b76067c0c980f702c205240b582ab05421d2c41b883d106a20b45ee83c1107211f41af83b70b7a0eb41ae8363117e01b41ab414981ee11fc23a8149078211f4288c1fb038911f60b08837105e11f441844818b76096c153814b022a091c1184449824600fc2dd825b033e11241538dd70296354c23d811502be05841188513048a083417581f50a211126091803f007a16ec07b819f02c200d42ec82a1090221244268847032a20fc04d884b062211222ecc123007e16ec0cf816102d6354c257847b0a261564007812100ca333c288c52709cf139c1798510890306b414a8161054212043ab882910aa2f740b8886f111e068410f826d112236444494481854206b414a849f05aa0b4416781610902207c0b8886f0342087c2ed87010cca061a240c295093e0b5416882cf032a07242ec87010cca12040b8818689030584410881d104a026c188882308930c0c43281b1110d07260d6829502c209b42de81a102e21d245ee882683430a84447887d1abe12f4260851b17ba2fc41d941238b7603dc12d819f02ce058401a81230f46068415582a1055e0a9c3d387b502c2059c3d287a10e26127c16a82d1059e2f743d8817b0b7a1e7c0b88295030e35a42ec41a1858205840b387af02be05ac6a981c91d920bac23d84810f561ec43d981f10f5a0f043da85090341048e2dd819f02c2059c07b87af0e26127c167849d17c21e9c0ca858b0f4201b409182ab1b361ec40b587ab08f612043d683c10f6a0edc2de8867117211241a7863b0df617622ddc05f0b16096c2dd85ed028a067c0af8161016a2f6c17582c117ae1d3c0ca874c8bdb017c0b0827688fb20e423e88348b77059c0b0807d0e262f5a2d6c16104ee162c15581fb00fa07122c5c16702c21c4c008455982c200fc28985590b160bcc3a980108b171d5400845598ea20042293c84f032a2102289c863036221fa288c853032a2112285c7eb042a12e40bf44e7908606544284295836606d443042238e021a0c11142778e9600420d0c521076e22ea0cfc89500d6058c0b281a104aa0a540cf81a1112a057c08e827700fa21c40d4427785861f5c0fa8099114a004402584bf04b209da14ac1a102ca059c138c70f002109760228259112d09563918010833f067c0b281a102c605843db81cb8e4a2f820cfc8950342149c0b3816102ca1dd40b187b70fa21f5c288825504ba18643ef81cb09f2067c30587cb0956123466587d90fb616f428588c28397)))) (q (q (ReplayFast.packedGroup 6 0x1852168c15f09690b3e0af82ea859b111c37e42af97ee15bc1458237190e1742125c24b1da501a60348382852b01940ad8cc284ef01641b78275805e1a3c682427187e62dd212ec155184e096e07e825b023109561b28df2844713bc5df42218c5219fc65b421f880e32e20fdc36f17e907b61fa8bee83d30fdc5f741c989ee07220e5c62916dd07260368340838f13b45d641a7988618920d0c02117dd067e0ee81a6832f06c40cc418b805e18a20b8c0550d7100e60b88038831308dc1348dba830f0db45b9417b86e2073c61041718c5a0e720b3cb7f0331057e0af88810996228a0b1c3750619057e26b84c91115052e65d80fa822b049c0c182c705d503460688114829312346e141298bd217bc22584791a05049e0c081f3030503de0c681d502fd03c60eb817f0402353a06ac60d0c2e124c6e140d1885a10cc1e140b78866035205ac1ff017d02ce21384790969025e16082bb05b20b5c11a82310aca085a03ec2a90bd501ee13a8d1280f30bbc5fe403f82ce058c03c807b007e01f45f384bb0e2200f404c817e80fb00fc03c816302ce05843c2873500fa0254008407d82c2058c03c807b007e1fb40b38785016600f4058807d01ee1fc203ec16302c21cd40b38785012e004201fc07b00f2067c25182d502c6059c0b0803500fa00fc3c287ed007a0ecc3f287f509d202d43f88db7013607ec3f487e7016e199436a83c70aa6073c0da885e816f0b541688188816b13a40b3816102c61e140c982d505a202d43fc82c51c2e07a41e387e90a4607d40f340b589d2128c25082d505a214942a886d90db61a2c334818b064500fe03e807b00f2067c0c9849f05aa0b4416782cd093a058c0b38035058603d407c815d1ae212ac254848f093202dc068803f0f1e1c443cb87930f3a1e6402180110f0e049c3c685bf01e204a405a81f703ce148c2fc81890cd21c32094c4a305aa0b3424e85250aa21c242fc40d180f603d4161815d01f212646df84ab1ae201f403c819f02c6059c094803d076602ec5b380b503ea15240a480d10e76202c4018011032a049c40a40d1860603420a4c73f100a20340088195024e205a068c16310da22d40688525102104a605b807b01ea0b0c0ae80f9093236fc03c816302ce1e5c3f78792816f01ec07a82c302ba03e424c8dbf091e12ac6b88079033e058c0b380b7007a010c0bd87110f2e1e4c3ce87990f1e1e2c00883030a56049c03688b5115e1e342a48333032a08043c887890a2a157205bc07b01ea0b0c0ae84a901f212646df84ab00fa01e40cf816302ce02dc01f83290f1d03c63c6825b0fd6142c10280d50d0e0edc3ca403f807e02ec5b3873903ea20040088809032a049c40940b781f201ec07a82c302ba12646df84ab00fa01e40cf816302ce02dc3c387ff0ffa02ec18181f510da03443fd40b7863201ec07a82c302ba12ac03e8079033e058c0b384e9016a0ecc02440b58f361d0c05d8b67002207d44038127101e065440c409383ea152203ec07b00fa024c16180f509320572049c07d00f601e40b1816702c21e1439a87ed007a02dc05a87e5012613a427587f50fee156c29b84390a66164a049c16300f2058403d81670f0a00f43f6807d006a058c0b087e50e6a128c25082d505a2062433386650d161b54190830101261c0c1c6409382c605843f28523078e1fd429e853702fd01f603e816300f203c404940f782c605843f287e902fe13742ad87f50a5213a446040f181f21cfc5eb407d80fa01e404940d1839a073c75488b48127058c0b0873517ad01f61f78dbf00f6096c03c816302be059c16180f502ba35c4254848f0aea1afc5eb87470e221d0439d803f016a1ce41758c3f06060a8c45b85b90e8901ee03c807d02c605940b087b701f21f140b387730e46004404987b903f601ec05d8db7114a0eb43e183110f7e1f04181806d025222bc19987c6812705940b180790e4605843db819f00fa00440b3877301a20ec407880bb03ea024a078c16302ca01e43918bd681a305940b180790e4605843db819f0022012c0bd80938f76065409387bc80fb058c0b2807902c21edc0b387730126095203cc0f1058601e4153815f04ae0bac068811b04ee07ec0cf811d00fa0682068c07d01e20a9c0b28167033e0474161815f04ae0bac0e5889701ed01e603e807901e2067c24f82d505a20b3c0b28167006a03440a482a1055e065c0a5877d0ef21dfc3bb8783052a05c408f81870f02198c2de86e68297052c0a482a1038d065e0a581490542034403e80f1033e05940b3817b032e03da0a5c14905420b84068807d01e2067c0b281c902f6052a0e4c07d00f238620e3c0d100fa03c40e3819e832f024c0cb414b8236065a0a4c0f10392034403e82c3033e05940af811d05d6046c0a4814b03ea072e0f980448393034403e807901e2067c17282591c32047402281c78132024c0d0c165032f05240a5c1a1002103de3bd8779032a1dfa068c07d00f203c4161819f0326057c155889705ca071203ec07901e20b0c0af825b01ea0474068807d05560bac0c681f10a1501f607880790236057c03e816701ee1c5c00840f781e201e406882c304b603d408e811b02be01f40cf816701ee0abc1758011031a168c26082f10e361c7438a8049042a144c0cb8171063221e44308887111221dc00f8e2a81ef) (ReplayFast.packedGroup 6 0x7d4167426785e20bb420c842b1b42165c2e340898b2a2fdc09284bb178e13bc2ee851b0756158473b80890402156c39281830a761722044c5610bba16045e384ef0a360eac09282ed0652099c0444329886a0ca2133c04900960ecc21c835a8113049400782ef178e13bc2ee851b075615842c08e7704c6099c196864908e20d74044874b0461192609285dd0ac2160473b82631b220a7411880db027e044a2cac12509762f1c27785dd0a360eac2b085811cee098c25485950b4a16ca039c0730c9117f626b8a16824b13bc2b081250985165625485fc8a6b29ec2658b40824b13bc2ee85610b0204942e785c90b2a14d2092c5610bba1604277851b178e0eac09284391d86165432cc6590b8d04963ba82851cee0a742b085dd0b0213bc28d8263059e155c09287570b8d1dd61458e770ac217742c0829d04c608c23b9c55705d51d5e2ca85b30952392a32cc47108ae0b42092c12501b514d627785dd0a36357429a8d1e88a7371412484e108a506a6035828719be19640d443df889a0f7c1e0459b848e01940aa8ed1049e312413e82cf0c8a07540ff809e849f0504139812c8483093c12082ce8aff089c11582ce81ab117466386c505162fdc2bf8cad0b960b1427a859b01a91d5611683e101b91be637c8cb683d303240f4475386fa073c76f866c84c315a41a240b784c202da3a8c02b06360db4662474f89c605fa3a6c02b002618a23a5c13f179d1d262b782890429103602b840c8e8f0fcc5c94743802e31da39ac4a9095a338209bc13702611cc613d85c88e5f12ec6ec472d89760ae46e84601801e3afa2fec5fd0c0216cc172855a8e5739bc539453d899225a229bce8914a504ee29e813a8a5314a426885368e5315c412384530425105625584b1082916d621885b519a2084a2e3c56109de171a393c0c91bbd197e76b84538e4a36ea19fc06d08a612ac253865f180a0cfa2d0c5a10b3a0afc72b4725824e060c6be85f683d708a403d40ab83d602aa391c10901f505ae150816a8af303fc68785a0870b0e142bc471d88ee0b420b2c3f307710586064816502c200c41fa839d0c9603b238dc22d1b091c6621e86f68e2f138471a8127059d1c5626988f68e27382c5d9471183c235920f1c1e3179a0b140c1451d84a22e921d6c4d311a102f619680bd075a1472201c05d191d046607d840302311c3e3878023003e0064464470f8e1e235c00989248e1f006c00a88cc8e1b030461246db80b234e211ec56f0db5089611e82250421101e26f84070baf0d141e1c3c3062e0e8c245846f1ade0b422a5c4b1095a0d721ebc5d70a960f5a0dcc4f3037105be15d816e88670a74219470989160e84168470381920e72322c1d502f9136626c864486fb015c1be470186de341237dc2ef0e051b6e14482150db6085a0dfcce7037e348c66d46ef884a310465b46ed98fe0dd461b8d048dcf0dc41a68bf48db7095c5cb8b991ab60b72107c20d041e327236cc4e3030113ee27d85611771042e18a84e901fa042c19740b5813e02d405246d59aca093416380fa8763012c02283b106511ae66f180dc857b04bc15e81328d67042406d80dd0282046c119825701f51a3e2008e328d1708fc167468980da117c6aa4687889a3252341c3e1198d11f66e1847d1a0519a621283f90d261b347174667819230a2332c217042212f416a81a88cc7091c6a04659842a197416e43978ade01ac5fb839707d504f61008259059d02ae09e8073015519162fd84f50a8909fe13f85d1058a085a09dc46d053604ea31dc4b1085636f41c8463785ae0b840f3463189160e3a30ec37100b236b230cc5191b2a147230ac2b902dd0f9617883e501bd184e24684608c0f339402d8b848bf3158c1f083c28127080c049426784ce10e408b42bd857a0572155c05d18c60aac04242b180da0ac22fbc29d05760b3a2f7c4dd1bdd17b603583fc8a8313fc7088cf908be0a342a040b5874e02d22f4c3f3189d176e00c801f119517666008cb68b87170c0ce85f1039a196a2dec447019609b464483bb0d5619bc3798e61033916ee7408a748abb157453045b988ae173a2d6c4cb1345164e24a84128b17125407d841884d709ac243826d02a218dc2fb457986f20b422bac1b1003a18ac66c455d89a6294a1eacda514d62a741ea89b28ab307e428d4551819608222a4cb77154514f632c8d868a5314a45244537899e28fa299ca4d09a628fa295ca6f069a2a3209cc613027114a626b8aca8a4f132c501452588ba2fdc6ed86c48a2b0bc42b482510816040460183448a27055407e45119db6102c125812b1b85142e09782a1051d123e24784951b8514261438216836f06dc0e881a289d70dc4770833a89d3042407e44e7831a063c16744b58ace13d471144a3846e1ba2250c4270825127e06580d901b608641e486ee893b0c6c5c74481819601641b78d3c82bf057c72640b382be02ca23fc15f1d9111f60af8cd288f3057c68c434382be0d0a1cbc15f072d11260af8ee88867057c5d1411582be04521adc15f06b50ff60af8e5086ef057c1bb43d982be304a1e3c15f1b9d0e0e0af83fc8387057c0e1436382be2faa1afc15f1af10d5e0af8d7483a7057c0e9432182be34b20b7c15f02dd0c660af8d568623057c699430d82be34ba16ec15f05b90bce0af8c6885d7057c61f42d582be)) (q (ReplayFast.packedGroup 6 0x12f40b64353868a0f042b183ec86831b8c3278e74811301b404484f100da0ddc1a0408989e20d541a9808908f11c2613687528ddb158c17346bb81963162353c4e30bad1a361fa86f6868701b422d83428cb3132c4844649899627ca1bfc4d714090d8e0128e408563250c263893c83930dfc158837f06c60dfc0e4464187a2321231dcb1d098e2ca231ac635003a004c4744635926a005c46641b5836a06cc49a461f89ae2c6a0d1c2c105720b6c16b8ed50345185e11d8df88c2b13cc35d42ab815a0aaa309c22d1dd511b62688b5a827311b409c461187e61ada301c49101410f3e1e780c91d1917fe1b285ce8bef016431445cf839a2df22cec57f0b3902560258045012a07d445241298ade085c2e785cb09ea35aa03dc129055201ea2f0c18d0c89177e6888d59062d176e0648d3c845308a46af45d5805e0dd461c837c8b9b0dbc1c945c581960fcc749451787de1c62246c48d04250996132803d022d03ee01e80fa855b0ab428b8da68b7b019405245af89ce05fa2d5c05f1d71143e1b881cf0a1d16961ba84248b3b01ec2d5859984760b3a2cbc56f042e173c10a82a904ae0b3a2cac1df025a04d423a86128b0f133c4fe458584d21bba2c0c4d3154d15d6742854d89a62a722a5ca75099e2ac229fc2651afd14ee0c18e0b1c020b6c12944eb8c6e3802255c2d90321126e71f86e8892b1b745c586a680c7018c4ac449380b638b2218c5830b0e10c4668448d8e4a085a242c1d504821c5a23fc251020111ae02d85bc88d3014c2ba43e387c616120f1c4dd03c510d621a863a88c700c4386443980b21902215c05909d50a562558294883f03246c6441d81c63b9220ac06718d90b4e27782d287af0324715427f8ade09fa1dbc0570dd9065e02a8196876709f476c40f189ba03c21d5c0cb040d059e06681668733097c5f1433d8e6a0cf21c3c05718fd06de03081b686b300942ed419980b606621abc2590c290cf623887088653137477742dd89be0e1a169c5611c950b2e02d8c32837307440dc42c5848e03fa15fc5a50b3a37a420a849508560b4214cc19104b23502148c49109261532133caad151a0db453f41678042008c71340b98172011a059c2d1016610b435c40bb80b6059a01fc0a1071200fa05cc2d1085a02ec05c81ff06ad098e14e80d884630f8c6cb42038bc21cc20fec5e50b9107de26a8b62838b320455641c1976e23ca09dc4cb1425049621e8b78823b251400f8a74820f086c63a407389aa2cba01fc37b05a100de73b803700e615842ee858104c60a9401f40fd85920aec2e440bd86de30f2041c4931c9101fe4b784d712e101ce2ee84ef0a3239dc2b0858104c601fc2d98ec300e6020c708810681070a2c2ee84ef0a3200dc73b85610b0201fc13180bd0b6612c425685cf08be2fdc162808280e702f42ee807f1cee15842c08ec304c616cc277851900e603f42e7833d020e130c29f8c9d17ed041e73b8037054a15842ee858104c6152c04080db046103f605e85610bba160473b826300fe16cc2548073057e183429f82e6817b15842ee85811cee098c03f85b309de02f428c40cf89ae236a05ec5c70bba13bc2b085c91cee00dc2c0826308be0bac0e0854a8157132c490407f80e613bc38240739cee00dc15285610bba160413184ef007e146403980ab019e33e403f82a5017a0b52067c2c905b902f600782db057e0b2c0e28081025902ae17784ef0bba15842e485c7050a11c4041c1c306b901ce2ee84ef0ac2160473b8263006e0a9401f851906b201cc2e4828d050a2f0404140738962098c03982d501070b7403fc4bb02fd01ce13185ff0b6500fe27785dd0ac207f417582cf0b92180c2ff855b096216ca01bc5610bba160473b826309de140c2b985b7178e146c1d5812505de003c17682f104ce01fc07e81f7083a126c16580370b9e177c1ae82d100e2107c21c84350b5e144c08f80ff0c2e020c2ab80bd059e00d401f829100e604ec3b2876d0ed21dbc399810708d612141ca80cf05a61a32039c73d0e8a1cfc39c873b0c2211a42ea8485072a187a01bc07f178e049417881f70596126c27785dd0a36107407e85610b020eac17682671cee098c28185730b6e0a742e282cf0aae08041018329177a01242d7859905a203fc08e84631a1e033403980370e821cf439b87450e720edc211829907ad00de31a87650ed21d7c3ac8721073200dc05540738eba1dbc38f80730e7d07de27785dd0ac207da07ec07f09de17742b080fd03ef172409585c681fb01fc092800f09de177428d85610b0239dc131841d1ae203f417581f70b9903f673b807f0ac217742c08d71178e13bc28d83ab024a0bbc2ef835d0b9e047c25d80fd179e02640c140fd84c613bc2ee856107660b0c2e785c9091a166423f8bbc80ff15842ee8581178e13bc28d83ab024a0bb417882671cee098c07e807f0766173c2e4848d058a1664306847f84a6155c2bf43b3853a0ae4106847f027a1faa07ec3ab020203f421c86590b323342133c42b0112171c2cb8c16811311c424482d080ff39dc2b085dd0b02098c5e384ef0a36049403f8267011101fe17682ef075613bc2ee8561076601fc2e4853b09161dcc1c5453b801e029405081f50bed01fe1d582ef08e20d74007841d0b8a028403f812c8767003c2e38d91083a0a7415f80a50142) (q (ReplayFast.packedGroup 6 0x15c418980f108f60b3c478822918f626d210acd890d9605ea106ca0311f231ec4de414792f229c453a81cf085503461cc825b061e138c32f823b046e0fec1f787290ae2016c0c98331041a0e141bc844d028e32540688ccd008e150a106c25b061e0fec271865f080e334411d84050e5215c46b6838f06c20e9c1d2807d042a013602685710c260344023404d848608ec10682731b62139c20b804c842b08dc1f786b50ea901f612184e30a021f2c10a807d0a42057c16a874e8733101c271865f0bbe08dc12d83fb07de1ca42b8805b03260cc4189847b0d6a0cbc1d783a907321d563aa854389ae150a30bca39123a31ec4f54543943a242463d89d48753138c2a184d109ae2c721ccc24309c6140419784af07520ebc3e5821500fa226c0af83990e9d11ee271865f048608ec12d80f9080a0fec20387290ae20c94168844d192a340c23d813104e60d7c2d781f50c2d1f2e11d827306be17ac29081f903e205fa280c50117710d4e1a987ca878707345c3849a86a7102427183c306a616062c08a6c903b133c559463194e21d4c53a43538812138c1e1881c82af10241d18631071e12a40ab8353105221ea3e5c7cb108a138c555898113f609b401680c70e1521560168e3a908b1f2c203805b108a031c42a802d1326265411c8cb504da319c0d8892090ab138c063878310a7135c59242bd88f60af21eec44d07b91f2e3e58a5a90a305ec6528386828f017c2538147089a0af2427c4c914cd21362638a909097135c59148498162027a423c2ed17cd211626b8a1c9087131c4af43d387920f4c01b8b0a890706b413484829083009401089d0907f019409f8e3880e7135c039471989a21c6241ec3c91a0120ee26b8ae690730fcc1fa8a24906f1344593483587ea35da419c025003a255a055c01d0155206e35e87a08e2f01ac2d1460d9b22317c01b45c7829a3ad22dcc4cb1035153e1b282ca8a5f13bc5e38ea1068e153c60e44839b22120c5e3425789aa1c5a094c5dd0ac213bc1468cf90b72172406a860c8107364404185c681fb153c29740d589de15842ee80fc80f732e422e80d50d8a2fdc14585250252095c11a85e500f520c626889e0905f0dc45fa478186da1e0228bcc0f0a2e17e2416c4d509ae2c2a415c4d5144520a620484e8889715b42254827804a1eea412c66f070d208e26a8af09043132c48c481f8ade08b438d85dd0861071e17681c6903b135426b8b209037135c582481989aa264240bc4cb16752056268895a9027132c590481189962d52407c9af0046299a406ca97099229aa344cc5d152d020671e86890102195a405c0cb019227c2404c4d31569201e1fa86508b97032c06280c91335150626b898c8593135c56442ad88be38f41468cf90cae0ab42a082c90b950fb602b83ec900b387c71347fb9cd21fea401cea313e520064fd84c714011ffe4c384c713011ff613484b48ff7320c53747f992f2007c48f47f794e21fd62648aa48fe339f453a47ef9cda25e23f6ce79147d1f863f08a7c8d2b132434a84c28fd30f544db46959d7a29f222cc6af0d2a0fcc22c43d5879200dc1ea47e794da1f962638a728fc3131c54147df89ae1eea3eec0a719d91f6e26b84d1143d1f5e26b87d68fb3132c57147d789a22b923eac4cb14391f4e0128df48fa3009400b865888db132c23647c989ae1f223e7c4d70f9b134459547cb89ae2b8a3e4c4d5162d1f1e26589588f8b135c3e1c4cb15911f062688ada8f7b135c3de47bf89961eca3dec4cb09a22c723ddc4cb13191ee62658b1e8f6f13544af47b589ae13544c747b3804a00744ac47b195b22b223d7c4d70f5b134457c47ab8996135c58847a989ae132c57b47a795aa132456147a589962d0a3d1c4d709aa2bf23d0c025003a25223cfcb7b1cb91e7625c84b7171631f2092cc0f024a17e20d0c0c50341096669381251a05068e6ce8c4b03b6019c12c853b04a60b0c62d81a2882b0fcc6bb43219b3a105462581db00ce08fc12683208f370764273478f84da1e3a092c3ef02491e16063826d002e1e123ccc247091916a601481e8856b16a415a47978ada1cf23cac44718651e4e18d8cc48f2330cc3ac8bee8f1f009c00b870a8f1b0324718478b8eb2351a3c4c02d03d11e1e018870a8f0b00a4385478384da1c2e02d8e630e16072a3c0cc23192630ca109c56f048e084c375477f89f2371c6f681dd1792177c2a2444b889632520d2c2d503491a8e3518e5c83db00c40f645a18ad6168410b477d863634fa3bdc2190aa11de61e486af17c90e4e1b683928eef159467447758aca0b9a3b9cbe908120de418a8bff1a1a0cba3b7c40907851db621e83ef1b851d961e48036807703fc0c2803a8ebf394c3494341868236222cecbc50b391d762b5824909191d661b28de48eaf15fc775474585be2eca2ccc2430b310f0e2b183c316d51d060608e748e7f15c439ec409078633ca39cc05318f5101e2b484068e6f2da41b68c2e8e4b0b441c28325195d084e39282128e6b0a1c12547078e0e2fba38ec3a10e391cce1df8dea8e4329a438fc4cb16091c662658b5c8e2f135c574470d84da1752285c50b02691bb60ef85448c9f06c466b449785b20b7c147447989ae2b7221bc4dd0dd90fb60e781ca85a7171c24b82d2878300bc21b419d80b6067212dc5710d4d040612d810086ab) (ReplayFast.packedGroup 6 0x3322023ccb5008e15c4026835902ae01f426d85d707f61014343872480fb011c0268cb502ae168c035821d080e15c419880f500fa140210ec047009a32d42928156836b2c940128aaa82cf28940128a0282bb0e8c399887a81a729c400c88f4808f01340238cb502ad02ae05580250046265a024c049004a008c4de40ab93e600844ce404994ea00844ed404782ce02ac225856d09c61a9c3cb83fb080a0b441928d21074e011c0248d81031a0574663845d05d6034c098415d82ba03e416b811482cf01340b38cb50e1d059e055804d196a1a0c0b381b500260ac2055c407015506ce3e988d482cf006400f83ac815702ac0d941579bfa059c2908924815702ac20484e31b7e1af4204804d0662059c0ab821d0a4237f449241b3809a1af41ac40ab809a06cc65a80ab0ff10c56269853c85631d3c48441b5908625620d9c04d0366200c012801d196a24aa0d9c04d036606d4529801f196a24ca0dac025003a32d44a741b3836601340da82b114ee007c65a8946856332d40028003023a08e42d1806b053609b45da81cf14e2007c4a041b5804a00740da8cb512c506d665a8025003a25744b083710e2e1c2440d41b38216136c02682ed05620c5c18a856305ce06cc11c87cd14e906ce0028003036629dc51f8a6f04da319c65a81b4836732d400e800500060a6c4ad89630366335218ac04d196a0c5218bc3fd0a86018421b83158fce007442187b28563013401282b1062710dc3fd42b1809a007c0128cb505610c3e06089aa81af15c422a80d684e71f3c2a541f78b76132c0fb425b83122aaa12bcbb70f7a1522085ce8b02162b8a119c055123d0836061899683e31cac2638272838f135426b881281e3200426b882a81a3095c2ae408b8f6a1ffa03fc4cd0c76134c26b8aae809b022c0f8807f04b60fec27184070ae21234668825b0ae2138c246823b080a0fec39f840707ba11ec1688d21074e013203fc4e303e2022c20380f5038e15c4246823704b60fbc39f82ed04663a9c67480d1041a01fc293830f00b203c40c484c9144d03c674380f0861f1324503420d83e208cc75380d105da138c045857119d2101c07a81c70bd615c4271848d046e096c1f7873f080e016418784cb04190c3e02c873f099203c41898189061d0c4e56988fd06822702119c08b00f608ca187c91118f627720f8c1f100f6022a0fcc1f902fd07c611981c701160cc403ec25b0ae2138c24684050e7e101c62381f108f634841c783611ada0e9403e41f189c6096c2b8848d188e090c20283fb03e20c3c69041f1871e0d846b683a503e10b2617084ea838f022c27182ed1742022c2b881c704672ddc068421f859e075c2d74171839e10e207ac3e10bf20fec2b8871b045a3962045c17101ea138c3cb808b043e0b24271879704650b2634184e30f2e022c10f863509c61e5c04584c9043f284c06089cb0d060cba045c4e30f2e15b406380c3082e33f45dc84ef043e022c4cc896b134e32f44d2408b89c6105c3cb856d177213bc67e86830992022c5108a07197a287a10fc973146e282465e8a3481eb03d410f80d0846713244e180c11419087e264810b8996294a07ac171043e034407a80c30992132c4d640f58662138c5f481570ede10241d1873d05da042c5eb83df0ee603d41ae8385047e35bc1ed811f01c208cc6bd8b76843f05c406880c70992192210ec3df062e0c54193838482e3177c10f821c8117131c4c7407782e20d3c67f808b00ed08762ef821d0ada2ee42778b76843b177c10e82c90a822602164c4e31d4e1e5c16484171cce29b450e8b1f163a0de456442c989c60bb41f3421d865e177c189805909c61e5c3a88b2114da287410e82c88ea3138c17684cf0ada130c2778b5f09aa2a8a2efc4070bbe17ac06846b580521e0a2f5c4c9099625e22efc5eb0bbe1ad4068474f898e2432399c4a9071d1ad635a84e30ede131c2658a728d6b00b432445eb89c60bb42fb86cf0bbe17ac57186350ac62bac57684c515ca10dc6748ae702f62b0231ac4c715d117ae2ef80d1098a138c17685eb0ac6132c31a8a770f0628fa31acce916ed17ae27185eb0c6a1ad43c186cb898e132c526463589e618d435ac4cb098e2af215ec2bd14ed18d62fb86cf0bda18d41b884cb098e2aec0358c21039a0c3231ac4c709962ad22f5c4c709962aba2efc4c901a106260c481cf07de36bc215459784da143a2c0c34d0c71150e271877e868303041a0410b8746042a14cc4a7053109fe13f859683db03240f6429b8f42387209cc29b027110d625484348a43009470f444d88de1cca21bc2f1086d105e1788c5486b30d6431a43af89de3a821d4c4e10eb90e662708eec86f3015c655435380321d42197c82314b50c4e40c8980859300b463a823903ed0b06279830c857b135459b421589a22cb2068c0d1042906a628481a90582337a10acc470592291a06bc28707d6142406b8c1502590346068835283130dc410a81890ea50a6622682bd1a0507c614c863703ce07c46e542998e9e0a6417081f91b950c3e280832f095e0c4c3a7829903f20b841874313865e12bc31b81e703e20c3e2f5889a81e3242c4eb8c7b14410346271865f046e096c1fd83ef080e016c0688aab13022aa410a8aa501e20e141ee858084e7134c53640f189c61ca44fd865f048608ec11b825b07de))))) (q (q (q (ReplayFast.packedGroup 6 0x18dc09c87690bc617746ee83e486d30ea436f85df14ed0c2e4bc88e90056016c31d83cb0c420e7402f86730d4a2e541b4427580b6055403288e900560db40a585eb01da2de4611843d03663b041ac40ed87de11fc2ec403b84a200ec1cc40db80f229a454488ed0056006418d827512fa01941de89f701920fd424e8c1107ae0f241e8869300a626c43268939027e036c08180ed029a0c2a13ac37500ae341413a8691018a032c33789b114ae0df432c849a877b01e45348a89077a1a2406280cb1362166c52b468980ca0554476831b003200ac18543bd82aa1a22185c30b0d821a4c0298b8b12720ee41de83d1087a3b044d8468987de0fcc23f8a92845b08b407846879016296406389f8875b09b41d643b7839e0c6c1db8dfe8cfb031468b465984d2184a324c3f3186118ee2a1893511d225e40298375039e069a31ac1551952309a1dbc3b70d2206b432187dd0e95185600580090c6a032c47389330c2a25da31ac8ef127625fc30ac31b01520dd40e78d608a37146c52c80c513551816065844e8bf302d40bf45eb97aa29aa2efc5d9186229d22ecca6b07e629d2130c43d04c1175e0a586df0752261455c85cd156d15e65f38984803726ec55d8a010036250a130c40b04c115a6270856904a2102c2bc401b8036118a2e0c14d07de30aa2d9c3931315162654e84c7152d157e06280c9132d157602f83688aab0ea44de83930dbe26fa0a5c59b048e05546138ed10295152e1ba81cf18611526017803112dd150e017802b11a5150613685f30d45128e2518182834f004c0d3453d80a624e2293c8ed072623e2292c74d1c1d14861f98d888a37030c06589b289d700ac01888d889bf0dd41e044a5909e29f2184c4c906120c7c474447b846e1c6a215c98b0be626221f4c02b063e1b02019c4d70066016c02c84cb1592263430a87bc8067135c1f4842d019600cc26f80170856009c2658847131910ae215844707e3135c1f8447780b2009c215c70718650fee065826d0251068e0328c6107f504a622385f3173e1d64351403389ae081419880330856068c094842c8857135c35e83e90f86138c21680cb066200cc265895903620fc43c2878f19ae28744c6823702aa049c36c8d4303210fc63de81c71d4e0c5a1f4c33100660f3626b86588797009c2fb43a388c211d409641a38346138c6ce81db1c0207fc0aa8d2a86d3016c36d8371039e3adc1be435b808e1eaa16ec10b058300cc07a84d700661c820cdc46d0d11051e1e887e8808713bc5374033885a032c01981470086066c26b84c913f639c42af82ed17ae24f400f84e317ce2604016878300fe2aaa0cdc4d709920b045234147828e135c0cd42a587a226f20cdc2ed17ae138c5f384c9155224f44c0801f1ce20a94555844704da0b4428787fb1d4a066c55242a5976e3a9c551419b8d1e39142d982a4828f135c2648717148d00ce21680cb09c60bb4019814700b60b745368b77080e088c2af8dab14ee29c4223826d08d6143c1e489790b8203dc71a86a10ce2329c23d8b810336179c66e43398ce619fc1d1849285bb051c02d8e210196138c17684cb0f7a071c111855f1b562c9458f844704da11ac28783c9131a170416e80f71c6a19c423d819b06b606c44ac4147828e28fc160c3e904ad051e26587bd07d22b2208dc4470f2100ce21680cb09c600d418082c10d7a046c53a8a6d110621fc0a38157135a1f945bb8ea714ee111c13687831b1627cc3478e450b660a9453885f308d6143c5cf86a307960f3401983f106d21292152ce4504da111c02d80cb0652087c2f38339035a0a940cd85890ef219ca19cc4ed0a36147c2aa834706ba0ce423b86a10b122e1c3bd4147823629b453a84e305da2f9c5bb84071d4e29dc223826d028e362c4f98e4502120ca410f83fd828208bc06c411b8d7a016c08d84cb0f7a071c4ac89d51d4e06c410d8b2504da066c33e855082371af402d80cb05da168c5f384cb0f7a071c3d9898d1646256475381b1164a335c223826d05a208dc0cd8a1d0e4619bc08d8d068583138c17683fd14ea29b451f806b0bda29c43f283e714ee0b045fd89788583111c2158b77039a0b021fec2ed07fa2fec3e143fd8f8604a62f6806b09961ef40e383fd131a2c8c2798129061a0c5c0e684cd888e10aa216c4eb09990fa60358d3109e60f1c186404387d20e6412880431a9502e621684ad0171143616781d91ac9140657784cb14b10d6e1ad82aa80bb017423884751c7113ae0238e64899b011c255cb11099629aa24dc4d309ae2a4223ec61904ad11ee12084e70db1112e02d80551299102649a805514d1101e0e387e687fb0ff458f41a389c6068a202c0c716122b3448586b516650ff626484cb14e10fee129815902690f8602986fe808f32cc023437f86fe289a1efc6cb0f610c5e18b8a7687bb07342868d4080ff0f6c723807e87b73a9c12b43ad8be6176208bc53f022d0e960e5867f0747073424d415d89c605746df438f89962d62023c079008d0e1653b801f128d052674781490c090de622d806d08f90ac64268a8a808f011c15880f486c31af403e434189ae1ee2197ce7b14ed0c9626b87d4862f132c59242d789e2130a168c0c704da015c11042b189ae011c38f4221805a088210ec26d07d903d67358a6880fb38a44aa801d14d1013609386d90956) (ReplayFast.packedGroup 6 0x3044de81251d0109265028abf0b4a0fe43488b750c8619bc34f834d0aba251a0f9c1cf06da27cc53b82ab08a629d2075c54904b225bc0758dc5049213842d0857d011503ae4bc825906020cc41c6836d029210ac4c483f910ba188c1df808b05fa303c231896c80770bdc069854901b6016c1b6800705e21fbc0e7803b01d627c45eb8933003e0d3437383bd16ea1a740748e4281d70db402d803b039e03ac1368493110a0bd43368b6d0e0103ae1b6805b00760bc450280c7077a2f5c1c2403b839e27cc5298a7705ae09b401d40d3800e036c17b80e301a607cc73681cf005e16dc02d836d076a32e41f785d516f2188c5b4873705660d2407541f38b6e016c1b683b512f200bc0e7845d19220fbc2ea8b790c462da439b82b308ce03ae34882971c19034e17b80db06da001c16280d301d6091c6dd826903e613244c0825b155107ce53b863112f103ae00382f701b60db413080eb005e39b2075c00701b60db417b8261058a034c02d81f3077a0c3c0118c9701d626fa069c40b1b660e6423f82c701a507ce02d82f103e60c3e0928e7083e707cc1d68bd7076e24cc53186e7183605ea130ca5314ee25e4136863104c2143a162c30106620e3402d836d0a860c3c2b8851104b2091c68a81491b76367c1958269058a0fbc2ea897911a610ac18d885a861f0db4178830f17ae0cfa1dbc0c301d709b407543ad94ca030c4df433f8a86016c1d681250a2a0c5419f808a875b150c75783bd03e615a419f89330186248a19fc34d0dce223434e831b0d8e23ec0bd88f8861f294c53b897904da145431842f79966001a15dc05b06da308c3b682ca841b1e0410686831d22031c078420d8576031c10642d793e6031c52942bb861e27c2155c03107f230c2126cd031aa2370a113c3f90759085e22d83c5068a109c20d8491067d0376319867f018e00c465b823907f209a47598e5481b703d406d80dd000d07ce4bb80c312d903761a180dc83cf3acc04840dd85e239c406e87fa81d726f44b683750ea503762b182d68077175432380eb1769001e3fb880d0fda001c06e805b0076051e1b689f30e4e37c453b83c9080e00dc12b40dd81b639ac00386fb01733ac4029803b8dea3a92003c80d0fda00ec17b80dd048e0ea41808147000e04242cd8bff0e46162c2c984a11ae612c436980b8800f0ea42aa867d07a2001c3f841478752176410b40dd81ba1fb2003c3f3000d03760a380dd1b660e640f9803b031e138412882f700b6066428d82270c6e079c08a82bb08fe0fbc1268c971aee25da126c36d1a7a1aec21e84c91ce2095c6c88aaa844f0e640c78db304a20cc4180848502aa01946138be701f6103c25f8c65071634941d082ab0c321fea0a3c0dd1b660e640f9803b031e0734270825105ee016c1b68a530bd6141472f8a6f14ee06640a383d5044d051e1758146844f25e431b802f022a03b45c8414782aa3184076843d0d75037601d82f706da03740a3822701963a22113c05b049a1fc42648227130209c617e8270849b04242898da307de391407b86d509a6093416783fd14c1051e1db851b1cfe0fcc5db8147000f0ee435486ab16da1a7c00343b7876e298c4de8abf07a211aa1dbc3931cf5037602d8a530bd6176469e86bb14ee10f45db8a6f076e0f241ea80370d66042400880dd0d7212ec6be43b780b634f453b83b917221aac358802f0cde1a044bc8c6104d209ec142819d0416139c0e68e9e86d339c413ec57f1b09089e2648e7f130200bc09c4217848e101c6c28565044e08ac10b826904fa175427382cf0c8a25e21a9c02f06ea308a17bc0db00f239aa126c15502121c8c6d18237049a08fc07b849f02820b3a0ccc10904a236cc1cc818d0daa1c8c0aa81e6830f13c460341398c421a5c1f98e0505ee321206dc07914d1034e31b84e68077036c5258a711536034c47a831b0076016c09c83d713fd04e647a802b063604e42eb8a5e8273016c0658625198a19bc34f84cf06ca0dbc2698aad130a2ad42e78493033a06642418ab88077036c54d8a4b151e00ec53882ef01a627fc47a831b030e0f5a01dc0db151e2a6c09c8a4b14e200ec06289b9048e1c6c404403b91ea034c01d80570296261201dca71063600ea0c3c0570af104e606d80d311ea2a6c52f80cb14e20c6c525803b00ae0c1c4c2403b80560e74360862d07de0fcc01d8ab681b71fb406d813906d2016c24e84eb06da061c47788d91d5e199a0c3c05b06da0d4c18d8dff030e1a441a3834d0cde1a7c72e843d076e27e449d80c104ea26ca1dbc43d0abe032406284d3088e0edc502449d8d0e0d4c47786f511b10da6275805b06da29ac4f983f50cce37cc5bc862303660d64348843d068e19bc13accef18321afa09cc13901b609d41b443bd86da0c2a1dbc6c5191a2e721b4c3311d5e0da41d486df076e23bc29388fa876f0db46ff86910d3e1b2472e83b7154225fc0bd8a9e876f13242238aaa86d3150c1b6836911de239c065830a86d3150c02d836d06a6146c30a83b712fe032c4bb427582aa01940a582751d590c2e02d8cc505ea181a13ac05b06da00ac1a9831b1bfe146c0c38691069a1a7c72e843d025e04fc49d80cb126504e606d827512f2073c1808331071a23a40158a6b06da0da452985eb0a0a397c31d830b14de29dc0d9801517ae04fc25d87610e76)) (q (ReplayFast.packedGroup 6 0x25c4c48abf06e208f46444097802a0a4c2af84e305560fdc15681291c6e09a411b82111a82025c66442ad85560fdc02d855f137e262c0168a7700461902155c96f140a0a960e784cc852f06ec0a3801507520a4c2af807912fa26c452189f71526015c01683f706c21904534429389c6091c3318cc91ba6025c10841db89c6091c026866281b7076c06d84bd19bd0a0e03c82dc850311346134045808a14fc167426792f2133c4c18ea70115096e27d81f084b314a475383de8497296c2628a5d1d4e034200ac14704960052127c8e9099e23cc75387148497095c75381f0848b2a2c26284c7151a3a9c548411989c20554128847f1a86046200ac007002a044602384a4813734c427f806b06220f640dc81d901360ddc1678327022100560a38717002908fe12083ff0b3d03fe271853f080208fc07f422591d224d40a9c02702a508362458460834f07341b28152802b001c00a820d0366069a106c33105ba08320fac26d00b607d20d3c225002a146c2718245034e296453288e7049225da0d3c4e3085a069c52888e512ea09262238476834f10b427181a704da0fec22387830a1e2154164898912de09442088296834f016c4c588fb004e0dc40e783cb073a069c3038673172a251c1a3838717be023a122c847044908f61528a7484670e8c0d14225802a001c106c9af14aa2a1c53d8a4108d60f4453341f58a8217fc33a4015800e07d403c8a7913620b7400a88ec83eb146c00381bb00f2074e53c8a4314ae25f454a82dd043a009c47641bb908e051e00384a481db0f0c31340db83b606a428483eb1d9e12dc12182d51b39034e00f893c800f001c6238008816335dc6dc8c3280df0164119406793f6236449480551879010e2c28258801300243fa806e80130924058806f000e03b402180c9050e00242af861301e100261438397018a0024125806709a6051c27981a919be15940e68abb0c922af2033c28700d60d941b6825b136205545be8225049e074a021c0b1000e0e5c02180ed016201bc00380670ad6001c0c981a90a1213cc11b80d301b6161c3938eba81b7281454a8ab307ea37cc3288691029a1a7c6e0843d0669034e18084cf04cd019e06d8031041a134c033836d072606ec279881c80cf2a442b282810351010e07680b100de001c39a839700ce034c021828718a6051a033c067072e0a1c0aa8c61025a11d42698461091607d45488abb07262af20fac5650a120fac6328b7d048a07d42bf40ed80de02c407683a9000e08f41ba802f09fe06ee0d48cdf0aca073474083f309a630c455e40ed80de0c1c73640b180de02c4227406180c206ec1e38e4f050616ba021c02f04b60a4c02183f31526251402c8b850dcd02c60378e8901da02c412d806f1cda132415582f905fa223454542ab8992032c0178a8b00b209dc31082f518e50a5e270847f01fe14fc08a4293805e0be417e82ff111a2e441f98a92850313cc0a341bf837e095a076c0ed0493113c03742078ebe2da2076c00701da07ce27e828d181503b6183806f01da13245458727155503b6076806f000e0cdc70184f30b0d03b6076800709fa019c5d8832081db0c1c076806e828f2074267827307262a32076ce7b099239fc1c98a8a80df29c4037800714d6294c0588a6901da1c9c1cb8a7681db29a44f9839714ee0e4c39a8a7481030fd401881f280df020407680e3049229ac037814714d101be4bc803106ea0fd40638b93087a001c180806f09fe2ea46c9839109320bbc21e83750e0a04d45398269040d09860098938849303b4040800714d60924534872714ee13f419b424989fe0cda076c081040a02c42f589f314d20db4124897901da29dc4bc8059005e001c0358cf9039a320c5378d3705d224d40d383c711d103b65358447090200bc6d980ed039a053421c42499c06001a103c0cb1d262e44340857b0aa1054e02881a6816331440034081800e02c4040824902a629d4534836d04c1054e2db80c70062064c54f8a8904720fe41b68ca11876194437786910d2609a434f8b870d9a081c2c88577052617c42fa8a9d0ac23b9c21e86db02a50986377826900d6096212dc36d06ea25f212cc0c71bc2171c7094249818e09241fa820d047229dc71b8a6884932a8454f8a8906da19a2106cabf0e4e2a4a040c0070102001c27f806f0162031c0188a6b0bb229d453b81f39c5e116437140b1840a001c05884fd14d617ac2ec8a7518a229a4035828d19f207346058979005e17a439b843d0be22f44773404383e6010c119897c83e70d4c611836d12f9020604082ac8163081400385eb13e629dc53a8a6b072629a427f806f06020834017802b12f223a40ed8155181634ac0f98d3b050202c4345420d94ea29ac1c98a6909fe01bc2f985d90602116436786e30a42163411b81f312f20dd429684e514d907ce62683810c69034e069898881b7036c4fc40eb89121184256841281b7280c502839313ed034e2d9897c808735dc028893880771a5c6ff40078fee1fb4003803b00f6001c06d82f701a6152401d87ef008603ac22e8c9107de0bf45ba40eb800e036c17b80d30a9200ec3f7804300b60832021c1cf0ada117464883ef0baa1adc39b82690d2217c42e88507008500ee17b80d301b6001c01d854900b603ac1d481f300b609240c48a0304b20aec65a811c84b3) (q (ReplayFast.packedGroup 6 0xfcc1b6844b067502d606584d704b902ae2708db30732350c0ea8190814f148c00484a4805300a406d8029010f021c3f98320810f12ec5fd408181021ea2014c847005100e626b8214805300e429a8307007200a41d484e10f52021a049c1b10cd6065a043ca871482051c53c8a550a3635342238237010d00a601c853500721e9c0538d4d09ba07947058307007212941508247015600a44f289df133e016c1fb85db06ca16f40ef865b106100a66a68243048e019437884dd03ca382c0628021102e111c26a8093145a2d3c16280f703fe245405180290a9d024e02d8d4d0486091c03284dd03ca382c05a83f70bb60d9426885bd0146077c049865b058a2d2205acd4d048e17f2055c243048e08dc59f89e716a6016c5178cbf09aa245c5a880f70589029e05380ab060e00e425281c3102e106426584d714522d1457d844700ca17cc1fb841f04d216543b8801081570c1c01c80a70156278c4f289c513be17cc13684470df207d44cf40ab814e0c1c01c84a508f2031410d826d041219fc33d8b7b0cde1bcc40b84930996016c223833b1cc22d0a053c039094a132c5a3408780b609b4374867f0cf62dec33786f306762e041b28cfb0b8629fa01cc0390f8a02e201cc0b900ca0c1c04381e509ba3534705803901ee029c1d48d990f56172c05a8001004a008405589dd13860fd407940b58b9608dc192803107ea16e402d81ed06123952053c08709ba00e407b81e51a9a382c05c8307046605ac1af82430eae071a01cc0870de206146a6823709ba02e418381b300720ea46cc80a711be204402d810102320e74316861f1cc62724480877d15c1029e6a6823709ba079470580650b96029c2dc805b016a00c41fa8e55029a16f404f8365015e0bfc61940b580b6172c06740a78b96353411b86f103ca019405a803107ea041402d80a6820b172c17e8104816b172c26e80b500b6033e06783050275033e2e582f71352041c50a40b58b96283c16e8104807302e43d58087054235340d986f1030a08dc0f280b9060e16e402d803900620fd406487031caa2db40a682550b7900e602d814b00ca0bd422385ad019e00e2053ce55029a02d201cc0c5186606841b2830307e6028c47080a700710bd602d814b147a0fcc265861685430c1c1194119818e03044e44101946628444d080c30f05021e04387ab017103ee0aa806518c204bc150828f0e5a004204bcb19162a07d45704087860e02e404b80870b72016c07d8025004202ac4eb872713b903ee17a8324819f00ac06740879c6a01940aa811904a20e6423f84e701f6103c050838b1bf60e8423080870201025e18380b9012e16e402d832505ea0094010804913ae0e4c4ee42f581920fd401881ed0e0618842238b6d0d622da46b18b3307a227b2079c26d046e2e24374843d0cf2192c079814d042e125c09a409781720c1c0e18097018a032c41d82f91399070e5f38da309821e6204bc155060e02e4032809705ea368c0e142f583aa21220e1c06502aa350c0b581cd05ea18d4613818101f6180a0b5c1551a8605fc0e18182812f05540328307012e05ac6308101025e05145f3872d051d0c1622386e90f06195433f83050f3d0c260a682ff887a085a17ec2dd141e271c47f895107ea1ce216ec6e90cf219fc32582fd00a6233c49382dd12590bf6314863300562372082c2f71236259c51889e9020a014c1fa8c7885f3273c1c989c685ef00ac01888e285eb08dc10b843d09ae0bd417b8adf15d60e4c57342f784da2fcc5da83f300b62c3217acb0f16722bb4599836d00b60fcc35d40b9901a1fb400480b91a9a091c12183a909ba079470586f10403019412b81f109da0b140ff82010dda027a033c06713ed02e600483070a3602e2119c4dd03ca382c3788d4d00ca03d407b81c3055a094c1af8389058608ca0e1c06502aa085c04f80eb007a144a07ac6f109ba07940328e010a7607fc63840b9821603d471a84dd03ca382c12b832f017206cc40281c3043d02e66a682370dd219e45b6867f1b3238d426e81e51c16019417a821f0172070e05681c318d502e615580b90c6627ca17ac2b309d60d941848783151503d66a682370fe20fcc197810b0caa03d20c3c2ef030d0b761fa874085af132c42542d580a630b2113c007044e1c62164c4cb09ae2b240298958858b0d7c3ab422789ae134429487d70f9e287c1138b2c8103132c26b808116450aee268852909ae256c50f803108d10ace71a8e0703061fac70081ff014502fe2578dfb017e028a156cc6f0b79097e5628b051432255448283f500a60fa212ecb0f158a255467a8ade847b00c41fa8b8c81032c9457180811439085e09a8bdb025d05ae075846109520972080c15500ca31840b5812e812f129c2568413020100562918015012e01ec10b423584be064416a823504020eba10bc217188e025a10bc097008e148c003823d12f62904543801507522a140c48a790df615c402383430e52085a11eccb3012f148c00a8097072e148c11e40978a46051c00a809700ff15bc03f42ab80b614f214bc3f71caa171c0f4423d802a025c0a3825703520bb43bb81f0835312dc25c81a8842301ac14382470cc61b640ddc1d90cc9025e4068147052e06ec00a83a90526025c5288975149e27bc094c05906e20fdc2ed4097802a0a4c2af83a900b6) (ReplayFast.packedGroup 6 0x29145448a6b0d0e27e413683630f0d006601f8501060e00fc00c802b008a137426b8ac71606286c58d8785120d01160158019060e00fc014808117ae04fc04e8045097638d408b402b80ca055401581e509ba02e2015c0fb087a006401f83070156135c5638b03012e2c6a00cc03f060e019453d8aa1148a2a244778a6b00ce09b400c802b03ca1374385868702aa02e2040c4d715ea2b1c50d8b1b120e255c02980c704da06c429240698f56019e0048a7a807f01942d1803e80bb02d4034404597ae0bbc04e80bf013100fe085808700ca00a4033801105de011401f80ad107e017419e80a0807f01140148067012602d471a8065002212ec07b84c1097e0bbc04080a703ca353437885af028200fc0b7843317820aa4300846108e2033a01fc14100ca08bc1f180d901be0994237810d007d01160498e3500ce01940148011097603dc05180ad0d7e1d2c14f8044814701940498e350a16056c0148067016a004425d80f7098212fc04080af03ca1bc42d7814102660a7414f82a301b2037c087803d01461c74067c51f04ad02be065860b057e08dc1208141026609a414e820b01be19fc1e486af01ba032c0038d63015d02d60aa82510e45024e0338065005200441778081046601a40498b4b14562b5c5a68b3d07ee08e432a406980ca00441778155019d019e040802900ce01a471a84e1016a2f5c09f82ef0156045a05ac4e1087a032c01483590156029c0f28d4d0de203cc11b8185029a047c0708219075619fc33b8661016a03ac26b817912a606c456140eb94ce290447589f507c224da05ac359019608f405a84d706fe281c327892a81c3079438940b593de281449484eb00a6327a053c093014d02be4978a0b0c9e28ea055c155015501a6033843d00ca00a40348bd7027e12ec17780eb016a026419e80bf010a0794057815881332f5c17784bb027e01946608099055902d65eb84bb019605543888c270b5608dc134828f053a082c675883d0cfd01a603380810196052c03480b515ae2a045a689651696193c11c82370c6a28aa05ac0690102024e1a0800680d3079426e814702aa03ca033c0cb005203ec04e8359012613840348067025e2a1c52088eb13ea1ad453c406780d2019401480fb013a024c71a850b029a138404080cb00ce0d040f28d4d056608dc1b2813a80cf019471a850b029a138401480fb013a0d64065800909d607946a6823705660d9403383f51caa0aac73c840880d3019401480fb013a024c71a850b02b6020406580690c16040411b80b501bb2b5c5408b4d0c9e259205ac069020e001a04ecbd7027e1afc396816a8127019407d80810126137405380dd000d024e03280fb0102051c08c81cd03ca027404980b515ae2cf45408b4d14561e1448940b586b202d426b8006816b1014510409382da13c404980a78f4a2a02049c0cb0576001a040c0650102004425d84bf0641020603280290102024c71a84e101c2004407b80a7015a04fc3a58045053e04cc300805d08c1029e05a80a7028610f426582c90f520c943d981ec82df037c23783e48287019401480e10022130404984e101ee38d405a80a70a46142c0ad860b057e09040a08133053a037c1e484cb05921ea419287b30d59038604984e11c6a020405a80a7005205bc0708bd7027e045e0b5860108c212b423781170da5038629180bf09c201940a58461095a050c237811701c235f41598485045e071a0b7c0931c6a02d4014816f0d7e04fc0b5416f814e1ea405380b50102024c27083590196135c3e28325079a0c5c3c2825e8277201c19240a1814204360ad8460812701940148093002212ec05a8523010204ec05f80f7097e012c086815b08c212bc23884730ab6146412b410d80ca330400884bb01ee05bc050404b8a7e35f40c7804b021a10bc1d8416f84a60b3c0c08141007a098c09640bf9bf60832049c13b010202d42918065012612dc25d8bd7029611842578dfb08e2330405f81d50ab611f205fcdfb017e028c17281ff04a605f2049c0b501260b6c0ea8dd4812704ec04080b5014e0194014809317ae04fc0ac81e1013305ac2d5860101321184238808482d70a3c14e874482b3060c7058dd506be0b0c2d5409386b2051c0e681e102961184256814308de045c07082191afa094c1678181045e061426a84d7105a2b3c049895e8297122c14a41478306375416180f2827702d4053802900ca04ec00884bb01ee051c0f0850b0132011416f814104a604cc0c0816f0f521d2c0a5404589ce01120a5c06501b9051e0c18e0b06be068a06ec4cb0f66037209dc0b50052051c0ac813b0d7e2f5c14784bb1b1d051e032850b026a0b6416d82b903c2328a09dc065014e02d43d4835901bb0b2416b80dd064904be26b8ac315e62c0450b878512050466032850b03c203ca040c08109c20414053410789c204160e381870f7904062708183057e02741aa408180ca02d405387a90196148c11384f1010103ce03285f8816b148c0148155016a13840cc80aa816b0c1c0aa8029016a033e07d80eb09d102d60328bb10052029c183815500ca1c446a180b903aa0b3c0a0812d025e09a414e80b48173380404f80af0bf102d621e8155019601940758c2709d208dc1058b890cfe19ec5bd86af0cde0eec1e48ceb0bf2073405a819d01722b0c762894a8173)))) (q (q (ReplayFast.packedGroup 6 0x1440238aa10196004c01386290ce601d452881cf02a633fc1b28371156634846df8a950852022203ac0510026009c31086a5009a2a543738a7680cf111c5bd86af0f160cea006c5ed14a2019c23b8269001a065431c834d14ed003621e8027001a18f41ce8b950152054c0468333029a04dc03a409b8c521a6c33f8172813313e40ee8eab1bda067c1ab81aa80cb06e425d8064806700cc3d440659c8a1432019c0330215013601384e3013100ce3ef804d008e00cc408809b00320134051826d00ae032c0328017004e1d0c1d24065809a0b0403240a380660e3a026c09b009a07241a0404d89ae0132050c06d0b4501361f8835b09c60414136837d0ce22e1c2a880a11a82064c0e484e319920b1c0268c5709960b5c0bb89d505a21c8c19240a1808e08dc374809f81961eaa04dc09b0fbd02761fb8e2e8137026c01985b881371f1404f809d00e2026c12b409f808e1eac1e680cb06220734271831906ca054c04ec4d7037e1f1a04cc311034e0c6200cc0190132092c52a40998132006423c409981323a9c00c87d681330064068409789ba012c0f1821e81271584101408b89de0dc40e780570a5e06b41c382e30cda0d1c36380fd1d2d020e397807709ce32c410f407789de024a021c27b043d006600c84a50f52006600c83db01150066216804301060b0417680cb003207c47538561038209145eb802700ae0d641e5800d0c4219cc31e86a500ee025c417860f0389025e1a6834b127d01de49a807714dd020e00c825a80d3034c53640678cfe19cc1ee819c80cb00cc410404d89c601346a040438216010c032825914810196252826718a210b416085ed05da31446048359019601ac67c8657051a07340d6824f00ca019c53885811281019e01380590c4a190c68d8371087a079a032c4e305da29a426983e7152101761f7815c80b70984476404380321ea2014c01d0051010626a84cb16c900f60038a80801332cc004403189ba105a004c847001100662db83f0801300640f980090082010c01880190de200f43d58588808300c403380190086002402087c88087066c018c0090032010c01881c70de200f43de40538f3a05fa021c0090062006402181c7008313bc1d48bc50ade167401b85dd00820b842da8583041e178411a864480871ef4018c009003200c45db8a7f00861bc401e87e080872edc53f8a81002a1f84020c3a9103d00c600c8009000e1bc40188529007a14ca018c00709ba006400483071a9a090c10981e51b521bc412b803d008203c42dd83f5046e001c27a803103d604f42a285470be20d942c886e11be500c601880c9136226b402d8ba70271010620c8007019a0f5413c80f107ea1dac5d0403d89ea16742ee85570ab1002602180410012135c5db8b13007a1f22021c009101901060048068807b13740f28e0b0de2353400c84ef0ac20b9c01b85dd001e00f4029809f014a07fc1d382eb05e6172429c8449086208c41d740098012042a01ec4dd03ca382c3788d4d09de159c71a84d90bf60102004c0090f521292004c01904ae13bc01e85671c6a138400481e51a9a1bc426c85fb1c1601062ab813d05d607f2004c257003200f404c8009038e00dc1e4804100860d04192836d1be1010e27080f7016a0944140805c808302ac3e280370792016c1e68325002e1ab201ec0650132006412b84ef0012032c183804303ca13746a686f100a6382c2de809f06ca0dec1c481ff05d6085c096843d08a22f4c07a8041007a02b40918121178e147c2d88c1f016610ec1e483bb0d561a7c72e87c4808700243e2809904ae00240e38019006e0f242ee856100b60194065834105ae0db41f9816500861aec35486b1064a10f436e868102aa020c5cd80968133002418385b8812f0eac2c782190b4d01760aa805d18c101160128017120900261838257001200643f68d4d09ea1bc40f280450ace38d426c85fb027a024e2f28730808b03d426e80f703ca382c3788d4d0196019417581a3087a114422b80530b7a027c096836506f600f40568bdd02420d741558113178e307c05986b909d20f2402283bb175e3972029c4dd03ca014a02ecd4305d5014e0aa8c6e808b01f40f689f6807f09b416a402980a618ac16a4019908e00a426b80290032113a014c4ab003300a400c805d007e135c0224055869a0154166405d80ca004425d84c101ee12341148598808b0c1c01f8029003201142cd83a901b60d6402e8ac312a6240c57f8b01142e2bcc0298087888e16a202ec029003201141ac859b01b6033402e84d50126021c192409381b60b22043c03107ea03240f681610cce0f5c6428447088211141ca8423113e2f2a040ca1914420e4c512405d961e289c4568ad311560bdc02d80c907ea07b433383d7190a10fc2218367084613545e5403f8052006401f804580ca2f5c09f84bb09820ecc246822904760b3c0ea81f9080500fe1838019075200a42cd80db007e079426e8d4d0de217bc1218200807f00245208a8714ce27d449b8a790556111c064841d069a1bf2015c47b1b11006601f842d003205a401f8068803300fc216803f0a0200640328029002212ec02e8307007e00ac056883f0e960d1c0d687ab15422914544806704da12cc0f28b82805700ac26b8af5158e2c0c50d8b1b12ae09b40638031003a1c2a015ca7b1542) (ReplayFast.packedGroup 6 0x840128ce3006600dc5458a97148e032c01e802300d226d400c8271155100f61b7802f061500de006800100421324019c02f000e17ac5358a6d14d20dbc5bb8407006e0f246f88b9113e60fbc1f9851d14e90096010800d0002001c27a802f19c600940018eaf06b206cc53688e914d2017c09f831f06de2dcc5bb8407068e3a5c1968084804b009401980cb1cc900ce01784c9151623c402c80328053015c52140258bd6023453688e9017a29a2010c00d0002001c26e82ef04ae2f640f8400b95162a5c4fd8aab06de0fd469e40018002209c0054019808600a2000c00b004a1f640008cb50f7e002a000c0790016006400680010f5616e40108025001e12042e683ef07ea132c19282d700ce2752007c025062d000612b800d0032002c03c800f007a0004021c5fb09ba159c0418bd68003095c006800b00ca1eac1b7800500020b5c0e383f3006e0f245c8403d80f2003412b80190016003c02185b9001a0dbc03c800b00321384180838d007a2f5c0bb817500ea1d8c3ad87611afa057c06a8bba807b00f43e2404384ae003400c800b00f2003c01280050002010c006836f00160094010800500060ba43e284d502ee05d403a8c99017609a421e8d910d7e2762021cb0316122c341ba83f317220f2401b882c805300a45eb403d89c2018201ac6110d2205d429488250e3100a609f85fb09ea159c270804b012e00d40148093193605ba007c021003a009418089251066010c007895d09ba00f44b08567044617ec39780770096087a01ec07d06de00740128005000201c2007c01d008601f41b78025000a000403889610446003c01e829b01161eda01ecd37007901c61f984d517221d944af4043803a009440a400b89ae002a01ac4dd050a010a005c00b0f7500a613d84b48017042c3de80350112135c032800d005200d4061800b005e071c2658341024a2752032c0790b7100d600c8029018e030c065803509ae137450d89d306523914084821f0282036411787c8807b06e4270809a806b135c00c87bd0052032c0638a1b007a01ac6988065002100a60148079001a00d42dc403f8f8a0d040d88386806b071c2b1805c805301e43de8019001a027c26b809909ba00bc04684d500522c0c5638b1706de181c1658783068e10f401f8b1a80530264046818b09aa00bc31086a50d2e19cc28180350b720dbc30884cb04ee30cc0fd8d7708420e6c21e8447087e0d1c19186990c7e0d440388029159200fc18b402980522b3a04cc099001e071c2e9809c813f135c04f803d807a003204fc079001a027c3de800d003201e40e384f3013a301c00781b9013606f42f38d1c8137090404d409f89c202762dc87ab082a0b5a04dc1810f36060a046c05700b22b12044c437038d01d60e78340807b132c3e28341007a2c42037c3ef00cf09445ff40198fa200640854051819220d200cc7df038e003400c80510ac6132c26b805d0186145c4ea405d86de016401780b080a3071c00c8563001a01442dc82f100da0e0c1a1845b009a130c1a284f107de00e4386871880a3071c00c856309a2135c2dc802785e20d0c5d584c309e22b2a00cc1c7001a006401387ab06de00bc06582cb088e0144265885280a300bc0658d290d2e18441b782cb087a181c1a3803d00ae00fc04d82690e3212d43e7403f9b222f1c1348e82804f027c00c8057001a00bc0e38027007e135c04d826d163500fe23688110ac20bbc22f8e11009a088c1694027805e34a435880570ae6135c04d826904da00fc01c8b0f09e201b4013403f8c1a1ef200cc4cb09ae00640658b1080331f143d5800d005e071c01f805906de17dc13b8c330d9e10f4223801919f20774028401989960062028c56109fa33e41468d910ba207347048718807f00fc0358098807f00340e385b909ae132c18082ef09fe1c143de8d0905ae0d044ac83f300a20d4a014c03f12be2cd43fe802880b701641b78794807f2cdc01f895e809b0bbc26e84f7098500f601780cb00ae0e745ca8d290da21a5c1ba81cf07da137c333853104d60242019c36f0f25009e1778b3716361c142e28b388033247418d8b24802709b402b821d0396189c01e81cd170e1374251400d8066129401985370d7a0a0c019800d0032072421680cb0bda01d403780270006016c0098067067224c2013c0270196138c124893900ba290a00cc019019610b200cc00d00660064271804d00f210b403a806f011225045478013049101be4ba806f12f90226044805b0026111c2cb89308113396c0e9407591da2394037c06f00ce0ce202ec05104da03b40e5404d801a00cc271804d066210b4223835900ea11dc48f805d12f101d619888cb11d2017602e8054809b064c00680330032138c176806b06b201342168a8f12fa24e44768a69004e014405482b10c420e743728b95099e3a74546830d0e0a34c40dc81cd03b22a4c167808d013a05346a189f6809b138c188831903b2351403a87ef09c60c641b28311039a0134758822480eb0c440e881d909c60c641ac806b008e23bc46988cb11d2014426788f31a620ddc03a82cf086a09a407f823f11b223e40168239052d01d6469831103a2076427183191a620ddc167843501fe08fc46c822111f1003602380330032138c4c58aa1128e23ec06580510026009c3148075157207240068a9480eb)) (q (ReplayFast.packedGroup 6 0xbc401b403385e200ca013c243047608a410f4025808e370c148824c803b00940008003003a010c013803d07de0d040e78375006a1a44321866f0d921034265805a80870004013804b0f8900f61238dbb1b8604ac6154027864a007600083a909ae00f401380250002000c00e83ef07f2370c21e8b3107f200bc1ba81cf161a05c405d80e902ea187200ec027007a000c00080250086012400e8cb512b9012602b8b0900e203044eb851700e5010e02b802f040a0dd40e78035186a175434886430cde1b24048808f070e1034298814f035e010c13780610b7e2de45864043873e07bc34286d70996154a01ec4d7004e038c01280010006011c1bc806d08b613c46e1824d07de123c09a82690baa20da013c0010006114c0134035805e058a013c0250002000c013803d09ae2b440718571050e14241f5806b0cba090c14c803507de349c6e1845501ae305409682a71bae06dc1674035806a2c3201ec027000600041bc84ff09e21f02013c0250006011c00083f9004e0cc41c68043006a135c02380e307f21bdc21e824d091e340c0a4857115a601240bb8acd06de0fe4071802f0be6081c01e885901ca02dc3f1404980ba2b341fc802f040e039c01e40358ae2142401a86f6804f135c26880270b7100f61ba85f310ad009e00080030ae2009a012c0030002009426e804705e200f201ac43d1b8603e46e0402589ae000c0008025008e114c57f4025806a009400180470002012457d80471586062458040498ae20bc40d48ce9008e1eba021c07b0001009626b8024806b000403d8002804b00040018025008e205a012c04706f213c43d6400389ae000a010c05f0d8a05141548bed1ae2360a00bc6a50dcd002e1fb80c90e06125431340038f561eec001800587520002001c00b00f20004012801d002e001400185b9004201244b0800f121d00862e68316801f137402f813f17ae1304246822907660082001c005004a01e4005830100020e340018035001e173416b403596122b145868063161d000e03a80030602038c1fa841900ce0dbc2ed800e800b009400b8005001600bc03c8001006a137427a82131072010c1b780530c221d1c349843d0d9a0aba029c4dd00920104487404586de1374002868d100e10f40a68131026a0a9c02f821f06b1010e26e80450082210201ac02500f2002c000804300a61b7c0b38a211432281c01a808b01e1014e000800b008601941808079071a009400e8005005e038c20c8bf705161b145e28237047601bc1b7868d0d6e201c21e8693029a04c43268135054e03bc02f82cf02060d644b0818d012a014a037cb0900fa0dd43b38bd680cf2c2403e83750ece3022012c00b00f20004033802500de01dc5128247065236d426a827d166901de03b8247065236d413e82bd0b9a20b203bca270b9a2862037c0c901390096005807900ce0c04000838d004a023403b82d700de2c242e68b3280ef0fd40648070804b009403ac04b0102289a012c30101c60fd406484191aee2c241ba81a90ece0092033c00100ea137400682131072019c50c8bb70dee287c1458e7301e1019e06480671aee2c32033c02f011a1c0c36e8b6d02c2032429185b7190a1e2430883c11c0a119444f837306d6134458383d300ce2c1203ac001008602340328071018a032436286df045a2672038cd7706a62c22037c3f306ea137c34886430d921344265805b0f89019e18e82b5179501961f9883915a22cc40e78375005e1bac13486470b821752025c06b03520a1c025406387e60186017854a80b7015c01781cf186a023c04885310c36121c15b865302a1012e12381810376060a021c3970001002e3d4800105da138c01b800a808315bc5e281eb091a008611d821e801700041d4802100161eec03c82d702ea1f141f8834110a216e2010c0210001002e3dd800b0f5100fe02c8086807b1e8c3ba87ae8073077427c8cde80170bb400584dd000200de0e387750f7900ce294877507bd00c602c802d0192046a005c00b0f5100965ab87771059002e00083a9004a002c3d5808d003e0fc42dc832505ae111c3c4402189c60bb401087bc80170004005846d09c60bb43bb87c88017138c176800100161f3c3bb81f6801700c401284e305da002c00080330eee1354265882d008203c40948b60806700c45ab80390e3204a43ed403184220002012c031004a1eaa018c4e3020900963de80250326007c192805703260b5c064802d0c4a19bc0f4843d099600fc031402580021f1427182ed00431ddc0e3401f89c600040ed8663048e373431b8293022a1c8a006cbc509ea07741448eab034a1d22005c7a900fe00060858001001639b4005800112f1002e005800d00020066003831303e1004e267849b086e2a32005c0010042113c0008019003e0084009800d1d5e008c0028003004a39ac26481b5001626d40378480804b39ac1388e7c803f00040108013003e1bec75840138042000400c800d0026181473284c915560094545401380420004302800d0002008400c8c511cf200bc18084c900262aaa010c001003200340038a770bd629ac010800300f229a41b784810b9a111c1fa8a75067627cc6d986a51c2a07343178493147d008653b8025004229a2012c02f00b50086017830114ee31440098a3e8033003400080070062003400080070602) (q (ReplayFast.packedGroup 5 0x3400a400f8006001c088400d85da136c26784d300562a62003c00b00060034001800700160004007801113f20ca41238db504fa1532008c00709ba1ca426780f1086e27f2007c003000a00040078011000e137401c8032802315c400384dd00223abc65a8805004e197a008c57100220dbc003805701c613740098cb50cbe090c11d821f05c2357c114857f09a6006a009c57100220dbc02b80e3002618bc71880c1002e0fe437b8b75087a0d1c1a6834b0032145c13a83148033001c74a8437136d005e2b8800700f613744de8229002e090c11d82cf03ae09cc2768557004a15142a3848b0c11005e38d8e8080271a5c01d842511f10046003804d0025003e00180070016000400780391489003e02b8003000a002c54f83f9001e2a241b786b70dee2dd4348843d068e0d34337893b04ea26cc0118462801f0004001800b000e137417784f70ae9003600c8a6a801700041d480030fde000400183b5002a002c0078a750072293c02b800d0dea280a007ca8503922a4c1768a75001a280c0078031157e13d42b78694801f0bb45eb811c801b13741948247024e09f4740400b876a0054001800100f2003401784dd0072003c27a828b0ade2f141098bf70d8a197411b8011011a27cc53480450015004601c8011001e13741098ea4801f00e4007801114ee17345344011819200bc5d3813900a200a2007c30109ba007c1948247024e00f2006c3b500f2005426e80030002003401c801d01920fdc007808d14ee29a453382cd05da004402f8935069e14ac53687750fc9003e00e800f1d5e005c53c88eb007e2a1a00bceaf0072005c521803114a1005e1768eaf005a137402b83cf0042133c00b400f803a00b41fb80c9006a29e45438059088e01540f48937001e203a01ac2ed17ae39ac01084c900d10086018832e803b00d401b8ea4801b005426e8003000213d40068213178a2fdc14586c50476010c020821f05c20084115827f003a055c21e878901e1010e26e821300861b0c4fa4043801a010c757802d17ee08dc14584f50ade011c02b800a808f1b0c52040438d86299a01ec27d03e100de12383291b6a0da201ac9f3048e0ca46da827d0fcd00ae3ba8a9c803f27d450285cd13ed005e54687751521005600a80030fdd00560018007002a299c0018e98802b000c40680030fee0bb40008bd7000602842d1804f00d6007c00a8a751526293c4a2811d14061e3400b4015900601fc00a836105360a941c24015805a1c0c00a86c7065e28fc0bd8a68802b005401680c907ee0f3c3818621190a1b7435282fb105e2a540158a90803b015c74d40038fbe0004001801d09ba) (ReplayFast.packedGroup 0 0x480030fde001400580010006001c0078a7b14d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20644 : (runProg 6 (evenMask 217) (s20644,get4 s20644 0) p20644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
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
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h50 h66 h67 h73 h77 h82 h83 h98 h116
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u19 := (R u83 Z936 83)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s20644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5092,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1245 96),(R Z7317 u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2224,Z3251⟩,⟨⟨Z293,(R (R Z6362 u82 82) u98 98),Z293,Z293⟩,⟨(R u77 Z1506 77),(R Z7535 u82 82),(R u77 Z1506 77),(R u77 Z1506 77)⟩,(R u112 Z2390 112),Z3561⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6832,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1765,(R Z7740 u98 98),Z1765,Z1765⟩,Z2731,Z3876⟩,⟨⟨(R u83 (R (R Z986 u67 67) u81 81) 83),(R (R Z7089 u82 82) u116 116),(R u83 (R (R Z986 u67 67) u81 81) 83),(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,Z2018,(R Z2993 u114 114),Z4746⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5198,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1330,(R Z7358 u98 98),Z1330,Z1330⟩,(R u48 Z2247 48),Z3319⟩,⟨⟨(R Z348 u67 67),(R Z6541 u98 98),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1548 96),(R Z7551 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2467 48),Z3666⟩,⟨⟨(R u77 Z652 77),(R Z6895 u116 116),(R u77 Z652 77),(R u77 Z652 77)⟩,⟨Z1843,(R (R Z7756 u98 98) u116 116),Z1843,Z1843⟩,(R Z2786 u114 114),Z4044⟩,⟨⟨Z1076,Z7181,Z1076,Z1076⟩,(R u112 Z2058 112),Z3049,Z4769⟩⟩,⟨⟨⟨Z186,Z5225,Z186,Z186⟩,⟨(R u83 Z1395 83),(R Z7503 u82 82),(R u83 Z1395 83),(R u83 Z1395 83)⟩,Z2301,Z3384⟩,⟨⟨(R u1 Z408 1),(R Z6657 u116 116),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 Z1603 96),(R Z7633 u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2518 113),Z3760⟩,⟨⟨(R u77 Z703 77),(R Z6955 u82 82),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1920,(R Z7776 u116 116),Z1920,Z1920⟩,Z2833,Z4172⟩,⟨⟨Z1137,(R Z7228 u98 98),Z1137,Z1137⟩,(R Z2131 u73 73),(R (R Z3130 u53 53) u57 57),Z4912⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6045 u82 82),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1451 96),(R Z7519 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2342,Z3488⟩,⟨⟨(R Z511 u66 66),Z6777,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1649 96),(R Z7690 u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 (R u83 Z2616 83) 113),Z3855⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6999 u98 98),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1975 u98 98),(R Z7837 u116 116),(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u113 Z2924 113),Z4392⟩,⟨⟨(R u83 Z1191 83),Z7260,(R u83 Z1191 83),(R u83 Z1191 83)⟩,Z2172,Z3191,Z4936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5105,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1279 u17 17) u57 57),(R Z7337 u116 116),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,Z2230,Z3260⟩,⟨⟨(R Z298 u66 66),(R Z6373 u82 82),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1510,(R Z7539 u82 82),Z1510,Z1510⟩,(R u112 Z2428 112),Z3596⟩,⟨⟨Z593,(R (R Z6842 u98 98) u116 116),Z593,Z593⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z7744 u98 98),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z2748,Z3884⟩,⟨⟨(R Z1014 u19 19),(R Z7093 u82 82),(R Z1014 u19 19),(R Z1014 u19 19)⟩,Z2023,(R Z2998 u114 114),Z4753⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5206,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1339,(R Z7364 u116 116),Z1339,Z1339⟩,(R u112 Z2273 112),Z3325⟩,⟨⟨Z354,(R Z6557 u98 98),Z354,Z354⟩,⟨(R u96 Z1558 96),(R (R Z7555 u82 82) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2473 112),Z3699⟩,⟨⟨(R u77 Z659 77),(R Z6918 u82 82),(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z7760 u98 98),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,Z2797,Z4064⟩,⟨⟨(R Z1093 u81 81),Z7187,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u112 Z2067 112),Z3054,Z4774⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5237,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u83 Z1401 83),(R Z7507 u82 82),(R u83 Z1401 83),(R u83 Z1401 83)⟩,(R Z2318 u13 13),Z3395⟩,⟨⟨(R u1 Z421 1),Z6714,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1607 96),(R (R Z7646 u98 98) u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u50 (R u49 Z2525 49) 50),Z3821⟩,⟨⟨(R u77 Z707 77),(R Z6972 u98 98),(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1929,Z7788,Z1929,Z1929⟩,Z2837,Z4192⟩,⟨⟨(R Z1146 u82 82),Z7241,(R Z1146 u82 82),(R Z1146 u82 82)⟩,Z2136,Z3153,Z4921⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6081,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1466,(R (R Z7523 u82 82) u98 98),Z1466,Z1466⟩,(R u48 Z2360 48),Z3515⟩,⟨⟨Z525,(R (R Z6796 u82 82) u98 98),Z525,Z525⟩,⟨(R u96 Z1656 96),(R Z7694 u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2647,Z3860⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7024 u116 116),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1980,(R u113 Z2933 113),Z4644⟩,⟨⟨(R u32 Z1210 32),Z7271,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R Z2186 u98 98),Z3206,Z5059⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z5114,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R (R Z1301 u73 73) u81 81),Z7346,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2235,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z326,(R Z6389 u82 82),Z326,Z326⟩,⟨Z1519,(R Z7543 u82 82),Z1519,Z1519⟩,(R u112 Z2432 112),Z3645⟩,⟨⟨Z611,(R Z6847 u98 98),Z611,Z611⟩,⟨(R Z1813 u67 67),(R (R Z7748 u98 98) u116 116),(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2754,Z3980⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z7160 u116 116),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,Z2028,(R (R Z3025 u51 51) u57 57),Z4759⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5213,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1354 u82 82),Z7376,(R Z1354 u82 82),(R Z1354 u82 82)⟩,(R u112 Z2280 112),Z3333⟩,⟨⟨Z385,(R Z6577 u116 116),Z385,Z385⟩,⟨(R u32 Z1575 32),(R Z7559 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2481 112),Z3706⟩,⟨⟨(R u77 (R Z667 u73 73) 77),(R Z6947 u82 82),(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1871,(R Z7764 u98 98),Z1871,Z1871⟩,(R (R Z2813 u51 51) u53 53),Z4100⟩,⟨⟨Z1101,(R Z7207 u82 82),Z1101,Z1101⟩,(R u112 Z2074 112),(R Z3100 u116 116),Z4779⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5259,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u83 Z1406 83),(R Z7511 u82 82),(R u83 Z1406 83),(R u83 Z1406 83)⟩,(R u77 Z2331 77),Z3430⟩,⟨⟨Z497,Z6728,Z497,Z497⟩,⟨(R u32 Z1637 32),(R Z7650 u98 98),(R u32 Z1637 32),(R u32 Z1637 32)⟩,(R u50 (R u49 Z2529 49) 50),Z3825⟩,⟨⟨(R Z747 u13 13),Z6984,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1950,Z7795,Z1950,Z1950⟩,Z2865,Z4216⟩,⟨⟨(R u83 Z1175 83),(R Z7249 u98 98),(R u83 Z1175 83),(R u83 Z1175 83)⟩,Z2145,Z3157,Z4926⟩⟩,⟨⟨⟨Z247,(R Z6193 u98 98),Z247,Z247⟩,⟨(R Z1490 u13 13),(R (R Z7527 u82 82) u98 98),(R Z1490 u13 13),(R Z1490 u13 13)⟩,(R u112 Z2376 112),Z3522⟩,⟨⟨Z537,(R (R Z6800 u82 82) u116 116),Z537,Z537⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7720 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2713 113),Z3868⟩,⟨⟨Z894,(R Z7058 u98 98),Z894,Z894⟩,Z1993,(R u113 Z2939 113),Z4692⟩,⟨⟨(R u96 Z1229 96),(R Z7309 u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2201,Z3211,Z5065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5144,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1307,(R Z7354 u98 98),Z1307,Z1307⟩,Z2239,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z334,(R Z6493 u98 98),Z334,Z334⟩,⟨(R u32 Z1534 32),(R Z7547 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2436 112),Z3653⟩,⟨⟨Z617,(R Z6857 u116 116),Z617,Z617⟩,⟨Z1818,(R Z7752 u98 98),Z1818,Z1818⟩,(R Z2781 u114 114),Z3996⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z7176,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,(R u48 Z2039 48),Z3032,Z4763⟩⟩,⟨⟨⟨Z164,Z5217,Z164,Z164⟩,⟨Z1376,(R Z7387 u116 116),Z1376,Z1376⟩,(R u112 Z2287 112),Z3343⟩,⟨⟨Z401,Z6601,Z401,Z401⟩,⟨(R u96 Z1599 96),(R Z7563 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2512 113),Z3739⟩,⟨⟨(R Z694 u13 13),(R Z6951 u82 82),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7768 u98 98),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2821,Z4152⟩,⟨⟨Z1125,(R Z7211 u82 82),Z1125,Z1125⟩,(R (R Z2107 u33 33) u57 57),Z3108,Z4906⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5631,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1444 96),(R Z7515 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2338,Z3456⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z6765 u82 82),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1644 96),(R Z7675 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2612 113),Z3831⟩,⟨⟨(R u77 Z764 77),(R (R Z6995 u98 98) u116 116),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1966,(R Z7807 u116 116),Z1966,Z1966⟩,Z2890,Z4308⟩,⟨⟨(R u83 Z1185 83),(R Z7254 u98 98),(R u83 Z1185 83),(R u83 Z1185 83)⟩,Z2162,Z3182,Z4932⟩⟩,⟨⟨⟨Z275,Z6249,Z275,Z275⟩,⟨Z1501,(R Z7531 u82 82),Z1501,Z1501⟩,(R u112 Z2386 112),Z3555⟩,⟨⟨Z557,(R Z6804 u82 82),Z557,Z557⟩,⟨(R u50 Z1728 50),(R Z7736 u98 98),(R u50 Z1728 50),(R u50 Z1728 50)⟩,(R u113 Z2720 113),Z3872⟩,⟨⟨(R Z904 u17 17),(R (R Z7085 u82 82) u98 98),(R Z904 u17 17),(R Z904 u17 17)⟩,Z2009,Z2965,Z4736⟩,⟨⟨(R u96 Z1238 96),(R Z7313 u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2209,Z3235,Z5072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5094,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1247 96),(R Z7318 u82 82),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2225,Z3252⟩,⟨⟨(R Z294 u66 66),(R (R Z6363 u82 82) u98 98),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1507,(R Z7536 u82 82),Z1507,Z1507⟩,(R u48 Z2405 48),Z3566⟩,⟨⟨Z565,(R Z6839 u98 98),Z565,Z565⟩,⟨Z1770,(R Z7741 u98 98),Z1770,Z1770⟩,Z2734,Z3878⟩,⟨⟨(R u83 (R (R Z988 u67 67) u81 81) 83),(R Z7090 u82 82),(R u83 (R (R Z988 u67 67) u81 81) 83),(R u83 (R (R Z988 u67 67) u81 81) 83)⟩,Z2019,(R Z2994 u114 114),Z4749⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5200,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1333,(R Z7359 u98 98),Z1333,Z1333⟩,(R u48 Z2253 48),Z3320⟩,⟨⟨(R Z349 u67 67),(R (R Z6546 u98 98) u116 116),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1549 96),(R (R Z7552 u82 82) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2469 48),Z3668⟩,⟨⟨(R u77 Z653 77),(R Z6903 u82 82),(R u77 Z653 77),(R u77 Z653 77)⟩,⟨Z1844,(R (R Z7757 u98 98) u116 116),Z1844,Z1844⟩,Z2787,Z4052⟩,⟨⟨(R Z1089 u81 81),(R Z7182 u116 116),(R Z1089 u81 81),(R Z1089 u81 81)⟩,(R u112 Z2061 112),Z3050,Z4770⟩⟩,⟨⟨⟨Z187,Z5226,Z187,Z187⟩,⟨(R u83 Z1397 83),(R Z7504 u82 82),(R u83 Z1397 83),(R u83 Z1397 83)⟩,Z2306,Z3385⟩,⟨⟨(R u1 Z414 1),Z6685,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1604 96),(R Z7643 u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R u113 (R Z2521 u81 81) 113) u114 114),Z3762⟩,⟨⟨(R u77 Z704 77),(R Z6956 u82 82),(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1922,(R Z7783 u116 116),Z1922,Z1922⟩,Z2834,Z4176⟩,⟨⟨Z1141,(R Z7238 u98 98),Z1141,Z1141⟩,(R Z2133 u73 73),(R (R Z3131 u53 53) u57 57),Z4913⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6061 u98 98),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1452 96),(R Z7520 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2348,Z3509⟩,⟨⟨Z512,Z6778,Z512,Z512⟩,⟨(R u96 Z1651 96),(R (R Z7691 u98 98) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 (R u83 Z2617 83) 113),Z3856⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7000 u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1976 u98 98),(R Z7840 u116 116),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u113 Z2927 113),Z4440⟩,⟨⟨(R u83 Z1192 83),Z7261,(R u83 Z1192 83),(R u83 Z1192 83)⟩,Z2178,Z3192,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5107,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1280 u17 17) u57 57),Z7339,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,Z2231,Z3261⟩,⟨⟨Z310,(R (R Z6378 u82 82) u116 116),Z310,Z310⟩,⟨(R u77 Z1511 77),(R (R Z7540 u82 82) u116 116),(R u77 Z1511 77),(R u77 Z1511 77)⟩,(R u112 Z2429 112),Z3613⟩,⟨⟨Z595,(R Z6844 u98 98),Z595,Z595⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7745 u98 98),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z2749,Z3885⟩,⟨⟨Z1015,(R Z7094 u82 82),Z1015,Z1015⟩,Z2024,Z2999,Z4754⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5209,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1340,Z7366,Z1340,Z1340⟩,(R u112 Z2274 112),Z3326⟩,⟨⟨Z379,(R Z6565 u98 98),Z379,Z379⟩,⟨(R u96 Z1559 96),(R (R Z7556 u82 82) u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2474 112),Z3701⟩,⟨⟨(R u77 Z660 77),(R Z6922 u98 98),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z7761 u98 98),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,Z2807,Z4068⟩,⟨⟨(R Z1094 u81 81),(R Z7204 u82 82),(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R u112 Z2070 112),Z3075,Z4775⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5239,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1402,(R Z7508 u82 82),Z1402,Z1402⟩,Z2327,Z3424⟩,⟨⟨(R u1 Z426 1),(R Z6717 u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1608 96),(R Z7647 u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u50 (R u49 Z2526 49) 50),Z3822⟩,⟨⟨Z723,Z6973,Z723,Z723⟩,⟨Z1930,Z7792,Z1930,Z1930⟩,Z2838,Z4196⟩,⟨⟨(R Z1147 u82 82),(R Z7242 u116 116),(R Z1147 u82 82),(R Z1147 u82 82)⟩,Z2140,Z3154,Z4922⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),(R Z6113 u82 82),(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1477,(R (R Z7524 u82 82) u98 98),Z1477,Z1477⟩,(R u48 Z2361 48),Z3517⟩,⟨⟨Z531,(R Z6797 u82 82),Z531,Z531⟩,⟨(R u96 Z1658 96),(R Z7695 u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2648,Z3861⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7037,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1984,(R u113 Z2934 113),Z4652⟩,⟨⟨(R u32 Z1215 32),(R Z7282 u116 116),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2187 u98 98),Z3207,Z5060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5138,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1304 u73 73) u81 81),(R Z7347 u116 116),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2236,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z328,(R Z6397 u82 82),Z328,Z328⟩,⟨(R u32 Z1520 32),(R Z7544 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2433 112),Z3647⟩,⟨⟨Z612,Z6852,Z612,Z612⟩,⟨(R Z1814 u67 67),(R Z7749 u98 98),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2775,Z3984⟩,⟨⟨Z1042,(R Z7161 u116 116),Z1042,Z1042⟩,Z2029,Z3029,Z4760⟩⟩,⟨⟨⟨(R Z113 u19 19),Z5214,(R Z113 u19 19),(R Z113 u19 19)⟩,⟨(R Z1355 u82 82),Z7382,(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u112 Z2281 112),Z3335⟩,⟨⟨Z386,Z6581,Z386,Z386⟩,⟨(R u32 Z1576 32),(R Z7560 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2483 112),Z3708⟩,⟨⟨(R u77 (R Z669 u73 73) 77),(R Z6948 u82 82),(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1873,(R Z7765 u98 98),Z1873,Z1873⟩,Z2816,Z4116⟩,⟨⟨Z1102,(R Z7208 u82 82),Z1102,Z1102⟩,(R u112 Z2076 112),(R Z3103 u116 116),Z4780⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5261,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1409,(R (R Z7512 u82 82) u98 98),Z1409,Z1409⟩,Z2332,Z3433⟩,⟨⟨Z498,(R Z6734 u82 82),Z498,Z498⟩,⟨(R u32 Z1638 32),(R Z7651 u98 98),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u50 (R u49 Z2530 49) 50),Z3826⟩,⟨⟨(R Z748 u13 13),(R Z6992 u98 98),(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1953,Z7796,Z1953,Z1953⟩,Z2866,Z4220⟩,⟨⟨Z1177,(R Z7250 u98 98),Z1177,Z1177⟩,Z2146,Z3158,Z4927⟩⟩,⟨⟨⟨Z261,Z6205,Z261,Z261⟩,⟨(R u77 Z1498 77),(R (R Z7528 u82 82) u98 98),(R u77 Z1498 77),(R u77 Z1498 77)⟩,(R u112 Z2377 112),Z3524⟩,⟨⟨Z538,(R Z6801 u82 82),Z538,Z538⟩,⟨Z1723,(R Z7733 u98 98),Z1723,Z1723⟩,(R u113 Z2714 113),Z3869⟩,⟨⟨(R u50 Z901 50),(R Z7062 u116 116),(R u50 Z901 50),(R u50 Z901 50)⟩,Z1995,Z2946,Z4733⟩,⟨⟨(R u96 Z1232 96),(R (R Z7310 u82 82) u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2203,Z3222,Z5066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5193,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1315,(R Z7355 u98 98),Z1315,Z1315⟩,Z2240,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z336,Z6505,Z336,Z336⟩,⟨(R u32 Z1535 32),(R Z7548 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2437 112),Z3658⟩,⟨⟨(R u77 Z646 77),Z6862,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨Z1822,(R Z7753 u98 98),Z1822,Z1822⟩,(R Z2782 u114 114),Z4000⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z7177,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,(R u48 Z2041 48),Z3044,Z4764⟩⟩,⟨⟨⟨Z165,Z5218,Z165,Z165⟩,⟨(R u83 Z1388 83),Z7394,(R u83 Z1388 83),(R u83 Z1388 83)⟩,Z2292,Z3352⟩,⟨⟨Z403,Z6633,Z403,Z403⟩,⟨(R u96 Z1600 96),(R Z7564 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2513 113),Z3741⟩,⟨⟨(R Z695 u13 13),(R Z6952 u82 82),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7770 u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2822,Z4160⟩,⟨⟨Z1129,(R Z7212 u82 82),Z1129,Z1129⟩,(R (R Z2108 u33 33) u57 57),Z3109,Z4907⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5767,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1445 96),(R (R Z7516 u82 82) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u77 Z2339 77),Z3460⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z6769 u98 98),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1645 96),Z7680,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2613 113),Z3832⟩,⟨⟨(R u77 Z765 77),(R Z6996 u98 98),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1970,(R Z7818 u116 116),Z1970,Z1970⟩,(R Z2891 u116 116),Z4340⟩,⟨⟨(R u83 Z1186 83),(R Z7255 u98 98),(R u83 Z1186 83),(R u83 Z1186 83)⟩,Z2166,Z3184,Z4933⟩⟩,⟨⟨⟨Z276,Z6265,Z276,Z276⟩,⟨(R u77 Z1502 77),(R Z7532 u82 82),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u112 Z2387 112),Z3557⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6805 u82 82),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u50 Z1729 50),(R Z7737 u98 98),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R u113 Z2724 113),Z3873⟩,⟨⟨(R u83 Z967 83),(R Z7086 u82 82),(R u83 Z967 83),(R u83 Z967 83)⟩,Z2013,(R u50 Z2966 50),Z4737⟩,⟨⟨(R u96 Z1241 96),(R (R Z7314 u82 82) u116 116),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2217,Z3248,Z5074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5096,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1254,(R Z7319 u82 82),Z1254,Z1254⟩,Z2226,Z3258⟩,⟨⟨(R Z295 u66 66),(R (R Z6364 u82 82) u98 98),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u77 Z1508 77),(R Z7537 u82 82),(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u48 Z2406 48),Z3594⟩,⟨⟨Z567,(R Z6840 u98 98),Z567,Z567⟩,⟨Z1783,(R (R Z7742 u98 98) u116 116),Z1783,Z1783⟩,(R u50 Z2746 50),Z3879⟩,⟨⟨Z989,(R Z7091 u82 82),Z989,Z989⟩,Z2020,(R Z2996 u114 114),Z4751⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5202,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1336,(R Z7360 u98 98),Z1336,Z1336⟩,(R u48 Z2255 48),Z3321⟩,⟨⟨(R Z352 u67 67),(R (R Z6548 u98 98) u116 116),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1556 96),(R (R Z7553 u82 82) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2471 48),Z3670⟩,⟨⟨(R u77 Z654 77),(R Z6907 u98 98),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1851,(R (R Z7758 u98 98) u116 116),Z1851,Z1851⟩,Z2795,Z4056⟩,⟨⟨(R Z1090 u81 81),Z7183,(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R u112 Z2064 112),Z3051,Z4771⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5228,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1398,(R Z7505 u82 82),Z1398,Z1398⟩,Z2307,Z3386⟩,⟨⟨(R u1 Z415 1),Z6697,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1605 96),(R Z7644 u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u50 (R u49 Z2523 49) 50),Z3763⟩,⟨⟨(R u77 Z705 77),(R Z6957 u82 82),(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1923,(R Z7785 u116 116),Z1923,Z1923⟩,Z2835,Z4184⟩,⟨⟨(R Z1142 u82 82),Z7239,(R Z1142 u82 82),(R Z1142 u82 82)⟩,(R Z2134 u73 73),Z3147,Z4915⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z6065,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u96 Z1456 96),(R Z7521 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2349 48),Z3510⟩,⟨⟨Z518,(R Z6794 u82 82),Z518,Z518⟩,⟨(R u96 Z1652 96),(R Z7692 u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u50 Z2639 50),Z3857⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7005,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1977,(R Z7841 u116 116),Z1977,Z1977⟩,(R u113 Z2928 113),Z4584⟩,⟨⟨(R u83 Z1193 83),Z7263,(R u83 Z1193 83),(R u83 Z1193 83)⟩,(R Z2183 u98 98),Z3193,Z5057⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5109,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1281,(R Z7343 u98 98),Z1281,Z1281⟩,Z2232,Z3262⟩,⟨⟨Z321,(R (R Z6380 u82 82) u116 116),Z321,Z321⟩,⟨(R u77 Z1512 77),(R Z7541 u82 82),(R u77 Z1512 77),(R u77 Z1512 77)⟩,(R u112 Z2430 112),Z3620⟩,⟨⟨Z605,(R Z6845 u98 98),Z605,Z605⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z7746 u98 98),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z2750,Z3886⟩,⟨⟨(R u83 Z1021 83),(R (R Z7131 u98 98) u116 116),(R u83 Z1021 83),(R u83 Z1021 83)⟩,Z2026,(R (R Z3020 u51 51) u57 57),Z4757⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5211,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1343,Z7368,Z1343,Z1343⟩,(R u112 Z2275 112),Z3327⟩,⟨⟨Z380,(R Z6567 u98 98),Z380,Z380⟩,⟨(R u96 Z1560 96),(R Z7557 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2477 112),Z3703⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z6924,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z7762 u98 98),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R (R Z2808 u51 51) u53 53),Z4072⟩,⟨⟨Z1095,(R (R Z7205 u82 82) u98 98),Z1095,Z1095⟩,(R u112 Z2071 112),Z3078,Z4777⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5241,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u83 Z1403 83),(R Z7509 u82 82),(R u83 Z1403 83),(R u83 Z1403 83)⟩,(R u77 Z2328 77),Z3427⟩,⟨⟨Z459,(R Z6721 u98 98),Z459,Z459⟩,⟨(R u32 Z1630 32),(R Z7648 u98 98),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u50 (R u49 Z2527 49) 50),Z3823⟩,⟨⟨Z724,Z6980,Z724,Z724⟩,⟨Z1931,Z7793,Z1931,Z1931⟩,Z2839,Z4200⟩,⟨⟨Z1148,Z7246,Z1148,Z1148⟩,Z2143,Z3155,Z4923⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z6133,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1484,(R (R (R Z7525 u82 82) u98 98) u116 116),Z1484,Z1484⟩,(R u48 Z2364 48),Z3519⟩,⟨⟨Z534,(R Z6798 u82 82),Z534,Z534⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7696 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2708 113),Z3862⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7039 u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1989,(R u113 Z2936 113),Z4668⟩,⟨⟨(R u32 Z1219 32),Z7289,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R Z2188 u98 98),Z3208,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5140,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1305 u73 73) u81 81),Z7352,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2237,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z329,(R Z6453 u98 98),Z329,Z329⟩,⟨(R u32 Z1532 32),(R Z7545 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2434 112),Z3649⟩,⟨⟨Z614,Z6854,Z614,Z614⟩,⟨(R Z1815 u67 67),(R Z7750 u98 98),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2776,Z3988⟩,⟨⟨Z1044,(R Z7162 u116 116),Z1044,Z1044⟩,(R u48 Z2035 48),Z3030,Z4761⟩⟩,⟨⟨⟨Z141,Z5215,Z141,Z141⟩,⟨(R Z1359 u82 82),(R Z7383 u116 116),(R Z1359 u82 82),(R Z1359 u82 82)⟩,(R u112 Z2285 112),Z3337⟩,⟨⟨Z391,Z6585,Z391,Z391⟩,⟨(R u32 Z1579 32),(R Z7561 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2487 112),Z3710⟩,⟨⟨(R u77 (R Z670 u73 73) 77),(R (R Z6949 u82 82) u98 98),(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7766 u98 98),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z2818,Z4124⟩,⟨⟨Z1105,(R (R Z7209 u82 82) u116 116),Z1105,Z1105⟩,Z2083,(R Z3104 u116 116),Z4782⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5266,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1426 32),(R Z7513 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u77 Z2334 77),Z3452⟩,⟨⟨Z501,(R Z6750 u82 82),Z501,Z501⟩,⟨(R u32 Z1639 32),(R Z7654 u116 116),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u50 (R u49 Z2531 49) 50),Z3828⟩,⟨⟨(R u77 Z761 77),(R Z6993 u98 98),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1958,(R Z7797 u116 116),Z1958,Z1958⟩,Z2869,Z4228⟩,⟨⟨(R u83 Z1180 83),(R (R Z7251 u98 98) u116 116),(R u83 Z1180 83),(R u83 Z1180 83)⟩,Z2156,Z3179,Z4928⟩⟩,⟨⟨⟨Z269,Z6221,Z269,Z269⟩,⟨Z1499,(R (R Z7529 u82 82) u98 98),Z1499,Z1499⟩,(R u112 Z2378 112),Z3525⟩,⟨⟨Z544,(R Z6802 u82 82),Z544,Z544⟩,⟨(R u50 Z1724 50),(R Z7734 u98 98),(R u50 Z1724 50),(R u50 Z1724 50)⟩,(R u113 Z2718 113),Z3870⟩,⟨⟨(R u50 Z902 50),(R Z7083 u82 82),(R u50 Z902 50),(R u50 Z902 50)⟩,Z1996,Z2959,Z4734⟩,⟨⟨(R u96 Z1235 96),(R Z7311 u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2204,Z3228,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5194,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1316,(R (R Z7356 u98 98) u116 116),Z1316,Z1316⟩,Z2241,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z346,(R Z6537 u98 98),Z346,Z346⟩,⟨(R u96 Z1546 96),(R Z7549 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2460 48),Z3663⟩,⟨⟨(R u77 Z647 77),(R Z6873 u116 116),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1826,(R (R Z7754 u98 98) u116 116),Z1826,Z1826⟩,(R Z2783 u114 114),Z4008⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z7178 u98 98),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,(R u48 Z2047 48),Z3047,Z4767⟩⟩,⟨⟨⟨Z184,Z5220,Z184,Z184⟩,⟨Z1389,Z7397,Z1389,Z1389⟩,Z2295,Z3372⟩,⟨⟨Z404,Z6641,Z404,Z404⟩,⟨(R u96 Z1601 96),(R Z7565 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2515 113),Z3756⟩,⟨⟨Z697,(R (R Z6953 u82 82) u116 116),Z697,Z697⟩,⟨Z1899,Z7772,Z1899,Z1899⟩,Z2823,Z4164⟩,⟨⟨Z1130,(R Z7213 u82 82),Z1130,Z1130⟩,(R (R Z2109 u33 33) u57 57),Z3115,Z4910⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1446 96),(R Z7517 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u77 Z2340 77),Z3465⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z6771,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1647 96),(R Z7688 u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 (R u83 Z2614 83) 113),Z3852⟩,⟨⟨Z775,(R Z6997 u98 98),Z775,Z775⟩,⟨(R Z1972 u98 98),(R Z7833 u116 116),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R Z2892 u116 116),Z4348⟩,⟨⟨(R u83 Z1187 83),(R Z7256 u98 98),(R u83 Z1187 83),(R u83 Z1187 83)⟩,Z2168,Z3189,Z4934⟩⟩,⟨⟨⟨Z287,(R Z6357 u82 82),Z287,Z287⟩,⟨(R u77 Z1504 77),(R (R Z7533 u82 82) u116 116),(R u77 Z1504 77),(R u77 Z1504 77)⟩,(R u112 Z2388 112),Z3559⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6819 u98 98),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u50 Z1731 50),(R Z7738 u98 98),(R u50 Z1731 50),(R u50 Z1731 50)⟩,(R u113 Z2725 113),Z3874⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),(R Z7087 u82 82),(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,Z2014,Z2988,Z4738⟩,⟨⟨(R u96 Z1242 96),(R Z7315 u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2219,Z3249,Z5080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5098,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1278 u17 17) u57 57),(R Z7333 u98 98),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,Z2229,Z3259⟩,⟨⟨(R Z296 u66 66),(R Z6365 u82 82),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u77 Z1509 77),(R Z7538 u82 82),(R u77 Z1509 77),(R u77 Z1509 77)⟩,(R u48 Z2411 48),Z3595⟩,⟨⟨Z591,(R Z6841 u98 98),Z591,Z591⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7743 u98 98),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u50 Z2747 50),Z3881⟩,⟨⟨(R Z1010 u19 19),(R Z7092 u82 82),(R Z1010 u19 19),(R Z1010 u19 19)⟩,Z2021,(R Z2997 u114 114),Z4752⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5203,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1337,(R Z7361 u98 98),Z1337,Z1337⟩,(R u112 Z2269 112),Z3323⟩,⟨⟨Z353,(R Z6549 u98 98),Z353,Z353⟩,⟨(R u96 Z1557 96),(R (R Z7554 u82 82) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2472 112),Z3672⟩,⟨⟨(R u77 Z658 77),Z6909,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨Z1853,(R Z7759 u98 98),Z1853,Z1853⟩,Z2796,Z4060⟩,⟨⟨(R Z1091 u81 81),Z7184,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u112 Z2065 112),Z3052,Z4773⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5236,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u83 Z1400 83),(R (R Z7506 u82 82) u116 116),(R u83 Z1400 83),(R u83 Z1400 83)⟩,Z2312,Z3388⟩,⟨⟨(R u1 Z420 1),Z6705,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1606 96),(R Z7645 u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u50 (R u49 Z2524 49) 50),Z3820⟩,⟨⟨(R u77 Z706 77),(R Z6958 u82 82),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1924,(R Z7786 u116 116),Z1924,Z1924⟩,Z2836,Z4188⟩,⟨⟨(R Z1144 u82 82),Z7240,(R Z1144 u82 82),(R Z1144 u82 82)⟩,(R Z2135 u73 73),Z3152,Z4916⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6073,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1458 96),(R (R Z7522 u82 82) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2350 48),Z3514⟩,⟨⟨Z524,(R Z6795 u82 82),Z524,Z524⟩,⟨(R u96 Z1654 96),(R Z7693 u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2646,Z3859⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7015,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1978,(R u113 Z2930 113),Z4628⟩,⟨⟨Z1198,Z7264,Z1198,Z1198⟩,(R Z2184 u98 98),Z3202,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5111,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1284,Z7345,Z1284,Z1284⟩,Z2234,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z323,(R Z6381 u82 82),Z323,Z323⟩,⟨Z1514,(R Z7542 u82 82),Z1514,Z1514⟩,(R u112 Z2431 112),Z3644⟩,⟨⟨Z606,(R Z6846 u98 98),Z606,Z606⟩,⟨Z1796,(R Z7747 u98 98),Z1796,Z1796⟩,(R u50 Z2753 50),Z3976⟩,⟨⟨(R u83 Z1023 83),(R Z7134 u98 98),(R u83 Z1023 83),(R u83 Z1023 83)⟩,Z2027,(R (R Z3023 u51 51) u57 57),Z4758⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5212,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1352,Z7369,Z1352,Z1352⟩,(R u112 Z2279 112),Z3328⟩,⟨⟨Z382,Z6569,Z382,Z382⟩,⟨(R u96 Z1561 96),(R Z7558 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2478 112),Z3704⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z6928,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z7763 u98 98),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,(R (R Z2810 u51 51) u53 53),Z4080⟩,⟨⟨Z1100,(R Z7206 u82 82),Z1100,Z1100⟩,(R u112 Z2073 112),Z3081,Z4778⟩⟩,⟨⟨⟨Z194,Z5258,Z194,Z194⟩,⟨(R u83 Z1404 83),(R Z7510 u82 82),(R u83 Z1404 83),(R u83 Z1404 83)⟩,(R u77 Z2330 77),Z3428⟩,⟨⟨Z472,Z6723,Z472,Z472⟩,⟨(R u32 Z1634 32),(R Z7649 u98 98),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u50 (R u49 Z2528 49) 50),Z3824⟩,⟨⟨Z741,(R Z6982 u98 98),Z741,Z741⟩,⟨Z1934,Z7794,Z1934,Z1934⟩,Z2840,Z4212⟩,⟨⟨Z1164,Z7247,Z1164,Z1164⟩,Z2144,Z3156,Z4924⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6177 u82 82),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1489 u13 13),(R (R Z7526 u82 82) u98 98),(R Z1489 u13 13),(R Z1489 u13 13)⟩,(R u112 Z2375 112),Z3521⟩,⟨⟨Z536,(R Z6799 u82 82),Z536,Z536⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7712 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2712 113),Z3866⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7054 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1990,(R u113 Z2937 113),Z4688⟩,⟨⟨(R u32 Z1221 32),(R Z7308 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2189,Z3210,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5142,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1306 u73 73) u81 81),(R Z7353 u98 98),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2238,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z330,(R Z6469 u116 116),Z330,Z330⟩,⟨(R u32 Z1533 32),(R (R Z7546 u82 82) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2435 112),Z3651⟩,⟨⟨Z616,Z6855,Z616,Z616⟩,⟨(R Z1817 u67 67),(R Z7751 u98 98),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2780,Z3992⟩,⟨⟨Z1050,(R Z7174 u82 82),Z1050,Z1050⟩,(R u48 Z2038 48),Z3031,Z4762⟩⟩,⟨⟨⟨Z160,Z5216,Z160,Z160⟩,⟨Z1360,(R Z7384 u116 116),Z1360,Z1360⟩,(R u112 Z2286 112),Z3339⟩,⟨⟨Z392,Z6597,Z392,Z392⟩,⟨(R u32 Z1582 32),(R Z7562 u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2511 113),Z3733⟩,⟨⟨Z671,(R Z6950 u82 82),Z671,Z671⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7767 u98 98),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z2819,Z4132⟩,⟨⟨Z1124,(R Z7210 u82 82),Z1124,Z1124⟩,Z2084,Z3105,Z4904⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5291,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1440 96),(R Z7514 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u77 Z2337 77),Z3455⟩,⟨⟨Z504,(R Z6754 u98 98),Z504,Z504⟩,⟨(R u96 Z1643 96),Z7656,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u50 (R u49 Z2532 49) 50),Z3829⟩,⟨⟨(R u77 Z763 77),(R Z6994 u98 98),(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1960,(R Z7803 u116 116),Z1960,Z1960⟩,Z2870,Z4248⟩,⟨⟨(R u83 Z1181 83),(R Z7253 u98 98),(R u83 Z1181 83),(R u83 Z1181 83)⟩,Z2159,Z3181,Z4929⟩⟩,⟨⟨⟨Z270,(R Z6237 u82 82),Z270,Z270⟩,⟨(R u77 Z1500 77),(R (R Z7530 u82 82) u98 98),(R u77 Z1500 77),(R u77 Z1500 77)⟩,(R u112 Z2385 112),Z3553⟩,⟨⟨Z548,(R Z6803 u82 82),Z548,Z548⟩,⟨(R u50 Z1726 50),(R (R Z7735 u98 98) u116 116),(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R u113 Z2719 113),Z3871⟩,⟨⟨(R u50 Z903 50),(R Z7084 u82 82),(R u50 Z903 50),(R u50 Z903 50)⟩,Z2004,(R u50 Z2961 50),Z4735⟩,⟨⟨(R u96 Z1236 96),(R Z7312 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2205,Z3234,Z5070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5197,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1317,(R Z7357 u98 98),Z1317,Z1317⟩,Z2242,Z3317⟩,⟨⟨(R Z347 u67 67),(R Z6539 u98 98),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1547 96),(R Z7550 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2464 48),Z3665⟩,⟨⟨(R u77 Z648 77),(R Z6887 u82 82),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1828,(R (R Z7755 u98 98) u116 116),Z1828,Z1828⟩,(R Z2785 u114 114),Z4028⟩,⟨⟨Z1072,Z7179,Z1072,Z1072⟩,(R u48 Z2050 48),Z3048,Z4768⟩⟩,⟨⟨⟨Z185,Z5222,Z185,Z185⟩,⟨(R u83 Z1394 83),(R (R Z7502 u82 82) u98 98),(R u83 Z1394 83),(R u83 Z1394 83)⟩,Z2300,Z3375⟩,⟨⟨Z405,Z6649,Z405,Z405⟩,⟨(R u96 Z1602 96),(R Z7566 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2516 113),Z3759⟩,⟨⟨(R u77 Z702 77),(R Z6954 u82 82),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1919,Z7775,Z1919,Z1919⟩,Z2830,Z4168⟩,⟨⟨Z1131,(R Z7214 u82 82),Z1131,Z1131⟩,Z2110,Z3121,Z4911⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z6029,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u96 Z1450 96),(R Z7518 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u77 Z2341 77),Z3467⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z6772,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1648 96),(R Z7689 u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2615 113),Z3854⟩,⟨⟨Z777,(R Z6998 u98 98),Z777,Z777⟩,⟨(R Z1973 u98 98),(R Z7834 u116 116),(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u113 Z2921 113),Z4364⟩,⟨⟨Z1188,Z7257,Z1188,Z1188⟩,Z2169,Z3190,Z4935⟩⟩,⟨⟨⟨Z288,(R (R Z6361 u82 82) u98 98),Z288,Z288⟩,⟨Z1505,(R Z7534 u82 82),Z1505,Z1505⟩,(R u112 Z2389 112),Z3560⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z6831,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u50 Z1732 50),(R Z7739 u98 98),(R u50 Z1732 50),(R u50 Z1732 50)⟩,(R u113 Z2726 113),Z3875⟩,⟨⟨(R u83 (R (R Z985 u67 67) u81 81) 83),(R Z7088 u82 82),(R u83 (R (R Z985 u67 67) u81 81) 83),(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,Z2015,Z2991,Z4740⟩,⟨⟨(R u96 Z1244 96),(R Z7316 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2223,Z3250,Z5082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20644 ok20644)
