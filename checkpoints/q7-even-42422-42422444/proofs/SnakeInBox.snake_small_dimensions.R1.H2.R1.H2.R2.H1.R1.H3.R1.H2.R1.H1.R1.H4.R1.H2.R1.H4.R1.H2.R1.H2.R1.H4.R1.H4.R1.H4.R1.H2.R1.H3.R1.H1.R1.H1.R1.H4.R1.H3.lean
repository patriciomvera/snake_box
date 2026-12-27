import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s9121 : Store4 := (node (node (node (node (node (lf 57349) (lf 1827033) (lf 57349) (lf 57349)) (node (lf 954862087250813074) (lf 3187075) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11879702697) (lf 1720402) (lf 11879702697) (lf 11879702697)) (lf 2703436)) (node (node (lf 2617368583) (lf 3096700) (lf 2617368583) (lf 2617368583)) (node (lf 828746454143238280) (lf 5460866824533992112136) (lf 828746454143238280) (lf 828746454143238280)) (lf 3691307031) (lf 14027399313)) (node (node (lf 756688309946753158) (lf 3211535) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 122058542669966) (lf 81373255860236) (lf 122058542669966) (lf 122058542669966)) (lf 8389107765) (lf 65426781003799)) (node (node (lf 113811198828687) (lf 3342663) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416524455) (lf 82473304375316) (lf 12416524455) (lf 12416524455)) (lf 598021) (lf 14899970267))) (node (node (node (lf 1204363) (lf 1777873) (lf 1204363) (lf 1204363)) (node (lf 47830836371463) (lf 3309947) (lf 47830836371463) (lf 47830836371463)) (lf 20535754804) (lf 14765629580)) (node (node (lf 4765048839) (lf 2089087) (lf 4765048839) (lf 4765048839)) (node (lf 18924945436) (lf 7305550239107557474312) (lf 18924945436) (lf 18924945436)) (lf 135802102669479) (lf 22683484243)) (node (node (lf 1171595) (lf 3293467) (lf 1171595) (lf 1171595)) (node (lf 1474728) (lf 91268860657676) (lf 1474728) (lf 1474728)) (lf 12684992669) (lf 135804116164807)) (node (node (lf 79724190736521) (lf 3293515) (lf 79724190736521) (lf 79724190736521)) (node (lf 11745468555) (lf 91269531746326) (lf 11745468555) (lf 11745468555)) (lf 47834058006599) (lf 16980353237))) (node (node (node (lf 106501) (lf 16644735156) (lf 106501) (lf 106501)) (node (lf 7895918115861830975622) (lf 7379481334988652527632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387141674337476628) (lf 647183)) (node (node (lf 13355786375) (lf 3195139) (lf 13355786375) (lf 13355786375)) (node (lf 1946329101) (lf 91268592222216) (lf 1946329101) (lf 1946329101)) (lf 1107989974287311014) (lf 119860996235410)) (node (node (lf 918828891648401546) (lf 3195187) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 96218610196615) (lf 135249326424076) (lf 96218610196615) (lf 96218610196615)) (lf 12819325087) (lf 14564384981)) (node (node (lf 936845489248239752) (lf 3277139) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1450157) (lf 108862791794726) (lf 1450157) (lf 1450157)) (lf 113263121064070) (lf 17114587355))) (node (node (node (lf 1543577607) (lf 136356019486902) (lf 1543577607) (lf 1543577607)) (node (lf 7896026205551422750854) (lf 7600959365160463040542) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1548469) (lf 122059683840142)) (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 120958896808076) (lf 1114120) (lf 120958896808076) (lf 120958896808076)) (lf 12416622761) (lf 14832804051)) (node (node (lf 43432789811215) (lf 3326259) (lf 43432789811215) (lf 43432789811215)) (node (lf 100066833784966) (lf 108861181181966) (lf 100066833784966) (lf 100066833784966)) (lf 12819226783) (lf 16711885013)) (node (node (lf 115458788458643) (lf 3514795) (lf 115458788458643) (lf 115458788458643)) (node (lf 11879702695) (lf 1359910) (lf 11879702695) (lf 11879702695)) (lf 114362699792520) (lf 17114587343)))) (node (node (node (node (lf 17314136068) (lf 1827025) (lf 17314136068) (lf 17314136068)) (node (lf 954862087519248530) (lf 3219847) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879686313) (lf 2015350) (lf 11879686313) (lf 11879686313)) (lf 2703438)) (node (node (lf 4764852231) (lf 3096702) (lf 4764852231) (lf 4764852231)) (node (lf 972878684850667668) (lf 76974940848136) (lf 972878684850667668) (lf 972878684850667668)) (lf 7986405415) (lf 8855378520966094717072)) (node (node (lf 900812294115631238) (lf 3277077) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12148121769) (lf 81373255860236) (lf 12148121769) (lf 12148121769)) (lf 8389107741) (lf 65426780905495)) (node (node (lf 6420178585566483398790) (lf 3195211) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11342766217) (lf 91269397528596) (lf 11342766217) (lf 11342766217)) (lf 696397) (lf 8389369885))) (node (node (node (lf 9799024774) (lf 122060556402896) (lf 9799024774) (lf 9799024774)) (node (lf 47832447049751) (lf 3506557) (lf 47832447049751) (lf 47832447049751)) (lf 2506804) (lf 1695823)) (node (node (lf 9597689991) (lf 1040503) (lf 9597689991) (lf 9597689991)) (node (lf 2310172) (lf 6124994647185017716744) (lf 2310172) (lf 2310172)) (lf 105015642742935) (lf 22683500627)) (node (node (lf 9887652997286160605188) (lf 3490077) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1474732) (lf 108861046964236) (lf 1474732) (lf 1474732)) (lf 16980091053) (lf 118211661586583)) (node (node (lf 792713258540826760) (lf 3342667) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1433773) (lf 115458787917846) (lf 1433773) (lf 1433773)) (lf 1468216364308684806) (lf 14832803997))) (node (node (node (lf 172037) (lf 16913170612) (lf 172037) (lf 172037)) (node (lf 7896026205551489900690) (lf 7600959357463881646096) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12416622741) (lf 5302181903)) (node (node (lf 11208351879) (lf 3227907) (lf 11208351879) (lf 11208351879)) (node (lf 10478164998020038557708) (lf 91268592222216) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1107989974287310998) (lf 119861130453138)) (node (node (lf 918828892453707914) (lf 3227955) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 819750800968704134) (lf 7305586271203111387150) (lf 819750800968704134) (lf 819750800968704134)) (lf 12819292335) (lf 14564384969)) (node (node (lf 10134659219) (lf 3293523) (lf 10134659219) (lf 10134659219)) (node (lf 1548461) (lf 108862791794726) (lf 1548461) (lf 1548461)) (lf 117661167575174) (lf 14967070879))) (node (node (node (lf 2617319431) (lf 139654554370230) (lf 2617319431) (lf 2617319431)) (node (lf 13745439023113) (lf 7600959370658021179432) (lf 13745439023113) (lf 13745439023113)) (lf 1482901) (lf 14027448521)) (node (node (lf 13356032135) (lf 3326211) (lf 13356032135) (lf 13356032135)) (node (lf 1302559) (lf 135249057988616) (lf 1302559) (lf 1302559)) (lf 12416524441) (lf 14295916693)) (node (node (lf 43433863553039) (lf 3506485) (lf 43433863553039) (lf 43433863553039)) (node (lf 100067236438150) (lf 115458251046926) (lf 100067236438150) (lf 100067236438150)) (lf 17114325151) (lf 14564368537)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 135251071254566) (lf 12819226791) (lf 12819226791)) (lf 118760746303624) (lf 14966972575)))) (node (node (node (node (lf 1138823) (lf 1810649) (lf 1138823) (lf 1138823)) (node (lf 1237015) (lf 3244411) (lf 1237015) (lf 1237015)) (lf 11879686289) (lf 630797)) (node (node (lf 2617434119) (lf 208915598639164) (lf 2617434119) (lf 2617434119)) (node (lf 972878684850667656) (lf 76974940848136) (lf 972878684850667656) (lf 972878684850667656)) (lf 7986405399) (lf 1728595)) (node (node (lf 900812294652502150) (lf 3244315) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12081004712) (lf 82472767504396) (lf 12081004712) (lf 12081004712)) (lf 12685107381) (lf 135804250415315)) (node (node (lf 7600842271574514024582) (lf 3244363) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416524425) (lf 115458653700116) (lf 12416524425) (lf 12416524425)) (lf 696325) (lf 14832853205))) (node (node (node (lf 1409359877) (lf 1974448) (lf 1409359877) (lf 1409359877)) (node (lf 47832446984199) (lf 7379409277394614468624) (lf 47832446984199) (lf 47832446984199)) (lf 2506806) (lf 647239)) (node (node (lf 10134560903) (lf 17114579134) (lf 10134560903) (lf 10134560903)) (node (lf 2310174) (lf 7305586267904576503816) (lf 2310174) (lf 2310174)) (lf 135802505322663) (lf 119861130461395)) (node (node (lf 95118293049483) (lf 3260711) (lf 95118293049483) (lf 95118293049483)) (node (lf 1368103) (lf 115458116829196) (lf 1368103) (lf 1368103)) (lf 12819325111) (lf 135804116066455)) (node (node (lf 936845489248256140) (lf 3195219) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 102266259734666) (lf 1228822) (lf 102266259734666) (lf 102266259734666)) (lf 1468220762355195910) (lf 14832738461))) (node (node (node (lf 1105927) (lf 1684415537855774774) (lf 1105927) (lf 1105927)) (node (lf 7896026202252887867526) (lf 7600815246673852039192) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1515701) (lf 114363102445710)) (node (node (lf 13355835527) (lf 3260675) (lf 13355835527) (lf 13355835527)) (node (lf 103364630315148) (lf 108860778528776) (lf 103364630315148) (lf 103364630315148)) (lf 12416639157) (lf 5704933397)) (node (node (lf 1171471) (lf 3277107) (lf 1171471) (lf 1171471)) (node (lf 100067236446375) (lf 91268994875406) (lf 100067236446375) (lf 100067236446375)) (lf 12819292319) (lf 16711885015)) (node (node (lf 14161191059) (lf 3342675) (lf 14161191059) (lf 14161191059)) (node (lf 1417357) (lf 115459861659686) (lf 1417357) (lf 1417357)) (lf 117661570228358) (lf 14967038159))) (node (node (node (lf 4764803079) (lf 16712130777) (lf 4764803079) (lf 4764803079)) (node (lf 84122774184073) (lf 7600977385056530694184) (lf 84122774184073) (lf 84122774184073)) (lf 1499191) (lf 14027448465)) (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (node (lf 2080563215) (lf 78074720927756) (lf 2080563215) (lf 2080563215)) (lf 16711622825) (lf 1761367)) (node (node (lf 43433863667727) (lf 3350935) (lf 43433863667727) (lf 43433863667727)) (node (lf 1384489) (lf 1163278) (lf 1384489) (lf 1384489)) (lf 1548473) (lf 14564270233)) (node (node (lf 10182836931263069331460) (lf 3211639) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11745419407) (lf 135251071254566) (lf 11745419407) (lf 11745419407)) (lf 118761216090248) (lf 17114587295)))) (node (node (node (node (lf 1204359) (lf 1810641) (lf 1204359) (lf 1204359)) (node (lf 30238650327047) (lf 3277179) (lf 30238650327047) (lf 30238650327047)) (lf 11879653521) (lf 13960323212)) (node (node (lf 4764917767) (lf 16980345020) (lf 4764917767) (lf 4764917767)) (node (lf 972878684850651272) (lf 5534662808028219293704) (lf 972878684850651272) (lf 972878684850651272)) (lf 101717107859607) (lf 185823237144659)) (node (node (lf 1155211) (lf 3277083) (lf 1155211) (lf 1155211)) (node (lf 1409192) (lf 91268860657676) (lf 1409192) (lf 1409192)) (lf 12685058221) (lf 135804653068499)) (node (node (lf 1187857) (lf 3260747) (lf 1187857) (lf 1187857)) (node (lf 828759099802173576) (lf 1212436) (lf 828759099802173576) (lf 828759099802173576)) (lf 1630279) (lf 16980353243))) (node (node (node (lf 73733) (lf 16913465524) (lf 73733) (lf 73733)) (node (lf 118209782145171) (lf 7600815242275805528080) (lf 118209782145171) (lf 118209782145171)) (lf 1482805) (lf 5302181903)) (node (node (lf 11208302727) (lf 3162371) (lf 11208302727) (lf 11208302727)) (node (lf 1286173) (lf 82472499068936) (lf 1286173) (lf 1286173)) (lf 135801968320663) (lf 117661972979858)) (node (node (lf 774704907479523466) (lf 3309863) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1324087979945549830) (lf 1146892) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 12819325103) (lf 9076798002144061571222)) (node (node (lf 936845489248256136) (lf 3227987) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1417261) (lf 135249997512726) (lf 1417261) (lf 1417261)) (lf 1468220762757849094) (lf 14967070927))) (node (node (node (lf 1006706695) (lf 139654621749462) (lf 1006706695) (lf 1006706695)) (node (lf 7896026205551489900678) (lf 7379481342685233922078) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12685058197) (lf 122059751022734)) (node (node (lf 11208417415) (lf 3293443) (lf 11208417415) (lf 11208417415)) (node (lf 120958896808084) (lf 115457848393736) (lf 120958896808084) (lf 120958896808084)) (lf 12416639145) (lf 14564368595)) (node (node (lf 25840603766799) (lf 3309875) (lf 25840603766799) (lf 25840603766799)) (node (lf 95668787273862) (lf 108861181181966) (lf 95668787273862) (lf 95668787273862)) (lf 17114325175) (lf 14564368585)) (node (node (lf 14161207443) (lf 3318163) (lf 14161207443) (lf 14161207443)) (node (lf 3154436111) (lf 115459861659686) (lf 3154436111) (lf 3154436111)) (lf 4899528713) (lf 14967038111))) (node (node (node (lf 1543626759) (lf 136905708208312) (lf 1543626759) (lf 1543626759)) (node (lf 101715094462613) (lf 7600959373956556062766) (lf 101715094462613) (lf 101715094462613)) (lf 3825655831) (lf 14027432081)) (node (node (lf 110512261243017) (lf 3178765) (lf 110512261243017) (lf 110512261243017)) (node (lf 122056462221454) (lf 6124985642184786214924) (lf 122056462221454) (lf 122056462221454)) (lf 16711622809) (lf 47834326425623)) (node (node (lf 9961593105864873598982) (lf 3211591) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11879653543) (lf 135249460641806) (lf 11879653543) (lf 11879653543)) (lf 104466222612656) (lf 16711884953)) (node (node (lf 810733705035423890) (lf 3252619) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11879702701) (lf 1622086) (lf 11879702701) (lf 11879702701)) (lf 22146564172) (lf 1827037)))))
set_option maxRecDepth 524288 in
private def p9121 : Prog := (q (q (ReplayFast.packedGroup 6 0x3b206fc1b9036102e606580c7021e03740cf408180fe02040f580b8817b037c07880c6816706140c040af82360322046c1e70425021e01780fe80b301440468087001e004c008807900b200ec005804705460b040ac80fb01f203a408b4059811a021c03c8059008e002c018805f801e0ae202cc087001e0044152808d00f200ac0188087002200040578059017a017a046c08d010e003c00880790596011c005802f056902361798087001e01e409082b500560b64045c0bd026d022601a8296810f021c1388233011608d2043c087015a0914129826f021a02340d540878112021a02cc059057902be02c82c6815707dc0b18310814b029410280b880a30144013805a80a305940b0805080b7016c0f6407980f20414057407b836a07da03cc0af02da069404281bf004e01e40d5827300f609bc13a811f048a0a1412381a1021608840a0811104b6092c05980aa8343004411840af815e0bfa082c18d03bd02be0d2803f807e0c02047c1c104e100fe01f80af004a01a4082403f815e023c01f82fd024a075a084c185059102be0b681b5011e00fc05781a7062e061413a82470606042408781a1019502be17e800704d2092411c408f811e001c07f82b9001e02ba047c16d05da001c07f8013000e0ae40ef832903160b740ba808f050d00fe1808069007d069e1458180834303d4167403f807e0684003810501fe009417c41a1815e0ae20a1c02502420682045c24504aa022a082c007046209c41358258815f00640038271060a06f41328104807f00fc0098225034d01a6009801102ca06a40ff826f02860914055403f807e085c04b818b044a01cc172818304ce09ac11d821903b60c4c05582db056e0b340578068844b085c04b80730316077c173421780f201ec0b6403f807e085c17b80970316077c03982e2842f0ba401fc2ed000e01cc01f415782ae085a0fdc0f304b907a607a830c82a703d4065414b842204be0a5820e81ff051c0ac80e30646036406480ff02a604d40af406980d20c52060c0f30232032a030c017046100fe01f81e900c2025c0fd80c080c3025c01f806103d100fe09781cd044a036401f8092843300841184215839205d209bc137021907ce13a826b04b206aa0efc18306360c5a045c0ad011604320abc21902ae077a0f6c1bf0355069e0d3807500e60baa0d3c2e500ee0b820bfc26b02fd0146028826d034d077600880130585067e12680ce826f02b41218256822f031413d811702bd039606d813701ad03160728113018905b6176807305cd05ae00e817702d5021e04382728087049410a404180860102028c1bf02d9010e05080a303ba010a027c04f00a207b405b4053809e067c02941d3840e074c0c440bf83e602fa112c1cd007205ca111c10d04460474114821a83ef016c0d44143828608920f1c033065502ce0f180b283d300dc196403f83ba00fa070c0d901b6038406f81f68297052c0f48226865b04bc06d42d7831a0b5a134c183045609a20fcc19b03f10cae07e80d681ef00a4118405f832203dc02f419b82e6066c0ba4329802e0c9e0c8825e862f06d40d441ff83520c5c11041d7838209ca0d0c2ab021904d609c813501b101160208045034201b20e8c1d703a205ca0e9c1ff040e065a0c4c03b031205d40e9817c848300dc09580da834f06fc0d341f982fa05ca0f3c1e7044d07de07d815e831300ec0b8414781c6031c0a380c8830f0624103818683bf07e4116405f8306090402f41d583ee02fa09fc1d5043d029e0ef813f014d025e01c81cd02e9024e0498007012d04160828174847308ac11c4325807605ca191c0e3018d0566071802f01ad03060ac80c0807f00fc09d80a682f705ec0b5432180360094156420382fa080c0e7417f831a05fa18fc13502650c76092810c8213048c08441db8036076a182c00f003208ca155c25504690a7e00c800d04690a2e18d81a885130074155427b81c6031213bc23704ae04220edc00d0461045608a81da833f067c037425d822e032a0b6c02702d909660c18249837a062c0ba423184ba08c2123c25d04b1090e13b8248847709ec123422f84f6090a001c22f000508c611d8002833308c40014095805a02520cac19904060652134c223051209a211ac23500050a1e07e803301b501960248064846708cc0014283805e002a13cc27b050d097e18781828473088c18b81aa82f7000c12f8283046104160c5818280db0414036417982f208240bd40a9800608e4054422583c60894059424b84f2092a11ec07706090896125823d05160892015c02b052d09f607a80c68167050c059425180ea06ba10ac21504a20a0c13e429981c60322126c24d04aa042204ac09d00e6025214bc049001509c60d5805b800609c413d823480b3011c005405780ae016c02c829680af0a6402b829e84ff05340a7803b01b5091613f824484c7044c0edc0e10191020e03f808303b60292120c2410506098a18dc26504dd0a2613b8288863301d4005431784de0a1613f8284862b011c07a804e861b046c0654239861a091211bc003047208da136c25f050609b2132c27f04c90c4e05880aa850309ec138427383560434139827704ad08fe140823e84ab09ec12a431183020c3e0018265061b09fc119430b84ee09a2184c18d030605bc13183078506097a182c1cb0365) (ReplayFast.packedGroup 6 0x2e0008005000e031c06880ec8003002c009800080130024064400f802e04dc0074013800e04540148003017a014c0718147018e009400980e90046034a005c01d000d00060038115017a002c079815f01f609040038115017a002c079815f01f603d4001800101ba032406b8009821e00aa000c007022a000c05080bd001603cc0af80fb005203d40358001032a006409b818702f20664183800f004e0b7400b800900ba083c025806f018605a414e803d0251003e18082ed011e0c0a005c007005200b400580018002003a016c007017a0454065811902be03ec01180da8017002c02380cb021e000c015c13705da0bfc01f8302805300cc0034023824e04ac0af402180020bfc000801904620984037816904bd007e01681c70269004601581b90119003e02282090085000e0f481fb0236000c0078007017a057c07d8240801f057404f80208007001c131811b000e07ec14c8002801b061c035817900a100260ea80bf0019001e0148023002a0044003803105aa003c004801f04ce041a014c0690021008e0558010800f0bc4003801185ea00041788029004603dc00880408047026c01182d5001e0ac2014c02902a5000e0018064803f000c00f4033800600ca016c003016900ae00180de804f000c07c402580060a0a010c0030101005e00180fe801f000c015400d800606ca005c003001500260b38048800f000c044800701ea0b54010805f02120c4400b82b2800f0b54003804d061a005c007802500f60afa003c003008e002c01c805905d1000e03c801b0602017417c8063005a021c02a802700ae0aec006800305be01840c9826102d5000e0068057000e002407e80350196054c077800305a100d607e805700aa0214087803505a203c4081807e805b00b402a4063860201d4173405d80020bfa02bc007003b02f400e80cb023202f4039405580f20bb403b8300803b03cc039401980320072029c0e304f9013601082b0803301540118019002e0ab2025c05700ba0a4a024c071004e0a22021c1f90406010a022c1d3007606240cb8201020207e2020c18d04bd00a6087810b04ae0c2c083401d8032007416940038162000c054823f0176012c033806280270104022807d00d900460088013057d006e00d804905cd006e045800d0036020c014802100920334029804d0605014e048811d04ee043c0294091812e07340ab821b014e0244049408b8052008415c40838052008415c800d02860bb2014c2ff0106004c0a9810f00520412041c2ff0092077416781850189014e0658053019101f610480a280e300a41904053829604f4067404f80a6013a037c13902dd012602481fb00ea03e40dd811b0425014610681950345012618081e900a201e4010804880cb0194040405180e201e40fd811b02a601bc17f805105d901c6066811b015e0c3406780b7027a04ba037c09d01010196052808280930334057811b0222033a021c00100dd006601380188063008c0c7825e803b0074153401f8476095414081ab021a00c40564019803e0064154403f804e0382019c033052d00b60e1802c8063047404c4025802202ca010c021000200fa010c02100860b7401880248087021c17c402583e601a410c40218602000604a8001004a03640e48020806b02c403e4025806a010c17780250242039c0928142806b0bb402180250246000402480350632039c0ee80250099010e00082f9009200d407e81e3050e021c072813304fe0554078806500e2018a016c22b008500060008113039200c40ba80218316047a000c0210002022c01c80770016004c0088047010e00e403b800b039600b4160408b8042000401c80770016072c0238117026d000616e808b0042044c098808705d2000405c82ee8263022c01080110589022e0108001011604c409080e682630084092c011059d022e089808b010e0bea089c05f0041022e092808a817303d409180b881cf03d405c402180420b72067c0c901ce032a010c0cf00420c9a067c2f9019e044a08fc18304ce095413c8222819f00ec0e4819b064a021c067817c82270b7408982f9002e007c04a8087055d044e04a823704ae0c0c18e82ec822304ec088409b801e026a07bc117037a0c22070c12504ed033e102820103c20382062c0f702fd02ce18780b2812b00e40e5823d00ee047a026c12304ee08dc087824f01920374067402d812a00b40aa813102260134062413983220b5a09ac1f1043504a60c282a4820307d4105407f806601fa070c1b7038a06b2039c10101c100b601680728207053418f403d85360a3c01e8294820304b4094815e81b300d410a409b803a05dc0c6817a80fb003404d807c81af00ec06b40cf8246033a05bc11b061a02bc081821080ff036406d813500fd01be0b9810102e1014e029806f040e02da09bc0130022003c1504099817606f404c411f835e05d40cd81ef03ca074410541178376094205ac1c7036501fe0a2814f02bd01c60ce80708087010c18e404d8012027403f804d029202d2048c1fd02b608b2039c073013a0242088c15d02720202083c18d030501f614f822f00f900fe01f802a820b0aac085405d852201741464103827a039e08180e6820307d40e740ff843e04fc0ec81ae81b3036408080da81f3079c06f822680e3041c03840b5810202d2078c04701ea)) (q (ReplayFast.packedGroup 2 0x5e40258037000604dc010400b8002001c017803700760054001800e8013001c0008037005e000c08a803b002a00a405e800b01e603d4075815f001204b406a80c302960874006800f826e0c04176805b05fd0036008801f001a082a004c007022a002c00080f5005e00dc01d801500060024061800f0295) (ReplayFast.packedGroup 1 0x36001c000802f000a00a400180bd0182002407a804e8013001c05e81150182057c07d8001005e00a4035800900160b7401d819502a2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9121 : (runProg 5 (evenMask 217) (s9121,get4 s9121 0) p9121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z6653 := (m.poolC false [51, 53] [15] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [63] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h34 h50 h66 h77 h85 h89 h98 h116 h117
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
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
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have u16 := (R (R (R (R Z6653 u52 52) u54 54) u116 116) u118 118)
  have u80 := (R (R (R (R Z6654 u52 52) u54 54) u116 116) u118 118)
  have u64 := (R (R (R (R Z6655 u52 52) u54 54) u116 116) u118 118)
  have u128 := (R (R (R (R Z6656 u52 52) u54 54) u116 116) u118 118)
  have u13 := (R (R (R (R (R Z7474 u52 52) u54 54) u77 77) u116 116) u118 118)
  have u82 := (R (R (R (R (R Z7552 u18 18) u52 52) u54 54) u116 116) u118 118)
  have u25 := (R (R (R (R (R Z7718 u52 52) u54 54) u89 89) u116 116) u118 118)
  have u37 := (R (R (R (R (R Z7803 u52 52) u54 54) u101 101) u116 116) u118 118)
  have u55 := (R (R (R (R (R Z7833 u52 52) u54 54) u116 116) u118 118) u119 119)
  have u122 := (R (R (R (R (R Z7834 u52 52) u54 54) u58 58) u116 116) u118 118)
  have u61 := (R (R (R (R (R Z7836 u52 52) u54 54) u116 116) u118 118) u125 125)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have u9 := (R u25 (R u13 (R u1 Z423 1) 13) 25)
  have u29 := (R u61 (R u25 (R u13 Z1485 13) 25) 61)
  have u45 := (R u61 (R u37 (R u13 Z2315 13) 37) 61)
  have good : Claims4 f s9121 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u112 Z2473 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z509 u66 66),Z3866,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1232 96),(R (R (R (R Z7818 u52 52) u54 54) u116 116) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u45 45) u53 53)⟩,⟨⟨(R u1 Z100 1),(R u61 (R (R (R (R Z3130 u29 29) u45 45) u53 53) u57 57) 61),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z612 u80 80),Z6714,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u25 Z1374 25),(R u112 Z2074 112)⟩,⟨⟨(R Z188 u66 66),Z3384,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R Z774 u77 77) u80 80),(R (R Z6911 u52 52) u116 116),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u32 Z1532 32),Z2205⟩,⟨⟨Z346,Z3651,Z346,Z346⟩,⟨(R u82 Z1017 82),(R (R Z7183 u54 54) u118 118),(R u82 Z1017 82),(R u82 Z1017 82)⟩,(R u50 (R u34 Z1728 34) 50),(R (R (R Z2345 u77 77) u101 101) u125 125)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u112 Z2481 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z530,Z3871,Z530,Z530⟩,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R (R Z1975 u98 98) u101 101) u118 118)⟩,⟨⟨(R u1 Z104 1),Z3211,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29),Z6739,(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29)⟩,Z1395,(R (R (R (R Z2108 u9 9) u33 33) u45 45) u57 57)⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3447,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R Z6966 u54 54) u118 118),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,(R u96 Z1559 96),Z2229⟩,⟨⟨Z380,Z3668,Z380,Z380⟩,⟨(R u85 Z1071 85),(R (R Z7326 u52 52) u116 116),(R u85 Z1071 85),(R u85 Z1071 85)⟩,Z1770,(R u112 Z2386 112)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z560,Z4816,Z560,Z560⟩,(R (R Z1333 u18 18) u58 58),(R u55 (R u37 Z1993 37) 55)⟩,⟨⟨(R u65 Z118 65),Z3319,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u13 Z676 13),(R (R Z6812 u52 52) u116 116),(R u13 Z676 13),(R u13 Z676 13)⟩,(R Z1408 u89 89),(R (R Z2134 u97 97) u121 121)⟩,⟨⟨(R Z296 u66 66),Z3555,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z968,(R (R Z7025 u52 52) u116 116),Z968,Z968⟩,(R u96 Z1601 96),(R u112 Z2269 112)⟩,⟨⟨(R Z405 u80 80),Z3703,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R (R Z7599 u52 52) u116 116),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,(R (R Z1814 u97 97) u115 115),(R u112 Z2430 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3049 u115 115) u121 121),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z564,Z5269,Z564,Z564⟩,(R u122 (R u82 Z1351 82) 122),(R (R Z2029 u101 101) u119 119)⟩,⟨⟨(R u65 Z129 65),Z3326,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z721 u77 77) u80 80),(R (R (R (R Z6869 u52 52) u54 54) u116 116) u118 118),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R u96 Z1450 96),(R u122 Z2168 122)⟩,⟨⟨Z309,Z3561,Z309,Z309⟩,⟨(R (R Z986 u81 81) u115 115),(R (R Z7140 u54 54) u118 118),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,(R u96 Z1606 96),(R u112 Z2280 112)⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3763,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u85 Z1175 85),(R (R (R (R Z7618 u52 52) u54 54) u116 116) u118 118),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R (R Z1867 u98 98) u116 116),(R u112 Z2435 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R u112 Z2474 112),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z510 u66 66),Z3868,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1238 96),(R (R (R (R Z7835 u52 52) u54 54) u116 116) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u45 45) u53 53)⟩,⟨⟨(R u1 Z101 1),(R u61 (R (R (R (R Z3131 u29 29) u45 45) u53 53) u57 57) 61),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z614 u80 80),(R (R Z6725 u52 52) u116 116),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u25 Z1375 25),Z2079⟩,⟨⟨(R Z190 u66 66),Z3417,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u82 Z920 82),(R (R Z6912 u54 54) u118 118),(R u82 Z920 82),(R u82 Z920 82)⟩,(R u32 Z1535 32),Z2209⟩,⟨⟨Z347,Z3663,Z347,Z347⟩,⟨(R u82 Z1018 82),(R (R Z7221 u52 52) u116 116),(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R u50 (R u34 Z1729 34) 50),(R u48 Z2364 48)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z531,Z3878,Z531,Z531⟩,(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u29 29) u57 57),Z1977⟩,⟨⟨(R u65 Z115 65),(R u61 (R u55 Z3222 55) 61),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29) u45 45),Z6766,(R (R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29) u45 45),(R (R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29) u45 45)⟩,Z1403,(R (R (R (R Z2109 u9 9) u33 33) u45 45) u57 57)⟩,⟨⟨(R Z268 u5 5),Z3456,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R Z7003 u52 52) u116 116),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,(R u96 Z1560 96),Z2230⟩,⟨⟨(R Z400 u80 80),Z3670,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u117 (R u85 Z1072 85) 117),(R (R Z7378 u54 54) u118 118),(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,(R (R Z1788 u33 33) u51 51),(R u112 Z2387 112)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z561,Z4860,Z561,Z561⟩,(R u82 Z1347 82),(R u55 Z1996 55)⟩,⟨⟨(R u65 Z126 65),Z3321,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z697 u16 16),(R (R Z6813 u54 54) u118 118),(R Z697 u16 16),(R Z697 u16 16)⟩,(R Z1409 u89 89),(R (R Z2135 u97 97) u121 121)⟩,⟨⟨(R Z298 u66 66),Z3557,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z983 u81 81),Z7059,(R Z983 u81 81),(R Z983 u81 81)⟩,(R u96 Z1603 96),(R u112 Z2273 112)⟩,⟨⟨(R u65 Z434 65),Z3704,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 (R u82 Z1126 82) 85),(R (R Z7600 u54 54) u118 118),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,(R (R Z1815 u97 97) u115 115),(R u112 Z2431 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3051 u115 115) u121 121),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z567,Z5374,Z567,Z567⟩,(R u122 (R u82 Z1353 82) 122),(R u112 Z2061 112)⟩,⟨⟨(R u65 Z130 65),Z3327,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z724,(R (R Z6872 u52 52) u116 116),Z724,Z724⟩,(R u96 Z1456 96),(R u122 Z2172 122)⟩,⟨⟨Z310,Z3569,Z310,Z310⟩,⟨(R (R Z988 u81 81) u115 115),(R (R Z7153 u54 54) u118 118),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,(R u96 Z1608 96),(R u112 Z2281 112)⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,⟨(R u85 Z1185 85),(R (R Z7621 u52 52) u116 116),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R (R Z1868 u98 98) u116 116),(R u112 Z2436 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u112 Z2477 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z512,Z3869,Z512,Z512⟩,(R u96 Z1241 96),(R u37 (R u34 Z1931 34) 37)⟩,⟨⟨(R u1 Z102 1),(R (R (R Z3184 u54 54) u58 58) u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z616 u80 80),(R (R Z6726 u54 54) u118 118),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u25 Z1376 25),Z2083⟩,⟨⟨(R Z191 u66 66),Z3445,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R Z6926 u52 52) u116 116),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,(R u96 Z1546 96),Z2218⟩,⟨⟨Z352,Z3665,Z352,Z352⟩,⟨(R u82 Z1029 82),(R (R Z7273 u54 54) u118 118),(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u50 (R u34 Z1732 34) 50),(R u112 Z2375 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z2888 u116 116) u118 118) u119 119) u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z532,Z4774,Z532,Z532⟩,(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u29 29) u57 57),(R u55 (R u37 Z1989 37) 55)⟩,⟨⟨(R u65 Z116 65),(R (R (R Z3261 u119 119) u125 125) u128 128),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29) u45 45),Z6770,(R (R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29) u45 45),(R (R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29) u45 45)⟩,Z1404,(R (R Z2130 u97 97) u121 121)⟩,⟨⟨Z281,Z3503,Z281,Z281⟩,⟨Z936,(R (R Z7017 u54 54) u118 118),Z936,Z936⟩,(R u96 Z1599 96),Z2235⟩,⟨⟨(R Z403 u80 80),Z3699,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u85 (R Z1089 u81 81) 85),(R (R (R (R Z7383 u52 52) u54 54) u116 116) u118 118),(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,(R (R Z1789 u33 33) u51 51),(R u112 Z2389 112)⟩⟩,⟨⟨⟨Z88,(R (R Z3025 u51 51) u57 57),Z88,Z88⟩,⟨Z562,Z4944,Z562,Z562⟩,(R u122 (R u82 Z1348 82) 122),(R (R Z2026 u101 101) u119 119)⟩,⟨⟨(R u65 Z127 65),Z3323,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z718 u77 77) u80 80),(R (R Z6851 u54 54) u118 118),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u96 Z1440 96),(R u34 Z2145 34)⟩,⟨⟨Z300,Z3559,Z300,Z300⟩,⟨(R (R Z984 u81 81) u115 115),(R (R Z7101 u52 52) u116 116),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u96 Z1604 96),(R u112 Z2274 112)⟩,⟨⟨(R u65 Z441 65),Z3706,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R (R Z7612 u52 52) u116 116),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,(R (R Z1817 u97 97) u115 115),(R u112 Z2432 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u122 Z3081 122),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z593,Z5382,Z593,Z593⟩,Z1360,(R u112 Z2065 112)⟩,⟨⟨Z159,Z3337,Z159,Z159⟩,⟨(R u13 Z735 13),(R (R Z6895 u52 52) u116 116),(R u13 Z735 13),(R u13 Z735 13)⟩,(R u96 Z1457 96),Z2189⟩,⟨⟨Z320,Z3613,Z320,Z320⟩,⟨Z989,(R (R (R (R Z7158 u52 52) u54 54) u116 116) u118 118),Z989,Z989⟩,(R u96 Z1648 96),(R u112 Z2286 112)⟩,⟨⟨(R Z480 u9 9),Z3852,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u85 Z1186 85),(R (R Z7625 u54 54) u118 118),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R (R Z1870 u98 98) u116 116),(R u112 Z2437 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z2478 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z529,Z3870,Z529,Z529⟩,(R u96 Z1244 96),(R (R (R Z1973 u98 98) u101 101) u118 118)⟩,⟨⟨(R u1 Z103 1),(R (R (R Z3208 u118 118) u125 125) u128 128),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z617 u80 80),Z6732,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1394,(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z3446,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R Z6965 u52 52) u116 116),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,(R u96 Z1556 96),Z2227⟩,⟨⟨Z353,Z3666,Z353,Z353⟩,⟨(R Z1040 u116 116),(R (R (R (R Z7278 u52 52) u54 54) u116 116) u118 118),(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1765,(R u112 Z2377 112)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z554,Z4791,Z554,Z554⟩,Z1307,(R u37 Z1990 37)⟩,⟨⟨(R u65 Z117 65),Z3317,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z671,(R (R Z6773 u52 52) u116 116),Z671,Z671⟩,Z1406,(R (R Z2133 u97 97) u121 121)⟩,⟨⟨(R Z294 u66 66),Z3505,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z960 u17 17) u51 51),(R (R (R (R Z7022 u52 52) u54 54) u116 116) u118 118),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,(R u96 Z1600 96),Z2238⟩,⟨⟨(R Z404 u80 80),Z3701,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1095,(R (R Z7386 u52 52) u116 116),Z1095,Z1095⟩,(R (R Z1791 u33 33) u51 51),(R u112 Z2429 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3046 u115 115) u121 121),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z563,Z5225,Z563,Z563⟩,(R u82 Z1350 82),(R (R Z2027 u101 101) u119 119)⟩,⟨⟨(R u65 Z128 65),Z3325,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z720 u77 77) u80 80),(R (R Z6864 u54 54) u118 118),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R u96 Z1444 96),(R u122 Z2165 122)⟩,⟨⟨Z308,Z3560,Z308,Z308⟩,⟨(R (R Z985 u81 81) u115 115),(R (R Z7139 u52 52) u116 116),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,(R u96 Z1605 96),(R u112 Z2279 112)⟩,⟨⟨(R u65 Z447 65),Z3756,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u55 Z1167 55),(R (R Z7613 u54 54) u118 118),(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R u34 Z1822 34),(R u112 Z2434 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3103 u116 116) u128 128),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z594,Z5543,Z594,Z594⟩,(R u25 Z1363 25),(R u112 Z2071 112)⟩,⟨⟨Z187,Z3372,Z187,Z187⟩,⟨(R (R Z772 u77 77) u80 80),Z6904,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u96 Z1458 96),Z2204⟩,⟨⟨(R Z326 u5 5),Z3644,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u82 Z1016 82),(R (R Z7161 u52 52) u116 116),(R u82 Z1016 82),(R u82 Z1016 82)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u112 Z2287 112)⟩,⟨⟨(R Z506 u66 66),Z3854,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1229 96),(R (R (R (R Z7782 u52 52) u54 54) u116 116) u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R u112 Z2472 112)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9121 ok9121)
