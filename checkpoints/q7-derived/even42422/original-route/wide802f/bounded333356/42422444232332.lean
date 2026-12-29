import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s38142 : Store4 := (N (N (N (N (N (L 57349 3178861 909817289648783396 57349) (L 12416524453 8855337961075482624028 12416524453 12416524453) (L 12249124504285802504204 9372081008709192351820 12249124504285802504204 12249124504285802504204) (L 9372022478413690945710 630578721601978376 9372022478413690945710 9372022478413690945710)) (N (L 42333143965709 6862900443329807499280 1107978974741200938 42333143965709) (L 11879702701 7379481348182792060968 11879702701 11879702701) (L 1744981 1157562552315494408 1744981 1744981) (L 113643749955258445950943288 9076743914961557405704 113643749955258445950943288 113643749955258445950943288)) (N (L 1220629 7822131139562495524888 1126015363751673938 1220629) (L 11585104751533025091634 9371909854331165917228 11585104751533025091634 11585104751533025091634) (L 14967070931 945844442366623764 14967070931 14967070931) (L 2105593 909804097522712588 2105593 2105593)) (N (L 14698373267 7379535382582227583000 14698373267 14698373267) (L 1548465 9371864823832450269238 1548465 1548465) (L 1712289 141300532576326 1712289 1712289) (L 3195179 1125977980356329486 3195179 3195179))) (N (N (L 73735 3342711 7748542328248197529636 73735) (L 1053944578930204810 7822176178857304195102 1053944578930204810 1053944578930204810) (L 114912858300559 9298276022413756923988 114912858300559 114912858300559) (L 16443662547 6051198663690790535176 16443662547 16443662547)) (N (L 918828891648401546 7527055287578597376016 1107996566926999602 918828891648401546) (L 64324987412517 9371765736944066543656 64324987412517 64324987412517) (L 1761367 88520082128908 1761367 1761367) (L 139105067163867 639588116256112652 139105067163867 139105067163867)) (N (L 99516339658901 7895963151853741735960 1126030756914511976 99516339658901) (L 4094074925 8855274920576303972398 4094074925 4094074925) (L 6241820701 909817295487451172 6241820701 6241820701) (L 3547567 1125976880844734476 3547567 3547567)) (N (L 12684861589 7822347312344609701912 12684861589 12684861589) (L 1468220762757857351 7896107285733515526202 1468220762757857351 1468220762757857351) (L 2023655 1157555959674814538 2023655 2023655) (L 3391797 765693303869227028 3391797 3391797))) (N (N (L 79791760605864921497911300 3359103 1107975676206317604 79791760605864921497911300) (L 103915460010125 7896017198347805163550 103915460010125 103915460010125) (L 5436465229 9372081028500401651824 5436465229 5436465229) (L 139104933028053 7748371176069194350600 139104933028053 139104933028053)) (N (L 96216999387275 9371864802941729341456 909835983359918150 96216999387275) (L 1098981675520925844 7896134297435675148328 1098981675520925844 1098981675520925844) (L 1108007568621101266 765700456868823054 1108007568621101266 1108007568621101266) (L 114852675792889672658288700 9076464693983683182604 114852675792889672658288700 114852675792889672658288700)) (N (L 3691241479 6862972505321892069400 3691241479 3691241479) (L 1564735 9150548926545760272430 1564735 1564735) (L 8523604059 93469293740074 8523604059 8523604059) (L 3293455 7748371179367729233934 3293455 3293455)) (N (L 270365 9150566928849641881624 270365 270365) (L 57730333745161 8855419042361449857082 57730333745161 57730333745161) (L 15772246187 1157560358258262098 15772246187 15772246187) (L 3342663 9076689878363098628116 3342663 3342663))) (N (N (L 9597722763 8855121781696298680336 891806191687614506 9597722763) (L 12819226795 8043708244528061857822 12819226795 12819226795) (L 1728595 765700456466169864 1728595 1728595) (L 136905775538391 1071931485487251464 136905775538391 136905775538391)) (N (L 82209907429036952849072136 7379400274593406222360 945866979670638666 82209907429036952849072136) (L 3825541145 9371765739143089799212 3825541145 3825541145) (L 14564368585 1098966829294845966 14564368585 14564368585) (L 115457138711701987074490430 765688909715030028 115457138711701987074490430 115457138711701987074490430)) (N (L 972878685320454292 7822230218754297856024 972878685320454292 972878685320454292) (L 12819292319 9371864822732938641460 12819292319 12819292319) (L 17114587295 141301337702450 17114587295 17114587295) (L 3326231 7748524301755060109326 3326231 3326231)) (N (L 12081004709 6420223628153316507676 12081004709 12081004709) (L 120410416455883 9298239987019668127816 120410416455883 120410416455883) (L 62129856700463 141304022384748 62129856700463 62129856700463) (L 3277139 1125981278891212820 3277139 3277139)))) (N (N (N (L 155655 3285391 1071946878650040356 155655) (L 828759099802157192 9371864809538799108124 828759099802157192 828759099802157192) (L 13758980237 9298122896727891165262 13758980237 13758980237) (L 62129856913489 9076428662987640897544 62129856913489 62129856913489)) (N (L 81000834017446539126980612 7895918111459421437968 1107978974741233706 81000834017446539126980612) (L 11879686313 6715425583125804515368 11879686313 11879686313) (L 14564368595 666609719321985036 14564368595 14564368595) (L 1121531563521802424 1098953083654569992 1121531563521802424 1121531563521802424)) (N (L 46730922074117 9150296712871999160344 1126015363751706706 46730922074117) (L 138001394393259 9298239971626505338924 138001394393259 138001394393259) (L 138003407855819 141297177165844 138003407855819 138003407855819) (L 3219847 8781596011980690964492 3219847 3219847)) (N (L 981886983952629906 9297996766251510611992 981886983952629906 981886983952629906) (L 1515681 9371900852629469298742 1515681 1515681) (L 1990891 1157555959406379078 1990891 1990891) (L 3326251 1125977980356362254 3326251 3326251))) (N (N (L 581639 3473785 9002920925262728740900 581639) (L 59926403964965 7527046288075924013086 59926403964965 59926403964965) (L 131405532717255 9150666042126304673878 131405532717255 131405532717255) (L 2007157 7453151213295266594824 2007157 2007157)) (N (L 17043571204107 9371729694952907980816 1098993765584617522 17043571204107) (L 93089501971846011145191444 7896044225443127574568 93089501971846011145191444 93089501971846011145191444) (L 5839151175 1071945231396356108 5839151175 5839151175) (L 140204578857147 639588119879991308 140204578857147 140204578857147)) (N (L 810733705035423890 9297915701458217795608 1099009158747635820 810733705035423890) (L 8389107757 7822320302841473335342 8389107757 8389107757) (L 14832853205 90170758889508 14832853205 14832853205) (L 3227913 6051198666989325418510 3227913 3227913)) (N (L 14832607389 9150512885654113337368 14832607389 14832607389) (L 1468220762757849094 9298077849736501100602 1468220762757849094 1468220762757849094) (L 7584161833 1157560357721391178 7584161833 7584161833) (L 3350935 765693307761541140 3350935 3350935))) (N (N (L 110512261243017 3506559 1107975676206350372 110512261243017) (L 846773498580123788 7896026205547059920926 846773498580123788 846773498580123788) (L 7583965257 141301337702433 7583965257 7583965257) (L 1135043461982863572 9002749773083725561864 1135043461982863572 1135043461982863572)) (N (L 113811198697611 9150666003643397701648 9076743949046417866822 113811198697611) (L 7986421815 8855401018067335692328 7986421815 7986421815) (L 1777753 891801246435426318 1777753 1777753) (L 139105067245757 7305649320498383061004 139105067245757 139105067245757)) (N (L 10256632915856673882118 7822203197156533583896 10256632915856673882118 10256632915856673882118) (L 8523341883 9298239972726016966702 8523341883 8523341883) (L 8523604047 141298653560874 8523604047 8523604047) (L 3457297 9076536752677232869390 3457297 3457297)) (N (L 1319069 9298239960631389061144 1319069 1319069) (L 14564270279 9372026955618059157562 14564270279 14564270279) (L 7584194605 17247862888 7584194605 7584194605) (L 3539273 8781559987581718446100 3539273 3539273))) (N (N (L 1171595 6198808649475800924176 909820590197129258 1171595) (L 131403384971407 9150548917749667250206 131403384971407 131403384971407) (L 1522263958689046546 945844441561317384 1522263958689046546 1522263958689046546) (L 140204310421687 8781541966586139164680 140204310421687 140204310421687)) (N (L 7674638256168252850312 8043483061248158040088 111057923014730 7674638256168252850312) (L 12416639145 7896107278036934131756 12416639145 12416639145) (L 14564270233 1125988427059118094 14564270233 14564270233) (L 140204578824383 76972793675788 140204578824383 140204578824383)) (N (L 10671595659 9297969744653746339864 10671595659 10671595659) (L 17114325151 9298140896832749518900 17114325151 17114325151) (L 1827033 141303216980018 1827033 1827033) (L 3490073 7748542316153569624078 3490073 3490073)) (N (L 15503646895 7527046286976412385308 15503646895 15503646895) (L 129206375243915 8855365009061525962828 129206375243915 129206375243915) (L 1648386740299874350 1157560360539963508 1648386740299874350 1648386740299874350) (L 3391829 1125981278891245588 3391829 3391829)))) (N (N (N (L 1196170 3441009 7453376408669798318116 1196170) (L 1342104577746755594 9372080982320913285148 1342104577746755594 1342104577746755594) (L 990906280989769868 9150666037728258162766 990906280989769868 990906280989769868) (L 111225898279994892218925104 6272532570977943535624 111225898279994892218925104 111225898279994892218925104)) (N (L 95118293049483 6715389541134645952528 108858899480626 95118293049483) (L 16174686377 7896017203845363302440 16174686377 16174686377) (L 16443416787 765700456734605324 16443416787 16443416787) (L 69827377979483 1098953083654602760 69827377979483 69827377979483)) (N (L 83418980732527781374738436 6420223625954293252120 9224471030620763357266 83418980732527781374738436) (L 16845889723 8043591159733843034158 16845889723 16845889723) (L 9224371956933029675210 1157559254585868308 9224371956933029675210 9224371956933029675210) (L 3293443 76973062553612 3293443 3293443)) (N (L 1286173 7896107267041817853976 1286173 1286173) (L 2105505 9298122883533751631926 2105505 2105505) (L 860197 1126008769299300422 860197 860197) (L 3506477 7453223277486374420500 3506477 3506477))) (N (N (L 40133315338245 3244411 945846088949710884 40133315338245) (L 90671650296583557193433100 7379481342685233922078 90671650296583557193433100 90671650296583557193433100) (L 131405532717199 9372062999808240975958 131405532717199 131405532717199) (L 8121131061 8781316786604770230280 8121131061 8121131061)) (N (L 43433863553039 9371765723749927010320 130849266532402 43433863553039) (L 101716973625493 7600959370658021179432 101716973625493 101716973625493) (L 119311441748167 1107974028415385612 119311441748167 119311441748167) (L 9372081034555501134010 666609714020384780 9372081034555501134010 9372081034555501134010)) (N (L 954862087519273109 7527046284777389129752 1126034055449444460 954862087519273109) (L 12685107357 8855355985369596788782 12685107357 12685107357) (L 14832804045 1157562554194542628 14832804045 14832804045) (L 3178765 666610817155891214 3178765 3178765)) (N (L 4228112399 8043735262827291246616 4228112399 4228112399) (L 1035945575865450695 8855364999165921312826 1035945575865450695 1035945575865450695) (L 62129453998121 141301337882706 62129453998121 62129453998121) (L 3506497 945837291111596052 3506497 3506497))) (N (N (L 109962438312073 6346364587667236257808 9224443983734231646244 109962438312073) (L 61026184060971 7896044219945569435678 61026184060971 61026184060971) (L 14027448521 141303753916449 14027448521 14027448521) (L 1135043461982617780 7748398197666958622728 1135043461982617780 1135043461982617780)) (N (L 927837190414786698 9372080975723843518480 1098987168515031110 927837190414786698) (L 16577405111 9372062974519473537064 16577405111 16577405111) (L 8120901717 945844441963970574 8120901717 8120901717) (L 1153060609204125884 738667311950757900 1153060609204125884 1153060609204125884)) (N (L 1253401 9150368770466037219352 1253401 1253401) (L 4228243487 9372080992216517935150 4228243487 4228243487) (L 14967070927 1157559256062263338 14967070927 14967070927) (L 3195157 765690008958222350 3195157 3195157)) (N (L 3557105701 9372080980121890029592 3557105701 3557105701) (L 972891882211819656 7896134315027861192776 972891882211819656 972891882211819656) (L 8389501005 135250735710312 8389501005 8389501005) (L 3260747 945837292588253204 3260747 3260747))) (N (N (L 1663115 6715317483540607893520 945849387484594218 1663115) (L 8781505959783715651726 9372026940224896368670 8781505959783715651726 8781505959783715651726) (L 118211795902611 88519813726216 118211795902611 118211795902611) (L 9372063017957968363702 909801898499457032 9372063017957968363702 9372063017957968363702)) (N (L 3422724115 6346391613663047041048 1126010965705162826 3422724115) (L 12416622745 8043699245025388494892 12416622745 12416622745) (L 67626072694859 765700457271476244 67626072694859 67626072694859) (L 9445881518900173848766 7453376395475658784780 9445881518900173848766 9445881518900173848766)) (N (L 14698127507 7600878297068635340824 14698127507 14698127507) (L 499761 7896044233139708969014 499761 499761) (L 1810649 141303753916466 1810649 1810649) (L 3473693 945833994053369870 3473693 3473693)) (N (L 15436529832 7379481341585722294300 15436529832 15436529832) (L 1053955576194228362 9298122895628379537484 1053955576194228362 1053955576194228362) (L 131407411798191 5239505895649074839560 131407411798191 131407411798191) (L 3375457 7453250307880231714852 3375457 3375457)))) (N (N (N (L 1409392645 3211639 8781541981979301953572 1409392645) (L 129205167038635 6715371534432717832222 129205167038635 129205167038635) (L 61028197556239 9372081009808703979598 61028197556239 61028197556239) (L 1153054011731607728 639585920856735752 1153054011731607728 1153054011731607728)) (N (L 112711552868493 9150359758868735950864 111057654333490 112711552868493) (L 1378133375436873746 7822239234749645635624 1378133375436873746 1378133375436873746) (L 16443482325 891801246301208588 16443482325 16443482325) (L 1702429936701104218 9224479997138087886856 1702429936701104218 1702429936701104218)) (N (L 117108257235091 7379454317788934766616 135247849947240 117108257235091) (L 4094124085 7896026214343152943150 4094124085 4094124085) (L 8389369947 1157562553120800788 8389369947 8389369947) (L 3416479 1125976880844701708 3416479 3416479)) (N (L 10478164998020239958036 9298059816646293913624 10478164998020239958036 10478164998020239958036) (L 1671368 9298276005921082507318 1671368 1671368) (L 16577847527 141300801011786 16577847527 16577847527) (L 3227955 8781388850795878055956 3227955 3227955))) (N (N (L 40134926016521 3375485 9224317882944665042980 40134926016521) (L 97318390292621 9371729702649489375262 97318390292621 97318390292621) (L 8781650092566125297862 9372026973210245202010 8781650092566125297862 8781650092566125297862) (L 136905641320661 6272631650169745866760 136905641320661 136905641320661)) (N (L 43433863667727 7600959357463881646096 130849266565170 43433863667727) (L 134702859460757 9150485872852442087464 134702859460757 134702859460757) (L 135804116164807 725160913396727822 135804116164807 135804116164807) (L 9372076526007534436538 666609717644263436 9372076526007534436538 9372076526007534436538)) (N (L 5838725145 8855211858086892765208 5838725145 5838725145) (L 16980091061 9150512897748741242926 16980091061 16980091061) (L 14832738461 1157533967294447658 14832738461 14832738461) (L 3293453 6272631653468280750094 3293453 3293453)) (N (L 14966579343 9150548914451132366872 14966579343 14966579343) (L 126458200178887 8855401027962940342330 126458200178887 126458200178887) (L 16040943819 1157555960211685458 16040943819 16040943819) (L 3211591 1098959680723894292 3211591 3211591))) (N (N (L 5033271307 7526956208386795044880 909820588183666730 5033271307) (L 11879702699 8855355976573503766558 11879702699 11879702699) (L 16174948557 725157614459142152 16174948557 16174948557) (L 66528440148023 909801896485994504 66528440148023 66528440148023)) (N (L 26939175854089 6420169582758764707864 1098987168515063878 26939175854089) (L 3825655861 8855220876281263800364 3825655861 3825655861) (L 14564384981 88520216379406 14564384981 14564384981) (L 115457138711704186634747998 9224110704167666089996 115457138711704186634747998 115457138711704186634747998)) (N (L 5972893705 6862999526919656341528 5972893705 5972893705) (L 12819325103 9150422829054728552500 12819325103 12819325103) (L 17114587351 108862456250418 17114587351 17114587351) (L 3211543 945833992576712718 3211543 3211543)) (N (L 10773132750418941878276 7526983236581629083676 10773132750418941878276 10773132750418941878276) (L 12175256455500821782538 9150548940839411433544 12175256455500821782538 12175256455500821782538) (L 13429788193594314162220 141303216980076 13429788193594314162220 13429788193594314162220) (L 3490125 81371109064724 3490125 3490125))) (N (N (L 15944059559941 9150287701274697891856 9224317886243199926314 15944059559941) (L 7583703085 7600833269868454576168 7583703085 7583703085) (L 981902380739747986 1098966828892192776 981902380739747986 981902380739747986) (L 9372058511608756486326 945830695518486536 9372058511608756486326 9372058511608756486326)) (N (L 5570453523 6862900447727854010392 115455969525842 5570453523) (L 16711622809 7896134299634698403884 16711622809 16711622809) (L 14832853203 891801246838079508 14832853203 14832853203) (L 1056889 8781541968785162420236 1056889 1056889)) (N (L 14698143891 8855256894083166552088 14698143891 14698143891) (L 1564849 8043681236124437119030 1564849 1564849) (L 1777873 1157536168196784198 1777873 1777873) (L 3490079 78072574181390 3490079 3490079)) (N (L 57727112224777 7379517370382741323804 57727112224777 57727112224777) (L 59928820162635 9150666036628746534988 59928820162635 59928820162635) (L 9372026984762366017710 630578717978099720 9372026984762366017710 9372026984762366017710) (L 3490145 8781415881189735350308 3490145 3490145))))) (N (N (N (N (L 90117 3244397 945846087204618276 90117) (L 11342749833 9150485866255372320796 11342749833 11342749833) (L 14027432139 8043744299713359953998 14027432139 14027432139) (L 62129856946281 630578721870413832 62129856946281 62129856946281)) (N (L 42334217707533 7379409277394614468624 1125993373519118378 42334217707533) (L 11879702697 7600842277067709333544 11879702697 11879702697) (L 64327135158293 725157614727577612 64327135158293 64327135158293) (L 113643749955258445950812216 9224317867551502254088 113643749955258445950812216 113643749955258445950812216)) (N (L 29139004497941 7895918115857467949080 1071972167417954386 29139004497941) (L 11585104751533025091626 8855419034664868462636 11585104751533025091626 11585104751533025091626) (L 138003676356811 1157540562887917588 138003676356811 138003676356811) (L 2105585 9002920912068589207564 2105585 2105585)) (N (L 14698373259 7600896311467144855576 14698373259 14698373259) (L 1548449 7896134305132256542774 1548449 1548449) (L 9445732885817342951584 108862456561734 9445732885817342951584 9445732885817342951584) (L 3244331 1071934784022609934 3244331 3244331))) (N (N (L 4764803079 3408249 909817291662245924 4764803079) (L 1053944579064422538 7895963155152276619294 1053944579064422538 1053944579064422538) (L 131405666967751 9372081013107238862932 131405666967751 131405666967751) (L 16846348531 6272559592575707807752 16846348531 16846348531)) (N (L 918828892453707914 7895990169053459496976 115455700910130 918828892453707914) (L 64324987412501 7379535391378320605224 64324987412501 64324987412501) (L 5973401683 141296640262156 5973401683 5973401683) (L 139105067163835 7305550241306580729868 139105067163835 139105067163835)) (N (L 117108525703317 8043537104443686584344 1108019656671527016 117108525703317) (L 4094074909 9297996778346138517550 4094074909 4094074909) (L 8389369933 945846092506480676 8389369933 8389369933) (L 3383707 9003083041655174840332 3383707 3383707)) (N (L 14832345237 7896134288639582126104 14832345237 14832345237) (L 12027664488512367419398 8043681238323460374586 12027664488512367419398 12027664488512367419398) (L 1892551 1098989370558283850 1892551 1892551) (L 3424565 7453250299084138692628 3424565 3424565))) (N (N (L 79791760605869319544422404 3383707 1125990074984235044 79791760605869319544422404) (L 6936768500368374268044 6863008537417445982238 6936768500368374268044 6936768500368374268044) (L 7583965263 9372081032898448162936 7583965263 7583965263) (L 139104933028021 738665112659066888 139104933028021 139104933028021)) (N (L 96217938927759 7896134284241535614992 909835983628353606 96217938927759) (L 9002857885867424645268 9150512894450206359592 9002857885867424645268 9002857885867424645268) (L 1108004270019068102 1157518572252381198 1108004270019068102 1108004270019068102) (L 114852675792889672121417788 9224038646573628030988 114852675792889672121417788 114852675792889672121417788)) (N (L 5838725127 7379481339386699038744 5838725127 5838725127) (L 4228341815 9371909855430677545006 4228341815 4228341815) (L 6376087583 141298653528106 6376087583 6376087583) (L 3375377 738668411193950222 3375377 3375377)) (N (L 270361 9298140881439586730008 270361 270361) (L 99135754527527676485877768 9150566947541339553850 99135754527527676485877768 99135754527527676485877768) (L 1126030764498567338 1126015366369067090 1126030764498567338 1126030764498567338) (L 3424585 7748542319452104507412 3424585 3424585))) (N (N (L 1155211 9297843639466133225488 891806191956049962 1155211) (L 11745452175 8043735266125826129950 11745452175 11745452175) (L 50033618231379 88519813251080 50033618231379 50033618231379) (L 136905775538359 7748524298456525225992 136905775538359 136905775538359)) (N (L 82209907429036952849055752 7526974227183351070744 8781596046065551425610 82209907429036952849055752) (L 8120639529 7379535393577343860780 8120639529 8120639529) (L 16711885013 1157559254183215118 16711885013 16711885013) (L 140204578889951 9002776796880513089548 140204578889951 140204578889951)) (N (L 972878685320454280 7896017195049270280216 972878685320454280 972878685320454280) (L 17114325175 9298113875234985246772 17114325175 17114325175) (L 1056861 10805379122 1056861 1056861) (L 3408153 891790798524825614 3408153 3408153)) (N (L 12282355881 7379454319987958022172 12282355881 12282355881) (L 129206509478091 9372026963314640552008 129206509478091 129206509478091) (L 69826438094895 1157559260625666158 69826438094895 69826438094895) (L 3293523 1071938082557493268 3293523 3293523)))) (N (N (N (L 155659 3309935 1098968476816916516 155659) (L 1400875 8043744272225569259548 1400875 1400875) (L 121509793849485 9371909873022863589454 121509793849485 121509793849485) (L 62129722695761 9224002615577585745928 62129722695761 62129722695761)) (N (L 81000834017453136196747268 8043492064049366286352 909835981346619442 81000834017453136196747268) (L 11879686289 7379508369780556333096 11879686289 11879686289) (L 14832804051 1157506477490077708 14832804051 14832804051) (L 1153058410315055288 1107960283043528712 1153058410315055288 1153058410315055288)) (N (L 46732801155093 9297870665461944008728 9003083080138081812562 46732801155093) (L 16845873339 9372026947921477763116 16845873339 16845873339) (L 14698569931 1071945231933227028 14698569931 14698569931) (L 3227907 9002956940865608237068 3227907 3227907)) (N (L 981886983952629898 9371783742546483036184 981886983952629898 981886983952629898) (L 2105529 8043744286519220420662 2105529 2105529) (L 16242262246 1098987171535028294 16242262246 16242262246) (L 3391789 6272631656766815633428 3391789 3391789))) (N (N (L 1122313 3506553 9076707901557701165092 1122313) (L 33538124898317 7600833264370896437278 33538124898317 33538124898317) (L 113813078204559 9298239994716249522262 113813078204559 113813078204559) (L 8389599349 7748299118475156291592 8389599349 8389599349)) (N (L 25839664226315 7527091316375616405520 1108000964973576242 25839664226315) (L 93091568025198314593337380 8043618178033072422952 93091568025198314593337380 93091568025198314593337380) (L 7986667603 1157555955514064908 7986667603 7986667603) (L 140204578791611 639588120148426764 140204578791611 140204578791611)) (N (L 954848893111279762 9371702677753190219800 1108016358136594540 954848893111279762) (L 8389107741 7896107279136445759534 8389107741 8389107741) (L 14832853197 141298250907684 14832853197 14832853197) (L 3260681 6272559595874242691086 3260681 3260681)) (N (L 121508719730829 9298086838244058185752 121508719730829 121508719730829) (L 118211393167559 9371864826031473524794 118211393167559 118211393167559) (L 8121032777 1126010968322555978 8121032777 8121032777) (L 3375425 8781415872393642328084 3375425 3375425))) (N (N (L 92369178460297 3539327 1125990074984267812 92369178460297) (L 846771849111306380 8855256897381701435422 846771849111306380 846771849111306380) (L 5436416017 17247830049 5436416017 5436416017) (L 1135043461982863540 9076536749378697986056 1135043461982863540 1135043461982863540)) (N (L 113811198828687 9298239956233342550032 9224317901636362715206 113811198828687) (L 4228309043 9150548923247225389096 4228309043 4228309043) (L 5973401685 1157533965415399438 5973401685 5973401685) (L 139104664395965 7453223273088327909388 139104664395965 139104664395965)) (N (L 10256777031044749737990 7895990173451506008088 10256777031044749737990 10256777031044749737990) (L 4228309039 9372026949020989390894 4228309039 4228309039) (L 6375989279 1071950180607967274 6375989279 6375989279) (L 3490065 9224110705267177717774 3490065 3490065)) (N (L 1319065 9372026936926361485336 1319065 1319065) (L 13490512009 9298276008120105762874 13490512009 13490512009) (L 68727060930637 130852689133672 68727060930637 68727060930637) (L 3162443 9002920916466635718676 3162443 3162443))) (N (N (L 11476787339 6346382602065745772560 909820590465564714 11476787339) (L 12819226767 9298122870339612098590 12819226767 12819226767) (L 1522266157712302098 1157540562082611208 1522266157712302098 1522266157712302098) (L 135805995245751 9002902895471056437256 135805995245751 135805995245751)) (N (L 7674638256168252833928 8855139800492854706200 1071967769371410506 7674638256168252833928) (L 12416639129 9150485875051465343020 12416639129 12416639129) (L 16711884953 1157562552718147598 16711884953 16711884953) (L 140204310388927 76973062111244 140204310388927 140204310388927)) (N (L 12550660253 6863008534118911098904 12550660253 12550660253) (L 516157 9298239976024551850036 516157 516157) (L 1827025 134151224066098 1827025 1827025) (L 3375389 909805197034340366 3375389 3375389)) (N (L 12215238824 7600833263271384809500 12215238824 12215238824) (L 129207314800843 9298086866831360507980 129207314800843 129207314800843) (L 132507191861423 1157562559563251828 132507191861423 132507191861423) (L 3424597 9224480003735157653524 3424597 3424597)))) (N (N (N (L 872488965 3457393 7748524313849688014884 872488965) (L 1342104577880973322 6346436652957855711262 1342104577880973322 1342104577880973322) (L 1695823 9298239990318203011150 1695823 1695823) (L 140753663541456 639585917232857096 140753663541456 140753663541456)) (N (L 112710479093899 7527046280379342618640 1098987168514752562 112710479093899) (L 32439284441139 8043591156435308150824 32439284441139 32439284441139) (L 14295916693 1157518572118163468 14295916693 14295916693) (L 69827377979451 1107960283043561480 69827377979451 69827377979451)) (N (L 83418980840614172431630340 6641584554839210524696 9224480037820018114642 83418980840614172431630340) (L 16845856939 9297969756748374245422 16845856939 16845856939) (L 1810525 1107974028952256532 1810525 1810525) (L 3318163 1071933684510949388 3318163 3318163)) (N (L 51131384569877 8043681219631762702360 51131384569877 51131384569877) (L 9445588753034933305504 9371909859828724056118 9445588753034933305504 9445588753034933305504) (L 958573 1157562556476244038 958573 958573) (L 3522863 7748371182666264117268 3522863 3522863))) (N (N (L 40133852209157 3277179 8781596025174830497828 40133852209157) (L 90673421238059478307651596 7895990176750040891422 90673421238059478307651596 90673421238059478307651596) (L 131406606491847 9372081014206750490710 131406606491847 131406606491847) (L 66528305913909 9002677715489687502856 66528305913909 66528305913909)) (N (L 25840603750411 7896044212248988041232 134148204068914 25840603750411) (L 134702591025317 7822320299542938452008 134702591025317 134702591025317) (L 135804250415303 1157560353560641548 135804250415303 135804250415303) (L 9372081034555501002938 7305577262904345001996 9372081034555501002938 9372081034555501002938)) (N (L 2080579603 7600833261072361553944 1126035154961088620 2080579603) (L 16980091067 7896134300734210031662 16980091067 16980091067) (L 16980353237 93469293297706 16980353237 16980353237) (L 3195149 666610817424326670 3195149 3195149)) (N (L 6375596047 8855392002071987912728 6375596047 6375596047) (L 117661570236615 9298086856935755857978 117661570236615 117661570236615) (L 66527500509225 115459526328402 66527500509225 66527500509225) (L 3522881 81370840186900 3522881 3522881))) (N (N (L 1138699 6420151563962208682000 9076897052742051069988 1138699) (L 34637770743823 7600959365160463040542 34637770743823 34637770743823) (L 16174948559 141304022384673 16174948559 16174948559) (L 2023543 765686710423339016 2023543 2023543)) (N (L 927837191354310794 5829873772398985314328 1107994367903989830 927837191354310794) (L 16577454263 9372080988917983051816 16577454263 16577454263) (L 5973385241 1157540562485264398 5973385241 5973385241) (L 2089087 8781388846397831544844 2089087 2089087)) (N (L 1677893641 9297942723055982067736 1677893641 1677893641) (L 8523341871 7896026217641687826484 8523341871 8523341871) (L 17114587355 1107978977626996778 17114587355 17114587355) (L 3277077 765690009226657806 3277077 3277077)) (N (L 3557138469 6198817663272125448220 3557138469 3557138469) (L 1663051 8855365006862502707272 1663051 1663051) (L 8389500973 141303753916520 8389500973 8389500973) (L 3293515 945837292856688660 3293515 3293515))) (N (N (L 13624500363 7526974222785304559632 8781596028473365381162 13624500363) (L 3288719405 9298275992726942973982 3288719405 3288719405) (L 120410819158163 141296371859464 120410819158163 120410819158163) (L 9372063017957968232630 909801898767892488 9372063017957968232630 9372063017957968232630)) (N (L 5570207763 6420178589958019465240 1071967769371443274 5570207763) (L 16711622837 9150503889449974857772 16711622837 16711622837) (L 12765696389844770185298 1157518572655034388 12765696389844770185298 12765696389844770185298) (L 2105473 7748524300655548481548 2105473 2105473)) (N (L 12550643851 7822239225953552613400 12550643851 12550643851) (L 96718788214909369626001440 9371783759039157452854 96718788214909369626001440 96718788214909369626001440) (L 1810641 137449758998578 1810641 1810641) (L 3490077 945833994321805326 3490077 3490077)) (N (L 15436529838 7527055294175667142684 15436529838 15436529838) (L 1053962173263995018 8855419052257054507084 1053962173263995018 1053962173263995018) (L 131407143362735 5460866824533992112136 131407143362735 131407143362735) (L 3408225 7748398213060121411620 3408225 3408225)))) (N (N (N (L 2483134469 3252619 9002902910864219226148 2483134469) (L 129205167055019 6862945487022662680606 129205167055019 129205167055019) (L 61029271330887 9150548947436481200212 61029271330887 61029271330887) (L 140753663295664 639585921125171208 140753663295664 140753663295664)) (N (L 112711552966797 9371720687753653223440 111057922768946 112711552966797) (L 1482805 7896026211044618059816 1482805 1482805) (L 14832803989 909815644810723340 14832803989 14832803989) (L 1702428837122097210 5460875833932270125068 1702428837122097210 1702428837122097210)) (N (L 99516339626131 7527028270378879615000 137447141638248 99516339626131) (L 4094124077 9150404811357684154414 4094124077 4094124077) (L 6241869853 1157518573728776228 6241869853 6241869853) (L 3449251 1071933684510982156 3449251 3449251)) (N (L 10478164998020239958028 9371846792941266337816 10478164998020239958028 10478164998020239958028) (L 1736904 9372062982216054931510 1736904 1736904) (L 16040911047 111061479817290 16040911047 16040911047) (L 3277107 9002749779680795328532 3277107 3277107))) (N (N (L 40134926082057 3391869 90167202086948 40134926082057) (L 103915460059301 6715425577628246376478 103915460059301 103915460059301) (L 8191291231262545068174 9372081016405773746266 8191291231262545068174 8191291231262545068174) (L 136905641320629 738665109035188232 136905641320629 136905641320629)) (N (L 81605370651179753903570950 7600977371862391160848 134148204101682 81605370651179753903570950) (L 134702322458773 9298059825442386935848 134702322458773 134702322458773) (L 135804653068487 1157506477624295438 135804653068487 135804653068487) (L 2072701 666609717912698892 2072701 2072701)) (N (L 5838675975 9371720692151699734552 5838675975 5838675975) (L 12684992669 9298086850338686091310 12684992669 12684992669) (L 1826911 909820594022334506 1826911 1826911) (L 3162383 738668407570071566 3162383 3162383)) (N (L 999903581619609742 9298122867041077215256 999903581619609742 999903581619609742) (L 1646665 9150548933142830039098 1646665 1646665) (L 16040943787 1098993768604794962 16040943787 16040943787) (L 3227975 891794097059708948 3227975 3227975))) (N (N (L 2885804043 7600743184681767469072 945849385739501610 2885804043) (L 97318524510351 9298077834343338311710 97318524510351 97318524510351) (L 14027432081 725160912994074632 14027432081 14027432081) (L 69826975031351 945830694041829384 69826975031351 69826975031351)) (N (L 44531361898505 6641530511643681980440 1107994367904022598 44531361898505) (L 3825655833 9297942734051098345516 3825655833 3825655833) (L 14564384969 141296774512654 14564384969 14564384969) (L 115457138711704186634747966 7453250294686092181516 115457138711704186634747966 115457138711704186634747966)) (N (L 84628054252200188107194376 7379508360984463310872 84628054252200188107194376 84628054252200188107194376) (L 12819325087 7822320306140008218676 12819325087 12819325087) (L 14967038111 141300532297778 14967038111 14967038111) (L 3227927 78072305303566 3227927 3227927)) (N (L 99517413531813 7600770212876601507868 99517413531813 99517413531813) (L 1486230763086635018 9371909869724328706120 1486230763086635018 1486230763086635018) (L 1957999 141303619682412 1957999 1957999) (L 3162451 1071938082557460500 3162451 3162451))) (N (N (L 24740152582149 9371648630159615164432 93465736970282 24740152582149) (L 3288670225 9150359772062875484200 3288670225 3288670225) (L 1089988771796639890 1157559253780561928 1089988771796639890 1089988771796639890) (L 2039929 945830695786921992 2039929 2039929)) (N (L 1220755 7379409281792660979736 1071972167417921618 1220755) (L 1531963 8855364991469339918380 1531963 1531963) (L 138003542139083 1157533965818052628 138003542139083 138003542139083) (L 1056881 9002902897670079692812 1056881 1056881)) (N (L 12550660235 9150404799263056248856 12550660235 12550660235) (L 1564833 9371846809433940754486 1564833 1564833) (L 2105561 945864784204152902 2105561 2105561) (L 3178789 1071934784022577166 3178789 3178789)) (N (L 10920724719606218129416 7896026204447548293148 10920724719606218129416 10920724719606218129416) (L 59929625469003 9372026965513663807564 59929625469003 59929625469003) (L 8855513644349823500462 7305541231908302716936 8855513644349823500462 8855513644349823500462) (L 3514795 9002776810074652622884 3514795 3514795))))) (N (N (N (N (L 155653 3211631 90166933209124 155653) (L 11879653513 9371846795140289593372 11879653513 11879653513) (L 114912724082829 8855401038958056620110 114912724082829 114912724082829) (L 62129856946257 8781280757807751200776 62129856946257 62129856946257)) (N (L 42333143932933 7526983229984559317008 1071950177185398826 42333143932933) (L 11879702673 7895990182247599030312 11879702673 11879702673) (L 12544200349672429731860 1157503178955145228 12544200349672429731860 12544200349672429731860) (L 113643749955258445145505848 74774039298056 113643749955258445145505848 113643749955258445145505848)) (N (L 46731190542357 8043492068447412797464 1098993765584830546 46731190542357) (L 11585104750433446281258 9298140892434703007788 11585104750433446281258 11585104750433446281258) (L 14967070923 141297177133076 14967070923 14967070923) (L 3162371 945832894541742092 3162371 3162371)) (N (L 837756402579685514 7896044216647034552344 837756402579685514 837756402579685514) (L 2105533 9150512902146787754038 2105533 2105533) (L 1925351 141300532609094 1925351 1925351) (L 3260715 1098956382189486094 3260715 3260715))) (N (N (L 122887 3424633 909817291930681380 122887) (L 1417261 8043537107742221467678 1417261 1417261) (L 114912858267791 9298140915524447191126 114912858267791 114912858267791) (L 16577880275 666607514997129224 16577880275 16577880275)) (N (L 918828892453732493 8043564121643404345360 115455969345586 918828892453732493) (L 64325524299813 7600896320263237877800 64325524299813 64325524299813) (L 6376054867 88520082161676 6376054867 6376054867) (L 139105067032763 7453124193896525578252 139105067032763 139105067032763)) (N (L 117110136316053 8855193843688383250456 1126034055449444456 117110136316053) (L 8389107765 9371783754641110941742 8389107765 8389107765) (L 6241755165 90170758856740 6241755165 6241755165) (L 3178761 9076870017950147264524 3178761 3178761)) (N (L 12684861581 8043708241229526974488 12684861581 12684861581) (L 1468216364308684806 9150485882748046737466 1468216364308684806 1468216364308684806) (L 8121098345 1157559258209747018 8121098345 8121098345) (L 3359035 7748398204264028389396 3359035 3359035))) (N (N (L 110511187435657 3408255 1071946878650515492 110511187435657) (L 846773498580123812 7527091324072197799966 846773498580123812 846773498580123812) (L 5436448841 88520082333708 5436448841 5436448841) (L 136905641074869 738665112927502344 136905641074869 136905641074869)) (N (L 113810124972175 8043708236831480463376 945864780378947654 113810124972175) (L 1499191 7896161319033439420456 1499191 1499191) (L 1108007568621101254 88520215904270 1108007568621101254 1108007568621101254) (L 114852675792886373586534460 6272631652368769122316 114852675792886373586534460 114852675792886373586534460)) (N (L 5838921759 7527055291976643887128 5838921759 5838921759) (L 4228341807 9371927869829187059758 4228341807 4228341807) (L 8523604055 93469293772842 8523604055 8523604055) (L 3408145 738668411462385678 3408145 3408145)) (N (L 270353 9371927857734559154200 270353 270353) (L 12101532535098593320968 9371927876426256826426 12101532535098593320968 12101532535098593320968) (L 8389533805 1157562557281550418 8389533805 8389533805) (L 3457353 909808495569223700 3457353 3457353))) (N (N (L 11476770955 9371630615761105649680 9002902914162754109482 11476770955) (L 16040452267 8043744273325080887326 16040452267 16040452267) (L 1522266157846528083 891801246032773128 1522266157846528083 1522266157846528083) (L 140204444672183 891787499989942280 140204444672183 140204444672183)) (N (L 79724190736521 7600761203478323494936 9076743951245441122378 79724190736521) (L 8120639513 8855274919476792344620 8120639513 8120639513) (L 14564368537 1107974028549603342 14564368537 14564368537) (L 140204578889919 909804095509250060 140204578889919 140204578889919)) (N (L 7969822190145161560200 8043591147639215128600 7969822190145161560200 7969822190145161560200) (L 12819226783 9371900851529957670964 12819226783 12819226783) (L 106390194915959185433296928 17247830066 106390194915959185433296928 106390194915959185433296928) (L 3424537 891790798793261070 3424537 3424537)) (N (L 15503581353 7600815248872875294748 15503581353 15503581353) (L 129207314784459 9372062992111659581512 129207314784459 129207314784459) (L 1648386740367253582 1157560360137310318 1648386740367253582 1648386740367253582) (L 3342675 1098959680724369428 3342675 3342675)))) (N (N (N (L 1161938600137375748 3342703 1107975676205875236 1161938600137375748) (L 32438747504683 9371909845535072895004 32438747504683 32438747504683) (L 14027432077 9298140911126400680014 14027432077 14027432077) (L 111225898279995991998988336 5460875831733246869512 111225898279995991998988336 111225898279995991998988336)) (N (L 95117487743115 7527028265980833103888 945864778902454322 95117487743115) (L 16174686381 7600869298665473605672 16174686381 16174686381) (L 134705007206611 738678858970333196 134705007206611 134705007206611) (L 1153058410180837560 1125974681821446152 1153058410180837560 1153058410180837560)) (N (L 46732801187861 9371657641756916432920 9076870056433054236754 46732801187861) (L 12819325099 9298276000423524368428 12819325099 12819325099) (L 16846119123 1157555956050935828 16846119123 16846119123) (L 3252619 9076743917160580661260 3252619 3252619)) (N (L 981886983818330250 7600959361861928157208 981886983818330250 981886983818330250) (L 1450145 8855401025763917086774 1450145 1450145) (L 893033 1107994370789785670 893033 893033) (L 3440941 738671706104954900 3440941 3440941))) (N (N (L 13745036271621 3187075 9224281854147646013476 13745036271621) (L 59926403964941 8043555122140730982430 59926403964941 59926403964941) (L 131406606491851 9372026971011221946454 131406606491851 131406606491851) (L 68727597867093 666607518621007880 68727597867093 68727597867093)) (N (L 25840603766799 7600878292670588829712 1126015363751493682 25840603766799) (L 93091568025196665124454420 9371783751342576058408 93091568025196665124454420 93091568025196665124454420) (L 7986733143 1098966829160628236 7986733143 7986733143) (L 140204578660539 6051198665889813790732 140204578660539 140204578660539)) (N (L 954862087250813074 6420241640352802766872 1126030756914511980 954862087250813074) (L 12685107381 9150485876150976970798 12685107381 12685107381) (L 16980353243 1098968479837356068 16980353243 16980353243) (L 3293449 666610813532012558 3293449 3293449)) (N (L 8117414157133615890572 9371873814539030609944 8117414157133615890572 8117414157133615890572) (L 127007486189767 7896134307331279798330 127007486189767 127007486189767) (L 66528037642313 1157562556744679498 66528037642313 66528037642313) (L 3408193 891794094777843732 3408193 3408193))) (N (N (L 109961364504713 5756068777307456864272 9003083054849314373668 109961364504713) (L 846773498580074636 9297978755151535980574 846773498580074636 846773498580074636) (L 7583965201 17247862817 7583965201 7583965201) (L 1117027414004367540 9224110701968642834440 1117027414004367540 1117027414004367540)) (N (L 783713206245908618 9372026932528314974224 108858899759174 783713206245908618) (L 7986405427 9371909852132142661672 7986405427 7986405427) (L 8120901719 909815644944941070 8120901719 8120901719) (L 9445872513900345000124 7748371178268217606156 9445872513900345000124 9445872513900345000124)) (N (L 10256777044238889271302 8043564126041450856472 10256777044238889271302 10256777044238889271302) (L 4228309023 9298276001523035996206 4228309023 4228309023) (L 8523603999 1157555957527330858 8523603999 8523603999) (L 3522833 7453250295785603809294 3522833 3522833)) (N (L 1319057 9298275989428408090648 1319057 1319057) (L 14027399305 9372062984415078187066 14027399305 14027399305) (L 68727060930605 141303216980072 68727060930605 68727060930605) (L 3195211 9076707892761608142868 3195211 3195211))) (N (N (L 13624270987 6420169578360718196752 9076707904856236048426 13624270987) (L 16040583343 9371909846634584522782 16040583343 16040583343) (L 1522266157846519826 88519813693448 1522266157846519826 1522266157846519826) (L 140204310192311 9224263824355973709832 140204310192311 140204310192311)) (N (L 1204243 9371648634557661675544 1098989367538286666 1204243) (L 16711622839 7600977387255553949740 16711622839 16711622839) (L 1794139 738678859507204116 1794139 1794139) (L 9445881521099733975230 1071933684510507020 9445881521099733975230 9445881521099733975230)) (N (L 14698143901 7379517368183718068248 14698143901 14698143901) (L 516145 9372026952319524274228 516145 516145) (L 2105567 141303619682354 2105567 2105567) (L 3391773 909805197302775822 3391773 3391773)) (N (L 126456052433064 7895981168451274506268 126456052433064 126456052433064) (L 129206509461643 9371900864724097204300 129206509461643 129206509461643) (L 140203773485263 1126035157578367094 140203773485263 140203773485263) (L 3359067 765702099962249252 3359067 3359067)))) (N (N (N (L 1409359877 3482023 891802893152731172 1409359877) (L 102816082665643 6420223629252828135454 102816082665643 102816082665643) (L 61028197556295 9372026966613175435342 61028197556295 61028197556295) (L 140753663541424 7305550239107557474312 140753663541424 140753663541424)) (N (L 112711552835723 7600833256674315042832 1107994367903711282 112711552835723) (L 1378131176279400466 7379517376979811090472 1378131176279400466 1378131176279400466) (L 16443449557 88520081686540 16443449557 16443449557) (L 68727731871803 1125974681821478920 68727731871803 68727731871803)) (N (L 83418980840616371454885892 6715371531134182948888 130849266565224 83418980840616371454885892) (L 1126004373065261226 9371756733043346669614 1126004373065261226 1126004373065261226) (L 6241869909 1157560354097512468 6241869909 6241869909) (L 3326211 1098955282677825548 3326211 3326211)) (N (L 10478020867438799912972 8855337958876459368472 10478020867438799912972 10478020867438799912972) (L 14295867593 9150666024534118629430 14295867593 14295867593) (L 892965 945866983227408458 892965 892965) (L 3162419 738671709728833556 3162419 3162419))) (N (N (L 22541666230281 3309947 9002956954059747770404 22541666230281) (L 90673421238059478307602444 8043564129339985739806 90673421238059478307602444 90673421238059478307602444) (L 122609439662223 9150666044325327929434 122609439662223 122609439662223) (L 8389566517 9076464691784659927048 8389566517 8389566517)) (N (L 43432789794827 9297996761853464100880 135247849914418 43432789794827) (L 103915996881045 7896107275837910876200 103915996881045 103915996881045) (L 122609976631495 1125988426924900364 122609976631495 122609976631495) (L 9372081034554964132026 7453151215494289850380 9372081034554964132026 9372081034554964132026)) (N (L 5838675987 7895981166252251250712 9224480053213180903534 5838675987) (L 12685058221 8043708253324154880046 12685058221 12685058221) (L 14832803997 141298653085738 14832803997 14832803997) (L 3244301 8781316789903305113614 3244301 3244301)) (N (L 10551960982613844549646 8043744270026546003992 10551960982613844549646 10551960982613844549646) (L 126457663258823 9371873833230728282170 126457663258823 126457663258823) (L 13282196226605859799080 141301337915474 13282196226605859799080 13282196226605859799080) (L 3547567 81371108622356 3547567 3547567))) (N (N (L 1006739467 6715299469142098378768 9224471005331995918372 1006739467) (L 61026049810447 8855337962174994251806 61026049810447 61026049810447) (L 14027448465 725156514947497992 14027448465 14027448465) (L 69827109511255 765686710691774472 69827109511255 69827109511255)) (N (L 1187857 6198808653873847435288 1126008766681907270 1187857) (L 135252682408119 7527055302971760164908 135252682408119 135252682408119) (L 8120901705 88520216346638 8120901705 8120901705) (L 69827243729007 9002749775282748817420 69827243729007 69827243729007)) (N (L 3825410069 9371729699350954491928 3825410069 3825410069) (L 8523341855 9371765743541136310324 8523341855 8523341855) (L 14967070879 1157560355573907498 14967070879 14967070879) (L 3293461 9076563774274997141518 3293461 3293461)) (N (L 3020201989 6346391615862070296604 3020201989 3020201989) (L 50033081294923 9150539933640156676168 50033081294923 50033081294923) (L 7315497005 141304022384744 7315497005 7315497005) (L 3342667 9076743921558627172372 3342667 3342667))) (N (N (L 1155085 7600761199080276983824 9002956957358282653738 1155085) (L 3288703017 9372080983420424912926 3288703017 3288703017) (L 133605361377491 1071945231127920648 133605361377491 133605361377491) (L 9150697582724241866934 9002920909869565952008 9150697582724241866934 9150697582724241866934)) (N (L 417811 6641539518842936737816 1098989367538319434 417811) (L 12416524441 9298077842039919706156 12416524441 12416524441) (L 12765696389844770185290 88520618557460 12765696389844770185290 12765696389844770185290) (L 1056895 891789699013197836 1056895 1056895)) (N (L 14698127499 7896026202248525037592 14698127499 14698127499) (L 1564861 7822320307239519846454 1564861 1564861) (L 2105565 141304022384690 2105565 2105565) (L 3359007 9076743918260092289038 3359007 3359007)) (N (L 1384489 7600842270470639566876 1384489 1384489) (L 1053962173398212746 9298140910026889052236 1053962173398212746 1053962173398212746) (L 140203773255855 6051162634893771505672 140203773255855 140203773255855) (L 3440993 765702103586127908 3440993 3440993)))) (N (N (N (L 2483200005 3277175 9076689887159191650340 2483200005) (L 837765199746654346 7379454321087469649950 837765199746654346 837765199746654346) (L 61028197523471 9371909876321398472788 61028197523471 61028197523471) (L 16577896691 8781289765007005958152 16577896691 16577896691)) (N (L 774704907479523466 6715398548333900709904 1071967769371164722 774704907479523466) (L 33538661834773 8043600163634562908200 33538661834773 33538661834773) (L 16443416725 945844441829752844 16443416725 16443416725) (L 1702429936633724986 6051171644292049518604 1702429936633724986 1702429936633724986)) (N (L 117108525670547 7600815246673852039192 1099009158747635816 117108525670547) (L 4094124061 7600896323561772761134 4094124061 4094124061) (L 6241820749 90170758414372 6241820749 6241820749) (L 3482023 1098955282677858316 3482023 3482023)) (N (L 85837127663781805736230924 7600977376260437671960 85837127663781805736230924 85837127663781805736230924) (L 1736908 9372080996614564446262 1736908 1736908) (L 1958119 141300801044554 1958119 1958119) (L 3309875 9076536755975767752724 3309875 3309875))) (N (N (L 79790579942186610048679940 3416479 1071946878650482724 79790579942186610048679940) (L 95119232770189 6862999530218191224862 95119232770189 95119232770189) (L 8781650092566125297806 9298276037806919712880 8781650092566125297806 8781650092566125297806) (L 139104664576213 7305649318299359805448 139104664576213 139104664576213)) (N (L 81605370723237347941498886 7896125277042280857616 135247849947186 81605370723237347941498886) (L 846777897163456660 9371864816135868874792 846777897163456660 846777897163456660) (L 9076798002144061571270 738678859104550926 9076798002144061571270 9076798002144061571270) (L 68727732084845 8781316788803793485836 68727732084845 68727732084845)) (N (L 5838921753 6641611576436974796824 5838921753 5838921753) (L 16980091053 9371873826633658515502 16980091053 16980091053) (L 6376087639 945849391041364010 6376087639 6376087639) (L 3211535 7305649321597894688782 3211535 3211535)) (N (L 1318945 9371909843336049639448 1318945 1318945) (L 57729259986953 9298122885732774887482 57729259986953 57729259986953) (L 16846250187 1157559258746617938 16846250187 16846250187) (L 3260743 891794097328144404 3260743 3260743))) (N (N (L 5033287691 7895891089861657165840 93465468092458 5033287691) (L 11879702671 9371864810638310735902 11879702671 11879702671) (L 16174948553 1157506477221642248 16174948553 16174948553) (L 1684412239320891446 74773770420232 1684412239320891446 1684412239320891446)) (N (L 44531361882121 6715317487938654404632 1126008766681940038 44531361882121) (L 8120639543 9371729710346070769708 8120639543 8120639543) (L 16711885015 1071945231530573838 16711885015 16711885015) (L 115457138711704186634616894 7748398199865981878284 115457138711704186634616894 115457138711704186634616894)) (N (L 828750302635262088 7527082313574408159256 828750302635262088 828750302635262088) (L 17114325179 7896107282434980642868 17114325179 17114325179) (L 17114587343 111061479538738 17114587343 17114587343) (L 3277079 78072573739022 3277079 3277079)) (N (L 11544101029 7895918118056491204636 11544101029 11544101029) (L 1486237360156401674 8855419050058031251528 1486237360156401674 1486237360156401674) (L 69826572574799 135250735710316 69826572574799 69826572574799) (L 3195219 1098959680724336660 3195219 3195219))) (N (N (L 42332338626565 6346391609265000529936 1071950177185366058 42332338626565) (L 7583703081 6641611585233067819048 7583703081 7583703081) (L 1089990970819895442 1107974028146950152 1089990970819895442 1089990970819895442) (L 66528440393833 8781596009781667708936 66528440393833 66528440393833)) (N (L 14161191059 7526983234382605828120 1098993765584797778 14161191059) (L 67624193450035 9298086849239174463532 67624193450035 67624193450035) (L 14832853195 909815645347594260 14832853195 14832853195) (L 2105599 9224263826554996965388 2105599 2105599)) (N (L 14698143883 9297978751853001097240 14698143883 14698143883) (L 2105535 8855355989767643299894 2105535 2105535) (L 1777825 1157540566243360838 1777825 1777825) (L 3457321 1098956382189453326 3457321 3457321)) (N (L 89464347826477860678565896 9371765730346996776988 89464347826477860678565896 89464347826477860678565896) (L 59928551710733 9298276018015710412876 59928551710733 59928551710733) (L 9372026984762365821102 7453115184498247565320 9372026984762365821102 9372026984762365821102) (L 3539297 9224137738959569895460 3539297 3539297))))) (N (N (N (N (L 90119 3244399 90167201644580 90119) (L 12416524425 7600977378459460927516 12416524425 12416524425) (L 14832738507 9150548944137946316878 14832738507 14832738507) (L 62129856946225 9002641686692668473352 62129856946225 62129856946225)) (N (L 42334217805837 7600770206279531741200 1098971775352274986 42334217805837) (L 16174686383 9150368779262130241576 16174686383 16174686383) (L 12544308438262711230484 725160913262510092 12544308438262711230484 12544308438262711230484) (L 113643749955257345633878072 1071931485487693832 113643749955257345633878072 113643749955257345633878072)) (N (L 29138736029701 8855148807692109463576 1108000964973789266 29138736029701) (L 12685107371 9150666019036560490540 12685107371 12685107371) (L 16846151899 88520619032596 16846151899 16846151899) (L 3195139 945832894810177548 3195139 3195139)) (N (L 981871590655541386 9150422813661565763608 981871590655541386 981871590655541386) (L 1515697 9371873831031705026614 1515697 1515697) (L 1990887 1071965573770756166 1990887 1990887) (L 3309867 1107963581578444814 3309867 3309867))) (N (N (L 4764852231 3449251 8781559996377811468324 4764852231) (L 24741897609229 9150341752166807830558 24741897609229 24741897609229) (L 122609439695047 9371927891819419615318 122609439695047 122609439695047) (L 16846315731 7305577260705321746440 16846315731 16846315731)) (N (L 1171471 8855220860888101011472 1071972167417741362 1171471) (L 64324987297813 7822257249148155150376 64324987297813 64324987297813) (L 65426781003847 141296640294924 65426781003847 65426781003847) (L 140204578857179 7748272099076415275020 140204578857179 140204578857179)) (N (L 117110136348821 9150341748868272947224 1126035154961088616 117110136348821) (L 4094009373 7600959373956556062766 4094009373 4094009373) (L 8389369885 141298250874916 8389369885 8389369885) (L 3211529 9224470992137856385036 3211529 3211529)) (N (L 14832345229 8855364980474223640600 14832345229 14832345229) (L 1468220762355195910 8855355991966666555450 1468220762355195910 1468220762355195910) (L 7584161865 1107996569813041226 7584161865 7584161865) (L 3506491 765693307493105684 3506491 3506491))) (N (N (L 110512261177481 3473791 1098968476817391652 110512261177481) (L 792728653582860428 7600878300367170224158 792728653582860428 792728653582860428) (L 7583965261 88520216551438 7583965261 7583965261) (L 139104664330421 8781388844198808289288 139104664330421 139104664330421)) (N (L 113811198713999 8855401004873196158992 945864780647383110 113811198713999) (L 3825655859 8043744278822639026216 3825655859 3825655859) (L 1108007568553951430 141296774037518 1108007568553951430 1108007568553951430) (L 139105067245789 738667308058443788 139105067245789 139105067245789)) (N (L 5838921735 7600842268271616311320 5838921735 5838921735) (L 4228341791 9150666020136072118318 4228341791 4228341791) (L 6376054815 93467146289194 6376054815 6376054815) (L 3440913 8781388847497343172622 3440913 3440913)) (N (L 1319071 9150666008041444212760 1319071 1319071) (L 14027399367 9298239979323086733370 14027399367 14027399367) (L 7584194637 10805411944 7584194637 7584194637) (L 3490121 909808495837659156 3490121 3490121))) (N (N (L 13624254603 5829873768000938803216 7748542331546732412970 13624254603) (L 105015105904783 8855401012569777553438 105015105904783 105015105904783) (L 12470404365078758055954 909815644542287880 12470404365078758055954 12470404365078758055954) (L 136905775308983 891787500258377736 136905775308983 136905775308983)) (N (L 7674638256168252850316 7895909108658213191704 9224317903835385970762 7674638256168252850316) (L 12416639157 7822320301741961707564 12416639157 12416639157) (L 16711885001 1157560353694859278 16711885001 16711885001) (L 140204578824415 945832893065084940 140204578824415 140204578824415)) (N (L 10671595667 9150395792063801491480 10671595667 10671595667) (L 17114325167 8043744285419708792884 17114325167 17114325167) (L 1827037 17247862834 1827037 1827037) (L 3473689 9224263827654508593166 3473689 3473689)) (N (L 15503646889 7379472334386467536924 15503646889 15503646889) (L 120410282221707 9372081006510169096264 120410282221707 120410282221707) (L 1648379043718479918 1157562559160598638 1648379043718479918 1648379043718479918) (L 3375445 1107966880113328148 3375445 3375445)))) (N (N (N (L 1204363 3408241 1125990074983792676 1204363) (L 1342097980676988938 9372026939125384740892 1342097980676988938 1342097980676988938) (L 14832738445 9371927887421373104206 14832738445 14832738445) (L 111225898279995991730552880 6051171642093026263048 111225898279995991730552880 111225898279995991730552880)) (N (L 112709673787531 6420241635954756255760 108858631045170 112709673787531) (L 11879653521 7822230227550390878248 11879653521 11879653521) (L 121510330785941 1157515273583230988 121510330785941 121510330785941) (L 2056315 1071931485487726600 2056315 2056315)) (N (L 46732801122309 6346436649659320827928 9224444009022999085138 46732801122309) (L 138001528610987 9372080991117006307372 138001528610987 138001528610987) (L 16846119115 1098966829697499156 16846119115 16846119115) (L 3260675 9224317869750525509644 3260675 3260675)) (N (L 981886983952547978 7822320290746845429784 981886983952547978 981886983952547978) (L 2105521 9150548930943806783542 2105521 2105521) (L 958569 1157560357452955718 958569 958569) (L 3457325 7305649324896429572116 3457325 3457325))) (N (N (L 22541129293829 3219847 945846088681275428 22541129293829) (L 59926403915789 6715398556030482104350 59926403915789 59926403915789) (L 122609439694991 9298276023513268551766 122609439694991 122609439694991) (L 68727597867061 666607518889443336 68727597867061 68727597867061)) (N (L 43432789811215 7896026197850478526480 7248609330 43432789811215) (L 93091568025198314593222676 7527172394363048755240 93091568025198314593222676 93091568025198314593222676) (L 7986667591 1157559254048997388 7986667591 7986667591) (L 9372081034555501134042 6272559594774731063308 9372081034555501134042 9372081034555501134042)) (N (L 954862087519248530 7379472332187444281368 1108019656671527020 954862087519248530) (L 12685107373 9298059828740921819182 12685107373 12685107373) (L 14832853149 1125990077601628196 14832853149 14832853149) (L 3326217 7453151216593801478158 3326217 3326217)) (N (L 1302559 7896161310237346398232 1302559 1302559) (L 127008023109831 8043708259921224646714 127008023109831 127008023109831) (L 66528037642281 115459526295634 66528037642281 66528037642281) (L 3440961 909808493555761172 3440961 3440961))) (N (N (L 109962438246537 5829855753602429288464 9076870031144286797860 109962438246537) (L 1433647 9371765731446508404766 1433647 1433647) (L 14027448525 141303216980001 14027448525 14027448525) (L 1135041812513849524 7453250292487068925960 1135041812513849524 1135041812513849524)) (N (L 927828394321764490 9298275985030361579536 1071965570348154950 927828394321764490) (L 7986470967 9372026945722454507560 7986470967 7986470967) (L 5973401625 1157536164438687758 5973401625 5973401625) (L 1153060609606779068 738667311682322444 1153060609606779068 1153060609606779068)) (N (L 10256777044239291924486 8855220865286147522584 10256777044239291924486 10256777044239291924486) (L 8523341879 9372062977818008420398 8523341879 8523341879) (L 14967070935 1098971778372239402 14967070935 14967070935) (L 3178773 7748398200965493506062 3178773 3178773)) (N (L 1351717 9372062965723380514840 1351717 1351717) (L 14564270217 9371864833728054919240 14564270217 14564270217) (L 62129722466349 141303619682408 62129722466349 62129722466349) (L 3244363 9224281845351552991252 3244363 3244363))) (N (N (L 1400971 6641530507245635469328 945849387216158762 1400971) (L 16040452239 9150666011339979096094 16040452239 16040452239) (L 120410953392339 141296371826696 120410953392339 120410953392339) (L 9372063017957968363734 7748542312855034740744 9372063017957968363734 9372063017957968363734)) (N (L 172051 6198817661073102192664 1107996566927245386 172051) (L 12416622761 7896125292435443646508 12416622761 12416622761) (L 52232909905995 1157515274120101908 52232909905995 52232909905995) (L 9445881521099197104318 1098955282677383180 9445881521099197104318 9445881521099197104318)) (N (L 12550643859 7527091320773662916632 12550643859 12550643859) (L 499769 9372080995515052818484 499769 499769) (L 1826977 135250735710258 1826977 1826977) (L 3440925 9076707889463073259534 3440925 3440925)) (N (L 15436464296 9371720694350722990108 15436464296 15436464296) (L 981897982156300426 8855401037858544992332 981897982156300426 981897982156300426) (L 140203773485231 1157562559697469558 140203773485231 140203773485231) (L 3318163 7305676355290286866468 3318163 3318163)))) (N (N (N (L 2483101701 3506545 891802893421166628 2483101701) (L 129204361732267 6641584558137745408030 129204361732267 129204361732267) (L 43435743043599 9372062995410194464846 43435743043599 43435743043599) (L 1153054011731607728 7453124191697502322696 1153054011731607728 1153054011731607728)) (N (L 95118293082253 7895981161854204739600 945866977925742642 95118293082253) (L 1378133375302656018 7600878305864728363048 1378133375302656018 1378133375302656018) (L 14564368533 141296639819788 14564368533 14564368533) (L 69827243499579 9076870015751124008968 69827243499579 69827243499579)) (N (L 99516071190675 6862945483724127797272 134148204101736 99516071190675) (L 1548349 7600878309163263246382 1548349 1548349) (L 6241869901 1125988427461771284 6241869901 6241869901) (L 3350935 1107962482066784268 3350935 3350935)) (N (L 10478164982626875768844 9150485864056349065240 10478164982626875768844 10478164982626875768844) (L 14228750536 9372026953419035902006 14228750536 14228750536) (L 958501 111061479784522 958501 958501) (L 3195187 738671709997269012 3195187 3195187))) (N (N (L 40133852274697 3342715 9076743930354720194596 40133852274697) (L 97318390292645 8855220868584682405918 97318390292645 97318390292645) (L 131405532684431 9298239996915272777818 131405532684431 131405532684431) (L 7852433461 9224038644374604775432 7852433461 7852433461)) (N (L 43433863536651 9371783738148436525072 137447141605426 43433863536651) (L 134702859460773 8043681228427855724584 134702859460773 134702859460773) (L 135804653068499 1157562552583929868 135804653068499 135804653068499) (L 9298289549712696230074 7748299120674179547148 9298289549712696230074 9298289549712696230074)) (N (L 3691241497 8043555118842196099096 3691241497 3691241497) (L 12685058205 8855364992568851546158 12685058205 12685058205) (L 16980353229 891806195512819754 16980353229 16980353229) (L 3260685 9076464695083194810382 3260685 3260685)) (N (L 12819095695 8855401009271242670104 12819095695 12819095695) (L 126458200129735 8043744288718243676218 126458200129735 126458200129735) (L 16846282987 1071972170840522834 16846282987 16846282987) (L 3162439 1071938082557018132 3162439 3162439))) (N (N (L 2885787659 6862873421732043227152 9224480012531250675748 2885787659) (L 11142328850567662002190 7600977379558972555294 11142328850567662002190 11142328850567662002190) (L 14027432137 1157502079175065608 14027432137 14027432137) (L 69827109511223 9002776794681489833992 69827109511223 69827109511223)) (N (L 9346855575561 6346382606463792283672 1071965570348187718 9346855575561) (L 1515577 7600842279266732589100 1515577 1515577) (L 8120901657 141296774479886 8120901657 8120901657) (L 69826975227999 9076536751577721241612 69826975227999 69826975227999)) (N (L 5972893717 6715425574329711493144 5972893717 5972893717) (L 12819325111 7896044232040197341236 12819325111 12819325111) (L 14967038159 1157562554597195818 14967038159 14967038159) (L 3162391 909805195020877838 3162391 3162391)) (N (L 3557072901 6715326497336932417564 3557072901 3557072901) (L 1486237360290627659 8855401035659521736776 1486237360290627659 1486237360290627659) (L 68726792233005 130852689133676 68726792233005 68726792233005) (L 3391821 9224317874148572020756 3391821 3391821))) (N (N (L 15944059559947 7895909104260166680592 9076743933653255077930 15944059559947) (L 3288702993 7379472340983537303592 3288702993 3288702993) (L 1089990970954121427 1157555955245629448 1089990970954121427 1089990970954121427) (L 9372063017957162926262 9076707886164538376200 9372063017957162926262 9372063017957162926262)) (N (L 679955 6715326495137909162008 9076870052035007725642 679955) (L 16711622825 9371864818334892130348 16711622825 16711622825) (L 138003542139091 141297176690708 138003542139091 138003542139091) (L 1056893 891789699281633292 1056893 1056893)) (N (L 12550660243 8043600154838469885976 12550660243 12550660243) (L 1564857 7896107283534492270646 1564857 1564857) (L 1810593 909835987185123398 1810593 1810593) (L 3473695 9224317870850037137422 3473695 3473695)) (N (L 26940786647049 9297969746852769595420 26940786647049 26940786647049) (L 1679437 9371927886321861476428 1679437 1679437) (L 9372026984762366017742 6272523563778688778248 9372026984762366017742 9372026984762366017742) (L 3473761 765702103854563364 3473761 3473761)))) (N (N (N (L 1006706695 3309943 9224263839749136498724 1006706695) (L 1053937981860438154 7600815249972386922526 1053937981860438154 1053937981860438154) (L 114912858300615 9372026969911710318676 114912858300615 114912858300615) (L 16846332147 9076437670186895654920 16846332147 16846332147)) (N (L 918820095555379338 7379481334988652527632 1098989367538040882 918820095555379338) (L 29140480991253 9150404808059149271080 29140480991253 29140480991253) (L 9003002018649834406036 1157540562351046668 9003002018649834406036 9003002018649834406036) (L 140204713140459 6272532573176966791180 140204713140459 140204713140459)) (N (L 117110136283283 7822176175558769311768 1108016358136594536 117110136283283) (L 8389107771 7896044228741662457902 8389107771 8389107771) (L 8389369941 891802896977936420 8389369941 8389369941) (L 3514795 1107962482066817036 3514795 3514795)) (N (L 10537312397 9371864807339775852568 10537312397 10537312397) (L 1630279 7822320309438543102010 1630279 1630279) (L 16577781959 1071967772794011722 16577781959 16577781959) (L 3326259 9224110708565712601108 3326259 3326259))) (N (N (L 79791760533807327459983364 3506557 1098968476817358884 79791760533807327459983364) (L 97318390243469 7822230222052832739358 97318390243469 97318390243469) (L 8781650092566125265038 9372063014101892137072 8781650092566125265038 8781650092566125265038) (L 134706483601589 7453223270889304653832 134706483601589 134706483601589)) (N (L 81605370723245044522893318 9150503874056812068880 1108016358136594482 81605370723245044522893318) (L 1098981675520925860 7822347321140702724136 1098981675520925860 1098981675520925860) (L 999917878962176198 1157515273717448718 999917878962176198 999917878962176198) (L 114852675792889672658419772 9002677717688710758412 114852675792889672658419772 114852675792889672658419772)) (N (L 5838725139 6715398552731947221016 5838725139 5838725139) (L 16980091037 8855401021365870575662 16980091037 16980091037) (L 6376087631 1157540564364312618 6376087631 6376087631) (L 3244303 7453223274187839537166 3244303 3244303)) (N (L 270367 8855419023669752184856 270367 270367) (L 57729796874249 9371909862027747311674 57729796874249 57729796874249) (L 16846250155 1108000967859552338 16846250155 16846250155) (L 3293511 9002902902068126203924 3293511 3293511))) (N (N (L 5033517067 8043465042451602014224 93465736527914 5033517067) (L 16040468655 7896134291938117009438 16040468655 16040468655) (L 14027399313 738678858701897736 14027399313 14027399313) (L 1684415537855774774 74774038855688 1684415537855774774 1684415537855774774)) (N (L 82209907429036952849072140 6862891440528599253016 945866979402203210 82209907429036952849072140) (L 8120639541 7822230229749414133804 8120639541 8120639541) (L 14564384921 1157555955648282638 14564384921 14564384921) (L 115457138711704186097745982 765688909446594572 115457138711704186097745982 115457138711704186097745982)) (N (L 972865490711117960 7600869289869380583448 972865490711117960 972865490711117960) (L 12819292335 8043681235024925491252 12819292335 12819292335) (L 14966972575 115459526115378 14966972575 14966972575) (L 3293463 1098956382189010958 3293463 3293463)) (N (L 12080971941 8043492070646436053020 12080971941 12080971941) (L 1486237360290619402 9150566955237920948296 1486237360290619402 1486237360290619402) (L 69826572574767 141303753916524 69826572574767 69826572574767) (L 3227987 1107966880113295380 3227987 3227987))) (N (N (L 24740957921293 6420178585559972954128 1098971775352242218 24740957921293) (L 7583703057 6715398561528040243240 7583703057 7583703057) (L 1089990970954113170 1125988426656464904 1089990970954113170 1089990970954113170) (L 66528306077753 9002956938666584981512 66528306077753 66528306077753)) (N (L 1728659 7600770210677578252312 1108000964973756498 1728659) (L 67623924949035 9371873825534146887724 67623924949035 67623924949035) (L 138003676356819 1157536164841340948 138003676356819 138003676356819) (L 2105597 7748542315054057996300 2105597 2105597)) (N (L 14698373279 9371765728147973521432 14698373279 14698373279) (L 1548473 9298077847537477845046 1548473 1548473) (L 2105553 108862456528966 2105553 2105553) (L 3522857 1107963581578412046 3522857 3522857)) (N (L 11879653541 7379535384781250838556 11879653541 11879653541) (L 12249052440094493458444 9372062994310682837068 12249052440094493458444 12249052440094493458444) (L 9372026984762097385646 7748263089678137262088 9372026984762097385646 9372026984762097385646) (L 3309929 891802890870865956 3309929 3309929))))))
set_option maxRecDepth 524288 in
private def p38142 : Prog := (q (q (q (q (q (packedGroup 6 0x48b491382d906860d3c8da898892bb25944af83d512b92a9e05381c7037615842ad85550ada159c29d81c5154e244c46a892b1246248419181950dea146c3b5876d090a1c8c38c891f0fda1fcc25284f30d1e1a5c348891712520ccc555c6410d992a9e05381c7037615842af855b0ada15ac2b481c501aa279c54792331336078c549c6f514052a3e1e891b90d15280e4b6895b068626024f3c1c702ee05ec4f38289065e0e4a4f3c09d24250c6e0e38031005e036406d81c5014e0054009801700560c6c16b8377070e0bc417a82eb05f206ec2b485550ab6157c2b0815f01f6280c4f3816b02462a3c5498343153a2a6c2428a9895272aa45558485154d2a3e5498a8f090a2a424f3c02f1406036405380150026005c4f3801115c701bc502c2710b3a07c2501c6f50df22b424ffd1730eb127e60cb89f18aca1db441e87f293cf07144f389f1064606543b6876f0e321c6c3d687a306e60aa41658aa106a629fa4f8c9e5016227824f3ca7d01622a3218dc1c702ba474c26485690ae215ec27284e909d6137c0dd80fb06820d6c1b0836506d20c6c0b6812113ce27c44fc86f50df22f924fcc9f90a2a492c5ae922316ed27e65af922316f127c65ea8b5b16ea1be491149e7974a1be45cf8ba11746121628a924a86370d0418d8aa315722a544f1831d0df20b741b7d1f103290c6e097837906820dbc4f889f9140a280c4ff86f505ba08240ed89e7063608341b982310f5a20f43c5436f86f20dd41b781950eda1dbc3b887190e361c743f987eb0f1e08240ed82bb15c61484242848716522b9c118820d0da22cb43168b2e95cf2ba45738aea96532e845d28ae78df21292571cae7173e2ca4106823086df0dd41b7831d064e2e7c5d08ba515c6148491081db0c520afa929c5130a5e14d44828901249714f49255251872a02821a1c34324450b3e37c82af0f421c643d6882306e60b3c341524f88ae4936204843aa497132c2318565090a49263f9883d0fd11fe638f87f90ac9491e1ac88f906820d7c1b388f7121a491637a92228f1b1bfc380870312162424483851f065218b426885cd090e08d43f588270f19490e907924181360e723ecc33b03c208223c8c5230bae08d420087910ff61f6291fc373236e48f63d5923b9086210291cc82f0eb148de37986fd0dfe1c04486890b12120d4c91ac32505be48963179224a467250c058898ca463195c32d89b8a4470c6416c829306e6488c154522f907a1e82916c955016226b2915c93f016225c2914c93d0162257a913c8d901622392912c2af06e6488e3d0883d0f59488637c84870fd21c643f988230aca12b4341521f89ce1a2a90ec2df2369486e22e861aa433127415f521791e20aec90ac32709360e5447e8525033a1dc438e878f046a175c368890aa42704a4908c1e11d59483e144833503b648366478c8d0725482e144833503b6090a8fec32323f934be6978d31072548260e591d30af60e4a903c1db041148160ce82af0ede209c3d152038c46162a900c5bf0b1547fe0ed8335057d47f61498343235346a415451fb8b46162a8fcc33523ef0a241c951f5839605728f9c9830162250250dca1b05ea23e28f8c77306e61c7c3d851ef8a6e1b428f6c92923aa2aea8f5cd351a660e4a374c6e90bf147a615891e78402077a8eec12923ba04ba8f2ca3123aa23ca82ad0550b26412a8f1c46d230f461c3ac51e190121e128efc3f707b9477627291d2a3b733c46798392a3b3000c8aec3db22ba08428ebc5b70b3a162a8eac1cb09d2058a8e9c1cb02c547462d183b88e7b1cf441787cca39f1f3c3ef48358fde20d28e6c5931dd5472e8c4846ca39317042c551c78b7647028e2c81b0e7d470e2e083f4894b12942518564a38316642c551bf8f721c243e683daa37b210c3d251bb8b6e162a8dcc59f07710ffe1ea83fe8dc31bd42a486e0a36f1bd437051b58dee149c1b9819d0f5a46ce41e876ca3631f7c418c81b106146be032823d013920064168800a35b45748b151ab857607828d4c7a10f461c6438d87ad0ede0dcc2b1819c8ebb20243ae51a78e061bfc37e8c190bbe304a8d2c57f07220e3c04c80e68f7f1fbc3df51a387be46868ae8212a33f0f441cd519d8b26373a8c5c7030e02462a3c4c64b093d1c5e38b8788a3371e1c388c00d0e261c428a8d151074946661d487170f81465e417873ca32b16346e9519387760e628c8c7b90e121f341ef518f88da46368c483a8a31716c42d98c28a3131ee48c3c82f0fb91f3e40d87cea30b19f46e6518388120e723a7c82d0e9d46062c78dcca2ff18bc316917d852e45d423547e38fde1f8a8bdc8090fc145e62c68dcea2ef11b414c91758fc61fbc3ce5173905e1e5a8b8c10b1a2145be2c68cd68ef71e54416877a8e6320b4398516d90121e6a8b5c3dd22d300343e7881b0e15459e072806101a1459632d8b4ea2c7017c1ee51618cb2305a8afc58f1bb545368ad83de95b71c0c37f914d15b545763c3915b8fde1f4a8acc5931aa1455e20a915587be454e1d49151a2861f328a7c7010dfa12e4337514d8e061bfc2e785d716912b6e56d85cb15b1452e6ed91498b1e37228a3c061002145163c38212a28720bc3dc478390361e0a8a0c4bf0cdd44fe2e785d7186d44f620a83a8a2771c0c37e82650bf144e62d08670a26f112413e85b10c1d) (packedGroup 6 0xcbc10781890f0e13b438987d307be02bc47b88f9068623d2156cb2f014e0044031806f00e2322c9098c871d5e3ad41448393065e062415688db8aa224fc30ac5290a560e72156cebb1916321c1c98317038a489c91488db23e606543b7871b0f460ab417f82d51d861684311858b1d7216dc75e8615151d2d6e6778ced07250ab615482ad05be18a45cf870109ce1a32597c0fb02512a4e1b3835906be2a4a4a3c8ff015a251a593c0af248e23d2164c341038a489c91482c906460654273876d173e1c6416f87ad06e52aae1b3835906be1b345494a8f8832180c4d34a5384da10f2518c6030bcd1e3e0a2897085930df41a081c5244e48a419181950eda1c643d6837305b20b7c9158b9f05a61a2a118c283064e06543b5876d0ee21c8c38c871d10821eb43c78231041609c40f185db0bea25b44cd86f5236e0b241b9493f88a22d6c2c1455591ee02b449f431b872a0292163c02b23a613a4272839a832f065c05880af1461065e52980ad164d05a6018802d005e036406d80150026005c015831b058e05a40cb44f38dba0d6e91e8372832f029c0e38377037615842ad85550ace14ec1c5837f038a0d6c46a892b1246248437a851b090a065c48f876b0eda1c8c38c87ed0fe6159425284cd09e6249c3478691155624a21adc0a7038e0ddc0dd85610abe156c2b5856905ae071417782e905ee262c1ad8b29152605dc0bd801086b707149169227245248ac191834f165e46a2163c169058d0d161a28f9d1d82076c0504345824e0e72180c5a103e50b1e1a2836906ca0d841ad837d06820c6c0e38031005a00bc06c81c5002a004c547891911aa24ac48b891512221bd418e80b1032a24743b5876d0abe114439187190f4a1eb41b982dd058e249c18084e70d2e1a4c2c189230a5a24a2547c34506d20d941b0835b06fa0dd41a0831b006200b406c81c5014e0054009802b16be1b345ae855f151d2d761b4836506c20d6c1be837906822e82366c8e1133626044b686f5063a06543b5876d0e461c643d287ad06e60b74163899706021a3c34b869313262664321852d0d992a3e01680d5002a004c54784db09ce19cc5ae800f01f603fc1e48b791d823adc75884ab059a25d25aec4e116ea2d725d1c61d0ce12e860e280d5245648cc91691f3244e1bd418e8195165e1db438c87ad06e60b745cf820903b62cb4273868d05763ac25cfc9a9016225425afc34506d20d941b0835b06f20dd418d8031005a03640e280a7002a004c00b88db1526157c5af4a939526266a5afc0d5002a004c00b8451151e13840988b7516be259c1e4843b087e16e4111824916f3493c04f4b7588a201c45ad4b5f89c22d76228818d15d22d6e1e4843a95d30f841ce4a8f8056261a4f3c43b087e16e42fc498788a20f444aec3ad03e5236e0e2922b23e6489c914867785b247f21a2c34502d3059c0b480108ce719cc2c386768693078c5014345814e071c0dd85610ab615542b685670a760c6c016802f01b6071400a8013068a0d2446a892b1246248437a851b090a065c48f876b0eda1c8c38c87ed0fe6159425284cd09e6249c34786970d22191448b8929065a1b321a4c0a7038e06ec2b0855f0ab615b42b58569063600c4016802b06921bd44c58a8f13350d2605381c703760d142b0855f0ab6155429d831b006200b406c81c5002a004c00b802b13ce236c91981e30691236e574802b002e004c00a80d9005a0c6c1a280a7038e06ec2b685610abe156c2b585690a76236c015898705a9236e8fc81c516b60a0c916922711b648ac19381950ed61db43b887230e321c7442087ad0f1e25741184b5b81aa47e45968393062e2d6c15a820896b73ac45948b2f838a48b4913922b032a0d3c16391f095d300ac00b8013002a0364016803106360d144f380a7038e06ec2b685610abe156c2aa856b0ad214ec0e28ae9151e078c9194b2d80c60272574c34915cf1a341e8868b0c762a9e2cf8678869326444708993133626044b6865b0a360d2434b81970dba48ec3b549e7814e071c0dd85610abe156c2b6856b0ad214ec0e2832d07260a241419233245a489c54788db064e06543b5876d0ee21c8c38c871d10821eb43c782310416257491582d5062a16844c4c6230cdd25761a79231236e0dcc12a82dd12a1236e49680b112650d1605381c7037615842ad85550a760c6c018802d005e036406d81c5002a004c00b802b154e262c1a2891311aa249c4918921064625721a2c02d0636029c0e381bb0ac200ac00b8013002a036c06c802f00622a9c4c5855b0aaa15b429d81c501aa279c1a280fb1312236a4c5c6f50df2273a4c4c0a7038e06ec2af855b0ad615a418d8031005a00ac0f182d52466261e2d08ae891bf0bfc14c48db92ce47dc18b88db067a237c1a1897f12f623744be83492439237e46f898712d6262c4c482df069e46d24b3c00f013a484246dc96511b6258c4b3895d8a36065426689f08eb31c843fe4345802e004c00a80d50636029c0e381bb0ada279c01580db01b200bc0168031154e15842af855b0aaa15ac2b48567035e07140028003000204a40c6806300de01c49098c891d5e3ad4112828907260c5c19e841107322574594922715ce0654162876d02921c643ac87ad0e121e04107821101620d144d482df06e52ca60f28ae987720f42573c1c52456)) (q (packedGroup 6 0x19de30f858a855b235400a8013002e0c8c0ca876b0e462104156835906be245c33b8914855b2cb41408063013e247446a80150026005c3898189122e06142a8852b07c219dc07f843d122a14442f585f505aa1a3c492892b0ca61bec36e418ba3aa0ab407d812b12ba01bc1ca891b01f604ac59788d5093612743448383070a062a344c2c7121e07741938791191e1b4449442c785020922156d1d501f6018c46d812a846305a4018802d01b2071406a80a7002a004c00b82c7055a23ec47080ad036206cc0578943131a1b343548c8b1912321c1188375155508c614182310d120e4c497832f06911aa600a801700c62cb404f844f0d522e7c54946a991c2005400980170d4e1aa40f1895b130219dc4b646cd91c203ec59783010d120dd41be836706b20d7c36646898462483c497430180c60042156c2c702d200b406a80a7002a004c156868906f60df44b38b9f0e1223940c4835906011c2615689670026005406a81690d122e7c1638031005a00ac164836706b20d7c0c486150e1206140388eb516f2136c27383c90ce63acc7608417095e268a5bcc4ed005600b4018816905920054009837d06f6000c000826d03ca3af45bc8419078e0f7c8a88eb28e1300540098615005600b4018816905920d7c1b3837d06f60dd407f82c11d6e09b40f28ebd0e120e7422b8b7909b60f2475984a9083a268a384c4ed002a004c015800500021204270863f0c8a11ac5bc86710fba0f1c76087091d6612ac5d2c7b9074d2e7e1ba8b2d03b60af24b3c68906fa0dec1638169006200b401580fb025613844b38359031214a45cf8451174315442c14b9f8d1200ac1bc8209058e03ec09581690d1200ac009802d00620ab44ae806312ce0d640c4835f00de482c1be837b06ea036400a8017057607145cf854f1742234c90a88f0973f124c29484e1038a160c1e384bf173e2e860578971028a268a5cfd21711a5259e270837d06f60b24228896703121544294858292cf13841ab89868d130ab41638169006200b406a80150026005c015868912ce1a9c5968c8b190e0b245cf828307252e7e015802d006205a4163896705920ab400b86890026005406a86a7165a3ab419682b703123ac40f28b9f01fe14340c28ec300de3abc17f88f9015e260a5cfc615190e322c75b8b5d073a115c5bc84db07923acc2548903015e268a5bcc58307a2153c1dc4b5d89c2127a164c2c9128d1a9e14486a692cf1a24156816901aa029c00a8013002e259c1448b2d03fe3ab24b3c6a7165a322c643839303170cb447281898316003c0c448e588a22d72353c1db066a2d6a344c2ad058e05a4018802d01aa029c0098017005603ec09584e111ca259c1418b9f03120614294806f00e209c40f281e30d4e17c42a88b79056a0aec2c584930a22188c3448ba50726325c6578cb31742328a5d2cc95195a32c46508ba1859a19f44bd46a782560a0c05386a704112ca62a785828d4f0a0c0f282710a52138415a8a8f092614442db858b0c461a9c26085f708ba2ca25cfc28300260cb424e8b9f0726329c2c98cae973f32942c98cac96bf1c0c90d496781f604ac05382c9128e2d7c0c4818500e2259a5bccc8f191a24fa4b3c5510a52138424989670a212d7e07d812b014e0cb44ae806f00e22d7c0ff921896bf0cb42708a8f12ce0c52547c56d0ade0e4a4b3c451087a10ec2cd85b70b16261c31182d492bb03ec00848e580c6236e1ca809e855b0b1c0b4802d01b2071405380150026005c156800f11b6259c1bd837d06b20d7c0c5895d015e2394228855114a60e7430a8a8e94a7154422883e114a5259e46d80170026005406a82c7165e0ab44b3828901fe003c0b4802d01b2071405381e316be322c6438393065e062c593c95d0c2a02bc4728451164d2d7e1448b2f005a03640e280d5014e005400980170056027c22b86a9031614ac4ae80af11ca15441f0843b0a2210f41d685b704120a24120858b0c3e2d7c1c98d090b2634425afcd070b26343a472c8e512be260c33b897092bb234c47b88f90cee23d2354c289065e08543898271062a104c0f285b70b161aa42fb861b8e06186a46dc02b002e004c00a80d5058e2cbc156896701fe003c0b48031005a029c164894708a2236c1bd837d12ba0c045af4b278aa22c9a4aec0a701aa05a41638b2f055a003c07f802b002e004c00a8967005a00c4164894711b60df41bd809f12ba062c2a8852b16eb0f8449f495d81aa0ab400780a702d20b1c59780ff0056005c009801512ce00b401882c9128e236c1ab8b7512ba2de25bac02b0ad2261a46dc4510512005400988db1916321c1c9832f16bf062c5aec5510c2a2c9e5ae893e91b71144144802b013e1c4c0c5852b0aa20f8421d843d0a2216dc1d6858b0c460f2416a89868e270fdc1128015002e0bec1978b5b235e476c8ec87130726102467f4713881233f2164c0b1015e4792156c2c7165e05a401680d9038a0054009801700060ab4164824f06b206240c284ed00c601bc03892131d5e3ad4112820f0f0e1c4c3e98b2707bd0b261be837b165e029c008806300e23224164830111b60622180c3571d62155416683011d812d765748a8f89c2160a156c2c7165e05a401680d9038a0054009801700060ab412782830022018c0378071191632249098c871d5e3ad4112839303c6) (q (packedGroup 6 0xd060e280d50f1a23840f188f7068223fc38689030be6242432c87d911ee240c48486590df21144141833703920e4c3448367120a19cc242893d12010d060f188f705060d0437986fd0dfe1c04381890d121624244838549069e0b7432b85dd236e210439187ab06e60ca490388f08683078c47b8283066e07241c9834106ce0d6448688f90a921c4c4e989090cae251448084d112aa2784482852f1651278637a85150d2e253e2b2894f0db9274e37a868d0c8a1a2c31486431202194c48586cd863e1a4c28f86cc8e270cdc0e4828307260d9c48686f503c623dc481865b0c7619cc49e8713120125562a486f508ae117447e89070a3a17742b291b7129f48ec3f8493d866e072429a8127035a018c1ca83448c771a3431d868b03ca19e23c6c1c501aa0b2447084510e1a240c49e89090df225144808485120a1a241be878d248623c24a2c337039214d409381ad00c60af40ed9250927b1144380868d0c8a1a243218901120a242c37b84848fb31bf433989668e131a9c03192508d1307244a745f388a20724380868d15ce19142ae836f873a14e42c1434b8056005c009801501b60364016803102d2062c11881c5014e0dbc0d881b3015e1a241a584c90af6136c27384e10e121e3c0f1828303921f644ba89b9135e0b6437c863306860b3c4c283170be51f6614181c9028a25ec4b986f905be25143198485072648844bb851d14a625ba3c7c9a303c61e3a1a5c283127a1f64228834b0e1a078c0e4895512ea26e437c8343130a0cc41ac83930dfa19cc4de865712cd25560a2897b128a255437e897f0ce6261e32a89679a2a067c659495583920e4c1b3835912fe25ac32a84f312ee253e2978ba0928b0b7c37c8317067e0dcc4be87ad0c5e1c644a0c7a1055d1f6614181c903c625c416c89410fb226a437c834313060cc41c986ff129e26aa4a0c36706b226b49228982927b257c386870992c605140f189568697114414187010d1a1f641a5868b07a218741b3835f154d1a2605681c9038a029c164893d0d1213242b485710af6136c27384e1129625444a486f905be18cc2429221129a14745ba89448d13114405681b30362071438489510df20b7c386894b028a15544a086890dfe254c4a7c32524491a260e486890b0525062978535129a12144a44689899a0b7c37c85510aba25344aa865509e625043448289052224b44a783210eb70dcc3d587ad0f5e1c8c38c871b10821e2c41291b7046a1cfe301868489e70b7c37c84f28e1b11441d583d08e1302b40d981b10392071405387010d1a0d2c34586291296194c0a288e50aaa253433289550dea12144a486410e12254a1b7c02b002e005406d80d9005a00c40b4818b0462071447a836f049e0a0c92381e311ee1c343ec89088e1b062c0e48169005a03640e28015002e001400180010df20b7c1a1896711f202fc198873f07261c3437f875b1216052c192862f099a0b3a4b3c2df0df207241a188f906620e4c37e86ff0e0624344858907069e195c19285dd06b70d6c37047d983921c043ec839286df071405382c923ca0dbc470c4db09ce1384481890912021be4389c485120a15060b8817500210dbe47a923708a207241a58903130e150448486f906dd1506346868b0c52194c33288e5121a241437a854106a61214480864112161c2619285190d221b3636e86c10d53210442188388a7705bc0b9801086df0dbc929858286df0b7c37c853b0aa21574482890d0caa0d4c1b7868911f213ce18c869709e51a260e4833106ae0e4a1b7c35305be1be4144829111e2241c19085df247d0d2e22881c90aae160c29a853907390c7624e82a981f604b2118c1c902ba4754091839a831705a4018802d005e03640e280150026062c16b82310552246450e89e305e20be40d88a8b0d122ae2154c2d705de0bd417b895b11f6238435489968463062c1c3837705ae05a4016802f01b2071405380150026005c0158231055223bc46a80ad036202bc488891d05960dbc18e8323064e245c489890f05ce085450242cb88a20e2c1c386f50df624ac49285f50c310aa61c58389070e0ddc16b81c5014e13a417882eb05f2057c1a582a9036202bc16580fb15c623940c342cb951a2b0c34489e48553274c50b8a2714320c8c37c81950eda1dbc38c871b0f5a1e8c1b982cb05510d2e0e2834b015a06c453e89e10d122a1a1a5c9d3142e289c50c8a1506461be41a5836e8463062c16b8169005a036400a8013002e0bbc17482f505ee08c4366870904023ab2384c2f505d20bbc1c58389038a03540538b2d0e12085459381888e130e1c1bf820104891b360e285550d9a02b41a588d311ea1a2448446cd91e6236449e89510d5306c4344c3230df20dba156c0b1015e23ca118c18b05ea0bbc597418b82d200c4016802f01b6071400a8013005608c40c58919143a278c8e981b3099213942758ab31572148437c89f8831708c40b4802d005e036406d81c501aa029c00a8013002e00ac8ea88ef015a06c40d980af122224740c582ad19163ab464381df03ba239419a8281031217ce1ac8392855b00ac8ea88ef123a1144031809f055a244c2f9837b06fa0d641af8189122a154429581450b06136c49045f3965a0cd41408063013e005400b871316b62a3c0c48185235e14ac1f080ff04e20b0428885f30be2) (packedGroup 6 0xdbe17f834b81f245da1a4c46d068b00343f088090e1d0d0e0c08010868312ac6ef43178b360ee217cc2ff1acd0b5e10987830fbd0b3e4168724859719c46ef42c981fe0042118c0ff031701a4008416989e211aa0aec6fd0aba160a06dc6f9099a14f42b240d98ada1bf44f3402f806200b401780d901b607140538015002e00ac0b4818b0392057416b838b04620b244778919015a06c40d980af1222247416582cf123e0d1426485690ae2136c2738921124e0514242891512460b9c4898633244214745ba891a859f11441c581c90a6a13842c186890aba155c491892b1242051448a82ed05ce249c489865509e614ec48b42c98462071405382ef05d20bdc17c82c9036206cc05782cf132e1be429d8a02859f0bdc17482ef07160b5c1a4834b06820c5c321897512c626e42688633059e0c8449a8343063208544c24343870e0dfc100924104850d0617b82e905de0e1c1bf82d712be25c44d489a10df213443198343059e260c190834112650d2e0e484a1028a190c4b8895712f6134431992210df2144c28e863b12de15445ba434985ee0ba417784e106920d2c386897512c626e437c83430a7626121a5c2f705d20bbc4af897113521be41a1853b13050d26270853505ee0ba4177838b039205144b8895712f61144344858312ee15744bf865509e614ec4b542c985ee0ba417781c511ea0b2447b4341842a08041218091066305bc00842f985d208c41568555128e0be405681451286252c18bc4db0e190be611882e90aaa0bdc17781c511ea0b2648486f9068614ec50d423187160e1c1bf82d70392071417882f505d60be41188317036602bc1988a8b152a2ae40a286f9156a0d0c26f8aa302be048c55984d10c660b3c19082c914ed0cc617c82eb05ea0bc41c582d7039213a40af812306621144344834906822a445658ac5158e1be426886330a2a1c4a1a4c145153a2a2454c8a9f0a2a1344319922086630e1c1bf82d715862a3454b8abf0df213443198343059e2a9419082c914f10c5e17c82eb05ea0bc41c3837f05ae072450e8a171432289c27486f902be0d0c0918a1b1442134431982cf0642284c164c215033e077c1214231846228740568a80846308c40e481c509d2057c09182c9015a29fc0a2834115090b262288689144e288451283410df212145114231846202b40578a82846328540588a1e82bb062c0b48031005a00bc06c80db038a035405380150026005c015823102ba23bc48c80ad036206cc0578911123a0b2418b86f30dfe1c048f6892706621c2448f43318e06249409383951236172c684431786620c5c48f834509b62484242854112450c5e19b8451039214d427081270b0606b42ab80631242051448a835f07260a0492842c992260b2437986ff0e0247b491a89268593244c48c845103920cc418b891f068a13242b484db09ce24844938145090a0b7c3198915124648841af851f0a3a24a4164891a868b247c22886890682248c2428920862f24642708316868311440e4855706dd0cc622886f50df624ac49285f5050e186218bc913123211440e485350b0615742ab892b12421bd40a2891506be0c5c1c98281050e243c49283210662249c16f8655099a1d6a198c53503920cc41ca81ad067f018c0504331893a1a3218bc919062e0cec19f890f23da1e441ca891a82bb07240e280a702ba474c8ea8121024613242b485790af613ac26f8a1d15162acc55c8ab5015a02bc31986f905be05142428a811562488454a8ab70a3e14741af8abb155e0b2619f83e10726097c21e4231831607240b48031005a036406d81c5002a005c0158231059223ec05681b1036602bc4a1898d05060cc419b834507260d041b3835906be13244cd898112da05144c884d909ba263c4cb865713c215044c943458de61bfc3808999132e0d140938709131d0d1638189950dfe26641be86a7125e17346844341866e0a0c0e4839306be25b40a289910aae0e6c0e485350b06113c1cc4331850607244ad8a9306620e4c37986ff0e02266491a899686630cc419f89990dee0d22164c02b002e004c00a80db01b200b40188169031608c40e481c501aa029c1a58337068206c40d980af059213242bd84db09ce138429782830f1e0e4c1b3835906be19cc32185f312ea26f44c2923113c226d452983448be70d9c1af86731316051431d897f12f6294c32a834582ea0d12297c0ad038a252c4a889490df212142a0894c859302bc0d981b1038a0354164852f0de61bfc38085f30d9a1c344d489ab13421c26268878c8d9b078c38086fd0ce61b344ba89bd2462259a366c7010dfa05144bf898712f5190e4b98145135d17ce1be81270e12322a297c283066e07241c9836706b20d7c2f9898b0c861c344d6898312e226a432b82dd128a268426889e1134a14bc2a7858308ae11744ce89a70a3a15943f887f30fea1c8c38c871b10821f5c41291b70e7e1002321c33703920a0c1c9836706b20d7c2f9898b0f1e114434489450c7625d44dc89bd130a26bc4da84d12462278231dc14512e612144bb45f38d1a191431d868b0c52190c3868653135626b44c189a10dee1b32164c1b3015a071406a82c90e1a252c4a28949099617cc37986ff0e02254c4a8878d8c5a147c389c5652492121a2f9c4510d12253424286f70df2254c4a886430d19)))) (q (q (packedGroup 6 0x18a4317862d16c22fb41618101024e0494504899f0382149c195819d09ae0b940ad86118eda20f43b145558e3a204a297c4d70f1914761c78385049a01941224401832208942e6807f014a329a13cc68704670f1441488150f8907f61dd839a82471c0c38086ff0dfa1bcc5ce8b97173608cc5bd844909aa16b40fe8ae104f2173430888110e361f0c1e2840100ea1bf4091897f04662dec2bf8391071e00ac01b80eb1161100637e8703172e08cc5bd84490e022e6c2d686ff173a07f457085cd0de609e4308880f0e321e2c3b6852f1bb618bc5aa8329024625fc0e1851d07160e1411a81cf0586049c47089fc83fb1bf43818b970e022e6c1198b7b0b5a1bfc5ce87d90dfa048c4bf81c30e062e5c20081fd00ea026c04c89fd116209fc3c887450e321db447041fd88021bf43808b9b0dfe2e742aa862f16aa048c4bf82e50e062e5c1198b7b0b5a1354224838f070a09340e781db078a2a843e4827d03fa1c843bf45558dfa1c045cd812312fe0b942978703172e08cc5bd85ad09aa112437f8b9d0de6376c34385cb10522e0438e87c5078a100637e812312fe08cc5bd802b006e1c9445841238a3a1bf43818b970e022e6c1198b7b0b5a135437f8b9d0de60e3c1c284010c3218ec080812502462d544fe832505be1a1c2aa8823049a1c640e789408c33147437e870117361bfc5ce862f16aa049431d44018dfa1c0c5cb8701173608cc5bd85ad0dfe10045ce455580ea1bf43818b970e022e6c1198b7b0b5a135437f8b9d0de61e342aa85cb116202645c0452f8dfa1c0c5cb86ff173a1c045cd823316f616b46e485cb1702173457086290a3a13542bd83910716127429780750132026c45889fd0aaa0b9430c452f8dfa1c0c5cb8701173608cc5bd85ad1a0a1bfc5ce8dc90b9a2b842bd857507220e3c1c58385049a06b44fe852f0c3305844bf452f839e1bf43818b970e022e6c1198b7b0b5a135437982e502061a1c5aa882903b61c74550877d04fa00ec0fe451d84660e6a200cae10b9a3722119c52f073a08cc015857f0af60f4437e8703172e1bfc5ce852f1702172c62684470a4608cc015870117361bcc1c7838b06fa37242d78aa10412168c0f9851d00ea018c200878f0fae1c643a287f3101e159438488b1014209fc06f823d0c311c2637e857f07220e3c07480c701861c2228ec6fd0a5e2e04119802b0afe0e441c780eb0a3a22c2297c3950dfa1c0c5cb8701173614bc55085af05c608cc01586ff173a1bcc2bd839107162e2431684d10a3e1a1c41187190fd220b42e68ae10e4a22c401a897f02ca0404243482d8dfa1c045cd8703172e14bc55087e18b5e3722297c23300561bf438086ff0af60e441c7838b0a5e1f846ed8209072a194415d8d0902ca054c4bf47e18dfa1c045cd86ff173a18b41ca8b888f1f08cc01586fd0e022e6c2bd83910716135c4bf8165023200422aac6ff0dfa2e741958527038a1c045cd86f30d0e2424411452f8dfe1bf45ce839517121c045cd862d0e062e5c119802b0b9a2b842bf857b071e0e2c1c283d10412076c2d181f30ca2373c3018de304ca092404a809b0a5e0042119c6fd0e022e6c3818b970dfe2e741c7838b0fc216bc550823318e608242e685cb15c22e040ed839516aa19443178c7a84671bf43818b970e022e6c3f085af15421bfc5ce882d0092011c4bf88b1038611341198b810a46172c28e807501c61d1438c87d70801147637e8703172e1bfc5ce85cb071e0e146538081010627f457085410a3908ce37e8703172e1c045cd87e10b5e2a8402388b1009225fc420882d0afe15d41198411072a1e3c2aa8ae100fe27f42a0891180e200422aac6fd0e062e5c3808b9b0b5e2a8437f838f070a09342aa88ef83b619423c7c6ff0dfa2e743808b9b171218b43818b97071e0e146538caf0b9a194457086bf83b60932119c6fd0e062e5c22687011736135c0e186ff173a1bcc03a80e30e8a1d1c38c871b0eda1e2c41d876502b6040447089fd0136024c570801101fe05bc2e6832904661e3c6b38b7305fe1afa470c6ff0dfa2e74293832b03351f8647787e111c1242638c876d033523be37e8701173615ec1c582e51082474c4bf48e198de1bf43808b9b1712134437f8b9d0c5a1bcc34388290e3a1df4412871b0e8e1c0c5cb8dc90b962e042e68ae1071e0e144168791049a073c6e781fd0ca2076c550479180ea026445881c50f21210617182e5154201244bf482d84fa09fc550804711611f8637e8703172e1bfc5ce83950fb32e042e58dc88f231134071478f8dfa1c045cd86ff173a15ec2ba86290c5a127c5c4478d8656149c34386c50eb7208c39fc83d10751c962bf8391071e026407546438c42124432446198c1a029c2ed82708aab1bfc37e8b9d0e022e6c5c4862d0e062e5c2d68b7b0b5e2a8402486190aaa482c09686428e27026c2a0470d9a2a19f46824709970e152c52746cd8a4e0672353cdeb1aa20bfc6b64689a366208a2ffcd49194e089c69545fd8bfe16142fe46438dfa0e142ba8391035a27f4688838b0c7625fc08182c116a918ee2bd83910716058230cc5550a2517ce03580108aab1bf42a0852f8a5e27f22a0c57507220e1407d81ac8a5f1bf42bd839107160e1407d82c102c234445aa810312fd1476124851380de0042279c05d07b513ae6c984151bcd) (packedGroup 6 0x70c03a811f024e004450782fd011e149c0ce8395119a1db45f18277107a1d12494c38b06fa24a24a0c935057624f637e87030d1229c448f89cb0e021bfc1c5837d046a192430e892985aa24a249ac6fd0e061a24538891f13960e2c1c282bd0582076c3148b0b0f5f1ebc49449338e021bf45d146438e021bfc32147af8dfe1bf43818c4106521a245388701187e247c4e582e509ae070c379838b06fa078c5a5835104e60dcc3d7871b104a1a0c32982d4925f15fc1c8838f018e03a2344c38b06fa24ac16a806300221bf4381806312ba194c3808c3f123e272c17284d7038601d437f8c410de6059c07f8a0f0556149c195862903361a24341492b80c61bf4381891f13961c0449585a10ce21874312895d05571bfc37e870318821c0461f857b0aea0e2c1c282c1093e0aaa495c12300c6004437e8703123e272c2bd856d01fe130409e8c2c925304dc091492787160e1415f42ab983e0aac5b640d98e061bf42bf80d90bf9148e29185648ecb070c0ad80e30eca209c3a34925983e049c5b649218dfe1bf43818c410e0230fc316862f183e04945b6491f80c600441c8838b0af603ec0b047458e061bf422581c10e8a15ec1c580e3005600dc8e989ca923b07042a189f10335246e172868302b620ac3fd87688c3301b400845b18b62186248cc7030dfa167413785f8922f047c00849159b02366420a8dcc92270cac0ce49098e061bf42238441182923861c7838b240d22c62b280df105a1fda420c0fb025520b638e874890331b1441f871f0ee60662408c8430ee9203e2bd856d01fa12fa3f4c48107391eb632f87970f4b20bc40c47a18406077a3c8c0f90e021bfc37e861d0cde19c432584a1058a0a6c3c7c46922ea0a523c5cd6707160df416a8ddf0e430b3409147098e021bf42cf86708a3b0e3c1c2824d0a3a027a28ccd851b6a129c6ef43258e061bfc37e83250a3231021b7c4f106dd1b362c486488c7703ac4664619807231ba2d9c9cf0cb226f228cc5cf161d0c9638186fd064900ee38187010dfa30fc4e58acf17c616cc01d8c6e88030c540c243258b96175c585431f893a0e72182c38b06fa0b52155c62f22e108d61c5838524320af20b5c2ab02d608d428e8010855703ec38086fd17fe1c0c5fd82ab157a16bc6b2816b1a4e0e2c1c28d05057a0c12155c16b0e021bf45ff870317f608d41c7838b04120aac5e785ad1a4e0e1428e801101f6341415e8d65060b0a7c5b042ab870a0e3c0b5824d0a3a1bf4008807500561864122820b0e022ffc37f8c010e062fec379838b06fa011c02488c1013e267c0e2827f089a038c26b82e50e861d1c391871b0f4a1d94412815b0d060404329853b02e20af416a8bab17ee2d84091831f05261a54182423582d61bf43808bff0dfe30043818bfb071e0e2c57b85cd1b9216b42d78bcf157a082402388c10802282419f85ff0a82144a0b5c7010dfa2ffc3818bfb02d62af42d7863a82db0e3c1c5838506fa09c40308011023e0b020b5c3990e1201d40e786fd0dfe30043818bfb02da00ac02388c1038a09fc22680e30e8a1c643c5816b16c2076c57b85cd065208d20b5c6fd02da01244cf804711821c045ff86ff180218bc0b5416d8e121bf43808bff0dfe30043818bfb0af60e441c5816d0c5e18b45b08bed03b62bdc2e68c7305fa049c15542fd8afe0e441c780a501460184074416d8e1201d40e787010dfa2ffc37f8c010afe15ec1c8838f071605b446080e900c20bf450480a30a4e0cac0ed8b6105be0c9408081030e410c960e0920485fb0e4438486fd0dfe30043818bfb0af60e2c04b8af70b9a376c63981e105760aae0b28d0902a6267a0b6c70901aa05b40ed833e82db1bf40e2870900ea073c3808bff0dfe30042bd839107162d8419282df02d6267c0b28101055e1e8c38d876f033e1b34504416b8e021bf45ff82df0dfe3004192870317f609fc0e28709039e1bcc1c5837d09ae1e3c0818a0900c61e4438c87a110760aac0b583730f5e1c6c41286830ca614ec5d5829305aa048a0b5c6fd0dfe300437987ad14ba05ac0b68bab17ee0bf428c86c08f5b1bf41a3853b17551e4638086fd17fe0b7c37f8c01064a1c0c5fd827f038a1bcc3d683730a7600445d58167068e29723c7c7010dfa2ffc16f86ff18020c943818bfb089a09fc0e2870900ea073c379856d07220df415787a10e321d143d680df06e6029c0d881bb14b91c260e787010dfa2ffc37f8c010e062fec2bf857b0aea0e441c7838b070a1c242d685af179e2af43c688c10f1e07143c8824903b62d8419287e9035a282440783d102ca168c4cf87d9020634343018d08901f0b7c0158049133e135c081815b055e48bc3b147e98e021bf45ff82df0dfe3004192870317f616bc55e85ad179e040415787a10e321d8c3f4802b0092267c26b815a8fd315fc2bd83d1073a168c24e8ddb0c06378c3ecc5bb22751e463c786fd0e022ffc3818bfb0e1216b45e785af157a1e3446086ff180215d41c8838515ee17346538ddb00fe28248d581ac8f1f1bf43808bff0e062fec38485ad179e16bc55e878d11821bfc600857507220e14317862d16c22fb40ed8af70802282409381ac8f1b15fc1c8838f008e03aa3bfc3130d611c860b2899e8e131bf43818bfb0c771bfc60085c51b91186638086fd17fe1bfc600838b070a)) (q (packedGroup 6 0xec37e86f30e3a149c195852f020a1b142d785ad107620fc38c871f10461dcc341819b0cb22c0460e8acd17b601fc043878d072a230210bc03b0e021bfc37e86f3127623b44e789d1137a085c194852705ba173426682af0d8906761c78385033a0922391c61d0f221204324419d833225740ce471d8a4e0cac40c471b8ff61dca297c2e50a5d16ce30e858a842f1c0437e85b2833b06640ce87010dfe168c38d816b002203fc38e861d0c96162c0ed821703dd1c7601d86ff0dfa15ec2b6839107160df4260878b02c20b542e58123186604f44e8471b8b461c0437f857f0af615d42b6838b06fa104432185c10b16187426082d5076e07c41ca88ee8e1b0e2c0b0804c8a7f05ac192853e8e130f2c02746bf80761c0437e8bcd0b5e2ab2308c61d0e1106761c78385049906662bf857507220e3c1c281fb00e201a403780e7033206b40ce816b0a7f1bf41c78385194e092427ac19f10f6021c44d419f8102020c4f7419d8aea01c42bf8410833315fc2ba8411063d00ee1c2803b0aea0e4437e87030332283c0d6819d033e0c7a0cec03b0dfa1c0c0cc8a0f033a150400881fb1bb5067e2a0857f122210420cec385007615d41c886fd0e06066450781ad0dfe31043808c3f0c5a18bc492419980761bfc37e870318821c0461f857f07220e3c1c5838506fa06640759209119a272c0ce816b0102315c0a9803519162b3c18f8caf0c5e2db40cf82ab864a329a0cfc38f070a1afa0cec57f00760aac2ba841083330aac01d857f0aea14fc0e086ff0dfa1c0c6208527065600ac27a8c1f033e066c0cc89cb0e0230fc26b82e5033a040c5b6803b0afe0e441c783850102021c4668b0b01ce092412681db04c607bc34481ea8a7f10440b5419f8dfe1bf43818c410a4e0cac01584f5183e06644e58701187e135c172819d0202067c314810316da0e2c1c282c0833f1dcc38f883f0eda1c6441186fd0e0600ac27a8c1f0332272c37f8c410a4e0cac3808c3f09ae0b9437986870b1a1b120cec1c10a7d066615586ff0dfa1c0c620832b0a4e070401d8701187e1bcc2bf857b0aea0e441c7838b070a0584490812502022db40cc876f0ee61c6c38f87a3107e067436281cf049a067a27ac6fd0e021c0c61f84d10dfe3104316832b0a4e07042bd8391071618444e58161020213d231dc0fb1221184626881c105ca041429fc15b0c220662155c53f0e061bf41558c3900e2004428587030dfa15ec2b6839107160df407d817902c229c44e581370272048c61682d50d1212fc335858b07960f941cc453f8e061bf41558c3900e200ec2bf8391071e0e2c1c2837d01d6482446689cb122205e453881370272048c61682d50d1219ac2c585c107d60f941248c15019e05ac192853d815e336a27ac1990ede1c6c3f58486875f15ec2b684c1097e167c1da42ab80e21bf4381857b0ada0e441be82ab0a7e150c29e8c1514e230b40dd842b059212fa155c6ff0dfa1c0c62082ab17921a5427a42ab89da0aac038838506fa0c542e091c3075e257401d87030dfa15ec1c8838b02c2322c31d89ca875f1c0c37e857b0ada0e441c58385020205844e58103020a2db460f82c10c7e162c2488689024604f461683af097d1a261c5837d0b420b5227ac3d30dfe1bf43818c410656149c0e08701187e1bcc1c5838509ea1fb4391876b1072066436081010c5218bc1608b6c855713b41e986ff0dfa1c0c620832b0a4e07042bd856d07220e2c1be868f0b7a13d435787ed0c46189c39182d509821dac0918c2d033204f408082aa8c771bf43808703187e0b9426b86ff18820cac29381c100761bcc2bf8391071e06643b687190ec61fcc0ad85650056037431d45238656149c36082af8eb61a0a155c161139509ee039801083f715fc2ba838f070a01bc0388249033f1044192816a833b18bc16f82ae80771bfc37e870318821c0461f803b16da18bc3448a71123e272c17284d700ea1bcc1c5837d027204dc616812305aa194c335868310461c643b6819d141e018c0cf801101fe192c155419d8386149c081891282db1c34688403b8dfa1c0c0ce868914e2247c4e5838b070a00ec16082bf03ba05b4494403b8e061bf40ce857f007615ec0fd83d10b4607c43448a710e0230fc48f89cb05ca135c0e186ff18821bcc1c5837d0c520b54329861d0cde1a0c32483ab104a0e5460a871b02d6152c22087f50a4507ee0ce891f0056012c0fd80e5127a190c0ce86fd0e060e2c1be81dd047a025c8d28a0f02d60e7431f827b0b420b54495427b8dfe1bf43818c410656149c3448a710e0230fc48f89cb09ae01d437985750ada0e3c1be81ef0b1609c42dc85b70be21444484891d187107ee37e8703033a2b3c3448a710e0230fc48f89cb05ca135c0e1838b070a0b0415f8101039e056c494876702da1c74585877d04ea07ea01dc91f00a200ea0b6c7030dfa16840f8865302022b3c3448a710e0230fc48f89cb09ae070c37f8c410de608f409c8c2d0cd6162c0b68c1f0c5a246c01a88cd01320e720b6c7030dfa07bc0808acf0e0230fc48f89cb05ca135c03a811f02da00442f8808d012a3054466816b088200d413d8764833b1bf4381838b128247fc5858385057e080c49a868914e2247c4e586ff18821c0461f819d183e18b43d7419d8dfe1bf43818c4116160ca4080891f1396) (q (packedGroup 6 0x29d4121801085870e442b6837d037508ce37f86fd04662f9c2bf838f0722047407488d10586011437f86fd072215ec2ba856d071605944e880ff02e200dc24f84bf187631ac611846318650b0e01d86ff0dfa1c046218be70b5a0ffa121c6fd0dfe15fc1c78391023a03a4468803b0ada019c048809308762c3c6008c190b9e14f2119c11d0af615fc1e84217808a1bfc37e83910af615d41c58385020205944e88063002203fc5ae82c10327308c0858b6e823b1bfc37e8701188600ec1c8857b0ada0df401582170b5a16bc5f38ad30b62012402389d111a2070c17284d7089a047407187650e961d343fd87b50f621ff40dd8a75027230cc25f82e30dfe1bf42b6837d072206ec53a81010de615d41c28c85035a06c40d98a1106e6064c2b2411d8dfa1bfc01d87011886085c2d78ad3040604720fdc0750076113437f86fd0e02310c4e884d705ca070c02286f302b61da43fd88170c1a07ec50882db01022c3c60081db072a2dbc1218c230c6634420fdc54103f6004208ec07500761bf437f87011886085c2d68be70b5e2b4c02388d1009227440228233058604744938243825a1504098411d80ea1bfc37e838f070a0e54600808101062844587811d0a26090a161c0450dfe1bf41c583851a220b0c6778b6f054233da119c0450dfe1bf41c8857507160e1408081ad058628440818b6e842f08cc2d8803b0dfe1bf437983910afe15b41c78cd71b02147410b860f089a110c22388d11832300492680e6842f1bfc37e8813102a085c25289d08c23341416182a716dd085e4148d810dfe1bf43808c430de615ec2b682e509ae085a2d8c03b0dfe1bf413e827f15a6011c468451d8dfe1bf42bf856d0bb6107421f8c1884671bfc37e8be700560e442b6837d037629d4252823313a112961c8857b071605841ffc6ff0dfa15b42bf8cd71b0203ec008807107fd085e10b868484671bfc37e87011886135401d85ad08921bcc2bd856d05ca04e461984c50ca608cc34242178ca612bc10b43ff9b3210ec20b8c18864b1bfc37e8c1900762d442f086ff0dfa30643818b510bfa02c466f427984fe113406f4217898a30ca0b3c61d0cdd011619286ff0dfa1c04621803b072215ec1c5827902ca27440228be70b5a1292022c6ff0dfa1c04621839107160c942bd827902ca274426b82e5070a15d402281ad00ea018c314803b0de615fc1e886430022059c0b88a751876085c329861d0b3e1a0c324866f10460e541d5883d180230643eb84470a2e0ffa13cc385064a15d41c88045035a018c31486ff0dfa1c04621803b0de615ec2b6838b0056004407f816714ea05844e882e504f22f9c09c83cb0c2112b66c082fd895236c2171c0630591011637e86ff064a18a43808c4300761bcc1c8857b071601145f382e3005609e4172816113a10b8e01d86ff0dfa1c0462185ad1a0a0e442bd838b02ca31bc0a989d0808b1bf437f851d16de28441928701188600ec1c8857f0af60e2c022816507a227440cc82e305fa238456985af094b34140a98c6e85c7190c19287010dfe1bf42ba856d072a10246118649020a187c6818d1919fe14442788c3a808b1bfc37e87011886011417182e515a601244e84045879600ac32183250c521bfc37e8701188600ec379857b0ada01144e884d7094a16bc569804711a209fc22686810d06194c25e8c33095a30041ca8c23020a340c2d88cfa895b0704292808101c61d343da87fd095a1592340c03b089a09fc37f86fd0e02310c26b81c1104a20ac41387fb0e8e1da4071815b0102041460083951845129637f86fd0e02310c02289d109ae0f2c32181c1064a18a401d86f30af615b46828db10d0e04144128c23104e0e543fa8c01088e14942528611897e30ca022c3cb0056190c0e086290dfe1bf43808c4300761bcc022804911a22b4c13f844d0b5e36c46c085b11ba61a0430e88250c92209c1ca87471802020407145b18dfe1bf42bd856d0ca6129c25e8c328a3b1bfc37e8a11064a18a43808c4300761bcc1c8857b07160a6c16f85b113a2059401582790a3a2f9a13cc4490b5a135413c451d864a0e441c5857b02ca1bfc38086510dfa28441ca80450092300446881df01021474052819e8b631c0437f83250dfa310c01d81030b4a3412242cdb1095230ca192c325063e040437f86fd00761c04379857b0aea15b4321849d1846192430f861d07ce12f461d8c3308c614646248db10c1612121f3c51107ce2572297c1bb14e90ebe037895c86d7045c0084195838a02bc2a580df0e861d2442188150eea1dc40da836b03290ca656985b117cd0c960ce8198855708a469342178dfe1bf42bd856d07160df426082d518660514091419d80c625720ccc19912ba06720cfc2ab02d506762ba857f033a190c0cf821702460e2c1be82d50c3a1a242c587010dfa19bc37f8649072a0ebc1f1841085b700ec37f86fd0b9a01fc508419f87220e2c2bd8161070a15d40d686fd0afe0e3c0b583251a12329c0cf82af01d631cc0a98864855f0f2c1cc42178c860b143088391071615ec0b083850aea06b40ce862900761bf42b684c1042e0b6c19485cd055e04f450643298dfa04f458042af858a18442bd856d098218a40ce83850aea0e440d6838b02c2085c16d87010dfa0abc09e8c3085b71bfc37e813d18650abe26b82db0386) (packedGroup 6 0x2ebc5da86911765110e2d28dc8878b017c8ae4045889201120becdd902f716346e6404580de110c02283c500e2368426882551b5a029c306838f072215fc03180e706fa09c437e817d0b4236a436a8b3d115214f4057817b147114f637e8037168a1a54592417d80e236b4053838f072215fc03180e70e061bfc2ba856d030614440be86431b4a183c29e8b3b0d262c72307c7010dfa00dc3158b4e8a7b177445380af146d11ce56c85dd15ad0f1626880a700e20f12022c4d1014e01bc22186ff0dfa0e3c1be83d30c1e0f1413880630892011429e86330d0616c412a8473167a2cec3488b348d071bf43418afe808b1344053838f072215fc03180e708920df403783d3078a09c430784430dfe05d40c1853d008a18cc34185b108e61a1412a8b1c8d0b08343498b3a8d0715fc1e9857508221c0c5768afb15ae177c2a0463387a6134405383c50c651a068c08de28c67106420b85a31b1118462bf856d0b3a168c21c460f87a601a4306c57f0ada0f1421e44d180d213440388cce89a301a426845b1995608b46ec454199560ff46ec453f996e0ff46f044d18a7a018c1e984d08a7b018c037838f070a0922297d1ad042114762f185e10075135645088bb01722212268c57f0aea10442b68c85199e336c2ce85a307fa10f466f8ccb082a0ffa252c58d1b391216242888b01722292242c0af016228d2239ccb70afe15d42088de107fa0ffa221c4431a9111262c385850dfe1bf435881830d5d111e5fa8bf30b9a2bc2221c58d1a850ffe0b587030dfe2fa42ee8aed0b9a2faa1e2c5850afe15b41b8859b08750f0e0cb88b886e31c0c37e859d0bed0ca614580e6864b179c1ed915b10150a9e2a986f0854b2c6c8b28b40848706d43ba88430e861dac06f8371033507ee22b852b0b0506b637d860e833f117c0734195839206b20c9c215058d05b6145824882c70cac361415b8ace15ac208411d89b6155c228858282330e0c2bb83910d4a1b3a071c09b06760b1a070c2a1054e3eb206dc06707dd01162bf8575071e0e1412484110a7d00de01b80a7008a1bfc37e8701188600ec2bf857b07160e1408e80db1846134407185ad0b5e2f9c56983d1008e012401585b111a227440e2844d01c20b943a488150ece056c080810b05822dba071c119023a038a06dc119023a036c071c0111b021bfc37e80e31a0a03f4407848481c701146e786ff0dfa0e2c1c2810101c5036e08c811d006e029c02286ff0dfa1c04621803b0afe15ec2ba85ad0b5e2f9c56983d1072a011c01585b10092300400888d113a2111c0e282e509ae03843a687490f6a20543fe876702b6040424f847108e630cc61d851701b504861318222823b00dc0c580450dfe1bf41c8857b0aea0e2c1c2800f12ba03fc0b0816d0582127c0c989d0823301a401b40e3858235941518b6e811f167c0cf4037806e023c65f80450b2e338a047c08f0dfe1bf43808c430076038c2d78ad3006e0e3c1c581950411038e0228dcf006e165c693408f806e04741cf86ff0dfa1c04621803b17ce11242d684d5011e0f0c3e288150ece312c071810102322744172815a82331bf437f811916de00dc01d870118862f9c2d6808f01c6312c22484d5023a0e7c1e187c3104e1fd437983910ada0df409281210376308c5088a75036614842b24119811e00ec37f86fd0e02310c5f385ad006e038c0808c4b008a373c693844909aa04741cf83c30f8a20543b387c70ff61ec437983910afe15b41c7837d05be18cc152815b1846274408c80110376018c53a81b101ce0dcc13f88d081c701146e78d270dfe1bf41c583850c21023e37f86fd17ce00dc1c8857f071e0e2c01580e911a200e41048ad2806f038c37e86ff0afe0e3c1c8808f01d2234408e857b0ada0e2c1be81630376274453a8037006a2f9c56981fb07560c9409b81e3173907ee37f86fd027230ca071c08f0dfe1bf43808c43072215ec1c5816313a2135c172803b0dfa1bfc2bf838f0722023c07488d1089a09fc07181010e02310c0a88765048616b42d78be715a607ec3018c72848731bc047c195011e080c027408f81c60e442bf838f01ce0e6c1cc808f0132245c0f040e3823a011437f86fd072215fc1c7838b070a038c46880e901ce0f2c1cc8099042f0b040f040e3823a038c1e5839101c603542bd870c832b0f2c08e40e3823a0654071816d808a344437f86fd0e02310c2bd857507160e140b6859f05822dbc3198c23093e067e312914e81c71bfc37e807501c6085c5f340e38dfa1bfc1c8838b0af605944e887011886038c01d41958dfa1bfc1c8838b0af605944e881cf007615d41c281ad04662844082810318462dbc0ca807f01022c3c60081db072a0ca20cac6ff0dfa1c04621803b07160df462b80e3006a2f9c5698395241e067a08ec57f023a15ec1e881950dfa1bfc2bf838f0722047407488d10e02310c01d8be70b5a335c63780d7194508ce6458c5d01ae32ea0cac6ff0dfa0e442b6837d0a5e08cc2bf838f0722047407482db0486040437f86fd0466284403a803b0afe0e3c1c8811d01d22344226827f0ada10ec0ca8c1885b71024033809e84871bfc37e80750afe0e3c1c8811d01d223443808c43007615ec1c5816513a2038c1e88be681c7135c226827f038a16b401b80e3078a1d343da87c884671bfc37e82330586))))) (q (q (q (packedGroup 6 0x292405788ae82471c0437e876322c2048a3b1c6550cb62e12385c70b0019011602280ff0ec51dce20483f08ed3190c6e746bf8b1a361232cc67d0cb913ae28583f487cf0ea432e87bd0723202440e42a5901220ca022c5a3008907966f284ab1b7101162d0876d071e16741be84eb014e0794138857b0ada168425e857f087e01142c385850dfe1bf43b4868907ea13b43b986b10722079c1f3851d083a0a946c743e78e021bf46f28db91a9a379c6b482ff06962efc32b8bba872315b42ba85850afe13ac053859d087e01142bd85a1097a0e3c1be81e504e21da434483f50dfa161c37f87730d620fc41c887010d7e196428e83951bca0f9c32487748ee713ac2ce856d0afe029c21f857b0b4212f41c7837d03ca09c43b4883f0d111da62d0859d0e061c0437e8c051816301c3a28de51b9a195c2d78b8303ce2b020f2c5870b0a1bfc37e877f03c90e466c0841d1b9907962d0876d008a16143b9822303ca07a4110857b0ada168425e859d0aea209428880450b0a15b42bf84eb014e10fc1f8876909d6029c8d28045072215fc2bd838b07a2012c4ae8160904b15b42bf84eb014e10fc02287010dfa470c35286891bde1e8e3d18c0a8ee716843b6857b0ada168425e857f09d6029c2ce843f008a16143b981e9042a2094344834307e91da63b486590e41209638086fd1816301c5c1883b0cae377a3b9c2fb0af615b42d084bd0afe13ac053859d087e01142c2821f0ee61a241f883f5234a05fc41280b1017222223b9c7010dfe1bf46058c0718121d146f28d691b72379c32b8772905320a46aa483f8b0e161437f86fd070a0df418a883d8a1e1aba411cd93104637ba41dc7030dfe301460485cd15f120e66c08dd3094e36c2412c0a70e061c0437e83910afe0e3c5998b3f16862d0451985dd015e373445186bf0b5a03a40238b2a8d1320943448d8890571c0c37f8b370b9a2cea414cd3f094e34e2413d1430f01209620c841d1af1208e2538dc48e3336242538db88d13105c6d044eb8b0e161437f86fd09d61dfc02287190d12004238cc5a10b3a1c62344c5a30b3a13ac02285850afe15b41c7838504c6087c111818102ee1a2406980cd03d610e41f980990e4a080c12648198aea15b440bc0ff0a21205638186ff007630dc3498bc090271c0c37f803b0d22304a407c3f70731201e3fe87ba8e9746746e446598e0219643a548058dfe1bf46048c0b0d22300a352c6ff0dfa1a943428bbf0d222ef23fec81b100d1fd68b483de8fdb1b543f5c0370faf171401d46598b4a16a432c46a58dfe1bf43528bb68f93164c6de47c78b4a2f0a3e2d1990f3d1dce348834a8edb1db43b98d8e8edb12bc3b647c3982e2ce42ef8c108e8b1c0c37e874516651ebe11382108f472e0c32b8c068efb1c0c3808c290cae2e323bac57b0aea127c3808dcd1b1236e46868de3095e120c33e8c1a8ee712ac6be474b8e061d2a275c6fd0b0e161437f84eb0d5e1ac402283428edf12a401487648c6712ac1a544eb8b3a13ac2d08d4d0c66355a3b6c4a91b811da62b6857b098a1c0c6f38d931baa37bc25787690e972b248c58bd68d8b1a748d8846c8d7f1c0c380876c8d0f1c0437e857b0ada12fc33944eb8b460df41c585a105aa13ac2ce838506fa0c543b985a10af615b43a5877d0d8a12f4390876f03ca1e8c36a86bf0eea0bfc3438d5a8f4715ec2b684bd0e061c046c78d711b820bfc2548bbb155216bc5dc476f8af615b425e82a50ede363c6e084a9163d1df6275859d070a0df418a87730e961684381857b0ada1b1425e87210efa1b542ef8d8f1ae2370417f84a917711df62d0803b0c061e2a390c7211ba51d2e2d0874a8ee716841c5837d1bce35d416a85a11baa1da43b947758e021bf401d8c310b5e2b323b9cdef1b261c0c2bd856d098a12bc1668b8c8edf1c0c37f82ff0ee61a4c3b78b488ee700ec3b7c6031acd1b1628586c48e9737942bd856d098a1d2a3b6cb41150a16bc59f47698c0637823b3c51d0e061bf45d885df17691d961d48749801a1ee441787068e8f20bc5d246598b4e2ae2275c4eb1aae16746a685a10c67350c6aa86d50076180c6a44611872a1922275c59d09d636b46d085a30b4218446cc8da90daa19643a181e50c651d0e6d48d790dfa15ec2b684c5095e2d0a32ccda91af21bf42bd856d0a3a13143a144eb8b4216742d186110cb21d243a381e903ca13aa3adc6d50bd113ae37e857b0ada0e141be8315098a13ac390874b0daa1afc17f8d5b082a1d0a275c4eb0eb635d23b1c04500211d6e6c9857b0ada13143a6c4af059a2e0a3a3c5a30af615b41c5837d098a0b54152c7010dfa0a9232cc5a30af615b426287470e921c0437e838506fa0c54344874b0a3a1b540918c170cb2302a3a5cd891ad212bc17f82cd16e11c866e68d650daa1c823a4cdd30b1a377a3a3c56d0af6131438186fd1bce37bc6c984eb095e1d1660585df18090a9615287450cae195458c47458dfa1c0415281230cb22d0a3a1c4af18151c7e41788048e3333ac66f8ce70daa00ec386ccd70c06336a362c5870af615b407f84c508fd1b0e6f486431b811a966128693184d1a1e2538d608d0b1a5c34a80368c671c0437e803b0b521694568462b8b1e16343218dda8c1f11246078693181918366ec84151b0914f66ea84d18b1a3782224c6ff0dfa) (packedGroup 6 0x261621b86e693070c441c9498189da062249fc2b503c122ce4b6859d08c2194c373891b12da017c2098423086610dc45983db12e624fa459c0f9044a1f448b688b305291b9e2db8317076a136c5af84c10dce17da4b9c19d08c20fdc031839d055e0e64270849f01d2069c04f496d8b3a097c4b3c1ff03dd24fe1e983f707fa328c6508f15123e0e7475c8399093624fa4afc40f0739256e1b081ba92ab0054388495381ae02224a1c94312a316344a3494981f20bf414a8481053619324a3c5952079250e2c68942928b114c148861a928716dc2ce85951279250616281f2927b164c2c5861f207d24ee2508413077124d6067825d01d524ce8e791629257008438847398e721e1a494c26f03dd249e19e86d0924b0ed41db84330982248626c839a923f03e424182a30f1d247600f80d700261c2c39a8088923716dc2cd867692271fa417e4909865e0922477c7f91091238617d87b4919b084414b88b9844a22ce14d81e0905f20cc1d348298742206e1ed880f8776203a404c029074d1d1e3a387068fdf009c3f748038002043c08487fb852a27fc0a647f7879601323f9c3fd07b51fbe20b83a88f6b197c23686d309da1ae2121c1c10485148e37b85228a37146c48e477580521dd238ec1c10e390ab615689468f53048c414477d8efa00ea0b1c6f702c5066e0e0819a8dbb1bd436e46df8dea1b7a36cc6f50db11b6e37a86da81bf071406f46c18dee1b023c9c7b50f251de63fd87788e2b1ea438a479f8f521e7a3b0c7a90ec11cbe3d4872e8ebf1fbc3af47558fde1d5239cc7ef0e711cb63f7872c8ea720243a947f19036200a39ac81b0e691c9e41787268acb1fdc2b247b18fe61592382c7f10ac90dce3d88372801b1c1400647158e2a0032383c707001906d60df81b4854f1bf415348a98e02487a194c1cd0651067e0e6819e83270cbc0c94279838a09e206cc04501b1229e37f91ee914b14748d340eb839a03aa074c1cd01d1039e0e680e68377071c0dd46178e06185a309c7030c2521ee37d913682cb072c0b2415f8396057a0b0c1cb02c11b4637f86d08d1b1c0434646f18dfa1bc2345c7010d151bbe37e86ee8ddb1bf437646cf8dfe1b3a41dc045126520d603991c2904b048c69c47b385321e6c108475986e615943ac87b290471654870481d8b22165487448058d4a408a3f0c58d21451eae3d583728f8b0dcc3da87b28f730a64109879ba3c21e6a3d1c58f208d1dfe03080e501411db62c690308e8b039406646a58b2216348124009894e13c4352800700121c661ef86bfa39e11b2352c4a709e21a94005918e8d4b129c27891548ce718842c544eb8812093217ec0f908d1048e09186bf1b01048e3ec80450e021bf409182fd0c4a19c433782c5094213ac2df85c110f619cc01488a907521ee441787970f9a18ac6ea8d6519ae366402e80f507be1a1414c467380d60b222d7c06b04c6034a275c04502460bf4312858a824301ac09042fd8246011438086fd0af615b417e862322810bf609180450e021bf42bd856d05fa16248a042fd8af615b425f887b0ada15fc3ec84eb087e048c38086fd0ce616bc6ea82fd19ae107438c88a68b5f16bc09146818c3a1a02275c123008a1c0437e857b0ada01ac27582630c1e088c16282fb097e19bc30e86a5082620746b282fd01ea0a6401487c48d4b0fd40bf80d28b5f011438086fd104a19ba275c06b0fb215fc2b6843904c6088c44d81770021048e2d784eb024516be09185c100e61a943ec874507ea229428785af1bcd1d162b687d90afe20122d7cceb083a16ba091c6a5008a048c29e86898b7e1c32091c6890d4a15fc3ec856d08721bfc37e857b097a229445485af0b7e0c4c35a84ed060a048c6e98da919ce0174013876d07bd1c663818701180e1d1460281e3042a2b0441d87e08b5f15ec2b684bd0e061c046f78dd51046048c6038745180a16bc0f18ac08d131a943ec80451bce16fc38687d91bca16fc6b486ff0dfa1c646dc80f9114a337c0138689231e13b43bf470d8c4e162a091c1230e021bf43d146a58d4a13ac3864813804e4552386c56d0af613143ec887b0afe15b421c88a511521c323e9c69d106a1f4a386c70d07160df416a87211166048c0138da900ba1db41ef88b910251c3637e8c0b0daa36a4673805d004e1c3245cc603095e377a459c4af19cd22a63448415199d229e37f86fd18122eb43498c0a914729445d680af116513ae2e080730fb215fc2b684eb100b229421f47c78f8e20523b6c7030e021f3441787b9074a16ac3a1c5a718211c3640283a909da4642352c68f0af615d42b684bd10f61a942e087428d4b1db443d88a300e615ec2b684bd0fb215fc45386a5044613b4131843f11521bf401d8c0b083a1c32453c0730af615b425e87d90afe0bec452843f07ea13b445388a98daa35c46e08ce701f2009c20e918e914f1bf4605841d198e334c07c86c4914b0114182860e914721ec2bd856d097a1a3c2ba87438a221db42bf87d90ada10e440286890a3a10546678da904c61b543a1470f8e1e0032307c26303e5112622486850c1d228635e8dce8c1f1bfc37e860e913701ac069487b8fb205f2421c6d5007520fe06b80bc8fb301143ec4833a2861e5a412c61d10391d2e3a5881d8b1e16346ed477f86261ad23a0c7ef0e811dd625783a88ec7)) (q (packedGroup 6 0x76c12486c90c9e192c24a868a94e3078414d8a70905303e402f820b03ba077c14d8335058e07bc0f585a3058a1e6c14a82550f2e1e747b1914322b6129c20a8828950b1f8c3df8fb3095611a4240839b07760e8484783cb09fe397253fcfd1002a39e2373d19b04210ace54286e707aa194c2c6862707a6164c88e849114fe0acc1cd839d1152115c32486c705c6104227fc02109fd2a2628680ff13cd2a1e16680f505312a1651186e695070a241244a8180d2034253fc4910736077c32682f7115129f619a8281072529e607a829494ef166c1da452d8d721ac42968a0894eb327c64e839294e30b3414a46e98b6e09b43744097812e062252ed19b041d294e2c9858d21a1293e2c6908e94930a3414883991473116430d4a278b26163478a479b83be077414d8225052a1e6c107498b81e23ada40dc02710351b9e3738a270b6e262c5124a3788a60ed251ac55b0981289e2c690fa944b164c2c690fc943712042354a198b2616347be428d96be0a4414681dc941f116c19449f98956286a4cfc4ab133d254611680888f9b27e43ea44f7858a0a621eac3d50b2a286427b89510f9913de2d18a190b2a0f5402f85930b1a13dc1928413076a0ee469383cb141e128472180fd200a3e5450dc2cd0da113de2d18a190b2a0f54329824f04aa07bc0f982e90b1a164c3138a1b1e86349c692903f09ee0ed41dc83c9078e22a425a85830d8e192227bcd251a4e109407f84f692a30fdc50d839c864b017c19285c70baa179c107880d8e2e20321eac95107aa288e31391d69003008c40049aba2da1c3a27bc62708fa11ec25884f68847108c35a46d181de26aa357c3bb074d0a9e35b86b106c60a9a199c6b90d5e0ccc3684a0986721b421eac3d50b2a40cc2db859d07aa282240dc41710352886108879b052d287e1fb839c943b03fc23e4a1b8b1a164c248903e943316342ca83d5205d206e40d83a4941f189c1e483c7207e349424884f708f9282633b89558b2640d227fc0ef12a913de27b84ff0b0527f6248839c93cf189c23f494385f60622499c93308d924f601080150e1d200600f8f3c87ab16544a183d5127a1f3602f858d202a10541ed87cd2286200249ec59512860f544fe83f70b26163481f901507320e741dd8481093a0e847ca87bd01e6279a400d0150f9710543ba43d58b2a017c2d184ab07aa1f2c11685930b1a03dc81f861f14311f2e25583d50b46250c2ca85930b1a24f481f858901ee168c230805f0ca6286403a87cb07b6104c20c83b9076a3d0c1e583c7079201a450447cb8f9a1f2c3e887d50f4a20048bd871708d2083c240824f03e60b1432e865f0cf6177c507864894333b3c0ce8f95200a0b3450b83db08260ed41e589ab1c85285e3e687d10f4a45b48bd89e193c219721eac4ab128616541fe83f70b4616341ea82af1d9e093c12a81ef03e63d0c174820900c20a3c14480a0942b0f7c8e7846a9427163481f4a1180460e9a507c6bb0bb128362c9901a941313042ad8935926a034a502c1870392069c2c14a03890611a23a0c7410f0d27fe1a28468864b017c19249fd894e17262c69014864b0f6c19287d50b9227e638b820e93e30f2c1cd46b5878e0ed21eac05f07ee17542e3820f0f021e1c38f87e307aa179a359c6b50b121aca4f7c255041d279e8bd8468874310541d0492b802e24aa4f2c77906e5278e27683de8f4f1de43d349e18cf625224e9c39b07321364298858293a30a8414a49cf877626b6240839a87ab0f544d0c39d090211924c7c3bd074d1b9e2c686e691c30b14384c1f503e11b9e4a186e70e12433c85888e10b264472470c0f9094e017c30f898f0b0a00a4166898d07ee26bc7bd806912ba3f6c4d68e870f42080c14d81dd052a08943cb879d0f661e943f188e0931f249402f865313423c4c11683fd135e3dec034895d1fb600a400c898f0e22093c4e5c787041d26be013841722a60f6a4d0c9251b9637340ce8fdb00520b344d68e870406268411f81dc935b054c00a89a893431e8410182b703de07c41af8392931b0e641ce83bb09020e9c8c482fc8e131b9c85889430dce017c10580f90956164c88e89a1131a3c4c11687091d0e24740098f7b059a008403489a912ba054c7ed47098f42080c38482b702da07724c6c0f9033a3f6c166898d134e3a1c4d5c153002a00844d4c14d0eba1c3a4d3c2030e1202640ee49a187ee26324cfc2cd123d267600f871093371c443ce82949333120417e498f83e607bc16a820306c23a1c0698021002a104c38a87d507b52636157839d1d0e008407c8481093a0bf47ed87e5002a1c524c5c59d0ced1b9e4a189850dce25b402f84610ca6262c2c990d1131e26341ed87cd22861dd24c6c59d08262634034826f01a6265e0f981ef036e264617482d4931f164c1fb83fd0b8e17441cc839d1e2a2d7c270819d0986127c2998c2a931b434420b8f7c9317129c2c990d0930b16744c1c5b70ced25ce1858982924b0acc8f346e792361b9c459c59321651b9e25586e7059a22ca373c4ab01f2246c4b6859d00be1184329859312e626147be86e7123a249474446e78ca60b3437349258b3a0f2c49246e781f2246c2308f15033a1b9c7ee8413086e0f6c7be87cd0fa2009491c916d22f605344c3c29502160bf24b9c91b0b26118432983f707fa0e6478a83c712e6) (q (packedGroup 6 0x129438186fd122a105c2fe826f19ad2c9e1558123071e0e145938add06020922593c4bd1b02048c6a184a50afe15ec2ba83d107320fdc208914719ae2d0420b824f0f990aae25e8dc90246350c1168ca30602047e07684bd1b0208940918d4305562b7463780230afe15ec1e881e1094a017c2ba839b1686120408f8db11a0a127c00a863f0e2a2c9c6b287e510720bf25a1c38b070a190c07e82c09677124c1ce4b378e061bfc59d87cd0b962cda5a0c4bd1b02129466b84171b9215fc2bd83d101b237343418398967f188c58c4b3d8b7e2ae2252c4a51b312ce6162867095e72bcc5fc44478e061bfc2234b3380ca0282598c57f0ada0e3c1be843d04e211ca579c7010dfe2ff42e68af2965734142498db0965345ec2354b27808a1c0437e857b0ada4502155c2ab1b912c9602d80bc957b00dc38186ff157a2cea590c03b0b9600da450c03b006e180c4504b1f885616ba362c6d50d892c7602287010dfa1284255866f1bbd0b2e02287010dfa0b1416682ca962b1d0405f4a4394a2290c09e88f895ff01cc1104aab80e6088a3b3c76715551dce03387729057091404e46838b1a15fc1c7837d04e215b421e8aff0d0620aa2d2c3bb0b492bfe1fb86830f9a350a341c2551a850ffe2bf8575071e0e1412484110d0620ac1ff8cab04aa324a1ffc3fd045a0ffc6a645b1871e0e1412484191a9a16c444980b115a92afe6f2808f1b711d0e02287030dfe1bf42db8b190d6617e431182fb049e084c6aa44bd8b1a12f22d2c417004e454427945198c0610545e944bda2be1294091858d1b0a352432184bd02ce359c01485a482cf011438086fd0942059c28c45a58c8636d407c87010dfe26341fb839512661924278861f1bc112f62c686431b6a134438187010af615b46b38abf097a14645eb85a517b1183664586d118ad134602287030dfa15fc2b68b1509a218342db85f7123210ea306cb150b5615fc2b68439094a1d0c2c6860c8e871c0c380874289a32bfc2684b1b847a077258cc04523752c562c683bb0c5601141db857b0ada36d42608d67157f01142c78ddb157e0e6a589c38f07160e141be8de11a5e08a46ab4b118c4613022ffc5ff1622346c1168c8e962308a41178c92961f15fc2b687d904c610f2585c20300a12c2636a8de2960346cc0cd4aff8b4e1c0c38086ff15fe16ac61e4aff8b4e00ec34786910e061c042ba856d0c5616ac2888c3495f32b340c44af780be2b9e8d08aba95c715ec2b686230c4e1302570cd4318de341402f86d095bb080c0ee4ad99b0200a41d24ad780be468a569c5750ada11bc2884ad18e021bfc30e86490902011469f87911a692b3e07c917c8f9b017c3e683da959b0e141be8314955f2abc6a64acb8e061c045ef85a517b92b26253846c958f36c41a58d64958b011438186fd085217da561c57f071e0c04073473f8e7e1ec2560d14d0f0d2afe2408790953f0fdc55d47c3953e1c0c38086fd0f852af62ee8b489577017c1ed4ab980de0c4c1114ab787c214424bcc9790272292a555cb1d0e061bf45558b24956b2c5458886911625254e02a8952956719ac182491d80aa2472558cdc10daa3712557cd570daa3552556c1bb03112aae2ee8b209553375436a8dd2954f13c44994aa58e5e1f02239c7030dfa11ca551c3d107312a8610181ee953f147438187010dfa2d1c2ee8b4e953b17745984473953211cc56e4a998a3a1c0c37e8afb0bbe2bfa54bc057041d2a5602b82ff0f652a4e01189e0952317d43784a8b85da1a2a542c33b049129fe143861694e309c414181f0943b0f241cd4a178c4e143450e49e18e920e924a4c28501d525061278940905310541ed47b5882a0c923cdc2e705a917560ee81df044a0a6c5104097905203b4007858d07aa0acc02f895d012e428c7e882cd0baa07d41018e7914fe00840a986d1001a128425782cf218a010c2d183bb076d1756166805f03be1e6c14d824f052a07bc3cb85a322861f2c862409787aa20a4007895d01da0acc546858d0b26017c329809721663d6c7d98a8509561e1c49285d503ea080c72e893d0042054c00a917b001a11a4167848103fa010a2eac05f041607740ef8225066a083c12781eb058a0b541b086d106f2033472e80e50491025e1ea8829001e2574076858d0b26017c3da8203012e3f744fc8e88812f0f54414800f01da16341598a8d12ba1ed40ff82030402292402f809703c20a6c15b85d5059a25743298a71052a1e5c3ce87a522b61f8c1ed841310422a3c16a84ab0cbe11a42ee8481171a0e6c26383c9098120860db826b01a517560f083f70b8e17442ea839d0c8e2c2204bc3d503fe080c10082b30416194c54582cd044a187c4ae805f0f660bec5388097041e1e043c387850f4a1f8c8b684ab13c1025e30f86530956285c04b865f103e20843f1879f129211a445489ac812f093c36985e307be13b435c858503e60b541b08097019929c67988e1909561b423dac3d500be07740ef83350f6a0b0417382cd03d6093c3cd47b587aa017c30f82cd03be0a6c0ee82250f361ecc14a824f05f61e5c3ce81ef0f4a1f8c2c284ab0f6920a61ea801105662a342c6859300c601a47b88f7d1eb603e44928829040607fc5384a8d883209541924a7187aa0044034806300be082c3298f7d1c322a2c8d58a711e6213fc3ce4a8b8c3e) (packedGroup 6 0x11429f87690b63188c900453f87160df416a853e8a83195c5c885c50ef914fe05080450ada15ec28ec4c10a7e0ee210bc0e7008a15fc2bd85750822004410b851d2402187c31380fb093e0e7229fc045161e07ca28ec57f0aea104406c84a5196e01640b980e70022206407687d901b21fac07d81891aea346417d853f0f3a0a5c14c8a870c5e0b146f7883b1bd5085e0b980e700221f6410b83ff90322be210bc38f070a09240b980e70afe15d420880110fb203641c5811501f6150428e83ff0bfe187c10b45418afe15d42088341094a0ff464f8c93192e0e741cc809716ba112465943ff81422c640b980e70afe15d420880110fb2045407d838f070a09241a080d90e061bfc28e85ff03ba0e643c683ff019a033c0f183ab0a8217345bf8a5b028a2fc22a0ca5916fa05145f7451d8af60e2c0b086ff0aea15b41c289e915ea28a449882e509ae04e457784c10ca6148c314862d0c5e127c1608ade822b03fc286818681cf05cc3ec84bd0142003c029806301ce01bc0348ac3022a13b40c482fb0a3a023c50b862708fe2c64250860d07fd147625e84a5008a1c0c37e838f07160e141be851d07fe2a642db85f90826093c1ed87d10faa45b438b874304262a1c8f54115801e12f43ec806301ce01a4561838f070a01bc124857f0aea104402984a506820454286851d07ba1f448bd83ff167e05d407b87e908d50ffe1c7838504920d042bf856d06fa10f413883ff190a337c598822d19850ffe2bf857508220d0425285b107fd14761c78385049215fc2ba8411068212942b6837d07fa3214649809719662cfc21e827107fe14742a0460d8afe15d42088341014212941fe8cb3055e124c32b860c82eb12941a08dc1012e34fa0b9c769108605d40b9451d8a3a2b6c48a4919894a0d0448c80a082e71bfc37e81730d65246655f82b31a992456381851d1539210e3b486ff0dfa0cc642183310d65210e0b880108a7f036405084ff055e3202073c34101b212942bf8575071e0e14037806300d2355c124841101ce14fc65b8ceb045a28a444980af015a1f323f5c4bd0682036425286ff0afe15d41c783850fd6004403780631aae0924208853f196e08b457a47eb8dfe15ec2ba838b070a03ec07f8d191b8a35d43f584491bd60b0424f88158546120c5b147eb9b8a1bfc2bd856d07160df42608def05aa12ac32b8b908fb315b41be81bb00d21da439280108f8f0394026476981b21da41a047718b7e0c4c11047698b1a3752392c6ff0dfa05e40bb86b28e47066c13c882d0ee112f63f5834088cb0b9426b8522888f180c6dc4341868236d43158dc8868303646f087010dfe359c07c91491bb6187c324864b09020a6c1a084690fca1e7c165829486830d04050808f1b6a359c224914a82d72c840b541158e061bfc08a8af1160a172c5814115844a1c0c37f913f088d036606c862b022906663018842822b37248ce864301b3129434785750ada144408a8dc91b6213c406c819908ca11ce55487ea88cb34146e486ff07160e146b284491b9e0b0435e82a316d106660ce819881b304546e680d90fb2350a224c0450e021bfc3914115894a11cc232858d09a206642ba868f0ada144406c80a10e021bfc6a48065002203b42c88acb0b1e34ac6ed823d079646ac0f08c731a120a6c00a84490b121924240839508d6028c3ed81910e9e0452224c23d00ca15fc1c7821f0442098c29d80e9235d06662ba868f0ada144406c84bd08921c946a48dc90fb237642bf857508220284022858f1bb60e740cc84810daa359c3c88dde8e4b15fc2ba8411094a1c0c37f858d19460ff45f985c517e912f625284f1089311946d840d981b21294224847389e211962c6862b1b69112606c868f0aea15b4224862b0a21112606c858d01b20be4105868f0e020e141be83150f8d047e41887830422175c34d40d9894a017c105868f014201146e4811f08260ee425084bd01b20fdc590839d09022b4c2398db1055611943ef878310621122239c0a1008a0ed41e58c6f0772128425287010af60e2c230808f09262cac6e991d315c2054c32b89c081b3372434785750ada11cc06c851088e7129425e805f07ba1f5438b87d1054a11ca25ecdc9094a13c406c8db0823f3724252805f023e2aec1ef83fd09e2328c1718db0823f129402f868f0aea15b43e887d5054a1c5c08f85111b6213c4239c2ab08933724105868f070a0df434d82110b9a0c5440a411f9b9203662c98768814315fc2b680d9087612f40918d431b9202841168ca3023e451a050c4bd0afe15b421c843b123216dc6ea84a50246350c20980a108920aac1e244499b9212941fe91471945028625e857f0ada10e421d89190b6e375425281231a8609bc20982ab078a0fdc05042ab85fe3592050c0ed001e01140f982c503de048c6a1857f0af60e3c1c2839907a22a8402382450142328c54a8d6481b312f409184a51a86017c155891501b2003c2248a991b9a2b34239824f041e1f343c083f722860e641dd8ad888e7048c2bf857b070a0344239816d01ca1c945514acd9b9a37246a1838f06fa335c1388255166d2a662db8370889312f40918dd510322b3422440d9922a0aac25e8dc90246350c25287030dfe15fc2ba838f070a2c9c1228afd15f6172c57687cd0822093c54c914701b2373248ac4bd1b02)))) (q (q (packedGroup 6 0x247c6ed40e781ce023c6ec8d490a7a02841c7838506fa359c18a82ff0ece1864138415988862f32073c0a1008a162c1f68010811f01142c5808f014216e40bd408f808a162c29e808f01ce1a443eb40e7806e14f4047868501421c0c37f838506fa0c545e385dd17660f8c2e38ba881bf180c554408f8b260e141be83150a7a011438086ff0dfa023c33780df0c92192c240829b01ce05646b882ff159e1b0a0acc1990daa05ac05080450dfa162c1f282ab1789039e29e8d550332350a047c08f0b1a11ca06fc53d0fda37a2047d1790e02011437e8671058a128429e80df011e2b442c682ab158d037e2bd856d0c8612fa06cc0a10b722b12063c22d152d02861a080d9094a011438187010dfe1bcc2bd85750ada0e3c1c5838501ce05cc59083f907f6031c3b480a1185e30f419285cf161a09243ec8a73037e0b8c0ce84c102c2194c06f81e509a6055c6108cf71a061e4424f40a182e60fdc05082af01421da438080e7018e1c0c0b983410b9630a4192838f070a175c583824915c62c641fb857b0716474c06f815918ee0e6411a8331075629bc0308137172a0674172415983861c04073870302e60d042e584a507f60fe459080d90de6056410b8a6f026e07945ca86530609085e3b4870101ce031c38181730682172c6148325071e0e142eb8b07046a09220f2c54d06aa253a06fc7030e021bfc4e385cb1399031e1a081731642031c32d865301ce1c0437f838b06fa037c2e582d51731037e1a081731642031c32d865301ce1c0c380838b06fa0b545ca40c7894205cc1fb80e70682036405087030e0215ec1c580c7099e128c06f808f1bde0abc1288dd323a6180c4e340df9b8a0b746e040c781b212840f280a1008a0ee41a081731642151425283fb07fa0fe407387010dfe1bcc2bf856d0ff21594424882d0db21b742ed836d06aa0d4c21e80a701be085c2e58b4d018e233a10bc7030e0229bc06288c883cb314c16e8c5082e70d043b4817304a2085c25082dd232a1da4050817304a2085c25082dd03ca246c1a084ab14490b7602287010dfa2622128c4610c4e17fc58c8918842f05cc2bf8575042e10443b480450e021bf42bd856d07fe094457184c10ce20b140ce82dc84a305cc1ff8c4f04a21da42bf8575042e104411a80e70682036405080450e061c0437f86fd0de615ec1c583b7185229a46188c2f07960e54305854d06aa474c60d86df1372147c26988ee87ff1da42bf8575042e104411a80e701420114380857b0ada0e2c1be8b3f09820b541db8a69171e0f2c09b91d3137109460b9876901ce1c042bd856d07160df46e68b3f0982374c16a8d65059a2e3a0b9c0a10afe15d410b834104a2180c02281730ed210441ff83b7079631bc2bd838b23a6039c38086ff033a34140a985c513990ffe050857f0aea104425280450e021bf42bd856d09420c9457182e3033a269c2608b3915c10c96022857b0ada0c92198c5db01ce0284022857f0af615b41c7837d087a0ee43e18271064b17fc588920084a300ec38087690afe15d410b8411046a1c0c0738a6f06aa15342ed834101b21294022857b0ada0e2c171819d02c2271c09c813718522e542608ab30ca6480436e88490ef206d405384190d0508d62b6837d03761c948a3421781ce1c0c3808bf906821bfc2e28bfc82eb24f43ae814882e7039c06c80a10e020e3c1c58385042e09140b98dd51626134457583cb041205d453d417381ce05cc2ba80a1008a1c0437f857b0ada09441db839b060211c4260862301f608d43c44251871602841c783cb04120e140738173042e09142528341008a1c0437e857b0ada0944250830105c603ec26086230ce20b1423242518602028402283b90dfe1bf400781ef125e0cc404e4217814201142bd856d07160df43b485ff2402188c16a851c82eb375464081f91a6105ce1a087030e0215fc2ba838f070a10441268af281cf1f640b980e70a7e0ffc08a84bd0fb205cc07382170a7e0ffc2528341008a1c0437e819d0a82025c0ba8b3f0c4619c433782c509420b74303825105ca16345468cd685cb0b14252860506810946250857b07160584252834101421c0c379857f0ada104c1d5843d014e1f1c57084d10c06280452a8995064a0704195854d06aa06d4172825113c9181e25082c5097a1f6407382170a7e12941a080a10afe15b43038413075610f41928703094a1bfc12785df019a2f8407285ab15c1181e16284a506820e3c1be88a5157a09c4302c0cf01ca11962c68ae085bb36e46868d690892247c6f141758af60e2c0b084bd0fb205cc07382170a7e0ffc03a80d90dfe15b41be84c102ea0b546288d711a2a11941a782dd0c0a18b430389bb026e29aa316c9dd026e239a303c34101b21c0c379832b0a4e066c3b5871b24760dcc36e86db0a9a181c5334605869e15140a2813d0dba242c46988450656149c5804465842e01d40b987d9097a036437f8465099a15143068605149a04e44be460d93ae04e446e46058682036438186f30656149c0cd876b236648ec3d886dd0db20d543028a4a88cb2e444fd8975123e11922a0c57b07160d0437f856d06fa33cc30684c105aa355432a85408c1b0df41c2838b071e47ac69f80450e021bf43118ad10ce219bc6a882c50942247a1ffc3ff002114fe10b82e30a7d17fe02286888a7f) (packedGroup 6 0x147619e804489a7088c197821e89a3096414881ee899f0bdc0a644bd8b761674300411d89b60472256c41907bd12962df8265157111be2d181ef08de088a247c4070792023a239c0730b82168c555847183de11be10f835708cb0ba41ff445d84460ffc10f444986c2156c0dd44478e7a02fa221c5c115fd0ffe144832f00890fb60f781eb0b0a0d5c1114393839a072c101804a871f07340e3838b84c603321c2c05b0e290df61be8cc500aa0e1464a437d839a071c06681cd038e033c10a800b000e07340e381c908260df48d78c9500b235740c4850b085613b46af8d590952463a1c2c23d06fb34742c88d6286e3073446181c711120db409b876307120dec16a436d839a071c0e589a310ba02bc481434188a617ac53f43318b460ed2192c2650b3a07ca182c45d0c250be60a783a905ef1d843e042e589b2155c04742dd8bf218044a281ee8113022402087270e650b2e28483f2858701b42de83f285571374345425189b211bc260423585ee1a32119c55906c619b437642178b82088c10f832f051609320fdc33d0d9d070e31191c08333019410f8359044105f6295853108f905ee051809f051603a20b9c48f02d704bc09582f123a500de01b8a7c82cf00dc4e94159806e2812091c03712e5047601b81fa81b300dc08e40a1806e2392047c0370b05011601b839280770cdc1604037806e00ec30f874a8077028401b85bd0dfe1bf441e403781420e3c1c5838506fa14f4047858901b200dc5628371082610c4022868502b2209466180270076355431291eb1a7e03e48c780d902b2023c01d8d550c4a34fc2c480a1006e2b1425488248077028401b808f0b120dc421880d902b2330c5628825004e14f402286850826194c0918d3f0f52463c07c803a8247023c0ac80d9024618848ac4159808a14f417f8235024714f402280d905f23522022c0a1011e162401b8ac5024616340ac80451b01056606c8d42808b048c050808f0b1200dc1b8843122de048c04785890e061bf402280370bf2093c1b8841301422b1402d802704261e048a183a90b2616346e7861d0c8620e2091c08f0b121c0c37e8045006e17e412780a106e210c42098ac501b235246c28cdb00b6009c109878122860ea46e4862b0b1e059c6ed40df804e0e9201dc0d9071e0e2c1c2837d23d500de1c2837d01b20c5406f8037007614f438086fd0b8a35246b382ff02b1039e276841307e9037e29e80d90e061c0437f838506fa0c540918d491ace0bfc06f8bc708862f2a06fc0d90246352429e808f01ce359c17f80df01f218746ed838506fa0c54050870107161a448bf863500e22d644ae82c0824703641c2837d062a14f40b581230d260284381838f070a174c2e88ae5174e1024124416b8b8a048e04780e701b2048c30e85930d4d048e091838506fa036404780e7062a037c23080a10e061bfc1c78bc70bbe17743018b23176609c421586870cd612b45de4123811e1a04073c17d0a7a1b540b58dde81bf023c29e817b01ce1884312812301be376436a8dde82472c246f440df82f6036404780e70c4a2abc29e812305fe0e141be83150e061c0437f86bd17962f1c06f91851bc9048e0b98d6881cf05ec0478db50246039a0bdc08f0a7a00dc0bd861d0c4a36f435e8db482f7023c29e817b1b9237346d88621114105ee1c2837d01b20c5401d808f0a7a1c0437e817b0c4206646a48d671bb6377c17f867d1799066601b803b0c061af46f1417b888e36d20b5c58d1551048e30e87c881b302840398123011e162429e80450dfe15ec2ba838f07160e1406c821f044607cc11280110a7603b40bb8181060a03fc07d8b1f07e61874160849f02c20fdc10b824d154208cc0b58d611b7a340c35e82a3033105ae0508073011e162406c821f044a088c091804503e60044076838502ee2c7c0c083f307ee085c1c7824d154208cc182838b01f6187416081c302f605ac11ac58d1ac908ce66d8ca7123a31ca10bc0d9011e02840398589044600440c0840907e505ce36a8d7081cf2ac46dc40d982e6039c091837d07160b5429e80d90b1a1c820e1c53d0d7a45e20b9c0e702e605ea0cccb6312d204144fb417b811e18748bc41738b26039a0b5c57b0aea118424f812301b21bfc0b588151a1905ae38186ff0afe0e3c1c5838506fa05ac15182a116b6077c0f08d05040608f430180e90466232a0b5c57b0aea118424f87030dfe2d8c5b584830c063412073c263024603640508073011e14f46ec80110586039c6da862502e5039e23080ed024603646ec824f011e14f405086ff0dfa15ec2ba838b070a359c0b582fb042a03ec0c081991a1220d4209817b01ce0a5c3cb871f0eb6377c30e82c1093e2d8c3488b6482f70a6c14f81e11a5505ae6b3812301b237640508073011e162429e8aff02d6066407380fb1a120a8c0bd4199811e14f407d8d09090605ee0bd8dda81cf359c047853d159e039c0bdc61d02e7377c36a878a82d7023c2c480a109da0fcc389818881cf359c23080ed0a7a15ec2ba838b070a1a1423587e501f61e7c0b082c1093e0a544b08137147d023e050804523920284022808f0b72162a047c08f01ce05cc6b380ff01f61e2c6da8d090596112458e816a82e7023c29e8dd901ce359c02287010dfa1b546ef866f0ce2128416280ff01f636d4684844902d7)) (q (packedGroup 6 0x19c232447188e21712128c54f04a10b2e2de82ca871f01ac1c7438b80d60e2a25ec26509791ba62ce86e882c7149c0b14a698b8229a2356c35d0d5926ee19d89ba8c8b138c322483980da20e2399c3690e6529b62d183b6846b139c11a477180de1dc20fdc53703f51a160f881f3040207fc3424a6b85ea0582534c07307e514ce19e85330d9d299e228839894c312bc1d34a5b9ec63dec20a8f6a94b3161452ac403073211441f846ad8d5a154c3774a1b943604aa526c06707e5292e2d0858a8acb1adc35986230ac928fe0e381c9031123160e681c714c223140568b34946f00943fa48d18b3216ca45bc4310fb122d61c6837b0b3a09c234ac6d50cbd1a4645a86950d2222da45ac8b50d2e234250ac0f50e211afe35f83dc940b106412a87cc9217071c0e5890b149a04f45354a019a9635043018d4493ef10243b983f30dfe02841cc43a1882a0e6c1ce83bb07ee46fc1d049e98e42023a415c38d070607240e6882a93cf0a0412649e58a9e12fa0b2c2f1024a13940b249d384c607ba4e6c5bb0bf5179e12a85e68aff17042bf49bb81361812322c2f30c8a1a324d3c28b01d5268e24a8499011d265607c834892e70c5c08e8a7692d30edc22883b892c30cd415e494f962a084a4a2c52b082124be1e583b69253007c20c87f492431e643ef829708d60a6c240812e91cf14ac1cd84570cd5099e04c80cc84b7099c12d8044914b162432482f30c9d05be0b780a288cb10241f743338b7a0cca172c35703c211940ef417d889e189c0be862713ce0b9423e47d98b720fd23e1c0f309e211ac8d8869a8f4f0d1c18187a703691d6e02981c7039a1d6c3e187d907161e2a3ecc1c9039a1ec48d787d91a5216446e347d98b1a165469247c38eb61fb440c81cd039246bc3e1805d0fb1206640c805500ba326a40ccccd00b2320a3bed19307491d6e3ad877d09da2294209881909020f84005800707320eec1d28b290f79206657488a48eb722941f0839d00a6239c46480b712ba1df4421850f114a10a42d183eb082611842be8577001613b4240849f08d61f742c580110e3e18740c0881919622aac6548cb5049e1d6a48cc38907060e341bd920d00aa32f2464c1cd038e014c41c838b1191239e45283e111cd245664380551971239e0e681c900a6027a464cd3700ae3262452c8c9039a014c45248c9839a07244648cd500aa0b6c65048c9919207340e482db00aa23962c68ca4919f167413285fa91973354464c58d19b1230e0e688a5838e033a421c8431922016c641481980aa2062450c1c703962e345338137136d21260e381cb172629b409b89bc908b071c0e588ff027a297a40cccc519ca11842be856f071207340e4837b09820b5425582cd1031210e02b805519811e260e681c70392072c3c440b79932015466440b3839a071c05980b70156221a41ecc950f1b015466247898c5a01dc125477d8efa1e343c481cd038e014c40a805507161fe241dc1cd0396012a41cc1cd038e209621580ce903322bc03b89fa8ff3142c668477d8efa1e323c4c78d0f121fe240ac38907060e341bd850b14e91fe63c6850b1a791fae0e681c901391e363c687eb0fdb1fb402f805d19811fb669d805b19991fae3c681cd03921fac6668055193646bc3e147eb8f1a016402e8c830fb307340e491af0faf32f42ca8cd88f1b071c0e4838306f6014c3eb878d00be100469e478d838e07241c1837b1b2a100607f811508011e2e3c6878a8faf014c1c747c9853e0a5a3e3cd230b2a36ca3e1cd210b2a366a3d8c79100be1ea66a2858d1a811e466cd858d1b2d1e3602f805719351e2e64880591a751e261c48383071a0dec02b850b14ea1df60e681c905b51dae408876a8ed303d467a476783e21d862be856f0b42168c262474b81e2266a3a1c9ab05310bae17581f08e7b0bbc17381f08e77012c028845f0651092e444813710b9091e12383810495131e01384170ec906b613f844d0359130e263856909851cce2b081ba8e4b10241cc472189c213641db47138cf219c4259868c8e07159c2b9843c847f08fc12080448e03109421a80d9011e0f241db46ff80da10ac1f840d9875603641cc8531073517f61dc85fb0bfa16dc11946fd96be28dc30d46f38b3a24a236fc5a124051b6e25484688db316741018add154225b40ef826d0d7a00da361c45f01d11af635e82f103bd1af6025819f16150b762ce82dc8d4f1b3c32746878442088c11d82370d0b09840224199847a0662229c4530682087c11b861a8333087c11081990bad1a0e27384e307351a061b385648c1701cc2e085dd03c20774110832d0c1519f62ae83630dd917de2fb8601050f0a1c30d466b8a9e023c26d892081b303642ab839b09b2023a32bc39d07e60e6427085510a52114404746438b8215fc41a83b5077204762a7811c8c0f116c07545d7847a2c6c2eb860703c118d62788a148c5f093c10f4607865a181a315c5bb043d182e2e08443043e0d64303c2830089181629c81948bff14d40ca45dd83c20bbc0ee45d7847a2c6c17781e08ba3035c02045cf8406160a2e2c59d04de07ca2c1c1dd066a077a2bfc07307e115ee278846c89bb19c433c84dd0d1915d62ae86ee8adb0b3c39d45658aba2a422a0c0ad007914fe2d181f28a7b054c021453b89e21c62238c06b04c616ec2ce84710241) (q (packedGroup 6 0x11f25f6c2950f2e450c5304beb8c3e193c32484e705e61a2a5f4c153002a044a5f3c621092211ea549c3bd1525136629484d90a9e023a08ec39b073a047423e4be5834604aa41fd1c5107d1a063408b0497c70aec0ef4be18b3e4102165c7c10fca0b2a202c0630809096e034825a8d0316fc340481380ba204a57fc59b15fd2b6e07c8ada83cb1bd40f24b8980ca2e2229ec0150a7905f62de817c8d7b0e1c35e48e791ce0e7222ec06b08b92f3e2d08bce96e703c45b94a7d80e229f2582c071160911c61c7847097bf035c457418f89da063a4c8c2650b3a07ba300c60f13a6048422e83571321114e30084530bf12f7614886fc97b70a2419e824897030e3c0358b8095e71d4c088445d8b42098c1c78af308b90c5e2148316833301940cc4b8780ca2e1a22ec9d304c62f3c22e46ff80da10ac37f4bd988560ee25a1c06d1685201e518880707492e262df8b8897af104c57a4bcd8b9e0e4c1018add046e2f3253ec5bd14f92c162de8b0481cf1c543b287e501cd2f562d085b0860746f41814bd383be0784100823e979f0b4c13581f2957b13c420a8abc979b0fb40224bcb877620225e4c0fb1f752f1e07d8fbc978b03ec7e048d18b7223425e1c61d0d7745b415282970d761a6a525c61d149518ce166863295b3167456c46818d022cf234cc6d50d3103a614780e8978303ec7d9436986d21bc25dfc61f24011e3e16684ab0f1d2ef607d8eba927f24fc8f4804496a713c434a8b5308d92eee010815302992ee602b8ea4976f41a45dac0571e012ece3ca811296cb167c5b24bb184aa084a2bac59f0ae91d0e02f82ff0e852ebe2f1869c975b03ec7f44bab80be0f7a5d4c4f1125301744944ba795620af237fc3b50dfe0ee25d2c0fb1fc12e8e07d8fda974303ec7db4b9f87221a520bdc53502f52e762de83f4927f08ec49f4ab989562ae45434aa187262a825cdc2d505ba19a42c5446f84ca16ec2374a778b7a480a37fc839085629dc37f4b8d834e05ea5c3cb8717192e6607d8f9e972f03ec7cc4b9581f634025c9c64d0a66192a12dc04504b60c3410e4405880a023c5c8c4fd07dd2a862e78aa104062b740f881df05020d7c39e8044971f1cf401b45758cea19bc2ba83b8971b16ec0cc453d804214f25c4c199170f08f43f54b85886e09bc2fe85c49703098c2374b7f8c9e192417982aa92e716e44b94b7d844a2b7235dc6bb0536193a5bdc59f0b612de6151901a96eb0bec14c4b7385460a525b8c3b7046a19d25b7c24f16db0b1429f4b6b886a10940474b69897610d41dc4b65897610cc1dc4a7d8a1e0fca340c6810a1e29f25b1c0211c1d046e0078c9502361faa5b0c461012d2d7e12a8a5c95ff10dc13786f316be2bfc5404b5f886e09bc3798a81008e0ed25acc14505312d5e07d8f8e96ab12ac166865905fa2d4e3f1881e96a3008470c4b4390722d0a5a7c42b1072190a5a6c113027a11a25a5c025070915d61b1857496930f84198811d23a12d1e1668694968b12cc1db4b438dfe10ac1988a7723a12d06241846a85db0bb43464813882e204a59fd14315c52ce607f902e966f03ec7d44b3581f63e9a598c0fb1f892cae07f90de965303fc8104b2785fe084a591c0fb1f292c8607d8fd8963f03ec7f24b1d81fe41c258cc0290e931d244044b15a2a20f6a589c22d04212c4607f8ee6961f20248c486da8f2b1d3c3ca4b0d8676088232ec2cd0cb92c2624186da809f0eec0274ad9858a2b62583c4af059a0be2582c50f07e9013e06a804e96071e1c1084b0183e60ba40f74aff851e2baa57ec0e500952bee2768ace95f3080c3794af5a31a11a2579c2d103e518be31780bc95e312a48e5880895df129c1d34aeb83de07cc17482088f5b0b343d64ae98546044a572c00f07c205e40674adf80522b7a535ca6b009d229e568804a8d6f229c35b4ae3895200a41d44ae18c3617ea56fc4a9231a1b6a56dc029068a1b6a404c4a910112b6613281f295a7129c1d44ad1a3ea0584274804e951f0114547857d097d2b3625091d095970eec2098330958f12845364ac585e61a32561c25f03d92ac619b833515620e0419b833501d2027255fc0f7157b12a4014918e942b00a450a4ab9a2ea11a2559c3670ce12ac6051845b0139102e1ab8044880b10142054aaf83e626440f74a4186ae0d6429f4a3d840e07c24abcb53147604e44ab495996ae28f409c895892c723d4520813712c523d60a2813d11e92aae1b281ba8253072c0e4812895530d9c3774a9da30e053254cc26503dd1b6e07b86da92e710a41fa897307e129e6294853107e5142615082cd14f10b2e1d480e781ce11b20bec509059605f41fa4a918faa0f7253ec3130d7129ee2fa86788817102c0474a77823a0fd2539c34508d5206e02e881a924303e4490408980260222533c35705a91c4e2cf8712898f0174263494f80b6253a133c09504cd0be601482f883cb06fc0f2415980c60562401c0f1100527de03389f68d7b080c35e45fd8b3617f236cc3930db1175e1ac85d6891f0f1c247421780e6085a237c46f0a7d195e32b83f092a3015c4a8493d81de24f24d7c05d135d254e2278a668a5f017c297416f801e05ba239c01312a5070e2db81c287db09841f6437d88e614fa08dc05306f900ee08d803a8e3b1bdc38e4a6f893a0e6a467c5bb119d2096036882488cb) (packedGroup 6 0x15f41c481cd038e0b04389868d03be0b144c481e3094203343f68c1d032e11d41088a050f0e342c27f8c7488eb11d469947cd947e30e43d4803507060e3461d824900c613b43ad8791039a072404f83f707ba1f5438b81c3033a227c112856f038e1604107824f019a10f460e91d1094224ca1b8c6250c4630ea01ac035046200d461a82250afa15bc1c481cd038e07241c1838d06f630ec0348c1f019a033c2d1824f08260b54260895d03e229b40ed868b06e2187c32688db04910dc62b7857d09820dec1c482d5038e15dc0e5849f073a0fdc4ab83710f9a1d9e6ae8cfd0546368a3b1c069030d1d866668c67123a326a3a6c4a9095e36fa386cc6702a633f21b6c56f0b0210ec0e38c3706da2e0c09b8a5e8b6f291c008419798b21b4465c4035806a3104112857d0ade0e242bb838d06f60b540cb85a30a7e093c13885b712361c34260895d23a2127c209839d07ee0dc43e68d5d1b4e36546d1899f19f90dc66998d531a7a353c4cf8cf0832f0dec1c482d5006a3104112857d0ade16041c6843b098a1d841278271116a16dc38687670fda30d41c98029032e35746318cc51ade357c20b84af01ee0dc40178764832f1fb461a8393044a065c63e8d5319ca36fc10784a906e21e1c0178a14832f03d40148393039a071c0e582cd095e1d340cb8975115e1d8c383802d18b11d9e2be856f098a0dec1c482d50fda07340e38d591992363469b8d771af603d416684ab0ec6278a3b0c56f0b0210ec01a8c41186a0e4c1c687670ec216742db8ae08ecf15f42c083d10ade13141bd838905aa1d9c62c8cc519ca335416684af077a2dda3b3c767082e319c3f7c1291b2d1d9e2b78581087615f4262876706f60e2416a81291ac61d346e8476786f60e2416a8c630e9a31f23b0c56f0b0210ec1bd838905aa35646648d8d1a6e361c61b82cd04aa2c5a23acd4f123e33c20cbc3932286065c62c8023074e0ef466a41978726009c3f783a718ce0ef46cb41298afa15bc2c0839f077a10ec1e88196806b1fb461a83930afa15bc1c4858106f60b5401a8d5d18c633146b781290a7e358c21d84c51ab20f441de8417095e2f42094c39318c634cc0078225049e22d410781f10f0e076c27f812919e900d600787ed186a0e4c112857d0ade0e341bd80350ece0b343b08ccd1992168c29f8c4903e2093c13884c103b611d23b3c00f186a0e4c1128c7d1b1a354c2d1853f03e2093c10781db0f0e04a427f8d128ec3003c3f68c35072608942be856f071a0dec1668bdf0ec213043b381f303b6093c13884758252128407a847519e21b4463044758f66083c17d82ff0f0e28fc610847523752f7e1668025186a0e4c3f6803501ea08940e68c2f189234dc63287b305f60bfc51f8d910a1a018c6bd8c9909562f7a624c2cd01ea003c1c982250afa0e241c6837b0396168c29f91d103e2093c13885f50826076c094868b0caa278c678815318c1278e3d9820f05f61e1c51f915b13c519564bd89750caa25fa617c00f072635dc63385a314da07c41dd81f503b604a467e8c2f15370054456c7270e0d00d62be856f039a071c2c0839f0876131401a88ad082e369c16684af0ec522b62be856f073e13140e681cb108a1d3463e80631962035c42d8137115900d62be856f073e131400781cd0396316467282cd095e25d445786d1006a32e454d81db025130de6248d77186e361a624c417083a367a621c1390ec9291e1c1838d148d31062008c3a987f04f40a288f2945f27f42c78ce093eb071c0e489f5015a276a44ecb17113a02bc5174c3d9b76163c6d74c3b8ade0e0c2bb837b062a144451f4c3987060e345238400886f07340e38437019d10060e381c907060dec2004a4780c60922422c1c7108a291a462c1cd0392003c04f4485839a071c24288c4986f105420c8cc895832b041074c35871a0e0c1224c338ade071c0e48577030e06141898510986332e44948d0a985f14f467e44eb87060e342754c2d89522652615cc8d0b223282614c0ed01fe1fe440a891d18d1309e1088cc0832f07340e38196984b28fc611c38306f60c52610cd1709fe31fa44fc0f701de34021e1cd830b1a35fa0cbc1970786227c05c8882878707340e383c2983f15bc0e681c70b020334067826f087130766db8d3d140a334260dcc1912be28740474c19892e126c0474ae981e22ba211ac683046a2b140ef451d83be07840ff851c982f1a0c345436589ca07cc1b2804489bf137c0b04c1585ee0e9a609c1df07fe0782608c06d01a513960f8828303e5137e26f84e508f5049627281248dbb0a3c07546c183b6193a354c5450d261b7435486c08c0b019c008453590a621441068856832b065430285350739303e16a85a103dd117622e82d4981b019411e821c98170a245424c098a6a127a603c4ab08d130162d18aa0935b26b436d4c038db6273c4044c01866e0652246c48d17dd2ffe1a881b49767015c00c870688170b9c2054b5996b226524b1c5a112c5259e079848305462ecc5b9496384ba259a4abc96312ad0496092816097fb16fc35c44d18b76167426885f897f712ac254901c93d327a421f4bf98b42168c261407380e617043434bf7842a07825fac0730b82087a5f9d1e3029d2c360378b0d03092fc626184c109b60ed211bc1ff046d1e4e3c9884a846f08dc0ee4bef8c42)))))) (q (q (q (q (packedGroup 6 0x30dc1ed87d122da0b8c40b851105f6121414c8bd11ae50db6457836d01f601f21b6c1cd038e00b403c81c905b622bc007882b07161a8c192838907060e341bd81cb0fee0db41718a8e86db30dc2b78581087a072c422836d028a2222457c3010059222609c8970910701e40e481cd005a0b6c690801d19f92156016885500ca07240e682db0b6d21560e481cd005a0e3403c8383048a2cb2351c07913e607340e4802d05b601942dbc89501f630ca03ec07900fa317c00e8c5a80fb01e41c48383071a0dec00b801516b501e601681c9039a0b6c8d78b16805b1a8c3b1801900f201f401640798ec61a8c03c85b68ec7239465046a3985607240e58019003633b4692858f1a5a1274420460d8afa15dc312861d093d16de00c80130726316a03cc57d0ade0e240e681c703920dec0e588950b6e0b5426080788b6f2254009857d0ade07340e381c903961a8c2db859f097e01e644488af0272183403c88548d47072c0e480fb02561204597829b112a00142b78581058a0e4c6348c63052a1e743f186db08d211ac63284a109da474446d8763122204a421e45b78396072459780fb0256120414d88950026071c44181c30b6e1a8c46d818509da0bec1c98884915f07340e489fb00f222ba444c1cd038e07240e581450c5a01e4125488598d22b3c6314883871a0dec629895d00de09c40f9471389022c3a018c599238e162c2dc8128805b00b41cd84810732071c0e481cb00620e4c6368c5b112a12746348c6318f22d5463e888318ca167c43380fb165e1a8c14d8712910715f42b7839f095212fc4ee4031839a072c6438c55112a1fdc442402d838e072c441802d006223ea442c37b07120e0c1c68a750afa15bc25f8c9909522222433c5810aee29dc20840858546255a03ec57d0b020064009807d072a240c0e681c903961fdc4208c5a80fb07340e381c9010a219c03e89d8810b07340e3808500f22212481c39307a10bde17b814e911307340e381cb1112240c016839318a9314e07d818a93bb07340e381c9111201e44ee4c51839a071c1c58aec989f089c48e4c4da2d20f62519c0350fd5252e51981371295312642c88d701023086043885091af07340e481cb10b2235c041884c93ab07340e480a5013e019401a49318536266a471cc2113a921660e481cb11c607340e5893100fe2162617c22d19b130860e681c7039230844ec807f110930860e681c70392021c041886695db00840128c589453085406649d5839a071c0e48a2913aa020443e4a07804a015c0e681c9039602e40578c39184204cc6248850917707340e488bb15da01fc503494f804a015c0e481cb042630e44a787810266465c5928c4b010630ba625c1c90396235c0408930986b16e461a472995f635ea05dc02500ae07340e481cb0e521c9c8e287830e0e02ec1088c2102663126043884c98731c448a24c3580e20fc2617c07f11c530860e681c7039622140998858983b0a8c2d98dba97bf35cc1ee8bd1838e072427684f1030e03fc6af48178ade071c0e48577147e205c0c242c980de0b2241fc83f0e152c0e00e8348925724ac5814afb81fe2bea315c2650c552e0e013871096ef07340e48b2c912b03f444a49e3838e072403889e3030d2bee0e381c915f52dd607f850b0ec52c5e01a8b2c95f7142c03881868d1329b42d18688910707340e381cb110600cc42746898afa15bc2d8868895c30a7c6914ad58626143c51f46898d1213023f9c0590fe52a8e18c87a684d315bc0e681c70b02033c13480cc948f321c06b8cb8942322b4020426984d210e24f9ccbd003a32e23b1c1c703921d8a45eccb509e2327244ec4ed0691225e0e681c71139135643b8897010e22f223ac1cd038e072423a84d514222b5403f89f2942302b40588a5693eb1d6c276916307be104c23a49a187ee26824f1c50b0a1e16da4d5c393133f347c2c88d7e926716e42dd8c4091b7071c0e4806f030d22560e481cb092604aa447ccb9053e32f2436c0f9132a1c44276879d16ea28fa3f7c41516291f362768a3e8f53093410f4791a2862842389c185030e0bec57d46ab93560a5a351c06f0b6f071c0e4838306f630ec18a8071030904a609481c31881146600c87148253070c2cc8371006a07340e48b2d0b1607840078129187511d60e681c708ea14642db808710fa02e444745b7839a071c0e4886d0172219a28cc1c70392020c057808113a911d61e2808113e90f160e681c9112a021c43a41298b322b7409484b923a211ec2f686450cdd04a62c08577082215f45514035825200d40e185b7001e3102094c38d06f615bc2c083c5087211d41388c35072608942be83d10a321a8c1cc83f70d56281409446ab98ce1fbc6bb4519986a0e4c2c083c50ade10e423a85188253361c63a81291b951a8e1c6837b0ade16041e2843908ea09c461a839318c234dc0948d408a3316041c686170afa0f442b78439199a316466a8cdd19b233241de851888eb07340e38069019d0f1611281cd038e0e0c1c687910f9a0bec124830100c623141fb8475019e104c1e287a888eb11d43e6838306f60c5401a83710b4230d41c682490b161a8c0e18301118a15bc2c0843d04e20cc40f783950d8111d601a85a107060dec3e68c35071a0dc418a8249033a0c040e182e300c6162c35588c507ee0bec3c88393044a) (packedGroup 6 0x31d4415890680f300940e681c700f2332441d806903c6033203ec181109201f42608181832e01f40c081c9039a0b6c41c884303961fdc5768afb0b5906060e481cd05b620e442181cb0fee2bb457d802d132a278c1218d3d19a232745ca80d702a6217c28781811b860bfc42b419780fa2bec0e481cd005a072c0cb85350fee0d2c12185ad01ea11b42f58153068a24c459745eb805a26a22d6c02d1112357a236c2c500fa2bec29a8839032e0d2c45081cb039a1fdc12181c905b600b407a8995059a32746df80d70b3e07c40fa846d02a622b401e446d80fa14d41a5807115f607240e58345172a2cbc48b812a869720e40e481cd05b6002c3ad883d147e236c17d80fb122a15541a5846d058a1f9429f879f042a0a5c14d829f03c224622aacafb0392073416d8cd100aa327229ac07d032e130657d81c9039a0b6c26088c9016d065e0e681cb18a21fdc424407d839a072c0cb838f00fa12f60128aed0fee332203ec19700de16dc0e3807d039204541898a3f0eb60d1444f802d039a072c38384c10e4e1fdc2d1868904860eec36888e10a79065e03e802d039a071c0e4819700c201a43c5811518a6227c25e87150faa033c2098535132a0f7c6ca453587be3572260c02d1af626546ac44bd80d207340e381cb0042033c20984bd0fee307a25ecc690e32319a1a2c1cd039633e429a87f70042316a0cbc07d0392072c3f68197097a13046648cf91af6009407d812b09020d12260c7ed005a07340e587f715da130457687ed0392072c07d812b09020d146688c691b2a03ec0e581c902561274597829b005a0e241c182bf1abe03d4494899b1b6e0b340948dbe8a6b00b4260cd01132a33d225ec02d112a2a242868cf9197212e451f8cf5004a344c17d80f504a31c443ce8a86832f03bc3f6807d005a15f42b781971aee332469b8d59004a0e144ca87d51af60f7c5448c37038613120cbc1010fda00b40e681cb0fee2bb41288197198a26541668cd119ca12e45444251839607343fb80ef0fda00b41288d3b18c234cc3688929059a352c0e18d5284a3072c0e687f715da1fb401a84bd05f62ddc12844bd81de00b438a87d5020207340e384c101fe143429a84bd07be30e4058888a8a6b1c342f544c1805a03bc38392390486054c0a584bd1b2a26546ae44bd8e2a1f541ef80b91871094601687ed01de072c0e687f715da1c1c39387150faa1f9401a8a3f0a1a090c0a986d1058a09446ca8c9d13ea035c45a84018e1200f2128c02d132a35744d09162848700b4631899518d101f6016856f039a07242c081ad112a090c03e8d770876332467c802500ba03bc38a87d5106e0f7c1ee8c3707ee094401a80a519320ff46c142519b2201bc40b82fb0d3a1b4c25e407d835a225412880ff11b61d6c20080ef00de205c17d81cb039a1fdc576802d0e221e7403e8d5d150e0a5c6d3876709722f9a03ec89501fe236c3ad81cb039a1fdc26087cf0eb601f2200c06f102e0bec0e581cd0fee2bb40168cfd18b633d407a8c310e221e7456c829884a30e0c1bd85ad035a22541288cfd1a2e32e40e581cd0fee316c67887ed006a2bb45bb8c87148e10040c18535049e33d401680f505fe30e229ac02d039a071c0e589f50a6a1f545a58133110221fc106887c84a31fb401a81cb039a1fdc57681ad01fe22540778555199a1c342f5825116ee326a128c1cb039a1fdc63388950e1a00b406b885d0e0e12e4128872703fa00fa2f5c57d0ade07340e381c90b02072c0ac88e910be24dc03f8c9a8aab0e0c1bd85550b5b0c5451f455581de00b40e581cd0fee2bb43f687150faa06b403ec3df07ba0fdc209807c8a9b01fc641407d80fa4744128839c898300b4628870b08cf03bc3b4444b80d2307a121c231035b15f42b78389039a071c0e483830aee0e341bd81cb0a2228fc17d8855097e221448288e910be06b405380691876033c06684370b6e0eac10a86ef13262cb449b89c508960e6c03f83550a9a090c2408c87193632d453a85270f8506b644281cb039a15bc2be8855097e1fdc2bb851109820e240e381c915da06b466688a100a61fb402c8819030e16dc08d91af0fd625844478964835b07340e5885f038e24143fb86530ade0e242c0838d036606c405780ad134a25341d5843d1326176c2f585f5137e27148db88470aaa06b443d85ad12462704104866100610d1601680f7068a119a450c02d19a2222607b8348910b072c0e6856f0afa215425f87f70aee144451f82fb038e07241c1837b062a01bc2db8c510e1a22140a9888318d2318c4ef81370695221601681cd038e340467a899500ba0e2c65c488382a6040c082888490ab15bc2bb8511147e0bec1c481c703920e0c1bd81cb136a29945058137062a01bc2db885502a6040c0828b67110a0e4c15e48559a020d2c67a44c18afa15bc1c481c706f6072c26089b514ca04dc16a8b8a909326ac03c48459626360a030c061071e28ca415c60318e112160e381cb090a25e4450436d838e072c1b6894a8d47071c0e58849028a04f44864485838e072c4508145027a241a1b6c1c7039630fa03ec4b923a101e6014802118c900b60168063005a07240e682db13aa215403e81cb071a160430d836d0096078c3fb888306f60e2416a85a1058a01e41fb8005000615bc2bb882b183e1a8c5ea843b139a)) (q (packedGroup 6 0xf5a030c75b038e07240e681cb10be241447480a900ee021406e838b00c21e2a06ec1cd03961d6c42f81c7120a02a40e488e900ee0214029834b0fd902160e681c905b620e46414079838e072c0a2813d1209010e03c807d0086021407b80ef1af6225467c408580fa01e40218d5900f200b438a807d00f2010c3f2812b19f2040c6bb87d5094204d406e80851af6120c08c408599f20e240e3838306f6072c07f847b17ce18946c582c105aa021206ec07d00f2010c0958cf9005a1c3c3a980dd09422ba42358d8b1af603fc5f3413580fa01e4021812b19f200b4387875301ba1204574846b1b1612446bd412b8392072c44a80fb143635ea081c07d00f2010c0e481cb0e5211ac2408841090201f403c80430e5212ac6c680dd005a071c0e58cf90906362c081899b028a241452583e50739040e03e807900861ca42558d8d0906362c30e848101ba07240e5829b021a0a7c32788e91a3e143c0f081fb0739037603e8079008600b40e481cb026a04f46ac80dd0e521c544cd87e5053611ac240810b026233e206ec07d00f2010c09a810301ba356409e802d1aee16dc38a871119f21f943ea879d16e604666c591df073a27f4240846b1af504160e681c9235e267a06ec1cd0392037416d8b1681bb01f403c80431a6e04e409a802d07060e3464c80dd0e161e0c124807d00f2010c0e38d83045a0844516850f1b220bfc6ac40dd80fa04e409a8079008600b406e410380fa04e409a8079008600b4031806f00e2326406ec0351aee238c38a83f71521010e250802d039a07240e587f701ba003c031806f00e200d453691d10826010c09a813900fe238c1fb839502563134386407f805a45a40cb40438942474420980dd00e201bc01a806900c607340e381c90396010c4698905109e23c40c1807f11f2320c6488197041a111a021c4a123a2104c53683bb01ba01c4037803500c6072c0e687f7005a072409f8043109a214438a87070faa1c9c0cb803f010e0f64633404380d201c48e8841314da0eec037803500c6072c0e687f7005a040c0fa810518aa065c021872f0fa904160e581cd0fee16042bb8118820716040348071082601bc01a8063039607343fb857703ba040c08281198232104446b4119805a020403f8c4d0ec1041662a8ca103f23232081c035005a07240e588d5068a243a06ec4a101ba04d409c813d039607343fb8581071a168c53691d1023220e418b8617048607240e682db038e09ec07d810307c20e544ef888b14c604145238c5a820703ec57d8389038e07242bb837b23920e745ae860d0c5218f431f82d5147612144eb890b148a040c2e5871c848720e457d85a307120e0c2bb838d06f609c429f895d05aa29dc18a8a3f07c20fac1ce85b316b904668e88413039607343fb802d0ade071c2c08119087a0e2c01a80610e2a1f540cb88e307ee0f64629870c823347442d1838906f6090c29f81190b762e6a121c41304ca0b7a06ec4a10ade1604121827f01ba2b34209843d0b36046416fc5f1002200b41c481c707060dec0e580ed01f6310433b87150582070c3ea82d512ae0f7c3b341198b36072c0e687f707120e341bd853f15d604a416a40dd84fe090c250856f039a071c0e483830aee0e341bd82db15f60c5c13880dd0656061428780fb0dde0b7c08c82490d9e0d3a16fcafb07d60f8416f42ad875a0e6208cc4a1038e072c1dc82ad0b3e33442558ce481bb0bec57d81c9039a0b6c13f824303961fdc01681c7037a0e341bd82710656143c356811911da234c42688d90dea151409f80ad0e2a31646688ce917fe320c3f2883701ba128c34d881108d6147c38241198d5a0e341bd827105f607240e682db038e0e0c2c081cb0232092430b834f0686241c47888f3121a01fc2ef8ca8868704fc1a1434f8b020e3430b81cd03962184428886510a6218c2ef85cd1bad0d0e1c181c9039a0b6c1c6824906f609c401681cb068601fc496870b015a1e0c61343438392073416d802d190632440568c38865707240e682db038e0e0c1c681cb10be2414474894d049202b42a6893684ff090c0e581cd094200b42b78389038e06f40e483830b0215dc1c6837b06962b542e083170c2e1bbc536834f05f60d0c53488db10be241447489bf138a0e5407686cf089a09fc0a285470e221bec1aa89b123f6270c4bb879d0996148419582d50cc60a643ac8a4b1382358c33f8d6a869f12848e885c115f6071c0e48a3f030a0f8407d82df894229b41c481c7039215dc1bd81cb23f60e745ae860d0c5218f431f863905aa255c1a788dd12d625ec32a897f12fa133416f86930a450d3e25081c70392072c0a286a311a623f4521890b0cb60d3c19185250d510d2e250856f0b020d2c2d18b3d0772099421e434b8942072c0e687f70ade0e242c0838d06f6168c8e8843d126609941928aeb05aa114c3348030848707340e3838b039a071c0678413094216041c684370c2e20e405381cb0fee00b40e4803514da0eec0c0813f04860184475886112720d1638a807f0faa065a121c02d0e2a1c1c3ea8727005a0f7c6338d970b52010a0cbc3df193506060e381cb120e07340e381cb109e0724469803511e229b403f83270e4614842928901072a23f203cc07d039a071c0e580210286051c09d88f700f21fdc5768c6d00d2033c21b80cd0682) (q (packedGroup 6 0xc9c222851a816702e40188c991922311403c80ab001600b42b781cd038e06f40e48581039602cc57d8895006a10ec64d8c87082e03bc52b8a2b00fe221c4ed870b04ee0c9c28b91c5033602fc47f871b04a605541b940b3817200c464c80790afa15bc0e38581193a12fc25480870876326c20b8a5e810f02e464c84a901ee01e4055800b005a22740954031817201e4055857d0ade0e0c1c6803115f604ac25f84ed0492021a057c00b005a04cc09c87150f820e8a043c043001600b447180bb015e02dc0998c42806315f42b781cd037a07242c080350876238c0598475036606c461b80af0bb604fc09b80bb098a12fc329837100622254043889310d6224422085250cce19b444c84f50df2135c47786e0810f194c05d88e3027e04dc0e681bd0392021c43988ab064e078c333866d111a22fc46082e104ea1be41ad40878ca60e240e681bd03920e0c043887103c6199c336886910f213d415e82e104ea1be4370886f10960c843e240bb91c604fc09c81cd0392135205cc0790156002c01681cd038e07240e5839f0fee010c276818905f604ac08c80bb01ee04a405c8c3909da04ac01a88e3001600b463080d7027e04e409b886d1a6502e61cf804309da04ac01a88e3005a02ac00580f70e2a1f543888787049e02b405c8475027e04e409b886d1a66071c0e4839f008613b40c482fb001608446ae800b039a07241ed808701ba21da094c00b005a03dc0e381c9073e010c276818905f60e241bd8c9b192213c465a8c39049e0954654853f03860b5205dc119073e010c27681c70392062417d81cb039a1fdc03c80ab001600b405d8c9d1922315444a8c8701de054c49e870718721d74393824f04aa32a42cd853f03de0b140fa8541029102ee08c839f008613b40958035038e07240c482fb039607343fb80790156002c016856f071216041bd88e3017622544fe813518b6318463c80ef140e165c61c80b318be093c21e812905aa14fa09ac895073e010c276812b006a238c08c81c70392062417d80790156002c01680d7027e04cc0a98cf1026a30e209fc1cd0396216461088d6826b04641cf804309da04ac01a824f08ea071c0e4818907060dec18a80dd151102ee1cf804309da04ac01a88e3038e07240c482fb039607343fb80ab005a15bc2c08d3d18d2035c50380bb0166253c21e824f0b3607bc0fa9193008104661cf804309da04ac0e581cd0fee01e46418c5902360464668412b94fa309208dc0ab001600b407b87110f3a1e1c6238cc1038e0724276818905f606f4666803509de238c61c821104e60d445ff822b198a20443d5829705b20a6208cc1cd03962bec44a80351972054c62440ab839a072c01484bc80f3002c01681cd038e07240e58069015606240c382fb01da03fc066824f00f234f461c8029004235ec3fb8c6880f301a40e681c7039202ac0c380cd049e01e4076818905f6029c005802d0b020e3409587110232046c3ce84a10532307c1378145027a185c0c0412b80d201e40e681cb0042307c3fb8c63004201a40e681c7039202ac0c380cd049e03b40c482fb00f200d400581cb183e1fdc62a8c6111c605043dc411b838e072403480ab030e0734066824f01da062417d800b005a1c543f289130233002c0168c391a65040e07b80f51abd02de42c8083189502ce0e488bb078a020c04089ea815701e42768043073e112a03cc069001600b42be81c7039215dc5ba8a7d1186104c61284ed07d6010c0148079030a03b407d8715073a0e643e0849f0776292c03ec74d074501e653e8c228017071c0e4838306f6014c3ad8189030e002c462807910861e2c161831480f3071c0e480530eb6061c00588c500fa29a413488188017002c02981c7039a0334131800b02061024029875b038e07240c381cd019a033c1a083e3086215bc07f857d00fa12fc0c4838907060dec18a86df05aa12145008057194232943018ca88017002c3f684091085002e0e381c900a61d6c0c3800b0f1a046a005c07d0392014c3ad856f039a1604005809d103220d42e0843f04ca087a005c56f038e0724029875b030e03fc2be807d097e062417d800b039a072c10c821500f210242aa80b7095202cc14c878904960db40558c82816712a4005800700a61e7c1654079838e07243ad8189062607ec10a821900fa014c0c380fb0ade0e241c18581071a0dec03c843b103208f430d82bd02320b5446787d70dde01740598a4b0ece2ad208cc1c70392014c3ad818707120e0c07d82bd0ade03fc2be807d097e072c4ab888f01660db444b410380fa014c13487b080fb071c02981cd00fa033c066842b04c61ec206ec3ab073101f60e381c900a61d6c0c3807d118a2064534884280fb03740e581cd0fee071c0e4875b03120e241c6837b00fa00d440c823d042a0824607853e80fb01f4204876281bb01f40e48053039a02743b1407d80aa232a03cc7b10626014c6d5805d00b207340e381c9062632d46748a291659018607f81031729010e03e804300161d6c51f82fb00f2037414c80608207054c6344061838e072402180530eb6061c07d807d039a072c6ac8cf50fee01840a98c6281bb01f4021875b038e0724029818701fe03ec51f82fb094207340e5879d22b60f0c3fb80610272277c44580771106321c8e882db013e104c386808587ee) (packedGroup 6 0x36205cc00b07fd02de005866a8167002c2eb40af8016182a056c00b091d02ae00586428143002c1be409d8016195a01bc00b006d023e0058166810f002c091408380160282040c00b02b901fe005808e808b002c0224079878e100c1cc4061801601b41d984d907e9010e27886be806b01b445b40318132269a016c069037224d2005c5810392071c0e6856f0afa00b4005803100c6027c1fb8083010e010c07f815909da1c543ea83dd0062018c0e681c9013e0fdc16d809d006a071c0218115005a021c041800b01fe1c543ea807f0e221e740c282fb0b6e08f467e87c91a41010e04381c9039a00c416d8063013a00d4041809f07ee002c01687150faa010c03f8313147e13b41ee8d5c8087018404080790106002c01680870e221e74030886d053212a417d87cd008501e60e481cd00620b6c031809d006a020c04f83f7038e0b14149807900860414276853f042a0622040c1c9039a00c416d8063013a00d4041800b005a021c388879d00c216dc1c4823d12c2071c0e5899b052e23d404040878392073401882db00c6027401a81c7071602aa030c1c9039a00c416d8063013a00d411e87c680630184038857700621604208406180c2020e23388950205020617d889d147d01e61cf856f0b021184134843b0b6e15f425f84a9005a00a400587150faa1c443ce81c70392072c03c8313035a01fc56d886d052e18b40868cfd09e2345a03fc00b00fd01e6005802d039a071c51f8a51114613b45ac8cc480c315dc0188581082201e4014803107ee07340e381c915f6018417d8a3f030a13b42878ae5010e02046e182ff1a7a110c11284eb072630a203ec41315c5018657d80790052002c01687110f3a01842e0807d1496020c6af8a871b7d020e57d874d0b8200b4014800b01cd01f657d802d0052002c38a87c10afa071c0e48577187a12a404084ed030e20d407d8413093e07f41d14061805a01e4014800b0e2a1f0438887870ec601f4030800b07060dec18a8b050b7a104c36f87751aa62c4c6ee406195f601e40148763006207340e381c9039628fc0c284ed15ca02043fc8c6900c2035c42b407d8ade0e7c2be8afb097e00a41c481cd038e0e0c1bd81cb0726013400883bb01f60af403e8c25062a13b44ac8081010e2b845ca407d95f600a458285bd08261b7c03e407980620fdc0e681c70392010c276818905f601e401080ab019e0334209824f010620941e14083839a071c1c5800b0396307c3fb8c6715ce318203cc0310b0215dc03c841080ff2f7c6ae4079838e072402184ed03121d8c01883f7001600b40e681cb0e221c2c3ce8735238a01e461288350b82104c03f87f7104a020c6318cc508e6035c112862e81070bec14c8297058a0a6c0e581cd0fee0e241c685a303e214fc5fb820880ff071c0e4804309da062417d856f039a16046ac8299058a0c941c5843e80f3002c01687110f0e071c0e4804309da062417d8763062601e44228d3680f32c14005802d0e221e740188763039a071c412842900f234cc5438d530b3e219a03cc00b005a1c443c38211185e002c01687110f0e30e41088255045a375a018c0790106010c01480af00622bec0408814806300c403c806f039a071c64d80ad186601fc1c58c82815b01e464d8083008600a41cf803100de03fc13480ad190502be0418043005201e4018806f038e07240c380ff01023272041c079006201bc0e381c909da06240c38a69062603fc45e8c9a80f300c40e681c7071601e2040c4a9001600b44ca808680f301e4005802d015602046628cd10106071c0e484ed031229a41898ccd09e233a2040c0ab00f2040c037800b005a07340e381c9039602041e985b70e221c1c3ce8727015a010c276818905f60c4c05784f11ae6345c6c88a870fee37b414c8c7f0b3e0b1406b8153080102be0e381c9008613b40c482fb00de01e41e98c33020607340e58d7b1abe2e543fb8a8718d2018414b8dbf01ae0a8c09f8dbb0432292a056c02d0206002c38a87c1082e1df2040c0ab001600b4040831314fa28fc6ca8d5d09da020e6168042810302ac081806f001600b40e381c90102010c2768189030e29a417d80fb1aee3574388879d052e0a645438767058a369c525821b0a7d02060558103001600b438a87e5010213b45348d951aba0e74254899881030e7c055856f0b0202042bf85c1082610fc04180878016357c25485ac810700b4081800b0eca07240e5874d09521664041829b183a2cbc68040838206002c0168ad9133502066ca84a9035901e6037800b005a071c0e48afb112a03fc46d818509da0bec021802908ce1c4438a838f0f3a1f5403c808100fe0a5c4fe876680ff03fc46d84ed008600a4005802d112a119c38a87d500fd0206021800b1aba01fe20b83de80f303fc46d84ed008600a444a8afb001600b46628ccd197203c438a87d507ba0ff466c403180f202e40188c8300fe28bc66a407f999202ac005802d0afa15bc66884bf01ee12a438a87d500fe04ac27688a080ff33040e48035199a046c05d9163010602044f64031817201e40168031193202cc03f8c9d01ee12a404384c7193501fe64c8c91188a02ac005802d0ade07340e381c90b02072c57d88950876326c643841701de01fc388871509da1e1c3ea818915760bec61c8211015a216c43a80af02ae)))) (q (q (packedGroup 6 0x16d62d181ee8b5b141423245a58d8e10421d5c427083e06141d580ad0739166611086b30a6e249a2c0ceeb0b1a3ba22bec00f036115de12a89ef101a28c22b7c017133915964bf8145121915762b48571156d155e21685f68aab3e542c78f9a8a9b163481145479da2163476743e58a8e0f9483d45478b2a15162c68ff48a8315ac2bc84be8a6b0fdc3be4529803237da292c40300fd148e20e8ade8a4303dc55e451f81fe244228ec49117dd146e0148a608a2f13940f9873d068513ae19685a314821394275447d88fe11f425a848b00fd13d62038403084e02b42cf8b4500fd13ae39e804489b3162432644d78b0e193213fc59f04fd13561e3807e899b114422f80ce899712cc53644c588420fc2260c55f01962aaa25ec3bb135912de1dd8724895b019c170448f807e1216393875087b729b41ed8330837329b40dc833088f7126c0964475894e11a2237c2cf0ead11b637582d309b9119e2c3832688ab13b440944539c8a164c72442dd84da0b741b181f288970014001844785fe28820f6c5a104020b440f64445883a0e22221c5931cd511062c68e54887b1074403443b85aa0dd416042e587721ad4172443780ba12b2205c2c5133501ee03d80bc86e7167c25c847f08f60c861dc89690aa214a4390807e84eb09d4190837281730d6405c4167865a059a202c551089e01fa200c0f70e0d0ffe2ab808e87eb163c84341f9869e07e42489070853b0ef429e41f981da120482f81f920c600a425486db0fba1f948a192390f4a1e7c83d829d15be16742d090852112106c20e82cd15722d1c0a78aa305290a76014898f1caa2a841f241f9a0be12747d485a3053a0f2c0fc8e5487cb16447fb43938a7a39521a7d0870b1e41ea14ec3b503720eda0fcc015004200ac07681f905360a8c14f90871fee077c0fa907b069e0e4c29e872b0e4e45ec1f287070db611a416282cd20c6128484485a323a2187414e89690cf2157408c439387760ef41cc839320c50f9600a815300421d4c3ae916d22f604440a4829908d606440d782fb13010d3e0fc829b053e3fdc0ef81f5002a054c01080ed09020e6c1dd853d0e561c9c3ae8707069e422425582cd029907e658e905f166e03b41fa81f503f20ffc7fb829507ca0cac3cb84810736418c8a18bca87eb2cdc00a8b1d20be0fd40768401069e4224166837c88032fa43a8874f0e4e1f6c29e86db08d20eec5639062869f00ac58e8b3709020e6c1dd853d059e1edc14e880920c50a761cd839d08ae168450e840120d60a748c18407069e3d4a200c05d00b23d4c7708b6912be01fa1bec0ed052a0f943cb84810e4e0df21ffc2c5059a07c42d0908883f307e483d43f582a60084076870f001a266c3a982cf058a0b340899089090216840f881f506fb0e6c1dd853c853b395400f80a7000601547708b1d166e417c2048a7d053a0b1416690890b4207c40f981f502a603b4007839d073212041dd837d0a7a027c395819115e50a76770840902a603b40078d4712ce421c3929183077612041f2829b053e0a747fb81df03c20b8404e81f50a6641ec84285890a7a192c395872d0cf61d4c3ae917b0ffe16d4088814d029211ac30484a30a350f9614a879517d10f8e12e81ea87c3016c5d843dd81de07840ee829b03ea2fa44e7853c87b7155c1d543d98eea20cc54340df93de107441380de83d3077c02881250735061e0f48186878b168c0f843c385a20b4c08143b383c217741418342875b25a45f2807e87570e641cd844f03090e4e1988a6d089e02ea1c7c06f0442087c186830704b201121c6c493142d02061dc896901010e263ba84af0f7a0e445a3438381ee1dba1bec2850d85095e8db879304ad0dee1ba838104e10dc6163828106ea09c21b6c41900ba28da1b2c3670dd90d6e1ab80b886ab2aec02f916883830cbc022830f0491058e0e085270e7e058a1a8c4e30c821a32018c45b00610d3e22b83d100fe04a4016434b8c4a12dc23f434580e21f621a1c32d06b201121a0c5a30bfa07ca195c5a3064f07bc0f881df03ba061e1af8186827f01bc09f43178b822c1459e850f0626159218ac237008a0c3403942e5a30605f423242e18b72102404e42df88aa1b7216dc7ad150d0b0e27880f905fe18d423587df0f0620c45d782128527139c228807e84ff12ec1dc426988be0e6212dc45b0731094e37d827d0f55092e0c2839a848712d403f423f844e006c8cd8a9684573e5c1168eac84373f2c14f909e843303e414b421587020e1c160420d85e247d207ec0fd0926002a103c5a323a225a42a8807e83fb16fc2dd86ee839b0c1c58641cb8472096410e41c981e61e5c3ee8986838f460c3b9848117ad06f61028207008906e62ab8399089e023a0d9c2c511bd06c63108491001506b62de86fe833303e402e84170a75002e005847a832f0e741cd83f70b49047600780d08017002c08e418780162e3a0c2c00b1831060e005851c8303002c60d4073801601ca0bec00b09b1059e005840a82bb002c6094159801627a20abc00b06c905560058bd28283002c49f413f801611ba09bc00b080904d6005825a8267002c0cc412b80162d22094c00b16d5048e005817c8237002c4b941198016268a08ac00b0d09043600589f6820b002c3804103801608fa073c00b0d0d037600588e681b3002c17240bb8016) (packedGroup 6 0xbfc3af81c91fea05345a780251e8519ae8028b2301da2f84820841b076a10ac21385cd09ea3d0c04183cb073a29a4721848102323fd400a84cf054640fa1dac561001e0ed413f80ad172201fa334c1c9029919862de86768cb70ff4116891c8c030f2425883b68bb3005472345778e822c922b1c05f00b63d5a2b0c3c916890bae17a82ea8abb07cc5808aeb0ab30de416a420986ee0822197c32f0311152e02a80190e1d149e25582cd029d066e209819a874f10641d344e389061162268cb6d11bd133e012805b070a1c3c4cd87e50ea62d3222cc93d0ea60b62158c2d10229083602f8b2682cb059410682b123aa0e6a0bfc5c1106a16bc0bf8120887b192c32784e3151510ee17e917504e9108e2d183ff925e0f2c20d83ff0769106e4a986b486a703e43c7425786a6095a161c05f058508fe02b823e880b00a45f643a981de133a1d3c05b0aed0da6013843c85bb167416e435b85ce10ea030c42b00c100b62b5802c869b01ac300432381ee2c62170c0f715e1037e02d80de85b303bc5f4427981ee2ae213bcaf90db109d607c829484b715740a0425980b627ba0e5c0650395094e1ab879a83ef166c21141bf84b213420dac59d0cb50666174835a828314ac20240e98ac20da2067c59f16d101de11b8140807b19d42ac86708073117c02380e8806303ec0184033801e034c067803904b62522018c0770fba48e40768023095200cc0d7814b02a6053c16287e500621c548a1898f007a06643078eb900ae3e9a0ccc5a11fbe0b345e0403d83321f7491c80ed004612a401981af0296054c8a1898f007a16747ed841d1e6100f63ee9143004612a44c787e501da00c438a8033247206bc0a5815300ee20241dd803c83332cfc3ee40eb8b2a3f1a054c5c10ee501de3ee923901da008c2548033035e052c0a9814f058a1f940188715228601dc1d3407d82f2119203bc7dd2286008c4c783bb0e4a01dc7ed913d1f8901de2ce865b0b8a0b843304033804612a43ee91430d5e00ca01cc00f099a24d2019c07d00721f748a180230952263c015800f073201dc2ce83a91fb644f420e8fc500663cc203bc39b090201f401c80230fca03b401887150fba450c254898f00ee1c9405482e10cc2196c075805d0a463f22075cf35227a3cba054c72500ea01f401c80230fca03b401887150fba450c254898f0056029c2d7819b0cd244f40754077873200ac007803d01a6033c22d8948807b0e6c24082e10cc2196c79880550a463af201cc0230fca03b401887150fba450c254898f0fb61d3c91c872708c2003c0a9814d02960b141a6879107760e6c1cc8199090204445f482d9064600e40f881f5007a03540548076807306fc8a18023131e1c9c007859d17f20ea405a854b036a204401c803d01aa01de03b80cf1d5100e601581f50072094c0f581f7129229fc46341f788b2116c463419980ea1f7491c8023095203b40a9814d058a052c3f280310e2a450c4c787db0e9e1c9c1cd83990e4a12041fb8be9053606642ce819b0cb607c40f981f5007a02a4335829f0b2a3d5c02f8f528333054c01880ed0fb61d3c0888be906461f7491c80230952053416c87e50e2a052c1a681bf0fbe1fc43939143073e003c336913d075202d420d81b503321ddc40887790ac6149c41687ab03ee00f406a827904ee033c2ec8f6c83ef1eac14d81f504a609d40fb81df0bb218e2336c29b2286008c4c787270cda00f40fa81df128e4452336c00f01aa02a40678f7a80fb1f748a1807c8cd717141368f6b02aa017c79c46699f56017c7e442e180b6017c02b82e11e5d1986795805d00aa3e8c3928eae8cb7003c19282650c5616ec0f78b0106b6088a0cdc00f04de034a0ccc7db0e9e1f7491c815302222fa40a6814b06460d340da876b033500ce06980cf0e4a100c4a440318fba450c01184a9131e48e401580ed002a004c0cc8661227a0ea44048413083a0eec019814b035e00c4075c00f0732196c06980cf04ba116c07587251f8900c63ee84a9247203b40119143033219844048033029606bc1dd83a9227a004c00b898f00561074209839f001e0e6c1cc8a6f122e196c06980cf050a116c01880eb03c21c9431c86638b2640a232dcf6b0e4a3aa2170c7251d35066600b80150fba450c01184a9131e2c8c07d87dd2286008c254898f002a004c3f2879f01da003c75c8bc1170e0b8432d8b351f8a3f7c0e18fe111be066416285c51e61198600a87dd2286008c254898f1745196e91c914300460e9c16680330299195e0a980ed0e4e48e429e88e1029919561fe805909e245aa321c20905d214fa2ebc5d7044e08a4755422f844e08bc7a9463d883a105c8794639a08a409420a90168c170a8c305462f8b2e4192316c05f1581185e259807e8c1b165474240e18542424c0708ffe8c170a7c826460982321922115c22b044e08a475d45fda12a12a485542a18bfa0a7c1508fbe8bfb2de47c745f58b2a417a2f8c4ed22ad0d661b383590d61058e2c88ea8806f0d9c01b41478b2243120a1c6f702c504ee0a38143027623da2f5c50700fd107e2a884fb083e01fa239c22d08e5177e23e85018a0201fa168c2d305a201122ebce9d045a3d122e6c3ff076d04961788124861f0c3c02245578ad616e42ab45cb806209a436e45b785ea47d2267c4af0042054c1de84cf14c1)) (q (packedGroup 6 0x3fc0d18172891b13e424646b5a00a168c0a087f68877070c80642fd8956041e000880308760bf40838a9c884b109435a4837802a38ea1d0c3a109022b7a419c58f205119a63de91430eba19a2085c9a9021627fa416c7e3180520ae02f80591dbd20a62c6909a8f7f1efc8ad8535882a14d44144827803a005c71446b181d21ac2412c4a9103f03e436c481981ee12a436c481781e63eba396c72d101120562ca8fb49027164483e418f835e063a3bbc01b0eed20462c8877889e71064279480d9eb6163c7af48078b1a3ea23ffc59120d11fe63dd878304b11fde2cb90b28fe344541ea911e8fdb163c78047eb8b2243ba3edc59121311f5e2ca859721e91f4e2ca8e728f63165c3d847cd8b223cc23b5c5970ed51f262c88f6a8f8f164487547c5877601023e1c59121811ec62c890fc8edb004c549466d8eda40ba065c50f14fa2c1418b8313167a1dc4065809b031119ae0418724889f164433543178a1e0c4c59e87710cda0c5c1b386b286bb1644830433394fa2c1421380ad080e113c28785bd0b9a0edc1cd858702320d7419946a780b61a9a3cac79520811ade722858d1c8517262e49016883f1adc20f47ad9e8616347a247ab885237d400a8eac8f3716347cb47958b1a41223c9c58d202d15162a28ff68f23070c804478f8236162a3c6c58d200d1e2e2c7901a883f149420f47899d9200647c7477d8b22165478842938b220a4a3bcc595215d1dde2c88ee88eeb165c83f476f8b2241ba3b5c5911ef919ae2ca8f78898b1024262866a8ed3165c2ca90d880cf019c3b147678b22423a3b1c72508121dcc0418a4c839316443b1406780ce1c948c1877314b207223b1c59521991ade213850310690d76378837506ba1ada3b0c59521491d7e2c88f708be32f9c2f8851c8e8b03cc58142e993a6183c131806b05d2157416a83610e8a09320dfc1bf06491d6e24e8a6f073a0eec1fb8b148be312842f84759882a2bd424083a08087010c40782e08eaf12ac2bd475189e21fd21a4c7f509760d223a6cb8517ba1bca3a0c4bb0af51cfe17f85f980be1d0c4a08c38846716ec54c832504ca2f7411985f88e5f0b3407a872e8e670b34397c02513351b8e3e98baa8d3f10541d246098c3a162c4c486e30d3e18222a9c55305d91cb6552853c896b03dc6034009882a00220a0c4b5028106fe132859d084608cc2da81bf0c851ca615d8a6f23aa0c72391c7db0e9e0b6233ac5a1011f19d401e854105ca023a390cb9f0f790a4614886948e3b16841688045156614fa25dc4131599012615d8a6f00920c721dbc59f076e106c25d808e8db327fc4e7874689731e742844405859a03d4202447785460df20a0c47713fa18040a083b8896b12e425a84b109221b64356807e8e3703bc5dd43738c4a0dca38cc0f314051c360798b4089f7140c27d839b0bf70f3c2fd470987360fdc1dd87ee8e0b24ec1a4404d94d601320beca5b02fa43ac20b90ce82fb107420c90c081a706dc06940dd82fa0372320c64107351c061138a948dff07540eb844a8df70f3c0bf46f78b2242da353c255187119be0138ad28adb017c10942ed8cde0bb433c42c18582029619b80a4884315b405e417f884205fa345c399073a2a8427083d08c93159c2b4849e8a5715fc0418a68872f0f241cb4501873603fc2958457072a0f24280847885e7161c26b868b06fe0bcc35344d78b0e135c37b86488a5714ac298847883f707ec367833903c11bde19c86ce8deb085419ac335049111de248862108ed1bb614489088dd7036c30246e182b60e7236cc62116fe14dc4fe46cb9cea054c7e546bf8d7e01fa361c40d07311afe245895e88df2eec237853c8523207c3af8bba850f186c14382910b691abe39986b28d5b0f1c1cd46178976185a2fdc3cd00fd14962038524883f15fc20f8a68898b01b426245f78c4a03f22ebcf53003e3952259c0551dbd10a600c801b002638821d8ced50b1e3b3a1b2c3650bed0d1621483450d5a175c214859b0b7214ac2828079015a01fc2fb83b109660d961b286ed0bf60de451c45578aa6155a356c4291869175e2148b04845f175c74f822f1e711aa62c891008d4700a407787108d37003c0228ab102a909361af835706f20dd4126821c8d2707fc10080448cfb07fc10081550bc70adc02242578bc6095a2f6c61f0d92192a044c0d7003e0222149c59521f104364b68a6d23a22d9430e8a4b021a17b4168866f056e0a4c36584990c9d0f8e3dd87df18050a1602d8b82833f049c2ff40c180ba1c42040c0810cdd0146028804b01820a140cf4205840a0f8a119c2330cfa0ee2344c0f70a75048e03880ff02451a1e25382ca8d0b124c0cb445597ce14742508454829f12a40a7467f83ea093c2da434385de0d0a33dc099141d19b619e89e6897f01a406943eb8b8202a4210866a85cb136c25f42ad88262a7a0dec1bd03dd05ee20c825515ad043629f859f14f6474206dc00f0812460c392810d01b60abc1568721078e10ac213817b00fd0436086858507d60b92335c00f23061c943b981c994f213840bfc42f00fd046e59c8585023603b400790151646401425480290596071c76780190e2a015c02a8ff51e861684820817f0242104c17d83d882372ce42d18b23200a19ac25582cd123e40fc007811b207a03b433090430daa2d1c16d881f0f4a) (q (packedGroup 6 0x127406b8f7c90a716445a846bb80c6103c5c6467f890212ea0dfc1bf0b22165488c452f8b0e1aea25dd1df073906fe33f860d10ae165c25d85910a5e1fc442b886d037e179616684ab052114be42b80f900ba179225dc8690cfe215c2c8859510d614bc7f08f3109762bfc7ed452f90a6314c1138f811efa13c417f849d143e14ba435cfd9075e314c7a841bf90d60ba40df8f7a90db420c1748f8090d3168c33f860d002e215c07c801f10d21cfc2c88fe1224a12740ce839d1e320fdc627486990ae03e4306867f002e16542d187050b2213c483d83af1fc1214e0ce8c531d511fc602f89f88cff19fc2c885970b2a1fc402e805f0b4641ec1748bbf1ef91fc630689f910ad08fe07c823f16de266a33fc60d0b22165c2ca8869075e41ec02f83db077616542cb8591002e215c07c819d18a61fc44298f7d01ae007c11f867f14211fc62d189831ef23c4436287f090d73d4457f907c90d3168c0208fdd177e3f6404b8fa68c1b108c2c8860c90cf03a4359470580ba007c371c7050fe912ee07c82ff09751b1612a801f047d12ee27886d50d8a12ec371486592aa40c2060c01f0181218e08c895e90c316fc5c0485f860e087242ed05d10b7163482f480390063d4242cd06f0b1a41c242bc0410ee30a4c336412f857604ba358cbc30fa107361898b3d0ee216fc4f381cd0d921ac242ac7870f3a1346268820c8e9b3b1474e8a8d1da5139e2c690e085db139c176874d0d1906360d4818c849b01ac131860f1602093416a48539e2a165c76748518f46213e81d8593207d0ba6174884f17010ba62d182e8909f1614035826313a6183c6028b0105aa29041b08c0d11360b7c066484da09a163c81e484b844a0f723a1c0150e85212688a858f2251171e2699054808308c402044f98b8e13e21face5d0b1a397a032c3f500ca41ea1fac58d07e913de12784f70a7d211e7bf87758b1a3e1a16dc6d505b5010628f80408e9b0ddc377419f833e1de2179c2eb23a501063a682f300822112179c77501fe0bca422c8450b1e164c8744845a1da163487a484398721e74268c24f09a11e8e2c687a28bcb00742f2483b8b2243c241bc8332045094607a82ff00b6009412847ab804a1a9e17f86a6841313941e2820914e111f623e801500323812361c3c70d8518863108015003237e2310ce2500263ac2248c4911c4a005c7c64491803a20da23ecebd002638c222dc7ab0852005c00e8df28893163c77142af837611241ba815682e705cc707801d1c1905ce00b80151e51050672e80131dd101363108491001703fc005404180820f2c1ff89f1055e161c2498489009a116c23e404185c601042d1814102e620ea420c8411c12006471a484180260054760483b9076210400c8e010b1e381a420ce2d0b1e38ca41dc013002a20ea41ece4b002a3e7241dcebf0b1e3ae241ccffb0b1e3fd2405ca191f0a163c7bc48038b1a3d4a3fbc58d217104be3bc812e8f8b03bc3d4cfb50b1a3eca3bcc1df18160782246c48d0caf1634459448d8cae42ba179c49102822f9c24682f28c03016474e437386e61de4802450186e64012269c5910b2a165c88b44b189a61ea21d3cf330da2386a12fc05900ba017c74f41bd808a097c0de42f389620bca121c22d074d010612180410a02168c0b981410b1e03bc7dc45018486010407781731f65090e07a804082e7168c30083ff07b6124c59d83c702e6090c280404180821d362d186270e9902c63f983fd018e02c44a8474d8c0206e41e3847c80cb164c83f40418eea010403285a302821cce2c6858f1f09019602085a302823df42c98f788083009402e85a3001a0b3c03280410282163432bc58f21750dce2c78591201501062d1837306560ffc0dc81f51cba0eec02080d705c63ba2032c5a300ca050416487330b1a195a399c58d0b461cfc1fa46578b1e44c22e3c58f0b223fea032c5a306e6050439980650467164c89240658e66017400682cf0e2a1f5406085a30e7e171c0328aa10cad019611980648b8f202c20c84f30fe61d3436a85c68e9b0b8c78b40658b460cac1ff81b903ea080474383bb0072010406b8f1300ca08f48d780110076078232bc6571ca60cac0dc80d703ea1f12399c5a31542017400682cf0e2a1f5488d8e850e7e0cac0dc907b03ea0eec01c82330082445406b84f31e220fdc11e8b328caf0b8c76f45998f3a1e1c2cc45e5853e1cca2efc2ff02f5171e2e385e48b330bfc46641338b1204ca2b0c191022108ce2d18232852303bc14845498b3e2dc20b9c57102e50bf607b82fc820f03dc0834333868a0cca237c0ef08dd14ae295839884af152412b452781ee149a1dac59f076911b62d0846c8a6f100c1ce41fb8a6e07ea289c5a30e9901260248be28643168c19043438b3e15820cfc337033d0a0e1418342875b03ec1d645098042195a25cc5bf0b3111b61bb846c88fb03fc23e43738a120dcc07680f50a2641721b9c5a302820dcc3fb900486e7168c0a080ff06e6144c2ef84b88eeb03fc1b945df804a3d4225ccf511fea420483f80c1097113e63ba8ff488fb177c27c847c8d6b093c8b684d08a131ad428485a320863d0c17f802501ea17e2380c02516c5142635a80ff06e6168c180814101ea14240128f7f1f023aa416687008a13017c07a87110e7e1e7489385092249123607f848c82e7) (packedGroup 6 0x40447f890011e7e40b421186a7003e38fa126c66d03a2093421186eb0cda09e4096854505ca163418642e59e8a0b94722430d9e86390c172c01f0d4d09e67fe8f4b1f3e393476c8255003e1474825424d9ffe407c7f787ab1e7901862c28060838f071c402421f8d6a1c3a0e3c1d1038e16245a185c8838f062c33681d1047e071c375842f23061c947ff90131fde405c24082e505fe09e480e85a1179e1bbc33c82c511be1e743f1846b09da11944a981191419071e2e4842b00f2108c2d191d1005a0ed45f840cb838e3932035c26300d6032c25841d1801203fc0d888508243017430040cb82420c340358263043e0e1c144845d03d501ee390913c80130744096800900f6032c18b85bf07121b7c126438980f60c5c007802907c612a44c687cf0ffa0fdc402841507ae13b41898b3d049e17a436984b90c3e2ff218bc771100a148411f40cb8196002210bc4fb080e0f3c19140cb80f6032c2e0821714961e8a10bc0cb00f617043c7861d109d032e10b807b019614ac2048316842f085c1c49037207211147a043898f5a1e5420e8ae3095200a407682cd071219a45cc421780f60fac2e0800f04c6048410b8177019900263b883d901ea002403d83e917aa201401485210b8e01747a5443780263b2a1f4c07b0b820f9e525885087b317cc03d42f980b2004c3fa418f80aa198a004c07b103e00240c7824d8d1e03d4014820b206e408416684af082a1f2c1f382f907b21eec3de82fb0f9e45b41c882950cbe18c418c86d30dae40d430f8bfd09da10dc3d3418f81ea00a40c7902b0b8e01641808ed6831f063c2f9824c831f0f6417d806f031d093620a841d1e7d063e07a8abf031e2c1a004c00920720fa481b40098012415c290902a801320cc004824d0b0a048417d82db07b21054816483381ea00a420e8389205a01742e3424da28e093240fc27b00f5203e127822517e91ed631a81978902065a3acc4a7103d00260048f3e8e8f039471f42db895e0b6a389c0f701ea400a362c2ff05b519b62d6900301e63e3203dc07b03a1010e25480f709e2010a31cc45506e501ee03d812c8afb1f043ea881a801300247a5455580be171a165c4a70eb101ee03d82cb0aaa03fc014857c8be31c543e087d50a6915f641c8ff10be20c0431c45558afa0b2c02f80ff005217c407f805f0cda155418080f10d8a1c2620a84948d8b00641d8466d89261c241ce457d859601ec81180ff0afa00420d9c1b303e515f62be88328cc7004c41f463980b23b122e3c4a90eb1125602f8355101e27821f4d02107ab10541c443a180ae3b2a165c3e505962194165807b0e8e198c02f8383882a0e82165c66d059601ec1cf8383204a18e402f83a189520e821c1c3830b420f521c1c54d00be1ed412781f3058a00a420a875b0b1a3e54254810707050f562a683d507d110a61fe842906a90b2e03d85c30ee212542e38713059512565258771047e0b2c43483e98b1a4102165c5212049071e00a8f9e80f701ec0e8411b80ae1e34009919a80f704b41f288510236142c818807b0a323b4203dd03101ea40ec02b83e9209616f45259049094e030c72281c71f2e127453784fb073a0eec1e784070596000457787bb238a1e0c1918f45083a095403d8258864701b40bf8b9c859729bc1dd8322838f015c25380c31c8a19842de82cb001e071c52c8f45091e13ec362448f892a126408c817f0a062e72061c01301850fa681888692092292c2478f97093a0e741f4895c891f40c4014848e90d30bfc25382da823721441f2812d0a16046c8c1872509020eec5878770823721a4330858d02362442434c58d0ee23b3c8218057045a0bfc306821090a70bfc3c6c05716251b6625386d88e8f411c2c7903a8e27164c50946fb8902460a362c39d07362e7420386fa83a3074481e45ad81e203e47c9451d80ae0064362450b81fe142c28e448f8952123a217c42f0b591b168cd80c68cdf107433745e7883a179a0e3c0270b1a071a165c6191e8a009c165460d8f060f8a2d8c68d09ba15a4554423f847e410a28cc72523060eec389448f80ae0b621edd18908e90b2e02a84a705b1071e25380f3038e0b2c76880550a310b6607980190db108fe2c6904a83a31634822412d8f1a4012061c023077a1d1a003c0c300be016402e800700a6000c0df84230b3e0d0c3068591025a033c212807f03a20a7c11f860f13a6165416281f51e220df4180423f9dbe103c0d38153076e0e7404f83bb0902035424782d883a325747d38eb904c6274c20781a715d60a24051412d92ba06fc211859f06860bcc42b8f511e623aa414f815308362dec35d8f8100fe13c413f855112ca1cf45d340c3837e108c1a188570c1a04b40618aff16ca07dc03f813f0d76074400b85910b2a3c447ec907b053e08fa061c12d0c1a06fc42b85b10042167c2128343019e01fc034801701f21b8c38884ed09e21e742c8859507b641ec7ec829f1336086411f82c505f63c440f9840f034e027c06181888b63108c0e880170b3e03e437187110e2a1c2c27887870faa47142c8859507b641ec7bc9115083213cc362825904aa0fdc7888225164a035419f43db8b62446a096cc530c1a06fc211859f06860bcc42b83af033a03ec09681d1803e214a096c01701f216442cb859507b63c4483d83bb047e0a6c0e8812d1422))))) (q (q (q (packedGroup 6 0x53c37b87db00be13c4254868903360a5a0a7c5c5058a057c2e282c501da237c3cb9239228600a40a78ae3033706bc0cd415f81da20ec02f815f04af16445d2415f803a0a7c014899a81c3034412b835d04ae057c03580d1031603ec3b382ff0f86017c278863304e60a7c0708bc50b86292a139c219159e1e74240915b0975095e12b815f00d603443ff85211025095e0af806b01a2062c12b84a900521f6c02f84f10a421d145d04257831601ac07d82ff029a03ac122c29f04321e5c3ce91431059057e06883e901a20f6403580d1031600a4076883b00be171c1db410780ae12e2068c06b031603b406285c5058a041c0688fff1fde4044278811e81a3062c03580c50b8a0b1408385c5058a09bc07680d11fe204de2788297035e066c55f40d181f6057c07680a7026e03420afd001029b017c021413781da003c46f8797247212a4014814f06de05340d78f9102a61d1c06640d181a2400476384b107fa401a068c15f05fe237c3d987b90f3a1e64068827322b61f8c41884f107be1a741438256820f403c8168ffd203e017c5cc84a90052041c41240c5887e062a035c06b086101f6392918309c2102400780fb085e01f4604849f0146027c2b984fd051604dc12280c5065d10c60c584d5086214643b4807d885e1c948c184e1001e126408c817f00fa133226ac4d507c90d5602b82ff06aa28543c344d588621df40e484bf80ae12fa218c18b087e00d61378035086205e4608443f81f610fa25fc01b097300a440c40098012404a08dc2ff023512c607b900f1fda40042548aa685bf07cc557836105bd117625586c485bf01a425f80cd05be07ba222cfd10b1a3f4a21fc009015110a62ca8591223505d6077802102a605d220dc7e12149089e7e78e291d6a0bfc02b822712550fae14f82ff043245b43e98591176a24f21f4c59121a9047e02f82ff11be1e743cc915b22c6047c80b43d98b22420a1e5c0f501de3ec21dbc59122410e8607288a6872f19b439f900286db1674137855c86ab015c3d7434da1020be62c69088815302a480c42e9982a1c6a172c29f04e90b262b98579093d0b0e4cb84be85430adc3274297805212a45f9428781ee2b2212dc5db0151093600a8928848f456c279415f80be0e82030c42b00c21bac01940cb8c0a1e22054c1d10152010480a80410f2502a606580a8825719dc1b940a982be04ac05481738b7e168c33b885082bf0f940af818d0cda05cc707818f951a39120b9c18f002a05cc5468f96831f017c3d684190182095400f8787031e1c1c1aa8259232e0fdc1128b2501aa091c19f874c848f007c12a818f067e3b420c6c12b0152168c402866110a1057e054812b10c204b60af812c82df0a8c22c415f8d6e15140af816f0315057e054812b049a063442b866d0042005402f85a3084a1c3c3a9815f02a627e4123858d20922144067811907ad091e82080cf07ae120408c8ae9207d057e02f80150e0e1c9c38887870692168c2128287048e054c4fc825b0b1a41244288343076e033c08c815f077614f428485a908c626ca0c6d147015219b40958857049a091c0109147002a017c2d1842500d20d2438884ed050e1e1c0a989f904b6163482488510c460d0c06786df023201fc363864f114a0af4196818c84b73b3c81d9041018e08b421483430bc2057c49c424d8b4606b481285a3035a153211cc2631679072e2418ae8838f015c4fc415983621e2a084c24f023902a60e880a901fe042416480411e7a407c7ff8f8f01e23fbc17f83e10f0a45b414b81b10541042611880a881a33fc4765822d204902a605480cb884604aa054c0a90256034442b80cb09e2116c00181c700de19b42d18159083600440b98613083218d429d848109420e7450e91d104b6057c0b780150212390c7228603137d05be3cd8b2281a302a409581c70cda034442b866d047e13c40ac816f06da383a0b7c85709e224a43d641598602168c13182e915d60f5c1db81cb04720e540b740d1847e1adc42b84f101a20484380834881a3168c42b806f04c6274c21286dd01a2104c278802105f2151a095c1d10b9102b600f818e8153093405481c7100a168c03c80ab084e02b427e812b00fe05641cb40ad884e01e453480ad0b990a961278413031d09360e3806b100902a60e89011038e074480f8e3d20263e3c336806b1e7a2004126850501520a9476440a98152254c21f42a583a23cf4400824d09da17042a5917b054a11ac38684812036292c29b901d087e1a642bf83f7202e174c48e424d94d220d41fb840908263b2402a891d101e198a035c5c1069a019c03541c783a2071c1e582e50922032c22d824d10ae13c41e782ff058618cc240883d07ae05ec0b943d7873628744af80cf09a90f3e7c580151c710f2e33684231f1e3ffc80f90131fde13c417f82c30902120c80d839d07ee18cc8b186b120390e2671c87051e710c5e278870485cb0b942d181c70cda0c5c7f69003201e38ec02f84f100421b8a18bc3e5038e0b94336823f0b460bfc2fc80210d6d0b960e3866d03a23e3c7ff8fef03a2404c80f82c30906406c17f84f10902017c71e8021127a14bc39f41c783a2071c172830c80c30f2c1ff89f100f20182186d0111f22108c00a8e3e85cb0b9421185c885cb116c375824d9f1e005471e41c78cda07440e3824d04f3) (packedGroup 6 0x1c3e4419b90ae04ac2118333037e066a104c79d0f0e13dc2b641bf8b46260c42880070b46260c3eb419b81f203ac0c7819b037e409c82283010cb63b4a0dfc5a30cee016c105825b04aa12745378173073a1ab416287b905f60c044a285a50d9a2fac33286b2833703ac0c780f9109a0c0412a8837083202b41d8418f9c8e063c71f4177800e1f4a0b9c5a3041214fa098c58d212104ae0b9813102e60f942d185bf025505ce0cd81bf02e63fbc0da817682e705cc1f2423984b6176410c41bf837e0f92118c00f0ee6102433583f2837f06fc0e442278b1a3d8a0dfcbd5037e168c5df87d700f202ac20f83c90b99066e0cd83e502e60ebc25280a8843710dc71f421984b63e620cdc3e50b7e066c2d1867709a507667b881d38b1a3dca0e6c58d1fc906b62c690c283371da42df86770b3a292c30f830103990636831858d20c1053e01280211c29051e825873f1fed04c63b38ffe825b074480c40d18462002201ac0350c310026004877080d71644742400980d6002443080d1102201ac004886101a2168c0d680eb800e2072068c0d100122bfc0a3900881cb3fb40a7900081a300242d1842515fe01ac0d684230316039406880cf06860f5c03f81810902126412d8f990c16409c7fc8e4700be1162072c0090316039412e826b049e03e42d1842315fe109406880cf06860bcc03f80eb030a0e7429c81310e7a011415c885081d7096c7cc90451ff2391c76980210a390346004842300122bfc03585a3035a0342072c06b0012168c0d6842315fe16d429f82c501ca003c321828f019a06bc07d812d1f32409c7fc8e4700be05d2072c0090b46108c8a382df001216d403585a3035a108c32183810a7e10948a386dd150210d45808aff068604a417980e5057e11ec12d8f99204e41347fc8e470c16017c27140e58686188c33b81190d8e1b343278667075a0af2004c06b04720022023c851130a0742004c04700120394035859d13061ec2072c06b0b3a260c43240098012011e035818d008e03862ce898306e5011e0c5806b031a16744c180e1008e18bc7f740478b3a260c0e185c5058a011c80d8b5717f6247a070c06b0b3a260c27c806b01d6011e37985c5058a070c2ce8983006a09bc076800f01f6038455782c3019a0dd4188841306da0394023839b090217fc0c484ed08d61f7c3f287cf0f3e2eac13a89d1043503ae03581c30b3a260c1b6859d0b8a0b141378b01006a1bcc076800f01f603845338aaf058603341ba841301ca011c1cd84810bfe0624276846b0fba1f7c3d287cf175603aa0c6c3e5031610fc0e4818d031610fc076859501f6066c00e84b900be20720cdc0291f8e15547f1418d831606340e4843e831b01ac21f85bd098a16542c884bf1e2105de80c825b02022d5a0afc4150fe5053e8038b612019051e034813792ba096a075d02b204640a4253865881c31674137899680fb140c191406b80d6215c035807d08e200261498008818b03b42f8407d80d6215c03580c50ec204dc0c5806b01f6031403e80e10ede051c2ce80eb0b222caa09bc07d018a062c07d806b01da04dc82d8fb1211a425c853801d082a00a424a4137831601ac07d80c500fa03840a381370ede16840758822826f051c09b907320ce0f5483b413785fe164487d82db21fd03ae17f80ed00521bfc2fc40e181da432c83c8fd721ce42b400e829f00be00a438587070f9e450c29a910f0816171203ec0c5031603ec035807d028e1aa43b0876f0b2a3f4c783801d06a903160c580fb00d603b48098f93207200248018ff304de16742e2803505fe00a41628b2905320e5c02f879d002a00643d9915b1c823b341129167055a1dfa042c17907dd01ae03585a30316003c211808504c6274c575828f05120e2c0bb821c810b03140c5806b0846038404284f1000e03ec24880eb00be17d2075c0ed069216440108e5c810b0384062818b00d6021457f80eb01f602143ed80850ffe0d0c2d18425019e01fc042842301da04dc7e282270b1e0f5c24c8fca826f0bfc41383430b461094067807f01da0a7c1f5821907ae1e7424084990eaa165c365811281d7108c07d87c701d63e8c8368e4f0bca4162075c7db08ba1faa070c0c5031601ac0428aff084603b4629812d204e3fe47cc8e4709e2017c01080150691034606880fb025a40247fc904f1f321fc472340d1a04e03ec0c640c5831601ac0428aff018a20ec00386f6818b03ec12d9050810b168c212842b17b2018419883b509b628d2035c0c501c21d9c07080c501a2062c1f4806b09e202142ca8bc680d70314070806b0f85038606280d108e201ac0c580e10dee1f6c29087f721610386075813709e211c407d80850a4216447ed4085801e0a7c07082fb02ee086456785af0f3a1204209915b010a0e72070c29f003a098c070413784ae00a425480ed001e0a7c09b82fb02ee08642d787970f3a104c8a187e3097a0e8a09bc0290952098c23882230b0a183c16285950cd244f489640eb81f603ac131800f003a0a7c12282fb01c3088c10e8585044a183c4e982c503ea0b943bd81d8818b034423880c481a3034409b835d00d604dc07080d103161f0c3b3805f0b8a0b1407683e905fe13c43d981d304e504de07080d100d6053c0c583d90b8a0b143ff80ed026d053e07080d100d6062c2e282c501da)) (q (packedGroup 6 0x47c42840438002011c055801b000e0f9402d871301961dc411f80430d49032e811902f2086105c06540ab800e00040e88113000e00040e885b907ce0004023800703a202ac2dc82dd039203d4013859d155e093c038863b07ca016c09e812d0ee104f676b90490a3a3e72096c1d10b721d6434387170426083c17f822b00323b62023c0070002011a089c06310a1007620b80270039032e254853a803b129c0cb8af48037001c000812d03a1000600080cb003a006c0ce87cc8003044c0ce80cb003a000440a411380021ddc06540018226032c003801d0006000440e84170b2a1644269875b1fb1006e00d80ca8227044c065801b031e0f940eb81d5089610a200dc01b0ef9044e0658a7d003610243be40e581ee0f2a065c81101ca032c07f81b10ed503960038113019603fc0d880e48227032c40e850b09a5032e2278007027a04fc20b805d004e032c078859102261ec209fc05d004e03e4058413d889e001c09e82930a32207209ec293000e12e402a877c826f009c36c412d80de066200bc7c10fca005a090c817212d047e07f845482271d6c7e840cb804e032a087c0551db503962c8859701ca1a147ee40e5882e017401380ff01e20a7c38787f5098e266c3a984ed094211e4240813d0225032e02e80b18e0e1c2c8a187cf103502a602e84170ea1019e013841d04aa15dc12c40638b3a16e4339401795de273c23a400d8b0a019a003c0e5000e00347ff901f1e7a02c400b8fef015203ec0658063000a4054090859d01f6244480882ff09e2047c16281f3147a093c136820d037a1e0c0d0892080c70394003800d1e7a005c80f8fef1ffe03d403140cb81f62444808901f1ffe3fbc17f812d04aa05ec20c84f115ee06fc80940a9800e0394006901f1ffe005c7f782ff1e7a016c7c780a901e2167409b878901960b8c808901309e2047c13982c5021e07cc0b4824f05ad04de7ff901f1fde3e3c0788063804a018a090c1592025032e3c480a9019616e411840b1801a001c71e80b1002600547648b57060103063c6873908e502c60728007001a3ffc80f8f3d1c7a200400b8fef01ea018e17f805b0d4e30e4387812d049e45b42ce81b2802f001c006806f03320ebc054400d800e003402080172002400c072900f09e2108c71d85a31e76018c07b870480c738ec2488013033a3b1a00bc007001a0d148048071026d0036211800d000e03942d180170162215c07c819d00c604840cc80c11e723cfc17f805f0411030642b80f90b46030402e84f1028e1e1c3ce84d11c720f3c38240c190ae03e471f830d1fe2007c02d80c08243096c11c8173204d02c6375800c802f001c072823e801b108c003800d002e0d1442b80f9027e087c09080b10006086c009814710aa3b12058c01f01f2168c18b8ecb04323fc200bc0f5001a005c00380e50b4602c431d8857043e04841118ed3204e004c18b41219e72048479f4209828e0822111c2230436004c27885df1d89088e5d48278843f38fc71c81218242051c42a421980aa030617f821f187102c61d78016801b005c020800701ca168c7a590391db2393407c80550026007c38a8711001a1f543c38731018241441a280b12059030602a8041207203e4009801f0e221e1c1d78ffd04aa031c82540178846010400385ad04b603942d1845b002e215c0908173018213c409f81470f0e1e742688388828f13c48ad87e30e820f7a060c0e5000e168c020825b0b5a116c00b885702e604847a58ed91c9a007c0608715001a1e1c3ea8731016304fc7fe80b1028d05ce8288f47062e391a00bc45b0082001c2d680e5002e0d148168f3f1d9638fc02a801f0e221e7409f8ff105fe237c5b78c38802f01042d6825b20a2409c7a382191c8e3b4c00f80170a963fe48b6817311bd07262dc8762837f124c50f419b8cfe05a20ccc5bb04ca2644192862b0332088a0c7c5c10ec5001e00381c882ef13a41e840ab836a09ea035c58d21b9001e0038810802f007c2d180aa800f01ac00b800702ed058e02f8bb8800f001c3e480410ebe058c0c74173858a05ca0b1c0570dd6058a0c7c0f9068a0bfc105842302e60b143d986eb045d05de00b80e50b223e0200bc18f0082001c411806b01ca063c0cd82ff00b603e40bb8017003e15bc4214177831e108c0bb419b800e20ea0c7c06b01ca063c2148423068a06fc1058173058a066a0dfc0ed1221066e17f805b05321ecc3ce82290ade3a3a0c7c3450416168c21482ff07c21e148b6818f07fe05ca0c7c041058a237c07c829280d701ac22741759c32163470d40eb803e01540c7406b81d6010414985a30b2a0ffc07c85a30dd601ac00f859107ca3c44055c0a1054a02aa095c3ab015503960cd8175200e066c0ba812b04163ffc19990010082400c79d80e5151a1e420cdc81102eb05d42e481750391063e06b8a1082eb04ac0cd8333084605d442b818f1e7e383c02f80fb04b63ca47a389f903863d220c7c333037d05d6095819b0666091442b805b084603b42d1820b04ae246c0c78173003e0b1440280fb04720864388800d0e0a054c368817504121d3c2768463035e0bec2b0818884af215c02d842301da03ec13781c308a60a1c2c78f95002a0a8c12b4287a0a627e47cd426f84b603b45cb8239209a182c12bc483099d091619980ea8337066c19987ad037f) (q (packedGroup 6 0xadc2f641358af21a0c26d8608813b2a8409f8a6f09d20bca01dc32b0076290418386928077108c195809d01ba08042d181b50076159c0bd870323a20abc0c481a9032900ee06e832b040206e41e383c900fe04640c4803b047608f40ca403b801e078410e803b1802098418741198abe156c8e840dd83720f1c1e4861501b902761008237001e098c04e8693026a033411e85ca813b08ec42f40638b72027452a859d130a0adc0fd80630ca210b408c40858b9e0562006c009001a02120accadd04060afa03ec0af04760c52036c5bd02b20704007809d080e1e8456e83ef00da1bd403e81be80db003c2de809d009201b4194409f84760ac2042c00f08121c94345809f08a205c4232402d92c62f3c007861d124a01142c182b703c20ed40c186c10d0612640bf802d006614940424079801e01e40dc816909ea02ec213839d013a04642c482ed0ae90bbe3d0820305de0e8220ec20316350a06349804503ba0a040f5440180422a6c29e43b9881221121aac00903ea080c740801500421c1c393853d07760ef40dc90c885fb008400a893d08020bf41d842f781ea146c25782f6866301040168bf107710aee31185a105a60aea156c3550661005e00b88408243425c09086210559102e00f80130ba1100e1ba836102ad0336034826b01990fd617880e887e70134246432980022b74101892506510fc65e7830e84d3054c579893c813f1034134809e85e318542f54111832226ec3f481108533095414c42ef85e20bbc57e43ef827a000410187a115ba2a8413b8371066a16842ac81ea85d70bac17991d509950aae15588a914d9081e1db86b281bb037410343eb8d0619e44f2818887d33aa402b8f5087cf3ddc7538f5907b23d3a1f0ce1f0a7a3cda1efc4af059a0ba21edc2cd0ff50f6602b801300420a3a1ebc3bd0e590f560118174879f1a2c00042f585e20bd40ef43cb85361012187c9250cfa096a184c203179a077c09e82e704c607aa0e0c237015e0c240e0807286132f5410084670d01039e0738309061d0ca633d88a682c3229c39d816106510ece55080088327064c1d981dc876f249c50481e08337017c07c819a825b05cc09643b5972607821d8c05b16bd0ebe02f805b1ed10eb67e6814d1fd50eae73b814d1d310b0e02f82c2874743ec2c69102872f0d7c559438b9ce20e262c68e72870300541fa437380be111a1b6ce7b0b1a39e21b2c58d21810d7674581c31d0d0d5600a80191bf50a5e14b8e23002a14a21a5c58d1fcd0d262c690d285771b9426e41b7857606dc71541618af2058219bc95308710cc671380131d650cbe10c810704250c963418ac48647015c78241b7857600646ff40cd836e033218ec1cd1fb2164c7ee41cd8b1e073218bc30d1d12164c742430d8b1e163474842fd8ea61c9c42542e589061c8c584418f8032063a171c1e10dda077a16fc779066e065216dc6150a210b5e32486e08587015c778427384e60d2a10bc0151c01063e00a8dfc80db19842de806d14b202740c7821683633b7c07f81b10891085e10b839a857f05b4453401b8036431215ece2d0b1a38ba15dc01500263ada15cc01500263b0a156d08b0db24282152cf270b263c8210cca2704310a7e754858d1d550a6620c80ac81d31ae40748188852f00540098eae852707ec308428f85fe0a1e14386aa851703e44c5428791721b9a13dc4af05d103c60788fa101e6416a078c0f901e23e9213cc1dd0b0605b4025422f80be08ba139c5690a9e154a137c9e1083a443a132c2b5048207820d6c1ad2181097e2118e5884b7040c0ee42578b1a43120b1c4150c59043e0b1810e849703e42354245a39a3bba11fc4971439088e11185930b1a448a11cc5931df5075651281d48427294c109407d8ad201f2119ce7f0b1e39e2118c05f00ae3bfa117c0571e0508ae2c68e7a8453163c72b4223a25e163c88c41a18342074210fc58f21b107de1a18b6503ee01fa067c0cf0b3e0d0c212807e843743ec2c7910a833713c42cc915b0fc6066a10ccf1d0b1e3c42109d0d90b1e43320e2c4090389082602f805b1ed9043e12f810f1e99075e854858f2145075687c858f22090746898858f223507262c9858d22390716254898c820f004c08341bf837e0e641ce849b0bf506fe20384030bf6092a0dec6830d1906ce009865483431634119418f80da123a054c029015103ae00980ea82f715cc35d4173859a0bf20b4c0790769058e02d8162829f00a40a74159898a08c20a3c069104104fe15d831c827b1af400040d181a20002004c009000104b60148824821b166c086411f838a22c2089c0f50cd103861ed8aee81973a4c2c68e8a8157016c40c40638b721f641f8855708060d92023c05b0965010e07b8756803716348634007a1fe16348834001803600040218f3b000e011c80080ff0c71011e00080430036001c0e880630a01006e00080431e76006c7f6805b2006001c0559001082e011c00280cb0f6a403a065c0070002010c79d80ab2002011c002900303a2007421d4047a006032c8078713008d02ae05580430002001c0e885b90ec63b1c00c863b1f1902ae021800100363fb4801800703a216e479d802701560e1400b900d14960dca065c0e103a102ae31d866c8087010c00087ac815312bc4178a86808f009c0544043800202ac0218007100a) (packedGroup 6 0x1c03183d71cbd03a62c6885d00f203a4246800708c2002449281111cbe2a841018add038207a42ce82251eba0eec06f90b881d3001c2308009006203a42c786db090212344928c1701ff0e7c015839b073a115c1e88571000e1184004892500c6135c1eb81f5064d03a600384a9006200ac1cf84610986002407690bd0b1e11d4240839b073a115c0bb848d124a2614031830507ae054c2d489b680f3216c07f800708c2002409885a3180a0cac06e820102360404414833301b60d1403c80e905be03340c48119080606ea08dc00708c2002419582010b1e1634031c063217503fe098805f000e11840048c050b1a397c0dc83bb000e1184004832b040207d40768401091a018e0888fb48083080c2ea401b80820134109400781fe046c004801b088a001c20d401b80c6006a08dc00923d20754088c0490e51027e3d08125161500f62d0800f033208dc5ea809f03ba07842ee811106ea0adc196821d0442078c2c484dd0b6200f40fe4111846e1684158410f868a29dc03c40818c2e0202086c49b056a0aa2031c06301760752074c32b03fe0b8c0b384ea8177002419581ff040206e41e380dd180a168c2d9809d0c3602140b480e90b8607dc5b28513021a05ec05d82af05be0d040c9818881d3168c468807880c7168c00480ed00c643fc19581d5013a3f54042835520ee043c02b80db1e19018e0ea80090b46027460281b907760cac0fa808500c6037407480c5088903a60048c0506d9031616680ed0042054c00a853d06fa1cac14d87530eba45b40f08149150e04440d7894280c703b472d8fb120b6018c20040858656080403e803a80c7017c02b909701b62c4201bc95b031100b61dd8400800f018c0168037000e1684550808503c2077c0ff809f018a093c0f982c507860a8c2e185b2813f168404f40858b422a8401b839f0e7a01ec04281f3049e03141c781150b120adc1928674818b03a400a830710b200a4076805f051e031488740e9805239f47418e6f1ca2083402f87bf0f0d02162d0807b03ba07fc0fa829b15420b1416882b706fa08ca03dc1db03e2061c0f7400780c600b401b802901da001c3d08add047a0a6c1128085095e10141ed8059877605445854007873e130c031802d006e03b4007807b058a001c0ee81df044a0a6c173816505aa0fb41b18059010b444c872837320ed01660148058800f0b141cf84c30052040410085b705aa0d8c0038059895e01642578153075226f487d86d5220101ee1cf84c3006e040404285b700f502161cf84c303be059403dc00700520b34257897502a6016673e8e8300f639ba01bc10100b22e2401b80e9040616dc04285a117f2079c08784af12ea054c08d408581d2080c02c81d5061e0e7c0b182d30109058e0ea892500b20c3c201861f0b1603a410181f5006e04041888b890052305c08781630536078432586a1031226ec1cc83bb04f6046a0b1c37d0237098c1c5410f81da41dc87f90e500be0d52074c05903aa0c3c0ee81df01d207c41af81ee81d30a6c188861f01da16142d080e903d60d8c1b082a70d721b1c32384ed0a0e0e741cd8267077617ec202910d21ca3dd41268e8081d316842c2829b0c3e093c13583590c8e0e6c1dd840521fe443488383691ee900de02c81d5061e0c4430f892517120b1416680e903ba077c0f881eb044a00dc2c285a1049e1ae483b910d21ca13b40b140e9873e03a42d0800681d3080c07681f304d6021483b90ff075e0d52042c1f306ce0c4430f892501d20e5c33c81710d06150435983d10c810166080800f00b20a245ea80e70b7e0c4c39e8377124a161c16b86f10a59016608082bf010a06dc087805904620e8c01480c5060d043e01480ed1dfe3c243848edc80b300a4833907300b20312019c50702f20cdc01940e98b42139404381f308061b941f58396805b018c1cf8101001a0754492807d05be00b42de861f0a1e292c07482e306160c441298280805b018c087839f001a04040ea892500fa021401480ed005a440487c8f05023639e2016c39f001a04040ea892500fa0214115810f02020e7c00681d5124a01f404281b7005203b41de83df04de0b740168f0d07b2444a137c02901da016c147826e85bb03b41f3410f83aa249403e885880c7075416e82c50b3a04044b681b5154224942e281f3049e09b41878045036e0adc0f0822500c6043c3518787041e41bc2c68b1c80c7249400788d1182e018a16ec1d5001e25b449282f3060e23442dc8c1705ba018c022430789ce2caa179c1d505e616745508985005203b4183858d22121d0c73d430781da44043a18e7885e706d442c42a38052040417981b70546163c3a5832320dd0bce076911120ea39fc1ec8f0a85df3c847c480eb1d290bb678d8e8f01d63e0a15fc38706fe09242ee40e7846e16fc07342898b7e003c0f081df051208040734263971239ec04b8e50847b003c20e8308825306e41e383c9019a0c3c0a3843510c604a2066c1b9078e037419585a301f60b7c36e8331031203342608aae83830bbc042418381f61a6c16f82d7155905a619581ff040206e41e380dd0386060c0b4808703820b4433286c90d6507062d086230a7e09c41b386b30cf21b1c30b41bfa2da45ec5b982c50e3212842a441838656188c5e780cf0d261b1c0bfc499054105a6311871d02b3)))) (q (q (packedGroup 6 0xc9c10080a100e602cc0c9403f801a41a401ac0fb010900ce0318007059a12ac076804316a61f7491c8031036a2cd438d8e528063018c166800709562e8c38d8e86801b00c4031800708c203b40078033001200fc86a800d21a612ac166806b21a2249401a9061033201f48678b53218100d603180330062001c2308009001a434c01f90d5095603ec7dd817303361b1412890c1219e00d47b1400d806200cc01f90d5000e1184004806301da168401e8aa120c239940cd83d92182003477a406b806200cc031806d000d00fe00380310066018c01f90d100d6434c036c4ab059a247c5e4406b806200cc01f90d1000e118400480630c4616841938aa103ea080473281bd011e0b1407d84771f7500fe0038461006200cc00480ed001e261449290cf219a039c08890611f7600fc86985a1064e29dc55081f503fe4304732805f00420bf42008f6307760fc41cc8ef502b6181c28e8337021100fe0188033000e1184004892502223eec00780e720c243340318097218200340368ef5038e3992019c00708c200242c780310b1a43642c6803f00c600cc16680070956194c01880ed001e187c49280e7182e04447de806b09020e74326829b052a1e5c91c871b1cce0704194406b8062018c1668007095612d41a987dd053648e43d0871b1ccd00fe03a803100d500ce03a803100d600fc01880330b1a435a019c0310152163486d858d00ea00fc018800701da2f1c10980fb0b4200f4492866115420c9c0c690c31cce47d40fa8a4900be00540a9840105fa0eec1df85a70b560f047b2839b138e0fc4019848106a226fc13489c909de050a03ac03f0b1a001c23080090062018c86b80af20c6066c03a8098815f001c23080090062018c11e803d1cce436c2f28bc680eb001c23080090062018c07682ff00ae0f642ea82031ccd00fe2c680a900ea00fa054c00708c2002203ac00708c21674018806301da2a84733807521ba066c1ec8099a186003477b40758062261410f403f836a418c018c007095200a40318461001200c43d0820315ba173c11e898d007e012c17a811715a100fe04c816c806303a400384a900c603b401f839b09021b6c5878adf0fba1f94018841324721e943cf831714de0af406582cd01c204b403a88df0b56017c7468b051ce1027e2c68e9280eb104c0038063095200a429380e1025a06bc05a85ab1ca616bc70c403f8052018c00384a9131a03a42308009073e0eec22b839507a205dc58782e1101215c426485150f7a0e4401f8075082202bc166809f01520bdc202865f0226121c1a383190d2e0c0c3f340af88ae0f443418223069a2e24099829280eb00a4031800709521184004807502260b34111892500fa0d3203ac00708c2002403a892500fa2cd42c68b3680eb001c2308009001e019418e8077015e0aa40ed83ec807f001c1dd880900c60b84587851508c200241cf80290952263422b83d10d061324146817701d2082c03a800d057e00fc07f8111062e041c10c40ff800e0af40838eb90b1a2ef201fc7bd0eba1edc16791430f820e7c0038461098612a4014806301da2ecc089803f059a382203ac00708c2002403183bb10121f043de875d0f6e0b3c1708b0f0a2a0e7c01484a9131a115c1e88683099215a42b8828d02ee0e541fb80e90986104403a80ff061e040401f811307160b3402f87ef0756261474b403f800e12a401480ed02a6005429e89b9136e052c5a5803f04fa1be42268543023d0406003846100122494088802900c612a44c6810103f60eb41e586508203001c2308009124a04440148063095226341fb839f130a187c21c864d028e0a6c2028fcd135e3cda07fc00700c60eec5878029095226341fb83170772088c0a6805f0fde027c1ef81a105662c7a074c00708c200242548029073e018c2d0832703ea263407480310db6300c24087b707360b3c1dd845707a214f4080868301fd040607d831c81ff187409a829281d3001c2308009007a03a42c68e55000e03a42c685a108c200242548029073e03fc0068e03061a015c16c809d1c5d03fe00380e90b1a03fc1c5814d1d2903fe00380e90b1a00a407681c31ce6155474740e9800e0f8c3c18461001200f43298029073e03b472980e91ce2053402f8e8d0b8e0d72074c00708c2002401e8e530b42018c0068a771c023a144298e8c81c31974031409f89020e6c1dd80630c6e1012031c0e100c6001c23080ed20ba002404f908f065606e460281f507763974074840100be015c84c80db1dd103a60318bc0813f001c2308063001203a43ee80312286397440483bb013e0e6a074c00709520e7c031846101da03a400690990af642dc07f8e5d01c2018c82e805f000e12e400a8bc081ff001c23080630012038482e8aa10b4242bc04b90b481d3001c254802908c2018c00480e120ba003c774805701d21e8410182d91f660dac13c40e980c63ba40038141097a018c003802901da038482e80570e910386031800708c2003c0048199216242bc074908f0cae249407390b700fa148484c4063820204c4003846100c6002401e800f047a03b4014858f0b1a123472f90bd124a0ef407080e7182e120407f410180c603a6003846100120cac10080790222123203cc00708c20214004406380f2001c23080090b1a03a42d08aa1064e07d4100848d0c52) (q (packedGroup 6 0x1c2308009064e080415581e1006208942408043096900de00685a3000e11840048327006606e41dd81f5004203b401b8401069500de006800708c200240198c05013e0082007c00f001a06e41dd8033000e118400485a3064e07d460280ed006e3cdc2008e1e806f001c2308009001a003c602803c806b003c01a805f00ba00da01ac00f000e1184004800d007600cc01a906d00b63dba007c00d0b4600cc0168aaf06ea14fc1ab836101ba06240ca81a7001e04140694035800e1184004800d007606e41dd80dd0b4600cc0168aaf0a7e0d5c19381f5180a0084031858f006a03147d18fcb00b604a47974035800e1184004800d0076168c019802d155e14fc1ab8c051c9e39d402d81291c2d00c626c86510cee1b3a016c00708c2002400685a3064e00b41418033180a037401a803f0a2609ac09480cd0d26036c0d283390062219c0c4403f801a001c2308009006a03742d18327005a0a0c0ff8201180a00fc1a2826d0d260adc0c1403f801a001c2308009006a00cc0108063007e01b416682f880db00340dc83bb000e11840048035005a0a6c2d1832703ea3014010806304ea1e5c2c6872707262cda01fc03f001a06e400384610012168c016807b01f60c9c01c80350506037410081e306f6055c0c482df067e0fdc06d829b0042018c0368073059a1cbc13a81730f3a16347f182471f8d01ce010858d01f600cc00384610012003460280ed22563a4c17e8fe6807f0034003846101f6002401a85a3064e00b414180dd0402078c1bd815703120b7c06d8033180a008401b806d0eea00f6010800700c612ac166858d074d00de00681b90776001c2308009006a037401985a3064e07d460280631e563d540628e10805b001c2308009001a168c19381e103c600dc08a8a830d260d9c135820102ae02e4112824f0066301403180ed0372037406d91d500720624071839d090201cc01f806d008600f425a824b08d2066c17f86911ede04ec016802f050d01ce0038461001200342d183270402078405c81e3006e04543498a8304d6055c06e818901c60e7406d85330d1e00f401f806d80421634104403d800e118400481e1001a168c19381e3006e045410080b902ae03743498367150600f40c480e3073a120460281b923aa0eec06d826b044a093c01981f501da010c25a84690942128c09d91d1082600fc10787810f0e1c9c8cb871107c202fc05e8139028a00bc4b785651cee3a4c1fc83fb03c900fe01f8020808700843ef8783041e00fe2c681f8807b0034003846100121b0c06d80dd0b4602740c080310ace081a01bc00708c2002400685a3064e08040f080b906ea08ec120833b001a0374019800708c2002460280cd031204640dd4033800e118400680bb00123014010830d000e1184004800d0b460c9c10080bb007a00cc01882bb037208d41a183c70c4602040ff871d180a0bac08681a9006e0eec0fa80ed00d6010c01f8401045e421a021c1cd004100c60188845008601ae2c68020808700340dc83bb000e118400480630086066c0324043800e1184004800d0b460c9c0fa9131007e2eb2018c00708c200240068c05061a0082016c00708c200240068c0507120086006803101523014010802d1ce200cc745402d805a00840548031001a018c076804321de0ccc06d912707b23c5a021c021015200342d1832703ea001c23081b901760eec01990ed007e2cc2019c00d0b46043a016c02d004200342d180312102043c834402d804200342d180a9006200f4877812b00f10086054800d0b460c9c1008031000e03b400783d3005a00cc01080432102039c01d80772232449c52082610366303478b4043805a02a4006800708c200f405d8064807f018c003801502a614f424281ca806702a40068c0500623a2c01e8e52805b02a400685a3064e07fc1008c050062001c0318461005a3a2c0dc80dd033602ec1a180fb078e3a147468e89046a0aec7168623010e1a4c0df80810fa21e1439b81a9006e380400c8032806f02a400685a3064e08040078103081e028a016c05f001a02a42d1832703ea00c4076802d037203ec1dd84011fbd00b6006800700c6017c01680370152168c19381ff040207d423080ed001e06e40cd80bb06861b0c1dd823508022e9431182bb01021c74081840f0356028a01bc0a9001a168c19381f501da06e407d83bb08023ae2016c0ed00be0084009870b0f9e1cd43888787000e018c054828705f600342d186e309da0c9c0fa80fb00663f6401681b88067017c00683fd045a031c3f989510116093c20980d5032214fc13f811d006d00c60038461001200c403182cd000e12ac00680ed0b460c9c0fa8033007e010c87881b901b60eec78c846f01d63f846298f80808700c4019803f001a168c19381f500c60b3400384ab008606e41dd846f1661010e199800c807f00346028e8d066639c2019c00d0b460c9c1008c050062001c00780331d1a039c7298b611d0900ce0188033007e00342d183270402003c5d280e7166900fe0188033000e2e945b08b20806700342d1832703ea018c1668007095611bc1dd81b88063001c230800900c6001c16684ab001a03b4602803306de1b1446f8797247200c41a28e7101f61c6c7e24033801a30140318007059a12ac019803f068a010c59a8e53052241f2021c00d0b46) (packedGroup 6 0xf940328031811e013a016c00b001200b40088069100500b60dc8c05065600441dd81f500a600c4220802d100d011e195820103fe168c52080850a2e0572007c5a30232003c0dd4031865607d40dc83bb180a168c07b809d006203ac11440318b4600e404e8448804b01347fa80071ea203dc01280410b4606e4195805500220eec0fa8053005a03ac7d380391dbd009603380071ea200940268ff5095200c482e898d07ee26bc834840900ca011c76f8111009612e2018c04d1fea2a842d0908100624172033c007009a3fd41bb8925040247a483f81df06563e9c14d804105ca019c09e8e5280cf0c3c032405587fe394a026c1cf07c9011677080551ea5010600580090016011484890c701f200d477b806b2186019c161806d009a0fdc1cc839d033613840cf90dd000e3d9403c90d70532399c1018aa100820f3423385850b420bec1fa40798016011403590c3006a3bdc84890c700ce001c7b2819b21ba03e403c404d8016011484890c701f200d477b806b2186019c0cd90dd000e3d9402690d700f3261413b8e6700fe004c1c28078809b00d477b806b2186019c14c8a0516fa399a022c04500d60d92022c00b04ae001c0228a4f012603e402680908127002c0338aa1012e16841a4409180ce38545468e69130a110a026c045009a0ff4033822d123a089a026c03500ce001c7518a8d1df2261411c40458016293c01a806700d601140358365149e00d40368007009a0fbc048404d80160ff4033822d0126432c0268f608127019c07c819b123a3d9a048c00b00ce398c0cd8e6c811b229c0468adc811f04fc18f8a6f009213a420683d080d70f4c035408b833a013a03fce67003e3d92035c03b0359019e036818c80c7002c004832b037207d41dd802c808f01b4415804707d200dc5db400184da0002030c3c503ea14fc12780ad159603aa02fc00b0765016600580090ad6056c345404f80da1274035404d85fe0302022cef11de6066c77e403f80fe06140d180608073017c19581b9007208fc00891e9154200cc03d803f0636018201fc12701260e72019c1e1012200f2000c5c5000216743498ac300890086033804f01bd002e00583f280370724424400b8042006c3128033009a11b4068800b04ca47a4349825a8017008400d86250066013423685a100c603442c58155042a002c19284890d7e10341cc845f007e0f0c05282d0807f168489c85ef03e50086026801b01a200cc31285a10b16018c02f806d0bee002c28f84890b861afc010840d02aa0e6410a845f04e207b408182c0803700cc02f801b009a202a00dc51f00360344019803f00b2022c25780f5098e0134422408b809a088a02cc03300b20054026819d063901660268316806703440368033009a01d410182bf0f422b742e783ef066a0b1c1bc8c0f0409014602582171d71012e00c80131c5900c606887a1053600c402c8404806700cc07a801b00e62854068806d009a022c025805102462112025c01b01a201340398a150f0e012c036878d05f6023c313838d00160b7c245850d000e06241db86ae811f006c0398a150f0e012c429804d0341022e036804d00c900ce00d80f500e6285402580d100da01340198a2300a2019450a878710a60682028c34f0b320742019c01b009a03d40148707228601b4028884900661f2c20a8625092a4222028c01b005203d438587cf02be0722025c04b00da06c2025c01b01a200a407a807300a2189c026812300960e340058a230902022c04780330fd9023e702816f1d79022e78180331e45014600d8073142a034407a804d0b320a92025c04d04062a8423385a101fa0144005403f8406119c0088add011a012c17a80fd007d021e12e826b0089014610180110f420d6c092805103d500c601484af006102160b380d8810311f415681b7031e148c797407d836e0b2c4204079908a15f41094077882e2b7c0ea40758432004c18b407380a60042037c3bd005901b60378010806710543fa8765094213b40194007800e062a035c007025d018e003827280c3001c0b5405f800e451a021c0070c0900fe00384de807b001c8ee403b800e244201bc0070c3100d600383008067001c23f4011800e0042018c0f507b500b6077840080430ddc15d400f86ee100a006c02305d1001e010800d000e018c23080ed0012168c602832703ea00cc016853f155e0b141b0837503720eec0078333068a036c05080611506078414d82750f2e1e9401884ab0b1a0bbc34a82ec8063001c2308009001a00cc016800f0142036c1998c050042018c076858d069a032c78f83d92265003e07d800e805f03ac10c400f801a06e41dd8033000e118400485a3064e07d460280ed007600d4017800f1cee10047e6400f800e1184004800d007600d4017800f004a168c019802d155e0dd429f835706c203740c48195058a008403180ed006e12041ce809b03c20a6c018899a806f008400384ab00c603b44ff80318b1a05cc7e3402f801e0094006802d0a7e0b14003806301da00dc255802f02e6042c4cd402f801a168c019802d155e0dd429f835706c203740038461031206540d3800f004a00dc035802100c6163c004832703fe1bf41628c0501da3f947d4819b175a1ba47f1841904aa00c414d827513361e5c8cb8b25005e38ba018c00d0b4600cc0168aaf06ea))) (q (packedGroup 6 0x8c02b87150f821c2c3e785a10b3a0ec448e881b226a0fdc53e90f6802700740058003044a008c00280570e2a1f0438587cf00120a3c00c859d007a1db420980130762206c8878b0521c5004e00581d2800b007400582250046000c00c859d006a007c14580051e120ec40264005803a000c01180190b42167401a8225000e0a7c02d83b10db23c92001c00b004600ac00c85a10b3a00d4112801f000600140db8013002a11f4420802d05963a6c01b8eb48033017c01a800d0072171400c804b053e00742548029003e015c16c81071c19006600e801b0072260c00f805f006a089402d804507c612e43c1862104220bfc15c8e0b003238da022c00b003e039402f8035044a00340db8049008900e600e8035044a003401c804b009e07cc127860d041d013e00e8057000e0a7a025c01d0016007c072805f006a089400681b70096015c026c0071d4d012e014804b0093093c0f9403980da029c01a800d06e207ca018c00b003e3f4c0318e7a805f16742d08e96804b002c86f8fc300de39ba00fc00b0036022c004401b803a002c0068009000e006c21180111542080c56e804100a6167440581eb044a093c010820f0c1a086a00dc01d0036001c4058317063a016c00f8015004a00c40204025803a006c18e80071016016c03183168037002c003880b062e075407b8025108a006c02085a3005d006e005801d062e00e400d801f00b6075401885230df601d201cc00b003a07542568345065d009600581d501ee001c4058025003616740178041032e01da017c00b000e202c00680090072018410c4025801600740ea80f7000e202c02d800905320e0c10c80410b4600e200bc01d074a0eec1cc83f7157642641de8e58801b001c01a800b00da005c004800d01ea003c024832b03ea06e41dd8c050b4600bc04e8024805f00bc18b4049806a01b4005800d0b460024405809d001e009616f8025007f002c0048011008e01c40c482db0a9e15448e84025801606e41e383c90012011c1788188802f003400b8f5b0e66002c0048c051c26004402985a3013a018c79640178016003401d8009065607d40dc83bb006a009400b909700923b9200bc00b003a00940068017006a0954004801100a60cac0fa81b9077610642c0801f01ae1084205402580160024006803b002e00d4602825f1cba37e472f82430039005e01a800b00da0034004832b03c607fc0dc80470b461bf40128eed002e0d043bc8083009900960058025001a00ec004801100a60cac0fa81b90776301401f90b91cc242741fe8088807f002c036800d00120cac0ff85a30dfa078c0dc83c70792011c6028341010610cc01f82df009b003c0c4404981ee03aa012c01d0016002411281e1001a0cac0f181ff03ea06e41e383c9077630142d186fd002e08b472f90a5217203ac1a080f3086600fc7da4017801601b40068009065607fc2d186fd03c606e41e383c9008e30147768341010610cc01f82df03120d840128244801b002c00680090f420b9c00b803300921232019c00b00122b74101803302c100c6005881903a900360278017058a0034406801d00160104014805b1032075a006c01d0016010401480090062010c006805b009a02c438787070f0e1d4c3ae872700ba396c7d8909707ba1c6c11284af0bfa096402c405d81560072006c00b003a00a47ac8e131e5a206425481070ac6003425b8ea080b32344853405580161f1402a858d1eb6428c09b90b480ab002c7ae90a5026e42f2027c04f002e1232027c01700620e043d440338016002400882030119005e01a800b006600c400480f500820b1400b81df05360a543cb879d22861f8c601800b00120774492804f009a05840db404f80160762026c285003900f6005801d1ee20ec487d40178016079c00b800907320eec0088053040607d4019803101ea010401e804d0cc22614027871513c21f040be858d05da18f434f8f6c809b0074005800907320eec0088053040607d402a828f009a3c3c7bb80eb1d05015600580090406013e01383d4809b0e742408ada807b002c1ce848107320eec58781b6802f01b400581e7001203d401982030022005c0f08225007601640ff824917b60fdc02980850062010401e89850c3e056421e82a10cca1204359814f09da01340db847d07060202026c00b003a1c540258a730faa458c7b4825521c500f6036800b001207840ff824906ea26ec04282db1559005e00580090022014c0ff8203006600c407a8041058a0a6c15b82d1029e0a544cd879f002e06da019c0f500820b14019829b009900ce00580330012077c0f087a103ce00f402a839b08ae0f442b8804e80ab002c1648531009f004404a803b082100f6005839d05920f3a019c04101ea013c14d801100da002c00481e103be07fc3d091e9007a00cc542404f858a013614a87970f3a450c3f1800b18060752018c00b00620022025ca5d0039011600e805b1706272a021c00b01c90086010801c805b00743fc866e804b24942f1401d80da002c42c8025000e00b4401858d003a012c022906b00860104013804d21110116025858d003a00b402085a100be013c14b80450971013e835905f0bae0712026d05f1dc201147d480190eb10076025802d008216347a9800b01e2009c02e80b1003a3ea41a680150b42017c72a404b805a) (q (packedGroup 4 0xec00d80090006078415b8925001a14fc00081dd0d260d9c0dc83c7008e004c24c863f23f6170c35980b70641004e0058009001a000c00d89250022078415b85a302ae011c1ce800500e206e41e3800f806a1042002c39d0c2a14e40c440038016002400d8925001a000c020853f000a021c19e800f019e18740bf400f803a002c0018041001a14fc0048011000a03248e884a100362494043833d00a60894127820f0f0e1f8c00f80430b4601ec60282ab0ca212042348031088a163427f8e78800b002c036801b0012000c0208035003e003c002891b05be00fa002c06d001a000c020853f006a0dc2001c01f0086002c00f80090036249400980a7006600740058013004e005402b80030032167401a8225003e00140178e7d08fa1b62009c003006a0034009800702e900560018035001a005400980071be1004e005806d0026002200ac00b00da00d4004801900061674112801f001a001470280138406173c16381ea800b002c00e802700120ec412c80df0f021c7c2f385a700a2080c0104003803216842ce8035003e00ac0118003000a010c039800b073e007c38587150f9e1f040098121002e105485386d9217d004e00f803700a90016005801f01ca001c005801d000a015c004802300060a3c11280190b42004c36c8847003a) (packedGroup 3 0x3b00160034000859d0012000c0ee801b03c20adc349826d03e500060058001000a00240018add000e007c021804103ba07d4008803500a6003c01284a90972063c0288e2901863ad2007c00b000200240018add029e007c0218041001e01f423e400f80160074000800900062b740a7801f008601040ee81f50e0e1254393841502fa105c70e829d1e690016036801b0b4218742d985c300160004004800303ba006c0f082b70d26003456e86e50cf219c42a086830c8a467a000c00b001206e41e3804700362494006800303c20adc2d181570002191c002803b001e0e72000c00b00da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38142 : (runProg 6 (evenMask 217) (s38142,get4 s38142 0) p38142).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def s18270 : Store4 := (N (N (N (N (N (L 90117 9371846809433940754486 90117 90117) (L 67623924949035 945866977925742600 67623924949035 67623924949035) (L 892965 135247849947240 892965 892965) (lf 3359103)) (N (L 46731190542357 10804641800 46731190542357 46731190542357) (L 2105521 1125976880844734476 2105521 2105521) (lf 136905641320629) (lf 9297915701458217795608)) (N (L 270361 909817295487451172 270361 270361) (L 50033618231379 81370840186900 50033618231379 50033618231379) (lf 9445881521099733975230) (lf 7600833263271384809500)) (N (L 16040452267 130852689133672 16040452267 16040452267) (L 14967070931 93465468256298 14967070931 14967070931) (lf 3391797) (lf 7822320299542938452008))) (N (N (L 9740205143287027277828 9298086856935755857978 9740205143287027277828 9740205143287027277828) (L 4094074925 666609712007069708 4094074925 4094074925) (lf 16846250187) (lf 7895981161854204739600)) (N (L 954862087519273109 725160913262510092 954862087519273109 954862087519273109) (L 14497218761 90167201529870 14497218761 14497218761) (lf 1684415537855774774) (lf 9371729699350954491928)) (N (L 15503646889 1157562554597195818 15503646889 15503646889) (L 14295916693 81371109064724 14295916693 14295916693) (lf 3260675) (lf 7379454321087469649950)) (N (L 16174686377 1157562559697469558 16174686377 16174686377) (L 14832853205 111057654333490 14832853205 14832853205) (lf 3457353) (lf 7600842279266732589100))) (N (N (L 81000834017446539126980612 8855401035659521736776 81000834017446539126980612 81000834017446539126980612) (L 1564735 6272631652368769122316 1564735 1564735) (lf 69826572574767) (lf 7526974227183351070744)) (N (L 972878685320454292 93469293232142 972878685320454292 972878685320454292) (L 14832738507 137447141326862 14832738507 14832738507) (lf 69827377979451) (lf 7896044216647034552344)) (N (L 1342104577746755594 115459526115398 1342104577746755594 1342104577746755594) (L 7986667591 90167201644580 7986667591 7986667591) (lf 3211535) (lf 7896134291938117009438)) (N (L 134702591025301 6979436552 134702591025301 134702591025301) (L 17114587355 1126015363751493702 17114587355 17114587355) (lf 3391829) (lf 7896026214343152943150))) (N (N (L 9346855575561 9372062995410194464846 9346855575561 9346855575561) (L 9371806279240076607646 945832893065248780 9371806279240076607646 9371806279240076607646) (lf 1153054011731607728) (lf 9150296712871999160344)) (N (L 10478164998020239958028 141303619682318 10478164998020239958028 10478164998020239958028) (L 130856783577295 135247849947150 130856783577295 130856783577295) (lf 68727732084845) (lf 9298086838244058185752)) (N (L 90673421238059478307602444 141300801044554 90673421238059478307602444 90673421238059478307602444) (L 16711885015 9224317882944665042980 16711885015 16711885015) (lf 3359007) (lf 9371756729744811786280)) (N (L 1515577 90166933094408 1515577 1515577) (L 2105565 1071967769371443274 2105565 2105565) (lf 3482023) (lf 9150548926545760272430)))) (N (N (N (L 872488965 8855401025763917086774 872488965 872488965) (L 138001394393259 115455700910088 138001394393259 138001394393259) (L 2023655 1126034055449444456 2023655 2023655) (lf 7526956208386795044880)) (N (L 46732801187861 10804936712 46732801187861 46732801187861) (L 14228750536 9224470992137856385036 14228750536 14228750536) (lf 136905641074869) (lf 7527046284777389129752)) (N (L 1319065 141298653085738 1319065 1319065) (L 119861130461395 81371108786196 119861130461395 119861130461395) (lf 1056893) (lf 9371765730346996776988)) (N (L 3288719377 141303753916520 3288719377 3288719377) (L 14698569931 945849387216158762 14698569931 14698569931) (lf 3350935) (lf 9298059825442386935848))) (N (N (L 2885787659 9150548933142830039098 2885787659 2885787659) (L 8389107757 909804095508955148 8389107757 8389107757) (lf 8389533805) (lf 9371765723749927010320)) (N (L 5838725145 765700456734605324 5838725145 5838725145) (L 1486237360290619402 93465468026894 1486237360290619402 1486237360290619402) (lf 9150697582724241866934) (lf 7896017195049270280216)) (N (L 1892527 115459526115378 1892527 1892527) (L 134704738771093 9224443974938138624020 134704738771093 134704738771093) (lf 3350935) (lf 8043537107742221467678)) (N (L 1378133375436873746 945832893064773640 1378133375436873746 1378133375436873746) (L 14832804045 1071972167417741362 14832804045 14832804045) (lf 3293515) (lf 7379535393577343860780))) (N (N (L 112160656195725 9372081006510169096264 112160656195725 112160656195725) (L 4228309039 738667311682322444 4228309039 4228309039) (lf 1648386740299874350) (lf 6346391613663047041048)) (N (L 14698143901 17247551502 14698143901 14698143901) (L 990906280989769868 1071967769371164686 990906280989769868 990906280989769868) (lf 1702428837122097210) (lf 7896107267041817853976)) (N (L 129205167038635 17247862854 129205167038635 129205167038635) (L 135254427492562 90166933372964 135254427492562 135254427492562) (lf 3178773) (lf 6715398561528040243240)) (N (L 846777897163456660 738671705165299720 846777897163456660 846777897163456660) (L 14967038111 135247849914438 14967038111 14967038111) (lf 3318163) (lf 8855274920576303972398))) (N (N (L 82209907429036952849055752 9150666042126304673878 82209907429036952849055752 82209907429036952849055752) (L 1564857 1107962482066505740 1564857 1564857) (lf 16846332147) (lf 6420223625954293252120)) (N (L 12684861581 738678859507204116 12684861581 12684861581) (L 5436416017 7748371182666264117268 5436416017 5436416017) (lf 1153060609606779068) (lf 9150548914451132366872)) (N (L 97318390243469 1157560357721391178 97318390243469 97318390243469) (L 14564368537 1107975676206317604 14564368537 14564368537) (lf 3195179) (lf 7896026211044618059816)) (N (L 8120639513 93465468026888 8120639513 8120639513) (L 1777825 115455969525842 1777825 1777825) (lf 3408249) (lf 9372026949020989390894)))) (N (N (N (L 2483134469 7822320309438543102010 2483134469 2483134469) (L 16845889723 134148204068872 16845889723 16845889723) (L 8121032777 1108019656671527020 8121032777 8121032777) (lf 7600761199080276983824)) (N (L 99516339658901 115459526115336 99516339658901 99516339658901) (L 1468220762757857351 909808493555515406 1468220762757857351 1468220762757857351) (lf 1135041812513849524) (lf 6862972505321892069400)) (N (L 99517413531813 1157540564364312618 99517413531813 99517413531813) (L 1744981 7748542319452104507412 1744981 1744981) (lf 2105597) (lf 7600977378459460927516)) (N (L 7583703057 135250735710316 7583703057 7583703057) (L 6241869909 1098971775352274986 6241869909 6241869909) (lf 3506497) (lf 9150512894450206359592))) (N (N (L 5033517067 9150666026733141884986 5033517067 5033517067) (L 12685107357 6051198665889813790732 12685107357 12685107357) (lf 68727060930605) (lf 7896134284241535614992)) (N (L 1252047977422454802 1157540562351046668 1252047977422454802 1252047977422454802) (L 119860593524939 115454224252942 119860593524939 119860593524939) (lf 113643749955258445950812216) (lf 7822239225953552613400)) (N (L 57727112224777 17247862834 57727112224777 57727112224777) (L 9003002018649834406036 7748398213060121411620 9003002018649834406036 9003002018649834406036) (lf 3514795) (lf 8043555122140730982430)) (N (L 64324987412517 1107962482066030600 64324987412517 64324987412517) (L 14832738461 134148204068914 14832738461 14832738461) (lf 3457357) (lf 9150485875051465343020))) (N (N (L 25840603766799 8043744299713359953998 25840603766799 25840603766799) (L 12819325103 9224110704167666089996 12819325103 12819325103) (lf 9372026984762366017742) (lf 6862900447727854010392)) (N (L 14631026844 141301337702414 14631026844 14631026844) (L 61028197556239 1108000964973576206 61028197556239 61028197556239) (lf 140204578857147) (lf 9298059816646293913624)) (N (L 128655344124075 135250735710278 128655344124075 128655344124075) (L 5973401685 909817291930681380 5973401685 5973401685) (lf 3277079) (lf 8855220874082240544808)) (N (L 1499191 81370839941128 1499191 1499191) (L 1056861 135247849947206 1056861 1056861) (lf 3473761) (lf 7600959373956556062766))) (N (N (L 172051 9372026973210245202010 172051 172051) (L 1548473 9002920912068589207564 1548473 1548473) (lf 16846315731) (lf 7379454317788934766616)) (N (L 4228112399 88520618557460 4228112399 4228112399) (L 16174948559 9224110708565712601108 16174948559 16174948559) (lf 69826975227999) (lf 9372080980121890029592)) (N (L 846773498580123788 141301337915474 846773498580123788 846773498580123788) (L 1794139 1107975676206350372 1794139 1794139) (lf 3326251) (lf 7379535391378320605224)) (N (L 16711622839 6979731464 16711622839 16711622839) (L 1925351 1126015363751673938 1925351 1925351) (lf 3219847) (lf 7822320306140008218676)))) (N (N (N (L 40133315338245 8855355991966666555450 40133315338245 40133315338245) (L 4094124085 135247849947144 4094124085 4094124085) (lf 66527500509225) (lf 7526983229984559317008)) (N (L 98966516727957 130852689133576 98966516727957 98966516727957) (L 179226167328839 90163309215758 179226167328839 179226167328839) (lf 69827109511223) (lf 7822203197156533583896)) (N (L 12282355881 1157555957527330858 12282355881 12282355881) (L 14564368595 9224281845351552991252 14564368595 14564368595) (lf 3195139) (lf 6420223629252828135454)) (N (L 11879686313 1157560360137310318 11879686313 11879686313) (L 8389369941 7248330802 8389369941 8389369941) (lf 3260743) (lf 9150548923247225389096))) (N (N (L 42334217707533 9371864833728054919240 42334217707533 42334217707533) (L 16980091061 666609717644263436 16980091061 16980091061) (lf 7315497005) (lf 6198808653873847435288)) (N (L 3825410069 1098966829160628236 3825410069 3825410069) (L 1679437 134148203626510 1679437 1679437) (lf 1153058410315055288) (lf 9297978751853001097240)) (N (L 101166882300068 141303753916466 101166882300068 101166882300068) (L 65426781003847 9076563786369625047076 65426781003847 65426781003847) (lf 3326217) (lf 7896017198347805163550)) (N (L 93091568025196665124454420 3355557896 93091568025196665124454420 93091568025196665124454420) (L 6376087583 111057654333510 6376087583 6376087583) (lf 3227987) (lf 9371873825534146887724))) (N (N (L 9961593097067841052682 9371909873022863589454 9961593097067841052682 9961593097067841052682) (L 12819292319 765688909715030028 12819292319 12819292319) (lf 9372026984762097385646) (lf 7822131139562495524888)) (N (L 1286173 17247862798 1286173 1286173) (L 1071978771065200842 135247849914382 1071978771065200842 1071978771065200842) (lf 9372081034555501002938) (lf 7896134288639582126104)) (N (L 33538124898317 945866983227408458 33538124898317 33538124898317) (L 8120901705 945846088681275428 8120901705 8120901705) (lf 3391773) (lf 7600869298665473605672)) (N (L 7986470967 1125981278890524680 7986470967 7986470967) (L 1827025 111057923014730 1827025 1827025) (lf 3309935) (lf 9298059828740921819182))) (N (N (L 679955 9372081032898448162936 679955 679955) (L 1515697 76973062553612 1515697 1515697) (lf 68727597867061) (lf 7895963151853741735960)) (N (L 122058542678175 945844442366623764 122058542678175 122058542678175) (L 14027432081 765693307761541140 14027432081 14027432081) (lf 140204578889967) (lf 7600770212876601507868)) (N (L 34637770743823 1108000967859552338 34637770743823 34637770743823) (L 67626072694859 9224480012531250675748 67626072694859 67626072694859) (lf 3195187) (lf 8043618178033072422952)) (N (L 12416524441 7248330760 12416524441 12416524441) (L 893033 9076870056433054236754 893033 893033) (lf 3342715) (lf 7896044233139708969014))))) (N (N (N (N (L 155653 9371864823832450269238 155653 155653) (L 11585104751533025091634 111057654333448 11585104751533025091634 11585104751533025091634) (L 958501 137447141638248 958501 958501) (lf 3383707)) (N (L 29138736029701 88520618311688 29138736029701 29138736029701) (L 2105505 9003083041655174840332 2105505 2105505) (lf 134706483601589) (lf 9371702677753190219800)) (N (L 270353 141298250874916 270353 270353) (L 1522263958689046546 81371108622356 1522263958689046546 1522263958689046546) (lf 9445881518900173848766) (lf 7895981168451274506268)) (N (L 16040583343 141303216980072 16040583343 16040583343) (L 14967070923 93465736691754 14967070923 14967070923) (lf 3424565) (lf 7896107275837910876200))) (N (N (L 9740205152083120300036 9371873833230728282170 9740205152083120300036 9740205152083120300036) (L 4094074909 765688905285615628 4094074909 4094074909) (lf 16846250155) (lf 7379481334988652527632)) (N (L 2080579603 1157506477490077708 2080579603 2080579603) (L 1663051 1107975676205760526 1663051 1663051) (lf 9372063017957968363734) (lf 6715425574329711493144)) (N (L 1892521 10805100594 1892521 1892521) (L 134704470319253 1098959680724336660 134704470319253 134704470319253) (lf 3293443) (lf 7600815249972386922526)) (N (L 32439284441139 76966753566728 32439284441139 32439284441139) (L 14832853197 111057922768946 14832853197 14832853197) (lf 3539273) (lf 8855220876281263800364))) (N (N (L 112711552868493 9150548940839411433544 112711552868493 112711552868493) (L 4228341815 738667308058443788 4228341815 4228341815) (lf 62129856700463) (lf 7600761203478323494936)) (N (L 118759605141657 10804936718 118759605141657 118759605141657) (L 13758980237 945866977925742606 13758980237 13758980237) (lf 68727731871803) (lf 7527172385566955733016)) (N (L 1342104577880973322 141301337702470 1342104577880973322 1342104577880973322) (L 135804653068499 1098968476816916516 135804653068499 135804653068499) (lf 3244303) (lf 8043744273325080887326)) (N (L 103915996881045 7247872008 103915996881045 103915996881045) (L 14967070879 7248609350 14967070879 14967070879) (lf 3424597) (lf 9150404811357684154414))) (N (N (L 26939175854089 9372026969911710318676 26939175854089 26939175854089) (L 499769 76973062275084 499769 499769) (lf 1153054011731607728) (lf 9297870665461944008728)) (N (L 85837127663781805736230924 135250735710222 85837127663781805736230924 85837127663781805736230924) (L 130856783569098 137447141638158 130856783569098 130856783569098) (lf 114852675792889672658288700) (lf 9371873814539030609944)) (N (L 97318390292645 1071967772794011722 97318390292645 97318390292645) (L 14564384921 90167202086948 14564384921 14564384921) (lf 3490079) (lf 7379517376979811090472)) (N (L 3825655861 90167201529864 3825655861 3825655861) (L 1810593 1098989367538319434 1810593 1810593) (lf 3252619) (lf 9371909855430677545006)))) (N (N (N (L 1409359877 9372026953419035902006 1409359877 1409359877) (L 16845873339 115455969345544 16845873339 16845873339) (L 8121098345 1099009158747635820 8121098345 8121098345) (lf 7600743184681767469072)) (N (L 46732801122309 17247551496 46732801122309 46732801122309) (L 1671368 738671705165299726 1671368 1671368) (lf 1135043461982863572) (lf 7600833261072361553944)) (N (L 1319057 93469293461546 1319057 1319057) (L 133055269994707 1071938082557181972 133055269994707 133055269994707) (lf 1056889) (lf 7379535384781250838556)) (N (L 3288702993 141304022384744 3288702993 3288702993) (L 16846119123 945849387484594218 16846119123 16846119123) (lf 3375425) (lf 7822347321140702724136))) (N (N (L 5033271307 9298122885732774887482 5033271307 5033271307) (L 8389107741 945832893064790028 8389107741 8389107741) (lf 7584194637) (lf 7600959357463881646096)) (N (L 5838921753 88520081850380 5838921753 5838921753) (L 120410416455883 93465736462350 120410416455883 120410416455883) (lf 9372063017957162926262) (lf 7379517368183718068248)) (N (L 1892535 141301337702450 1892535 1892535) (L 16443482325 9224480003735157653524 16443482325 16443482325) (lf 3416479) (lf 9150341752166807830558)) (N (L 1482805 76972793364488 1482805 1482805) (L 16980353237 1098993765584617522 16980353237 16980353237) (lf 3342667) (lf 8855274919476792344620))) (N (N (L 112161729937549 9372026965513663807564 112161729937549 112161729937549) (L 8523341879 738667311950757900 8523341879 8523341879) (lf 132507191861423) (lf 6420178589958019465240)) (N (L 14698373277 111061479538702 14698373277 14698373277) (L 1695823 115455700910094 1695823 1695823) (lf 1702429936633724986) (lf 8043681219631762702360)) (N (L 102266259734699 130852689133638 102266259734699 102266259734699) (L 135254830153943 90167201808420 135254830153943 135254830153943) (lf 3277077) (lf 7379481348182792060968)) (N (L 1098981675520925860 765693303332175880 1098981675520925860 1098981675520925860) (L 17114587343 137447141605446 17114587343 17114587343) (lf 3375457) (lf 9150422825756193669166))) (N (N (L 936845490254913676 9372026971011221946454 936845490254913676 936845490254913676) (L 1564849 1125976880844423180 1564849 1564849) (lf 16443662547) (lf 6641584554839210524696)) (N (L 14832345229 1157515274120101908 14832345229 14832345229) (L 7583965201 738671709728833556 7583965201 7583965201) (lf 1153060609204125884) (lf 9371909843336049639448)) (N (L 103915460010125 1157562556744679498 103915460010125 103915460010125) (L 16711885001 1125990074984235044 16711885001 16711885001) (lf 3244331) (lf 8043600163634562908200)) (N (L 12416639157 93465736462344 12416639157 12416639157) (L 2105553 1071972167417921618 2105553 2105553) (lf 3424633) (lf 9372062977818008420398)))) (N (N (N (L 2483200005 7896107285733515526202 2483200005 2483200005) (L 16845856939 135247849914376 16845856939 16845856939) (L 66528037642313 1126034055449444460 66528037642313 66528037642313) (lf 7895909104260166680592)) (N (L 117108525703317 115457378631688 117108525703317 117108525703317) (L 1468220762757857351 945837291111350286 1468220762757857351 1468220762757857351) (lf 1135043461982617780) (lf 7379481339386699038744)) (N (L 11544101029 93469293740074 11544101029 11544101029) (L 64327135158293 909808495569223700 64327135158293 64327135158293) (lf 2105593) (lf 8043744272225569259548)) (N (L 11879702701 141303753916524 11879702701 11879702701) (L 6241869901 1107978974741233706 6241869901 6241869901) (lf 3162439) (lf 7896161319033439420456))) (N (N (L 1155085 9298239979323086733370 1155085 1155085) (L 16980091067 6272559594774731063308 16980091067 16980091067) (lf 62129722466349) (lf 9372026932528314974224)) (N (L 1252047979033067538 88520082128908 1252047979033067538 1252047979033067538) (L 128656686547147 6979731470 128656686547147 128656686547147) (lf 113643749955258445145505848) (lf 7896026202248525037592)) (N (L 89464347826477860678565896 141303216980018 89464347826477860678565896 89464347826477860678565896) (L 1761367 765702103586127908 1761367 1761367) (lf 3547567) (lf 7379481342685233922078)) (N (L 64324987412501 1125976880843948040 64324987412501 64324987412501) (L 1826911 135247849914418 1826911 1826911) (lf 3490125) (lf 7600977387255553949740))) (N (N (L 43432789811215 8855401038958056620110 43432789811215 43432789811215) (L 12819325087 7453250294686092181516 12819325087 12819325087) (lf 9372026984762366017710) (lf 7379409281792660979736)) (N (L 119859250970780 10805379086 119859250970780 119859250970780) (L 61029271330887 7248609294 61029271330887 61029271330887) (lf 140204578660539) (lf 9371846792941266337816)) (N (L 1417261 141303753916486 1417261 1417261) (L 5973401673 9002920925262728740900 5973401673 5973401673) (lf 3293463) (lf 9150368779262130241576)) (N (L 3825655859 81371108376584 3825655859 3825655859) (L 106390194915959185433296928 137447141638214 106390194915959185433296928 106390194915959185433296928) (lf 3514795) (lf 7822320302841473335342))) (N (N (L 3422724115 9298276037806919712880 3422724115 3422724115) (L 1548465 945832894810177548 1548465 1548465) (lf 1126035163149394130) (lf 7527028270378879615000)) (N (L 6375596047 88520618721300 6375596047 6375596047) (L 14027448465 765693303869227028 14027448465 14027448465) (lf 115457138711704186634616894) (lf 6198817663272125448220)) (N (L 846773498580074636 1157555960211685458 846773498580074636 846773498580074636) (L 67626206978131 1125990074984267812 67626206978131 67626206978131) (lf 3391789) (lf 7600896320263237877800)) (N (L 12416622761 7248166920 12416622761 12416622761) (L 1990887 1071972167417954386 1990887 1990887) (lf 3244411) (lf 7896107282434980642868)))) (N (N (N (L 22541666230281 9298077849736501100602 22541666230281 22541666230281) (L 4094124077 137447141638152 4094124077 4094124077) (lf 16846282987) (lf 7600770206279531741200)) (N (L 116558702772373 141303619682312 116558702772373 116558702772373) (L 1646665 909817289648668686 1646665 1646665) (lf 66528440148023) (lf 7895990173451506008088)) (N (L 1433769 1157559256062263338 1433769 1433769) (L 14832804051 945837292588253204 14832804051 14832804051) (lf 3219847) (lf 6641584558137745408030)) (N (L 11879686289 1157562559160598638 11879686289 11879686289) (L 6241820701 135247849635890 6241820701 6241820701) (lf 3293511) (lf 9371909852132142661672))) (N (N (L 42334217805837 8855365006862502707272 42334217805837 42334217805837) (L 12684992669 8781316788803793485836 12684992669 12684992669) (lf 68726792233005) (lf 6346382606463792283672)) (N (L 5972893717 1157559254048997388 5972893717 5972893717) (L 59928551710733 115454224416782 59928551710733 59928551710733) (lf 1153058410180837560) (lf 9371765728147973521432)) (N (L 1400875 141304022384690 1400875 1400875) (L 5839151175 909817289648783396 5839151175 5839151175) (lf 3178765) (lf 7896026205547059920926)) (N (L 93091568025198314593222676 4697735176 93091568025198314593222676 93091568025198314593222676) (L 8523604047 111057922768966 8523604047 8523604047) (lf 3277139) (lf 9372026947921477763116))) (N (N (L 9961593105863934074890 9150666037728258162766 9961593105863934074890 9961593105863934074890) (L 12819226783 9002776796880513089548 12819226783 12819226783) (lf 9372022478413690945710) (lf 7895918115857467949080)) (N (L 10478020867438799912972 130852689133582 10478020867438799912972 10478020867438799912972) (L 122059751022794 137447141605390 122059751022794 122059751022794) (lf 9372081034554964132026) (lf 8043708241229526974488)) (N (L 59926403964941 111061479784522 59926403964941 59926403964941) (L 8120901657 945846088949710884 8120901657 8120901657) (lf 3440925) (lf 7822230227550390878248)) (N (L 16577405111 90163309215752 16577405111 16577405111) (L 2105567 1071967769371410506 2105567 2105567) (lf 3342703) (lf 7896134300734210031662))) (N (N (L 5570453523 88520082333708 5570453523 5570453523) (L 1515681 1098955282677825548 1515681 1515681) (lf 8121131061) (lf 8043537104443686584344)) (N (L 1318945 141297177133076 1318945 1318945) (L 16174948553 9076563777573532024852 16174948553 16174948553) (lf 140204578889919) (lf 7379454319987958022172)) (N (L 61026049810447 1157560358258262098 61026049810447 61026049810447) (L 12765696389844770185298 945849385739501610 12765696389844770185298 12765696389844770185298) (lf 3277107) (lf 9371783751342576058408)) (N (L 16711622825 130849266253832 16711622825 16711622825) (L 958569 9224444009022999085138 958569 958569) (lf 3375485) (lf 7822320307239519846454))))) (N (N (N (N (L 155659 7896134305132256542774 155659 155659) (L 11585104751533025091626 111057922768904 11585104751533025091626 11585104751533025091626) (L 16577847527 1099009158747635816 16577847527 16577847527) (lf 5756068777307456864272)) (N (L 46730922074117 90170758299656 46730922074117 46730922074117) (L 9445588753034933305504 9076870017950147264524 9445588753034933305504 9445588753034933305504) (lf 139104933028053) (lf 6420241640352802766872)) (N (L 1319071 90168611405860 1319071 1319071) (L 1522266157712302098 945837291111759892 1522266157712302098 1522266157712302098) (lf 2105473) (lf 7379481341585722294300)) (N (L 1071961176731410602 141303619682408 1071961176731410602 1071961176731410602) (L 16846151899 909820590197129258 16846151899 16846151899) (lf 3359035) (lf 8043681228427855724584))) (N (N (L 9740205152083657170948 8043744288718243676218 9740205152083657170948 9740205152083657170948) (L 8389107765 76969169502220 8389107765 8389107765) (lf 15772246187) (lf 7895990169053459496976)) (N (L 5838675987 738667307118895116 5838675987 5838675987) (L 1486230763086635018 1125990074983677966 1486230763086635018 1486230763086635018) (lf 9372063017957968363702) (lf 7379508360984463310872)) (N (L 1499311 17247551538 1499311 1499311) (L 16443449557 1098959680724369428 16443449557 16443449557) (lf 3318163) (lf 7822176178857304195102)) (N (L 1378131176279400466 765688905285599240 1378131176279400466 1378131176279400466) (L 16980353243 115455700910130 16980353243 16980353243) (lf 3195211) (lf 9371729710346070769708))) (N (N (L 112711552966797 9372026963314640552008 112711552966797 112711552966797) (L 4228341791 7453223273088327909388 4228341791 4228341791) (lf 69826438094895) (lf 8043483061248158040088)) (N (L 972878685320454292 17247387662 972878685320454292 972878685320454292) (L 14027432077 111057654333454 14027432077 14027432077) (lf 69827243499579) (lf 7600959361861928157208)) (N (L 102816082665643 17247830086 102816082665643 102816082665643) (L 1108007568621101266 1107975676205875236 1108007568621101266 1108007568621101266) (lf 3408145) (lf 7379472340983537303592)) (N (L 134702859460773 130849265795080 134702859460773 134702859460773) (L 14967038159 130849266532422 14967038159 14967038159) (lf 3359067) (lf 7600896323561772761134))) (N (N (L 44531361898505 9298140915524447191126 44531361898505 44531361898505) (L 96718788214909369626001440 1071933684510670860 96718788214909369626001440 96718788214909369626001440) (lf 140753663295664) (lf 9371657641756916432920)) (N (L 10537312397 141303753916430 10537312397 10537312397) (L 5436448841 738671706104954900 5436448841 5436448841) (lf 114852675792886373586534460) (lf 7896161310237346398232)) (N (L 103915460059301 1157555959674814538 103915460059301 103915460059301) (L 14564368585 1071946878650482724 14564368585 14564368585) (lf 3457321) (lf 7600878305864728363048)) (N (L 8120639543 1107975676205760520 8120639543 8120639543) (L 1777873 1126010965705195594 1777873 1777873) (lf 3277175) (lf 9150666020136072118318)))) (N (N (N (L 2483101701 9372062982216054931510 2483101701 2483101701) (L 12819325099 1071972167417741320 12819325099 12819325099) (L 7584161865 1108016358136594540 7584161865 7584161865) (lf 7895891089861657165840)) (N (L 83417800140907063963435012 111061479538696 83417800140907063963435012 83417800140907063963435012) (L 1736904 81367216062478 1736904 1736904) (lf 1135043461982863540) (lf 6641611576436974796824)) (N (L 1351717 141298653249578 1351717 1351717) (L 133055538430163 1107966880113016852 133055538430163 133055538430163) (lf 1056881) (lf 9150485866255372320796)) (N (L 7583703085 141303216980076 7583703085 7583703085) (L 16846119115 93465736970282 16846119115 16846119115) (lf 3408193) (lf 7896134297435675148328))) (N (N (L 2885804043 9371909862027747311674 2885804043 2885804043) (L 12685107381 76972793380876 12685107381 12685107381) (lf 7584194605) (lf 7600977371862391160848)) (N (L 5838921759 909815644810723340 5838921759 5838921759) (L 129206509478091 4698030094 129206509478091 129206509478091) (lf 9372058511608756486326) (lf 7527091320773662916632)) (N (L 126456052433064 10805379122 126456052433064 126456052433064) (L 14832803989 765702099962249252 14832803989 14832803989) (lf 3449251) (lf 7527046288075924013086)) (N (L 64325524299827 76973061799944 64325524299827 64325524299827) (L 14832803997 1108000964973576242 14832803997 14832803997) (lf 3375437) (lf 7822320301741961707564))) (N (N (L 112161730035853 9372062994310682837068 112161730035853 112161730035853) (L 4228243487 9002749775282748817420 4228243487 4228243487) (lf 140203773485231) (lf 6641539518842936737816)) (N (L 14698373279 141300800765966 14698373279 14698373279) (L 61028197556295 115455969345550 61028197556295 61028197556295) (lf 140204713140467) (lf 8855337958876459368472)) (N (L 128654538801323 141303216980038 128654538801323 128654538801323) (L 135254830145746 7748542328248197529636 135254830145746 135254830145746) (lf 3211543) (lf 7600842277067709333544)) (N (L 1098981675520925844 81367216062472 1098981675520925844 1098981675520925844) (L 14966972575 130849266565190 14966972575 14966972575) (lf 3408225) (lf 9297996778346138517550))) (N (N (L 114361021759633 9372062999808240975958 114361021759633 114361021759633) (L 1564833 909804097522712588 1564833 1564833) (lf 16846348531) (lf 6715371531134182948888)) (N (L 8117414157133615890572 765700457271476244 8117414157133615890572 8117414157133615890572) (L 14027448525 738671709997269012 14027448525 14027448525) (lf 2089087) (lf 9372026936926361485336)) (N (L 6936768500368374268044 115459526295634 6936768500368374268044 6936768500368374268044) (L 14564270233 1071946878650515492 14564270233 14564270233) (lf 3260715) (lf 9150404808059149271080)) (N (L 12416639145 4698030088 12416639145 12416639145) (L 1712289 1098993765584797778 1712289 1712289) (lf 3473785) (lf 7896026217641687826484)))) (N (N (N (L 13745036271621 8043681238323460374586 13745036271621 13745036271621) (L 1126004373065261226 137447141605384 1126004373065261226 1126004373065261226) (L 66528037642281 1126035154961088620 66528037642281 66528037642281) (lf 6346391609265000529936)) (N (L 117110136316053 141301337702408 117110136316053 117110136316053) (L 179225630408775 81370839941134 179225630408775 179225630408775) (lf 2023543) (lf 7527055291976643887128)) (N (L 12080971941 141298653528106 12080971941 12080971941) (L 12544200349672429731860 8781559987581718446100 12544200349672429731860 12544200349672429731860) (lf 2105585) (lf 9372026939125384740892)) (N (L 11879702697 141304022384748 11879702697 11879702697) (L 6241869853 115454224416818 6241869853 6241869853) (lf 3211591) (lf 8043744278822639026216))) (N (N (L 24740957921293 9298276008120105762874 24740957921293 24740957921293) (L 12685058221 666609714020384780 12685058221 12685058221) (lf 8389501005) (lf 9372080975723843518480)) (N (L 1252047979033116690 88520082161676 1252047979033116690 1252047979033116690) (L 128657491853515 7248166926 128657491853515 128657491853515) (lf 113643749955257345633878072) (lf 8043600154838469885976)) (N (L 11879653541 141303619682354 11879653541 11879653541) (L 5973401683 765702103854563364 5973401683 5973401683) (lf 3383707) (lf 7895990176750040891422)) (N (L 64324987297813 81365202747400 64324987297813 64324987297813) (L 6376087639 134148204101682 6376087639 6376087639) (lf 3162451) (lf 7896134299634698403884))) (N (N (L 43433863553039 9150548944137946316878 43433863553039 43433863553039) (L 17114325179 7748398199865981878284 17114325179 17114325179) (lf 8855513644349823500462) (lf 7526983234382605828120)) (N (L 14631256220 17247830030 14631256220 14631256220) (L 61028197523471 130849266532366 61028197523471 61028197523471) (lf 9372081034555501134042) (lf 7600977376260437671960)) (N (L 24741897609229 137449758998598 24741897609229 24741897609229) (L 8120901719 9076707901557701165092 8120901719 8120901719) (lf 3326231) (lf 6715425583125804515368)) (N (L 4228309043 1071938082556772360 4228309043 4228309043) (L 1827037 945866979402203210 1827037 1827037) (lf 3211631) (lf 8855337970971087274030))) (N (N (L 5570207763 9372063014101892137072 5570207763 5570207763) (L 1548449 8781596011980690964492 1548449 1548449) (lf 2007157) (lf 7600815246673852039192)) (N (L 10551960982613844549646 909815645347594260 10551960982613844549646 10551960982613844549646) (L 14027432137 7748398204264028389396 14027432137 14027432137) (lf 115457138711704186097745982) (lf 6346391615862070296604)) (N (L 1433647 1098993768604794962 1433647 1433647) (L 52232909905995 9076897052742051069988 52232909905995 52232909905995) (lf 3457325) (lf 7822257249148155150376)) (N (L 12416622745 115454224416776 12416622745 12416622745) (L 1990891 1098993765584830546 1990891 1990891) (lf 3277179) (lf 8043681235024925491252)))) (N (N (N (L 40133852274697 7896134307331279798330 40133852274697 40133852274697) (L 4094124061 1108016358136594440 4094124061 4094124061) (lf 16040943819) (lf 7895918111459421437968)) (N (L 116560313385109 135250735710216 116560313385109 116560313385109) (L 57729259986953 945846087204503566 57729259986953 57729259986953) (lf 69826975031351) (lf 8043564126041450856472)) (N (L 15503581353 1107978977626996778 15503581353 15503581353) (L 121510330785941 945837292856688660 121510330785941 121510330785941) (lf 3227907) (lf 6715371534432717832222)) (N (L 16174686381 1157560360539963508 16174686381 16174686381) (L 8389369933 137447141326898 8389369933 8389369933) (lf 3342663) (lf 9372026945722454507560))) (N (N (L 80999653353768227677749252 9150512912042392404040 80999653353768227677749252 80999653353768227677749252) (L 16980091053 9076464693983683182604 16980091053 16980091053) (lf 1957999) (lf 6420169582758764707864)) (N (L 101165808427156 88520618311694 101165808427156 101165808427156) (L 12249124504285802504204 6979895310 12249124504285802504204 12249124504285802504204) (lf 2056315) (lf 7379535382582227583000)) (N (L 32438747504683 111061479538758 32438747504683 32438747504683) (L 7986667603 945846087204618276 7986667603 7986667603) (lf 3244301) (lf 7600959365160463040542)) (N (L 101716973625493 111055640576008 101716973625493 101716973625493) (L 14967070935 115455700910150 14967070935 14967070935) (lf 3293523) (lf 9372080991117006307372))) (N (N (L 9961593105864873598986 9298239990318203011150 9961593105864873598986 9961593105864873598986) (L 17114325167 9076563773175485513740 17114325167 17114325167) (lf 62129856946281) (lf 8043492068447412797464)) (N (L 10478164982626875768844 141303216979982 10478164982626875768844 10478164982626875768844) (L 130855844045002 130849266565134 130855844045002 130855844045002) (lf 9298289549712696230074) (lf 8855364980474223640600)) (N (L 59926403915789 141300801011786 59926403915789 59926403915789) (L 14564384981 9002956954059747770404 14564384981 14564384981) (lf 3473693) (lf 7896017203845363302440)) (N (L 16577454263 909817289648668680 16577454263 16577454263) (L 1826977 1098989367538286666 1826977 1826977) (lf 3408241) (lf 8855364992568851546158))) (N (N (L 1220629 10805583886 1220629 1220629) (L 2105529 1125976880844701708 2105529 2105529) (lf 66528305913909) (lf 8855193843688383250456)) (N (L 270367 141297177165844 270367 270367) (L 14027399313 81368558485524 14027399313 14027399313) (lf 140204310388927) (lf 7600815248872875294748)) (N (L 16040468655 1157562557281550418 16040468655 16040468655) (L 14832853203 93465468092458 14832853203 14832853203) (lf 3309875) (lf 7527172394363048755240)) (N (L 16711622809 134148203790344 16711622809 16711622809) (L 860197 130849266565224 860197 860197) (lf 3391869) (lf 7896107283534492270646))))) (N (N (N (N (L 141838208024580 9150512902146787754038 141838208024580 141838208024580) (L 12685107371 1071967769371164680 12685107371 12685107371) (L 1958119 1108019656671527016 1958119 1958119) (lf 6346364587667236257808)) (N (L 46732801155093 93469293232136 46732801155093 46732801155093) (L 14295867593 9076897039547911536652 14295867593 14295867593) (lf 139104933028021) (lf 7379472332187444281368)) (N (L 1319069 93469293297706 1319069 1319069) (L 1522266157846519826 81370840350740 1522266157846519826 1522266157846519826) (lf 1056895) (lf 7379517370382741323804)) (N (L 3288719405 135250735710312 3288719405 3288719405) (L 138003407855819 909820590465564714 138003407855819 138003407855819) (lf 3506491) (lf 9150485872852442087464))) (N (N (L 1006739467 8855401027962940342330 1006739467 1006739467) (L 4094009373 76970511679500 4094009373 4094009373) (lf 1126030764498567338) (lf 7896026197850478526480)) (N (L 3691241497 738667313360044044 3691241497 3691241497) (L 1486237360156401674 909820588183601166 1486237360156401674 1486237360156401674) (lf 9372063017957968232630) (lf 7600869289869380583448)) (N (L 15503646895 111061479538738 15503646895 15503646895) (L 14564368533 9076870022348193775636 14564368533 14564368533) (lf 3326211) (lf 7895963155152276619294)) (N (L 1378133375302656018 76969169485832 1378133375302656018 1378133375302656018) (L 14832853149 115455969345586 14832853149 14832853149) (lf 3244363) (lf 9371765739143089799212))) (N (N (L 94568470151309 9372062992111659581512 94568470151309 94568470151309) (L 8523341883 7748371178268217606156 8523341883 8523341883) (lf 1648379043718479918) (lf 6198817661073102192664)) (N (L 12550660253 10805100558 12550660253 12550660253) (L 14832738445 111057922768910 14832738445 14832738445) (lf 1702429936701104186) (lf 7822320290746845429784)) (N (L 129204361732267 10805411910 129204361732267 129204361732267) (L 122060287959250 1125990074983792676 122060287959250 122060287959250) (lf 3457297) (lf 7600833269868454576168)) (N (L 134702322458773 135247849177096 134702322458773 134702322458773) (L 17114587351 134148204068934 17114587351 17114587351) (lf 3473755) (lf 7896044228741662457902))) (N (N (L 82209907429036952849072140 9371927891819419615318 82209907429036952849072140 82209907429036952849072140) (L 1564861 1098955282677547020 1564861 1564861) (lf 16577896691) (lf 6346436649659320827928)) (N (L 14832345237 141304022384654 14832345237 14832345237) (L 7583965257 7453223277486374420500 7583965257 7583965257) (lf 9445872513900345000124) (lf 8043744270026546003992)) (N (L 95119232770189 1098989370558283850 95119232770189 95119232770189) (L 16711885013 1098968476817358884 16711885013 16711885013) (lf 3522857) (lf 7822239234749645635624)) (N (L 8120639541 1125990074983677960 8120639541 8120639541) (L 2105561 9076870052035007725642 2105561 2105561) (lf 3375481) (lf 9298239972726016966702)))) (N (N (N (L 1409392645 9372080996614564446262 1409392645 1409392645) (L 138001528610987 7248609288 138001528610987 138001528610987) (L 7584161833 1126030756914511980 7584161833 7584161833) (lf 5829873768000938803216)) (N (L 83418980840614172431630340 115454224113672 83418980840614172431630340 83418980840614172431630340) (L 1736908 81368558239758 1736908 1736908) (lf 1117027414004367540) (lf 6715398552731947221016)) (N (L 3557138469 909820594022334506 3557138469 3557138469) (L 133055538446547 1125981278890934292 133055538446547 133055538446547) (lf 2105599) (lf 9371846795140289593372)) (N (L 7583703081 141303619682412 7583703081 7583703081) (L 9224371956933029675210 1098971775352242218 9224371956933029675210 9224371956933029675210) (lf 3440961) (lf 8855364989270316662824))) (N (N (L 5033287691 9371927876426256826426 5033287691 5033287691) (L 12685107373 76973061816332 12685107373 12685107373) (lf 68727060930637) (lf 7896125277042280857616)) (N (L 1252030385236410386 945844441829752844 1252030385236410386 1252030385236410386) (L 129207314784459 111055640870926 129207314784459 129207314784459) (lf 66528440393833) (lf 7600878297068635340824)) (N (L 1384489 17247830066 1384489 1384489) (L 16443416725 7453250307880231714852 16443416725 16443416725) (lf 3482023) (lf 7600833264370896437278)) (N (L 29140480991253 1071933684510195720 29140480991253 29140480991253) (L 16980353229 7248609330 16980353229 16980353229) (lf 3391821) (lf 7896107278036934131756))) (N (N (L 918828892453732493 9372081008709192351820 918828892453732493 918828892453732493) (L 12819325111 9076536751577721241612 12819325111 12819325111) (lf 140203773255855) (lf 6715326495137909162008)) (N (L 12483543196 115459526115342 12483543196 12483543196) (L 43435743043599 1071972167417741326 43435743043599 43435743043599) (lf 140204578857179) (lf 9150485864056349065240)) (N (L 128655344107691 134151224066118 128655344107691 128655344107691) (L 1777753 909817291662245924 1777753 1777753) (lf 3227927) (lf 7895990182247599030312)) (N (L 9002857885867424645268 945837291111350280 9002857885867424645268 9002857885867424645268) (L 17114587295 134148204101702 17114587295 17114587295) (lf 3440993) (lf 9371783754641110941742))) (N (N (L 936845490254913676 9150666044325327929434 936845490254913676 936845490254913676) (L 2105535 909804097791148044 2105535 2105535) (lf 16577880275) (lf 6862945483724127797272)) (N (L 1302559 1157518572655034388 1302559 1302559) (L 14027448521 9076536755975767752724 14027448521 14027448521) (lf 69827243729007) (lf 9372062965723380514840)) (N (L 846773498580123812 141301337882706 846773498580123812 846773498580123812) (L 16711884953 1098968476817391652 16711884953 16711884953) (lf 3309867) (lf 9371765736944066543656)) (N (L 12416639129 115454224252936 12416639129 12416639129) (L 9445732885817342951584 1108000964973756498 9445732885817342951584 9445732885817342951584) (lf 3187075) (lf 9371765743541136310324)))) (N (N (N (L 22541129293829 9150485882748046737466 22541129293829 22541129293829) (L 1548349 134148204101640 1548349 1548349) (L 62129453998121 9224480053213180903534 62129453998121 62129453998121) (lf 7379409277394614468624)) (N (L 117110136348821 17247830024 117110136348821 117110136348821) (L 179226167279687 1071938082556772366 179226167279687 179226167279687) (lf 69827109511255) (lf 7600842268271616311320)) (N (L 12081004709 141298653560874 12081004709 12081004709) (L 12544308438262711230484 9076707892761608142868 12544308438262711230484 12544308438262711230484) (lf 3162371) (lf 6346436652957855711262)) (N (L 16174686383 1157559260625666158 16174686383 16174686383) (L 6241820749 6979895346 6241820749 6241820749) (lf 3227975) (lf 8855401018067335692328))) (N (N (L 42333143965709 9372062984415078187066 42333143965709 42333143965709) (L 12685058205 7748299120674179547148 12685058205 12685058205) (lf 8389500973) (lf 5829873772398985314328)) (N (L 1677893641 141296640294924 1677893641 1677893641) (L 128657491869899 130849266089998 128657491869899 128657491869899) (lf 1153058410315284696) (lf 9150404799263056248856)) (N (L 12416524453 135250735710258 12416524453 12416524453) (L 6376054867 9002776810074652622884 6376054867 6376054867) (lf 3211529) (lf 6715425577628246376478)) (N (L 93089501971846011145191444 90162369511432 93089501971846011145191444 93089501971846011145191444) (L 8523604059 135247849947186 8523604059 8523604059) (lf 3195219) (lf 8855364991469339918380))) (N (N (L 43433863667727 9298122896727891165262 43433863667727 43433863667727) (L 12819292335 765688909446594572 12819292335 12819292335) (lf 9372026984762365821102) (lf 7600770210677578252312)) (N (L 14631256222 10805411854 14631256222 14631256222) (L 131406606491851 134148204068878 131406606491851 131406606491851) (lf 9372081034555501134010) (lf 7822347312344609701912)) (N (L 59926403964965 141304022384710 59926403964965 59926403964965) (L 8120901717 9224281854147646013476 8120901717 8120901717) (lf 3375389) (lf 7379508369780556333096)) (N (L 7986405427 1107966880112607240 7986405427 7986405427) (L 1827033 8781596046065551425610 1827033 1827033) (lf 3285391) (lf 9150485876150976970798))) (N (N (L 417811 9372081028500401651824 417811 417811) (L 2105533 9076743917160580661260 2105533 2105533) (lf 68727597867093) (lf 7822176175558769311768)) (N (L 14966841503 1157536164841340948 14966841503 14966841503) (L 16174948557 765693307493105684 16174948557 16174948557) (lf 115457138711701987074490430) (lf 7526983236581629083676)) (N (L 26941189349391 1157559258746617938 26941189349391 26941189349391) (L 67626341195859 9224471005331995918372 67626341195859 67626341195859) (lf 3506477) (lf 7896044225443127574568)) (N (L 16711622837 6979895304 16711622837 16711622837) (L 16242262246 1108000964973789266 16242262246 16242262246) (lf 3309947) (lf 9372026952319524274228)))) (N (N (N (L 40134926082057 8855364999165921312826 40134926082057 40134926082057) (L 8389107771 1126030756914511880 8389107771 8389107771) (lf 16040943787) (lf 7600833256674315042832)) (N (L 116560313417877 88520081391628 116560313417877 116560313417877) (L 12101532535098593320968 90166933094414 12101532535098593320968 12101532535098593320968) (lf 1684412239320891446) (lf 9150368770466037219352)) (N (L 1499305 1157560355573907498 1499305 1499305) (L 16443416787 8781596016378737475604 16443416787 16443416787) (lf 3252619) (lf 6862945487022662680606)) (N (L 11879653521 1157562559563251828 11879653521 11879653521) (L 8389369885 945866977925742642 8389369885 8389369885) (lf 3424585) (lf 9372062974519473537064))) (N (N (L 81000833945388945089052676 9150539933640156676168 81000833945388945089052676 81000833945388945089052676) (L 16980091037 9224038646573628030988 16980091037 16980091037) (lf 69826572574799) (lf 7379400274593406222360)) (N (L 118757994471572 90170758299662 118757994471572 118757994471572) (L 14027432139 7248330766 14027432139 14027432139) (lf 69827377979483) (lf 7600896311467144855576)) (N (L 1342097980676988938 141300800766022 1342097980676988938 1342097980676988938) (L 7986733143 90166933209124 7986733143 7986733143) (lf 3293453) (lf 7600977379558972555294)) (N (L 134702591025317 115454223958024 134702591025317 134702591025317) (L 14967070927 115455969345606 14967070927 14967070927) (lf 3342675) (lf 7600878309163263246382))) (N (N (L 1187857 9372026966613175435342 1187857 1187857) (L 17114325151 909804095509413900 17114325151 17114325151) (lf 111225898279994892218925104) (lf 8855148807692109463576)) (N (L 10478164998020239958036 134151224066062 10478164998020239958036 10478164998020239958036) (L 1071978771065200842 134148204101646 1071978771065200842 1071978771065200842) (lf 9372076526007534436538) (lf 9150512885654113337368)) (N (L 90671650296583557193433100 111061479817290 90671650296583557193433100 90671650296583557193433100) (L 14564384969 9076743930354720194596 14564384969 14564384969) (lf 3490077) (lf 8043591156435308150824)) (N (L 135252682408119 945846087204503560 135252682408119 135252682408119) (L 1810649 1126010965705162826 1810649 1810649) (lf 3441009) (lf 9298086850338686091310))) (N (N (L 29139004497941 141296639508488 29139004497941 29139004497941) (L 1450145 1098955282677858316 1450145 1450145) (lf 68727329169461) (lf 9150341748868272947224)) (N (L 270365 90170758578212 270365 270365) (L 1728595 945837291111596052 1728595 1728595) (lf 140204310257855) (lf 7379472334386467536924)) (N (L 12819226795 17247862888 12819226795 12819226795) (L 14832853195 93465736527914 14832853195 14832853195) (lf 3326259) (lf 7600959370658021179432)) (N (L 1531963 137447141326856 1531963 1531963) (L 958573 134148204101736 958573 958573) (lf 3416479) (lf 8043681236124437119030))))))
set_option maxRecDepth 524288 in
private def p18270 : Prog := (q (q (q (q (packedGroup 6 0x9940f2875f02720444023836b0976071c51a475f8dbe015434f46ff8956097c12d825904a6057c00c801500c6040c0058009001a1bfc382875b879a1d6a382c7050da51d6e64e836505de035416d870d85560a3a385c2db05c2107422946ff820632343488c891916170e0f18c748957057c0828019002a005c03180650206017c005800d01f20f541eb83d907b60f0c1e483cd079e170c06386ff046e0a1425586710d0619ec33c86750a0e0c5402a86770cd2025c0c9868b8aee03b2255c2370d15129e25383f309551bfe08186ff0cd61a0c33a866f0a0e015412186690e0f049433646ff8e16040c15086c502321bfa2e1c10501f20f3c1e483c307b60f541d9815f002a005c0328103001600242e187070c721a0c33d86790a0e0e5418a80dd0cee155c2ac85350a5617142e683d3066a0d541bd867f097a131425f84890cde1a0411684e68e17141c15086d28e0f005400c815f0b861c1c082870b01f114c608186a11912323406d824b03a614c2383c10501f20f341ed83d907ae08b4345c285032a0a8436246858d0a015434545c3820a03e41e783c907860ecc0af8015002e0194081800b0012003438386ef0b8619ac31c867f0cf619e4111870c8ddf141c28586ee8e1f08040d4470d872a036c1aa83008b870034004800b00be057c08280f907b6170c385c3c301a91c1e08280f9079e0f241e183db07aa0ecc08187070cd618e4341867b0cf2088c06d8507072a155c2ac83150a6a14ac33b85c50b9a0cd41bd84bd098a12fc33786810466121624284e68e0f041407c83c307b6017c2e180d48e0b141c37fc6ab0d4a090c35e45c3820a15d40cc822f050915d60238c8082bf04140778019002e018c032810300160024006815f03c209a40fa81f903de07f407c83d707b20f0c1e483cf017e170c2ba80c701261bfc38282430ed61da418a87668e0b1ddc3bc83150ee91bfe3af875b062a1d722bac0170b86006400a80630206002c00480d503fe0a843ab86fb044615d406d45c38a0e142c3cf45758016003400185590ab614ac296858d0b0609942ba81b703aa02bc0d4854d987215322bac76104961d522aec0dd06030f4c2ac85ff0b99057e08280bd18c20d3c1eb83df07ce0da41b6836f06c603e4120825304b2096c12f815f019202442ae85750602141c28588468603170c1c883010fe632143fe45c38fea32143ff4575907e1fc43fd850b1909157640b850b1022204c40a831587220c020afc24102be1dc43c387630df6087428581e504c714c406d415f813e09ac12082630e0a1c1c387870d0e16141c0f2813902221bfc10d813d04ca057c2c685ff0ae5098e135826704c6036c2ac855b0aba14ac296852f0b9a170c2ba81390222071c3d4839b062a0c5c3e987ad02be04f427587d708ee1f623d6c7af0f5a1ec23e9c813102e1eb628583348f531eb440887d3027a057a131c26704c6087411388111026205c3d4839b067e044423a81ca86030ed41804577850e012a121c2431909076628581bb0b0214ac2c685e904ca076425843518aee1952180c35106020f4c18a85c18b9a17fc2e04ca184a21944120825704ba193c3328c9f8a0e321264ec2ef054115de1cb84330aed326e1eb82da993308ec08b81388b670e7421d857782c20af42bb85d30b65325e1328c5b192b162c649c6030c01324611281e7190f11e464346c58d2601543624c8f893212743744c858432078c0d18265190a06da350c6a100aa1b8a646c68f00aa1aba645c68d00aa1a9a644c63d00aa190a643c1bb04ca32162c085ff0b190cfe28583170b8214ac2e685e907a60cfc2584c8385f61192640c099022e28c263ac22318e931fe0848c6107ce0a1263ec111027131ee23683f698f3108c1fb4c77822208d40e54c758346090c071c0e3036d31ce11a8199050931c608480bc8d231afc02a86908e3f1c7c0fc86508a63157c13285310b2124263408c630f11241e4848907050931be0de8c6d826e0452477c09911de027a635c73318c6192a2dbc5b70a9915b62eb856c98d30ae415348ef86d23182476c8ed11de0a12615c001054a30ac0a04c678836101c1fb4c65880e04b2631c10906da030a630c10901851506000805d054a15042f885a498bf169c2dc4c5d884a0fda19bc5e30a850cd619b833507a5146e20283f689ef165428d85a505490eee28383bb09ed316e28384f698b30c8418645f38b72178c2f94c5782ce011a1e8c1c7022d038e2c085830a5614b42c6855b04ca0f4407145518bae1542035c3eb05060a04021806a8b3717242cd4c5585420a32434c3ff130915c628a851310d114a629485708a4b15bc291c0070a4a148a611cc230529314e2f8854098a3165428d85a50551313e1838c4d98960a62434c417083221a2625c5950b6f17c42db45a78bc6169a624c4af130517be161828e8a9317bc2a44c4787f6260a622c47908ee310e0d38c3b060916f62e485bc9883175c2dd4c3f87f2261261ec307035230ee2de85c90af930e62f88578986f0fe446a453b8bde14ea61ac5d70af530ce00385a70bc614723f5c49d0fd530c601882a6985f126c4304c2d87f6263a615c56f0b5317242d44c2987fe246a613c2a9184b0a64611cc1f0b4930862b78142983f17c42ca456b8bc615aa60ec3470945306e28a850f0302114a60cc4090949) (packedGroup 6 0x18e402880f100a619a433a81b704c6087411182270cde19ac33381eb03ee05143368185015a113c33c835f078a139c1a541b785de09f413c85070a1a1a0c33e844f08c5036e13e827b03c2040c0fa81ef03fa036c07880530aae1d643c8839b0df9036e379871b0e561c74111850b01b615642ad852b0a5a16342c1826503aa06da0dcc0dd03c2031c00a80630016002400681f303da07e40fd81b904920edc09b8a30876f07e40f681f304fa09ec081805f008e15740a283b701a5157613c8271026e05ba124c1030272157402882490c6e19341cd86608abb192c31e868d0d3e12c6078839b8446142c131437f80aa014c32541b981ba07e40f9809881bb031c00c8015002e0194081800b001203740dc86710e421bec63080f3069e0da41b787810f0e0e6c285855c837303740638015002e017c0058009001a318c323805100a619a433a81b90962228c51888a1022a044c1bf82350326034c2d6c251050912c663186470cea0bbc02484b104da09bc128825701a619b41df83a3015a0fbc1af86788b0b11a41fb44b1808e064c02484b1019d06e663181b88aeb064c0b841b981360d9432380d1024a0efc3368321015a0d1c33c40dd818e006400a80dd037212ae329805102361a4a0dcc0c7037209b413784ab0aaf0dfc06844ab818e06e406e8019002a12ac10145418b2a0a5a27ac3bf07dd06e600a8019018e03740dc811b0407080c1204485833213d20dcc4850372031c02f800b001200342a08199008e04d4518454189ea011c45188a1050a08b41bf80d289eb044411a83b2890b06e406e80c70032005402f809b090a13d40678195001208b41978541050a22dc1ff88ba8a8322d41ff88b88a63145464144f58406090404d84d385de0d941504485850e0122144c3bf05de0aac14443b789a60edc02984f505de121227ac6430d4e1afc2e186ae89a718dc32786510b861932232c51508c912161df848482bf0aac0af4485890a057a258c2b902a6002c00681ff045e0ecc62b88ed185612c414282c311ed12c616188f4840701540298c6a83730374063801500c6002c00481b9040612ae12880ce840709bc13680d1019e0954101837f85de0efc16d837f090b1c341b283ee8407080c28386a083730374063801500c6002c004800d023606e21dbc3a107460a3a0dcc09900be03440678575045e06641d981b91146228414243b391d623a414241b980be012419a822f18ae06e219ac2f5077e0aac16d41b982063224645822301b6156c29685830372085426986a10a0e047c29841b9836e06e40f384750ebe144c1b584ba8483195c0288696840709040818c891916080c11180db06d615643af852b03ce1634132428983060b7a123c0ad0d5d080e137824102063224645822301b61564295858d04ca078c0f38c8d0ebe077425c415f85de0b6a09cc64f00a21a3a071c36d05190376630836d06d20a32064c0c900aa014c39940c98e7a01443e840c78032005400b806300ca040c0058009001a04140af80c903c209a407c83b307860f241e683cf01ba031c07186710d0619ec33c866f0a0e091c262813903e207ac33f866b092e0864279813d992a099209cc6830a0e19e418a8677098a091c336849d048613cc335860103ee14d433f85cb06aa0a1c1e983930ce5038e0f981ed03f61bbc08d810319163234121869081bb041413480f9079e0f241e183d5076609f4138810301c618e4341867b0cf2141c1ca831501ba19dc2ab85590a6a14ac2e285cd07a60cd41aa837b0cfe12f425f84850d01038e082826901f20f3c1e681e103e607b40fd86ef0236040c3508c8919163234111824b0a62038a064c15f0032005400b84ab04b2096c06486710cd2015433a83cd05de319417040c9827212ac12f825b04b2094c137826b0482057c0828019002a018c032810300160024006813d079a032410186d30d7a1a4c35587050d96141c26283b7051213d41f7834f0a821b3c24c81e509e6180429a858b0bce0994258821b08ea31dc343454186ce0d8436383150d9113d61db850705e20bb436686c308820e4c27a86010a6a16b415e843318fa1a1a144c3ad07620a22101c2ef05b60b8420e812308ca114a09ec4ab01ee00540af84ab04b60034005810300c6094c3488259191a097c35085070486322c00c86c5027209bc077805f00120324101835f06d60d9464784a709020ae42c280e5008a1a140a585ef15f62c3458b813d059e15022c2c36506be1a445278111061229a4342814b14ee297419d813d0d35080e3508c8d00be080c150875f09ce0bd424c848089cf129c20484a508de0d1a240c48115de28f4088804a8903025c1474203897612e42448481081212b41868346827312ac12f825b04b2094c137824102be041400c8015002e018c081800b001204e433886390d0619bc33686690a0e087402a80db0cea155c2ac83cd05de14d429585850b1a09940f281d30cfe080c1b584c509820fbc33d83a50d0104e6255825f04b2094c13782670482057c00c801500c6040c00580090dfe139c3ad825f04b60964129826f04d6090409c44e78c7e1b4c35e86ab0a0e087406d85570ab214d429585850b1a09940f281d30d9e080c25e84c509821b2c3688487074a139a09cc10300be323436286a10d223224283821d01b614c42ac852b0b1a)) (q (packedGroup 6 0x19ca05ec2ef04fa041c1d6836507de0f140f240b1823607b4048837f027209040588051015a1a4c34d835f193902c6048837f048207b409c81fb03e609f408186530c9a198428582430e3e02c432c80bd06be196c18a80cb0cb902f6177821d04c6196c18a865c81630dfc2698240812309f413c827103c2041c08181f503f207bc0fe8091017a03cc02980dd0eae1d8c3c380ad0a161e0c12183630ee202fc049878106ae11f40ec822101621d1206ec1fd03de07e40fa827d03c2041c1b680bf01260374177826301e205f43ae87990f261e54285835708fa0e4418b40f1815a1dac3aa87670eda0e441ab847d067d037613c827103c21e443ac87650f16142c1ab847d048607643b9822101621d1a05ec1fd03de07e40fa827904e2078408387210e361c74395836d0a1602fc12180930e3e1c941ab847d03b2088438b80b1828a039408a816c8123024439080510e950246048810702060db405f8093016201443a480ad02fa1d3a058c2ef04c61cac392872902fa142c18a87268123024402880530e99024638c80550e45017e06d80c70032005400b806300ca040c02f800b0012003405880910c8e19c402880f101e6014c3348675017a037428285110a26242433f813d043e19da09ec5150cfa025c1438673085e23f206ec13d01ba07241af81e58cf202b438340dd846e0bbc08383ad06ca025c1f780ed078a19e4056866d04ae0a140c98576817b19ac05e85050a22144c4848c910cfd02f6335867105de041c09e80bd0cee07241a783d706be0dac33c867f015a0c540f3847d0cda19ec19f825707320e5c34080dd0ce5072633b82ef04c605f433d83150cf102f63388365017905f61778107078a092a09ec2ef0a0e1434341867d089e065c23140bd8cd619c41778107075a0fbc1e583c50d0619e428380ad0cda095c05e82850326065c333867d044204f433f81e7092e0d54124413d875a041c345832f097502f63388217047608fc33389090b660a1c3394091820e040c05e8c6118c60244049834f07ae0f941f3836f06c61c843ab87810f0e1e0c028805308fa142c0f380ad062a1d2c3bf833f0ec61e141cc839704ae1e243be80dd847e0aac142817d05bd02c606d80c70032005406e84ab001a0024005806500c6005400c80c701b60374083810300be02c411b821b01e203cc029813d069e0f9c1af836b06ca07240ca8247050a09741288257094e079410186b30dd61b0464782230dce0a24240420384ba095c25386ef015a0d4435d86b70512125c24041c980a21a6c056811f027104f602980f301e2040c02f8203027a141428885130392327436f86e10dae087e1ab833483cb1ac405686e4839309bc04b839b114504f60ca8237020e0a1412e825104ae087c37783b7193a1b8c35f86af0dbe12640f281c90dae0d5c11186db074e0ef41f782f505f61b5436e839707a6172c2e685cf0a6a14ac29686010b5e17ac62d813d05790ede11b8107032a0a1412e825104ae087c377824705de098c0e483510d661ba437586c10dca1b9c1ab8c8f04450d4605686b1062a1ad210fc4bb091212e423a8487193a125437086e30d7e1b5c284821e84073274101433588ee0e6418bc3d30b820c5a10dc11b0435088e2838391098a0f4c19a84f2843f087c260839904450cd664985ca8437040c02f8203193a0f5c1f3835f06d60d9432d86610cb2142c18a865d0436047c330865b0c9e126c1db83ba8437196411b8107050a31cc0d086490cbe032c328833504360d421ddc0cb04c10ede1778335090213f417041c9846e041c1d6809701da07240888576873712142bb4263820e12c2125c28f07620fba058c00d0016019403180150032031c06d80dd020602c407880530736092c1a783e706be0dac1b283b7048e04640ca810704c61acc37486e503c6142c23e824303b21b0410b85ac84c7065408380ad0d6e1ac428581e704c611f418a8285067e1ad41cb82890d59091e36c8119048d092e1dd8c9d049512c61d384f484c7079c2858217047e099435c858d08f214ac0ddc5810375092e0ca810702321abc0f184b104c61b7c28582430d7e08c4142851104961b82258c25d04a21b8c64f86be8777327435343b78d5202b408c86a28737014408182030d1a32741a783d706be0dac1b2869b0d3e1a6428581e708fa0c5419f869d072e057c34a424b844a321a124c2650b1616342c785350a5614b430085730bd6316c0b0813d88ba12ca058c00d0016019403180150032031c06d80dd020619341248175032a328408c864f0162098c33040b181b6041c063801500c6040c005800d0006000428581e7048604f4328805d0462150c142851f0a22153c33180b1044a11e41aa81d8827b079c28581070486194411882850a1e144428a86650cc6197c1258499044a10fc09e83ba84c7041c2898c99050909263268103040632741a7835f06d60d9432d86610cb2142c0f3847d062a0cfc32e8397066a1952111c4f309c6180430185fa843b0bbc08383c507de0eb41d8828e83730cbc04e40dd820e02f463180930519036e0638019002a005c03181030016002406e81e101b606e433887210df607d40fe80f10eae0e6c3c341b983c207cc0fc81fb0d4a194c31f84b10d9d036e06e827904d207840638015002e018c081800b001200340dc80db0c8e) (packedGroup 6 0x264a174c3db07ce0d2c28a850f133626844ab80c706820b9e42c844110a507960f282e70932125c3e042e78a1e144c0f2804309361f8a169c34110b10aae2f885d4853f239c46e88e509de006c144c8d508ba2362131c3f307ce0f6c1a5830e84af2674019897a84972194260886684930ce44954247898a130c09e42438a26143c00d840f08161e7a120c3fb07f200cc4c7423f931a0b344a4422b931608a61fc8994844b102c4bf4223931a08861fc8982843f1e8c21f87a0843b311c4cb421b87d60f6c20382d8842f1114221801a84070fe44b041fd819218aa0fdc5150a1e101c22841ef888e0a942d485d883cb1f0c3f587e083c30bd41d183ee81db041c07641d9828a15d20dbc3d507b20b220c4c35f078a0bbc1f7417d8586012209ec01b0a22143c289887903922124209828307d60f9c140827d00da18d4061817d0de104e623384a2812f0cec4b7406f82ae240a033c5d30abd007e23383f6803b006c289850f106e10543bd401b8272007c00d801d1175006e00f850f0a2a006c38a827707c20a0c07685110a26019c28a850f04ee007c1f0828300361c54076809703c10076287851507d60a04141801f00de18cc09c801d113504e613b801f07c20a0c287851500361c54076851110ee144c43a847708f207ba00ec06111c1006e00f85110a1e145443b851310ea0fac141828104fa09dc137806f18fe18cc376801d012600dc43f80b70036228c3ce8133117611e43fb8139027a22da09cc28104ee06da00ec3eb003e00741f082c8803b1454287813910e20e240e4850f0a2a0a04137827704fa31fc37683eb0506007c037863307ce0f6c422801d112a0d1c0f2888a82730dc406c83db050609bc07c80d0820309f4137840903bd037e07f80de80cf0cbc24940338a26144409c401f803e0fac141828100d9006628a850f07d60064078401f803e143c28a863307d6072442282e90236048c00c801f0a1e1454319851310ea0764376835b020200cc28888770a0a217c08d87e901e201540c488dd1192019c16982cd0a8e233429782c30ba2024c1ce83d2803f07640e4801e83df218c04b87f683d3039404d41e781fe0ee418080e083cb0cec43541d987ce09f463041cf8c0615820ddc07b0a261444287846709461294246833303a206ac0c8c303187606920c7c93104fa09bc0ef8993031b075c0214161929225c419c8992827b1454288850f027a058443b417d803a225a0b0c4330f7904f628a850f0279007e28a85130a1e21d4376879d108a106400f889682bf0854067413d885e10ec3dd4133865e0a3a081c27d04de077a049c5130a1e213428a884b07d60f9c0498413054220e206ec41f1835030610984d68127143c28a884b0a22213c214897e80d30a6c14640438a2a144c288850f0a0a203c405880d0392200417383590826010c3d3818d0862117c2ef852d0b3e0a7c03480330a1e024c35d81c910020fac1418281003a01bc31440698a1e145440581c910020b9c289880d0826144440780430f4e10c4282818d08be177429585730ab203044c784790fde08a404986bb0202078413e827702c204340e7809702fa1c22021c50f0a2a202c289880d039220042098511101e057c28780930d76040428a880b01ba040c019804500861c24314819100d21514295855902f9040e06e850f0a262034288880f020611e43f780930d7607a428a880b03922004209835905ce0a0413b8173021a044414f876f0b46063c09985330acd040e2878513101a024c35d81e90182145440581c91002104c1ac82e70a22203c282898f096a10bc2f688030a5e168414f80dd8a1e024c35d81c91002007403586288127078428785151016144c40681c91002104c1ac8511101e14141408277027a076406e807d012a024c3f78709044a079c25a81030bd205cc295810d037507660f0850f0a262034288880f08f21fbc04a80dc827b143c28a880b0a2620340e48801082614440ec880e820700cc28785151016144c40681c91002104c1ac8511101e141409e8103085e18a402188028183143c28a880b0a22203c289880d03922004209897f085e200c21887a708ea07841ac83e7050609f419781e50066010c02286290e12040c0f480c083cb143c28a880b0a2620340e48801082623ec288880f12fe10c43d383e707c20a0c140827d04ee05cc076870903ca030606086ba83cb043428785151016144c40681c91002104c1ac850503d201fc25a87ef0bda0444297876f0aca063c00f813283c3072414641d98f4e10c44bf416d882a25fa081c5110a1e203c115839f0206144c4068505096a05b42f441c987d60f9c15041b7822205ca0bec5110a1e203c1cf822b01c105b6295855901c101a601980430c52040c034415f900610bc4bf406985d601a209ec22b073e12d427285e90bfe17f209cc46b063e122a079c99f1236080449a40f188b20fc422b40dd87ce0a0c13e80c081b700bc15240c792ae0b344cd40bf80f630f205ec3070163001c2dd85d70a410246100893080cb1444287838b09a9018e1bc830480bf066463e401987b6143c38540178032005400b806300ca040c005800d018e036c02f81e104fa024405886470ce2014402986690cea06dc05e867703920d3c1eb835f06d619e433f80ad062a19b433d81eb0cd611f419f839702be))) (q (q (packedGroup 6 0x143c1cc897300f623740c78c4f06e20472066c47107ed010e02185130a1e0332124c24906fe0f6c1f3834b01ba0a0c1f583db05b2105c125827d04de077c1a88431008625a401782e7055210cc1cb424b8a1e2164277896911ca00bc125443388ba0d044c944318682239220cc5110a1e215c40e84c110b10dfe21280dd07d60f6c170824285cf145428985a50be2165414a84110513103442d424b86fe0a641b88c50849312f41f383e107b60d141418249084a1062124c2e7050610c41f383db068a03741f5824904960dc417084330a1e006c42c82d5051109261f383db068a03741f581ff05c20adc1b88249086713bc49c897b11ca01ec16a8c4e8493143c42c82d5118a234403d824888630a0c1f383db068a12f41f08419871e0b9c1f580dd07b60b641bf8417831e0b3446644138a42001a174c4e113090a0e06e822284c713bc00d405b80c2016a06ec01d01b9072660f8578824f119c093418d84c6049e1fd83f9131d047610984da82030d0414c401d82460072035c73b00a6189a021c5130a1e0194617804280cb125c24e8806803b00741f583db050209dc1378101080e0b840c28065042a01ac0e4811d122a0a0c174898a80d7101c080801d024e24540bd898280cb01ac1f983f100c904060948407024e10244c483f102a2084c4c581010319103e28e800685f70b0c159412787d60f9c150801d07e201ac1ed83eb080e0b8417d812686ab0fe44a441278a2a049c1aa8419082a20ea1aac5150a26216c20b883c85f7063c121c389056d079614c849f0b3204862eb85e48183175c2fa406b88120b9c140840704de0074035818507ce0f6c204834507d60b841f983f10a22143c060818f056e0dc417d84d7048604841aa821705aa07944a943558a26143c4cc89731232266c4998201017e20b424c882884870f6c1f5801d080e0b841f38409068a0a04137806b030a030414182a104850bee00e840707b60fac17083e708120d14140826f00d60614060840f031d030620484070a2a144c287885310b2215410d89991306126420a880502421e32035c3f307e2144428780c100d50a0e4a282d5130501ae1f8806b02520542066c35510b101ae20482e7025207fc1f383db08120d141f5801d080e0b841f8814d05f6063c15982b700d60334141805500ae187217dc5130a22143c42c885510ae086c4cc893312e6266c24c82fa823b144c08e41278a2a144c09343b7876e247a207c3f307e21444287827704de08541ddc38d09a90e6e4ab839b13410e7628a851110a6215c21887b4853f25144c4833912dd0a0e14183eb05021f6c39a805300da18920c7c39d053e253208ec11d031e1d4c209874a8773145428887dd08621f7a1dbc911067224321cfcc1f0ad10e7616882d5127d0e6e19c897c8733253419c8972853f0b3c4b2401d87e60fc4288850f003a03042048407053d0e5e28a8511003612fc42e439185720a2a131c86912fd090e289824304c50dfe288850f10ae216425f885084971444287824b048e20b425f882a86b730cc154435989de04f41abc4290035090e205840f0485092e288850f049620921a7c3ff12ed047628a851302390bee25f80be85cf0b9c1a7895285cf0d0417d421b8a2a143c17387da818f05540a0401d8436143c1f983f10a22007426a851307ce0f6c1c58101018d0d56402849910a90d3e19e894284c71454131421b880e143c1f983f10a22007426a837109ae07fc1c6838b04350cfe19d830084370f9c1ed834507d60b64289850f11ca237446488c5119a2344166833910aa216424c80be803b101c00e84091232086c49042fb867625ea131c7970ae22102124c4cb0be60c1a0c7c415082e1f5a08ec7e50ea210643ea40c7868e129a00ec26f04fa10240ef80c7080e09dc1378215067e10241f383db05f6063c131834506a20d3c08e835709de00741aa8201049224921abc3e707b60d1428a851312a624e44bd8201067620a43bb8415104d0d3e1f383db068a07941a7895312f60cec3e3418f818e101c13b826f042a0cfc17d84090a2a0f9c1ed8263068a0d440c784ef0882254c49c897b04020cec413418f8812006c22e818e86a306344c442fb88120bea19fc40904fa09bc4cd893b03be10244c5833f06a10d56289850f003621b420a879a86a326844ab851507ce0f6c1a5834103ae20221a7c5150a2208041a884c1069e1f9a1a8c01b069f117449842638712098a17dc99907ce0f6c1a582fa867f11744ca4335842e1454287881f0882208a180c29905d7001c2ca85f10a310b4e2f88540848710343c340c7818e248420389190812086e48a891f09de006c22e8916818f101c063896b12ca102410d895d12d213bc16982eb023a090a175c969127e143c1f383db06960d043f142d392d224fc28783e707b6085c1a582d2818f102406342e9925e08043e241278f1e1e44209877e818f101c10d82e905d60c04093811d018d0c5e2778448818f143c1f383db04ee09bc10a834b018e063417d84ef003a080449282cd05a5031e063893b12ae0f9c1ed834b062b0d040eb880486030f9c1ed827d04de0d2c0ef81e58a26143c0f242e987ce0f6c1a582e905d6144c287827704de085408082fb042e13bc02188610936216217dc94d12660d0410081d70ff106364c1892f09de0632175c98907f2) (packedGroup 6 0xd66115891f02c224521a2c22b06b22672131cc3f07ce0f6c0198346815f13d42a880ae845311b463c421787160342101c4230426053a0c7c45d12e5024e1a2809282c311741314125840224ba00cc0190086058448a406f86420a3a00cc13b00de054c10183eb07ce05844a282a111aa0b3c00c8175072212e200cc161128a080c46a82cf12fe0fac1f382a10032260c114828a80df0fac1ed812502c20b6c0378113023623544bf8019031e260c0bd83b880df05840378125840600c409d801d0a26143c1f583db02c20b6c10b801903f605d409283f5027e12942b488d5128a262460f82cf0201085e0b0821713050b7e21185448407080c4ae421787d60f6c140826f05be061410b440b81ca0132037c06f12fd0f86072809e868b006c217813c85d3006c09e845d05d10cd61c482b4847f0cd422b422987f20fac140826f030a0f6c16f823f04520ee2144c29b01b508fe15c822909722452114c17b122905861fc816081b70b3c61180da83771174166883a82c330b4101804307f2252448b8033037604e4114893082730074289850f066604e40b04229806625c403d85130a2212ec15c82870932122c1bc8469132906ee1fc803312e208a428a851307ce0f6c49881bb068a0584420840b108508a600e85150a1e0fac1ed8229047e106c16d8450847f10441f583db05b2080c14483f9047d0a2628a8513051108a61f082288a9f059c08941bb803a0fec4c781bb05191536277899687c3103428a85130a220f84208887287c3103400d84bd097e145428983e107b60904208838f10dd092603b82488a9701ec62144b9806212e415245418a8224620ddc3110375151e01882a48a8b084c0a844578f8a145428784570f9d01060138040890f009c243454392f613bc4be4541924213bc48f4457887e1f22227c98b09de262210fc4570b39085e28a850f042e087c3d24217842e145428787b708821ee21cbc44f072d14fe11d81708a7b065c1ce453988e20e2c186453785d60a5229ac2d103df05ec0f745338a4a0502298c33307161402297c1d700ee06a2296c19902e114ae45888af050914a6292813e8a4f0ffc1fc8bc689b70fe45cb41a189b60684145852185ee119228fc3ff07f229ea10ec115022606ac0a981a5043a04fa28ec073146d14661ff83f917d9145e18883048a1b0ffc1fc8ad689b714c40d0819d022510e619e84388973136c2d5443983ae12e20f7c03103de10ac21c8447027e14a42ed450b88e2319a26acc35082512e603884b88467137c26a82330735142611c839a88f30b3c23c4507828208740d3447988f20a52282c3ff16b9126e038849a8a070c7c147450188e20c3a24cc499060d13d6005841289e70b3408044eb8552317c18244e983be04b2075c0d1020e03ac1f744e781620c0a0f7c03103dd10b61fc8b4883df0a940f785ab085a136e294813e89b3136c1fa84d889cb05ec09f4291859a0a42271c37105511186230858689a70a34145835d07520fba262c29b06220a32261c2cf184a0a9225dc28b051e0a6c18882971896025a25cc0b7001602cc2a88412896f148c2be81a4896b0c4404b44b3880e12c620d8584837f06fc63644ab87fe2ec224fc2f900d90dbe1b7809c893b070c08b42c7858e0a3a24dc00b0a45010603080408933317c6184443888615ba24bc23d0735121e0308009081e10640204485845e05c2240c141034e11f60a981ab022d11e6152847785360e42169c2d301f9022e07280d4810b022c0428475834a1534059446385760a921cac2cf0531079e1ca81e6876f010c1db40c383f2030a070c0ff01c111862e98562882b162420a445f8b1215fa22cc5890aa9115e2c48538888b17242a944438b9214fa21dc5e10b6110ce30185c48863175c2a544198bc614f220bc5f10a6d0f4e2e583d284cb164413240078a2e001a20ac527000d03f628c800681eb03f407a41d9845e076200cc01d003101b6085806c81f3041407c439d8a2a1182062c10901890e6e28884ea8733144c25d43978a1e140a1bfc51309710d5628984b686a3143c28042e78a2213a2171c04312190b760d4821d02810a0e1fe840117b1049e0938b4e8497162c13242498352050c10ec56d0af5086e1fd8b6e82db0fe45ad412787fa0fe45a841198552317c183400586720de408c8005189d046619c8379184d040e17183d905b9037623583f6812f01ec181404380860d544a2404381ba0074289850f0086025c23784a5094607441998103084610941418417053216542f885790b4a09044c5892f11aa257401780770552091c0d44103803a010c04b846f07ed025e021801d0a26143c1f383db012e11b460e409787ce0f6c1a3828307b60fac06e82e10086144c28784a70206262c04b88d505aa046420c41038206010a08ec4670439040e00e85130a1e049c251404382060dfc02141038086109412480dd023a0adc1c68103133504761ed80dd07d60b82081c8e705aa092a021c249003a010c11584230199010e08e824907d603741ed82d90a22143c1f38345082e092c211821309b60dc40818043131225a4472802f05ce0aa208cc5150a26215410d8853023205143c6839d02d9092e1f383db068a145428989a113160e6c02188550436214c20a81190f19047612480dd003a266c21180cd01ba266421189330a22)) (q (packedGroup 6 0x24020413d883604f225fc32f0519063e210818e84df060413740c38212030a25cc425056910a61b38428879f097c1e743a384be0e8a0c4c3af031112be2128150875708f41d582e685df0bbc145449986820a5a24acabd15aa0b345624461857e0a2c17782b288af145c04d445188120fda13ec4dd09b211b413e444f820a041c069444b880a007a220c27f04da101c0c2443f89de128221bc073077110d603b852286d30b440bd84b885230b34146828f05360ae427b82908327064c0b9409583ea0254062c369018910be0bd844688571094159442983ee12241cc432b864a0cac00e441180f602f21f7c2b505da0ada1f5c2d106b50f3e1e7835087b7090c1c482b187ea0c3a119c2c3056107b621082328337093c08b81ed022904961768471024a11c4280819b0619091620e82b6840b0914102846101e90ede1db810b020e0f6c469802702fa22ca1edc3db0216041c0be802707cf0fe445a43db87f2235a1e5c8ab004e231a1e2c27b04ea09fc13683890a550ede1db83bb877600c401788c08777243c01688ca876f042c08383bb1196009c4568c57076d0eee015802f113e042c0838c57117e100446b415f842e057a1dcc1af034d0ede480840112bd0ec603b88f08753033c1d380ec869b0b3c1804349869a0f5c1a443a3879e03e21cbc2c3051505a60b4816b00350e462048c7a85e30cec18142e9829e05440b2816302fe006a09cc1670271088e1788223029a058c2324139829a053c09c82e886d710941b2c25d04aa05421aec36b06ce0a3218bc425055a045c089814f045a0c5a0cbc45108b6065c232435980660f14146835d00390d5e14782b505160d941df83a105de0072021c3bd00850ba60b3854f053e0ba408b434f86f213aa174c22d05d10d1620f814c863b084c06a4317884a09040a6825105d3065400d42e3876203b201fc2b9007d0ab608b81f302250a7e0b3854f03e6045a142c113046a0452140c4a5095a0d841cc427d87960e5a012c0b7004909de1bc8118845f0544117814c84df107c203845a80870d7c021426385a20aa211fc423030215120f6c1ed047d095e0a8823f0299091e20f8181080e091c110824984a603e2110c41f0441091e1e683cf08b50906212814e847f0664117801a845700b420a4225821618c4082861d044a029c035827b04da077a112c10b020a042436c860d00a6196a111c2f1089614f2110c18102a107ee05a829903c311642ce419b86ba0f1400e418f870e0ad20c6c36106fd062611e82e6827b11b428d4139829a09440a7412587460ea418640f3809a01240cd806c81d70c74049c09f013607d463040198032134a048c01901d5010e00c81e0806700640c4401d80320fba00dc2850033006c00c84690319006600c801b0842144428783ba80370a0413e827704de08ac04983f50086006c0fd82cb003a091c04882e30066247c2378907122201ec62780430122024c019891f08de244419d82e28067006c04983f503f6010c04882e30456007412382cb092a00cc48883b7189e01ec079403381260244021803308d630a2048c01d0456080412b8033845600740218091122d007609283f9006600744a240338086245200ec125186e049404983f50a2a143c00e801b08a605d40fd82cb005a050c2b48c1f05320ffc1fc898508ce00cc14f412581260fd428a850f003a006c229817503f60b2c02189171292236401681430ad2307c14c897f04820fec09c898e81e7010c140827d04ee09bc483401b84ee09bc021821501e604f400d822b0a26143c214891712620804110411d86e20b2c15b40f38456010c28a85130a2209dc137821501e6245c4988201023a20cc1128834823b010c07989170456024c0c789310402049403d8467131e047413b826f042a14542898281097e31144188441030a1f2a079c04304ee09bc10a822b044603cc26080190a2a0a0413b8437086a1eac40c82c302e1088e21480f38126063c021822308ce0ffc0794223823a09dc1378043042a14542888281106611040c287cc823b024c08e818f844608ac27782ad13250496049822b031e08fc235846f049204944c684ef132509262a6899c824b063c0218093047e11bc2a0822b0492080413b826f042a1454289851109c220d4419812518922662124c249126508fe0c7809312e2098c11f418f812608ac09e818f08ce11bc4bb84e112e1063e049822b031e25fc4c1896f08d60ba20c7c27704de010c10a801b012608ac289850f031e11ac18b89171262263c4c98201095e20da18bc13d003611742708996831f063c4b842ad87f2113a131c467069d095e1fc892e849313bc49c423f8a8625ca049c019003a317400c801d0126058620e83f681270584049898d122e08ac140827704de24c410a8201030a08fa110c225106d0586049898d122e24c40b0817b11b1058604989170596058401688d882c3024c48b822b04020074289850f028615a41558317132612940e88248812700741fb8093003210741104093803a0fdc115809302c212fc1ab4161827a08ac049824700321454288827704de0854419843f10420ab4215881a824b1174227409387fe09dc13782150456007428985110a1e098c25183450916123418881ab06b2024c49c82010a96095a049c16109de024c00c801d0a1e0fdc1578125105d) (packedGroup 6 0x1c41d8407f87d20f741a3807e814f0ecc467808180f202f203fc3dd07c60e3c22781ff020a041c13a826d02121b9c3a18713014e08542ee80bf016e01fc04085d4817f23e405f88f087670ecc2eb85db020e042c0be85dc8bb7041c08585d704fe176c13a816f008d177611285ae8767176c1d988850026220a1d9c5db04f609d413f826d001a002c1d945db8bae041c085817d18ae0e722ebc3e70bae176a1f3c3e71165176e00780091105175e08481070132026c18881ab044a00240828297019e0dc40ff85d59122152c44445d3862208ea27bc1b309ed02362608431011917460aa8486807700ec30345cf8216041c08480350c7600e430245cb8b9e172a01ac1070212190408581090d1200d430445cf8216041408385cf0dee00d430c45cf82160414083803b0072183a2e6c33b0179172e0858105020e1cb437a80370c29172608581070c5a1ecc01a87108b8b041c084863b006e1a222e0c369128114f62918c2089c706cc00f897489ab0a9c231c105020e11061b880d08777041408380ce80b7016c207434583020d121b4c105020e0da21cec015008d0da61c480d0862b00ac23140238b82008a16ec37101790b663098621007618ba14bc105020e0342112c10702120c8404d41bb859a0a920afc4d5034d015e08581070c3e00ec308401580ae0054066c13d02bd015e13f826d07da06140a983e9054203340dd828b057208941b48056844b22342e4893c80af252c44c8057130106ee13f826d030a221c4858057122503361f6827f073a0fa415083dd05b2232c44088d311b6235c463829d037501ae49388f50366259a00bc33b068225e200ac26d04f6077c0af815307d20f741f6827f05b60d2c2718175030a110420d80cd05ba0eec00a89271112230c49b8929059e0d0403c8225002e0c0200ac3bb02a6005444e891d11c625e409f833b044a15bc00b8434802b01dc08581050212075c1a08315052e1acc313806b01fa005444042dd87d20f741a5826d04f6077c1dd810b020a248c4638951121624f44a0807703ae0cf403582dc89c70f741f682db02be09fc2e284e3080e106c29e45c587d20fb415083dd069609b413d81df0b8a220446188e311a6075c1a0829d0ff917162e282cf111a172602b895a8b8b0f741f682db07d20d2c2e2826d04f6077c02b892d062a261a2e2c26d04f6077c44483151139138e1ee83ed05b609b413d81df1246231c4a8890b129616c40eb817b0f7d0a5e60f84e311020a5c14e88d289c70e5414b888d053a256a02bc3e907ba0fb414e82db0542015a16ec2dd027e07fc2b7844f0b52138a2e1c00b0b83105c07e45b18b8224f42d8894a8b830b3c16a89628b6702a4180415f82be16ca2ddc50307f6237a2dbc97507f625b22d9c3dd04ea0f8c1368215071e113a0afc105020e09d4136815e8b630b3416888c68b5f0f74082810707c603440678213071d07f619d841080af042c08280568193113c13a826d0429015e06481fd0c46015c30b41fd821604140fe4327864e0cb400e454180e615021b3c35d06fd07860f08296831b0dfc0c68367061514fe09683f102a10eb607682e3075a0a3a287c1990a7d0bc617884c50a35140611b80ec81eb093407a41eb83d6143a087c10f034d13de27b85008b5b108c26f45a588120d222d1c42505d11686212814c829f053c067446588ca03c22cfc13502c6044a2cac46b061912660d28579183e1262179c04905e603ca047c0b70016023a2c8c46b063e0c2a2c7c29d0a6d16362c6828c86df0dbc24742b7842a094c068404380860b0401982b68b1b0a3c021830c80b70cdc02d458b838e04522c4c0e50099063e2ce85bf031d156e017855a816301ec058402580160092092c4210249158e0398562845f107c117458781ca033a2c1c1f50395116e1b880d688a7116c111c22308a516060cc823d02e115fe16585448ac310842b0454d8842153208ec415060216fc08e4229881208a22bdc115022e04dc0b4451386f20b34289444b883a112a228c46708a101b60cf806c8323075c19e81908aef1234637801a816702dc0594573805228a22b3c51103990fae1bc802f07d512761b88566891b059424e43ab891e0eac2464571841a052a2b6c165038a045a2b3c2b90971159611681cc8ac706cc0d24561871a0ad22afc38d17a515760bd8528887f075c21f41f183e20e622adc2cf184d15661eb80f885d70bac28d42a598460a922abc15b028107b616081ec836b06d45da423b8a36312c178414f8476053a2aac31305e1016662980588aa70d040eb81fa8a9b0e3415b4545989a0c0a2a1c339052d15060d9808e804302dc010453d88ca1152295c33b189a0bc2058c0b105e1146e19d829685330ce414c449f87aa0f7c1a3404d808e127c0264517846a05ba0fbc1f707310d8e0fa836318c1144611b82350a2209cc11b823500da011a28ac0790a270cec6274511809a0be4023450f849e006a280c7ed0e6e02a435144f789ee1ce405386a889ef02b4055864c89eb096c07c44ef82ea04b21c3c1d1025908be0c0822e860f16dc05942f180f20bc20c7c299023b04741834125870e063c09282b689d716ac15344dd89da132a269c37109870ae415a4479805e11e21a6c02f06990216039808486af0d5c15944c180e213d2177c02f09850bb617682ee8083)))) (q (q (q (packedGroup 6 0x139416a839f052906d60ed81dd00ad06c608b82ad032a041a0d7cc6f091a02420cdc0d1049203520c5c53116ad061e1398279039505e61c6831c82d30e342b084f903d905661908538829f04041a08599024210fa09cc079067d049612e8350823b0f041c7410b8a8e00c4619410988de0d0c1874107845a094400d40c180f630d462080c1034e0c1423f84c881370d8c04d4105884a153416f838d042609f2048c59f0036083404840fb883a03d6161803481c70c6407140e185fa0a2a06fc2f50591033606681af0369033658181b11649032603d81a680cf099403380de817f09cc13c81cc817707d463840b986420052056c207029d02a62f782fb062215fa053c46b063e0052052c07b005e0b3c13b4015802a0c2a051c28f051a0ae41444015802a1632050c015064d024600a85a2811300540f54043802a010a043c0150af5020600a857680ff005409c406b802a049202ec0150655015e00a816880a700541744051802a066a01dc01504ad00e600a8358806f005418b4035802a0d5a00cc015003100ce00a8032803b005400e401b802a006a00bc02f059e14da00ac3ed020e041408583dd07d20ecc1db801700920ae401b809106e210542d582a7002e042c0838049057205f40238015020a0ecc01b83b7082a16ac01a85230afa033c0ff85dd02ce23d41dc8900802f005c01bc0bf044a028201ac3b7006d005e1f1803507da0b240828107002e07fc067401786d200e41db83b30a4615f402884250076114400b89290a5e25e200bc369002e10941d983b7023900ee1b48105020e16dc220803a80a30ecc01c83b7082a1674291856f07ce0eec1db827504da08542a6842105960e44080891d0aae264201cc105020e014201bc4d5124d00d601b8463010e0a5c01a836900760f1201ac035006e22b42d78039113d00de01b803480770cec1db83b30822014a01bc037007600dc15185ae80770edc1d9803b042615842278959124e0dc40fe808680770414083803b00a31104043403b81420edc1d98523082a15f42df803b06e212e44ac8927051e0cec25a403b87ba0fb401d842b084a0b2c170805100a70edc494833b010101461d980a1076e0c040838109002e0cec20280510356138c04c88f880a302840d381ff044100ee4ac833b00fd00de1db83b3020a041c1b48225052e033c1b881ff017e148c20a857d0b5600dc01d8039034e140c0354039852e0dc404383b70766089405f84150b5600e201dc087076e249c01cc2cf055100de14b8371044a0da41db83b31186232c45e8073082a16ac15382bb11ad00d601d889f006a16ec4694035918e0edc1d983e907ba233c1a38079067610542d58035015a0dc405340359182041c00a88cb014a00d46188039006e1c0a01dc3b3007622ac02e8051115e01e419d8053069a22b2028c8ab115221ec1db83b307ba042c082810707da04241b4822505b622b445082cf00e20ec4291841506e215bc2d580d30a8e07fc29e814100a2182c30880570176089c17281e680bb00ec45588a910f60edc1d983dd0216041407d810707da04240448369044a005416d88ad11420b3c038873f0e5e0ec430d86f9081e062c1138393066e038402e865700ce05e405c8264811300ec45583e907ba04141f688af068e0cec02982db115a0b3c3a0405391560cec03c83b707660b74056403b87d20f7413a827f00760da4056834706e205c40294057876e0ecc05180a9082a16741494053810e0edc1d985cb006a014c04480a30b6500ee1f483dd07da005416d85cb00ae16c40298035019a0d2a01ac5cb006a02a4085810705b100d60858109006a00ec2e740ad8ac20322052c3b7076601e4291857d0ade21f44608105020e0dc406981ff01f6232c00a83750b9614f40a08187049a03d40ac88c3039e092c0d381e30351028603c80771251022601a80390b89015e08385c900ae00e401b8700810f0edc043807900e217544a0408792460ecc20a82170b7e02844798089127a16ac19980a5010e02b44a08313079502b6479827b020a09d4136810906161644237894f039a077c27b4087842e028447983b3082610c404383330a820c144a785911281029605088f30766104c218808706221504182894f063e2502050c1070212089422b89408113041c08485c1060a0c4404d8311042e170419e8951010e0ecc082810911e60c4c4a78089096e02b432e8451055e0a3a044c2170b820cf44a88313129e119c1888087020e04240d58089035e124432288ff071a045c0c4828e810f085c1d98107021202940558923073a170420a84b70b7e06ac1828311010e0284479439d842e02941ce892301560ecc49e85dd082a148c47985bf0b5615f42b183cb929e31a4147850306220c144a0439d8216041c1e5817d07390f2e10b890b015202941d9827504fe22ac1e5840f0ad605c4082894702b60504398838d12aa080449143cb842e02a405283b3002a24f42e58415057213aa1d8c3b318660aa445642178762085a040c3b3010224a21d8c369020e042c0be83cb0bad085e08283b1020e085c1db85d78766250420889228bab089447944cb8afa14ba1d8c3b307ba042c08383ed00fe089449e82db118e23cc0178071082a16ac2fc82a9054e16c415c83b1002a013c45582bb128d0ec64aa83bb03fe132c276826e817f) (packedGroup 6 0xeea2bfcb6f07f62d8a2bdc3110bdd15de16a80270271158e00483ba8533158c5b24273871209ca0bec2d5053103ce16180e502fa0384079442f85aa10ba2b3c56b068d15961cb85ef0536174a2b1c3f916d910fe21f8b3e85a70a74169455d80c60de42a3c3110a8d156e1fe84011801151e634828e8a0b14145ad4207840e052a2a0cb8907f22e2a1a5c34b02d9027e0e3809e8437086c5b183ff16cd14e60a981e68a632ff41fd8c0a899727c41fc89f2842f085c2658b8c842f0fe410b452195b20fe45704513958a0fe456345118a220fec1ff8bd88a232f741fc8be284370fe410d44b5896a2d3a1cfc201073d1436286800b001e26ba287c50f0016003c4d3450f939a002451a44c9899227340068ae48993004c264450d947600244ea450387f6296a27cc4f91346002c51044f9801e00244da44f789ee26dc00989b489ef00340058a8a89eb13d44d8800f13ad13d6004800b147913ae4f2800b15dd139e59b83fb166513962868adf07f62b4a271cab507f22aca04fc405013d137603884ab96060fe45804405822a143c08b43af875e0fe425543af875e2eba19ec33d080a2cfa26bc4d709b32dd41fd8b6889af0ff4200840317fd1356015802f0062288a265c3ff171d12061ff8ad2875f0fec5da433d87f60ff45a1430787fe3022160c167053e159c08b42b18afa15bc1008480812f0f7c04b408380f2020a0abc13b02ad02d603c80b481d71024075425b80f21732083c269020d06261d7818883bf0e240ef41f387120ac207fc2c1051d019e07f806681d709a412d409781ce03aa042c13d1689020e19e808503e6025c04183068993002c4ed429185220c4429544b587f62d4a0e0c1c118c512a61fc8ba289470cec24cc07b0775125603c833b0775087e10f851a88b703bc22d43a98752035a16fc21305be022c2c3838509e9123e1fe8404890b10042018b9088ff2acc1fd8ab8874b165c2b583028737135c1d2839a88c70fec53643e98802100c5f1438d88060e321f3c40307d10e361fe8bec840700242c7416d82da2d620bcc56102f20114101425d87fa0f9a11ec38d04260b7c101823d020b041412e84d8873f00b41cf445d93c6115e1fc89e0885b10b45a54455953e0fe4550444f8012293a220c13d167110fe1fc8b4088230284147434b87fa0d2a202c401175d0fb61fc8adc87d30ff456b43e788022b4a1f1c3fd08022f0a1eec32f097e0a3c14d82b905490f6e166854506220a421e7c37906b50f2e0ff84dc83e30f040f8421f843e0092002c2cd00090f260e384bf18c606e218fc5b50a92023a17dc40909520bec00cc27f063e00621e3c4fd09490f160d68c968777139c26282d2877309c447743b783ae01dc24c40b380e202ca0ddc28d05720a6c0dd43b3892a0ecc5ed82cf17890ece16a82d117710ec6100815e87470ff44e0439f82f614f20f8c4a303e212b21cec1cd009f08dc02742b185620cd2198c3d507ae0cc211cc3f307ea11520c4c18905ce08e408b436f86de29d21cac0bf046b08d40b84391822e0ab42b241df8586010c0ef415782ae29cc0aa8b5a82af056c0ab8a4686eb0664242403380660e5a1b7cacf00c228320dbc1b7051d0da600e836586360b1a1b1c3a309b10d865fb8bf908ba2fba08cc07b02310b8e1d182e2832f11bc05c415d804e295a0abc15d02ae2952092c197024a0d4422a826b0a410a261e0828886bf056c0aa8b6e86b304d409b801a86af04d409b8087038a006a1a5c40117d10d1e2cb85b905e10946089811502a606ac128434386720e5219fc02d0a450cde0178522865701e413b432980f60c9e19c818e84af1644139833304ad08f611e8192863f0d7c1a3411d879e033c06b83a702390c762108584862f00c40168aae861b0b0c2b040b5867a075c05a40bb898210c40474095812a02ec0de830b98c60a3204dc09b013d07ce04b8c3b03e5064603d819082d311b40b4410784d6041a184c32906dd0c16016855c80b3002402c419582ca0652175c07905d5073e01681ce811f01c404741f380f6069202fc1f300bd010e1c48042860700b427240818b3e020217dc4a9078e129217ac03106b50ba617e806c85c712b4252849f04fe0f241b0801c85bb109417d42d987fe2d4a157c2d5059e2f82154cb6d16a20b345a542a797360cec5d642a382b601020edc1dd03b6006a04dc09b06150a5e107801a85130f6420e8288811b002c05b807101190a560048522808f0394023429381b2034a144c2d7032d0a1e52583f9149107b614381ed17190a1e20083f9166509fe1ec83e5068d09f600789a484f70b54295427580f2144a139c31f0b29037e06f828c84db0fd4247426585360e5a131c3390605096e27e81dd0501095e1b8855a839714440e5424f849e09640674107820e096c067409981ca02620f7c2cf03dd094600180010402141a126c409026e076c096424b87fe27f2118c3e51935089e2cd85a908f10896017826280b3009c030805901f902261168088832b058c1b2801a8077065413c826b084600ea110c07901f9085e1fd8b9083fb0a7401241ed87fa2cd20f5cb9107f62e320f3c071022e044c0d5812f011e131401241c98936132a080c101039214ba021c32118b20fd415a80430519078e1e483cd07b5077e06b80d104620b8a021c287061a0c241fa8042839f)) (q (packedGroup 6 0x96c2708143019207540e98377098e05dc1e2403f881e1064291857d0ade104c002841d0272278c5b9890516de0184100870f0182032429e81d503a60dc41b981ad02ee019c01f82b48273001420e85570402279c19b82a28217001420e83bb0215043e1e98007000a01dc291857d018e105420e810f073e104c62085230afa15bc09c8451149e2de44f2820516e104e609c8a310aaa293209cc13915e227241028aec827304e410080c9028206cc1af41398aaa2dda087c3d3000e001420e832902172ce422884e6818f101c0c0822f068a12bc0b981ff0332031a01dc3d3000e001401d8b4d148a009c1cf813d16a900ee1e98007000a01dc0878523081e15f420c803b0216103c20c8005096604e41cf856102d2055615c8a4f16e20a8c4f24139800a0eec220410f800e00b401381791481042e4ef8b31148e158415c8157008100ee2038181045e0d14257817303fe00ec063c3870351004603c81e0801b00bc03d8130800f001c0068011074501660e0818680270394123822f0382034411983a1071e0f041df826e80230f4c00882cf000e0034009800108020a641ee89d28023001c0088013001a0a6420083651409005e2ce85bf04c5001e247825d018e029c1e98283027207bc03b8401059e00b4003810b05ea043c00b834d0a760dc41c981ff04020d4c17283b506f6171c219843b045a0af40aa806100b200f4077829283df01ec0f7413980ee0f4c14180c7069608ac01681390802043c1008327181e2f94225841d06523052193c4b317c20c74210832708123032141c07703da0d2c1e981df07a6031c14183fd0802109406584510772009c53c43b9884a1054194855a871b009c529419f833e011a063c3e700ee0f4c06383e903bf00bc098c0fd081e307c2d38478819b00bc16783ce818f0f9c0638403026200cc021806b090a00b42008c1314fe2c94066820102aa01cc2834131871202d425c824703bd031e1f3838d02620f4c14c807b0772100c01685230afa15bc2008c130402031c21b8a7f01e62c921dcc07b045604e4210856106520ae42e884030ac20b0c5418169150d04c61f3838d080601ec1e9829908022e440658a7f02622ffa14cc403053104c614e813086cb26b42f7832f13a505862038160826304c41d340dd880e107406e433789a6096a169c33b05a5098e2a184c504c504e601682d502710bce1f880f48533100450b42538aae110c15141f386f200bc1f1835b066e07cc14c41fb81a2094c0fd42dd81b20342119c1e90b060f820f9c5f70596107c0c0826f079605420e0c32f097e0f840e081e8821f148c299857d021d018e2a3806282df05bc2c4403385860e240f98365006608ca0c3c14f0b1205bc28b83b8829f09e40c388ee8197109416182dd056a0bcc1df80cb029e060425743ef806215ca1f5c9c107f2270a1f1c07b07d50e9e01383a687a70f8c21643a780c2008a19ecabf066b0fe455e431595960bae1fc8acc85c30fe4592427587f22eea121c07300f62c12120cb8307f22e0211ec40709620cf2116c88f11260f4a114c2cd0629089626d8b98843300a424a40c78402031a102c20105d507ee10a822d077107962548ba083c72c6c1fc8b1c815f01c405b80ae83c301dc0388afe818f00a406341bb83c202ca0c9c3410165063e03a8afc82db071424840bb836602ea0a7c2dd05da0b8209dc3a7071d048629289e6800b0014080c0a7043502d6212838904860cd41f782e103c6077a002c299087e0d2c03b800502da02d4114812704ea15940178aa4816b05b42128451043502a61ef83d7071d016e013805a800b05b40548005016a12f403b813b16be2d340eb8341059a13cc0f281fb0202165c2cc81ff0b4e30d409081a5094211ec10c84ed09e22d7423485ad06e2089410240b580ee02d45aa8565005e2a8a05ac0b5015b04040ff80ac816b0b342bf40ad80ee145422d8552800b00145b0845716bd00160028b7904ea2d52002c00500ee0b540a78b57005e1592054c16d02f202a45b08b5f029e0b5454e40a981522a8c13d83110bde293c0dd857681530cec0b6842500ee063c22f84590a5e02d40ff80ef095e090405480ad032505e60bc823c869f0d3c1edc31101450e7e19c8498800b001454d427380f201dc59e41ef859e11da0b6c29902da10fa0e5c59d0b5611e2002c005154906ee22789e483170ce41ed416d82da062c05384e68317062c0b680310376072c54581ef15d9072e01881bb00e6072c27b800b03de278a0e5c2cd08ed06ee19081bb051d062e0b682730afe01dc4ee8a9b005a05ec02d8a45014e062c0058ae706420f840f481f50395062e016839f03160c022bfc2d51535016e004805a8acb0cec1ed44778062042c23b85368ac7163c5ac4457969a0b340a742a98b1e2daa0b6c1ed02da14140b682730afe0b64148c031059a0a420b6c16d04e6115c5a882a900620a4619d829088af049c01882cd07ba115c16683f915d6002c09c452580162bc2175c0290aae0024292427383da086c2b1827316b60bac2b28a4a8b230a6c11d42eb96c62d6c4f18029053a00241754563843607b421f82730ac617bc1cb8311053608ec1a545638b221084228834b00f60fe45248b6900520ce42b189e08b230fe41a58a4916d600a40ad82010ace05022c6c2010aaf00a42ab43bb8672) (packedGroup 6 0xc841f081e903ea039404d80470816068c17c80d107020df4071801c81370f840f481f501ca000c08880570136093c08383f30259068e072804d18c209ac2ac409381ca022c2c383c3071e0f7c1d0809281ab07fc06a80d701b203bc04681a3015d033e0ec8c6080b705ec02d400781aa001c06740df945a00a4554409795b62b2c5628063155101be0378321012e037a02cc1d708e9010e14e821e8067029c021803300b101fe03f800283b307d40fc811482a307640a84223837e0d5c0a1418180060604203845282a3000c2038345030205441b58195049a0d420a8c22302a1041626884cf099a0412104c05304120a5a0ecc2d7070609120d8c1d90362044a117c4970a12045a031c03100f6018a0cec069094505462d080f1033a0542082c105095d08b6018802d1585086e161839705d2012a10cc3f91789083e5f583f917e505ce0b98a6e8417280c1fc8a04840b002c26541fb87f22f2a0fbca0b07f228220f9c3f9177105be0b789cb001609f20f0c4fb0501061e0c381e1139d07c608c80cb021d07be1ae81f683c3061c00789a883bf077c59083ff1645077e1fd82e083ab075450883ff141d07561fd83f9142d074e03884c101fa14cc0e0c431082e14e20dcc313063e15520dbc405046e0eb20a6c331036d04260a681088367002c4d541ad95ae0fe456f41a987f612020ccca57014e140a0c7c3f9160d00160028bbc830f002c0048a368183002c0048a3e80b301641c480c1072a14041c880d482f32a241ff8a808233147c08c4177945a0fe4517405b85a2016a0b9c3f914d905be00580091465058e0c78b9482bf08040b1815e82d301ec28e416388fa14ca039c07315e601d45bd407380f601cc57a40c38646071c2c5846b0612030c04e415d85960a920a8c42b08ca0bdc078413b84c2035c06784ff027505361eb83bd03e102b60a880ad0299055e07282b7011505560e1816b022d053e13a8bb88287015c089413987f22ef2085c46d0846083c27d813880cf019c08541398736137a090c12107fe0fe4603412787fe299a07fc51901fd043e293810e8143028404a412587da2b52090cc1107f6300204ac1e9012a0f82042c08501e9018e1bc82b10b5216f4031411994fe0fec53c410f979e0fec5e140cd85860332085c4d5071a2a9a080cbab07f62e9207fcbe907f62fd207acc1307f6300a06ec3ff07f23012066c33b0975032e00482188183045c08a840506ea035205ec35d073102b60b180a5841a006a042c3f9060d020e00483a680d3075c0414067805a0fba030c1c70371016618d80fe807700bc01d403f94320fe45094013883a09141598289057e0492006c02d02b9001e1e180f8800b0fe45df40038006001c0804003800e003454c8013165a00b459e83d300b22cec167803f000600141a78b46800b0f4c003800d1532016459d803f00062cf4002803d010900fe59e803f168e09cc0664059801a001c02c89db099200240798a4280b3001c0068b3d07a6001420e8a9900262cb4016827313b601a45a0825b1486056c1b884c3090d00fe11e8004802700340038b3d13b62a641e9800500260024521803f167608fc07a403f800e00344ed80130012032c521401387a6001c0068b3d067609cc54c8013069a2cea009c3d3000e003419d8005068a054c4ed8a990196290c0138487093a02f2006c00d000e1152006c007002600341e9812704ae086a01dc2cf0181004e1e98007000a003406e821a801b00ec006803f00c201a400389df00162ba402c83d3000e004c0024061800e00fc033803b001a02b41e980610016042c16780010676029408c812106e203940fd808a807b0b3c01e410b800e2b9c02cc0e500b102b61e9800700c2002c05680f5859e0014000833b0656004c09040c1867609da056c00500262b9a033c069007500fe1e98007000a12cc28283d3000e0014259803b001a0c3401f813d096a0b3c000833b015a13ac08c837101ca022c0a7820b02dd003601d8007001a01a413983d3000e077c5a6400d8076019c03483d3000e03040068b2f018f00b424a40c1800a060420f815103fe030403080c700f600bc16781f30551031e002841f16a22d5422882d880c3279c03089dc818301ec297845f002d01a61e9800701f60012033c03b000e0f4c0338069169a09cc0ef406987a6001c002841b01e9019e01d830d07a6001c01f8067000a12cc09e84d880cf01ec19c834d165e00b41cf403f87a6001c11f8004807700fc01d40618676029201fc007050e0024003845c807b0ce41ed85448077001c01d803d007e277c13983d3059e00bc0038562807f0f4c167802f000e01ec1e782a913cd00f61e98007000a12cc01e807b0a0900f61e9803b059e00bc003803d0ac6277a01ec3d3007600bc07e8c1f000e00142598343000a04f426b403b87a6001c0028407007600fc5ab8b4d148a277403d8027052a01842be803d165e0804387853d03a205d409680b1025e0c4403483a6807b0f4c03d8027081e10640038005048e0d140a9825b007a0dc416e403f800e00fc0138286807f001c03b83d3000a148c2b7857d018e00fc5b08b310402055c0a0403f87a6001c00280770a4615f4063840f08321074087807d02160e7c01f813308a2055201fc005087a148c2b7857d0bee00fc52888a7114a293452582010e1e))) (q (q (packedGroup 6 0x299425981268067005426d800500a6019c019806703e6136c02380150576014c0ad80611782012c55d406180a601ec03184871581011e00a805313ea018c4ff4005802a0014033814f008e01ac0308abf00a600c44fc8b991612002c036843917a62f4409e8069179901ae00a804701e50186293805300d6018457e8a8f00c614d458784b3161501860308133097e0db416282a080d701ac02982190a6a0cd2035c07500a600c4259806b155a2e744f684c100b231042d5855c80d7014c03181fa80cf00641208225067a00b403e83f900d6019c03a89f90016074c0af855f01a901f6016806700d601d403e810f13ee022c034844b178901ae035818f161101ae087804f808e013a033c0150009016603a800b0455014e00c824080a3044c08a80fb0469003600c800d01bd013e00c832f013d012e10082528093005404b8ab28067297c530806314d5005600a8048803b0374298401b805a0ec200ac01b003a11bc01980a701d6000c00a815518de0d640a14015803600742378033014e03ac204810900060fdc04380bf002a07bc18c8369058a0a2c17e804b036a013c0ed404b9832113412680570095006e053801d000600cc237840907ee042400c8197002a006c18c842706d202541628087051602fc17e8185049a015c1ce401d803a029c272401d8006006c068801d00a20d0403b834d014e1442028c0a702410076001803300a2002c053801d03bd014605381d4806700cc0538078808302840898115050a08d42ba826b09d100de01a81b3147100d6007800913a100ce01b8077006610d40018019014e014401a804100d6144201ac003014e00cc21a856f006a00642ab81ff00a611c40ac8015036e0c6c1c580d3045e0d8a029c033086a15bc01a858d014e0212028c019014e085a01bc077006610d401a80030032029c01b850b0082085c21a856f0b1a0212020c1eb056203d201bc0d1014e01dc07e8c1f00320104298803709e60b342378477172501060688077081e169c11480dc806b00d400c8198806b034403b8033006a11c4053806b02b2005428583110082014401b846280a326bc05d8a3a808329c401b8a82806b00cc21a800300ee029c15881788067000c00c803300cd00ae1a08058803700cc00cc0030082022416080190102059400d82690131006e0018019010205942cf804101120b04015801b00a60fc41fa81cd022a047c1d480ef04be0a040ea83af03be04840eb80ae8033000c0208089005607fc04881450032093404e40198122052400181650b3e01440ff804101120b040158035013606540e6811502460fdc00c846f013b07541d781210392077a00cc473029a02f400c84a681230224020839100050226001859f037e0244052856d0005014604480508123000c0df809b0b3e00d402983f107ea02040b28147003602440ee80a701390246001859f037e02040b2801b00a6051c0b383f50136010401a80910a7e09641d4409182220eac0c6837f07be0f5c05480ed0335020600181130236052a03fc187031613d2037c48b03120a3a02ec5110396043a020c00318de000c040817f00de045c04d8041006a01741fa807f0a220c241bf83aa80ff000c0378115010205fc02e811f07ea0fc4106809b006a01fc061809c80ff000c040817f00ba0fd405c807e80df01040018035038e1442020c047000601bc020803501220f440df858b0102026c0bf820d00ba0fc41fa83ab06120dfc08f809d85c604ea048c00300de010401a807f010231bc08a817f041a026c08e88ef023e039c13080f709ca02441f280cf013a0c4408780ad859e14ac07f40918592104203fc4090006167c01a848d010231bc0ed817f041a039402e813b07ea0b8a037c003038e0ebc03b80030b3e06f40e1801b02fe071c0d5802b00fe014c0a583f1022204b40e8807900dd01fe0ff81a70afa148c03cc11900120752037c4b7075d010601a806e8057000c2cf8041005601340748079053e006a03cc17f0ae101060b3802b806a00ac289802702e500ae015802f02ed009614e8024806f0b341ad830106660dc41874035806a00dc07180f9020a058201bc0b5000602440df80fe806b0bfc001842500fe00d401b82b902a605940568091035e09a40df8079013206c41268040815b000c0d481ad037e024202cc07700b101c603c82d280bb0174056402580e2009204ac269012903e620e815081e7090c0b140e584ce042a029c0530005038e20f818081c309b4249858505cd0346053810e81072a0457180831435028613c827102e20ab204dc59f0846082202ec165040d004e20e803508c2101c25981c50312004c24982d700b9024601b8165012100962e1802480d3002c260822103820c12020c09b008213d40c3850f00d2077a04dc027023101062078419023201040ea40998752001c07c83d501d90256236840903ba0782049c01709e9022e5e48439160d01b603d815e8093029c1d74047800600760aa801d008e0f5c1c2808b0422033c04c81bd00ae006c0cf8142808f039405082c501c2012200ec0f3012a0554023801d01260854072815704d207fc1b88311065e23bc0d583af0a9603fa023c01d01ca03cc023832d0136161c068821300da0e3a04dc0f3003a039416f8093049201b61ec800318ae01b42a7404783d20f840fa830a803b) (packedGroup 6 0x10542ce840f0b4e000c0af8007080e018410182cb00260c1423c8bfb0a9a2f5a009c01505d5003e006801502a6002400384070046012c0b4800f14ea0c14515400f801a00240038409080e008c0a98177005a0c141dd8a84801300540038409080e008c0a9804b030e0024005850d09ea009c51040078046011c006801d000e12c4025802302a600b40098347092a15ac2878141040203044d9800f13b1004e00a800d003200b4003804b00060074008802302a600040c38033045605d42ce85ab025a11e40978069089614b401a8012800f003400a804b0022008c0a98007005a00ac0c3805d00c20c1407e829d06de2c7c20b8020800f003401180450032010400e800708ce000c011804b0002013c0ba812d0a5a16040b6831100a613e405840538a1e014a027c00d02a6159c09f40478082011c02584f90929011e0068045805205da020c00d002a012c008802302a600040c38041005228aa020c015008e03f40ba8417025a04bc4df8a9303fa2b2a015c00d005a008c0a9804b068e018c24a40078032008c0258003036e0104296837504ce001a011c003003a06fc0008057004606ac088804f05360a2c1cb80450056041c096402b802a012c001801d037e0a6c14680c50622000420384090b4a04a40068103000a0164015817b05aa1efc34b80ab0fb500ae00a84e30a42064401581e3016e26fa02cc015001a001402c8acf1592148454b8ab70062067202cc015041e001429583b307f20aba027c00d000a054c025804f00be073c033840705e6146c11d859d0622028c50380591629019e006800300460444002815300be00b40278001025a05d409f8569183e146a02fc04f0006008c088801d037e012c00281ab00ae000402f812d0676146c2c9854900ce0a3c25d83111372023c5464067808a041a02fc4090a420edc271404f801a000c0118005003a06fc02b815300960004033802d039e00540d5804f080e10245d483b717f1013e00a8003022204b402f81830ade2c7c24d8a0c8047003400a8003003a06fc02b8153009e0c44192806d05160a6c0028c9d0046073c18a80050b220a2a011c04b000600bc0028115025e01d407d823b002a00345678b1f141a00b40114075801a00540258003003a00bc08a811b024600140d0812f00e608ec1168acf163e008c5064073802a12c407884fd04aa047202ac40708122872011c00b006614dc02a802280db003400a804f0622000c08a812f00960ae4161800500da01cc56589bf045a00960128a9280e7012c03883eb001a00c4025823b053a2acc54a800b094501c654889bd00862b12036c00d000a012c016806d00e2082c11d829d17422c4c00580b080e30cec177406d801a005401680050096000c0178115025e01a416780db08ee07dc035c01500160a7458d4069802a2f5458880251401013e001801d022a05ac147828d058e0b1409182a106ba0382025c04b003b13940348511000a005400681d500d6007401680ff009e09ec2bd807880d7005400680ff01f607c2034c01509ca00141ed80ac80bf00340a9805f09de04fa031c56b06061432027c015092a03fa000c04f00020744031847f001a0054002802d092a0402031c00d002a0014001804b005e01ac01680630262104c07e856f0862154420b806d13de2bfc5cf81e70166054c1a082a7060601a2036c0c7001901ae00a800d156226e454684950676032c18b81bb04ca2892034c44b1751014e00a800d156226e45598a25005201c2028c01509ba01441fc8ba507762eca028c015174e0eec5db404f809e00041d7404f8002012c10284aa800300140e8800300ee013c025806900a601ac036800304460774039800b04d6003400c800103a2000c08f812b022a087412881ab02f6069422f8017063a01445944017802a2c5c00b8b1080e7003400a80010006088c13581d100e6047c08a821d04a206ac0bd81a50af215f460f85bd025601d41788a0080eb006418e8051143d01ce00181d100db089c0364053801a000c03b81d100d600b402984b680d7013c001806904460774025807703a201ac036c57d034a014e0d5805280d70054002859b088a16f41788ad1137e064c5494069809e012c0018077000a074408f8115035606942bc857d183e16f4178801500ce061c0314067802a0c52031c33f0019018600a800d15960c145f5405d802a00344df83051419016e00a81a5096e117c0498186809f001403b804f0356000c029c11f0229013e0e881a50af215f460f85bd002a0bc407f404b809e000a023c529001900ce006802d0a5100be00a8010804f00341d2817c801b006400a8541001a00cc1fc802f000a011c0b780270929011e5c380cd16fd00d61b3835d037e0d52017c033000a0fe4555801500e600bc0988af9001627aa019c1ed009e085a006c005008e2aa40198b3306762df425d82b905de2e141618217001a295c1e480350929011e0198b33037e04dc6378b8f022a2bdc0d58005037227a2019c10d03d9009e52c802715550016001801500662e645df807b000a298c0338bbb00a6018c5e98abf008e2f3425989f9001208ac02e4047800a298c0338bbb00a6016c4fc40338066019c0f94033802a04e401984db00f6011c02989bb0a6a27ec259824a808f00cc02382bb00a6056c2438334808f00140298a270a6a)) (q (packedGroup 5 0xbc0978005001600440af800f07f2020c14e8a1a801f00540068003000e0024089821b000a28545f880cb14f9002e00180070012044c10d804b005e001408b81ab0a1e13d40eb805a8013003400a80050006001c089812f0096003c004822d00d10026001801d000e001400484070962012c089800f041604bc009800b03c9004e58c804317bd002e006804b0012000c003800f000a044c097811700e206ac017820b0342007c100801b0192002c22f8016801f003400c8003000e044c0d08009003e007420384b1000a012c018800f00260124010829d138e26d40ce89b88043003401884070006007425880070226068400f8035022e07141ac8183000a08ec188828f00de0ae40ae8238802700342038003003a12c400381130342007c025802f000a0b3c01e84770026002c01d8b2a803f005400180070226007408b81c506b2060c203800108ce13f425680f104fe127c01c40138006012c00e80070226045c0e28359005e001401e84070002028c01f848309120f1a007c00d002a00c400484070006001c089801d022e07141ac8183009600bc0d08005025e06ac00782cf044e11dc2be807305da08c416d8c9d077e0f3414580d7057207fc06d806b034e27ba007c015137e00945654009801a00540018007022604d402580090206046c00780310026007c02680d90042008c4df800b1525008e00a83490006000401a8005059e089c2ec820f001a00540bd844708921f6c03283608043005400680310006001c1a4804b005e001408b81ab00420b3c01e802302f60cec3ed4023943a02345934021800a0494148800c801f003400a8003000a001c089812f0096003c01680710459003e00a800d0006001c089811b0012040c1a48005025e012c034807106760084011800f02f61f6a011ca0700162c52010c04b0006001c0028113025e1254034401f802a012c0178005002601fc2864013801a000c003804b005e0014089812f01fa11dc20b82cd07660b3c4e281fd152d003e16a82cd00e201a2004c019003a1024233801f084e005400180070226007408b81c506b2000427d84ad094a09fc1ae842918a9001e002804b005e003400a8021002600a40048007080e008c0a9804b001e0154506850d0775008600483ea8027002401189a30046001c004840702a6012c4d7800f801a0c1418181cf0ad20aac217840d006d002600680070812008c004800f002200a40168a248023012c028400f802a012c008800d001e00a4001800902be054c003840900260eec290800d005210542ce840f0b4e10242038305090e11e460b82b90ac22f9a009c00d002a00240a9800f0052) (q (packedGroup 1 0x86c0008005005200b40bb4001802a002c00e800108ce0bea005c0090006001c08b835d08520a3c14682bf054100160068003000e0024089821b0096) (packedGroup 0 0x3003a001c08980090002048c18e4001801a000c00380090226))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18270 : (runProg 6 (evenMask 217) (s18270,get4 s18270 0) p18270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h11 h50 h66 h75 h77 h83 h89 h98 h116 h118
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zc 5 (by decide)
  have Xab:=zc 4 (by decide)
  have Xac:=zc 10 (by decide)
  have Xad:=zc 11 (by decide)
  have Xae:=zu 28 0 [24,20,60] (by decide)
  have Xaf:=zu 49 0 [48,53,17] (by decide)
  have Xag:=zu 31 1 [23,63] (by decide)
  have Xah:=zu 15 0 [11,31,47] (by decide)
  have Xai:=zu 40 0 [41,42,44] (by decide)
  have Xaj:=zu 22 1 [20,18,54] (by decide)
  have Xak:=zu 44 1 [46,40,12] (by decide)
  have Xal:=zu 29 0 [31,25,21] (by decide)
  have Xam:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xan:=zu 18 1 [19,26,50] (by decide)
  have Xao:=zu 41 1 [40,33,9] (by decide)
  have Xap:=zu 23 1 [19,31,55] (by decide)
  have Xaq:=zu 45 1 [44,47,41] (by decide)
  have Xar:=zs 30 (by decide)
  have Xas:=zl 11 1 [10,9,15,27,43] (by decide)
  have Xat:=zu 37 1 [36,33,45] (by decide)
  have Xau:=zl 20 0 [21,16,28,4,52] (by decide)
  have Xav:=zu 42 0 [34,58,10] (by decide)
  have Xaw:=zu 46 1 [47,44,62] (by decide)
  have Xax:=zl 13 0 [12,15,5,29,45] (by decide)
  have Xay:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xaz:=zl 21 0 [23,17,29,5,53] (by decide)
  have XaA:=zu 43 1 [42,47,59] (by decide)
  have XaB:=zs 27 (by decide)
  have XaC:=zu 47 1 [45,63] (by decide)
  have XaD:=zc 9 (by decide)
  have XaE:=zu 28 1 [29,20,60] (by decide)
  have XaF:=zu 50 1 [48,58,18] (by decide)
  have XaG:=zu 15 1 [11,31,47] (by decide)
  have XaH:=zl 40 1 [41,42,44,32,8] (by decide)
  have XaI:=zu 44 1 [40,36,12] (by decide)
  have XaJ:=zu 29 0 [31,21,61] (by decide)
  have XaK:=zu 10 0 [11,14,42] (by decide)
  have XaL:=zl 36 0 [38,32,44,52,4] (by decide)
  have XaM:=zl 24 0 [26,28,16,8,56] (by decide)
  have XaN:=zu 45 1 [47,41,37] (by decide)
  have XaO:=zu 30 0 [31,26,22] (by decide)
  have XaP:=zu 12 1 [13,14,44] (by decide)
  have XaQ:=zl 37 1 [36,39,45,53,5] (by decide)
  have XaR:=zu 20 1 [21,28,52] (by decide)
  have XaS:=zl 42 1 [43,40,34,58,10] (by decide)
  have XaT:=zl 25 1 [24,27,29,17,9] (by decide)
  have XaU:=zu 46 1 [47,42,14] (by decide)
  have XaV:=zu 31 1 [30,27] (by decide)
  have XaW:=zu 13 1 [12,5,29] (by decide)
  have XaX:=zu 39 0 [35,47,7] (by decide)
  have XaY:=zu 21 1 [23,17,5] (by decide)
  have XaZ:=zu 43 1 [41,47,11] (by decide)
  have Xba:=zu 27 0 [31,11,59] (by decide)
  have Xbb:=zu 47 1 [43,15] (by decide)
  have Xbc:=zu 28 1 [30,12,60] (by decide)
  have Xbd:=zu 51 0 [49,59,35] (by decide)
  have Xbe:=zl 34 0 [35,32,38,42,50] (by decide)
  have Xbf:=zu 17 1 [19,21,25] (by decide)
  have Xbg:=zs 41 (by decide)
  have Xbh:=zu 23 0 [31,7,55] (by decide)
  have Xbi:=zu 45 0 [44,47,41] (by decide)
  have Xbj:=zu 29 1 [28,31,13] (by decide)
  have Xbk:=zl 10 0 [11,8,14,2,42] (by decide)
  have Xbl:=zl 36 1 [37,38,32,44,4] (by decide)
  have Xbm:=zu 19 0 [17,3,51] (by decide)
  have Xbn:=zl 41 1 [40,43,45,57,9] (by decide)
  have Xbo:=zu 25 0 [24,17,57] (by decide)
  have Xbp:=zu 45 1 [47,37,13] (by decide)
  have Xbq:=zu 30 1 [31,28,22] (by decide)
  have Xbr:=zl 12 1 [13,14,8,4,44] (by decide)
  have Xbs:=zu 38 0 [36,54,6] (by decide)
  have Xbt:=zl 20 1 [22,16,28,4,52] (by decide)
  have Xbu:=zu 43 0 [42,41,47] (by decide)
  have Xbv:=zs 26 (by decide)
  have Xbw:=zu 47 0 [45,63] (by decide)
  have Xbx:=zu 31 1 [29,27] (by decide)
  have Xby:=zu 14 0 [10,6,30] (by decide)
  have Xbz:=zu 39 1 [38,47,55] (by decide)
  have XbA:=zl 21 1 [20,23,29,5,53] (by decide)
  have XbB:=zs 44 (by decide)
  have XbC:=zu 27 1 [26,31,59] (by decide)
  have XbD:=zu 48 1 [50,52] (by decide)
  have XbE:=zc 1 (by decide)
  have XbF:=zu 29 0 [28,31,25] (by decide)
  have XbG:=zl 34 0 [32,38,42,50,2] (by decide)
  have XbH:=zu 18 1 [19,22,26] (by decide)
  have XbI:=zu 41 1 [40,43,33] (by decide)
  have XbJ:=zu 23 1 [21,19,31] (by decide)
  have XbK:=zu 45 0 [47,41,61] (by decide)
  have XbL:=zu 29 1 [31,25,61] (by decide)
  have XbM:=zu 11 0 [10,9,27] (by decide)
  have XbN:=zs 37 (by decide)
  have XbO:=zl 19 1 [17,23,27,3,51] (by decide)
  have XbP:=zu 42 0 [40,34,58] (by decide)
  have XbQ:=zl 25 0 [24,29,17,9,57] (by decide)
  have XbR:=zu 46 0 [47,44,14] (by decide)
  have XbS:=zu 30 1 [31,26,14] (by decide)
  have XbT:=zs 13 (by decide)
  have XbU:=zl 38 1 [39,36,34,46,54] (by decide)
  have XbV:=zu 21 0 [20,29,5] (by decide)
  have XbW:=zu 43 0 [47,35,59] (by decide)
  have XbX:=zu 26 0 [30,10,58] (by decide)
  have XbY:=zu 47 1 [46,39] (by decide)
  have XbZ:=zu 31 1 [27,23] (by decide)
  have Xca:=zl 14 1 [15,10,6,30,46] (by decide)
  have Xcb:=zu 39 1 [37,47,7] (by decide)
  have Xcc:=zu 22 0 [20,30,6] (by decide)
  have Xcd:=zu 44 0 [40,36,60] (by decide)
  have Xce:=zu 27 1 [31,19,11] (by decide)
  have Xcf:=zu 49 0 [48,51,53] (by decide)
  have Xcg:=zl 28 0 [29,30,24,12,60] (by decide)
  have Xch:=zu 49 0 [48,57,17] (by decide)
  have Xci:=zc 6 (by decide)
  have Xcj:=zu 31 1 [15,63] (by decide)
  have Xck:=zu 15 0 [7,31,47] (by decide)
  have Xcl:=zl 40 0 [41,42,32,56,8] (by decide)
  have Xcm:=zu 22 1 [18,30,54] (by decide)
  have Xcn:=zu 44 1 [46,36,12] (by decide)
  have Xco:=zu 29 0 [31,25,13] (by decide)
  have Xcp:=zs 36 (by decide)
  have Xcq:=zu 24 0 [25,26,28] (by decide)
  have Xcr:=zu 45 1 [44,47,37] (by decide)
  have Xcs:=zu 30 0 [31,28,26] (by decide)
  have Xct:=zl 11 1 [10,15,3,27,43] (by decide)
  have Xcu:=zu 37 1 [36,33,5] (by decide)
  have Xcv:=zl 20 0 [22,16,28,4,52] (by decide)
  have Xcw:=zu 42 1 [40,46,58] (by decide)
  have Xcx:=zu 25 1 [29,17,9] (by decide)
  have Xcy:=zu 46 1 [47,44,14] (by decide)
  have Xcz:=zu 31 0 [29,27] (by decide)
  have XcA:=zl 13 0 [15,9,5,29,45] (by decide)
  have XcB:=zu 21 1 [20,23,17] (by decide)
  have XcC:=zu 43 1 [42,47,11] (by decide)
  have XcD:=zu 27 0 [26,25,31] (by decide)
  have XcE:=zu 47 1 [45,15] (by decide)
  have XcF:=zc 2 (by decide)
  have XcG:=zu 28 1 [29,12,60] (by decide)
  have XcH:=zu 51 0 [49,55,59] (by decide)
  have XcI:=zl 33 1 [32,35,37,49,1] (by decide)
  have XcJ:=zu 15 1 [7,31,47] (by decide)
  have XcK:=zl 40 1 [41,42,32,56,8] (by decide)
  have XcL:=zu 23 0 [21,31,7] (by decide)
  have XcM:=zu 44 1 [40,60,12] (by decide)
  have XcN:=zu 29 0 [31,13,61] (by decide)
  have XcO:=zu 10 0 [11,26,42] (by decide)
  have XcP:=zu 36 1 [37,38,44] (by decide)
  have XcQ:=zu 41 1 [45,33,57] (by decide)
  have XcR:=zc 7 (by decide)
  have XcS:=zs 25 (by decide)
  have XcT:=zu 45 1 [47,41,61] (by decide)
  have XcU:=zu 30 0 [31,26,62] (by decide)
  have XcV:=zs 38 (by decide)
  have XcW:=zl 20 1 [21,22,16,28,4] (by decide)
  have XcX:=zl 42 1 [43,46,34,58,10] (by decide)
  have XcY:=zl 25 1 [24,27,29,17,57] (by decide)
  have XcZ:=zu 46 1 [47,38,62] (by decide)
  have Xda:=zu 31 1 [30,23] (by decide)
  have Xdb:=zu 13 1 [12,5,45] (by decide)
  have Xdc:=zu 39 0 [47,55,7] (by decide)
  have Xdd:=zu 21 1 [17,29,5] (by decide)
  have Xde:=zu 43 1 [47,35,59] (by decide)
  have Xdf:=zu 27 1 [26,25,31] (by decide)
  have Xdg:=zu 47 1 [39,63] (by decide)
  have Xdh:=zu 28 1 [20,12,60] (by decide)
  have Xdi:=zu 51 0 [55,59,35] (by decide)
  have Xdj:=zl 34 0 [35,32,38,42,2] (by decide)
  have Xdk:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xdl:=zu 41 0 [40,57,9] (by decide)
  have Xdm:=zu 23 1 [22,21,31] (by decide)
  have Xdn:=zu 45 0 [44,47,37] (by decide)
  have Xdo:=zu 29 1 [28,31,61] (by decide)
  have Xdp:=zl 10 0 [11,8,2,26,42] (by decide)
  have Xdq:=zl 36 1 [37,38,32,52,4] (by decide)
  have Xdr:=zl 19 0 [17,23,27,3,51] (by decide)
  have Xds:=zs 42 (by decide)
  have Xdt:=zu 25 0 [24,9,57] (by decide)
  have Xdu:=zs 46 (by decide)
  have Xdv:=zu 30 1 [31,28,14] (by decide)
  have Xdw:=zl 12 1 [13,14,4,28,44] (by decide)
  have Xdx:=zu 38 0 [34,46,54] (by decide)
  have Xdy:=zs 21 (by decide)
  have Xdz:=zu 26 0 [27,24,10] (by decide)
  have XdA:=zl 47 0 [46,45,43,39,63,15] (by decide)
  have XdB:=zu 31 1 [29,23] (by decide)
  have XdC:=zu 14 0 [10,6,46] (by decide)
  have XdD:=zu 39 1 [38,47,7] (by decide)
  have XdE:=zl 21 1 [23,17,29,5,53] (by decide)
  have XdF:=zu 27 1 [25,31,19] (by decide)
  have XdG:=zu 48 1 [50,56] (by decide)
  have XdH:=zu 29 0 [28,31,21] (by decide)
  have XdI:=zs 35 (by decide)
  have XdJ:=zu 41 1 [40,45,33] (by decide)
  have XdK:=zu 23 1 [21,31,7] (by decide)
  have XdL:=zu 45 0 [47,41,13] (by decide)
  have XdM:=zu 29 1 [31,21,13] (by decide)
  have XdN:=zu 11 0 [10,9,43] (by decide)
  have XdO:=zu 37 0 [36,53,5] (by decide)
  have XdP:=zs 20 (by decide)
  have XdQ:=zu 42 0 [40,34,10] (by decide)
  have XdR:=zl 25 0 [27,29,17,9,57] (by decide)
  have XdS:=zu 46 0 [47,38,62] (by decide)
  have XdT:=zu 30 1 [31,22,14] (by decide)
  have XdU:=zl 13 0 [12,15,9,5,29] (by decide)
  have XdV:=zl 38 1 [39,36,34,46,6] (by decide)
  have XdW:=zu 21 0 [20,5,53] (by decide)
  have XdX:=zu 43 0 [47,59,11] (by decide)
  have XdY:=zu 26 1 [27,18,58] (by decide)
  have XdZ:=zu 47 1 [46,63] (by decide)
  have Xea:=zu 31 1 [27,15] (by decide)
  have Xeb:=zs 15 (by decide)
  have Xec:=zu 39 1 [35,47,55] (by decide)
  have Xed:=zu 22 0 [20,6,54] (by decide)
  have Xee:=zl 44 0 [45,46,40,60,12] (by decide)
  have Xef:=zu 27 1 [31,19,59] (by decide)
  have Xeg:=zu 49 0 [48,51,57] (by decide)
  have Xeh:=zl 28 0 [29,30,20,12,60] (by decide)
  have Xei:=zu 50 1 [48,54,58] (by decide)
  have Xej:=zl 31 1 [30,29,27,23,15,63] (by decide)
  have Xek:=zu 15 1 [14,31,47] (by decide)
  have Xel:=zl 40 0 [41,44,32,56,8] (by decide)
  have Xem:=zl 22 1 [23,20,30,6,54] (by decide)
  have Xen:=zu 44 1 [46,60,12] (by decide)
  have Xeo:=zu 29 0 [31,25,61] (by decide)
  have Xep:=zl 36 0 [37,38,32,52,4] (by decide)
  have Xeq:=zu 41 1 [43,33,57] (by decide)
  have Xer:=zl 24 0 [25,26,16,8,56] (by decide)
  have Xes:=zu 45 1 [44,47,61] (by decide)
  have Xet:=zu 30 0 [31,28,14] (by decide)
  have Xeu:=zl 11 1 [9,15,3,27,43] (by decide)
  have Xev:=zu 37 1 [39,33,5] (by decide)
  have Xew:=zu 20 1 [21,22,28] (by decide)
  have Xex:=zl 42 1 [43,40,46,34,58] (by decide)
  have Xey:=zu 25 1 [29,17,57] (by decide)
  have Xez:=zu 46 1 [47,42,38] (by decide)
  have XeA:=zl 31 0 [30,29,27,23,15,63] (by decide)
  have XeB:=zu 13 1 [12,9,5] (by decide)
  have XeC:=zu 39 0 [37,35,47] (by decide)
  have XeD:=zu 21 1 [20,17,29] (by decide)
  have XeE:=zu 43 1 [41,47,35] (by decide)
  have XeF:=zu 27 0 [26,31,59] (by decide)
  have XeG:=zu 47 1 [43,39] (by decide)
  have XeH:=zu 28 1 [30,20,12] (by decide)
  have XeI:=zu 51 0 [49,55,35] (by decide)
  have XeJ:=zl 33 1 [32,35,41,49,1] (by decide)
  have XeK:=zs 17 (by decide)
  have XeL:=zl 40 1 [41,44,32,56,8] (by decide)
  have XeM:=zu 23 0 [21,31,55] (by decide)
  have XeN:=zu 44 1 [36,60,12] (by decide)
  have XeO:=zu 29 1 [28,31,25] (by decide)
  have XeP:=zu 10 0 [14,26,42] (by decide)
  have XeQ:=zu 36 1 [37,38,52] (by decide)
  have XeR:=zl 18 1 [19,16,22,26,50] (by decide)
  have XeS:=zu 41 1 [45,33,9] (by decide)
  have XeT:=zu 45 1 [47,41,13] (by decide)
  have XeU:=zu 30 0 [31,22,14] (by decide)
  have XeV:=zu 12 1 [14,28,44] (by decide)
  have XeW:=zu 38 0 [36,34,54] (by decide)
  have XeX:=zl 20 1 [21,22,16,4,52] (by decide)
  have XeY:=zl 42 1 [40,46,34,58,10] (by decide)
  have XeZ:=zl 25 1 [24,27,29,9,57] (by decide)
  have Xfa:=zu 46 1 [47,38,14] (by decide)
  have Xfb:=zu 31 1 [30,15] (by decide)
  have Xfc:=zl 13 1 [15,9,5,29,45] (by decide)
  have Xfd:=zu 39 1 [38,37,47] (by decide)
  have Xfe:=zl 21 1 [20,23,17,29,5] (by decide)
  have Xff:=zu 43 1 [47,35,11] (by decide)
  have Xfg:=zu 27 1 [26,31,19] (by decide)
  have Xfh:=zu 47 1 [39,15] (by decide)
  have Xfi:=zl 28 1 [29,30,24,20,60] (by decide)
  have Xfj:=zu 51 0 [55,59,19] (by decide)
  have Xfk:=zl 34 0 [35,32,38,50,2] (by decide)
  have Xfl:=zl 17 1 [16,19,25,1,49] (by decide)
  have Xfm:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xfn:=zu 23 1 [22,19,31] (by decide)
  have Xfo:=zu 45 0 [44,47,13] (by decide)
  have Xfp:=zu 29 1 [31,25,21] (by decide)
  have Xfq:=zl 10 0 [8,14,2,26,42] (by decide)
  have Xfr:=zl 36 1 [37,32,44,52,4] (by decide)
  have Xfs:=zu 19 1 [18,17,23] (by decide)
  have Xft:=zu 42 0 [43,40,10] (by decide)
  have Xfu:=zu 25 0 [17,9,57] (by decide)
  have Xfv:=zu 46 0 [47,44,42] (by decide)
  have Xfw:=zu 30 1 [31,28,62] (by decide)
  have Xfx:=zl 12 1 [13,8,4,28,44] (by decide)
  have Xfy:=zu 38 0 [34,54,6] (by decide)
  have Xfz:=zu 21 0 [20,17,5] (by decide)
  have XfA:=zu 43 0 [42,47,59] (by decide)
  have XfB:=zu 26 0 [24,30,10] (by decide)
  have XfC:=zu 47 1 [46,45] (by decide)
  have XfD:=zu 31 1 [29,15] (by decide)
  have XfE:=zl 14 0 [15,12,6,30,46] (by decide)
  have XfF:=zu 39 1 [37,35,47] (by decide)
  have XfG:=zs 22 (by decide)
  have XfH:=zu 44 0 [46,40,36] (by decide)
  have XfI:=zu 27 1 [25,31,11] (by decide)
  have XfJ:=zu 48 1 [52,56] (by decide)
  have XfK:=zu 29 0 [28,31,13] (by decide)
  have XfL:=zu 35 0 [34,51,3] (by decide)
  have XfM:=zu 18 1 [19,22,50] (by decide)
  have XfN:=zu 41 1 [40,45,9] (by decide)
  have XfO:=zu 23 1 [21,31,55] (by decide)
  have XfP:=zu 45 0 [47,37,61] (by decide)
  have XfQ:=zu 29 1 [31,21,61] (by decide)
  have XfR:=zl 11 1 [10,9,15,3,27] (by decide)
  have XfS:=zl 37 0 [39,33,45,53,5] (by decide)
  have XfT:=zu 20 0 [21,22,28] (by decide)
  have XfU:=zu 42 0 [40,58,10] (by decide)
  have XfV:=zu 25 1 [27,17,9] (by decide)
  have XfW:=zu 46 1 [47,44,42] (by decide)
  have XfX:=zu 30 1 [31,22,62] (by decide)
  have XfY:=zl 13 0 [12,15,9,5,45] (by decide)
  have XfZ:=zu 21 0 [17,5,53] (by decide)
  have Xga:=zu 43 1 [42,41,47] (by decide)
  have Xgb:=zu 26 1 [30,18,58] (by decide)
  have Xgc:=zu 47 1 [46,15] (by decide)
  have Xgd:=zu 31 1 [27,63] (by decide)
  have Xge:=zu 15 0 [14,31,47] (by decide)
  have Xgf:=zu 39 1 [35,47,7] (by decide)
  have Xgg:=zu 22 1 [23,18,54] (by decide)
  have Xgh:=zu 44 1 [45,40,12] (by decide)
  have Xgi:=zu 27 1 [31,11,59] (by decide)
  have Xgj:=zu 49 0 [48,51,17] (by decide)
  have Xgk:=zu 28 1 [29,20,12] (by decide)
  have Xgl:=zu 50 1 [48,54,18] (by decide)
  have Xgm:=zu 33 1 [35,37,41] (by decide)
  have Xgn:=zu 15 1 [13,31,47] (by decide)
  have Xgo:=zl 40 0 [42,44,32,56,8] (by decide)
  have Xgp:=zu 23 0 [22,21,31] (by decide)
  have Xgq:=zu 44 1 [40,36,60] (by decide)
  have Xgr:=zu 29 0 [31,21,13] (by decide)
  have Xgs:=zu 10 0 [11,14,26] (by decide)
  have Xgt:=zl 36 0 [37,32,44,52,4] (by decide)
  have Xgu:=zu 18 1 [22,26,50] (by decide)
  have Xgv:=zu 41 1 [43,33,9] (by decide)
  have Xgw:=zl 24 0 [25,28,16,8,56] (by decide)
  have Xgx:=zu 45 1 [44,47,13] (by decide)
  have Xgy:=zu 30 0 [31,28,62] (by decide)
  have Xgz:=zu 12 1 [13,14,28] (by decide)
  have XgA:=zu 37 1 [33,45,5] (by decide)
  have XgB:=zu 20 1 [21,22,52] (by decide)
  have XgC:=zl 42 1 [43,40,46,34,10] (by decide)
  have XgD:=zu 25 1 [17,9,57] (by decide)
  have XgE:=zu 46 1 [47,42,62] (by decide)
  have XgF:=zu 31 1 [30,29] (by decide)
  have XgG:=zu 13 1 [12,9,45] (by decide)
  have XgH:=zu 39 0 [35,47,55] (by decide)
  have XgI:=zu 21 1 [20,17,5] (by decide)
  have XgJ:=zu 43 1 [41,47,59] (by decide)
  have XgK:=zu 27 0 [25,31,59] (by decide)
  have XgL:=zu 47 1 [43,63] (by decide)
  have XgM:=zu 28 1 [30,20,60] (by decide)
  have XgN:=zu 51 0 [49,55,19] (by decide)
  have XgO:=zl 33 1 [32,37,41,49,1] (by decide)
  have XgP:=zu 17 0 [21,25,49] (by decide)
  have XgQ:=zl 40 1 [42,44,32,56,8] (by decide)
  have XgR:=zu 23 0 [19,31,55] (by decide)
  have XgS:=zl 44 1 [45,46,40,36,60] (by decide)
  have XgT:=zu 29 1 [28,31,21] (by decide)
  have XgU:=zl 10 0 [11,8,14,2,26] (by decide)
  have XgV:=zu 36 1 [37,44,52] (by decide)
  have XgW:=zs 19 (by decide)
  have XgX:=zu 41 1 [33,57,9] (by decide)
  have XgY:=zu 25 0 [24,17,9] (by decide)
  have XgZ:=zu 45 1 [47,37,61] (by decide)
  have Xha:=zu 30 1 [31,28,26] (by decide)
  have Xhb:=zl 12 1 [13,14,8,4,28] (by decide)
  have Xhc:=zu 38 0 [36,34,6] (by decide)
  have Xhd:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xhe:=zs 43 (by decide)
  have Xhf:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xhg:=zu 46 1 [47,62,14] (by decide)
  have Xhh:=zu 31 1 [30,63] (by decide)
  have Xhi:=zs 14 (by decide)
  have Xhj:=zu 39 1 [38,35,47] (by decide)
  have Xhk:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xhl:=zu 43 1 [47,59,11] (by decide)
  have Xhm:=zu 27 1 [26,31,11] (by decide)
  have Xhn:=zl 47 1 [46,45,43,39,63,15] (by decide)
  have Xho:=zs 29 (by decide)
  have Xhp:=zu 51 0 [55,35,19] (by decide)
  have Xhq:=zl 34 0 [35,32,42,50,2] (by decide)
  have Xhr:=zl 17 1 [16,21,25,1,49] (by decide)
  have Xhs:=zl 41 0 [43,45,33,57,9] (by decide)
  have Xht:=zu 23 1 [22,31,55] (by decide)
  have Xhu:=zu 45 0 [47,41,37] (by decide)
  have Xhv:=zu 29 1 [31,25,13] (by decide)
  have Xhw:=zu 11 0 [10,9,3] (by decide)
  have Xhx:=zl 36 1 [38,32,44,52,4] (by decide)
  have Xhy:=zu 19 1 [18,17,27] (by decide)
  have Xhz:=zu 42 0 [40,46,10] (by decide)
  have XhA:=zl 25 0 [24,27,29,17,9] (by decide)
  have XhB:=zu 46 0 [47,44,62] (by decide)
  have XhC:=zu 30 1 [31,26,22] (by decide)
  have XhD:=zl 12 1 [14,8,4,28,44] (by decide)
  have XhE:=zu 38 1 [36,46,54] (by decide)
  have XhF:=zu 21 0 [20,17,53] (by decide)
  have XhG:=zu 43 0 [41,47,59] (by decide)
  have XhH:=zu 26 0 [24,10,58] (by decide)
  have XhI:=zu 47 1 [46,43] (by decide)
  have XhJ:=zu 31 1 [29,63] (by decide)
  have XhK:=zu 39 1 [37,47,55] (by decide)
  have XhL:=zu 27 1 [25,31,59] (by decide)
  have XhM:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have XhN:=zu 29 0 [28,31,61] (by decide)
  have XhO:=zl 35 0 [33,39,43,51,3] (by decide)
  have XhP:=zu 41 1 [40,33,57] (by decide)
  have XhQ:=zu 23 1 [19,31,7] (by decide)
  have XhR:=zu 45 0 [47,61,13] (by decide)
  have XhS:=zu 29 1 [31,13,61] (by decide)
  have XhT:=zl 11 1 [10,9,15,3,43] (by decide)
  have XhU:=zu 37 1 [36,39,33] (by decide)
  have XhV:=zl 20 0 [21,22,16,4,52] (by decide)
  have XhW:=zu 42 0 [46,58,10] (by decide)
  have XhX:=zu 25 1 [27,17,57] (by decide)
  have XhY:=zu 46 1 [47,44,38] (by decide)
  have XhZ:=zu 30 1 [31,14,62] (by decide)
  have Xia:=zl 13 0 [12,15,9,29,45] (by decide)
  have Xib:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xic:=zl 21 0 [20,23,17,29,5] (by decide)
  have Xid:=zu 43 1 [42,47,35] (by decide)
  have Xie:=zl 26 1 [27,24,30,10,58] (by decide)
  have Xif:=zu 47 1 [45,43] (by decide)
  have Xig:=zu 31 1 [23,15] (by decide)
  have Xih:=zu 15 0 [13,31,47] (by decide)
  have Xii:=zs 40 (by decide)
  have Xij:=zu 22 1 [20,18,30] (by decide)
  have Xik:=zu 44 1 [45,36,12] (by decide)
  have Xil:=zs 28 (by decide)
  have Xim:=zu 49 0 [48,53,57] (by decide)
  have Xin:=zu 0 0 [1,4] (by decide)
  have Xio:=zu 9 0 [11,13,41] (by decide)
  have Xip:=zl 3 0 [2,1,7,11,35] (by decide)
  have Xiq:=zl 9 1 [11,13,1,25,41] (by decide)
  have Xir:=zl 5 0 [4,7,1,21,37] (by decide)
  have Xis:=zu 7 0 [6,5,3] (by decide)
  have Xit:=zu 1 0 [0,3,5] (by decide)
  have Xiu:=zu 9 0 [13,25,41] (by decide)
  have Xiv:=zu 4 0 [5,0,20] (by decide)
  have Xiw:=zl 5 1 [4,7,1,13,37] (by decide)
  have Xix:=zl 7 0 [5,3,15,23,39] (by decide)
  have Xiy:=zu 1 0 [0,5,17] (by decide)
  have Xiz:=zu 9 1 [11,13,25] (by decide)
  have XiA:=zu 4 0 [0,20,36] (by decide)
  have XiB:=zu 6 0 [7,14,22] (by decide)
  have XiC:=zu 8 0 [9,10,0] (by decide)
  have XiD:=zu 3 0 [1,7,35] (by decide)
  have XiE:=zl 9 1 [8,11,13,1,25] (by decide)
  have XiF:=zu 5 0 [7,21,37] (by decide)
  have XiG:=zl 6 0 [7,4,2,14,38] (by decide)
  have XiH:=zu 8 0 [10,0,40] (by decide)
  have XiI:=zu 0 0 [1,8] (by decide)
  have XiJ:=zu 9 0 [11,1,25] (by decide)
  have XiK:=zl 3 0 [2,1,7,19,35] (by decide)
  have XiL:=zu 10 0 [11,8,14] (by decide)
  have XiM:=zu 5 1 [7,21,37] (by decide)
  have XiN:=zu 7 0 [6,3,23] (by decide)
  have XiO:=zu 1 0 [0,3,9] (by decide)
  have XiP:=zu 9 0 [1,25,41] (by decide)
  have XiQ:=zu 4 0 [5,0,36] (by decide)
  have XiR:=zl 5 1 [4,7,1,21,37] (by decide)
  have XiS:=zl 7 1 [6,5,15,23,39] (by decide)
  have XiT:=zu 1 0 [0,9,17] (by decide)
  have XiU:=zu 9 1 [11,13,41] (by decide)
  have XiV:=zs 5 (by decide)
  have XiW:=zu 6 0 [7,14,38] (by decide)
  have XiX:=zu 8 0 [9,0,24] (by decide)
  have XiY:=zu 3 0 [7,11,19] (by decide)
  have XiZ:=zl 9 1 [8,11,13,1,41] (by decide)
  have Xja:=zu 5 0 [13,21,37] (by decide)
  have Xjb:=zl 6 0 [7,4,2,22,38] (by decide)
  have Xjc:=zu 8 0 [0,24,40] (by decide)
  have Xjd:=zu 0 0 [4,8] (by decide)
  have Xje:=zu 9 0 [11,1,41] (by decide)
  have Xjf:=zl 3 0 [2,1,11,19,35] (by decide)
  have Xjg:=zu 10 0 [11,8,42] (by decide)
  have Xjh:=zu 5 1 [13,21,37] (by decide)
  have Xji:=zu 7 0 [6,3,39] (by decide)
  have Xjj:=zu 1 0 [0,3,17] (by decide)
  have Xjk:=zu 4 0 [6,0,20] (by decide)
  have Xjl:=zc 8 (by decide)
  have Xjm:=zl 5 1 [4,1,13,21,37] (by decide)
  have Xjn:=zl 7 1 [6,3,15,23,39] (by decide)
  have Xjo:=zu 3 0 [1,7,11] (by decide)
  have Xjp:=zu 9 1 [11,25,41] (by decide)
  have Xjq:=zu 5 0 [7,13,21] (by decide)
  have Xjr:=zu 6 0 [7,22,38] (by decide)
  have Xjs:=zu 8 0 [9,0,40] (by decide)
  have Xjt:=zu 3 0 [7,11,35] (by decide)
  have Xju:=zl 9 1 [8,11,1,25,41] (by decide)
  have Xjv:=zl 6 0 [4,2,14,22,38] (by decide)
  have Xjw:=zs 9 (by decide)
  have Xjx:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xjy:=zu 9 0 [11,25,41] (by decide)
  have Xjz:=zu 4 0 [5,6,0] (by decide)
  have XjA:=zl 5 1 [4,7,1,13,21] (by decide)
  have XjB:=zl 7 0 [6,5,15,23,39] (by decide)
  have XjC:=zu 1 0 [0,5,9] (by decide)
  have XjD:=zl 9 0 [8,11,1,25,41] (by decide)
  have XjE:=zu 4 0 [6,0,36] (by decide)
  have XjF:=zl 5 1 [7,1,13,21,37] (by decide)
  have XjG:=zl 7 1 [5,3,15,23,39] (by decide)
  have XjH:=zu 3 0 [1,7,19] (by decide)
  have XjI:=zu 9 1 [13,25,41] (by decide)
  have XjJ:=zu 5 0 [7,13,37] (by decide)
  have XjK:=zu 6 0 [14,22,38] (by decide)
  have XjL:=zu 8 0 [10,0,24] (by decide)
  have XjM:=zu 3 0 [11,19,35] (by decide)
  have XjN:=zl 9 1 [8,13,1,25,41] (by decide)
  have XjO:=zs 7 (by decide)
  have XjP:=zu 9 0 [11,13,25] (by decide)
  have XjQ:=zu 57 1 [56,59,25] (by decide)
  have XjR:=zl 62 1 [63,60,58,46,30] (by decide)
  have XjS:=zb 25 1 (by decide)
  have XjT:=zu 52 1 [48,60,36] (by decide)
  have XjU:=zl 58 0 [56,62,50,42,26] (by decide)
  have XjV:=zb 0 3 (by decide)
  have XjW:=zb 35 3 (by decide)
  have XjX:=zu 54 0 [55,62,22] (by decide)
  have XjY:=zu 60 0 [61,62,28] (by decide)
  have XjZ:=zb 6 1 (by decide)
  have Xka:=zb 41 1 (by decide)
  have Xkb:=zl 55 1 [54,53,63,39,23] (by decide)
  have Xkc:=zu 61 0 [60,57,53] (by decide)
  have Xkd:=zb 14 0 (by decide)
  have Xke:=zu 57 1 [59,41,25] (by decide)
  have Xkf:=zu 63 0 [61,47,31] (by decide)
  have Xkg:=zu 53 0 [55,49,61] (by decide)
  have Xkh:=zl 58 1 [59,56,50,42,26] (by decide)
  have Xki:=zb 36 4 (by decide)
  have Xkj:=zl 54 0 [52,50,62,38,22] (by decide)
  have Xkk:=zl 60 0 [61,56,52,44,28] (by decide)
  have Xkl:=zb 9 0 (by decide)
  have Xkm:=zu 56 1 [57,60,48] (by decide)
  have Xkn:=zl 61 1 [60,63,53,45,29] (by decide)
  have Xko:=zb 20 1 (by decide)
  have Xkp:=zl 57 1 [56,61,49,41,25] (by decide)
  have Xkq:=zu 63 1 [61,47,31] (by decide)
  have Xkr:=zb 31 4 (by decide)
  have Xks:=zu 53 0 [55,61,21] (by decide)
  have Xkt:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xku:=zl 54 1 [55,52,50,62,38] (by decide)
  have Xkv:=zu 60 1 [62,56,28] (by decide)
  have Xkw:=zb 10 3 (by decide)
  have Xkx:=zb 47 3 (by decide)
  have Xky:=zu 56 1 [60,48,40] (by decide)
  have Xkz:=zu 62 0 [58,54,46] (by decide)
  have XkA:=zb 20 5 (by decide)
  have XkB:=zu 51 0 [59,35,19] (by decide)
  have XkC:=zu 58 0 [59,62,26] (by decide)
  have XkD:=zb 0 1 (by decide)
  have XkE:=zb 34 3 (by decide)
  have XkF:=zu 53 0 [49,37,21] (by decide)
  have XkG:=zl 59 1 [58,63,51,43,27] (by decide)
  have XkH:=zb 3 5 (by decide)
  have XkI:=zb 40 2 (by decide)
  have XkJ:=zl 54 1 [55,50,62,38,22] (by decide)
  have XkK:=zl 60 1 [61,62,56,44,28] (by decide)
  have XkL:=zb 13 1 (by decide)
  have XkM:=zu 57 0 [59,61,25] (by decide)
  have XkN:=zb 24 1 (by decide)
  have XkO:=zu 57 1 [56,41,25] (by decide)
  have XkP:=zl 62 1 [63,58,54,46,30] (by decide)
  have XkQ:=zb 25 2 (by decide)
  have XkR:=zu 52 1 [48,60,20] (by decide)
  have XkS:=zl 58 1 [59,56,62,50,42] (by decide)
  have XkT:=zb 0 4 (by decide)
  have XkU:=zb 35 5 (by decide)
  have XkV:=zu 54 0 [55,38,22] (by decide)
  have XkW:=zu 60 0 [61,44,28] (by decide)
  have XkX:=zb 6 2 (by decide)
  have XkY:=zb 41 2 (by decide)
  have XkZ:=zl 55 1 [54,51,63,39,23] (by decide)
  have Xla:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xlb:=zb 14 4 (by decide)
  have Xlc:=zl 57 1 [56,59,61,49,41] (by decide)
  have Xld:=zu 63 0 [59,47,31] (by decide)
  have Xle:=zb 31 0 (by decide)
  have Xlf:=zu 53 0 [55,49,37] (by decide)
  have Xlg:=zl 58 1 [59,62,50,42,26] (by decide)
  have Xlh:=zb 36 5 (by decide)
  have Xli:=zu 54 1 [55,38,22] (by decide)
  have Xlj:=zl 60 0 [62,56,52,44,28] (by decide)
  have Xlk:=zb 9 3 (by decide)
  have Xll:=zb 47 0 (by decide)
  have Xlm:=zu 56 1 [57,48,40] (by decide)
  have Xln:=zl 61 1 [63,57,53,45,29] (by decide)
  have Xlo:=zb 20 2 (by decide)
  have Xlp:=zl 57 1 [59,61,49,41,25] (by decide)
  have Xlq:=zu 63 1 [59,47,31] (by decide)
  have Xlr:=zb 34 0 (by decide)
  have Xls:=zu 53 0 [55,37,21] (by decide)
  have Xlt:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xlu:=zb 37 4 (by decide)
  have Xlv:=zl 54 1 [55,52,50,62,22] (by decide)
  have Xlw:=zu 60 1 [62,44,28] (by decide)
  have Xlx:=zb 10 4 (by decide)
  have Xly:=zl 62 0 [63,60,58,46,30] (by decide)
  have Xlz:=zb 21 1 (by decide)
  have XlA:=zu 52 1 [54,48,60] (by decide)
  have XlB:=zu 58 0 [59,42,26] (by decide)
  have XlC:=zb 34 4 (by decide)
  have XlD:=zu 53 0 [61,37,21] (by decide)
  have XlE:=zl 59 1 [57,63,51,43,27] (by decide)
  have XlF:=zb 5 0 (by decide)
  have XlG:=zb 40 3 (by decide)
  have XlH:=zl 54 1 [52,50,62,38,22] (by decide)
  have XlI:=zl 60 1 [61,62,52,44,28] (by decide)
  have XlJ:=zb 13 2 (by decide)
  have XlK:=zu 57 0 [59,49,25] (by decide)
  have XlL:=zu 62 1 [60,58,30] (by decide)
  have XlM:=zb 24 3 (by decide)
  have XlN:=zu 57 1 [59,61,41] (by decide)
  have XlO:=zs 63 (by decide)
  have XlP:=zb 28 0 (by decide)
  have XlQ:=zu 52 1 [48,36,20] (by decide)
  have XlR:=zl 58 1 [59,56,62,50,26] (by decide)
  have XlS:=zb 36 1 (by decide)
  have XlT:=zu 54 0 [62,38,22] (by decide)
  have XlU:=zu 60 0 [62,44,28] (by decide)
  have XlV:=zb 7 1 (by decide)
  have XlW:=zb 44 0 (by decide)
  have XlX:=zl 55 1 [53,51,63,39,23] (by decide)
  have XlY:=zl 61 0 [63,57,53,45,29] (by decide)
  have XlZ:=zb 19 3 (by decide)
  have Xma:=zl 57 1 [56,59,61,49,25] (by decide)
  have Xmb:=zu 63 0 [55,47,31] (by decide)
  have Xmc:=zb 31 1 (by decide)
  have Xmd:=zu 53 0 [55,49,21] (by decide)
  have Xme:=zl 58 1 [56,62,50,42,26] (by decide)
  have Xmf:=zu 54 1 [52,62,22] (by decide)
  have Xmg:=zb 10 1 (by decide)
  have Xmh:=zb 47 1 (by decide)
  have Xmi:=zu 56 1 [58,60,48] (by decide)
  have Xmj:=zs 62 (by decide)
  have Xmk:=zb 20 3 (by decide)
  have Xml:=zs 58 (by decide)
  have Xmm:=zu 63 1 [55,47,31] (by decide)
  have Xmn:=zb 34 1 (by decide)
  have Xmo:=zu 53 0 [49,61,37] (by decide)
  have Xmp:=zl 59 0 [57,63,51,43,27] (by decide)
  have Xmq:=zb 40 0 (by decide)
  have Xmr:=zl 54 1 [55,52,50,38,22] (by decide)
  have Xms:=zl 60 1 [61,62,56,52,44] (by decide)
  have Xmt:=zb 10 5 (by decide)
  have Xmu:=zs 57 (by decide)
  have Xmv:=zl 62 0 [63,60,54,46,30] (by decide)
  have Xmw:=zb 21 3 (by decide)
  have Xmx:=zu 52 1 [54,48,36] (by decide)
  have Xmy:=zu 58 0 [62,42,26] (by decide)
  have Xmz:=zb 0 2 (by decide)
  have XmA:=zb 34 5 (by decide)
  have XmB:=zs 54 (by decide)
  have XmC:=zs 60 (by decide)
  have XmD:=zb 5 2 (by decide)
  have XmE:=zb 40 4 (by decide)
  have XmF:=zu 55 0 [54,53,51] (by decide)
  have XmG:=zl 60 1 [61,56,52,44,28] (by decide)
  have XmH:=zb 13 3 (by decide)
  have XmI:=zu 57 0 [59,41,25] (by decide)
  have XmJ:=zu 62 1 [58,54,30] (by decide)
  have XmK:=zb 24 4 (by decide)
  have XmL:=zu 57 1 [59,61,25] (by decide)
  have XmM:=zu 63 0 [62,47,31] (by decide)
  have XmN:=zb 28 4 (by decide)
  have XmO:=zl 52 1 [53,54,60,36,20] (by decide)
  have XmP:=zl 58 1 [59,56,62,42,26] (by decide)
  have XmQ:=zb 0 5 (by decide)
  have XmR:=zb 36 2 (by decide)
  have XmS:=zl 54 0 [55,52,50,38,22] (by decide)
  have XmT:=zb 7 3 (by decide)
  have XmU:=zu 56 1 [57,58,48] (by decide)
  have XmV:=zl 61 1 [60,63,57,45,29] (by decide)
  have XmW:=zb 19 5 (by decide)
  have XmX:=zl 57 1 [56,59,49,41,25] (by decide)
  have XmY:=zu 63 1 [62,47,31] (by decide)
  have XmZ:=zb 31 2 (by decide)
  have Xna:=zu 53 0 [55,61,37] (by decide)
  have Xnb:=zu 59 0 [58,57,51] (by decide)
  have Xnc:=zb 37 1 (by decide)
  have Xnd:=zu 54 1 [62,38,22] (by decide)
  have Xne:=zu 60 1 [62,56,44] (by decide)
  have Xnf:=zb 10 2 (by decide)
  have Xng:=zb 47 2 (by decide)
  have Xnh:=zu 56 1 [58,48,40] (by decide)
  have Xni:=zu 62 0 [60,58,54] (by decide)
  have Xnj:=zb 20 4 (by decide)
  have Xnk:=zu 58 0 [59,62,42] (by decide)
  have Xnl:=zb 0 0 (by decide)
  have Xnm:=zb 34 2 (by decide)
  have Xnn:=zu 53 0 [49,61,21] (by decide)
  have Xno:=zb 3 1 (by decide)
  have Xnp:=zb 40 1 (by decide)
  have Xnq:=zl 54 1 [55,52,62,38,22] (by decide)
  have Xnr:=zl 60 1 [61,62,56,52,28] (by decide)
  have Xns:=zb 13 0 (by decide)
  have Xnt:=zu 57 0 [59,61,41] (by decide)
  have Xnu:=zl 62 0 [63,58,54,46,30] (by decide)
  have Xnv:=zb 21 4 (by decide)
  have Xnw:=zu 52 1 [54,48,20] (by decide)
  have Xnx:=zl 58 0 [59,56,50,42,26] (by decide)
  have Xny:=zb 35 2 (by decide)
  have Xnz:=zu 54 0 [55,62,38] (by decide)
  have XnA:=zu 60 0 [61,62,44] (by decide)
  have XnB:=zb 5 4 (by decide)
  have XnC:=zb 40 5 (by decide)
  have XnD:=zl 55 0 [53,51,63,39,23] (by decide)
  have XnE:=zl 60 1 [62,56,52,44,28] (by decide)
  have XnF:=zb 13 4 (by decide)
  have XnG:=zb 24 5 (by decide)
  have XnH:=zu 25 1 [27,9,57] (by decide)
  have XnI:=zl 30 1 [28,26,22,14,62] (by decide)
  have XnJ:=zl 33 1 [32,35,37,41,1] (by decide)
  have XnK:=zu 23 0 [22,31,7] (by decide)
  have XnL:=zu 18 1 [22,2,50] (by decide)
  have XnM:=zu 41 1 [43,57,9] (by decide)
  have XnN:=zu 18 1 [19,2,50] (by decide)
  have XnO:=zu 41 1 [40,57,9] (by decide)
  have XnP:=zl 38 1 [36,34,46,54,6] (by decide)
  have XnQ:=zu 18 1 [26,2,50] (by decide)
  have XnR:=zu 12 1 [13,28,44] (by decide)
  have XnS:=zu 43 0 [42,47,35] (by decide)
  have XnT:=zu 44 0 [45,40,60] (by decide)
  have XnU:=zu 18 1 [19,22,2] (by decide)
  have XnV:=zu 18 1 [22,26,2] (by decide)
  have XnW:=zl 9 0 [8,11,13,1,25] (by decide)
  have XnX:=zu 25 0 [24,29,57] (by decide)
  have XnY:=zl 5 0 [4,7,1,13,21] (by decide)
  have XnZ:=zl 38 1 [39,36,34,54,6] (by decide)
  have Xoa:=zu 14 1 [12,30,46] (by decide)
  have Xob:=zu 22 0 [23,20,6] (by decide)
  have Xoc:=zu 44 0 [46,40,60] (by decide)
  have Xod:=zu 18 1 [19,26,2] (by decide)
  have Xoe:=zl 5 0 [4,7,1,13,37] (by decide)
  have Xof:=zl 59 0 [58,57,63,51,27] (by decide)
  have Xog:=zu 12 1 [8,28,44] (by decide)
  have Xoh:=zu 38 1 [39,36,6] (by decide)
  have Xoi:=zu 60 1 [61,52,44] (by decide)
  have Xoj:=zu 13 1 [12,9,29] (by decide)
  have Xok:=zu 39 0 [38,37,47] (by decide)
  have Xol:=zl 42 1 [43,40,46,58,10] (by decide)
  have Xom:=zu 10 0 [14,2,26] (by decide)
  have Xon:=zb 6 4 (by decide)
  have Xoo:=zu 35 0 [43,51,3] (by decide)
  have Xop:=zu 58 1 [59,56,42] (by decide)
  have Xoq:=zu 27 0 [31,19,11] (by decide)
  have Xor:=zu 55 0 [54,51,39] (by decide)
  have Xos:=zl 59 1 [58,57,51,43,27] (by decide)
  have Xot:=zl 12 1 [13,14,8,28,44] (by decide)
  have Xou:=zu 38 1 [36,34,54] (by decide)
  have Xov:=zb 3 2 (by decide)
  have Xow:=zu 13 1 [12,29,45] (by decide)
  have Xox:=zu 26 0 [27,10,58] (by decide)
  have Xoy:=zu 61 1 [60,57,29] (by decide)
  have Xoz:=zu 35 1 [34,33,43] (by decide)
  have XoA:=zu 22 1 [20,6,54] (by decide)
  have XoB:=zu 58 1 [56,62,26] (by decide)
  have XoC:=zu 62 1 [60,54,30] (by decide)
  have XoD:=zu 12 1 [13,14,4] (by decide)
  have XoE:=zb 11 4 (by decide)
  have XoF:=zu 36 1 [37,52,4] (by decide)
  have XoG:=zu 38 1 [36,54,6] (by decide)
  have XoH:=zu 42 1 [43,40,34] (by decide)
  have XoI:=zl 34 1 [35,32,38,42,50] (by decide)
  have XoJ:=zu 22 0 [23,20,54] (by decide)
  have XoK:=zs 11 (by decide)
  have XoL:=zb 9 1 (by decide)
  have XoM:=zu 17 0 [19,25,49] (by decide)
  have XoN:=zb 36 3 (by decide)
  have XoO:=zu 40 1 [41,42,8] (by decide)
  have XoP:=zu 12 1 [13,8,44] (by decide)
  have XoQ:=zu 31 0 [29,23] (by decide)
  have XoR:=zl 18 1 [19,16,26,2,50] (by decide)
  have XoS:=zu 54 1 [52,38,22] (by decide)
  have XoT:=zl 60 0 [61,62,56,52,44] (by decide)
  have XoU:=zu 45 0 [44,47,61] (by decide)
  have XoV:=zb 24 2 (by decide)
  have XoW:=zu 21 1 [20,23,5] (by decide)
  have XoX:=zu 57 1 [56,59,41] (by decide)
  have XoY:=zu 25 1 [29,9,57] (by decide)
  have XoZ:=zu 42 1 [40,34,58] (by decide)
  have Xpa:=zu 14 1 [12,6,46] (by decide)
  have Xpb:=zl 34 1 [32,38,42,50,2] (by decide)
  have Xpc:=zu 22 1 [23,20,18] (by decide)
  have Xpd:=zl 62 0 [63,60,58,54,46] (by decide)
  have Xpe:=zu 11 0 [10,3,43] (by decide)
  have Xpf:=zl 17 0 [16,19,21,25,1] (by decide)
  have Xpg:=zl 36 0 [37,38,32,44,4] (by decide)
  have Xph:=zl 53 0 [52,55,61,37,21] (by decide)
  have Xpi:=zu 12 1 [14,8,44] (by decide)
  have Xpj:=zu 37 0 [36,39,53] (by decide)
  have Xpk:=zb 47 4 (by decide)
  have Xpl:=zu 19 1 [18,17,3] (by decide)
  have Xpm:=zu 44 1 [46,36,60] (by decide)
  have Xpn:=zu 12 1 [4,28,44] (by decide)
  have Xpo:=zu 38 1 [39,34,54] (by decide)
  have Xpp:=zu 60 1 [61,52,28] (by decide)
  have Xpq:=zu 50 1 [48,34,18] (by decide)
  have Xpr:=zu 39 0 [38,47,55] (by decide)
  have Xps:=zl 61 0 [60,63,53,45,29] (by decide)
  have Xpt:=zu 10 0 [14,2,42] (by decide)
  have Xpu:=zb 7 0 (by decide)
  have Xpv:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xpw:=zu 22 1 [20,18,6] (by decide)
  have Xpx:=zu 58 1 [59,56,26] (by decide)
  have Xpy:=zu 27 0 [31,19,59] (by decide)
  have Xpz:=zu 62 1 [60,58,46] (by decide)
  have XpA:=zu 30 1 [31,26,62] (by decide)
  have XpB:=zb 11 1 (by decide)
  have XpC:=zu 37 1 [36,45,5] (by decide)
  have XpD:=zu 55 0 [53,51,39] (by decide)
  have XpE:=zu 38 1 [36,34,6] (by decide)
  have XpF:=zu 57 0 [59,61,49] (by decide)
  have XpG:=zl 25 0 [24,27,29,17,57] (by decide)
  have XpH:=zu 60 1 [62,52,28] (by decide)
  have XpI:=zb 3 3 (by decide)
  have XpJ:=zu 13 1 [5,29,45] (by decide)
  have XpK:=zu 34 1 [35,38,42] (by decide)
  have XpL:=zl 21 1 [20,17,29,5,53] (by decide)
  have XpM:=zu 61 1 [57,45,29] (by decide)
  have XpN:=zu 46 0 [47,38,14] (by decide)
  have XpO:=zb 7 4 (by decide)
  have XpP:=zu 35 1 [34,33,3] (by decide)
  have XpQ:=zb 36 0 (by decide)
  have XpR:=zu 22 1 [18,30,6] (by decide)
  have XpS:=zu 58 1 [56,42,26] (by decide)
  have XpT:=zu 31 0 [30,29] (by decide)
  have XpU:=zl 18 1 [19,16,22,26,2] (by decide)
  have XpV:=zu 36 1 [38,44,52] (by decide)
  have XpW:=zl 55 1 [54,53,51,63,39] (by decide)
  have XpX:=zs 45 (by decide)
  have XpY:=zu 13 0 [9,29,45] (by decide)
  have XpZ:=zb 22 5 (by decide)
  have Xqa:=zl 21 0 [20,23,29,5,53] (by decide)
  have Xqb:=zu 38 1 [34,46,54] (by decide)
  have Xqc:=zu 42 1 [43,34,58] (by decide)
  have Xqd:=zb 5 1 (by decide)
  have Xqe:=zl 34 1 [35,32,38,42,2] (by decide)
  have Xqf:=zb 31 5 (by decide)
  have Xqg:=zu 43 0 [41,47,11] (by decide)
  have Xqh:=zu 30 0 [31,22,62] (by decide)
  have Xqi:=zu 40 1 [41,44,8] (by decide)
  have Xqj:=zu 12 1 [13,4,28] (by decide)
  have Xqk:=zu 47 1 [45,39] (by decide)
  have Xql:=zl 18 1 [16,22,26,2,50] (by decide)
  have Xqm:=zu 54 1 [50,38,22] (by decide)
  have Xqn:=zu 20 1 [22,28,52] (by decide)
  have Xqo:=zu 50 1 [48,54,34] (by decide)
  have Xqp:=zu 42 1 [46,34,58] (by decide)
  have Xqq:=zs 61 (by decide)
  have Xqr:=zu 10 0 [11,2,42] (by decide)
  have Xqs:=zb 6 0 (by decide)
  have Xqt:=zu 22 1 [23,20,6] (by decide)
  have Xqu:=zu 27 0 [26,31,11] (by decide)
  have Xqv:=zl 62 0 [63,60,58,54,30] (by decide)
  have Xqw:=zl 11 0 [9,15,3,27,43] (by decide)
  have Xqx:=zu 23 0 [19,31,7] (by decide)
  have Xqy:=zs 59 (by decide)
  have Xqz:=zu 44 1 [45,36,60] (by decide)
  have XqA:=zu 12 1 [14,4,28] (by decide)
  have XqB:=zb 17 0 (by decide)
  have XqC:=zl 19 0 [18,17,23,27,3] (by decide)
  have XqD:=zu 37 0 [36,45,53] (by decide)
  have XqE:=zu 19 1 [18,23,3] (by decide)
  have XqF:=zu 37 1 [36,39,5] (by decide)
  have XqG:=zu 55 0 [54,53,39] (by decide)
  have XqH:=zu 23 1 [22,31,7] (by decide)
  have XqI:=zl 28 0 [29,24,20,12,60] (by decide)
  have XqJ:=zu 38 1 [39,34,6] (by decide)
  have XqK:=zu 25 0 [29,17,57] (by decide)
  have XqL:=zu 60 1 [61,44,28] (by decide)
  have XqM:=zu 45 0 [47,37,13] (by decide)
  have XqN:=zb 3 0 (by decide)
  have XqO:=zu 30 0 [31,28,22] (by decide)
  have XqP:=zu 46 0 [47,42,62] (by decide)
  have XqQ:=zl 40 0 [41,42,44,32,56] (by decide)
  have XqR:=zu 58 1 [59,62,26] (by decide)
  have XqS:=zb 11 2 (by decide)
  have XqT:=zl 54 0 [55,52,50,62,38] (by decide)
  have XqU:=zl 55 0 [54,53,63,39,23] (by decide)
  have XqV:=zu 41 1 [40,45,57] (by decide)
  have XqW:=zb 21 2 (by decide)
  have XqX:=zb 3 4 (by decide)
  have XqY:=zu 34 1 [35,38,50] (by decide)
  have XqZ:=zu 30 0 [31,26,14] (by decide)
  have Xra:=zu 46 0 [47,62,14] (by decide)
  have Xrb:=zb 7 5 (by decide)
  have Xrc:=zu 35 1 [33,39,3] (by decide)
  have Xrd:=zu 58 1 [62,42,26] (by decide)
  have Xre:=zu 31 0 [30,23] (by decide)
  have Xrf:=zu 36 1 [38,52,4] (by decide)
  have Xrg:=zu 54 1 [52,62,38] (by decide)
  have Xrh:=zl 55 1 [54,53,51,63,23] (by decide)
  have Xri:=zb 24 0 (by decide)
  have Xrj:=zu 38 1 [34,46,6] (by decide)
  have Xrk:=zu 57 0 [61,49,25] (by decide)
  have Xrl:=zu 42 1 [40,46,34] (by decide)
  have Xrm:=zl 34 1 [35,32,38,50,2] (by decide)
  have Xrn:=zl 51 0 [50,55,59,35,19] (by decide)
  have Xro:=zu 30 0 [31,14,62] (by decide)
  have Xrp:=zb 9 4 (by decide)
  have Xrq:=zu 17 0 [21,1,49] (by decide)
  have Xrr:=zu 36 0 [37,38,44] (by decide)
  have Xrs:=zu 23 0 [21,19,31] (by decide)
  have Xrt:=zu 40 1 [42,44,56] (by decide)
  have Xru:=zl 44 0 [45,46,36,60,12] (by decide)
  have Xrv:=zu 12 1 [13,4,44] (by decide)
  have Xrw:=zu 25 0 [24,29,9] (by decide)
  have Xrx:=zu 57 1 [56,61,41] (by decide)
  have Xry:=zu 22 1 [23,18,6] (by decide)
  have Xrz:=zu 28 0 [30,24,60] (by decide)
  have XrA:=zu 12 1 [14,4,44] (by decide)
  have XrB:=zb 47 5 (by decide)
  have XrC:=zu 19 1 [18,27,3] (by decide)
  have XrD:=zu 55 0 [54,53,23] (by decide)
  have XrE:=zu 38 1 [36,34,46] (by decide)
  have XrF:=zl 21 1 [20,23,17,5,53] (by decide)
  have XrG:=zu 39 0 [37,47,55] (by decide)
  have XrH:=zu 57 1 [61,41,25] (by decide)
  have XrI:=zu 61 1 [60,57,45] (by decide)
  have XrJ:=zu 10 0 [2,26,42] (by decide)
  have XrK:=zu 46 0 [47,42,14] (by decide)
  have XrL:=zb 7 2 (by decide)
  have XrM:=zu 35 1 [34,33,39] (by decide)
  have XrN:=zb 35 4 (by decide)
  have XrO:=zu 22 1 [20,30,6] (by decide)
  have XrP:=zl 40 0 [41,42,44,32,8] (by decide)
  have XrQ:=zu 58 1 [59,42,26] (by decide)
  have XrR:=zu 62 1 [60,54,46] (by decide)
  have XrS:=zu 12 1 [13,14,8] (by decide)
  have XrT:=zb 11 3 (by decide)
  have XrU:=zu 36 1 [37,44,4] (by decide)
  have XrV:=zb 41 0 (by decide)
  have XrW:=zl 55 0 [54,51,63,39,23] (by decide)
  have XrX:=zu 38 1 [36,46,6] (by decide)
  have XrY:=zu 34 1 [38,42,50] (by decide)
  have XrZ:=zu 43 0 [42,47,11] (by decide)
  have Xsa:=zu 35 1 [33,43,3] (by decide)
  have Xsb:=zu 22 1 [18,6,54] (by decide)
  have Xsc:=zu 40 1 [41,42,44] (by decide)
  have Xsd:=zl 62 1 [63,60,54,46,30] (by decide)
  have Xse:=zu 12 1 [13,8,28] (by decide)
  have Xsf:=zl 18 1 [19,16,22,2,50] (by decide)
  have Xsg:=zl 33 1 [32,35,37,41,49] (by decide)
  have Xsh:=zu 38 1 [34,54,6] (by decide)
  have Xsi:=zu 57 0 [49,41,25] (by decide)
  have Xsj:=zb 5 3 (by decide)
  have Xsk:=zu 14 1 [12,6,30] (by decide)
  have Xsl:=zl 34 1 [35,32,42,50,2] (by decide)
  have Xsm:=zl 22 0 [23,18,30,6,54] (by decide)
  have Xsn:=zb 10 0 (by decide)
  have Xso:=zu 17 0 [25,1,49] (by decide)
  have Xsp:=zl 36 0 [37,38,32,44,52] (by decide)
  have Xsq:=zl 40 1 [41,42,44,32,56] (by decide)
  have Xsr:=zu 44 1 [45,40,60] (by decide)
  have Xss:=zu 12 1 [14,8,28] (by decide)
  have Xst:=zb 14 3 (by decide)
  have Xsu:=zu 19 0 [17,23,3] (by decide)
  have Xsv:=zu 38 1 [39,36,34] (by decide)
  have Xsw:=zu 60 1 [61,62,52] (by decide)
  have Xsx:=zs 34 (by decide)
  have Xsy:=zu 50 1 [48,58,34] (by decide)
  have Xsz:=zl 61 0 [60,63,57,53,29] (by decide)
  have XsA:=zu 10 0 [8,14,42] (by decide)
  have XsB:=zu 46 0 [47,44,38] (by decide)
  have XsC:=zu 35 0 [39,51,3] (by decide)
  have XsD:=zu 59 0 [57,51,27] (by decide)
  have XsE:=zu 44 1 [46,40,60] (by decide)
  have XsF:=zl 37 0 [36,39,33,45,5] (by decide)
  have XsG:=zb 51 4 (by decide)
  have XsH:=zp true [26,35,62] [] 0 0 (by decide)
  have XsI:=zp false [3,36,40] [] 0 0 (by decide)
  have XsJ:=zp false [51,53,58] [] 0 0 (by decide)
  have XsK:=zb 62 0 (by decide)
  have XsL:=zp false [3,6] [15] 1 0 (by decide)
  have XsM:=zp false [5,53,60] [] 0 0 (by decide)
  have XsN:=zp true [11,19,61] [] 0 0 (by decide)
  have XsO:=zp false [17,36] [15] 1 0 (by decide)
  have XsP:=zp false [9,24,51] [] 0 0 (by decide)
  have XsQ:=zp true [13,21,38] [] 0 0 (by decide)
  have XsR:=zp false [51,54] [15] 1 0 (by decide)
  have XsS:=zp false [20,34,51] [] 0 0 (by decide)
  have XsT:=zp true [19,35,41] [] 0 0 (by decide)
  have XsU:=zp true [28,38,61] [] 0 0 (by decide)
  have XsV:=zp false [5,6,9] [] 0 0 (by decide)
  have XsW:=zp true [7,21,42] [] 0 0 (by decide)
  have XsX:=zp false [5,9] [15] 1 0 (by decide)
  have XsY:=zp false [6,17,53] [] 0 0 (by decide)
  have XsZ:=zp true [11,22,62] [] 0 0 (by decide)
  have Xta:=zp false [20,60] [63] 0 1 (by decide)
  have Xtb:=zp false [9,51,53] [] 0 0 (by decide)
  have Xtc:=zp true [14,19,35] [] 0 0 (by decide)
  have Xtd:=zp false [58,60] [63] 0 1 (by decide)
  have Xte:=zp false [24,36,51] [] 0 0 (by decide)
  have Xtf:=zp true [21,22,38] [] 0 0 (by decide)
  have Xtg:=zp true [35,42,55] [] 0 0 (by decide)
  have Xth:=zp false [5,17,20] [] 0 0 (by decide)
  have Xti:=zp true [11,13,37] [] 0 0 (by decide)
  have Xtj:=zp false [6,20] [15] 1 0 (by decide)
  have Xtk:=zp false [6,34,60] [] 0 0 (by decide)
  have Xtl:=zp true [11,28,42] [] 0 0 (by decide)
  have Xtm:=zp false [34,40] [15] 1 0 (by decide)
  have Xtn:=zp false [17,24,53] [] 0 0 (by decide)
  have Xto:=zp true [14,38,42] [] 0 0 (by decide)
  have Xtp:=zp false [3,6,51] [] 0 0 (by decide)
  have Xtq:=zp false [34,40,60] [] 0 0 (by decide)
  have Xtr:=zp true [22,26,42] [] 0 0 (by decide)
  have Xts:=zp true [38,59,62] [] 0 0 (by decide)
  have Xtt:=zp false [5,34,40] [] 0 0 (by decide)
  have Xtu:=zp true [11,14,59] [] 0 0 (by decide)
  have Xtv:=zp false [6,57] [63] 0 1 (by decide)
  have Xtw:=zp false [6,53,58] [] 0 0 (by decide)
  have Xtx:=zp true [11,38,61] [] 0 0 (by decide)
  have Xty:=zp false [36,53] [63] 0 1 (by decide)
  have Xtz:=zp false [17,40,60] [] 0 0 (by decide)
  have XtA:=zp false [3,17,51] [] 0 0 (by decide)
  have XtB:=zp false [36,53,54] [] 0 0 (by decide)
  have XtC:=zp true [22,42,59] [] 0 0 (by decide)
  have XtD:=zp true [26,42,55] [] 0 0 (by decide)
  have XtE:=zp false [3,40,51] [] 0 0 (by decide)
  have XtF:=zp false [51,57,60] [] 0 0 (by decide)
  have XtG:=zp true [7,11,37] [] 0 0 (by decide)
  have XtH:=zp false [3,24] [15] 1 0 (by decide)
  have XtI:=zp false [5,57,60] [] 0 0 (by decide)
  have XtJ:=zp true [11,21,37] [] 0 0 (by decide)
  have XtK:=zp false [20,24] [63] 0 1 (by decide)
  have XtL:=zp false [9,34,53] [] 0 0 (by decide)
  have XtM:=zp true [13,26,62] [] 0 0 (by decide)
  have XtN:=zp false [51,58] [63] 0 1 (by decide)
  have XtO:=zp false [20,40,51] [] 0 0 (by decide)
  have XtP:=zp true [19,35,61] [] 0 0 (by decide)
  have XtQ:=zp true [28,42,59] [] 0 0 (by decide)
  have XtR:=zp false [5,6,36] [] 0 0 (by decide)
  have XtS:=zp true [7,26,62] [] 0 0 (by decide)
  have XtT:=zp false [5,20] [15] 1 0 (by decide)
  have XtU:=zp false [6,20,51] [] 0 0 (by decide)
  have XtV:=zp true [11,25,42] [] 0 0 (by decide)
  have XtW:=zp false [24,40] [15] 1 0 (by decide)
  have XtX:=zp true [14,19,44] [] 0 0 (by decide)
  have XtY:=zp false [3,5,40] [] 0 0 (by decide)
  have XtZ:=zp false [24,40,54] [] 0 0 (by decide)
  have Xua:=zp true [21,28,35] [] 0 0 (by decide)
  have Xub:=zp true [35,61,62] [] 0 0 (by decide)
  have Xuc:=zp false [5,17,51] [] 0 0 (by decide)
  have Xud:=zp true [11,14,21] [] 0 0 (by decide)
  have Xue:=zp false [6,34] [63] 0 1 (by decide)
  have Xuf:=zp true [11,35,42] [] 0 0 (by decide)
  have Xug:=zp false [34,53] [63] 0 1 (by decide)
  have Xuh:=zp false [17,34,51] [] 0 0 (by decide)
  have Xui:=zp true [19,22,26] [] 0 0 (by decide)
  have Xuj:=zp false [3,9,17] [] 0 0 (by decide)
  have Xuk:=zp false [34,51,58] [] 0 0 (by decide)
  have Xul:=zp true [22,28,55] [] 0 0 (by decide)
  have Xum:=zp true [42,55,59] [] 0 0 (by decide)
  have Xun:=zp true [11,19,22] [] 0 0 (by decide)
  have Xuo:=zp false [9,17] [15] 1 0 (by decide)
  have Xup:=zp false [9,17,40] [] 0 0 (by decide)
  have Xuq:=zp true [11,42,59] [] 0 0 (by decide)
  have Xur:=zp false [36,58] [63] 0 1 (by decide)
  have Xus:=zp false [17,51,58] [] 0 0 (by decide)
  have Xut:=zp true [19,26,42] [] 0 0 (by decide)
  have Xuu:=zp false [3,20,51] [] 0 0 (by decide)
  have Xuv:=zp false [40,51,53] [] 0 0 (by decide)
  have Xuw:=zb 59 1 (by decide)
  have Xux:=zp true [22,55,62] [] 0 0 (by decide)
  have Xuy:=zp true [28,35,41] [] 0 0 (by decide)
  have Xuz:=zp false [3,51,57] [] 0 0 (by decide)
  have XuA:=zp false [53,57,58] [] 0 0 (by decide)
  have XuB:=zp true [7,13,38] [] 0 0 (by decide)
  have XuC:=zp false [3,40] [15] 1 0 (by decide)
  have XuD:=zp false [6,9,36] [] 0 0 (by decide)
  have XuE:=zp true [11,22,28] [] 0 0 (by decide)
  have XuF:=zp false [20,40] [63] 0 1 (by decide)
  have XuG:=zp false [9,36,40] [] 0 0 (by decide)
  have XuH:=zp true [13,37,38] [] 0 0 (by decide)
  have XuI:=zp false [53,58] [15] 1 0 (by decide)
  have XuJ:=zp false [20,53,57] [] 0 0 (by decide)
  have XuK:=zp true [19,38,59] [] 0 0 (by decide)
  have XuL:=zp false [5,9,17] [] 0 0 (by decide)
  have XuM:=zp true [7,38,42] [] 0 0 (by decide)
  have XuN:=zp false [5,40] [63] 0 1 (by decide)
  have XuO:=zp false [6,24,40] [] 0 0 (by decide)
  have XuP:=zp true [11,26,41] [] 0 0 (by decide)
  have XuQ:=zp false [24,53] [63] 0 1 (by decide)
  have XuR:=zp false [17,20,40] [] 0 0 (by decide)
  have XuS:=zp true [14,21,44] [] 0 0 (by decide)
  have XuT:=zp false [3,5,58] [] 0 0 (by decide)
  have XuU:=zp false [24,51,57] [] 0 0 (by decide)
  have XuV:=zp true [21,35,59] [] 0 0 (by decide)
  have XuW:=zp true [38,42,44] [] 0 0 (by decide)
  have XuX:=zp false [5,17,60] [] 0 0 (by decide)
  have XuY:=zp true [11,14,28] [] 0 0 (by decide)
  have XuZ:=zp false [6,40] [63] 0 1 (by decide)
  have Xva:=zp false [6,40,58] [] 0 0 (by decide)
  have Xvb:=zp true [11,35,61] [] 0 0 (by decide)
  have Xvc:=zp false [34,58] [15] 1 0 (by decide)
  have Xvd:=zp false [17,36,53] [] 0 0 (by decide)
  have Xve:=zp false [3,9,51] [] 0 0 (by decide)
  have Xvf:=zp false [34,53,58] [] 0 0 (by decide)
  have Xvg:=zp true [22,35,38] [] 0 0 (by decide)
  have Xvh:=zp true [44,55,62] [] 0 0 (by decide)
  have Xvi:=zp false [5,36,57] [] 0 0 (by decide)
  have Xvj:=zp true [11,19,35] [] 0 0 (by decide)
  have Xvk:=zp false [9,24] [15] 1 0 (by decide)
  have Xvl:=zp false [9,17,60] [] 0 0 (by decide)
  have Xvm:=zp true [11,61,62] [] 0 0 (by decide)
  have Xvn:=zp false [40,53] [63] 0 1 (by decide)
  have Xvo:=zp false [17,53,58] [] 0 0 (by decide)
  have Xvp:=zp true [19,28,35] [] 0 0 (by decide)
  have Xvq:=zp false [3,24,51] [] 0 0 (by decide)
  have Xvr:=zp false [40,51,60] [] 0 0 (by decide)
  have Xvs:=zp true [25,35,41] [] 0 0 (by decide)
  have Xvt:=zp true [28,37,55] [] 0 0 (by decide)
  have Xvu:=zp false [3,53,58] [] 0 0 (by decide)
  have Xvv:=zp true [7,14,37] [] 0 0 (by decide)
  have Xvw:=zp false [3,54] [15] 1 0 (by decide)
  have Xvx:=zp false [6,17,24] [] 0 0 (by decide)
  have Xvy:=zp true [11,22,41] [] 0 0 (by decide)
  have Xvz:=zp false [20,54] [63] 0 1 (by decide)
  have XvA:=zp false [9,36,60] [] 0 0 (by decide)
  have XvB:=zp true [14,19,22] [] 0 0 (by decide)
  have XvC:=zp false [54,58] [63] 0 1 (by decide)
  have XvD:=zp false [24,34,53] [] 0 0 (by decide)
  have XvE:=zp true [19,42,59] [] 0 0 (by decide)
  have XvF:=zp true [35,37,62] [] 0 0 (by decide)
  have XvG:=zp false [5,9,51] [] 0 0 (by decide)
  have XvH:=zp true [11,13,19] [] 0 0 (by decide)
  have XvI:=zp false [5,57] [15] 1 0 (by decide)
  have XvJ:=zp false [6,24,57] [] 0 0 (by decide)
  have XvK:=zp true [11,26,61] [] 0 0 (by decide)
  have XvL:=zp false [24,58] [63] 0 1 (by decide)
  have XvM:=zp true [14,25,42] [] 0 0 (by decide)
  have XvN:=zp false [3,6,24] [] 0 0 (by decide)
  have XvO:=zp false [34,36,51] [] 0 0 (by decide)
  have XvP:=zp true [21,38,62] [] 0 0 (by decide)
  have XvQ:=zp true [38,42,62] [] 0 0 (by decide)
  have XvR:=zp false [5,20,53] [] 0 0 (by decide)
  have XvS:=zp true [11,14,41] [] 0 0 (by decide)
  have XvT:=zp false [6,53] [63] 0 1 (by decide)
  have XvU:=zp false [6,51,58] [] 0 0 (by decide)
  have XvV:=zp true [11,38,42] [] 0 0 (by decide)
  have XvW:=zp false [36,40] [15] 1 0 (by decide)
  have XvX:=zp false [17,40,51] [] 0 0 (by decide)
  have XvY:=zp true [19,25,38] [] 0 0 (by decide)
  have XvZ:=zp false [3,9,60] [] 0 0 (by decide)
  have Xwa:=zp false [36,51,53] [] 0 0 (by decide)
  have Xwb:=zb 54 4 (by decide)
  have Xwc:=zp true [22,35,61] [] 0 0 (by decide)
  have Xwd:=zp true [59,61,62] [] 0 0 (by decide)
  have Xwe:=zp false [5,51,53] [] 0 0 (by decide)
  have Xwf:=zp true [11,19,42] [] 0 0 (by decide)
  have Xwg:=zp false [9,40] [15] 1 0 (by decide)
  have Xwh:=zp false [9,20,53] [] 0 0 (by decide)
  have Xwi:=zp true [13,14,38] [] 0 0 (by decide)
  have Xwj:=zp false [40,58] [15] 1 0 (by decide)
  have Xwk:=zp false [17,58,60] [] 0 0 (by decide)
  have Xwl:=zp true [19,28,44] [] 0 0 (by decide)
  have Xwm:=zp false [3,34,53] [] 0 0 (by decide)
  have Xwn:=zp false [40,54,58] [] 0 0 (by decide)
  have Xwo:=zb 60 5 (by decide)
  have Xwp:=zp true [26,28,42] [] 0 0 (by decide)
  have Xwq:=zp true [26,37,62] [] 0 0 (by decide)
  have Xwr:=zp false [3,36,51] [] 0 0 (by decide)
  have Xws:=zp false [51,53,60] [] 0 0 (by decide)
  have Xwt:=zp false [3,9] [15] 1 0 (by decide)
  have Xwu:=zp false [5,54,57] [] 0 0 (by decide)
  have Xwv:=zp true [11,19,62] [] 0 0 (by decide)
  have Xww:=zp false [17,51] [63] 0 1 (by decide)
  have Xwx:=zp false [9,24,53] [] 0 0 (by decide)
  have Xwy:=zp true [13,21,42] [] 0 0 (by decide)
  have Xwz:=zp false [51,54] [63] 0 1 (by decide)
  have XwA:=zp false [20,34,53] [] 0 0 (by decide)
  have XwB:=zp true [19,35,42] [] 0 0 (by decide)
  have XwC:=zp true [28,38,62] [] 0 0 (by decide)
  have XwD:=zp false [5,6,20] [] 0 0 (by decide)
  have XwE:=zp true [7,22,35] [] 0 0 (by decide)
  have XwF:=zp false [5,9] [63] 0 1 (by decide)
  have XwG:=zp false [6,17,58] [] 0 0 (by decide)
  have XwH:=zp true [11,25,26] [] 0 0 (by decide)
  have XwI:=zp false [24,34] [15] 1 0 (by decide)
  have XwJ:=zp false [9,51,57] [] 0 0 (by decide)
  have XwK:=zp true [14,19,38] [] 0 0 (by decide)
  have XwL:=zp false [3,5,6] [] 0 0 (by decide)
  have XwM:=zp false [24,36,53] [] 0 0 (by decide)
  have XwN:=zp true [21,22,55] [] 0 0 (by decide)
  have XwO:=zp true [35,42,59] [] 0 0 (by decide)
  have XwP:=zp false [5,17,24] [] 0 0 (by decide)
  have XwQ:=zp true [11,13,38] [] 0 0 (by decide)
  have XwR:=zp false [6,24] [15] 1 0 (by decide)
  have XwS:=zp false [6,36,40] [] 0 0 (by decide)
  have XwT:=zp false [34,40] [63] 0 1 (by decide)
  have XwU:=zp false [17,24,57] [] 0 0 (by decide)
  have XwV:=zp true [14,42,44] [] 0 0 (by decide)
  have XwW:=zp false [3,6,53] [] 0 0 (by decide)
  have XwX:=zp false [34,51,53] [] 0 0 (by decide)
  have XwY:=zp true [22,26,59] [] 0 0 (by decide)
  have XwZ:=zp true [41,55,62] [] 0 0 (by decide)
  have Xxa:=zp false [5,34,53] [] 0 0 (by decide)
  have Xxb:=zp true [11,14,61] [] 0 0 (by decide)
  have Xxc:=zp false [6,58] [15] 1 0 (by decide)
  have Xxd:=zp false [6,53,60] [] 0 0 (by decide)
  have Xxe:=zp true [11,38,62] [] 0 0 (by decide)
  have Xxf:=zp false [36,54] [15] 1 0 (by decide)
  have Xxg:=zp false [17,51,53] [] 0 0 (by decide)
  have Xxh:=zp true [19,26,35] [] 0 0 (by decide)
  have Xxi:=zp false [3,17,53] [] 0 0 (by decide)
  have Xxj:=zp false [36,53,57] [] 0 0 (by decide)
  have Xxk:=zp true [22,42,62] [] 0 0 (by decide)
  have Xxl:=zp true [26,55,62] [] 0 0 (by decide)
  have Xxm:=zp false [3,40,53] [] 0 0 (by decide)
  have Xxn:=zp false [53,54,57] [] 0 0 (by decide)
  have Xxo:=zp true [7,11,38] [] 0 0 (by decide)
  have Xxp:=zp false [6,9,17] [] 0 0 (by decide)
  have Xxq:=zp true [11,21,38] [] 0 0 (by decide)
  have Xxr:=zp false [20,34] [15] 1 0 (by decide)
  have Xxs:=zp true [13,28,35] [] 0 0 (by decide)
  have Xxt:=zp false [51,60] [63] 0 1 (by decide)
  have Xxu:=zp false [20,40,53] [] 0 0 (by decide)
  have Xxv:=zp true [19,38,41] [] 0 0 (by decide)
  have Xxw:=zp true [28,42,61] [] 0 0 (by decide)
  have Xxx:=zp false [5,6,40] [] 0 0 (by decide)
  have Xxy:=zp true [7,35,38] [] 0 0 (by decide)
  have Xxz:=zp false [5,34] [15] 1 0 (by decide)
  have XxA:=zp false [6,20,53] [] 0 0 (by decide)
  have XxB:=zp true [11,26,35] [] 0 0 (by decide)
  have XxC:=zp false [24,40] [63] 0 1 (by decide)
  have XxD:=zp false [9,58,60] [] 0 0 (by decide)
  have XxE:=zp true [14,19,59] [] 0 0 (by decide)
  have XxF:=zp false [3,5,51] [] 0 0 (by decide)
  have XxG:=zp false [24,40,57] [] 0 0 (by decide)
  have XxH:=zp true [21,28,55] [] 0 0 (by decide)
  have XxI:=zp true [37,55,62] [] 0 0 (by decide)
  have XxJ:=zp false [5,17,53] [] 0 0 (by decide)
  have XxK:=zp true [11,14,22] [] 0 0 (by decide)
  have XxL:=zp false [6,36] [15] 1 0 (by decide)
  have XxM:=zp false [6,40,51] [] 0 0 (by decide)
  have XxN:=zp true [11,35,44] [] 0 0 (by decide)
  have XxO:=zp false [34,54] [15] 1 0 (by decide)
  have XxP:=zp false [17,34,53] [] 0 0 (by decide)
  have XxQ:=zp true [19,22,35] [] 0 0 (by decide)
  have XxR:=zp false [3,9,20] [] 0 0 (by decide)
  have XxS:=zp false [34,51,60] [] 0 0 (by decide)
  have XxT:=zp true [42,55,62] [] 0 0 (by decide)
  have XxU:=zp false [5,34,60] [] 0 0 (by decide)
  have XxV:=zp true [11,19,25] [] 0 0 (by decide)
  have XxW:=zp false [9,17] [63] 0 1 (by decide)
  have XxX:=zp false [9,17,51] [] 0 0 (by decide)
  have XxY:=zp true [11,42,62] [] 0 0 (by decide)
  have XxZ:=zp false [36,60] [63] 0 1 (by decide)
  have Xya:=zp false [17,51,60] [] 0 0 (by decide)
  have Xyb:=zp true [19,26,44] [] 0 0 (by decide)
  have Xyc:=zp false [3,20,53] [] 0 0 (by decide)
  have Xyd:=zp false [40,51,54] [] 0 0 (by decide)
  have Xye:=zb 59 2 (by decide)
  have Xyf:=zp true [22,59,62] [] 0 0 (by decide)
  have Xyg:=zp true [28,35,42] [] 0 0 (by decide)
  have Xyh:=zp false [3,51,58] [] 0 0 (by decide)
  have Xyi:=zp false [53,57,60] [] 0 0 (by decide)
  have Xyj:=zp true [7,13,42] [] 0 0 (by decide)
  have Xyk:=zp true [11,22,35] [] 0 0 (by decide)
  have Xyl:=zp false [20,51] [15] 1 0 (by decide)
  have Xym:=zp false [9,36,51] [] 0 0 (by decide)
  have Xyn:=zp true [13,42,44] [] 0 0 (by decide)
  have Xyo:=zp false [53,58] [63] 0 1 (by decide)
  have Xyp:=zp false [20,53,58] [] 0 0 (by decide)
  have Xyq:=zp true [19,41,42] [] 0 0 (by decide)
  have Xyr:=zp true [28,55,61] [] 0 0 (by decide)
  have Xys:=zp false [5,9,20] [] 0 0 (by decide)
  have Xyt:=zp true [7,55,62] [] 0 0 (by decide)
  have Xyu:=zp false [5,51] [15] 1 0 (by decide)
  have Xyv:=zp false [6,24,51] [] 0 0 (by decide)
  have Xyw:=zp true [11,26,42] [] 0 0 (by decide)
  have Xyx:=zp false [24,54] [63] 0 1 (by decide)
  have Xyy:=zp false [17,20,51] [] 0 0 (by decide)
  have Xyz:=zp true [14,22,35] [] 0 0 (by decide)
  have XyA:=zp false [3,5,60] [] 0 0 (by decide)
  have XyB:=zp false [24,51,58] [] 0 0 (by decide)
  have XyC:=zp true [21,37,38] [] 0 0 (by decide)
  have XyD:=zp true [38,42,55] [] 0 0 (by decide)
  have XyE:=zp false [5,20,36] [] 0 0 (by decide)
  have XyF:=zp true [11,14,35] [] 0 0 (by decide)
  have XyG:=zp false [6,51] [15] 1 0 (by decide)
  have XyH:=zp false [6,51,53] [] 0 0 (by decide)
  have XyI:=zp true [11,35,62] [] 0 0 (by decide)
  have XyJ:=zp false [34,58] [63] 0 1 (by decide)
  have XyK:=zp false [17,36,57] [] 0 0 (by decide)
  have XyL:=zp true [19,22,59] [] 0 0 (by decide)
  have XyM:=zp false [3,9,53] [] 0 0 (by decide)
  have XyN:=zp false [34,53,60] [] 0 0 (by decide)
  have XyO:=zp true [22,35,41] [] 0 0 (by decide)
  have XyP:=zp true [55,59,61] [] 0 0 (by decide)
  have XyQ:=zp false [5,40,53] [] 0 0 (by decide)
  have XyR:=zp true [11,19,37] [] 0 0 (by decide)
  have XyS:=zp false [9,34] [15] 1 0 (by decide)
  have XyT:=zp false [9,20,24] [] 0 0 (by decide)
  have XyU:=zp true [13,14,19] [] 0 0 (by decide)
  have XyV:=zp false [40,54] [63] 0 1 (by decide)
  have XyW:=zp false [17,53,60] [] 0 0 (by decide)
  have XyX:=zp true [19,28,38] [] 0 0 (by decide)
  have XyY:=zp false [3,24,53] [] 0 0 (by decide)
  have XyZ:=zp false [40,53,54] [] 0 0 (by decide)
  have Xza:=zb 60 2 (by decide)
  have Xzb:=zp true [25,35,42] [] 0 0 (by decide)
  have Xzc:=zp true [28,37,61] [] 0 0 (by decide)
  have Xzd:=zp false [3,53,60] [] 0 0 (by decide)
  have Xze:=zp true [7,14,38] [] 0 0 (by decide)
  have Xzf:=zp false [3,57] [63] 0 1 (by decide)
  have Xzg:=zp false [6,17,36] [] 0 0 (by decide)
  have Xzh:=zp true [11,22,42] [] 0 0 (by decide)
  have Xzi:=zp false [20,57] [63] 0 1 (by decide)
  have Xzj:=zp false [9,40,51] [] 0 0 (by decide)
  have Xzk:=zp true [14,19,25] [] 0 0 (by decide)
  have Xzl:=zp false [54,60] [63] 0 1 (by decide)
  have Xzm:=zp false [24,34,58] [] 0 0 (by decide)
  have Xzn:=zp true [19,42,62] [] 0 0 (by decide)
  have Xzo:=zp true [35,38,55] [] 0 0 (by decide)
  have Xzp:=zp false [5,9,54] [] 0 0 (by decide)
  have Xzq:=zp true [11,13,21] [] 0 0 (by decide)
  have Xzr:=zp false [5,57] [63] 0 1 (by decide)
  have Xzs:=zp false [6,34,40] [] 0 0 (by decide)
  have Xzt:=zp true [11,26,62] [] 0 0 (by decide)
  have Xzu:=zp false [24,60] [63] 0 1 (by decide)
  have Xzv:=zp false [17,24,36] [] 0 0 (by decide)
  have Xzw:=zp true [14,26,42] [] 0 0 (by decide)
  have Xzx:=zp false [3,6,34] [] 0 0 (by decide)
  have Xzy:=zp false [34,36,53] [] 0 0 (by decide)
  have Xzz:=zp true [21,55,62] [] 0 0 (by decide)
  have XzA:=zp true [38,55,59] [] 0 0 (by decide)
  have XzB:=zp false [5,20,57] [] 0 0 (by decide)
  have XzC:=zp true [11,14,42] [] 0 0 (by decide)
  have XzD:=zp false [6,54] [15] 1 0 (by decide)
  have XzE:=zp false [6,51,60] [] 0 0 (by decide)
  have XzF:=zp true [11,38,44] [] 0 0 (by decide)
  have XzG:=zp false [36,51] [15] 1 0 (by decide)
  have XzH:=zp false [17,40,53] [] 0 0 (by decide)
  have XzI:=zp true [19,25,41] [] 0 0 (by decide)
  have XzJ:=zp false [3,17,24] [] 0 0 (by decide)
  have XzK:=zp false [36,51,54] [] 0 0 (by decide)
  have XzL:=zb 54 5 (by decide)
  have XzM:=zp true [22,38,42] [] 0 0 (by decide)
  have XzN:=zp false [5] [15,63] 1 0 (by decide)
  have XzO:=zp false [5,51,57] [] 0 0 (by decide)
  have XzP:=zp true [11,19,44] [] 0 0 (by decide)
  have XzQ:=zp false [9,51] [63] 0 1 (by decide)
  have XzR:=zp true [13,19,35] [] 0 0 (by decide)
  have XzS:=zp false [40,58] [63] 0 1 (by decide)
  have XzT:=zp false [20,24,40] [] 0 0 (by decide)
  have XzU:=zp true [19,28,62] [] 0 0 (by decide)
  have XzV:=zp false [3,34,54] [] 0 0 (by decide)
  have XzW:=zp false [40,54,60] [] 0 0 (by decide)
  have XzX:=zb 61 0 (by decide)
  have XzY:=zp true [26,35,41] [] 0 0 (by decide)
  have XzZ:=zp true [26,38,42] [] 0 0 (by decide)
  have XAa:=zp false [3,36,53] [] 0 0 (by decide)
  have XAb:=zp false [51,54,57] [] 0 0 (by decide)
  have XAc:=zp true [7,11,13] [] 0 0 (by decide)
  have XAd:=zp false [3,17] [15] 1 0 (by decide)
  have XAe:=zp false [5,54,58] [] 0 0 (by decide)
  have XAf:=zp true [11,21,22] [] 0 0 (by decide)
  have XAg:=zp true [13,22,35] [] 0 0 (by decide)
  have XAh:=zp false [51,57] [63] 0 1 (by decide)
  have XAi:=zp false [20,36,51] [] 0 0 (by decide)
  have XAj:=zp true [19,35,44] [] 0 0 (by decide)
  have XAk:=zp true [28,42,44] [] 0 0 (by decide)
  have XAl:=zp false [5,6,24] [] 0 0 (by decide)
  have XAm:=zp true [7,22,42] [] 0 0 (by decide)
  have XAn:=zp false [6,17,60] [] 0 0 (by decide)
  have XAo:=zp true [11,25,35] [] 0 0 (by decide)
  have XAp:=zp false [24,34] [63] 0 1 (by decide)
  have XAq:=zp false [9,53,57] [] 0 0 (by decide)
  have XAr:=zp true [14,19,41] [] 0 0 (by decide)
  have XAs:=zp false [3,5,20] [] 0 0 (by decide)
  have XAt:=zp false [24,40,51] [] 0 0 (by decide)
  have XAu:=zp true [21,22,62] [] 0 0 (by decide)
  have XAv:=zp true [35,55,62] [] 0 0 (by decide)
  have XAw:=zp false [5,17,36] [] 0 0 (by decide)
  have XAx:=zp true [11,13,44] [] 0 0 (by decide)
  have XAy:=zp false [6,24] [63] 0 1 (by decide)
  have XAz:=zp false [6,36,51] [] 0 0 (by decide)
  have XAA:=zp true [11,35,38] [] 0 0 (by decide)
  have XAB:=zp false [34,51] [63] 0 1 (by decide)
  have XAC:=zp false [17,24,58] [] 0 0 (by decide)
  have XAD:=zp true [19,21,35] [] 0 0 (by decide)
  have XAE:=zp false [3,6,54] [] 0 0 (by decide)
  have XAF:=zp false [34,51,54] [] 0 0 (by decide)
  have XAG:=zp true [22,28,38] [] 0 0 (by decide)
  have XAH:=zp true [42,44,61] [] 0 0 (by decide)
  have XAI:=zp false [5,34,54] [] 0 0 (by decide)
  have XAJ:=zp true [11,14,62] [] 0 0 (by decide)
  have XAK:=zp false [6,58] [63] 0 1 (by decide)
  have XAL:=zp false [9,17,24] [] 0 0 (by decide)
  have XAM:=zp true [11,41,42] [] 0 0 (by decide)
  have XAN:=zp false [36,54] [63] 0 1 (by decide)
  have XAO:=zp false [17,51,54] [] 0 0 (by decide)
  have XAP:=zp true [19,26,38] [] 0 0 (by decide)
  have XAQ:=zp false [3,17,58] [] 0 0 (by decide)
  have XAR:=zb 58 3 (by decide)
  have XAS:=zp true [22,55,59] [] 0 0 (by decide)
  have XAT:=zp true [26,59,62] [] 0 0 (by decide)
  have XAU:=zp false [3,40,54] [] 0 0 (by decide)
  have XAV:=zp false [53,54,58] [] 0 0 (by decide)
  have XAW:=zp true [7,11,42] [] 0 0 (by decide)
  have XAX:=zp false [3,36] [15] 1 0 (by decide)
  have XAY:=zp false [6,9,24] [] 0 0 (by decide)
  have XAZ:=zp true [11,22,25] [] 0 0 (by decide)
  have XBa:=zp false [20,34] [63] 0 1 (by decide)
  have XBb:=zp false [9,34,58] [] 0 0 (by decide)
  have XBc:=zp true [13,35,59] [] 0 0 (by decide)
  have XBd:=zp false [53,54] [63] 0 1 (by decide)
  have XBe:=zp false [20,51,53] [] 0 0 (by decide)
  have XBf:=zp true [19,38,42] [] 0 0 (by decide)
  have XBg:=zp true [28,42,62] [] 0 0 (by decide)
  have XBh:=zp false [5,6,51] [] 0 0 (by decide)
  have XBi:=zp true [7,37,38] [] 0 0 (by decide)
  have XBj:=zp false [5,36] [15] 1 0 (by decide)
  have XBk:=zp true [11,26,37] [] 0 0 (by decide)
  have XBl:=zp false [24,51] [15] 1 0 (by decide)
  have XBm:=zp false [17,20,24] [] 0 0 (by decide)
  have XBn:=zp true [14,21,37] [] 0 0 (by decide)
  have XBo:=zp false [3,5,53] [] 0 0 (by decide)
  have XBp:=zp false [24,40,58] [] 0 0 (by decide)
  have XBq:=zp true [21,35,41] [] 0 0 (by decide)
  have XBr:=zp true [37,59,62] [] 0 0 (by decide)
  have XBs:=zp false [5,17,57] [] 0 0 (by decide)
  have XBt:=zp true [11,14,25] [] 0 0 (by decide)
  have XBu:=zp false [6,36] [63] 0 1 (by decide)
  have XBv:=zp false [6,40,53] [] 0 0 (by decide)
  have XBw:=zp true [11,35,55] [] 0 0 (by decide)
  have XBx:=zp false [34,54] [63] 0 1 (by decide)
  have XBy:=zp false [17,36,40] [] 0 0 (by decide)
  have XBz:=zp true [19,22,38] [] 0 0 (by decide)
  have XBA:=zp false [3,9,24] [] 0 0 (by decide)
  have XBB:=zp false [34,53,54] [] 0 0 (by decide)
  have XBC:=zp true [22,28,61] [] 0 0 (by decide)
  have XBD:=zp true [42,59,62] [] 0 0 (by decide)
  have XBE:=zp false [5,36,51] [] 0 0 (by decide)
  have XBF:=zp true [11,19,26] [] 0 0 (by decide)
  have XBG:=zp false [9,20] [15] 1 0 (by decide)
  have XBH:=zp false [9,17,53] [] 0 0 (by decide)
  have XBI:=zp true [11,55,62] [] 0 0 (by decide)
  have XBJ:=zp false [40,51] [15] 1 0 (by decide)
  have XBK:=zp false [17,53,54] [] 0 0 (by decide)
  have XBL:=zp true [19,26,59] [] 0 0 (by decide)
  have XBM:=zp false [40,51,57] [] 0 0 (by decide)
  have XBN:=zb 59 3 (by decide)
  have XBO:=zp true [25,26,42] [] 0 0 (by decide)
  have XBP:=zp true [28,35,44] [] 0 0 (by decide)
  have XBQ:=zp false [3,51,60] [] 0 0 (by decide)
  have XBR:=zp false [53,58,60] [] 0 0 (by decide)
  have XBS:=zp true [7,14,21] [] 0 0 (by decide)
  have XBT:=zp false [3,40] [63] 0 1 (by decide)
  have XBU:=zp false [6,9,51] [] 0 0 (by decide)
  have XBV:=zp true [11,22,37] [] 0 0 (by decide)
  have XBW:=zp false [20,51] [63] 0 1 (by decide)
  have XBX:=zp false [9,36,54] [] 0 0 (by decide)
  have XBY:=zp true [13,55,62] [] 0 0 (by decide)
  have XBZ:=zp false [53,60] [63] 0 1 (by decide)
  have XCa:=zp false [24,34,40] [] 0 0 (by decide)
  have XCb:=zp true [19,42,44] [] 0 0 (by decide)
  have XCc:=zp true [28,59,61] [] 0 0 (by decide)
  have XCd:=zp false [5,9,24] [] 0 0 (by decide)
  have XCe:=zp true [7,61,62] [] 0 0 (by decide)
  have XCf:=zp false [5,53] [15] 1 0 (by decide)
  have XCg:=zp false [6,24,53] [] 0 0 (by decide)
  have XCh:=zp true [11,26,44] [] 0 0 (by decide)
  have XCi:=zp false [24,57] [63] 0 1 (by decide)
  have XCj:=zp false [17,20,53] [] 0 0 (by decide)
  have XCk:=zp true [14,22,42] [] 0 0 (by decide)
  have XCl:=zp false [3,6,9] [] 0 0 (by decide)
  have XCm:=zp false [24,53,57] [] 0 0 (by decide)
  have XCn:=zp true [21,38,42] [] 0 0 (by decide)
  have XCo:=zp true [38,42,59] [] 0 0 (by decide)
  have XCp:=zp false [5,20,40] [] 0 0 (by decide)
  have XCq:=zp true [11,14,37] [] 0 0 (by decide)
  have XCr:=zp false [6,51] [63] 0 1 (by decide)
  have XCs:=zp false [6,51,54] [] 0 0 (by decide)
  have XCt:=zp true [11,37,38] [] 0 0 (by decide)
  have XCu:=zp false [34,60] [15] 1 0 (by decide)
  have XCv:=zp false [17,36,58] [] 0 0 (by decide)
  have XCw:=zp true [19,25,26] [] 0 0 (by decide)
  have XCx:=zp false [3,9,54] [] 0 0 (by decide)
  have XCy:=zp false [36,40,51] [] 0 0 (by decide)
  have XCz:=zb 54 1 (by decide)
  have XCA:=zp true [55,59,62] [] 0 0 (by decide)
  have XCB:=zp false [5,40,54] [] 0 0 (by decide)
  have XCC:=zp true [11,19,38] [] 0 0 (by decide)
  have XCD:=zp false [9,36] [15] 1 0 (by decide)
  have XCE:=zp false [9,20,40] [] 0 0 (by decide)
  have XCF:=zp true [13,14,21] [] 0 0 (by decide)
  have XCG:=zp false [40,57] [15] 1 0 (by decide)
  have XCH:=zp false [17,57,58] [] 0 0 (by decide)
  have XCI:=zp true [19,28,41] [] 0 0 (by decide)
  have XCJ:=zp false [3,34,40] [] 0 0 (by decide)
  have XCK:=zp false [40,53,57] [] 0 0 (by decide)
  have XCL:=zb 60 3 (by decide)
  have XCM:=zp true [25,35,44] [] 0 0 (by decide)
  have XCN:=zp true [28,38,42] [] 0 0 (by decide)
  have XCO:=zp false [3,54,58] [] 0 0 (by decide)
  have XCP:=zp true [7,14,42] [] 0 0 (by decide)
  have XCQ:=zp false [3,58] [15] 1 0 (by decide)
  have XCR:=zp false [6,17,40] [] 0 0 (by decide)
  have XCS:=zp true [11,22,44] [] 0 0 (by decide)
  have XCT:=zp false [20,58] [15] 1 0 (by decide)
  have XCU:=zp false [9,40,53] [] 0 0 (by decide)
  have XCV:=zp true [14,19,26] [] 0 0 (by decide)
  have XCW:=zp false [57,58] [63] 0 1 (by decide)
  have XCX:=zp true [19,55,62] [] 0 0 (by decide)
  have XCY:=zp false [5,9,58] [] 0 0 (by decide)
  have XCZ:=zp true [11,13,22] [] 0 0 (by decide)
  have XDa:=zp false [6,9] [15] 1 0 (by decide)
  have XDb:=zp false [6,34,51] [] 0 0 (by decide)
  have XDc:=zp true [11,28,35] [] 0 0 (by decide)
  have XDd:=zp false [34,36] [15] 1 0 (by decide)
  have XDe:=zp false [17,24,40] [] 0 0 (by decide)
  have XDf:=zp true [14,35,38] [] 0 0 (by decide)
  have XDg:=zp false [3,6,36] [] 0 0 (by decide)
  have XDh:=zp false [34,40,51] [] 0 0 (by decide)
  have XDi:=zp true [21,61,62] [] 0 0 (by decide)
  have XDj:=zp true [38,55,61] [] 0 0 (by decide)
  have XDk:=zp true [11,14,44] [] 0 0 (by decide)
  have XDl:=zp false [6,54] [63] 0 1 (by decide)
  have XDm:=zp false [6,53,54] [] 0 0 (by decide)
  have XDn:=zp true [11,38,55] [] 0 0 (by decide)
  have XDo:=zp false [36,51] [63] 0 1 (by decide)
  have XDp:=zp false [17,40,57] [] 0 0 (by decide)
  have XDq:=zp true [19,25,42] [] 0 0 (by decide)
  have XDr:=zp false [3,17,36] [] 0 0 (by decide)
  have XDs:=zp false [36,51,57] [] 0 0 (by decide)
  have XDt:=zb 55 1 (by decide)
  have XDu:=zp true [22,38,55] [] 0 0 (by decide)
  have XDv:=zp false [6] [15,63] 1 0 (by decide)
  have XDw:=zp false [5,51,60] [] 0 0 (by decide)
  have XDx:=zp true [11,19,55] [] 0 0 (by decide)
  have XDy:=zp false [9,53] [63] 0 1 (by decide)
  have XDz:=zp false [9,24,34] [] 0 0 (by decide)
  have XDA:=zp true [13,19,38] [] 0 0 (by decide)
  have XDB:=zp false [40,60] [63] 0 1 (by decide)
  have XDC:=zp false [20,24,51] [] 0 0 (by decide)
  have XDD:=zp true [19,35,37] [] 0 0 (by decide)
  have XDE:=zp false [3,34,57] [] 0 0 (by decide)
  have XDF:=zp false [51,53,54] [] 0 0 (by decide)
  have XDG:=zb 61 1 (by decide)
  have XDH:=zp true [26,35,42] [] 0 0 (by decide)
  have XDI:=zp true [26,38,59] [] 0 0 (by decide)
  have XDJ:=zp false [51,57,58] [] 0 0 (by decide)
  have XDK:=zp true [7,11,21] [] 0 0 (by decide)
  have XDL:=zp false [3,20] [15] 1 0 (by decide)
  have XDM:=zp true [11,21,35] [] 0 0 (by decide)
  have XDN:=zp false [20,24] [15] 1 0 (by decide)
  have XDO:=zp false [9,34,51] [] 0 0 (by decide)
  have XDP:=zp true [13,26,35] [] 0 0 (by decide)
  have XDQ:=zp false [51,58] [15] 1 0 (by decide)
  have XDR:=zp false [20,36,53] [] 0 0 (by decide)
  have XDS:=zp true [19,35,59] [] 0 0 (by decide)
  have XDT:=zp true [28,42,55] [] 0 0 (by decide)
  have XDU:=zp false [5,6,34] [] 0 0 (by decide)
  have XDV:=zp true [7,26,42] [] 0 0 (by decide)
  have XDW:=zp false [6,20,36] [] 0 0 (by decide)
  have XDX:=zp true [11,25,38] [] 0 0 (by decide)
  have XDY:=zp false [24,36] [15] 1 0 (by decide)
  have XDZ:=zp true [14,19,42] [] 0 0 (by decide)
  have XEa:=zp false [3,5,24] [] 0 0 (by decide)
  have XEb:=zp false [24,40,53] [] 0 0 (by decide)
  have XEc:=zp true [21,26,62] [] 0 0 (by decide)
  have XEd:=zp true [35,59,62] [] 0 0 (by decide)
  have XEe:=zp false [5,17,40] [] 0 0 (by decide)
  have XEf:=zp true [11,14,19] [] 0 0 (by decide)
  have XEg:=zp false [6,34] [15] 1 0 (by decide)
  have XEh:=zp false [6,36,53] [] 0 0 (by decide)
  have XEi:=zp true [11,35,41] [] 0 0 (by decide)
  have XEj:=zp false [34,53] [15] 1 0 (by decide)
  have XEk:=zp false [17,24,60] [] 0 0 (by decide)
  have XEl:=zp true [19,21,38] [] 0 0 (by decide)
  have XEm:=zp false [3,6,58] [] 0 0 (by decide)
  have XEn:=zp false [34,51,57] [] 0 0 (by decide)
  have XEo:=zp true [22,28,42] [] 0 0 (by decide)
  have XEp:=zp true [42,44,62] [] 0 0 (by decide)
  have XEq:=zp false [5,34,57] [] 0 0 (by decide)
  have XEr:=zp true [11,19,21] [] 0 0 (by decide)
  have XEs:=zp false [6,60] [63] 0 1 (by decide)
  have XEt:=zp false [9,17,36] [] 0 0 (by decide)
  have XEu:=zp true [11,42,44] [] 0 0 (by decide)
  have XEv:=zp false [36,57] [15] 1 0 (by decide)
  have XEw:=zp false [17,51,57] [] 0 0 (by decide)
  have XEx:=zp true [19,26,41] [] 0 0 (by decide)
  have XEy:=zp false [3,17,60] [] 0 0 (by decide)
  have XEz:=zp false [36,54,58] [] 0 0 (by decide)
  have XEA:=zp true [22,55,61] [] 0 0 (by decide)
  have XEB:=zp true [26,61,62] [] 0 0 (by decide)
  have XEC:=zp false [3,51,53] [] 0 0 (by decide)
  have XED:=zp false [53,54,60] [] 0 0 (by decide)
  have XEE:=zp true [7,13,14] [] 0 0 (by decide)
  have XEF:=zp true [11,22,26] [] 0 0 (by decide)
  have XEG:=zp false [20,36] [15] 1 0 (by decide)
  have XEH:=zp true [13,35,62] [] 0 0 (by decide)
  have XEI:=zp false [53,57] [63] 0 1 (by decide)
  have XEJ:=zp false [20,51,57] [] 0 0 (by decide)
  have XEK:=zp true [28,44,62] [] 0 0 (by decide)
  have XEL:=zp false [5,6,53] [] 0 0 (by decide)
  have XEM:=zp true [7,37,42] [] 0 0 (by decide)
  have XEN:=zp false [5,40] [15] 1 0 (by decide)
  have XEO:=zp false [6,24,36] [] 0 0 (by decide)
  have XEP:=zp true [11,26,38] [] 0 0 (by decide)
  have XEQ:=zp false [24,51] [63] 0 1 (by decide)
  have XER:=zp false [17,20,36] [] 0 0 (by decide)
  have XES:=zp true [14,21,38] [] 0 0 (by decide)
  have XET:=zp false [3,5,54] [] 0 0 (by decide)
  have XEU:=zp false [24,51,53] [] 0 0 (by decide)
  have XEV:=zp true [21,35,42] [] 0 0 (by decide)
  have XEW:=zp true [37,61,62] [] 0 0 (by decide)
  have XEX:=zp false [5,17,58] [] 0 0 (by decide)
  have XEY:=zp true [11,14,26] [] 0 0 (by decide)
  have XEZ:=zp false [6,40] [15] 1 0 (by decide)
  have XFa:=zp true [11,35,59] [] 0 0 (by decide)
  have XFb:=zp false [34,57] [15] 1 0 (by decide)
  have XFc:=zp false [17,36,51] [] 0 0 (by decide)
  have XFd:=zp true [19,22,42] [] 0 0 (by decide)
  have XFe:=zp false [3,9,40] [] 0 0 (by decide)
  have XFf:=zp false [34,53,57] [] 0 0 (by decide)
  have XFg:=zp true [22,28,62] [] 0 0 (by decide)
  have XFh:=zp true [44,55,59] [] 0 0 (by decide)
  have XFi:=zp true [11,19,28] [] 0 0 (by decide)
  have XFj:=zp false [9,20] [63] 0 1 (by decide)
  have XFk:=zp false [9,17,58] [] 0 0 (by decide)
  have XFl:=zp true [11,59,62] [] 0 0 (by decide)
  have XFm:=zp false [40,51] [63] 0 1 (by decide)
  have XFn:=zp false [17,53,57] [] 0 0 (by decide)
  have XFo:=zp true [19,26,62] [] 0 0 (by decide)
  have XFp:=zp false [3,24,40] [] 0 0 (by decide)
  have XFq:=zp false [40,51,58] [] 0 0 (by decide)
  have XFr:=zc 0 (by decide)
  have XFs:=zp true [25,26,62] [] 0 0 (by decide)
  have XFt:=zp true [28,35,59] [] 0 0 (by decide)
  have XFu:=zp false [3,53,57] [] 0 0 (by decide)
  have XFv:=zp false [54,58,60] [] 0 0 (by decide)
  have XFw:=zp true [7,14,35] [] 0 0 (by decide)
  have XFx:=zp false [3,51] [63] 0 1 (by decide)
  have XFy:=zp false [6,9,54] [] 0 0 (by decide)
  have XFz:=zp true [11,22,38] [] 0 0 (by decide)
  have XFA:=zp false [20,53] [63] 0 1 (by decide)
  have XFB:=zp false [9,36,58] [] 0 0 (by decide)
  have XFC:=zp true [14,19,21] [] 0 0 (by decide)
  have XFD:=zp false [54,57] [63] 0 1 (by decide)
  have XFE:=zp false [24,34,51] [] 0 0 (by decide)
  have XFF:=zp true [19,42,55] [] 0 0 (by decide)
  have XFG:=zp true [28,59,62] [] 0 0 (by decide)
  have XFH:=zp false [5,9,40] [] 0 0 (by decide)
  have XFI:=zp true [11,13,14] [] 0 0 (by decide)
  have XFJ:=zp false [5,53] [63] 0 1 (by decide)
  have XFK:=zp true [11,26,59] [] 0 0 (by decide)
  have XFL:=zp false [24,58] [15] 1 0 (by decide)
  have XFM:=zp false [17,20,57] [] 0 0 (by decide)
  have XFN:=zp true [14,25,26] [] 0 0 (by decide)
  have XFO:=zp false [3,6,17] [] 0 0 (by decide)
  have XFP:=zp false [24,53,58] [] 0 0 (by decide)
  have XFQ:=zp true [21,38,55] [] 0 0 (by decide)
  have XFR:=zp true [38,42,61] [] 0 0 (by decide)
  have XFS:=zp false [5,20,51] [] 0 0 (by decide)
  have XFT:=zp true [11,14,38] [] 0 0 (by decide)
  have XFU:=zp false [6,53] [15] 1 0 (by decide)
  have XFV:=zp false [6,51,57] [] 0 0 (by decide)
  have XFW:=zp true [11,38,41] [] 0 0 (by decide)
  have XFX:=zp false [34,60] [63] 0 1 (by decide)
  have XFY:=zp false [17,36,60] [] 0 0 (by decide)
  have XFZ:=zp true [19,25,35] [] 0 0 (by decide)
  have XGa:=zp false [3,9,58] [] 0 0 (by decide)
  have XGb:=zp false [36,40,54] [] 0 0 (by decide)
  have XGc:=zc 3 (by decide)
  have XGd:=zp true [22,35,59] [] 0 0 (by decide)
  have XGe:=zp true [55,61,62] [] 0 0 (by decide)
  have XGf:=zp false [5,40,58] [] 0 0 (by decide)
  have XGg:=zp true [11,19,41] [] 0 0 (by decide)
  have XGh:=zp false [9,36] [63] 0 1 (by decide)
  have XGi:=zp false [9,20,51] [] 0 0 (by decide)
  have XGj:=zp true [13,14,37] [] 0 0 (by decide)
  have XGk:=zp false [40,57] [63] 0 1 (by decide)
  have XGl:=zp false [17,57,60] [] 0 0 (by decide)
  have XGm:=zp true [19,28,42] [] 0 0 (by decide)
  have XGn:=zp false [3,34,51] [] 0 0 (by decide)
  have XGo:=zp false [40,53,58] [] 0 0 (by decide)
  have XGp:=zb 60 4 (by decide)
  have XGq:=zp true [25,55,62] [] 0 0 (by decide)
  have XGr:=zp true [28,38,55] [] 0 0 (by decide)
  have XGs:=zp true [7,21,38] [] 0 0 (by decide)
  have XGt:=zp false [5,6] [15] 1 0 (by decide)
  have XGu:=zp false [6,17,51] [] 0 0 (by decide)
  have XGv:=zp true [11,22,59] [] 0 0 (by decide)
  have XGw:=zp false [20,58] [63] 0 1 (by decide)
  have XGx:=zp true [14,19,28] [] 0 0 (by decide)
  have XGy:=zp false [57,60] [63] 0 1 (by decide)
  have XGz:=zp false [24,36,40] [] 0 0 (by decide)
  have XGA:=zp true [19,59,62] [] 0 0 (by decide)
  have XGB:=zp true [35,41,59] [] 0 0 (by decide)
  have XGC:=zp false [5,9,60] [] 0 0 (by decide)
  have XGD:=zp true [11,13,35] [] 0 0 (by decide)
  have XGE:=zp false [6,17] [15] 1 0 (by decide)
  have XGF:=zp false [6,34,53] [] 0 0 (by decide)
  have XGG:=zp true [11,28,38] [] 0 0 (by decide)
  have XGH:=zp false [34,36] [63] 0 1 (by decide)
  have XGI:=zp false [17,24,51] [] 0 0 (by decide)
  have XGJ:=zp true [14,37,38] [] 0 0 (by decide)
  have XGK:=zp false [34,40,53] [] 0 0 (by decide)
  have XGL:=zp true [22,26,38] [] 0 0 (by decide)
  have XGM:=zp true [38,55,62] [] 0 0 (by decide)
  have XGN:=zp false [5,34,36] [] 0 0 (by decide)
  have XGO:=zp true [11,14,55] [] 0 0 (by decide)
  have XGP:=zp false [6,57] [15] 1 0 (by decide)
  have XGQ:=zp false [6,53,57] [] 0 0 (by decide)
  have XGR:=zp true [11,38,59] [] 0 0 (by decide)
  have XGS:=zp false [36,53] [15] 1 0 (by decide)
  have XGT:=zp false [17,40,58] [] 0 0 (by decide)
  have XGU:=zp true [19,25,44] [] 0 0 (by decide)
  have XGV:=zp false [3,17,40] [] 0 0 (by decide)
  have XGW:=zp false [36,51,60] [] 0 0 (by decide)
  have XGX:=zb 55 2 (by decide)
  have XGY:=zp true [22,38,61] [] 0 0 (by decide)
  have XGZ:=zp false [3,5] [63] 0 1 (by decide)
  have XHa:=zp false [5,53,57] [] 0 0 (by decide)
  have XHb:=zp true [11,19,59] [] 0 0 (by decide)
  have XHc:=zp false [17,34] [15] 1 0 (by decide)
  have XHd:=zp false [9,24,40] [] 0 0 (by decide)
  have XHe:=zp true [13,21,35] [] 0 0 (by decide)
  have XHf:=zp false [51,53] [63] 0 1 (by decide)
  have XHg:=zp false [20,24,53] [] 0 0 (by decide)
  have XHh:=zp true [19,35,38] [] 0 0 (by decide)
  have XHi:=zp false [3,34,60] [] 0 0 (by decide)
  have XHj:=zp false [51,53,57] [] 0 0 (by decide)
  have XHk:=zp true [26,35,44] [] 0 0 (by decide)
  have XHl:=zu 0 0 [1,2] (by decide)
  have XHm:=zu 2 0 [3,0,10] (by decide)
  have XHn:=zu 6 1 [7,4,22] (by decide)
  have XHo:=zu 4 1 [5,6,0] (by decide)
  have XHp:=zl 7 0 [6,3,15,23,39] (by decide)
  have XHq:=zu 0 0 [2,8] (by decide)
  have XHr:=zu 2 0 [0,10,34] (by decide)
  have XHs:=zu 6 0 [7,4,14] (by decide)
  have XHt:=zu 3 1 [11,19,35] (by decide)
  have XHu:=zu 6 1 [4,22,38] (by decide)
  have XHv:=zu 4 1 [6,0,12] (by decide)
  have XHw:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have XHx:=zu 5 1 [4,13,21] (by decide)
  have XHy:=zl 9 0 [8,11,13,1,41] (by decide)
  have XHz:=zl 3 1 [2,1,11,19,35] (by decide)
  have XHA:=zl 6 1 [7,4,2,22,38] (by decide)
  have XHB:=zu 4 1 [0,12,36] (by decide)
  have XHC:=zu 9 1 [8,11,41] (by decide)
  have XHD:=zu 3 0 [7,19,35] (by decide)
  have XHE:=zu 5 0 [7,1,13] (by decide)
  have XHF:=zu 2 0 [3,0,34] (by decide)
  have XHG:=zu 6 1 [7,14,22] (by decide)
  have XHH:=zu 4 1 [5,0,12] (by decide)
  have XHI:=zl 5 0 [4,1,13,21,37] (by decide)
  have XHJ:=zs 3 (by decide)
  have XHK:=zu 6 0 [7,4,22] (by decide)
  have XHL:=zl 3 1 [2,1,7,11,19] (by decide)
  have XHM:=zu 6 1 [14,22,38] (by decide)
  have XHN:=zu 4 1 [6,0,20] (by decide)
  have XHO:=zu 5 1 [4,13,37] (by decide)
  have XHP:=zu 3 0 [1,11,35] (by decide)
  have XHQ:=zu 6 0 [4,14,22] (by decide)
  have XHR:=zs 4 (by decide)
  have XHS:=zl 6 1 [4,2,14,22,38] (by decide)
  have XHT:=zu 4 1 [0,20,36] (by decide)
  have XHU:=zu 9 1 [8,13,25] (by decide)
  have XHV:=zu 5 0 [7,1,21] (by decide)
  have XHW:=zu 8 1 [9,12,0] (by decide)
  have XHX:=zu 5 0 [1,13,37] (by decide)
  have XHY:=zu 2 0 [0,6,10] (by decide)
  have XHZ:=zu 3 1 [7,11,35] (by decide)
  have XIa:=zu 6 1 [7,14,38] (by decide)
  have XIb:=zu 4 1 [5,0,20] (by decide)
  have XIc:=zu 7 1 [6,5,3] (by decide)
  have XId:=zu 5 1 [4,7,21] (by decide)
  have XIe:=zl 3 1 [2,1,7,11,35] (by decide)
  have XIf:=zl 6 1 [7,4,2,14,22] (by decide)
  have XIg:=zu 4 1 [6,0,36] (by decide)
  have XIh:=zs 8 (by decide)
  have XIi:=zu 5 1 [4,21,37] (by decide)
  have XIj:=zl 9 0 [8,13,1,25,41] (by decide)
  have XIk:=zu 6 0 [4,14,38] (by decide)
  have XIl:=zu 9 1 [8,13,41] (by decide)
  have XIm:=zl 3 0 [2,1,7,11,19] (by decide)
  have XIn:=zu 7 0 [5,3,39] (by decide)
  have XIo:=zu 5 0 [7,1,37] (by decide)
  have XIp:=zu 8 1 [9,0,40] (by decide)
  have XIq:=zu 0 0 [2,4] (by decide)
  have XIr:=zu 2 0 [0,6,34] (by decide)
  have XIs:=zs 6 (by decide)
  have XIt:=zu 3 1 [7,19,35] (by decide)
  have XIu:=zu 6 1 [7,22,38] (by decide)
  have XIv:=zu 4 1 [5,0,36] (by decide)
  have XIw:=zu 0 1 [4,8] (by decide)
  have XIx:=zu 5 1 [4,7,37] (by decide)
  have XIy:=zl 3 1 [2,1,7,19,35] (by decide)
  have XIz:=zl 6 1 [7,4,2,14,38] (by decide)
  have XIA:=zu 4 1 [0,12,20] (by decide)
  have XIB:=zu 5 1 [7,13,21] (by decide)
  have XIC:=zu 9 1 [8,11,25] (by decide)
  have XID:=zu 6 0 [4,22,38] (by decide)
  have XIE:=zu 5 0 [4,7,13] (by decide)
  have XIF:=zu 2 0 [3,0,6] (by decide)
  have XIG:=zu 9 1 [8,25,41] (by decide)
  have XIH:=zu 8 1 [12,0,40] (by decide)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u13 := (R u77 (zs 12 (by decide)) 77)
  have u32 := (zi 31 0 (by decide))
  have u96 := (zi 31 1 (by decide))
  have u34 := (R u98 (zs 33 (by decide)) 98)
  have u48 := (zi 47 0 (by decide))
  have u112 := (zi 47 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have u51 := (R u50 (R u49 (zu 48 0 [49,50] (by decide)) 49) 50)
  have u53 := (R u50 (R u49 (zu 48 0 [49,52] (by decide)) 49) 50)
  have u57 := (R u50 (R u49 (zu 48 0 [49,56] (by decide)) 49) 50)
  have u33 := (R u50 (R u49 (zu 48 0 [49,32] (by decide)) 49) 50)
  have u17 := (R u50 (R u49 (zu 48 0 [49,16] (by decide)) 49) 50)
  have u114 := (R u50 (zs 49 (by decide)) 50)
  by_cases h67 : (∃ i, (z i).2.val=2 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
    have u69 := (R u67 (R u65 (zu 0 1 [2,4] (by decide)) 65) 67)
    have u73 := (R u67 (R u65 (zu 0 1 [2,8] (by decide)) 65) 67)
    have u81 := (R u67 (R u65 (zu 0 1 [2,16] (by decide)) 65) 67)
    have u97 := (R u67 (R u65 (zu 0 1 [2,32] (by decide)) 65) 67)
    have u3 := (R u67 (zs 2 (by decide)) 67)
    have u68 := (R u83 (R u67 (R u65 (zu 2 1 [3,0,18] (by decide)) 65) 67) 83)
    have u71 := (R u83 (R u67 (R u65 (zu 2 1 [0,6,18] (by decide)) 65) 67) 83)
    have u99 := (R u83 (R u67 (R u65 (zu 2 1 [0,18,34] (by decide)) 65) 67) 83)
    have good : Claims4 f s18270 := ⟨⟨⟨⟨⟨⟨(R u1 Xin 1),XsH,(R u1 Xin 1),(R u1 Xin 1)⟩,⟨Xae,(R XsI u68 68),Xae,Xae⟩,⟨(R u50 (R u49 Xaf 49) 50),(R (R XsJ u116 116) u118 118),(R u50 (R u49 Xaf 49) 50),(R u50 (R u49 Xaf 49) 50)⟩,XsK⟩,⟨⟨Xio,(R (R XsL u68 68) u71 71),Xio,Xio⟩,⟨(R u96 Xag 96),(R XsM u118 118),(R u96 Xag 96),(R u96 Xag 96)⟩,XjQ,XsN⟩,⟨⟨(R u48 (R u32 Xah 32) 48),XsO,(R u48 (R u32 Xah 32) 48),(R u48 (R u32 Xah 32) 48)⟩,⟨Xai,(R (R XsP u89 89) u116 116),Xai,Xai⟩,XjR,XsQ⟩,⟨⟨(R u83 Xaj 83),(R XsR u116 116),(R u83 Xaj 83),(R u83 Xaj 83)⟩,⟨(R u77 Xak 77),(R (R XsS u99 99) u116 116),(R u77 Xak 77),(R u77 Xak 77)⟩,XjS,XsT⟩⟩,⟨⟨⟨(R Xip u3 3),XsU,(R Xip u3 3),(R Xip u3 3)⟩,⟨(R u32 Xal 32),(R XsV u71 71),(R u32 Xal 32),(R u32 Xal 32)⟩,(R u113 XjT 113),XsW⟩,⟨⟨(R Xiq u66 66),XsX,(R Xiq u66 66),(R Xiq u66 66)⟩,⟨(R (R (R Xam u68 68) u99 99) u116 116),(R (R XsY u71 71) u118 118),(R (R (R Xam u68 68) u99 99) u116 116),(R (R (R Xam u68 68) u99 99) u116 116)⟩,(R (R XjU u51 51) u57 57),XsZ⟩,⟨⟨(R u83 Xan 83),Xta,(R u83 Xan 83),(R u83 Xan 83)⟩,⟨(R u98 Xao 98),(R (R Xtb u116 116) u118 118),(R u98 Xao 98),(R u98 Xao 98)⟩,XjV,Xtc⟩,⟨⟨(R u96 Xap 96),Xtd,(R u96 Xap 96),(R u96 Xap 96)⟩,⟨(R u112 Xaq 112),(R (R Xte u89 89) u116 116),(R u112 Xaq 112),(R u112 Xaq 112)⟩,XjW,Xtf⟩⟩,⟨⟨⟨Xir,Xtg,Xir,Xir⟩,⟨Xar,Xth,Xar,Xar⟩,XjX,Xti⟩,⟨⟨(R Xas u75 75),(R Xtj u71 71),(R Xas u75 75),(R Xas u75 75)⟩,⟨(R u98 Xat 98),(R (R Xtk u71 71) u99 99),(R u98 Xat 98),(R u98 Xat 98)⟩,XjY,Xtl⟩,⟨⟨(R (R Xau u17 17) u53 53),(R Xtm u99 99),(R (R Xau u17 17) u53 53),(R (R Xau u17 17) u53 53)⟩,⟨(R u11 Xav 11),(R (R Xtn u89 89) u118 118),(R u11 Xav 11),(R u11 Xav 11)⟩,XjZ,Xto⟩,⟨⟨XnH,(R (R (R Xtp u68 68) u71 71) u116 116),XnH,XnH⟩,⟨(R u112 Xaw 112),(R Xtq u99 99),(R u112 Xaw 112),(R u112 Xaw 112)⟩,Xka,Xtr⟩⟩,⟨⟨⟨Xis,Xts,Xis,Xis⟩,⟨XnI,(R Xtt u99 99),XnI,XnI⟩,(R Xkb u118 118),Xtu⟩,⟨⟨(R Xax u13 13),(R Xtv u71 71),(R Xax u13 13),(R Xax u13 13)⟩,⟨(R (R Xay u71 71) u99 99),(R (R Xtw u71 71) u118 118),(R (R Xay u71 71) u99 99),(R (R Xay u71 71) u99 99)⟩,Xkc,Xtx⟩,⟨⟨Xaz,(R Xty u118 118),Xaz,Xaz⟩,⟨(R u112 XaA 112),Xtz,(R u112 XaA 112),(R u112 XaA 112)⟩,Xkd,(zp true [19,25,62] [] 0 0 (by decide))⟩,⟨⟨XaB,(R (R XtA u68 68) u116 116),XaB,XaB⟩,⟨(R u112 XaC 112),(R XtB u118 118),(R u112 XaC 112),(R u112 XaC 112)⟩,XaD,XtC⟩⟩⟩,⟨⟨⟨⟨(R u1 Xit 1),XtD,(R u1 Xit 1),(R u1 Xit 1)⟩,⟨XaE,(R (R XtE u68 68) u116 116),XaE,XaE⟩,⟨(R u113 (R u83 XaF 83) 113),(R XtF u116 116),(R u113 (R u83 XaF 83) 113),(R u113 (R u83 XaF 83) 113)⟩,XtG⟩,⟨⟨Xiu,(R (R XtH u68 68) u89 89),Xiu,Xiu⟩,⟨(R u98 (R (R XnJ u66 66) u97 97) 98),XtI,(R u98 (R (R XnJ u66 66) u97 97) 98),(R u98 (R (R XnJ u66 66) u97 97) 98)⟩,Xke,XtJ⟩,⟨⟨(R u112 (R u96 XaG 96) 112),(R XtK u89 89),(R u112 (R u96 XaG 96) 112),(R u112 (R u96 XaG 96) 112)⟩,⟨(R (R XaH u73 73) u97 97),(R (R XtL u99 99) u118 118),(R (R XaH u73 73) u97 97),(R (R XaH u73 73) u97 97)⟩,(R u48 (R u32 Xkf 32) 48),XtM⟩,⟨⟨(R u32 XnK 32),(R XtN u116 116),(R u32 XnK 32),(R u32 XnK 32)⟩,⟨(R u77 XaI 77),(R XtO u116 116),(R u77 XaI 77),(R u77 XaI 77)⟩,Xaa,XtP⟩⟩,⟨⟨⟨(R u1 Xiv 1),XtQ,(R u1 Xiv 1),(R u1 Xiv 1)⟩,⟨(R u32 XaJ 32),(R XtR u71 71),(R u32 XaJ 32),(R u32 XaJ 32)⟩,(R u50 Xkg 50),XtS⟩,⟨⟨(R u11 XaK 11),XtT,(R u11 XaK 11),(R u11 XaK 11)⟩,⟨(R (R XaL u33 33) u53 53),(R (R XtU u71 71) u116 116),(R (R XaL u33 33) u53 53),(R (R XaL u33 33) u53 53)⟩,Xkh,XtV⟩,⟨⟨(R u83 (R u67 XnL 67) 83),(R XtW u89 89),(R u83 (R u67 XnL 67) 83),(R u83 (R u67 XnL 67) 83)⟩,⟨XnM,(zp false [9,54,60] [] 0 0 (by decide)),XnM,XnM⟩,Xaa,XtX⟩,⟨⟨(R (R XaM u17 17) u57 57),(R XtY u68 68),(R (R XaM u17 17) u57 57),(R (R XaM u17 17) u57 57)⟩,⟨(R u112 XaN 112),(R XtZ u89 89),(R u112 XaN 112),(R u112 XaN 112)⟩,Xki,Xua⟩⟩,⟨⟨⟨(R (R Xiw u66 66) u69 69),Xub,(R (R Xiw u66 66) u69 69),(R (R Xiw u66 66) u69 69)⟩,⟨(R u32 XaO 32),(R Xuc u116 116),(R u32 XaO 32),(R u32 XaO 32)⟩,(R (R Xkj u51 51) u53 53),Xud⟩,⟨⟨(R u77 XaP 77),(R (R Xue u71 71) u99 99),(R u77 XaP 77),(R u77 XaP 77)⟩,⟨(R XaQ u118 118),(R (zp false [6,36,54] [] 0 0 (by decide)) u71 71),(R XaQ u118 118),(R XaQ u118 118)⟩,(R (R Xkk u53 53) u57 57),Xuf⟩,⟨⟨XaR,(R (R Xug u99 99) u118 118),XaR,XaR⟩,⟨(R (R XaS u75 75) u99 99),(R (R Xuh u99 99) u116 116),(R (R XaS u75 75) u99 99),(R (R XaS u75 75) u99 99)⟩,Xkl,Xui⟩,⟨⟨(R XaT u89 89),(R Xuj u68 68),(R XaT u89 89),(R XaT u89 89)⟩,⟨(R u112 XaU 112),(R (R Xuk u99 99) u116 116),(R u112 XaU 112),(R u112 XaU 112)⟩,Xab,Xul⟩⟩,⟨⟨⟨Xix,Xum,Xix,Xix⟩,⟨(R u96 XaV 96),(R (zp false [5,34,58] [] 0 0 (by decide)) u99 99),(R u96 XaV 96),(R u96 XaV 96)⟩,(R u113 Xkm 113),Xun⟩,⟨⟨(R u77 XaW 77),Xuo,(R u77 XaW 77),(R u77 XaW 77)⟩,⟨(R u48 XaX 48),Xup,(R u48 XaX 48),(R u48 XaX 48)⟩,(R Xkn u118 118),Xuq⟩,⟨⟨XaY,Xur,XaY,XaY⟩,⟨(R u112 XaZ 112),(R Xus u116 116),(R u112 XaZ 112),(R u112 XaZ 112)⟩,Xko,Xut⟩,⟨⟨(R u32 Xba 32),(R (R Xuu u68 68) u116 116),(R u32 Xba 32),(R u32 Xba 32)⟩,⟨(R u112 Xbb 112),(R (R Xuv u116 116) u118 118),(R u112 Xbb 112),(R u112 Xbb 112)⟩,Xuw,Xux⟩⟩⟩,⟨⟨⟨⟨(R u1 Xiy 1),Xuy,(R u1 Xiy 1),(R u1 Xiy 1)⟩,⟨(R u77 Xbc 77),(R (R Xuz u68 68) u116 116),(R u77 Xbc 77),(R u77 Xbc 77)⟩,⟨(R u50 Xbd 50),(R XuA u118 118),(R u50 Xbd 50),(R u50 Xbd 50)⟩,XuB⟩,⟨⟨Xiz,(R XuC u68 68),Xiz,Xiz⟩,⟨(R (R Xbe u33 33) u51 51),(R XuD u71 71),(R (R Xbe u33 33) u51 51),(R (R Xbe u33 33) u51 51)⟩,(R Xkp u114 114),XuE⟩,⟨⟨Xbf,XuF,Xbf,Xbf⟩,⟨Xbg,XuG,Xbg,Xbg⟩,(R u112 (R u96 Xkq 96) 112),XuH⟩,⟨⟨(R u32 Xbh 32),(R XuI u118 118),(R u32 Xbh 32),(R u32 Xbh 32)⟩,⟨(R u48 Xbi 48),(R XuJ u118 118),(R u48 Xbi 48),(R u48 Xbi 48)⟩,Xkr,XuK⟩⟩,⟨⟨⟨(R u1 XiA 1),(zp true [28,55,59] [] 0 0 (by decide)),(R u1 XiA 1),(R u1 XiA 1)⟩,⟨(R u96 Xbj 96),XuL,(R u96 Xbj 96),(R u96 Xbj 96)⟩,Xks,XuM⟩,⟨⟨(R u11 (R Xbk u3 3) 11),XuN,(R u11 (R Xbk u3 3) 11),(R u11 (R Xbk u3 3) 11)⟩,⟨(R (R Xbl u69 69) u97 97),(R (R XuO u71 71) u89 89),(R (R Xbl u69 69) u97 97),(R (R Xbl u69 69) u97 97)⟩,Xkt,XuP⟩,⟨⟨Xbm,(R (R XuQ u89 89) u118 118),Xbm,Xbm⟩,⟨Xbn,XuR,Xbn,Xbn⟩,Xac,XuS⟩,⟨⟨Xbo,(R XuT u68 68),Xbo,Xbo⟩,⟨(R u112 Xbp 112),(R (R XuU u89 89) u116 116),(R u112 Xbp 112),(R u112 Xbp 112)⟩,(zb 37 3 (by decide)),XuV⟩⟩,⟨⟨⟨XiB,XuW,XiB,XiB⟩,⟨(R u96 Xbq 96),XuX,(R u96 Xbq 96),(R u96 Xbq 96)⟩,Xku,XuY⟩,⟨⟨(R u77 (R (R Xbr u69 69) u73 73) 77),(R XuZ u71 71),(R u77 (R (R Xbr u69 69) u73 73) 77),(R u77 (R (R Xbr u69 69) u73 73) 77)⟩,⟨Xbs,(R Xva u71 71),Xbs,Xbs⟩,Xkv,Xvb⟩,⟨⟨(R (R Xbt u69 69) u81 81),(R Xvc u99 99),(R (R Xbt u69 69) u81 81),(R (R Xbt u69 69) u81 81)⟩,⟨(R u48 Xbu 48),(R Xvd u118 118),(R u48 Xbu 48),(R u48 Xbu 48)⟩,Xkw,(zp true [19,22,55] [] 0 0 (by decide))⟩,⟨⟨Xbv,(R (R Xve u68 68) u116 116),Xbv,Xbv⟩,⟨(R u48 Xbw 48),(R (R Xvf u99 99) u118 118),(R u48 Xbw 48),(R u48 Xbw 48)⟩,Xkx,Xvg⟩⟩,⟨⟨⟨(R u11 (R u1 XiC 1) 11),Xvh,(R u11 (R u1 XiC 1) 11),(R u11 (R u1 XiC 1) 11)⟩,⟨(R u96 Xbx 96),Xvi,(R u96 Xbx 96),(R u96 Xbx 96)⟩,(R u113 Xky 113),Xvj⟩,⟨⟨(R u11 Xby 11),(R Xvk u89 89),(R u11 Xby 11),(R u11 Xby 11)⟩,⟨(R u112 Xbz 112),Xvl,(R u112 Xbz 112),(R u112 Xbz 112)⟩,Xkz,Xvm⟩,⟨⟨(R XbA u118 118),(R Xvn u118 118),(R XbA u118 118),(R XbA u118 118)⟩,⟨XbB,(R Xvo u118 118),XbB,XbB⟩,XkA,Xvp⟩,⟨⟨(R u96 XbC 96),(R (R (R Xvq u68 68) u89 89) u116 116),(R u96 XbC 96),(R u96 XbC 96)⟩,⟨(R u113 XbD 113),(R Xvr u116 116),(R u113 XbD 113),(R u113 XbD 113)⟩,XbE,Xvs⟩⟩⟩,⟨⟨⟨⟨XiD,Xvt,XiD,XiD⟩,⟨(R u32 XbF 32),(R (R Xvu u68 68) u118 118),(R u32 XbF 32),(R u32 XbF 32)⟩,XkB,Xvv⟩,⟨⟨(R (R XiE u66 66) u73 73),(R Xvw u68 68),(R (R XiE u66 66) u73 73),(R (R XiE u66 66) u73 73)⟩,⟨(R (R (R XbG u3 3) u33 33) u51 51),(R (R Xvx u71 71) u89 89),(R (R (R XbG u3 3) u33 33) u51 51),(R (R (R XbG u3 3) u33 33) u51 51)⟩,XkC,Xvy⟩,⟨⟨(R u83 XbH 83),Xvz,(R u83 XbH 83),(R u83 XbH 83)⟩,⟨(R u98 XbI 98),XvA,(R u98 XbI 98),(R u98 XbI 98)⟩,XkD,XvB⟩,⟨⟨(R u96 XbJ 96),XvC,(R u96 XbJ 96),(R u96 XbJ 96)⟩,⟨(R u48 XbK 48),(R (R (R XvD u89 89) u99 99) u118 118),(R u48 XbK 48),(R u48 XbK 48)⟩,XkE,XvE⟩⟩,⟨⟨⟨XiF,XvF,XiF,XiF⟩,⟨(R u96 XbL 96),(R XvG u116 116),(R u96 XbL 96),(R u96 XbL 96)⟩,(R u50 XkF 50),XvH⟩,⟨⟨(R u11 XbM 11),XvI,(R u11 XbM 11),(R u11 XbM 11)⟩,⟨XbN,(R (R XvJ u71 71) u89 89),XbN,XbN⟩,(R XkG u116 116),XvK⟩,⟨⟨(R (R XbO u68 68) u116 116),(R XvL u89 89),(R (R XbO u68 68) u116 116),(R (R XbO u68 68) u116 116)⟩,⟨XbP,(zp false [17,20,58] [] 0 0 (by decide)),XbP,XbP⟩,XkH,XvM⟩,⟨⟨XbQ,(R (R (R XvN u68 68) u71 71) u89 89),XbQ,XbQ⟩,⟨(R u48 XbR 48),(R (R XvO u99 99) u116 116),(R u48 XbR 48),(R u48 XbR 48)⟩,XkI,XvP⟩⟩,⟨⟨⟨(R XiG u3 3),XvQ,(R XiG u3 3),(R XiG u3 3)⟩,⟨(R u96 XbS 96),(R XvR u118 118),(R u96 XbS 96),(R u96 XbS 96)⟩,XkJ,XvS⟩,⟨⟨XbT,(R (R XvT u71 71) u118 118),XbT,XbT⟩,⟨(R XbU u99 99),(R (R XvU u71 71) u116 116),(R XbU u99 99),(R XbU u99 99)⟩,XkK,XvV⟩,⟨⟨XbV,XvW,XbV,XbV⟩,⟨(R u48 XbW 48),(R XvX u116 116),(R u48 XbW 48),(R u48 XbW 48)⟩,XkL,XvY⟩,⟨⟨(R u11 XbX 11),(R XvZ u68 68),(R u11 XbX 11),(R u11 XbX 11)⟩,⟨(R u112 XbY 112),(R (R Xwa u116 116) u118 118),(R u112 XbY 112),(R u112 XbY 112)⟩,Xwb,Xwc⟩⟩,⟨⟨⟨(R u11 (R u1 XiH 1) 11),Xwd,(R u11 (R u1 XiH 1) 11),(R u11 (R u1 XiH 1) 11)⟩,⟨(R u96 XbZ 96),(R (R Xwe u116 116) u118 118),(R u96 XbZ 96),(R u96 XbZ 96)⟩,XkM,Xwf⟩,⟨⟨(R (R Xca u71 71) u75 75),Xwg,(R (R Xca u71 71) u75 75),(R (R Xca u71 71) u75 75)⟩,⟨(R u112 Xcb 112),(R Xwh u118 118),(R u112 Xcb 112),(R u112 Xcb 112)⟩,(zu 62 1 [60,58,54] (by decide)),Xwi⟩,⟨⟨Xcc,Xwj,Xcc,Xcc⟩,⟨Xcd,Xwk,Xcd,Xcd⟩,XkN,Xwl⟩,⟨⟨(R u96 Xce 96),(R (R (R Xwm u68 68) u99 99) u118 118),(R u96 Xce 96),(R u96 Xce 96)⟩,⟨(R u50 (R u49 Xcf 49) 50),Xwn,(R u50 (R u49 Xcf 49) 50),(R u50 (R u49 Xcf 49) 50)⟩,Xwo,Xwp⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 XiI 1),Xwq,(R u1 XiI 1),(R u1 XiI 1)⟩,⟨(R Xcg u13 13),(R (R Xwr u68 68) u116 116),(R Xcg u13 13),(R Xcg u13 13)⟩,⟨(R u50 (R u49 Xch 49) 50),(R (R Xws u116 116) u118 118),(R u50 (R u49 Xch 49) 50),(R u50 (R u49 Xch 49) 50)⟩,Xci⟩,⟨⟨XiJ,(R Xwt u68 68),XiJ,XiJ⟩,⟨(R u96 Xcj 96),Xwu,(R u96 Xcj 96),(R u96 Xcj 96)⟩,XkO,Xwv⟩,⟨⟨(R u48 (R u32 Xck 32) 48),(R Xww u116 116),(R u48 (R u32 Xck 32) 48),(R u48 (R u32 Xck 32) 48)⟩,⟨(R (R Xcl u33 33) u57 57),(R (R Xwx u89 89) u118 118),(R (R Xcl u33 33) u57 57),(R (R Xcl u33 33) u57 57)⟩,XkP,Xwy⟩,⟨⟨(R u83 Xcm 83),(R Xwz u116 116),(R u83 Xcm 83),(R u83 Xcm 83)⟩,⟨(R u77 Xcn 77),(R (R XwA u99 99) u118 118),(R u77 Xcn 77),(R u77 Xcn 77)⟩,XkQ,XwB⟩⟩,⟨⟨⟨(R XiK u3 3),XwC,(R XiK u3 3),(R XiK u3 3)⟩,⟨(R u32 Xco 32),(R XwD u71 71),(R u32 Xco 32),(R u32 Xco 32)⟩,(R u113 XkR 113),XwE⟩,⟨⟨(R u11 XiL 11),XwF,(R u11 XiL 11),(R u11 XiL 11)⟩,⟨Xcp,(R XwG u71 71),Xcp,Xcp⟩,XkS,XwH⟩,⟨⟨(R u83 (R u67 XnN 67) 83),(R (R XwI u89 89) u99 99),(R u83 (R u67 XnN 67) 83),(R u83 (R u67 XnN 67) 83)⟩,⟨XnO,(R XwJ u116 116),XnO,XnO⟩,XkT,XwK⟩,⟨⟨Xcq,(R (R XwL u68 68) u71 71),Xcq,Xcq⟩,⟨(R u112 Xcr 112),(R (R XwM u89 89) u118 118),(R u112 Xcr 112),(R u112 Xcr 112)⟩,XkU,XwN⟩⟩,⟨⟨⟨XiM,XwO,XiM,XiM⟩,⟨(R u32 Xcs 32),(R XwP u89 89),(R u32 Xcs 32),(R u32 Xcs 32)⟩,XkV,XwQ⟩,⟨⟨(R (R Xct u68 68) u75 75),(R (R XwR u71 71) u89 89),(R (R Xct u68 68) u75 75),(R (R Xct u68 68) u75 75)⟩,⟨(R u98 Xcu 98),(R XwS u71 71),(R u98 Xcu 98),(R u98 Xcu 98)⟩,XkW,(zp true [11,35,37] [] 0 0 (by decide))⟩,⟨⟨(R (R Xcv u17 17) u53 53),(R XwT u99 99),(R (R Xcv u17 17) u53 53),(R (R Xcv u17 17) u53 53)⟩,⟨Xcw,(R XwU u89 89),Xcw,Xcw⟩,XkX,XwV⟩,⟨⟨Xcx,(R (R (R XwW u68 68) u71 71) u118 118),Xcx,Xcx⟩,⟨(R u112 Xcy 112),(R (R (R XwX u99 99) u116 116) u118 118),(R u112 Xcy 112),(R u112 Xcy 112)⟩,XkY,XwY⟩⟩,⟨⟨⟨XiN,XwZ,XiN,XiN⟩,⟨(R u32 Xcz 32),(R (R Xxa u99 99) u118 118),(R u32 Xcz 32),(R u32 Xcz 32)⟩,(R XkZ u116 116),Xxb⟩,⟨⟨XcA,(R Xxc u71 71),XcA,XcA⟩,⟨(R (R XnP u71 71) u99 99),(R (R Xxd u71 71) u118 118),(R (R XnP u71 71) u99 99),(R (R XnP u71 71) u99 99)⟩,Xla,Xxe⟩,⟨⟨XcB,Xxf,XcB,XcB⟩,⟨(R u112 XcC 112),(R (R Xxg u116 116) u118 118),(R u112 XcC 112),(R u112 XcC 112)⟩,Xlb,Xxh⟩,⟨⟨(R u32 XcD 32),(R (R Xxi u68 68) u118 118),(R u32 XcD 32),(R u32 XcD 32)⟩,⟨(R u112 XcE 112),(R Xxj u118 118),(R u112 XcE 112),(R u112 XcE 112)⟩,XcF,Xxk⟩⟩⟩,⟨⟨⟨⟨(R u1 XiO 1),Xxl,(R u1 XiO 1),(R u1 XiO 1)⟩,⟨(R u77 XcG 77),(R (R Xxm u68 68) u118 118),(R u77 XcG 77),(R u77 XcG 77)⟩,⟨(R u50 XcH 50),(R Xxn u118 118),(R u50 XcH 50),(R u50 XcH 50)⟩,Xxo⟩,⟨⟨XiP,(R (R (zp false [3,34] [63] 0 1 (by decide)) u68 68) u99 99),XiP,XiP⟩,⟨(R (R u98 (R (R XcI u66 66) u97 97) 98) u114 114),(R Xxp u71 71),(R (R u98 (R (R XcI u66 66) u97 97) 98) u114 114),(R (R u98 (R (R XcI u66 66) u97 97) 98) u114 114)⟩,(R Xlc u114 114),Xxq⟩,⟨⟨(R u112 (R u96 XcJ 96) 112),(R Xxr u99 99),(R u112 (R u96 XcJ 96) 112),(R u112 (R u96 XcJ 96) 112)⟩,⟨(R (R XcK u73 73) u97 97),(R (zp false [9,34,54] [] 0 0 (by decide)) u99 99),(R (R XcK u73 73) u97 97),(R (R XcK u73 73) u97 97)⟩,(R u48 (R u32 Xld 32) 48),Xxs⟩,⟨⟨(R u32 XcL 32),(R Xxt u116 116),(R u32 XcL 32),(R u32 XcL 32)⟩,⟨(R u77 XcM 77),(R Xxu u118 118),(R u77 XcM 77),(R u77 XcM 77)⟩,Xle,Xxv⟩⟩,⟨⟨⟨(R u1 XiQ 1),Xxw,(R u1 XiQ 1),(R u1 XiQ 1)⟩,⟨(R u32 XcN 32),(R Xxx u71 71),(R u32 XcN 32),(R u32 XcN 32)⟩,(R u50 Xlf 50),Xxy⟩,⟨⟨(R u11 XcO 11),(R Xxz u99 99),(R u11 XcO 11),(R u11 XcO 11)⟩,⟨XcP,(R (R XxA u71 71) u118 118),XcP,XcP⟩,Xlg,XxB⟩,⟨⟨(R u83 (R u67 XnQ 67) 83),(R XxC u89 89),(R u83 (R u67 XnQ 67) 83),(R u83 (R u67 XnQ 67) 83)⟩,⟨(R u98 XcQ 98),XxD,(R u98 XcQ 98),(R u98 XcQ 98)⟩,XcR,XxE⟩,⟨⟨XcS,(R (R XxF u68 68) u116 116),XcS,XcS⟩,⟨(R u112 XcT 112),(R XxG u89 89),(R u112 XcT 112),(R u112 XcT 112)⟩,Xlh,XxH⟩⟩,⟨⟨⟨(R (R XiR u66 66) u69 69),XxI,(R (R XiR u66 66) u69 69),(R (R XiR u66 66) u69 69)⟩,⟨(R u32 XcU 32),(R XxJ u118 118),(R u32 XcU 32),(R u32 XcU 32)⟩,Xli,XxK⟩,⟨⟨(R u77 XnR 77),(R XxL u71 71),(R u77 XnR 77),(R u77 XnR 77)⟩,⟨XcV,(R (R XxM u71 71) u116 116),XcV,XcV⟩,(R (R Xlj u53 53) u57 57),XxN⟩,⟨⟨(R (R XcW u69 69) u81 81),(R XxO u99 99),(R (R XcW u69 69) u81 81),(R (R XcW u69 69) u81 81)⟩,⟨(R (R XcX u75 75) u99 99),(R (R XxP u99 99) u118 118),(R (R XcX u75 75) u99 99),(R (R XcX u75 75) u99 99)⟩,Xlk,XxQ⟩,⟨⟨(R XcY u89 89),(R XxR u68 68),(R XcY u89 89),(R XcY u89 89)⟩,⟨(R u112 XcZ 112),(R (R XxS u99 99) u116 116),(R u112 XcZ 112),(R u112 XcZ 112)⟩,Xll,(zp true [22,28,59] [] 0 0 (by decide))⟩⟩,⟨⟨⟨(R XiS u71 71),XxT,(R XiS u71 71),(R XiS u71 71)⟩,⟨(R u96 Xda 96),(R XxU u99 99),(R u96 Xda 96),(R u96 Xda 96)⟩,(R u113 Xlm 113),XxV⟩,⟨⟨(R u77 Xdb 77),XxW,(R u77 Xdb 77),(R u77 Xdb 77)⟩,⟨(R u48 Xdc 48),(R XxX u116 116),(R u48 Xdc 48),(R u48 Xdc 48)⟩,(R Xln u118 118),XxY⟩,⟨⟨Xdd,XxZ,Xdd,Xdd⟩,⟨(R u112 Xde 112),(R Xya u116 116),(R u112 Xde 112),(R u112 Xde 112)⟩,Xlo,Xyb⟩,⟨⟨(R u96 Xdf 96),(R (R Xyc u68 68) u118 118),(R u96 Xdf 96),(R u96 Xdf 96)⟩,⟨(R u112 Xdg 112),(R Xyd u116 116),(R u112 Xdg 112),(R u112 Xdg 112)⟩,Xye,Xyf⟩⟩⟩,⟨⟨⟨⟨(R u1 XiT 1),Xyg,(R u1 XiT 1),(R u1 XiT 1)⟩,⟨(R u77 Xdh 77),(R (R Xyh u68 68) u116 116),(R u77 Xdh 77),(R u77 Xdh 77)⟩,⟨Xdi,(R Xyi u118 118),Xdi,Xdi⟩,Xyj⟩,⟨⟨XiU,(R (zp false [3,40] [63] 0 0 (by decide)) u68 68),XiU,XiU⟩,⟨(R (R Xdj u3 3) u33 33),(R (zp false [6,9,40] [] 0 0 (by decide)) u71 71),(R (R Xdj u3 3) u33 33),(R (R Xdj u3 3) u33 33)⟩,(R Xlp u114 114),Xyk⟩,⟨⟨(R (R (R Xdk u66 66) u81 81) u114 114),(R Xyl u116 116),(R (R (R Xdk u66 66) u81 81) u114 114),(R (R (R Xdk u66 66) u81 81) u114 114)⟩,⟨Xdl,(R Xym u116 116),Xdl,Xdl⟩,(R u112 (R u96 Xlq 96) 112),Xyn⟩,⟨⟨(R u96 Xdm 96),(R Xyo u118 118),(R u96 Xdm 96),(R u96 Xdm 96)⟩,⟨(R u48 Xdn 48),(R Xyp u118 118),(R u48 Xdn 48),(R u48 Xdn 48)⟩,Xlr,Xyq⟩⟩,⟨⟨⟨XiV,Xyr,XiV,XiV⟩,⟨(R u96 Xdo 96),Xys,(R u96 Xdo 96),(R u96 Xdo 96)⟩,Xls,Xyt⟩,⟨⟨(R u11 (R Xdp u3 3) 11),(R Xyu u116 116),(R u11 (R Xdp u3 3) 11),(R u11 (R Xdp u3 3) 11)⟩,⟨(R (R Xdq u69 69) u97 97),(R (R (R Xyv u71 71) u89 89) u116 116),(R (R Xdq u69 69) u97 97),(R (R Xdq u69 69) u97 97)⟩,Xlt,Xyw⟩,⟨⟨Xdr,(R Xyx u89 89),Xdr,Xdr⟩,⟨Xds,(R Xyy u116 116),Xds,Xds⟩,Xad,Xyz⟩,⟨⟨Xdt,(R XyA u68 68),Xdt,Xdt⟩,⟨Xdu,(R (R XyB u89 89) u116 116),Xdu,Xdu⟩,Xlu,XyC⟩⟩,⟨⟨⟨XiW,XyD,XiW,XiW⟩,⟨(R u96 Xdv 96),XyE,(R u96 Xdv 96),(R u96 Xdv 96)⟩,Xlv,XyF⟩,⟨⟨(R u77 (R Xdw u69 69) 77),(R (R XyG u71 71) u116 116),(R u77 (R Xdw u69 69) 77),(R u77 (R Xdw u69 69) 77)⟩,⟨Xdx,(R (R (R XyH u71 71) u116 116) u118 118),Xdx,Xdx⟩,Xlw,XyI⟩,⟨⟨Xdy,(R XyJ u99 99),Xdy,Xdy⟩,⟨(R u48 XnS 48),XyK,(R u48 XnS 48),(R u48 XnS 48)⟩,Xlx,XyL⟩,⟨⟨(R u11 Xdz 11),(R (R XyM u68 68) u118 118),(R u11 Xdz 11),(R u11 Xdz 11)⟩,⟨(R u48 XdA 48),(R (R XyN u99 99) u118 118),(R u48 XdA 48),(R u48 XdA 48)⟩,Xac,XyO⟩⟩,⟨⟨⟨(R u1 XiX 1),XyP,(R u1 XiX 1),(R u1 XiX 1)⟩,⟨(R u96 XdB 96),(R XyQ u118 118),(R u96 XdB 96),(R u96 XdB 96)⟩,(R (zl 56 1 [57,58,60,40,24] (by decide)) u89 89),XyR⟩,⟨⟨(R u11 XdC 11),(R XyS u99 99),(R u11 XdC 11),(R u11 XdC 11)⟩,⟨(R u112 XdD 112),(R XyT u89 89),(R u112 XdD 112),(R u112 XdD 112)⟩,Xly,XyU⟩,⟨⟨(R XdE u118 118),XyV,(R XdE u118 118),(R XdE u118 118)⟩,⟨XnT,(R XyW u118 118),XnT,XnT⟩,Xlz,XyX⟩,⟨⟨(R u96 XdF 96),(R (R (R XyY u68 68) u89 89) u118 118),(R u96 XdF 96),(R u96 XdF 96)⟩,⟨(R u113 XdG 113),(R XyZ u118 118),(R u113 XdG 113),(R u113 XdG 113)⟩,Xza,Xzb⟩⟩⟩,⟨⟨⟨⟨XiY,Xzc,XiY,XiY⟩,⟨(R u32 XdH 32),(R (R Xzd u68 68) u118 118),(R u32 XdH 32),(R u32 XdH 32)⟩,(R u113 XlA 113),Xze⟩,⟨⟨(R (R XiZ u66 66) u73 73),(R Xzf u68 68),(R (R XiZ u66 66) u73 73),(R (R XiZ u66 66) u73 73)⟩,⟨XdI,(R Xzg u71 71),XdI,XdI⟩,XlB,Xzh⟩,⟨⟨(R u83 (R u67 XnU 67) 83),Xzi,(R u83 (R u67 XnU 67) 83),(R u83 (R u67 XnU 67) 83)⟩,⟨(R u98 XdJ 98),(R Xzj u116 116),(R u98 XdJ 98),(R u98 XdJ 98)⟩,XbE,Xzk⟩,⟨⟨(R u96 XdK 96),Xzl,(R u96 XdK 96),(R u96 XdK 96)⟩,⟨(R u48 XdL 48),(R (R Xzm u89 89) u99 99),(R u48 XdL 48),(R u48 XdL 48)⟩,XlC,Xzn⟩⟩,⟨⟨⟨Xja,Xzo,Xja,Xja⟩,⟨(R u96 XdM 96),Xzp,(R u96 XdM 96),(R u96 XdM 96)⟩,XlD,Xzq⟩,⟨⟨(R u11 XdN 11),Xzr,(R u11 XdN 11),(R u11 XdN 11)⟩,⟨XdO,(R (R Xzs u71 71) u99 99),XdO,XdO⟩,(R XlE u116 116),Xzt⟩,⟨⟨XdP,(R Xzu u89 89),XdP,XdP⟩,⟨(R u11 XdQ 11),(R Xzv u89 89),(R u11 XdQ 11),(R u11 XdQ 11)⟩,XlF,Xzw⟩,⟨⟨XdR,(R (R (R Xzx u68 68) u71 71) u99 99),XdR,XdR⟩,⟨(R u48 XdS 48),(R (R Xzy u99 99) u118 118),(R u48 XdS 48),(R u48 XdS 48)⟩,XlG,Xzz⟩⟩,⟨⟨⟨(R Xjb u3 3),XzA,(R Xjb u3 3),(R Xjb u3 3)⟩,⟨(R u96 XdT 96),XzB,(R u96 XdT 96),(R u96 XdT 96)⟩,XlH,XzC⟩,⟨⟨(R XdU u13 13),(R XzD u71 71),(R XdU u13 13),(R XdU u13 13)⟩,⟨(R (R XdV u71 71) u99 99),(R (R XzE u71 71) u116 116),(R (R XdV u71 71) u99 99),(R (R XdV u71 71) u99 99)⟩,XlI,XzF⟩,⟨⟨XdW,(R XzG u116 116),XdW,XdW⟩,⟨(R u48 XdX 48),(R XzH u118 118),(R u48 XdX 48),(R u48 XdX 48)⟩,XlJ,XzI⟩,⟨⟨(R u83 XdY 83),(R (R XzJ u68 68) u89 89),(R u83 XdY 83),(R u83 XdY 83)⟩,⟨(R u112 XdZ 112),(R XzK u116 116),(R u112 XdZ 112),(R u112 XdZ 112)⟩,XzL,XzM⟩⟩,⟨⟨⟨(R u1 Xjc 1),XzN,(R u1 Xjc 1),(R u1 Xjc 1)⟩,⟨(R u96 Xea 96),(R XzO u116 116),(R u96 Xea 96),(R u96 Xea 96)⟩,(R u50 XlK 50),XzP⟩,⟨⟨Xeb,(R XzQ u116 116),Xeb,Xeb⟩,⟨(R u112 Xec 112),(zp false [9,20,58] [] 0 0 (by decide)),(R u112 Xec 112),(R u112 Xec 112)⟩,XlL,XzR⟩,⟨⟨Xed,XzS,Xed,Xed⟩,⟨(R Xee u13 13),(R XzT u89 89),(R Xee u13 13),(R Xee u13 13)⟩,XlM,XzU⟩,⟨⟨(R u96 Xef 96),(R (R XzV u68 68) u99 99),(R u96 Xef 96),(R u96 Xef 96)⟩,⟨(R u50 (R u49 Xeg 49) 50),XzW,(R u50 (R u49 Xeg 49) 50),(R u50 (R u49 Xeg 49) 50)⟩,XzX,XzY⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Xjd 1),XzZ,(R u1 Xjd 1),(R u1 Xjd 1)⟩,⟨(R Xeh u13 13),(R (R XAa u68 68) u118 118),(R Xeh u13 13),(R Xeh u13 13)⟩,⟨(R u113 Xei 113),(R XAb u116 116),(R u113 Xei 113),(R u113 Xei 113)⟩,XAc⟩,⟨⟨Xje,(R XAd u68 68),Xje,Xje⟩,⟨(R u96 Xej 96),XAe,(R u96 Xej 96),(R u96 Xej 96)⟩,XlN,XAf⟩,⟨⟨(R u112 (R u96 Xek 96) 112),(R (zp false [17,53] [63] 0 0 (by decide)) u118 118),(R u112 (R u96 Xek 96) 112),(R u112 (R u96 Xek 96) 112)⟩,⟨(R (R Xel u33 33) u57 57),(R (zp false [9,34,40] [] 0 0 (by decide)) u99 99),(R (R Xel u33 33) u57 57),(R (R Xel u33 33) u57 57)⟩,XlO,XAg⟩,⟨⟨(R Xem u71 71),(R XAh u116 116),(R Xem u71 71),(R Xem u71 71)⟩,⟨(R u77 Xen 77),(R XAi u116 116),(R u77 Xen 77),(R u77 Xen 77)⟩,XlP,XAj⟩⟩,⟨⟨⟨(R Xjf u3 3),XAk,(R Xjf u3 3),(R Xjf u3 3)⟩,⟨(R u32 Xeo 32),(R (R XAl u71 71) u89 89),(R u32 Xeo 32),(R u32 Xeo 32)⟩,(R u113 XlQ 113),XAm⟩,⟨⟨(R u11 Xjg 11),(zp false [5,17] [15] 0 0 (by decide)),(R u11 Xjg 11),(R u11 Xjg 11)⟩,⟨(R (R Xep u33 33) u53 53),(R XAn u71 71),(R (R Xep u33 33) u53 53),(R (R Xep u33 33) u53 53)⟩,XlR,XAo⟩,⟨⟨(R u83 (R u67 XnV 67) 83),(R (R XAp u89 89) u99 99),(R u83 (R u67 XnV 67) 83),(R u83 (R u67 XnV 67) 83)⟩,⟨(R u98 Xeq 98),(R XAq u118 118),(R u98 Xeq 98),(R u98 Xeq 98)⟩,Xab,XAr⟩,⟨⟨(R (R Xer u17 17) u57 57),(R XAs u68 68),(R (R Xer u17 17) u57 57),(R (R Xer u17 17) u57 57)⟩,⟨(R u112 Xes 112),(R (R XAt u89 89) u116 116),(R u112 Xes 112),(R u112 Xes 112)⟩,XlS,XAu⟩⟩,⟨⟨⟨Xjh,XAv,Xjh,Xjh⟩,⟨(R u32 Xet 32),XAw,(R u32 Xet 32),(R u32 Xet 32)⟩,XlT,XAx⟩,⟨⟨(R Xeu u68 68),(R (R XAy u71 71) u89 89),(R Xeu u68 68),(R Xeu u68 68)⟩,⟨(R u98 Xev 98),(R (R XAz u71 71) u116 116),(R u98 Xev 98),(R u98 Xev 98)⟩,XlU,XAA⟩,⟨⟨Xew,(R (R XAB u99 99) u116 116),Xew,Xew⟩,⟨(R Xex u99 99),(R XAC u89 89),(R Xex u99 99),(R Xex u99 99)⟩,XlV,XAD⟩,⟨⟨Xey,(R (R XAE u68 68) u71 71),Xey,Xey⟩,⟨(R u112 Xez 112),(R (R XAF u99 99) u116 116),(R u112 Xez 112),(R u112 Xez 112)⟩,XlW,XAG⟩⟩,⟨⟨⟨Xji,XAH,Xji,Xji⟩,⟨(R u32 XeA 32),(R XAI u99 99),(R u32 XeA 32),(R u32 XeA 32)⟩,(R (R XlX u116 116) u118 118),XAJ⟩,⟨⟨(R u77 XeB 77),(R XAK u71 71),(R u77 XeB 77),(R u77 XeB 77)⟩,⟨(R u48 XeC 48),(R XAL u89 89),(R u48 XeC 48),(R u48 XeC 48)⟩,XlY,XAM⟩,⟨⟨XeD,XAN,XeD,XeD⟩,⟨(R u112 XeE 112),(R XAO u116 116),(R u112 XeE 112),(R u112 XeE 112)⟩,XlZ,XAP⟩,⟨⟨(R u32 XeF 32),(R XAQ u68 68),(R u32 XeF 32),(R u32 XeF 32)⟩,⟨(R u112 XeG 112),(R (zp false [36,53,60] [] 0 0 (by decide)) u118 118),(R u112 XeG 112),(R u112 XeG 112)⟩,XAR,XAS⟩⟩⟩,⟨⟨⟨⟨(R u1 Xjj 1),XAT,(R u1 Xjj 1),(R u1 Xjj 1)⟩,⟨(R u77 XeH 77),(R XAU u68 68),(R u77 XeH 77),(R u77 XeH 77)⟩,⟨(R u50 XeI 50),(R XAV u118 118),(R u50 XeI 50),(R u50 XeI 50)⟩,XAW⟩,⟨⟨XnW,(R XAX u68 68),XnW,XnW⟩,⟨(R (R u98 (R (R XeJ u66 66) u97 97) 98) u114 114),(R (R XAY u71 71) u89 89),(R (R u98 (R (R XeJ u66 66) u97 97) 98) u114 114),(R (R u98 (R (R XeJ u66 66) u97 97) 98) u114 114)⟩,(R Xma u114 114),XAZ⟩,⟨⟨XeK,(R XBa u99 99),XeK,XeK⟩,⟨(R (R XeL u73 73) u97 97),(R XBb u99 99),(R (R XeL u73 73) u97 97),(R (R XeL u73 73) u97 97)⟩,(R u48 (R u32 Xmb 32) 48),XBc⟩,⟨⟨(R u32 XeM 32),(R XBd u118 118),(R u32 XeM 32),(R u32 XeM 32)⟩,⟨(R u77 XeN 77),(R (R XBe u116 116) u118 118),(R u77 XeN 77),(R u77 XeN 77)⟩,Xmc,XBf⟩⟩,⟨⟨⟨(R u1 Xjk 1),XBg,(R u1 Xjk 1),(R u1 Xjk 1)⟩,⟨(R u96 XeO 96),(R (R XBh u71 71) u116 116),(R u96 XeO 96),(R u96 XeO 96)⟩,(R u50 Xmd 50),XBi⟩,⟨⟨(R u11 XeP 11),XBj,(R u11 XeP 11),(R u11 XeP 11)⟩,⟨XeQ,(R (R (R (zp false [6,24,34] [] 0 0 (by decide)) u71 71) u89 89) u99 99),XeQ,XeQ⟩,Xme,XBk⟩,⟨⟨(R u83 (R XeR u81 81) 83),(R (R XBl u89 89) u116 116),(R u83 (R XeR u81 81) 83),(R u83 (R XeR u81 81) 83)⟩,⟨(R u98 XeS 98),(R XBm u89 89),(R u98 XeS 98),(R u98 XeS 98)⟩,Xjl,XBn⟩,⟨⟨XnX,(R (R XBo u68 68) u118 118),XnX,XnX⟩,⟨(R u112 XeT 112),(R XBp u89 89),(R u112 XeT 112),(R u112 XeT 112)⟩,(zb 37 0 (by decide)),XBq⟩⟩,⟨⟨⟨(R (R Xjm u66 66) u69 69),XBr,(R (R Xjm u66 66) u69 69),(R (R Xjm u66 66) u69 69)⟩,⟨(R u32 XeU 32),XBs,(R u32 XeU 32),(R u32 XeU 32)⟩,Xmf,XBt⟩,⟨⟨(R u77 XeV 77),(R XBu u71 71),(R u77 XeV 77),(R u77 XeV 77)⟩,⟨XeW,(R (R XBv u71 71) u118 118),XeW,XeW⟩,(zu 60 1 [61,62,56] (by decide)),XBw⟩,⟨⟨(R (R XeX u69 69) u81 81),(R XBx u99 99),(R (R XeX u69 69) u81 81),(R (R XeX u69 69) u81 81)⟩,⟨(R (R XeY u75 75) u99 99),XBy,(R (R XeY u75 75) u99 99),(R (R XeY u75 75) u99 99)⟩,Xmg,XBz⟩,⟨⟨(R XeZ u89 89),(R (R XBA u68 68) u89 89),(R XeZ u89 89),(R XeZ u89 89)⟩,⟨(R u112 Xfa 112),(R (R XBB u99 99) u118 118),(R u112 Xfa 112),(R u112 Xfa 112)⟩,Xmh,XBC⟩⟩,⟨⟨⟨(R (R Xjn u68 68) u71 71),XBD,(R (R Xjn u68 68) u71 71),(R (R Xjn u68 68) u71 71)⟩,⟨(R u96 Xfb 96),(R XBE u116 116),(R u96 Xfb 96),(R u96 Xfb 96)⟩,(R u113 Xmi 113),XBF⟩,⟨⟨Xfc,XBG,Xfc,Xfc⟩,⟨(R u112 Xfd 112),(R XBH u118 118),(R u112 Xfd 112),(R u112 Xfd 112)⟩,Xmj,XBI⟩,⟨⟨Xfe,(R XBJ u116 116),Xfe,Xfe⟩,⟨(R u112 Xff 112),(R XBK u118 118),(R u112 Xff 112),(R u112 Xff 112)⟩,Xmk,XBL⟩,⟨⟨(R u96 Xfg 96),(R (R (R (zp false [3,24,34] [] 0 0 (by decide)) u68 68) u89 89) u99 99),(R u96 Xfg 96),(R u96 Xfg 96)⟩,⟨(R u112 Xfh 112),(R XBM u116 116),(R u112 Xfh 112),(R u112 Xfh 112)⟩,XBN,XBO⟩⟩⟩,⟨⟨⟨⟨Xjo,XBP,Xjo,Xjo⟩,⟨(R Xfi u89 89),(R (R XBQ u68 68) u116 116),(R Xfi u89 89),(R Xfi u89 89)⟩,⟨Xfj,(R XBR u118 118),Xfj,Xfj⟩,XBS⟩,⟨⟨Xjp,(R XBT u68 68),Xjp,Xjp⟩,⟨(R (R (R Xfk u3 3) u33 33) u51 51),(R (R XBU u71 71) u116 116),(R (R (R Xfk u3 3) u33 33) u51 51),(R (R (R Xfk u3 3) u33 33) u51 51)⟩,Xml,XBV⟩,⟨⟨(R (R (R Xfl u66 66) u81 81) u114 114),(R XBW u116 116),(R (R (R Xfl u66 66) u81 81) u114 114),(R (R (R Xfl u66 66) u81 81) u114 114)⟩,⟨(R Xfm u34 34),XBX,(R Xfm u34 34),(R Xfm u34 34)⟩,(R u112 (R u96 Xmm 96) 112),XBY⟩,⟨⟨(R u96 Xfn 96),(R XBZ u118 118),(R u96 Xfn 96),(R u96 Xfn 96)⟩,⟨(R u48 Xfo 48),(R (R XCa u89 89) u99 99),(R u48 Xfo 48),(R u48 Xfo 48)⟩,Xmn,XCb⟩⟩,⟨⟨⟨Xjq,XCc,Xjq,Xjq⟩,⟨(R u96 Xfp 96),(R XCd u89 89),(R u96 Xfp 96),(R u96 Xfp 96)⟩,(R u50 Xmo 50),XCe⟩,⟨⟨(R u11 (R Xfq u3 3) 11),(R XCf u118 118),(R u11 (R Xfq u3 3) 11),(R u11 (R Xfq u3 3) 11)⟩,⟨(R (R Xfr u69 69) u97 97),(R (R (R XCg u71 71) u89 89) u118 118),(R (R Xfr u69 69) u97 97),(R (R Xfr u69 69) u97 97)⟩,Xmp,XCh⟩,⟨⟨(R u83 Xfs 83),(R XCi u89 89),(R u83 Xfs 83),(R u83 Xfs 83)⟩,⟨(R u11 Xft 11),(R XCj u118 118),(R u11 Xft 11),(R u11 Xft 11)⟩,Xci,XCk⟩,⟨⟨Xfu,(R (R XCl u68 68) u71 71),Xfu,Xfu⟩,⟨(R u48 Xfv 48),(R (R XCm u89 89) u118 118),(R u48 Xfv 48),(R u48 Xfv 48)⟩,Xmq,XCn⟩⟩,⟨⟨⟨Xjr,XCo,Xjr,Xjr⟩,⟨(R u96 Xfw 96),XCp,(R u96 Xfw 96),(R u96 Xfw 96)⟩,Xmr,XCq⟩,⟨⟨(R u77 (R (R Xfx u69 69) u73 73) 77),(R (R XCr u71 71) u116 116),(R u77 (R (R Xfx u69 69) u73 73) 77),(R u77 (R (R Xfx u69 69) u73 73) 77)⟩,⟨Xfy,(R (R XCs u71 71) u116 116),Xfy,Xfy⟩,Xms,XCt⟩,⟨⟨Xfz,(R XCu u99 99),Xfz,Xfz⟩,⟨(R u48 XfA 48),XCv,(R u48 XfA 48),(R u48 XfA 48)⟩,Xmt,XCw⟩,⟨⟨(R u11 XfB 11),(R XCx u68 68),(R u11 XfB 11),(R u11 XfB 11)⟩,⟨(R u112 XfC 112),(R XCy u116 116),(R u112 XfC 112),(R u112 XfC 112)⟩,XCz,(zp true [22,35,55] [] 0 0 (by decide))⟩⟩,⟨⟨⟨(R u1 Xjs 1),XCA,(R u1 Xjs 1),(R u1 Xjs 1)⟩,⟨(R u96 XfD 96),XCB,(R u96 XfD 96),(R u96 XfD 96)⟩,Xmu,XCC⟩,⟨⟨(R XfE u13 13),XCD,(R XfE u13 13),(R XfE u13 13)⟩,⟨(R u112 XfF 112),XCE,(R u112 XfF 112),(R u112 XfF 112)⟩,Xmv,XCF⟩,⟨⟨XfG,XCG,XfG,XfG⟩,⟨XfH,XCH,XfH,XfH⟩,Xmw,XCI⟩,⟨⟨(R u96 XfI 96),(R (R XCJ u68 68) u99 99),(R u96 XfI 96),(R u96 XfI 96)⟩,⟨(R u113 XfJ 113),(R XCK u118 118),(R u113 XfJ 113),(R u113 XfJ 113)⟩,XCL,XCM⟩⟩⟩,⟨⟨⟨⟨Xjt,XCN,Xjt,Xjt⟩,⟨(R u32 XfK 32),(R XCO u68 68),(R u32 XfK 32),(R u32 XfK 32)⟩,(R u113 Xmx 113),XCP⟩,⟨⟨(R (R Xju u66 66) u73 73),(R XCQ u68 68),(R (R Xju u66 66) u73 73),(R (R Xju u66 66) u73 73)⟩,⟨XfL,(R XCR u71 71),XfL,XfL⟩,Xmy,XCS⟩,⟨⟨(R u83 XfM 83),XCT,(R u83 XfM 83),(R u83 XfM 83)⟩,⟨XfN,(R XCU u118 118),XfN,XfN⟩,Xmz,XCV⟩,⟨⟨(R u96 XfO 96),XCW,(R u96 XfO 96),(R u96 XfO 96)⟩,⟨(R u48 XfP 48),(R (R (zp false [24,34,60] [] 0 0 (by decide)) u89 89) u99 99),(R u48 XfP 48),(R u48 XfP 48)⟩,XmA,XCX⟩⟩,⟨⟨⟨XnY,(zp true [35,38,59] [] 0 0 (by decide)),XnY,XnY⟩,⟨(R u96 XfQ 96),XCY,(R u96 XfQ 96),(R u96 XfQ 96)⟩,XmB,XCZ⟩,⟨⟨(R (R XfR u68 68) u75 75),(R XDa u71 71),(R (R XfR u68 68) u75 75),(R (R XfR u68 68) u75 75)⟩,⟨(R XfS u34 34),(R (R (R XDb u71 71) u99 99) u116 116),(R XfS u34 34),(R XfS u34 34)⟩,XmC,XDc⟩,⟨⟨XfT,(R XDd u99 99),XfT,XfT⟩,⟨(R u11 XfU 11),(R XDe u89 89),(R u11 XfU 11),(R u11 XfU 11)⟩,XmD,XDf⟩,⟨⟨XfV,(R (R XDg u68 68) u71 71),XfV,XfV⟩,⟨(R u112 XfW 112),(R (R XDh u99 99) u116 116),(R u112 XfW 112),(R u112 XfW 112)⟩,XmE,XDi⟩⟩,⟨⟨⟨(R Xjv u3 3),XDj,(R Xjv u3 3),(R Xjv u3 3)⟩,⟨(R u96 XfX 96),(zp false [5,20,58] [] 0 0 (by decide)),(R u96 XfX 96),(R u96 XfX 96)⟩,XmF,XDk⟩,⟨⟨(R XfY u13 13),(R XDl u71 71),(R XfY u13 13),(R XfY u13 13)⟩,⟨(R (R XnZ u71 71) u99 99),(R (R XDm u71 71) u118 118),(R (R XnZ u71 71) u99 99),(R (R XnZ u71 71) u99 99)⟩,XmG,XDn⟩,⟨⟨XfZ,(R XDo u116 116),XfZ,XfZ⟩,⟨(R u112 Xga 112),XDp,(R u112 Xga 112),(R u112 Xga 112)⟩,XmH,XDq⟩,⟨⟨(R u83 Xgb 83),(R XDr u68 68),(R u83 Xgb 83),(R u83 Xgb 83)⟩,⟨(R u112 Xgc 112),(R XDs u116 116),(R u112 Xgc 112),(R u112 Xgc 112)⟩,XDt,XDu⟩⟩,⟨⟨⟨Xjw,(R XDv u71 71),Xjw,Xjw⟩,⟨(R u96 Xgd 96),(R XDw u116 116),(R u96 Xgd 96),(R u96 Xgd 96)⟩,XmI,XDx⟩,⟨⟨(R u48 (R u32 Xge 32) 48),(R XDy u118 118),(R u48 (R u32 Xge 32) 48),(R u48 (R u32 Xge 32) 48)⟩,⟨(R u112 Xgf 112),(R (R XDz u89 89) u99 99),(R u112 Xgf 112),(R u112 Xgf 112)⟩,XmJ,XDA⟩,⟨⟨(R u83 Xgg 83),XDB,(R u83 Xgg 83),(R u83 Xgg 83)⟩,⟨(R u77 Xgh 77),(R (R XDC u89 89) u116 116),(R u77 Xgh 77),(R u77 Xgh 77)⟩,XmK,XDD⟩,⟨⟨(R u96 Xgi 96),(R (R XDE u68 68) u99 99),(R u96 Xgi 96),(R u96 Xgi 96)⟩,⟨(R u50 (R u49 Xgj 49) 50),(R (R XDF u116 116) u118 118),(R u50 (R u49 Xgj 49) 50),(R u50 (R u49 Xgj 49) 50)⟩,XDG,XDH⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Xjx 1) u3 3) u17 17) u33 33),XDI,(R (R (R (R u1 Xjx 1) u3 3) u17 17) u33 33),(R (R (R (R u1 Xjx 1) u3 3) u17 17) u33 33)⟩,⟨(R u77 Xgk 77),(R (zp false [3,36,54] [] 0 0 (by decide)) u68 68),(R u77 Xgk 77),(R u77 Xgk 77)⟩,⟨(R u113 (R u83 Xgl 83) 113),(R XDJ u116 116),(R u113 (R u83 Xgl 83) 113),(R u113 (R u83 Xgl 83) 113)⟩,XDK⟩,⟨⟨Xjy,(R XDL u68 68),Xjy,Xjy⟩,⟨(R u98 Xgm 98),(zp false [5,57,58] [] 0 0 (by decide)),(R u98 Xgm 98),(R u98 Xgm 98)⟩,XmL,XDM⟩,⟨⟨(R u112 (R u96 Xgn 96) 112),(R XDN u89 89),(R u112 (R u96 Xgn 96) 112),(R u112 (R u96 Xgn 96) 112)⟩,⟨(R (R Xgo u33 33) u57 57),(R (R XDO u99 99) u116 116),(R (R Xgo u33 33) u57 57),(R (R Xgo u33 33) u57 57)⟩,(R u48 (R u32 XmM 32) 48),XDP⟩,⟨⟨(R u32 Xgp 32),(R XDQ u116 116),(R u32 Xgp 32),(R u32 Xgp 32)⟩,⟨Xgq,(R XDR u118 118),Xgq,Xgq⟩,XmN,XDS⟩⟩,⟨⟨⟨(R u1 Xjz 1),XDT,(R u1 Xjz 1),(R u1 Xjz 1)⟩,⟨(R u32 Xgr 32),(R (R XDU u71 71) u99 99),(R u32 Xgr 32),(R u32 Xgr 32)⟩,(R XmO u118 118),XDV⟩,⟨⟨(R u11 Xgs 11),(zp false [5,17] [63] 0 0 (by decide)),(R u11 Xgs 11),(R u11 Xgs 11)⟩,⟨(R (R Xgt u33 33) u53 53),(R XDW u71 71),(R (R Xgt u33 33) u53 53),(R (R Xgt u33 33) u53 53)⟩,XmP,XDX⟩,⟨⟨(R u83 Xgu 83),(R XDY u89 89),(R u83 Xgu 83),(R u83 Xgu 83)⟩,⟨(R u98 Xgv 98),(zp false [9,54,58] [] 0 0 (by decide)),(R u98 Xgv 98),(R u98 Xgv 98)⟩,XmQ,XDZ⟩,⟨⟨(R (R Xgw u17 17) u57 57),(R (R XEa u68 68) u89 89),(R (R Xgw u17 17) u57 57),(R (R Xgw u17 17) u57 57)⟩,⟨(R u112 Xgx 112),(R (R XEb u89 89) u118 118),(R u112 Xgx 112),(R u112 Xgx 112)⟩,XmR,XEc⟩⟩,⟨⟨⟨(R (R XjA u66 66) u69 69),XEd,(R (R XjA u66 66) u69 69),(R (R XjA u66 66) u69 69)⟩,⟨(R u32 Xgy 32),XEe,(R u32 Xgy 32),(R u32 Xgy 32)⟩,(R (R XmS u51 51) u53 53),XEf⟩,⟨⟨(R u77 Xgz 77),(R (R XEg u71 71) u99 99),(R u77 Xgz 77),(R u77 Xgz 77)⟩,⟨(R u98 XgA 98),(R (R XEh u71 71) u118 118),(R u98 XgA 98),(R u98 XgA 98)⟩,(R (R (zl 60 0 [61,62,56,52,28] (by decide)) u53 53) u57 57),XEi⟩,⟨⟨XgB,(R (R XEj u99 99) u118 118),XgB,XgB⟩,⟨(R (R XgC u75 75) u99 99),(R XEk u89 89),(R (R XgC u75 75) u99 99),(R (R XgC u75 75) u99 99)⟩,XmT,XEl⟩,⟨⟨XgD,(R (R XEm u68 68) u71 71),XgD,XgD⟩,⟨(R u112 XgE 112),(R (R XEn u99 99) u116 116),(R u112 XgE 112),(R u112 XgE 112)⟩,(zb 44 3 (by decide)),XEo⟩⟩,⟨⟨⟨XjB,XEp,XjB,XjB⟩,⟨(R u96 XgF 96),(R XEq u99 99),(R u96 XgF 96),(R u96 XgF 96)⟩,(R u113 XmU 113),XEr⟩,⟨⟨(R u77 XgG 77),(R XEs u71 71),(R u77 XgG 77),(R u77 XgG 77)⟩,⟨(R u48 XgH 48),XEt,(R u48 XgH 48),(R u48 XgH 48)⟩,XmV,XEu⟩,⟨⟨XgI,XEv,XgI,XgI⟩,⟨(R u112 XgJ 112),(R XEw u116 116),(R u112 XgJ 112),(R u112 XgJ 112)⟩,XmW,XEx⟩,⟨⟨(R u32 XgK 32),(R XEy u68 68),(R u32 XgK 32),(R u32 XgK 32)⟩,⟨(R u112 XgL 112),XEz,(R u112 XgL 112),(R u112 XgL 112)⟩,(zb 59 0 (by decide)),XEA⟩⟩⟩,⟨⟨⟨⟨(R u1 XjC 1),XEB,(R u1 XjC 1),(R u1 XjC 1)⟩,⟨XgM,(R (R (R XEC u68 68) u116 116) u118 118),XgM,XgM⟩,⟨(R u50 XgN 50),(R XED u118 118),(R u50 XgN 50),(R u50 XgN 50)⟩,XEE⟩,⟨⟨XjD,(R (zp false [3,40] [15] 0 0 (by decide)) u68 68),XjD,XjD⟩,⟨(R (R u98 (R (R XgO u66 66) u97 97) 98) u114 114),(R (R (zp false [6,9,34] [] 0 0 (by decide)) u71 71) u99 99),(R (R u98 (R (R XgO u66 66) u97 97) 98) u114 114),(R (R u98 (R (R XgO u66 66) u97 97) 98) u114 114)⟩,(R XmX u114 114),XEF⟩,⟨⟨(R u50 XgP 50),XEG,(R u50 XgP 50),(R u50 XgP 50)⟩,⟨(R (R XgQ u73 73) u97 97),(R (zp false [9,34,60] [] 0 0 (by decide)) u99 99),(R (R XgQ u73 73) u97 97),(R (R XgQ u73 73) u97 97)⟩,(R u112 (R u96 XmY 96) 112),XEH⟩,⟨⟨(R u32 XgR 32),(R XEI u118 118),(R u32 XgR 32),(R u32 XgR 32)⟩,⟨XgS,(R XEJ u116 116),XgS,XgS⟩,XmZ,(zp true [19,38,55] [] 0 0 (by decide))⟩⟩,⟨⟨⟨(R u1 XjE 1),XEK,(R u1 XjE 1),(R u1 XjE 1)⟩,⟨(R u96 XgT 96),(R (R XEL u71 71) u118 118),(R u96 XgT 96),(R u96 XgT 96)⟩,Xna,XEM⟩,⟨⟨(R u11 (R XgU u3 3) 11),XEN,(R u11 (R XgU u3 3) 11),(R u11 (R XgU u3 3) 11)⟩,⟨XgV,(R (R XEO u71 71) u89 89),XgV,XgV⟩,Xnb,XEP⟩,⟨⟨XgW,(R (R XEQ u89 89) u116 116),XgW,XgW⟩,⟨(R u98 XgX 98),XER,(R u98 XgX 98),(R u98 XgX 98)⟩,XaD,XES⟩,⟨⟨XgY,(R XET u68 68),XgY,XgY⟩,⟨(R u112 XgZ 112),(R (R (R XEU u89 89) u116 116) u118 118),(R u112 XgZ 112),(R u112 XgZ 112)⟩,Xnc,XEV⟩⟩,⟨⟨⟨(R XjF u66 66),XEW,(R XjF u66 66),(R XjF u66 66)⟩,⟨(R u96 Xha 96),XEX,(R u96 Xha 96),(R u96 Xha 96)⟩,Xnd,XEY⟩,⟨⟨(R u77 (R (R Xhb u69 69) u73 73) 77),(R XEZ u71 71),(R u77 (R (R Xhb u69 69) u73 73) 77),(R u77 (R (R Xhb u69 69) u73 73) 77)⟩,⟨Xhc,(R (zp false [6,40,54] [] 0 0 (by decide)) u71 71),Xhc,Xhc⟩,Xne,XFa⟩,⟨⟨(R (R Xhd u69 69) u81 81),(R XFb u99 99),(R (R Xhd u69 69) u81 81),(R (R Xhd u69 69) u81 81)⟩,⟨Xhe,(R XFc u116 116),Xhe,Xhe⟩,Xnf,XFd⟩,⟨⟨Xhf,(R XFe u68 68),Xhf,Xhf⟩,⟨(R u112 Xhg 112),(R (R XFf u99 99) u118 118),(R u112 Xhg 112),(R u112 Xhg 112)⟩,Xng,XFg⟩⟩,⟨⟨⟨(R XjG u68 68),XFh,(R XjG u68 68),(R XjG u68 68)⟩,⟨(R u96 Xhh 96),(R (zp false [5,36,53] [] 0 0 (by decide)) u118 118),(R u96 Xhh 96),(R u96 Xhh 96)⟩,(R u113 Xnh 113),XFi⟩,⟨⟨Xhi,XFj,Xhi,Xhi⟩,⟨(R u112 Xhj 112),XFk,(R u112 Xhj 112),(R u112 Xhj 112)⟩,Xni,XFl⟩,⟨⟨(R Xhk u118 118),(R XFm u116 116),(R Xhk u118 118),(R Xhk u118 118)⟩,⟨(R u112 Xhl 112),(R XFn u118 118),(R u112 Xhl 112),(R u112 Xhl 112)⟩,Xnj,XFo⟩,⟨⟨(R u96 Xhm 96),(R (R XFp u68 68) u89 89),(R u96 Xhm 96),(R u96 Xhm 96)⟩,⟨(R u112 Xhn 112),(R XFq u116 116),(R u112 Xhn 112),(R u112 Xhn 112)⟩,XFr,XFs⟩⟩⟩,⟨⟨⟨⟨XjH,XFt,XjH,XjH⟩,⟨Xho,(R (R XFu u68 68) u118 118),Xho,Xho⟩,⟨Xhp,XFv,Xhp,Xhp⟩,XFw⟩,⟨⟨XjI,(R (R XFx u68 68) u116 116),XjI,XjI⟩,⟨(R (R (R Xhq u3 3) u33 33) u51 51),(R XFy u71 71),(R (R (R Xhq u3 3) u33 33) u51 51),(R (R (R Xhq u3 3) u33 33) u51 51)⟩,Xnk,XFz⟩,⟨⟨(R (R (R Xhr u66 66) u81 81) u114 114),(R XFA u118 118),(R (R (R Xhr u66 66) u81 81) u114 114),(R (R (R Xhr u66 66) u81 81) u114 114)⟩,⟨(R Xhs u34 34),XFB,(R Xhs u34 34),(R Xhs u34 34)⟩,Xnl,XFC⟩,⟨⟨(R u96 Xht 96),XFD,(R u96 Xht 96),(R u96 Xht 96)⟩,⟨(R u48 Xhu 48),(R (R (R XFE u89 89) u99 99) u116 116),(R u48 Xhu 48),(R u48 Xhu 48)⟩,Xnm,XFF⟩⟩,⟨⟨⟨XjJ,XFG,XjJ,XjJ⟩,⟨(R u96 Xhv 96),XFH,(R u96 Xhv 96),(R u96 Xhv 96)⟩,(R u50 Xnn 50),XFI⟩,⟨⟨(R u11 Xhw 11),(R XFJ u118 118),(R u11 Xhw 11),(R u11 Xhw 11)⟩,⟨(R (R Xhx u69 69) u97 97),(R (R (zp false [6,24,54] [] 0 0 (by decide)) u71 71) u89 89),(R (R Xhx u69 69) u97 97),(R (R Xhx u69 69) u97 97)⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u116 116),XFK⟩,⟨⟨(R u83 Xhy 83),(R XFL u89 89),(R u83 Xhy 83),(R u83 Xhy 83)⟩,⟨(R u11 Xhz 11),XFM,(R u11 Xhz 11),(R u11 Xhz 11)⟩,Xno,XFN⟩,⟨⟨XhA,(R (R XFO u68 68) u71 71),XhA,XhA⟩,⟨(R u48 XhB 48),(R (R XFP u89 89) u118 118),(R u48 XhB 48),(R u48 XhB 48)⟩,Xnp,XFQ⟩⟩,⟨⟨⟨XjK,XFR,XjK,XjK⟩,⟨(R u96 XhC 96),(R XFS u116 116),(R u96 XhC 96),(R u96 XhC 96)⟩,Xnq,XFT⟩,⟨⟨(R u77 (R (R XhD u69 69) u73 73) 77),(R (R XFU u71 71) u118 118),(R u77 (R (R XhD u69 69) u73 73) 77),(R u77 (R (R XhD u69 69) u73 73) 77)⟩,⟨XhE,(R (R XFV u71 71) u116 116),XhE,XhE⟩,Xnr,XFW⟩,⟨⟨XhF,(R XFX u99 99),XhF,XhF⟩,⟨(R u48 XhG 48),XFY,(R u48 XhG 48),(R u48 XhG 48)⟩,Xns,XFZ⟩,⟨⟨(R u11 XhH 11),(R XGa u68 68),(R u11 XhH 11),(R u11 XhH 11)⟩,⟨(R u112 XhI 112),XGb,(R u112 XhI 112),(R u112 XhI 112)⟩,XGc,XGd⟩⟩,⟨⟨⟨(R u11 (R u1 XjL 1) 11),XGe,(R u11 (R u1 XjL 1) 11),(R u11 (R u1 XjL 1) 11)⟩,⟨(R u96 XhJ 96),XGf,(R u96 XhJ 96),(R u96 XhJ 96)⟩,Xnt,XGg⟩,⟨⟨(R u77 Xoa 77),XGh,(R u77 Xoa 77),(R u77 Xoa 77)⟩,⟨(R u112 XhK 112),(R XGi u116 116),(R u112 XhK 112),(R u112 XhK 112)⟩,Xnu,XGj⟩,⟨⟨Xob,XGk,Xob,Xob⟩,⟨Xoc,XGl,Xoc,Xoc⟩,Xnv,XGm⟩,⟨⟨(R u96 XhL 96),(R (R (R XGn u68 68) u99 99) u116 116),(R u96 XhL 96),(R u96 XhL 96)⟩,⟨(R (R u113 (R (R XhM u81 81) u97 97) 113) u114 114),(R XGo u118 118),(R (R u113 (R (R XhM u81 81) u97 97) 113) u114 114),(R (R u113 (R (R XhM u81 81) u97 97) 113) u114 114)⟩,XGp,XGq⟩⟩⟩,⟨⟨⟨⟨XjM,XGr,XjM,XjM⟩,⟨(R u32 XhN 32),(R (zp false [3,54,60] [] 0 0 (by decide)) u68 68),(R u32 XhN 32),(R u32 XhN 32)⟩,(R u113 Xnw 113),XGs⟩,⟨⟨(R (R XjN u66 66) u73 73),(R XGt u71 71),(R (R XjN u66 66) u73 73),(R (R XjN u66 66) u73 73)⟩,⟨(R XhO u34 34),(R (R XGu u71 71) u116 116),(R XhO u34 34),(R XhO u34 34)⟩,(R (R Xnx u51 51) u57 57),XGv⟩,⟨⟨(R u83 (R u67 Xod 67) 83),XGw,(R u83 (R u67 Xod 67) 83),(R u83 (R u67 Xod 67) 83)⟩,⟨(R u98 XhP 98),(zp false [9,40,54] [] 0 0 (by decide)),(R u98 XhP 98),(R u98 XhP 98)⟩,XcF,XGx⟩,⟨⟨(R u96 XhQ 96),XGy,(R u96 XhQ 96),(R u96 XhQ 96)⟩,⟨(R u48 XhR 48),(R XGz u89 89),(R u48 XhR 48),(R u48 XhR 48)⟩,Xny,XGA⟩⟩,⟨⟨⟨Xoe,XGB,Xoe,Xoe⟩,⟨(R u96 XhS 96),XGC,(R u96 XhS 96),(R u96 XhS 96)⟩,Xnz,XGD⟩,⟨⟨(R (R XhT u68 68) u75 75),(R XGE u71 71),(R (R XhT u68 68) u75 75),(R (R XhT u68 68) u75 75)⟩,⟨(R u98 XhU 98),(R (R (R XGF u71 71) u99 99) u118 118),(R u98 XhU 98),(R u98 XhU 98)⟩,XnA,XGG⟩,⟨⟨(R (R XhV u17 17) u53 53),(R XGH u99 99),(R (R XhV u17 17) u53 53),(R (R XhV u17 17) u53 53)⟩,⟨(R u11 XhW 11),(R (R XGI u89 89) u116 116),(R u11 XhW 11),(R u11 XhW 11)⟩,XnB,XGJ⟩,⟨⟨XhX,(R (R (zp false [3,6,40] [] 0 0 (by decide)) u68 68) u71 71),XhX,XhX⟩,⟨(R u112 XhY 112),(R (R XGK u99 99) u118 118),(R u112 XhY 112),(R u112 XhY 112)⟩,XnC,XGL⟩⟩,⟨⟨⟨XjO,XGM,XjO,XjO⟩,⟨(R u96 XhZ 96),(R XGN u99 99),(R u96 XhZ 96),(R u96 XhZ 96)⟩,XnD,XGO⟩,⟨⟨(R Xia u13 13),(R XGP u71 71),(R Xia u13 13),(R Xia u13 13)⟩,⟨(R Xib u71 71),(R (R XGQ u71 71) u118 118),(R Xib u71 71),(R Xib u71 71)⟩,XnE,XGR⟩,⟨⟨Xic,(R XGS u118 118),Xic,Xic⟩,⟨(R u112 Xid 112),XGT,(R u112 Xid 112),(R u112 Xid 112)⟩,XnF,XGU⟩,⟨⟨(R (R Xie u75 75) u89 89),(R XGV u68 68),(R (R Xie u75 75) u89 89),(R (R Xie u75 75) u89 89)⟩,⟨(R u112 Xif 112),(R XGW u116 116),(R u112 Xif 112),(R u112 Xif 112)⟩,XGX,XGY⟩⟩,⟨⟨⟨XjP,(R XGZ u68 68),XjP,XjP⟩,⟨(R u96 Xig 96),(R XHa u118 118),(R u96 Xig 96),(R u96 Xig 96)⟩,(zu 57 0 [61,41,25] (by decide)),XHb⟩,⟨⟨(R u48 (R u32 Xih 32) 48),(R XHc u99 99),(R u48 (R u32 Xih 32) 48),(R u48 (R u32 Xih 32) 48)⟩,⟨Xii,(R XHd u89 89),Xii,Xii⟩,(zu 62 1 [58,46,30] (by decide)),XHe⟩,⟨⟨(R u83 Xij 83),(R (R XHf u116 116) u118 118),(R u83 Xij 83),(R u83 Xij 83)⟩,⟨(R u77 Xik 77),(R (R XHg u89 89) u118 118),(R u77 Xik 77),(R u77 Xik 77)⟩,XnG,XHh⟩,⟨⟨Xil,(R (R XHi u68 68) u99 99),Xil,Xil⟩,⟨(R u50 (R u49 Xim 49) 50),(R (R XHj u116 116) u118 118),(R u50 (R u49 Xim 49) 50),(R u50 (R u49 Xim 49) 50)⟩,XcR,XHk⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p18270 ok18270)
  · have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
    have u19 := (R u83 (zs 18 (by decide)) 83)
    have u81 := (R u113 (R u83 (R u65 (zu 16 1 [18,0,48] (by decide)) 65) 83) 113)
    have u97 := (R u113 (R u98 (R u65 (zu 32 1 [33,48,0] (by decide)) 65) 98) 113)
    have good : Claims4 f s38142 := ⟨⟨⟨⟨⟨⟨(R u1 XHl 1),(zb 53 0 (by decide)),(R Xzv u89 89),(R u1 XHl 1)⟩,⟨(R u83 Xhy 83),(zp true [13,35,55] [] 0 0 (by decide)),(R u83 Xhy 83),(R u83 Xhy 83)⟩,⟨(R XfS u34 34),XEW,(R XfS u34 34),(R XfS u34 34)⟩,⟨XlH,(R XxF u116 116),XlH,XlH⟩⟩,⟨⟨XjJ,(zp true [7,14,28] [] 0 0 (by decide)),(R (zp false [20,51,58] [] 0 0 (by decide)) u116 116),XjJ⟩,⟨(R u96 Xdm 96),XxQ,(R u96 Xdm 96),(R u96 Xdm 96)⟩,⟨Xbg,(zp false [3,60] [63] 0 1 (by decide)),Xbg,Xbg⟩,⟨Xof,(zp false [3,40,58] [] 0 0 (by decide)),Xof,Xof⟩⟩,⟨⟨Xjw,XvS,(R Xvr u116 116),Xjw⟩,⟨(R Xcg u13 13),(zp true [21,42,62] [] 0 0 (by decide)),(R Xcg u13 13),(R Xcg u13 13)⟩,⟨(R u77 Xak 77),Xwg,(R u77 Xak 77),(R u77 Xak 77)⟩,⟨(R u112 (R u96 Xlq 96) 112),(R XBE u116 116),(R u112 (R u96 Xlq 96) 112),(R u112 (R u96 Xlq 96) 112)⟩⟩,⟨⟨(R u77 Xog 77),XDc,(R u77 Xog 77),(R u77 Xog 77)⟩,⟨(R u96 XdB 96),Xwq,(R u96 XdB 96),(R u96 XdB 96)⟩,⟨(R u112 Xfh 112),(R XAB u116 116),(R u112 Xfh 112),(R u112 Xfh 112)⟩,⟨Xko,(R XzE u116 116),Xko,Xko⟩⟩⟩,⟨⟨⟨(R u11 (R u1 XHm 1) 11),(zb 58 5 (by decide)),XBy,(R u11 (R u1 XHm 1) 11)⟩,⟨(R Xhd u81 81),XAr,(R Xhd u81 81),(R Xhd u81 81)⟩,⟨Xoh,(zp true [41,59,61] [] 0 0 (by decide)),Xoh,Xoh⟩,⟨(R u113 Xlm 113),Xuj,(R u113 Xlm 113),(R u113 Xlm 113)⟩⟩,⟨⟨(R XiR u66 66),(zp true [7,22,37] [] 0 0 (by decide)),(R (zp false [24,36,58] [] 0 0 (by decide)) u89 89),(R XiR u66 66)⟩,⟨Xbo,XFo,Xbo,Xbo⟩,⟨Xds,(R Xyu u116 116),Xds,Xds⟩,⟨Xoi,(R XAl u89 89),Xoi,Xoi⟩⟩,⟨⟨Xiz,Xwf,(R (zp false [51,54,60] [] 0 0 (by decide)) u116 116),Xiz⟩,⟨(R u32 Xal 32),Xul,(R u32 Xal 32),(R u32 Xal 32)⟩,⟨(R u48 XdL 48),XsO,(R u48 XdL 48),(R u48 XdL 48)⟩,⟨Xad,(R XsM u118 118),Xad,Xad⟩⟩,⟨⟨(R u77 Xoj 77),XFW,(R u77 Xoj 77),(R u77 Xoj 77)⟩,⟨(R (R Xbe u33 33) u51 51),Xyg,(R (R Xbe u33 33) u51 51),(R (R Xbe u33 33) u51 51)⟩,⟨(R u113 (R u83 XaF 83) 113),XAN,(R u113 (R u83 XaF 83) 113),(R u113 (R u83 XaF 83) 113)⟩,⟨XjS,(R XyT u89 89),XjS,XjS⟩⟩⟩,⟨⟨⟨XiK,XsK,(R Xus u116 116),XiK⟩,⟨Xdd,XvM,Xdd,Xdd⟩,⟨(R u48 Xok 48),XGe,(R u48 Xok 48),(R u48 Xok 48)⟩,⟨XlN,XGV,XlN,XlN⟩⟩,⟨⟨XHn,(zp true [7,37,62] [] 0 0 (by decide)),(R XvO u116 116),XHn⟩,⟨(R XeZ u89 89),XBf,(R XeZ u89 89),(R XeZ u89 89)⟩,⟨(R Xol u75 75),Xtj,(R Xol u75 75),(R Xol u75 75)⟩,⟨Xla,XCY,Xla,Xla⟩⟩,⟨⟨(R u11 Xom 11),XuE,(R u11 Xom 11),(R u11 Xom 11)⟩,⟨Xar,XtC,Xar,Xar⟩,⟨(R u48 XhB 48),(R Xyl u116 116),(R u48 XhB 48),(R u48 XhB 48)⟩,⟨Xon,XCR,Xon,Xon⟩⟩,⟨⟨(R u48 (R u32 Xih 32) 48),(zp true [11,44,59] [] 0 0 (by decide)),(R u48 (R u32 Xih 32) 48),(R u48 (R u32 Xih 32) 48)⟩,⟨Xoo,(zp true [28,44,55] [] 0 0 (by decide)),Xoo,Xoo⟩,⟨(R u113 XlQ 113),XzS,(R u113 XlQ 113),(R u113 XlQ 113)⟩,⟨XmA,XBb,XmA,XmA⟩⟩⟩,⟨⟨⟨(R u65 XHo 65),(zp true [7,11,55] [] 0 0 (by decide)),(R XsS u116 116),(R u65 XHo 65)⟩,⟨(R u83 Xij 83),(zp true [14,38,44] [] 0 0 (by decide)),(R u83 Xij 83),(R u83 Xij 83)⟩,⟨Xii,XDL,Xii,Xii⟩,⟨Xop,(R (zp false [3,24,54] [] 0 0 (by decide)) u89 89),Xop,Xop⟩⟩,⟨⟨XHp,XGD,(R (zp false [36,40,53] [] 0 0 (by decide)) u118 118),XHp⟩,⟨(R u32 Xoq 32),XEc,(R u32 Xoq 32),(R u32 Xoq 32)⟩,⟨(R u112 XeE 112),XGP,(R u112 XeE 112),(R u112 XeE 112)⟩,⟨Xnu,(R XvR u118 118),Xnu,Xnu⟩⟩,⟨⟨(R Xas u75 75),(zp true [11,25,41] [] 0 0 (by decide)),(R Xas u75 75),(R Xas u75 75)⟩,⟨(R u96 XbS 96),(zp true [25,37,62] [] 0 0 (by decide)),(R u96 XbS 96),(R u96 XbS 96)⟩,⟨(R u112 Xhg 112),(R XxC u89 89),(R u112 Xhg 112),(R u112 Xhg 112)⟩,⟨Xmt,Xzs,Xmt,Xmt⟩⟩,⟨⟨(R (R (R Xhr u66 66) u81 81) u114 114),(zp true [13,19,22] [] 0 0 (by decide)),(R (R (R Xhr u66 66) u81 81) u114 114),(R (R (R Xhr u66 66) u81 81) u114 114)⟩,⟨XcP,(zp true [35,55,61] [] 0 0 (by decide)),XcP,XcP⟩,⟨XkV,(R XBZ u118 118),XkV,XkV⟩,⟨XlG,(R (zp false [9,51,60] [] 0 0 (by decide)) u116 116),XlG,XlG⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 XHq 1),XGc,(R (zp false [17,24,54] [] 0 0 (by decide)) u89 89),(R u1 XHq 1)⟩,⟨(R XbO u116 116),(zp true [13,37,62] [] 0 0 (by decide)),(R XbO u116 116),(R XbO u116 116)⟩,⟨(R u98 Xcu 98),XFR,(R u98 Xcu 98),(R u98 Xcu 98)⟩,⟨Xor,XuT,Xor,Xor⟩⟩,⟨⟨Xir,XCP,(R Xyp u118 118),Xir⟩,⟨(R u96 XbJ 96),XCw,(R u96 XbJ 96),(R u96 XbJ 96)⟩,⟨(R u98 XbI 98),(zp false [5,9] [63] 0 0 (by decide)),(R u98 XbI 98),(R u98 XbI 98)⟩,⟨(R Xos u116 116),(R Xuz u116 116),(R Xos u116 116),(R Xos u116 116)⟩⟩,⟨⟨Xje,Xtu,(R (zp false [40,53,60] [] 0 0 (by decide)) u118 118),Xje⟩,⟨XaE,(zp true [21,55,61] [] 0 0 (by decide)),XaE,XaE⟩,⟨Xgq,(R XDy u118 118),Xgq,Xgq⟩,⟨XbE,XCB,XbE,XbE⟩⟩,⟨⟨(R u77 Xot 77),(zp true [11,28,61] [] 0 0 (by decide)),(R u77 Xot 77),(R u77 Xot 77)⟩,⟨(R u96 Xea 96),(zp true [26,41,62] [] 0 0 (by decide)),(R u96 Xea 96),(R u96 Xea 96)⟩,⟨(R u113 XfJ 113),XBx,(R u113 XfJ 113),(R u113 XfJ 113)⟩,⟨XkA,(R Xxd u118 118),XkA,XkA⟩⟩⟩,⟨⟨⟨(R u11 (R u1 XHr 1) 11),XBN,XyK,(R u11 (R u1 XHr 1) 11)⟩,⟨XhF,XBn,XhF,XhF⟩,⟨Xou,Xum,Xou,Xou⟩,⟨Xmu,(zp false [3,9,36] [] 0 0 (by decide)),Xmu,Xmu⟩⟩,⟨⟨XHs,(zp true [7,22,62] [] 0 0 (by decide)),(R XxG u89 89),XHs⟩,⟨XhA,XGm,XhA,XhA⟩,⟨(R u11 XdQ 11),(zp false [5,54] [15] 1 0 (by decide)),(R u11 XdQ 11),(R u11 XdQ 11)⟩,⟨Xkv,(R XBh u116 116),Xkv,Xkv⟩⟩,⟨⟨(R XiE u66 66),XsN,(R Xxn u118 118),(R XiE u66 66)⟩,⟨(R u32 XaJ 32),XyO,(R u32 XaJ 32),(R u32 XaJ 32)⟩,⟨(R u112 Xaq 112),(R (zp false [17,53] [15] 1 0 (by decide)) u118 118),(R u112 Xaq 112),(R u112 Xaq 112)⟩,⟨Xov,Xxp,Xov,Xov⟩⟩,⟨⟨(R u77 Xow 77),XGR,(R u77 Xow 77),(R u77 Xow 77)⟩,⟨(R (R XbG u33 33) u51 51),Xzc,(R (R XbG u33 33) u51 51),(R (R XbG u33 33) u51 51)⟩,⟨(R u50 XgN 50),Xur,(R u50 XgN 50),(R u50 XgN 50)⟩,⟨Xaa,(R Xwh u118 118),Xaa,Xaa⟩⟩⟩,⟨⟨⟨XHt,(zb 62 4 (by decide)),(R Xvo u118 118),XHt⟩,⟨(R XbA u118 118),Xzw,(R XbA u118 118),(R XbA u118 118)⟩,⟨(R u48 XgH 48),(zp false [40] [15,63] 0 1 (by decide)),(R u48 XgH 48),(R u48 XgH 48)⟩,⟨(R Xlc u114 114),(zp false [3,17,57] [] 0 0 (by decide)),(R Xlc u114 114),(R Xlc u114 114)⟩⟩,⟨⟨XHu,(zp true [7,55,59] [] 0 0 (by decide)),(zp false [34,40,58] [] 0 0 (by decide)),XHu⟩,⟨(R u11 Xox 11),XFF,(R u11 Xox 11),(R u11 Xox 11)⟩,⟨Xhe,XEg,Xhe,Xhe⟩,⟨Xoy,(zp false [5,17,34] [] 0 0 (by decide)),Xoy,Xoy⟩⟩,⟨⟨(R u11 XgU 11),Xvy,(R u11 XgU 11),(R u11 XgU 11)⟩,⟨(R u32 Xgy 32),XEA,(R u32 Xgy 32),(R u32 Xgy 32)⟩,⟨(R u48 XdS 48),(R XFA u118 118),(R u48 XdS 48),(R u48 XdS 48)⟩,⟨XmT,XwG,XmT,XmT⟩⟩,⟨⟨(R u112 (R u96 Xgn 96) 112),(zp true [11,55,61] [] 0 0 (by decide)),(R u112 (R u96 Xgn 96) 112),(R u112 (R u96 Xgn 96) 112)⟩,⟨(R u98 Xoz 98),(zp true [28,55,62] [] 0 0 (by decide)),(R u98 Xoz 98),(R u98 Xoz 98)⟩,⟨(R u50 Xmd 50),(R (R XHf u116 116) u118 118),(R u50 Xmd 50),(R u50 Xmd 50)⟩,⟨XkU,XBX,XkU,XkU⟩⟩⟩,⟨⟨⟨(R u77 (R u65 XHv 65) 77),(zp true [7,13,19] [] 0 0 (by decide)),(R XAi u116 116),(R u77 (R u65 XHv 65) 77)⟩,⟨XoA,(zp true [14,42,59] [] 0 0 (by decide)),XoA,XoA⟩,⟨(R (R Xcl u33 33) u57 57),XuC,(R (R Xcl u33 33) u57 57),(R (R Xcl u33 33) u57 57)⟩,⟨XoB,XzV,XoB,XoB⟩⟩,⟨⟨Xjn,XAx,(R (R Xwa u116 116) u118 118),Xjn⟩,⟨(R u96 Xfg 96),XEV,(R u96 Xfg 96),(R u96 Xfg 96)⟩,⟨(R u112 Xff 112),(zp false [6,60] [15] 1 0 (by decide)),(R u112 Xff 112),(R u112 Xff 112)⟩,⟨XoC,(R (R (zp false [5,24,51] [] 0 0 (by decide)) u89 89) u116 116),XoC,XoC⟩⟩,⟨⟨(R u77 XoD 77),(zp true [11,25,61] [] 0 0 (by decide)),(R u77 XoD 77),(R u77 XoD 77)⟩,⟨(R u96 XhZ 96),(zp true [25,44,61] [] 0 0 (by decide)),(R u96 XhZ 96),(R u96 XhZ 96)⟩,⟨(R u112 XhI 112),(R Xyx u89 89),(R u112 XhI 112),(R u112 XhI 112)⟩,⟨XoE,XwS,XoE,XoE⟩⟩,⟨⟨(R u83 Xgu 83),(zp true [13,21,37] [] 0 0 (by decide)),(R u83 Xgu 83),(R u83 Xgu 83)⟩,⟨XoF,(zp true [37,38,55] [] 0 0 (by decide)),XoF,XoF⟩,⟨(R (R Xkj u51 51) u53 53),XCW,(R (R Xkj u51 51) u53 53),(R (R Xkj u51 51) u53 53)⟩,⟨Xka,(R (zp false [9,53,60] [] 0 0 (by decide)) u118 118),Xka,Xka⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 XHw 65) u66 66) u67 67) u81 81) u97 97),XGX,(zp false [17,34,36] [] 0 0 (by decide)),(R (R (R (R (R u65 XHw 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R (R Xau u17 17) u53 53),(zp true [13,61,62] [] 0 0 (by decide)),(R (R Xau u17 17) u53 53),(R (R Xau u17 17) u53 53)⟩,⟨(R XaQ u118 118),XzA,(R XaQ u118 118),(R XaQ u118 118)⟩,⟨XnD,(zp false [3,6,20] [] 0 0 (by decide)),XnD,XnD⟩⟩,⟨⟨XHx,(zp true [7,21,26] [] 0 0 (by decide)),(R (R XvD u89 89) u118 118),XHx⟩,⟨(R u96 Xap 96),XDq,(R u96 Xap 96),(R u96 Xap 96)⟩,⟨(R u98 XhP 98),XtT,(R u98 XhP 98),(R u98 XhP 98)⟩,⟨XnA,(R XFu u118 118),XnA,XnA⟩⟩,⟨⟨XHy,Xun,(zp false [40,57,60] [] 0 0 (by decide)),XHy⟩,⟨(R u77 Xbc 77),(zp true [22,25,44] [] 0 0 (by decide)),(R u77 Xbc 77),(R u77 Xbc 77)⟩,⟨XgS,(zp false [9,57] [63] 0 1 (by decide)),XgS,XgS⟩,⟨XkT,(R (R Xwe u116 116) u118 118),XkT,XkT⟩⟩,⟨⟨XbT,Xuf,XbT,XbT⟩,⟨(R u96 Xcj 96),(zp true [26,42,61] [] 0 0 (by decide)),(R u96 Xcj 96),(R u96 Xcj 96)⟩,⟨(R u50 (R u49 Xgj 49) 50),XCu,(R u50 (R u49 Xgj 49) 50),(R u50 (R u49 Xgj 49) 50)⟩,⟨Xnv,XEt,Xnv,Xnv⟩⟩⟩,⟨⟨⟨XiD,Xza,(R XzH u118 118),XiD⟩,⟨Xic,Xyz,Xic,Xic⟩,⟨XoG,XBD,XoG,XoG⟩,⟨(R u50 XlK 50),XCx,(R u50 XlK 50),(R u50 XlK 50)⟩⟩,⟨⟨Xjr,XtS,(R (R (zp false [24,51,54] [] 0 0 (by decide)) u89 89) u116 116),Xjr⟩,⟨XfV,XHh,XfV,XfV⟩,⟨XoH,(zp false [5,58] [15] 1 0 (by decide)),XoH,XoH⟩,⟨Xnr,(R XCd u89 89),Xnr,Xnr⟩⟩,⟨⟨(R Xiq u66 66),XtJ,(R Xyi u118 118),(R Xiq u66 66)⟩,⟨(R u96 Xbj 96),(zp true [22,37,55] [] 0 0 (by decide)),(R u96 Xbj 96),(R u96 Xbj 96)⟩,⟨(R u112 XaN 112),(zp false [17,60] [63] 0 1 (by decide)),(R u112 XaN 112),(R u112 XaN 112)⟩,⟨XlF,(R XBU u116 116),XlF,XlF⟩⟩,⟨⟨(R u11 Xby 11),(zp true [11,41,44] [] 0 0 (by decide)),(R u11 Xby 11),(R u11 Xby 11)⟩,⟨(R XoI u97 97),XGr,(R XoI u97 97),(R XoI u97 97)⟩,⟨Xhp,(R XFm u116 116),Xhp,Xhp⟩,⟨Xkr,(R XHd u89 89),Xkr,Xkr⟩⟩⟩,⟨⟨⟨(R (R XHz u66 66) u67 67),XDK,(zp false [17,54,60] [] 0 0 (by decide)),(R (R XHz u66 66) u67 67)⟩,⟨XoJ,(zp true [14,28,42] [] 0 0 (by decide)),XoJ,XoJ⟩,⟨(R u112 Xhj 112),(zp false [58] [15,63] 0 1 (by decide)),(R u112 Xhj 112),(R u112 Xhj 112)⟩,⟨(R Xlp u114 114),(zp false [3,20,40] [] 0 0 (by decide)),(R Xlp u114 114),(R Xlp u114 114)⟩⟩,⟨⟨(R XHA u67 67),XCe,(R XEn u116 116),(R XHA u67 67)⟩,⟨(R u83 XdY 83),XGA,(R u83 XdY 83),(R u83 XdY 83)⟩,⟨(R u48 XhG 48),XEZ,(R u48 XhG 48),(R u48 XhG 48)⟩,⟨(R Xln u118 118),(R XxJ u118 118),(R Xln u118 118),(R Xln u118 118)⟩⟩,⟨⟨XoK,XGv,XoK,XoK⟩,⟨(R u32 XeU 32),(zp true [22,61,62] [] 0 0 (by decide)),(R u32 XeU 32),(R u32 XeU 32)⟩,⟨(R u112 XhY 112),Xzi,(R u112 XhY 112),(R u112 XhY 112)⟩,⟨XoL,(R XtU u116 116),XoL,XoL⟩⟩,⟨⟨(R u50 XoM 50),Xvm,(R u50 XoM 50),(R u50 XoM 50)⟩,⟨(R Xam u116 116),(zp true [35,38,42] [] 0 0 (by decide)),(R Xam u116 116),(R Xam u116 116)⟩,⟨(R u50 Xmo 50),(R XDQ u116 116),(R u50 Xmo 50),(R u50 Xmo 50)⟩,⟨XoN,(R Xzj u116 116),XoN,XoN⟩⟩⟩,⟨⟨⟨(R u77 (R u65 XHB 65) 77),(zp true [7,13,26] [] 0 0 (by decide)),(R Xxu u118 118),(R u77 (R u65 XHB 65) 77)⟩,⟨Xem,(zp true [14,55,62] [] 0 0 (by decide)),Xem,Xem⟩,⟨XoO,(R (zp false [3,53] [15] 1 0 (by decide)) u118 118),XoO,XoO⟩,⟨XlR,(R Xwr u116 116),XlR,XlR⟩⟩,⟨⟨(R u1 XiX 1),Xud,(R XGW u116 116),(R u1 XiX 1)⟩,⟨(R u96 XfI 96),(zp true [21,37,44] [] 0 0 (by decide)),(R u96 XfI 96),(R u96 XfI 96)⟩,⟨Xcd,XBG,Xcd,Xcd⟩,⟨XkP,XGN,XkP,XkP⟩⟩,⟨⟨(R u77 XoP 77),XEP,(R u77 XoP 77),(R u77 XoP 77)⟩,⟨(R u32 XoQ 32),Xwp,(R u32 XoQ 32),(R u32 XoQ 32)⟩,⟨(R u112 Xif 112),(R XvL u89 89),(R u112 Xif 112),(R u112 Xif 112)⟩,⟨XmH,(R XxM u116 116),XmH,XmH⟩⟩,⟨⟨(R u83 (R (R XoR u67 67) u81 81) 83),XAg,(R u83 (R (R XoR u67 67) u81 81) 83),(R u83 (R (R XoR u67 67) u81 81) 83)⟩,⟨(R Xdq u97 97),(zp true [37,42,61] [] 0 0 (by decide)),(R Xdq u97 97),(R Xdq u97 97)⟩,⟨XoS,XwL,XoS,XoS⟩,⟨Xll,XER,Xll,Xll⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 XjC 1),(zb 58 1 (by decide)),(zp false [17,34,54] [] 0 0 (by decide)),(R u1 XjC 1)⟩,⟨XaR,XCV,XaR,XaR⟩,⟨Xbs,(zp true [38,61,62] [] 0 0 (by decide)),Xbs,Xbs⟩,⟨(R XkZ u116 116),(R Xtp u116 116),(R XkZ u116 116),(R XkZ u116 116)⟩⟩,⟨⟨XiM,(zp true [7,21,59] [] 0 0 (by decide)),(R (R Xte u89 89) u116 116),XiM⟩,⟨(R (R XaM u17 17) u57 57),XEx,(R (R XaM u17 17) u57 57),(R (R XaM u17 17) u57 57)⟩,⟨(R u98 XcQ 98),Xxz,(R u98 XcQ 98),(R u98 XcQ 98)⟩,⟨(R (R XoT u53 53) u57 57),(zp false [3,58,60] [] 0 0 (by decide)),(R (R XoT u53 53) u57 57),(R (R XoT u53 53) u57 57)⟩⟩,⟨⟨XHC,Xvj,(R (R XsJ u116 116) u118 118),XHC⟩,⟨(R u32 XbF 32),Xtr,(R u32 XbF 32),(R u32 XbF 32)⟩,⟨(R u48 XoU 48),(zp false [9,60] [63] 0 1 (by decide)),(R u48 XoU 48),(R u48 XoU 48)⟩,⟨XcR,(R XDw u116 116),XcR,XcR⟩⟩,⟨⟨(R Xia u13 13),Xvb,(R Xia u13 13),(R Xia u13 13)⟩,⟨(R (R u98 (R (R XcI u66 66) u97 97) 98) u114 114),(zp true [26,59,61] [] 0 0 (by decide)),(R (R u98 (R (R XcI u66 66) u97 97) 98) u114 114),(R (R u98 (R (R XcI u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Xei 113),(R XDo u116 116),(R u113 Xei 113),(R u113 Xei 113)⟩,⟨XoV,(zp false [9,17,54] [] 0 0 (by decide)),XoV,XoV⟩⟩⟩,⟨⟨⟨XHD,XzX,Xtz,XHD⟩,⟨XoW,(zp true [14,22,62] [] 0 0 (by decide)),XoW,XoW⟩,⟨XbU,Xvh,XbU,XbU⟩,⟨XoX,(zp false [3,17,20] [] 0 0 (by decide)),XoX,XoX⟩⟩,⟨⟨XjK,Xxy,(R (R (zp false [24,53,54] [] 0 0 (by decide)) u89 89) u118 118),XjK⟩,⟨XoY,XDS,XoY,XoY⟩,⟨XoZ,XDa,XoZ,XoZ⟩,⟨XnE,(R XvG u116 116),XnE,XnE⟩⟩,⟨⟨(R u11 XaK 11),(zp true [11,21,55] [] 0 0 (by decide)),(R u11 XaK 11),(R u11 XaK 11)⟩,⟨(R u96 XbL 96),(zp true [22,38,59] [] 0 0 (by decide)),(R u96 XbL 96),(R u96 XbL 96)⟩,⟨(R u112 Xbp 112),XBa,(R u112 Xbp 112),(R u112 Xbp 112)⟩,⟨XnB,(zp false [6,17,20] [] 0 0 (by decide)),XnB,XnB⟩⟩,⟨⟨(R u77 Xpa 77),Xuq,(R u77 Xpa 77),(R u77 Xpa 77)⟩,⟨(R (R Xpb u67 67) u97 97),XDT,(R (R Xpb u67 67) u97 97),(R (R Xpb u67 67) u97 97)⟩,⟨(R u113 Xmx 113),XyV,(R u113 Xmx 113),(R u113 Xmx 113)⟩,⟨Xmn,(R (zp false [9,24,57] [] 0 0 (by decide)) u89 89),Xmn,Xmn⟩⟩⟩,⟨⟨⟨(R u1 XiQ 1),XtG,(R (zp false [20,24,36] [] 0 0 (by decide)) u89 89),(R u1 XiQ 1)⟩,⟨(R u83 Xpc 83),(zp true [14,37,55] [] 0 0 (by decide)),(R u83 Xpc 83),(R u83 Xpc 83)⟩,⟨(R u112 XhK 112),XsL,(R u112 XhK 112),(R u112 XhK 112)⟩,⟨XlB,(R (zp false [3,24,36] [] 0 0 (by decide)) u89 89),XlB,XlB⟩⟩,⟨⟨XiN,XCZ,(R XFf u118 118),XiN⟩,⟨(R u32 XcD 32),XwN,(R u32 XcD 32),(R u32 XcD 32)⟩,⟨(R u112 Xga 112),(R XFU u118 118),(R u112 Xga 112),(R u112 Xga 112)⟩,⟨Xpd,XuX,Xpd,Xpd⟩⟩,⟨⟨(R u11 Xpe 11),(zp true [11,25,28] [] 0 0 (by decide)),(R u11 Xpe 11),(R u11 Xpe 11)⟩,⟨(R u96 Xbq 96),(zp true [25,28,59] [] 0 0 (by decide)),(R u96 Xbq 96),(R u96 Xbq 96)⟩,⟨(R u112 XgE 112),(R XwI u89 89),(R u112 XgE 112),(R u112 XgE 112)⟩,⟨Xmg,(R XuO u89 89),Xmg,Xmg⟩⟩,⟨⟨(R Xpf u17 17),XGj,(R Xpf u17 17),(R Xpf u17 17)⟩,⟨(R Xpg u33 33),XwO,(R Xpg u33 33),(R Xpg u33 33)⟩,⟨(R Xph u53 53),(R XBd u118 118),(R Xph u53 53),(R Xph u53 53)⟩,⟨Xlu,(R (R Xtb u116 116) u118 118),Xlu,Xlu⟩⟩⟩,⟨⟨⟨XHE,(zp true [7,13,59] [] 0 0 (by decide)),(zp false [20,40,60] [] 0 0 (by decide)),XHE⟩,⟨(R u32 XeM 32),XEl,(R u32 XeM 32),(R u32 XeM 32)⟩,⟨(R XaH u97 97),(zp false [3,57] [15] 1 0 (by decide)),(R XaH u97 97),(R XaH u97 97)⟩,⟨Xme,(R XtE u116 116),Xme,Xme⟩⟩,⟨⟨(R u1 Xjc 1),XuY,(R (R Xuv u116 116) u118 118),(R u1 Xjc 1)⟩,⟨(R u96 Xgi 96),XCn,(R u96 Xgi 96),(R u96 Xgi 96)⟩,⟨(R u77 Xgh 77),XyS,(R u77 Xgh 77),(R u77 Xgh 77)⟩,⟨(R u48 (R u32 Xld 32) 48),XAI,(R u48 (R u32 Xld 32) 48),(R u48 (R u32 Xld 32) 48)⟩⟩,⟨⟨(R u77 Xpi 77),(zp true [11,26,55] [] 0 0 (by decide)),(R u77 Xpi 77),(R u77 Xpi 77)⟩,⟨(R u96 Xda 96),XHk,(R u96 Xda 96),(R u96 Xda 96)⟩,⟨(R u112 XeG 112),XGH,(R u112 XeG 112),(R u112 XeG 112)⟩,⟨Xlb,(R (R XyH u116 116) u118 118),Xlb,Xlb⟩⟩,⟨⟨Xbm,XDP,Xbm,Xbm⟩,⟨Xpj,(zp true [37,55,59] [] 0 0 (by decide)),Xpj,Xpj⟩,⟨Xlv,(R XEa u89 89),Xlv,Xlv⟩,⟨Xpk,(zp false [17,20,54] [] 0 0 (by decide)),Xpk,Xpk⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Xin 1),(zb 53 2 (by decide)),(R XDe u89 89),(R u1 Xin 1)⟩,⟨(R u83 Xpl 83),XBc,(R u83 Xpl 83),(R u83 Xpl 83)⟩,⟨(R u98 XhU 98),XuW,(R u98 XhU 98),(R u98 XhU 98)⟩,⟨XmF,(R XBo u118 118),XmF,XmF⟩⟩,⟨⟨XiF,XFw,(R (zp false [20,51,60] [] 0 0 (by decide)) u116 116),XiF⟩,⟨(R u96 Xfn 96),XBz,(R u96 Xfn 96),(R u96 Xfn 96)⟩,⟨Xdl,XGt,Xdl,Xdl⟩,⟨Xkt,(zp false [3,40,60] [] 0 0 (by decide)),Xkt,Xkt⟩⟩,⟨⟨XjP,XzC,(R XyZ u118 118),XjP⟩,⟨(R Xeh u13 13),(zp true [21,44,55] [] 0 0 (by decide)),(R Xeh u13 13),(R Xeh u13 13)⟩,⟨Xpm,(zp false [9,40] [63] 0 1 (by decide)),Xpm,Xpm⟩,⟨(R u112 (R u96 Xmm 96) 112),Xvi,(R u112 (R u96 Xmm 96) 112),(R u112 (R u96 Xmm 96) 112)⟩⟩,⟨⟨(R u77 Xpn 77),XGG,(R u77 Xpn 77),(R u77 Xpn 77)⟩,⟨(R u96 XfD 96),XzZ,(R u96 XfD 96),(R u96 XfD 96)⟩,⟨(R u112 Xhn 112),(R XEj u118 118),(R u112 Xhn 112),(R u112 Xhn 112)⟩,⟨Xlo,(R XDm u118 118),Xlo,Xlo⟩⟩⟩,⟨⟨⟨(R u1 XHF 1),Xuw,(R XFc u116 116),(R u1 XHF 1)⟩,⟨(R Xbt u81 81),XDZ,(R Xbt u81 81),(R Xbt u81 81)⟩,⟨Xpo,(zp true [41,61,62] [] 0 0 (by decide)),Xpo,Xpo⟩,⟨(R u113 Xmi 113),XxR,(R u113 Xmi 113),(R u113 Xmi 113)⟩⟩,⟨⟨(R Xjm u66 66),XAm,(R (R XAt u89 89) u116 116),(R Xjm u66 66)⟩,⟨Xdt,Xvp,Xdt,Xdt⟩,⟨(R u11 Xft 11),(R (zp false [5,51] [63] 0 1 (by decide)) u116 116),(R u11 Xft 11),(R u11 Xft 11)⟩,⟨Xpp,XDU,Xpp,Xpp⟩⟩,⟨⟨XiU,XzP,(R XDJ u116 116),XiU⟩,⟨(R u32 Xco 32),XBC,(R u32 Xco 32),(R u32 Xco 32)⟩,⟨(R u48 XfP 48),(zp false [17,40] [15] 1 0 (by decide)),(R u48 XfP 48),(R u48 XfP 48)⟩,⟨Xci,Xwu,Xci,Xci⟩⟩,⟨⟨(R u77 XgG 77),XvV,(R u77 XgG 77),(R u77 XgG 77)⟩,⟨(R Xdj u33 33),XBP,(R Xdj u33 33),(R Xdj u33 33)⟩,⟨(R u113 (R u83 Xpq 83) 113),XEv,(R u113 (R u83 Xpq 83) 113),(R u113 (R u83 Xpq 83) 113)⟩,⟨XkQ,(zp false [9,20,36] [] 0 0 (by decide)),XkQ,XkQ⟩⟩⟩,⟨⟨⟨Xjf,Xci,(R Xya u116 116),Xjf⟩,⟨Xfe,(zp true [14,26,28] [] 0 0 (by decide)),Xfe,Xfe⟩,⟨(R u48 Xpr 48),Xwd,(R u48 Xpr 48),(R u48 Xpr 48)⟩,⟨XmL,(R XtA u116 116),XmL,XmL⟩⟩,⟨⟨XHG,XuM,(R Xzy u118 118),XHG⟩,⟨Xhf,XuK,Xhf,Xhf⟩,⟨(R XaS u75 75),(zp false [6,20] [63] 0 1 (by decide)),(R XaS u75 75),(R XaS u75 75)⟩,⟨Xps,XGC,Xps,Xps⟩⟩,⟨⟨(R u11 Xpt 11),Xyk,(R u11 Xpt 11),(R u11 Xpt 11)⟩,⟨(R u32 Xcs 32),Xxk,(R u32 Xcs 32),(R u32 Xcs 32)⟩,⟨(R u48 XbR 48),(R XBW u116 116),(R u48 XbR 48),(R u48 XbR 48)⟩,⟨Xpu,(R XGu u116 116),Xpu,Xpu⟩⟩,⟨⟨(R u48 (R u32 Xah 32) 48),(zp true [11,44,61] [] 0 0 (by decide)),(R u48 (R u32 Xah 32) 48),(R u48 (R u32 Xah 32) 48)⟩,⟨Xpv,(zp true [28,44,59] [] 0 0 (by decide)),Xpv,Xpv⟩,⟨(R XmO u118 118),(zp false [40,60] [15] 1 0 (by decide)),(R XmO u118 118),(R XmO u118 118)⟩,⟨Xny,XuG,Xny,Xny⟩⟩⟩,⟨⟨⟨(R u77 (R u65 XHH 65) 77),(zp true [7,11,61] [] 0 0 (by decide)),(R XwA u118 118),(R u77 (R u65 XHH 65) 77)⟩,⟨(R u83 Xpw 83),(zp true [14,41,44] [] 0 0 (by decide)),(R u83 Xpw 83),(R u83 Xpw 83)⟩,⟨Xai,(R XtH u89 89),Xai,Xai⟩,⟨Xpx,XCJ,Xpx,Xpx⟩⟩,⟨⟨Xix,Xti,XGb,Xix⟩,⟨(R u32 Xpy 32),Xua,(R u32 Xpy 32),(R u32 Xpy 32)⟩,⟨(R u112 XgJ 112),Xtv,(R u112 XgJ 112),(R u112 XgJ 112)⟩,⟨Xpz,XzB,Xpz,Xpz⟩⟩,⟨⟨(R Xct u75 75),XtV,(R Xct u75 75),(R Xct u75 75)⟩,⟨(R u96 XpA 96),(zp true [25,41,61] [] 0 0 (by decide)),(R u96 XpA 96),(R u96 XpA 96)⟩,⟨(R u48 Xbw 48),(R (R XBl u89 89) u116 116),(R u48 Xbw 48),(R u48 Xbw 48)⟩,⟨XpB,(R XDb u116 116),XpB,XpB⟩⟩,⟨⟨(R u83 XbH 83),XzR,(R u83 XbH 83),(R u83 XbH 83)⟩,⟨XeQ,XAv,XeQ,XeQ⟩,⟨XlT,XFD,XlT,XlT⟩,⟨XmE,(R (zp false [9,53,54] [] 0 0 (by decide)) u118 118),XmE,XmE⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Xjd 1),Xwb,(R XwU u89 89),(R u1 Xjd 1)⟩,⟨XdP,Xyn,XdP,XdP⟩,⟨XpC,XvQ,XpC,XpC⟩,⟨XpD,XyA,XpD,XpD⟩⟩,⟨⟨XHI,(zp true [7,14,44] [] 0 0 (by decide)),(R (zp false [24,34,36] [] 0 0 (by decide)) u89 89),XHI⟩,⟨(R u96 XdK 96),XFZ,(R u96 XdK 96),(R u96 XdK 96)⟩,⟨(R u98 XdJ 98),XwF,(R u98 XdJ 98),(R u98 XdJ 98)⟩,⟨(R XkG u116 116),(R Xyh u116 116),(R XkG u116 116),(R XkG u116 116)⟩⟩,⟨⟨Xjy,Xxb,(zp false [40,54,57] [] 0 0 (by decide)),Xjy⟩,⟨(R u77 XcG 77),Xzz,(R u77 XcG 77),(R u77 XcG 77)⟩,⟨(R u77 XaI 77),(zp false [9,54] [15] 1 0 (by decide)),(R u77 XaI 77),(R u77 XaI 77)⟩,⟨Xmz,(zp false [5,40,57] [] 0 0 (by decide)),Xmz,Xmz⟩⟩,⟨⟨(R u77 Xdw 77),(zp true [11,28,62] [] 0 0 (by decide)),(R u77 Xdw 77),(R u77 Xdw 77)⟩,⟨(R u96 Xgd 96),(zp true [26,42,44] [] 0 0 (by decide)),(R u96 Xgd 96),(R u96 Xgd 96)⟩,⟨(R (R u113 (R (R XhM u81 81) u97 97) 113) u114 114),XFb,(R (R u113 (R (R XhM u81 81) u97 97) 113) u114 114),(R (R u113 (R (R XhM u81 81) u97 97) 113) u114 114)⟩,⟨Xlz,(zp false [9,17,20] [] 0 0 (by decide)),Xlz,Xlz⟩⟩⟩,⟨⟨⟨XHJ,(zb 59 4 (by decide)),XCv,XHJ⟩,⟨XbV,XES,XbV,XbV⟩,⟨XpE,(zp true [42,55,61] [] 0 0 (by decide)),XpE,XpE⟩,⟨(R u50 XpF 50),XFe,(R u50 XpF 50),(R u50 XpF 50)⟩⟩,⟨⟨XHK,(zp true [7,26,37] [] 0 0 (by decide)),(R XBp u89 89),XHK⟩,⟨XpG,Xwl,XpG,XpG⟩,⟨(R u11 XfU 11),(zp false [5,54] [63] 0 1 (by decide)),(R u11 XfU 11),(R u11 XfU 11)⟩,⟨XpH,(R XEL u118 118),XpH,XpH⟩⟩,⟨⟨(R XiZ u66 66),Xwv,(R XAV u118 118),(R XiZ u66 66)⟩,⟨(R u32 XcN 32),(zp true [22,35,42] [] 0 0 (by decide)),(R u32 XcN 32),(R u32 XcN 32)⟩,⟨(R u112 Xcr 112),(R (zp false [17,53] [63] 0 1 (by decide)) u118 118),(R u112 Xcr 112),(R u112 Xcr 112)⟩,⟨XpI,(zp false [6,9,20] [] 0 0 (by decide)),XpI,XpI⟩⟩,⟨⟨XpJ,Xtx,XpJ,XpJ⟩,⟨XpK,(zp true [28,37,62] [] 0 0 (by decide)),XpK,XpK⟩,⟨(R u50 Xbd 50),(zp false [36,60] [15] 1 0 (by decide)),(R u50 Xbd 50),(R u50 Xbd 50)⟩,⟨Xle,(zp false [9,20,54] [] 0 0 (by decide)),Xle,Xle⟩⟩⟩,⟨⟨⟨(R (R XHL u66 66) u67 67),(zb 62 5 (by decide)),(R XyW u118 118),(R (R XHL u66 66) u67 67)⟩,⟨(R XpL u118 118),(zp true [14,26,55] [] 0 0 (by decide)),(R XpL u118 118),(R XpL u118 118)⟩,⟨(R u48 XaX 48),(R (zp false [51] [15,63] 0 1 (by decide)) u116 116),(R u48 XaX 48),(R u48 XaX 48)⟩,⟨(R Xma u114 114),XAQ,(R Xma u114 114),(R Xma u114 114)⟩⟩,⟨⟨XHM,(zp true [7,55,61] [] 0 0 (by decide)),Xtq,XHM⟩,⟨(R u11 XfB 11),XvE,(R u11 XfB 11),(R u11 XfB 11)⟩,⟨(R u48 Xbu 48),Xue,(R u48 Xbu 48),(R u48 Xbu 48)⟩,⟨XpM,XAw,XpM,XpM⟩⟩,⟨⟨(R u11 Xbk 11),Xzh,(R u11 Xbk 11),(R u11 Xbk 11)⟩,⟨(R u32 XaO 32),Xux,(R u32 XaO 32),(R u32 XaO 32)⟩,⟨(R u48 XpN 48),(zp false [20,54] [15] 1 0 (by decide)),(R u48 XpN 48),(R u48 XpN 48)⟩,⟨XpO,XAn,XpO,XpO⟩⟩,⟨⟨(R u112 (R u96 XaG 96) 112),XBI,(R u112 (R u96 XaG 96) 112),(R u112 (R u96 XaG 96) 112)⟩,⟨(R u98 XpP 98),XCc,(R u98 XpP 98),(R u98 XpP 98)⟩,⟨Xna,(R XsR u116 116),Xna,Xna⟩,⟨XpQ,(zp false [9,36,57] [] 0 0 (by decide)),XpQ,XpQ⟩⟩⟩,⟨⟨⟨(R u65 XHN 65),(zp true [7,13,21] [] 0 0 (by decide)),(R XDR u118 118),(R u65 XHN 65)⟩,⟨(R u83 XpR 83),(zp true [14,42,61] [] 0 0 (by decide)),(R u83 XpR 83),(R u83 XpR 83)⟩,⟨(R (R Xel u33 33) u57 57),XBT,(R (R Xel u33 33) u57 57),(R (R Xel u33 33) u57 57)⟩,⟨XpS,XDE,XpS,XpS⟩⟩,⟨⟨XjG,(zp true [11,13,55] [] 0 0 (by decide)),(R XzK u116 116),XjG⟩,⟨(R u96 Xhm 96),XuV,(R u96 Xhm 96),(R u96 Xhm 96)⟩,⟨(R u112 Xhl 112),XEs,(R u112 Xhl 112),(R u112 Xhl 112)⟩,⟨XmJ,(R (R (zp false [5,24,53] [] 0 0 (by decide)) u89 89) u118 118),XmJ,XmJ⟩⟩,⟨⟨(R u77 Xgz 77),(zp true [11,26,28] [] 0 0 (by decide)),(R u77 Xgz 77),(R u77 Xgz 77)⟩,⟨(R u32 XpT 32),(zp true [25,55,61] [] 0 0 (by decide)),(R u32 XpT 32),(R u32 XpT 32)⟩,⟨(R u112 XbY 112),(R (zp false [24,57] [15] 1 0 (by decide)) u89 89),(R u112 XbY 112),(R u112 XbY 112)⟩,⟨Xns,(R XAz u116 116),Xns,Xns⟩⟩,⟨⟨(R u83 (R (R XpU u67 67) u81 81) 83),XsQ,(R u83 (R (R XpU u67 67) u81 81) 83),(R u83 (R (R XpU u67 67) u81 81) 83)⟩,⟨XpV,(zp true [37,38,61] [] 0 0 (by decide)),XpV,XpV⟩,⟨Xli,XGy,Xli,Xli⟩,⟨XkY,XxD,XkY,XkY⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Xit 1),(zb 55 3 (by decide)),(zp false [17,34,40] [] 0 0 (by decide)),(R u1 Xit 1)⟩,⟨(R (R Xcv u17 17) u53 53),XFC,(R (R Xcv u17 17) u53 53),(R (R Xcv u17 17) u53 53)⟩,⟨XcV,XDj,XcV,XcV⟩,⟨(R (R XpW u116 116) u118 118),(R XvN u89 89),(R (R XpW u116 116) u118 118),(R (R XpW u116 116) u118 118)⟩⟩,⟨⟨XHO,(zp true [7,21,37] [] 0 0 (by decide)),(R (zp false [24,34,57] [] 0 0 (by decide)) u89 89),XHO⟩,⟨Xcq,XGU,Xcq,Xcq⟩,⟨(R u98 Xao 98),(zp false [5,20] [63] 0 1 (by decide)),(R u98 Xao 98),(R u98 Xao 98)⟩,⟨XjY,(R Xvu u118 118),XjY,XjY⟩⟩,⟨⟨XjD,XxV,(zp false [40,58,60] [] 0 0 (by decide)),XjD⟩,⟨(R u77 Xdh 77),(zp true [22,25,61] [] 0 0 (by decide)),(R u77 Xdh 77),(R u77 Xdh 77)⟩,⟨XpX,(zp false [9,58] [15] 1 0 (by decide)),XpX,XpX⟩,⟨Xab,(R (zp false [5,51,54] [] 0 0 (by decide)) u116 116),Xab,Xab⟩⟩,⟨⟨XpY,XxN,XpY,XpY⟩,⟨(R u96 Xej 96),(zp true [26,42,62] [] 0 0 (by decide)),(R u96 Xej 96),(R u96 Xej 96)⟩,⟨(R u50 (R u49 Xim 49) 50),XFX,(R u50 (R u49 Xim 49) 50),(R u50 (R u49 Xim 49) 50)⟩,⟨XpZ,Xup,XpZ,XpZ⟩⟩⟩,⟨⟨⟨XHP,XCL,(zp false [17,40,54] [] 0 0 (by decide)),XHP⟩,⟨Xqa,XCk,Xqa,Xqa⟩,⟨Xqb,(zp true [42,61,62] [] 0 0 (by decide)),Xqb,Xqb⟩,⟨XmI,(zp false [3,9,57] [] 0 0 (by decide)),XmI,XmI⟩⟩,⟨⟨XHQ,(zp true [7,28,42] [] 0 0 (by decide)),(R (R XuU u89 89) u116 116),XHQ⟩,⟨XhX,XsT,XhX,XhX⟩,⟨Xqc,(zp false [5,58] [63] 0 1 (by decide)),Xqc,Xqc⟩,⟨XkK,(zp false [5,9,34] [] 0 0 (by decide)),XkK,XkK⟩⟩,⟨⟨(R u11 XiL 11),Xxq,(R XBR u118 118),(R u11 XiL 11)⟩,⟨(R u96 Xdo 96),XzM,(R u96 Xdo 96),(R u96 Xdo 96)⟩,⟨(R u112 XcT 112),(R XDN u89 89),(R u112 XcT 112),(R u112 XcT 112)⟩,⟨Xqd,(R (zp false [6,9,53] [] 0 0 (by decide)) u118 118),Xqd,Xqd⟩⟩,⟨⟨(R u11 XdC 11),(zp true [11,41,55] [] 0 0 (by decide)),(R u11 XdC 11),(R u11 XdC 11)⟩,⟨(R (R Xqe u67 67) u97 97),XsU,(R (R Xqe u67 67) u97 97),(R (R Xqe u67 67) u97 97)⟩,⟨XkB,(R (zp false [40,53] [15] 1 0 (by decide)) u118 118),XkB,XkB⟩,⟨Xqf,(R (R XsP u89 89) u116 116),Xqf,Xqf⟩⟩⟩,⟨⟨⟨XHR,(zp true [7,11,22] [] 0 0 (by decide)),XCH,XHR⟩,⟨Xcc,XDf,Xcc,Xcc⟩,⟨(R u112 Xbz 112),(zp false [60] [15,63] 0 1 (by decide)),(R u112 Xbz 112),(R u112 Xbz 112)⟩,⟨Xml,(R Xuu u116 116),Xml,Xml⟩⟩,⟨⟨(R XHS u67 67),XFI,(R Xuk u116 116),(R XHS u67 67)⟩,⟨(R u83 Xgb 83),(zp true [19,61,62] [] 0 0 (by decide)),(R u83 Xgb 83),(R u83 Xgb 83)⟩,⟨(R u48 Xqg 48),XuZ,(R u48 Xqg 48),(R u48 Xqg 48)⟩,⟨Xmj,(zp false [5,17,54] [] 0 0 (by decide)),Xmj,Xmj⟩⟩,⟨⟨(R u11 Xhw 11),(zp true [11,22,61] [] 0 0 (by decide)),(R u11 Xhw 11),(R u11 Xhw 11)⟩,⟨(R u32 Xqh 32),XBO,(R u32 Xqh 32),(R u32 Xqh 32)⟩,⟨(R u112 Xaw 112),XCT,(R u112 Xaw 112),(R u112 Xaw 112)⟩,⟨Xlk,(R XxA u118 118),Xlk,Xlk⟩⟩,⟨⟨(R u50 XgP 50),XyU,(R u50 XgP 50),(R u50 XgP 50)⟩,⟨Xcp,Xzo,Xcp,Xcp⟩,⟨(R u50 Xnn 50),(R XtN u116 116),(R u50 Xnn 50),(R u50 Xnn 50)⟩,⟨Xki,(R XCU u118 118),Xki,Xki⟩⟩⟩,⟨⟨⟨(R u65 XHT 65),(zp true [7,13,37] [] 0 0 (by decide)),(zp false [20,40,54] [] 0 0 (by decide)),(R u65 XHT 65)⟩,⟨(R u32 Xgp 32),(zp true [14,59,61] [] 0 0 (by decide)),(R u32 Xgp 32),(R u32 Xgp 32)⟩,⟨Xqi,(R (zp false [3,53] [63] 0 1 (by decide)) u118 118),Xqi,Xqi⟩,⟨XmP,(R XAa u118 118),XmP,XmP⟩⟩,⟨⟨(R u1 Xjs 1),XxK,(R XtB u118 118),(R u1 Xjs 1)⟩,⟨(R u96 XhL 96),(zp true [21,37,59] [] 0 0 (by decide)),(R u96 XhL 96),(R u96 XhL 96)⟩,⟨(R Xee u13 13),XFj,(R Xee u13 13),(R Xee u13 13)⟩,⟨XlO,Xtt,XlO,XlO⟩⟩,⟨⟨(R u77 Xqj 77),XuP,(R u77 Xqj 77),(R u77 Xqj 77)⟩,⟨(R u32 XeA 32),(zp true [26,28,62] [] 0 0 (by decide)),(R u32 XeA 32),(R u32 XeA 32)⟩,⟨(R u112 Xqk 112),(R (zp false [24,60] [15] 1 0 (by decide)) u89 89),(R u112 Xqk 112),(R u112 Xqk 112)⟩,⟨XnF,(R XBv u118 118),XnF,XnF⟩⟩,⟨⟨(R u83 (R (R Xql u67 67) u81 81) 83),(zp true [13,22,37] [] 0 0 (by decide)),(R u83 (R (R Xql u67 67) u81 81) 83),(R u83 (R (R Xql u67 67) u81 81) 83)⟩,⟨(R Xfr u97 97),(zp true [37,44,55] [] 0 0 (by decide)),(R Xfr u97 97),(R Xfr u97 97)⟩,⟨Xqm,(zp false [3,5,9] [] 0 0 (by decide)),Xqm,Xqm⟩,⟨Xmh,XuR,Xmh,Xmh⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Xiy 1),XcF,(zp false [17,34,57] [] 0 0 (by decide)),(R u1 Xiy 1)⟩,⟨Xqn,XGx,Xqn,Xqn⟩,⟨Xdx,(zp true [41,42,59] [] 0 0 (by decide)),Xdx,Xdx⟩,⟨(R (R XlX u116 116) u118 118),(R XwW u118 118),(R (R XlX u116 116) u118 118),(R (R XlX u116 116) u118 118)⟩⟩,⟨⟨Xjh,(zp true [7,21,62] [] 0 0 (by decide)),(R (R XwM u89 89) u118 118),Xjh⟩,⟨XcS,Xut,XcS,XcS⟩,⟨(R u98 XeS 98),XBj,(R u98 XeS 98),(R u98 XeS 98)⟩,⟨(R (R Xkk u53 53) u57 57),XsV,(R (R Xkk u53 53) u57 57),(R (R Xkk u53 53) u57 57)⟩⟩,⟨⟨XHU,XyR,(R (R Xws u116 116) u118 118),XHU⟩,⟨(R u32 XdH 32),XwY,(R u32 XdH 32),(R u32 XdH 32)⟩,⟨(R u48 Xfo 48),(zp false [17,20] [63] 0 1 (by decide)),(R u48 Xfo 48),(R u48 Xfo 48)⟩,⟨Xjl,(R (zp false [5,53,54] [] 0 0 (by decide)) u118 118),Xjl,Xjl⟩⟩,⟨⟨(R Xax u13 13),XyI,(R Xax u13 13),(R Xax u13 13)⟩,⟨(R (R u98 (R (R XeJ u66 66) u97 97) 98) u114 114),XAT,(R (R u98 (R (R XeJ u66 66) u97 97) 98) u114 114),(R (R u98 (R (R XeJ u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Xqo 113),(R XGS u118 118),(R u113 Xqo 113),(R u113 Xqo 113)⟩,⟨XlM,(zp false [9,17,57] [] 0 0 (by decide)),XlM,XlM⟩⟩⟩,⟨⟨⟨XjM,XDG,(R (R Xxg u116 116) u118 118),XjM⟩,⟨XeD,XFN,XeD,XeD⟩,⟨XdV,(zp true [44,61,62] [] 0 0 (by decide)),XdV,XdV⟩,⟨XjQ,(R XzJ u89 89),XjQ,XjQ⟩⟩,⟨⟨XiG,XBi,(R (R XCm u89 89) u118 118),XiG⟩,⟨XgD,XtP,XgD,XgD⟩,⟨Xqp,(zp false [6,9] [63] 0 1 (by decide)),Xqp,Xqp⟩,⟨Xqq,(R (zp false [5,9,53] [] 0 0 (by decide)) u118 118),Xqq,Xqq⟩⟩,⟨⟨(R u11 Xqr 11),(zp true [11,21,62] [] 0 0 (by decide)),(R u11 Xqr 11),(R u11 Xqr 11)⟩,⟨(R u96 XdM 96),XGY,(R u96 XdM 96),(R u96 XdM 96)⟩,⟨Xdu,XEG,Xdu,Xdu⟩,⟨Xqs,(R Xvx u89 89),Xqs,Xqs⟩⟩,⟨⟨(R Xca u75 75),(zp true [11,42,61] [] 0 0 (by decide)),(R Xca u75 75),(R Xca u75 75)⟩,⟨XdI,XtQ,XdI,XdI⟩,⟨(R u113 Xnw 113),XCG,(R u113 Xnw 113),(R u113 Xnw 113)⟩,⟨Xnm,(R XDO u116 116),Xnm,Xnm⟩⟩⟩,⟨⟨⟨(R u1 Xjk 1),Xxo,(R XzT u89 89),(R u1 Xjk 1)⟩,⟨Xqt,(zp true [14,37,61] [] 0 0 (by decide)),Xqt,Xqt⟩,⟨(R u112 Xcb 112),Xwt,(R u112 Xcb 112),(R u112 Xcb 112)⟩,⟨Xmy,(R XFp u89 89),Xmy,Xmy⟩⟩,⟨⟨Xji,(zp true [11,13,25] [] 0 0 (by decide)),(R Xvf u118 118),Xji⟩,⟨(R u32 Xqu 32),(zp true [21,22,61] [] 0 0 (by decide)),(R u32 Xqu 32),(R u32 Xqu 32)⟩,⟨(R u112 Xid 112),(R XvT u118 118),(R u112 Xid 112),(R u112 Xid 112)⟩,⟨Xqv,XyE,Xqv,Xqv⟩⟩,⟨⟨Xqw,XAo,Xqw,Xqw⟩,⟨(R u96 Xdv 96),Xvs,(R u96 Xdv 96),(R u96 Xdv 96)⟩,⟨(R u112 XaU 112),(R XAp u89 89),(R u112 XaU 112),(R u112 XaU 112)⟩,⟨Xnf,(R (R Xyv u89 89) u116 116),Xnf,Xnf⟩⟩,⟨⟨Xbf,Xwi,Xbf,Xbf⟩,⟨(R (R Xep u33 33) u53 53),(zp true [35,42,62] [] 0 0 (by decide)),(R (R Xep u33 33) u53 53),(R (R Xep u33 33) u53 53)⟩,⟨XmB,(R XEI u118 118),XmB,XmB⟩,⟨Xmq,(R (zp false [9,51,54] [] 0 0 (by decide)) u116 116),Xmq,Xmq⟩⟩⟩,⟨⟨⟨XHV,(zp true [7,13,62] [] 0 0 (by decide)),(R (R XBe u116 116) u118 118),XHV⟩,⟨(R u32 Xqx 32),(zp true [19,21,59] [] 0 0 (by decide)),(R u32 Xqx 32),(R u32 Xqx 32)⟩,⟨(R XcK u97 97),Xzf,(R XcK u97 97),(R XcK u97 97)⟩,⟨Xqy,(R Xxm u118 118),Xqy,Xqy⟩⟩,⟨⟨(R u77 (R u65 XHW 65) 77),XyF,(R Xyd u116 116),(R u77 (R u65 XHW 65) 77)⟩,⟨Xil,XFQ,Xil,Xil⟩,⟨Xqz,(zp false [9,34] [63] 0 1 (by decide)),Xqz,Xqz⟩,⟨(R u48 (R u32 Xmb 32) 48),XEq,(R u48 (R u32 Xmb 32) 48),(R u48 (R u32 Xmb 32) 48)⟩⟩,⟨⟨(R u77 XqA 77),XFK,(R u77 XqA 77),(R u77 XqA 77)⟩,⟨(R u96 Xfb 96),XsH,(R u96 Xfb 96),(R u96 Xfb 96)⟩,⟨(R u112 XgL 112),Xtm,(R u112 XgL 112),(R u112 XgL 112)⟩,⟨XqB,(R XCs u116 116),XqB,XqB⟩⟩,⟨⟨(R XqC u19 19),(zp true [13,26,42] [] 0 0 (by decide)),(R XqC u19 19),(R XqC u19 19)⟩,⟨XqD,XxI,XqD,XqD⟩,⟨Xmr,(zp false [3,5,34] [] 0 0 (by decide)),Xmr,Xmr⟩,⟨Xac,XFM,Xac,Xac⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 XiI 1),XCz,(R (R XGI u89 89) u116 116),(R u1 XiI 1)⟩,⟨(R u83 XqE 83),XEH,(R u83 XqE 83),(R u83 XqE 83)⟩,⟨XqF,XyD,XqF,XqF⟩,⟨XqG,XET,XqG,XqG⟩⟩,⟨⟨XHX,Xvv,(R (zp false [20,53,54] [] 0 0 (by decide)) u118 118),XHX⟩,⟨(R u96 XqH 96),XFd,(R u96 XqH 96),(R u96 XqH 96)⟩,⟨(R Xfm u34 34),(zp false [5,6] [63] 0 1 (by decide)),(R Xfm u34 34),(R Xfm u34 34)⟩,⟨Xlt,(R (R XEC u116 116) u118 118),Xlt,Xlt⟩⟩,⟨⟨Xio,XDk,(R XCK u118 118),Xio⟩,⟨(R XqI u13 13),(zp true [21,44,61] [] 0 0 (by decide)),(R XqI u13 13),(R XqI u13 13)⟩,⟨(R u77 Xcn 77),(R XzQ u116 116),(R u77 Xcn 77),(R u77 Xcn 77)⟩,⟨Xnl,(R (zp false [5,40,51] [] 0 0 (by decide)) u116 116),Xnl,Xnl⟩⟩,⟨⟨(R u77 Xhb 77),Xtl,(R u77 Xhb 77),(R u77 Xhb 77)⟩,⟨(R u96 XhJ 96),XDI,(R u96 XhJ 96),(R u96 XhJ 96)⟩,⟨(R u113 XbD 113),(R Xug u118 118),(R u113 XbD 113),(R u113 XbD 113)⟩,⟨Xmk,(R XGQ u118 118),Xmk,Xmk⟩⟩⟩,⟨⟨⟨(R u11 (R u1 XHY 1) 11),Xye,(R Xvd u118 118),(R u11 (R u1 XHY 1) 11)⟩,⟨Xdy,XtX,Xdy,Xdy⟩,⟨XqJ,XAH,XqJ,XqJ⟩,⟨(R u113 Xnh 113),(R XBA u89 89),(R u113 Xnh 113),(R u113 Xnh 113)⟩⟩,⟨⟨(R XjF u66 66),(zp true [7,22,44] [] 0 0 (by decide)),(R (R XEb u89 89) u118 118),(R XjF u66 66)⟩,⟨XqK,XyX,XqK,XqK⟩,⟨(R u11 Xhz 11),(R XCf u118 118),(R u11 Xhz 11),(R u11 Xhz 11)⟩,⟨XqL,XtR,XqL,XqL⟩⟩,⟨⟨Xjp,XDx,(R XtF u116 116),Xjp⟩,⟨(R u32 Xeo 32),XFg,(R u32 Xeo 32),(R u32 Xeo 32)⟩,⟨(R u48 XqM 48),(R (zp false [17,51] [15] 1 0 (by decide)) u116 116),(R u48 XqM 48),(R u48 XqM 48)⟩,⟨XqN,XAe,XqN,XqN⟩⟩,⟨⟨(R u77 XaW 77),XzF,(R u77 XaW 77),(R u77 XaW 77)⟩,⟨(R (R Xfk u33 33) u51 51),XFt,(R (R Xfk u33 33) u51 51),(R (R Xfk u33 33) u51 51)⟩,⟨(R u50 XcH 50),(zp false [36,57] [63] 0 1 (by decide)),(R u50 XcH 50),(R u50 XcH 50)⟩,⟨XlP,XCE,XlP,XlP⟩⟩⟩,⟨⟨⟨XHZ,(zb 62 1 (by decide)),(R XBK u118 118),XHZ⟩,⟨(R Xhk u118 118),(zp true [14,26,37] [] 0 0 (by decide)),(R Xhk u118 118),(R Xhk u118 118)⟩,⟨(R u48 XeC 48),XzN,(R u48 XeC 48),(R u48 XeC 48)⟩,⟨Xke,(R Xxi u118 118),Xke,Xke⟩⟩,⟨⟨XIa,(zp true [7,38,44] [] 0 0 (by decide)),(R XDh u116 116),XIa⟩,⟨Xbv,Xyq,Xbv,Xbv⟩,⟨(R XcX u75 75),(R XwR u89 89),(R XcX u75 75),(R XcX u75 75)⟩,⟨XlY,Xth,XlY,XlY⟩⟩,⟨⟨(R u11 XeP 11),XBV,(R u11 XeP 11),(R u11 XeP 11)⟩,⟨(R u32 XqO 32),(zp true [22,44,62] [] 0 0 (by decide)),(R u32 XqO 32),(R u32 XqO 32)⟩,⟨(R u48 XqP 48),(R (zp false [20,53] [15] 1 0 (by decide)) u118 118),(R u48 XqP 48),(R u48 XqP 48)⟩,⟨XlV,(R XsY u118 118),XlV,XlV⟩⟩,⟨⟨(R u48 (R u32 Xck 32) 48),(zp true [11,44,62] [] 0 0 (by decide)),(R u48 (R u32 Xck 32) 48),(R u48 (R u32 Xck 32) 48)⟩,⟨(R XhO u34 34),XEK,(R XhO u34 34),(R XhO u34 34)⟩,⟨(R u50 Xkg 50),XDB,(R u50 Xkg 50),(R u50 Xkg 50)⟩,⟨XjW,(R Xym u116 116),XjW,XjW⟩⟩⟩,⟨⟨⟨(R u65 XIb 65),(zp true [7,11,62] [] 0 0 (by decide)),(zp false [20,34,57] [] 0 0 (by decide)),(R u65 XIb 65)⟩,⟨(R u83 Xaj 83),XwV,(R u83 Xaj 83),(R u83 Xaj 83)⟩,⟨(R (R XqQ u33 33) u57 57),(zp false [3,34] [15] 1 0 (by decide)),(R (R XqQ u33 33) u57 57),(R (R XqQ u33 33) u57 57)⟩,⟨XqR,(R XGn u116 116),XqR,XqR⟩⟩,⟨⟨XIc,XwQ,(zp false [36,40,58] [] 0 0 (by decide)),XIc⟩,⟨(R u32 Xba 32),XxH,(R u32 Xba 32),(R u32 Xba 32)⟩,⟨(R u112 XaZ 112),Xxc,(R u112 XaZ 112),(R u112 XaZ 112)⟩,⟨XlL,(R (zp false [5,24,36] [] 0 0 (by decide)) u89 89),XlL,XlL⟩⟩,⟨⟨Xeu,(zp true [11,25,44] [] 0 0 (by decide)),Xeu,Xeu⟩,⟨(R u96 XdT 96),(zp true [25,41,62] [] 0 0 (by decide)),(R u96 XdT 96),(R u96 XdT 96)⟩,⟨(R u48 XdA 48),(R (R XEQ u89 89) u116 116),(R u48 XdA 48),(R u48 XdA 48)⟩,⟨XqS,(R XGF u118 118),XqS,XqS⟩⟩,⟨⟨(R u83 XfM 83),XDA,(R u83 XfM 83),(R u83 XfM 83)⟩,⟨XgV,XEd,XgV,XgV⟩,⟨(R (R XqT u51 51) u53 53),XvC,(R (R XqT u51 51) u53 53),(R (R XqT u51 51) u53 53)⟩,⟨XnC,(R XAq u118 118),XnC,XnC⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Xjx 1) u17 17) u33 33),XzL,(R XAC u89 89),(R (R (R u1 Xjx 1) u17 17) u33 33)⟩,⟨XfT,(zp true [13,42,62] [] 0 0 (by decide)),XfT,XfT⟩,⟨(R u98 Xev 98),(zp true [38,44,61] [] 0 0 (by decide)),(R u98 Xev 98),(R u98 Xev 98)⟩,⟨XqU,XCl,XqU,XqU⟩⟩,⟨⟨XId,(zp true [7,19,37] [] 0 0 (by decide)),(R XCa u89 89),XId⟩,⟨(R u96 XfO 96),XvY,(R u96 XfO 96),(R u96 XfO 96)⟩,⟨XqV,(zp false [5,17] [15] 1 0 (by decide)),XqV,XqV⟩,⟨(R XlE u116 116),(R XBQ u116 116),(R XlE u116 116),(R XlE u116 116)⟩⟩,⟨⟨Xiu,XAJ,Xwn,Xiu⟩,⟨(R u77 XeH 77),(zp true [21,59,61] [] 0 0 (by decide)),(R u77 XeH 77),(R u77 XeH 77)⟩,⟨(R u77 XcM 77),(zp false [9,54] [63] 0 1 (by decide)),(R u77 XcM 77),(R u77 XcM 77)⟩,⟨XcF,XGf,XcF,XcF⟩⟩,⟨⟨(R u77 Xfx 77),XAA,(R u77 Xfx 77),(R u77 Xfx 77)⟩,⟨(R u96 Xig 96),XtD,(R u96 Xig 96),(R u96 Xig 96)⟩,⟨(R u50 (R u49 Xcf 49) 50),Xvc,(R u50 (R u49 Xcf 49) 50),(R u50 (R u49 Xcf 49) 50)⟩,⟨XqW,(R XAL u89 89),XqW,XqW⟩⟩⟩,⟨⟨⟨Xjo,XFr,XFY,Xjo⟩,⟨XdW,XuS,XdW,XdW⟩,⟨XhE,XxT,XhE,XhE⟩,⟨Xnt,(R Xve u116 116),Xnt,Xnt⟩⟩,⟨⟨XiB,(zp true [7,26,38] [] 0 0 (by decide)),(R (zp false [24,40,60] [] 0 0 (by decide)) u89 89),XiB⟩,⟨XbQ,XzU,XbQ,XbQ⟩,⟨(R u11 XhW 11),XvI,(R u11 XhW 11),(R u11 XhW 11)⟩,⟨Xlw,XuL,Xlw,Xlw⟩⟩,⟨⟨(R Xju u66 66),XAf,(R XED u118 118),(R Xju u66 66)⟩,⟨(R u96 XeO 96),XGd,(R u96 XeO 96),(R u96 XeO 96)⟩,⟨(R u112 Xes 112),(zp false [17,57] [15] 1 0 (by decide)),(R u112 Xes 112),(R u112 Xes 112)⟩,⟨XqX,(R XAY u89 89),XqX,XqX⟩⟩,⟨⟨Xfc,Xxe,Xfc,Xfc⟩,⟨XqY,XCN,XqY,XqY⟩,⟨Xdi,XxZ,Xdi,Xdi⟩,⟨Xmc,(R XDz u89 89),Xmc,Xmc⟩⟩⟩,⟨⟨⟨(R (R XIe u66 66) u67 67),XAc,(zp false [17,54,57] [] 0 0 (by decide)),(R (R XIe u66 66) u67 67)⟩,⟨(R XdE u118 118),(zp true [14,26,61] [] 0 0 (by decide)),(R XdE u118 118),(R XdE u118 118)⟩,⟨(R u48 Xdc 48),(R (zp false [53] [15,63] 0 1 (by decide)) u118 118),(R u48 Xdc 48),(R u48 Xdc 48)⟩,⟨(R XmX u114 114),XEy,(R XmX u114 114),(R XmX u114 114)⟩⟩,⟨⟨(R XIf u67 67),Xyt,(R (R XwX u116 116) u118 118),(R XIf u67 67)⟩,⟨(R u11 XhH 11),Xzn,(R u11 XhH 11),(R u11 XhH 11)⟩,⟨(R u48 XfA 48),XxL,(R u48 XfA 48),(R u48 XfA 48)⟩,⟨XmV,XEe,XmV,XmV⟩⟩,⟨⟨(R u11 Xdp 11),XCS,(R u11 Xdp 11),(R u11 Xdp 11)⟩,⟨(R u32 XqZ 32),(zp true [22,59,61] [] 0 0 (by decide)),(R u32 XqZ 32),(R u32 XqZ 32)⟩,⟨(R u48 Xra 48),Xvz,(R u48 Xra 48),(R u48 Xra 48)⟩,⟨Xrb,XDW,Xrb,Xrb⟩⟩,⟨⟨(R u112 (R u96 XcJ 96) 112),(zp true [11,59,61] [] 0 0 (by decide)),(R u112 (R u96 XcJ 96) 112),(R u112 (R u96 XcJ 96) 112)⟩,⟨(R u98 Xrc 98),XFG,(R u98 Xrc 98),(R u98 Xrc 98)⟩,⟨Xks,(R Xwz u116 116),Xks,Xks⟩,⟨XlS,XFB,XlS,XlS⟩⟩⟩,⟨⟨⟨(R u65 XIg 65),(zp true [7,13,22] [] 0 0 (by decide)),(zp false [20,36,58] [] 0 0 (by decide)),(R u65 XIg 65)⟩,⟨(R u83 Xcm 83),(zp true [14,42,62] [] 0 0 (by decide)),(R u83 Xcm 83),(R u83 Xcm 83)⟩,⟨(R (R Xgo u33 33) u57 57),(R (zp false [3,51] [15] 1 0 (by decide)) u116 116),(R (R Xgo u33 33) u57 57),(R (R Xgo u33 33) u57 57)⟩,⟨Xrd,XHi,Xrd,Xrd⟩⟩,⟨⟨XIh,(zp true [11,13,62] [] 0 0 (by decide)),(R XDs u116 116),XIh⟩,⟨(R u96 XbC 96),XyC,(R u96 XbC 96),(R u96 XbC 96)⟩,⟨XbB,Xuo,XbB,XbB⟩,⟨XjR,(R (zp false [5,24,54] [] 0 0 (by decide)) u89 89),XjR,XjR⟩⟩,⟨⟨(R u77 XaP 77),XxB,(R u77 XaP 77),(R u77 XaP 77)⟩,⟨(R u32 Xre 32),XGq,(R u32 Xre 32),(R u32 Xre 32)⟩,⟨(R u112 XdZ 112),(R XCi u89 89),(R u112 XdZ 112),(R u112 XdZ 112)⟩,⟨XkL,(R XEh u118 118),XkL,XkL⟩⟩,⟨⟨(R u83 (R XeR u81 81) 83),Xwy,(R u83 (R XeR u81 81) 83),(R u83 (R XeR u81 81) 83)⟩,⟨Xrf,(zp true [37,41,62] [] 0 0 (by decide)),Xrf,Xrf⟩,⟨Xrg,(zp false [58,60] [15] 1 0 (by decide)),Xrg,Xrg⟩,⟨XlW,(R XBm u89 89),XlW,XlW⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 XiO 1),XaD,(R Xuh u116 116),(R u1 XiO 1)⟩,⟨Xew,XvB,Xew,Xew⟩,⟨XeW,XGM,XeW,XeW⟩,⟨(R (R Xrh u116 116) u118 118),Xzx,(R (R Xrh u116 116) u118 118),(R (R Xrh u116 116) u118 118)⟩⟩,⟨⟨XIi,XGs,(R Xzm u89 89),XIi⟩,⟨(R (R Xer u17 17) u57 57),Xxh,(R (R Xer u17 17) u57 57),(R (R Xer u17 17) u57 57)⟩,⟨(R u98 Xeq 98),(R (zp false [5,24] [15] 1 0 (by decide)) u89 89),(R u98 Xeq 98),(R u98 Xeq 98)⟩,⟨XkW,(R Xzd u118 118),XkW,XkW⟩⟩,⟨⟨XIj,XBF,(R (R XDF u116 116) u118 118),XIj⟩,⟨(R Xfi u89 89),(zp true [22,25,62] [] 0 0 (by decide)),(R Xfi u89 89),(R Xfi u89 89)⟩,⟨(R u48 Xbi 48),(zp false [9,58] [63] 0 1 (by decide)),(R u48 Xbi 48),(R u48 Xbi 48)⟩,⟨XmQ,(R XzO u116 116),XmQ,XmQ⟩⟩,⟨⟨(R XdU u13 13),XBw,(R XdU u13 13),(R XdU u13 13)⟩,⟨(R u98 Xgm 98),(zp true [26,55,59] [] 0 0 (by decide)),(R u98 Xgm 98),(R u98 Xgm 98)⟩,⟨(R u50 (R u49 Xaf 49) 50),XvW,(R u50 (R u49 Xaf 49) 50),(R u50 (R u49 Xaf 49) 50)⟩,⟨Xri,(R XxX u116 116),Xri,Xri⟩⟩⟩,⟨⟨⟨XiY,XGp,XDp,XiY⟩,⟨Xaz,(zp true [14,22,44] [] 0 0 (by decide)),Xaz,Xaz⟩,⟨Xrj,XFh,Xrj,Xrj⟩,⟨(R u50 Xrk 50),XGa,(R u50 Xrk 50),(R u50 Xrk 50)⟩⟩,⟨⟨XIk,(zp true [7,28,61] [] 0 0 (by decide)),(R (R XyB u89 89) u116 116),XIk⟩,⟨Xcx,XwB,Xcx,Xcx⟩,⟨Xrl,(zp false [5,60] [15] 1 0 (by decide)),Xrl,Xrl⟩,⟨XlI,(zp false [5,9,36] [] 0 0 (by decide)),XlI,XlI⟩⟩,⟨⟨(R u11 Xjg 11),(zp true [11,21,42] [] 0 0 (by decide)),XFv,(R u11 Xjg 11)⟩,⟨(R u96 Xfp 96),(zp true [22,38,44] [] 0 0 (by decide)),(R u96 Xfp 96),(R u96 Xfp 96)⟩,⟨(R u112 XeT 112),(R XtK u89 89),(R u112 XeT 112),(R u112 XeT 112)⟩,⟨XmD,XFy,XmD,XmD⟩⟩,⟨⟨(R XfE u13 13),XEu,(R XfE u13 13),(R XfE u13 13)⟩,⟨(R (R Xrm u67 67) u97 97),XwC,(R (R Xrm u67 67) u97 97),(R (R Xrm u67 67) u97 97)⟩,⟨(R Xrn u51 51),(R Xvn u118 118),(R Xrn u51 51),(R Xrn u51 51)⟩,⟨Xad,(R (R Xwx u89 89) u118 118),Xad,Xad⟩⟩⟩,⟨⟨⟨(R u1 Xjz 1),(zp true [7,11,26] [] 0 0 (by decide)),XGl,(R u1 Xjz 1)⟩,⟨Xed,(zp true [14,35,55] [] 0 0 (by decide)),Xed,Xed⟩,⟨(R u112 XdD 112),(zp false [3,5] [15] 1 0 (by decide)),(R u112 XdD 112),(R u112 XdD 112)⟩,⟨Xnk,(R Xyc u118 118),Xnk,Xnk⟩⟩,⟨⟨XjO,XvH,(R XxS u116 116),XjO⟩,⟨(R (R Xie u75 75) u89 89),(zp true [21,22,37] [] 0 0 (by decide)),(R (R Xie u75 75) u89 89),(R (R Xie u75 75) u89 89)⟩,⟨(R u48 XbW 48),(R XyG u116 116),(R u48 XbW 48),(R u48 XbW 48)⟩,⟨Xni,XBs,Xni,Xni⟩⟩,⟨⟨(R u11 XbM 11),XsZ,(R u11 XbM 11),(R u11 XbM 11)⟩,⟨(R u32 Xro 32),XFs,(R u32 Xro 32),(R u32 Xro 32)⟩,⟨(R u112 Xcy 112),XGw,(R u112 Xcy 112),(R u112 Xcy 112)⟩,⟨Xrp,(zp false [6,20,58] [] 0 0 (by decide)),Xrp,Xrp⟩⟩,⟨⟨(R u50 Xrq 50),XCF,(R u50 Xrq 50),(R u50 Xrq 50)⟩,⟨Xrr,XGB,Xrr,Xrr⟩,⟨(R u50 XkF 50),(R Xxt u116 116),(R u50 XkF 50),(R u50 XkF 50)⟩,⟨Xlh,(zp false [9,40,58] [] 0 0 (by decide)),Xlh,Xlh⟩⟩⟩,⟨⟨⟨XiV,XuB,(zp false [20,40,57] [] 0 0 (by decide)),XiV⟩,⟨(R u32 Xrs 32),(zp true [14,61,62] [] 0 0 (by decide)),(R u32 Xrs 32),(R u32 Xrs 32)⟩,⟨Xrt,Xvw,Xrt,Xrt⟩,⟨Xkh,(zp false [3,36,57] [] 0 0 (by decide)),Xkh,Xkh⟩⟩,⟨⟨(R u11 (R u1 XjL 1) 11),XBt,(R Xxj u118 118),(R u11 (R u1 XjL 1) 11)⟩,⟨(R u96 Xce 96),(zp true [21,37,61] [] 0 0 (by decide)),(R u96 Xce 96),(R u96 Xce 96)⟩,⟨(R Xru u13 13),(R Xvk u89 89),(R Xru u13 13),(R Xru u13 13)⟩,⟨(R u48 (R u32 XmM 32) 48),(R (zp false [5,34,51] [] 0 0 (by decide)) u116 116),(R u48 (R u32 XmM 32) 48),(R u48 (R u32 XmM 32) 48)⟩⟩,⟨⟨(R u77 Xrv 77),Xyw,(R u77 Xrv 77),(R u77 Xrv 77)⟩,⟨(R u96 XgF 96),XzY,(R u96 XgF 96),(R u96 XgF 96)⟩,⟨(R u112 XaC 112),(R Xzu u89 89),(R u112 XaC 112),(R u112 XaC 112)⟩,⟨Xkd,Xva,Xkd,Xkd⟩⟩,⟨⟨XgW,(zp true [13,22,38] [] 0 0 (by decide)),XgW,XgW⟩,⟨(R Xhx u97 97),(zp true [37,44,61] [] 0 0 (by decide)),(R Xhx u97 97),(R Xhx u97 97)⟩,⟨Xnd,(zp false [3,5,17] [] 0 0 (by decide)),Xnd,Xnd⟩,⟨Xng,(R Xyy u116 116),Xng,Xng⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 XiT 1),XAR,(zp false [17,34,58] [] 0 0 (by decide)),(R u1 XiT 1)⟩,⟨(R XcW u81 81),Xtc,(R XcW u81 81),(R XcW u81 81)⟩,⟨Xfy,(zp true [41,42,62] [] 0 0 (by decide)),Xfy,Xfy⟩,⟨(R u113 XmU 113),XAE,(R u113 XmU 113),(R u113 XmU 113)⟩⟩,⟨⟨(R XjA u66 66),(zp true [7,22,26] [] 0 0 (by decide)),(R (zp false [24,36,54] [] 0 0 (by decide)) u89 89),(R XjA u66 66)⟩,⟨Xrw,Xyb,Xrw,Xrw⟩,⟨(R u98 XgX 98),XEN,(R u98 XgX 98),(R u98 XgX 98)⟩,⟨(R (R Xlj u53 53) u57 57),(zp false [5,6,17] [] 0 0 (by decide)),(R (R Xlj u53 53) u57 57),(R (R Xlj u53 53) u57 57)⟩⟩,⟨⟨XIl,XCC,(R XAb u116 116),XIl⟩,⟨(R u32 XfK 32),XAG,(R u32 XfK 32),(R u32 XfK 32)⟩,⟨(R u48 Xhu 48),(R (zp false [17,24] [15] 1 0 (by decide)) u89 89),(R u48 Xhu 48),(R u48 Xhu 48)⟩,⟨XaD,(R XHa u118 118),XaD,XaD⟩⟩,⟨⟨XcA,XCt,XcA,XcA⟩,⟨(R (R u98 (R (R XgO u66 66) u97 97) 98) u114 114),XEB,(R (R u98 (R (R XgO u66 66) u97 97) 98) u114 114),(R (R u98 (R (R XgO u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 (R u83 Xgl 83) 113),(R Xty u118 118),(R u113 (R u83 Xgl 83) 113),(R u113 (R u83 Xgl 83) 113)⟩,⟨XmK,XFk,XmK,XmK⟩⟩⟩,⟨⟨⟨XIm,XcR,(R XAO u116 116),XIm⟩,⟨XgI,(zp true [14,25,28] [] 0 0 (by decide)),XgI,XgI⟩,⟨Xib,XyP,Xib,Xib⟩,⟨Xrx,(zp false [3,17,34] [] 0 0 (by decide)),Xrx,Xrx⟩⟩,⟨⟨Xjb,XEM,(R (R XFP u89 89) u118 118),Xjb⟩,⟨(R XaT u89 89),(zp true [19,37,62] [] 0 0 (by decide)),(R XaT u89 89),(R XaT u89 89)⟩,⟨Xex,XGE,Xex,Xex⟩,⟨Xkc,Xzp,Xkc,Xkc⟩⟩,⟨⟨(R u11 XcO 11),XAZ,(R u11 XcO 11),(R u11 XcO 11)⟩,⟨(R u96 XfQ 96),(zp true [22,38,62] [] 0 0 (by decide)),(R u96 XfQ 96),(R u96 XfQ 96)⟩,⟨(R u48 Xfv 48),(zp false [20,40] [15] 1 0 (by decide)),(R u48 Xfv 48),(R u48 Xfv 48)⟩,⟨XjZ,(zp false [6,17,34] [] 0 0 (by decide)),XjZ,XjZ⟩⟩,⟨⟨Xeb,XxY,Xeb,Xeb⟩,⟨XfL,Xxw,XfL,XfL⟩,⟨(R u113 XjT 113),XGk,(R u113 XjT 113),(R u113 XjT 113)⟩,⟨XkE,(R XtL u118 118),XkE,XkE⟩⟩⟩,⟨⟨⟨(R u1 XjE 1),XAW,(R (R XDC u89 89) u116 116),(R u1 XjE 1)⟩,⟨(R u83 Xry 83),(zp true [14,37,62] [] 0 0 (by decide)),(R u83 Xry 83),(R u83 Xry 83)⟩,⟨(R u112 Xec 112),(zp false [3,9] [63] 0 1 (by decide)),(R u112 Xec 112),(R u112 Xec 112)⟩,⟨(R (R Xnx u51 51) u57 57),(R (R Xvq u89 89) u116 116),(R (R Xnx u51 51) u57 57),(R (R Xnx u51 51) u57 57)⟩⟩,⟨⟨XIn,(zp true [11,13,26] [] 0 0 (by decide)),(R XyN u118 118),XIn⟩,⟨(R u32 XeF 32),XAu,(R u32 XeF 32),(R u32 XeF 32)⟩,⟨(R u112 XaA 112),XzD,(R u112 XaA 112),(R u112 XaA 112)⟩,⟨Xly,XCp,Xly,Xly⟩⟩,⟨⟨(R XfR u75 75),(zp true [11,25,37] [] 0 0 (by decide)),(R XfR u75 75),(R XfR u75 75)⟩,⟨(R u96 Xfw 96),Xzb,(R u96 Xfw 96),(R u96 Xfw 96)⟩,⟨(R u112 XcZ 112),(R XDY u89 89),(R u112 XcZ 112),(R u112 XcZ 112)⟩,⟨Xkw,(R (R XCg u89 89) u118 118),Xkw,Xkw⟩⟩,⟨⟨(R (R (R Xdk u66 66) u81 81) u114 114),(zp true [13,14,42] [] 0 0 (by decide)),(R (R (R Xdk u66 66) u81 81) u114 114),(R (R (R Xdk u66 66) u81 81) u114 114)⟩,⟨(R (R Xgt u33 33) u53 53),(zp true [35,44,55] [] 0 0 (by decide)),(R (R Xgt u33 33) u53 53),(R (R Xgt u33 33) u53 53)⟩,⟨Xnz,(R XuI u118 118),Xnz,Xnz⟩,⟨Xnp,(R XwJ u116 116),Xnp,Xnp⟩⟩⟩,⟨⟨⟨XIo,XBS,(R (zp false [20,51,54] [] 0 0 (by decide)) u116 116),XIo⟩,⟨(R u32 XgR 32),(zp true [19,22,25] [] 0 0 (by decide)),(R u32 XgR 32),(R u32 XgR 32)⟩,⟨(R XeL u97 97),XCQ,(R XeL u97 97),(R XeL u97 97)⟩,⟨Xnb,XAU,Xnb,Xnb⟩⟩,⟨⟨(R u65 XIp 65),XCq,(R XBM u116 116),(R u65 XIp 65)⟩,⟨Xrz,(zp true [21,38,61] [] 0 0 (by decide)),Xrz,Xrz⟩,⟨(R u77 Xik 77),XCD,(R u77 Xik 77),(R u77 Xik 77)⟩,⟨(R u112 (R u96 XmY 96) 112),XxU,(R u112 (R u96 XmY 96) 112),(R u112 (R u96 XmY 96) 112)⟩⟩,⟨⟨(R u77 XrA 77),XvK,(R u77 XrA 77),(R u77 XrA 77)⟩,⟨(R u96 Xhh 96),(zp true [26,37,55] [] 0 0 (by decide)),(R u96 Xhh 96),(R u96 Xhh 96)⟩,⟨(R u112 Xbb 112),XwT,(R u112 Xbb 112),(R u112 Xbb 112)⟩,⟨XlZ,(R XFV u116 116),XlZ,XlZ⟩⟩,⟨⟨Xdr,XtM,Xdr,Xdr⟩,⟨XdO,(zp true [37,59,61] [] 0 0 (by decide)),XdO,XdO⟩,⟨Xnq,(zp false [3,5,36] [] 0 0 (by decide)),Xnq,Xnq⟩,⟨XrB,(zp false [17,20,60] [] 0 0 (by decide)),XrB,XrB⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 XIq 1),(zb 54 2 (by decide)),(R (R Xtn u89 89) u118 118),(R u1 XIq 1)⟩,⟨(R u83 XrC 83),XuH,(R u83 XrC 83),(R u83 XrC 83)⟩,⟨(R u98 Xat 98),XCo,(R u98 Xat 98),(R u98 Xat 98)⟩,⟨XrD,(zp false [3,5,57] [] 0 0 (by decide)),XrD,XrD⟩⟩,⟨⟨Xja,Xze,(R XuJ u118 118),Xja⟩,⟨(R u96 Xht 96),XyL,(R u96 Xht 96),(R u96 Xht 96)⟩,⟨(R Xhs u34 34),XsX,(R Xhs u34 34),(R Xhs u34 34)⟩,⟨Xmp,(R (zp false [3,51,54] [] 0 0 (by decide)) u116 116),Xmp,Xmp⟩⟩,⟨⟨XiJ,XGO,(R XGo u118 118),XiJ⟩,⟨(R u77 Xgk 77),(zp true [21,55,59] [] 0 0 (by decide)),(R u77 Xgk 77),(R u77 Xgk 77)⟩,⟨(R u77 Xen 77),(R (zp false [9,53] [15] 1 0 (by decide)) u118 118),(R u77 Xen 77),(R u77 Xen 77)⟩,⟨XkD,(R XyQ u118 118),XkD,XkD⟩⟩,⟨⟨(R u77 Xbr 77),(zp true [11,28,59] [] 0 0 (by decide)),(R u77 Xbr 77),(R u77 Xbr 77)⟩,⟨(R u96 XbZ 96),(zp true [26,38,62] [] 0 0 (by decide)),(R u96 XbZ 96),(R u96 XbZ 96)⟩,⟨(R u113 XdG 113),XxO,(R u113 XdG 113),(R u113 XdG 113)⟩,⟨Xnj,(R Xtw u118 118),Xnj,Xnj⟩⟩⟩,⟨⟨⟨(R u1 XIr 1),Xjl,(zp false [17,36,54] [] 0 0 (by decide)),(R u1 XIr 1)⟩,⟨Xfz,XxE,Xfz,Xfz⟩,⟨XrE,XEp,XrE,XrE⟩,⟨(R u113 Xky 113),(zp false [3,9,34] [] 0 0 (by decide)),(R u113 Xky 113),(R u113 Xky 113)⟩⟩,⟨⟨XIs,(zp true [7,22,55] [] 0 0 (by decide)),(R XtZ u89 89),XIs⟩,⟨Xfu,XCI,Xfu,Xfu⟩,⟨XbP,(R XFJ u118 118),XbP,XbP⟩,⟨Xne,Xxx,Xne,Xne⟩⟩,⟨⟨XjI,XHb,(R (zp false [51,58,60] [] 0 0 (by decide)) u116 116),XjI⟩,⟨(R u32 Xgr 32),Xvg,(R u32 Xgr 32),(R u32 Xgr 32)⟩,⟨(R u48 XhR 48),(R Xww u116 116),(R u48 XhR 48),(R u48 XhR 48)⟩,⟨Xno,XtI,Xno,Xno⟩⟩,⟨⟨(R u77 Xdb 77),XDn,(R u77 Xdb 77),(R u77 Xdb 77)⟩,⟨(R (R Xhq u33 33) u51 51),Xvt,(R (R Xhq u33 33) u51 51),(R (R Xhq u33 33) u51 51)⟩,⟨(R u50 XeI 50),(zp false [36,58] [15] 1 0 (by decide)),(R u50 XeI 50),(R u50 XeI 50)⟩,⟨XmN,(R XGi u116 116),XmN,XmN⟩⟩⟩,⟨⟨⟨XIt,(zb 62 3 (by decide)),(R XFn u118 118),XIt⟩,⟨(R XrF u118 118),(zp true [14,26,38] [] 0 0 (by decide)),(R XrF u118 118),(R XrF u118 118)⟩,⟨(R u48 XrG 48),XDv,(R u48 XrG 48),(R u48 XrG 48)⟩,⟨XrH,(zp false [3,17,54] [] 0 0 (by decide)),XrH,XrH⟩⟩,⟨⟨XIu,(zp true [7,42,55] [] 0 0 (by decide)),(R XGK u118 118),XIu⟩,⟨(R u11 Xdz 11),XCb,(R u11 Xdz 11),(R u11 Xdz 11)⟩,⟨(R XeY u75 75),(R XAy u89 89),(R XeY u75 75),(R XeY u75 75)⟩,⟨XrI,(R XwP u89 89),XrI,XrI⟩⟩,⟨⟨(R u11 XrJ 11),XFz,(R u11 XrJ 11),(R u11 XrJ 11)⟩,⟨(R u32 Xet 32),XAS,(R u32 Xet 32),(R u32 Xet 32)⟩,⟨(R u48 XrK 48),(R (zp false [20,53] [63] 0 0 (by decide)) u118 118),(R u48 XrK 48),(R u48 XrK 48)⟩,⟨XrL,(zp false [6,17,54] [] 0 0 (by decide)),XrL,XrL⟩⟩,⟨⟨(R u112 (R u96 Xek 96) 112),(zp true [11,55,59] [] 0 0 (by decide)),(R u112 (R u96 Xek 96) 112),(R u112 (R u96 Xek 96) 112)⟩,⟨(R u98 XrM 98),Xyr,(R u98 XrM 98),(R u98 XrM 98)⟩,⟨(R u50 Xlf 50),(R (R (zp false [51,53] [15] 1 0 (by decide)) u116 116) u118 118),(R u50 Xlf 50),(R u50 Xlf 50)⟩,⟨XrN,(R (zp false [9,36,53] [] 0 0 (by decide)) u118 118),XrN,XrN⟩⟩⟩,⟨⟨⟨(R u65 XIv 65),XEE,(zp false [20,36,40] [] 0 0 (by decide)),(R u65 XIv 65)⟩,⟨XrO,(zp true [14,42,55] [] 0 0 (by decide)),XrO,XrO⟩,⟨(R XrP u33 33),XAX,(R XrP u33 33),(R XrP u33 33)⟩,⟨XrQ,(R Xwm u118 118),XrQ,XrQ⟩⟩,⟨⟨XiS,(zp true [11,13,42] [] 0 0 (by decide)),(zp false [36,40,60] [] 0 0 (by decide)),XiS⟩,⟨(R u96 Xdf 96),XBq,(R u96 Xdf 96),(R u96 Xdf 96)⟩,⟨(R u112 Xde 112),XAK,(R u112 Xde 112),(R u112 Xde 112)⟩,⟨XrR,(R (zp false [5,24,40] [] 0 0 (by decide)) u89 89),XrR,XrR⟩⟩,⟨⟨(R u77 XrS 77),(zp true [11,25,59] [] 0 0 (by decide)),(R u77 XrS 77),(R u77 XrS 77)⟩,⟨(R u96 XfX 96),(zp true [25,42,44] [] 0 0 (by decide)),(R u96 XfX 96),(R u96 XfX 96)⟩,⟨(R u112 XfC 112),(R (R XuQ u89 89) u118 118),(R u112 XfC 112),(R u112 XfC 112)⟩,⟨XrT,Xtk,XrT,XrT⟩⟩,⟨⟨(R u83 Xan 83),XHe,(R u83 Xan 83),(R u83 Xan 83)⟩,⟨XrU,Xub,XrU,XrU⟩,⟨(R (R XmS u51 51) u53 53),Xzl,(R (R XmS u51 51) u53 53),(R (R XmS u51 51) u53 53)⟩,⟨XrV,(R (zp false [9,53,58] [] 0 0 (by decide)) u118 118),XrV,XrV⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 XIw 65),XDt,(R XEk u89 89),(R u65 XIw 65)⟩,⟨(R (R XhV u17 17) u53 53),XBY,(R (R XhV u17 17) u53 53),(R (R XhV u17 17) u53 53)⟩,⟨(R u98 XgA 98),(zp true [38,44,62] [] 0 0 (by decide)),(R u98 XgA 98),(R u98 XgA 98)⟩,⟨XrW,XFO,XrW,XrW⟩⟩,⟨⟨XIx,(zp true [7,21,22] [] 0 0 (by decide)),(R (R XFE u89 89) u116 116),XIx⟩,⟨(R u96 XhQ 96),XzI,(R u96 XhQ 96),(R u96 XhQ 96)⟩,⟨XfN,(zp false [5,17] [63] 0 1 (by decide)),XfN,XfN⟩,⟨XmC,(R (zp false [3,53,54] [] 0 0 (by decide)) u118 118),XmC,XmC⟩⟩,⟨⟨XiP,XEr,XzW,XiP⟩,⟨XgM,XDi,XgM,XgM⟩,⟨(R u77 XeN 77),(zp false [9,57] [15] 1 0 (by decide)),(R u77 XeN 77),(R u77 XeN 77)⟩,⟨XjV,(zp false [5,40,60] [] 0 0 (by decide)),XjV,XjV⟩⟩,⟨⟨(R u77 XhD 77),XEi,(R u77 XhD 77),(R u77 XhD 77)⟩,⟨(R u96 Xag 96),(zp true [26,42,59] [] 0 0 (by decide)),(R u96 Xag 96),(R u96 Xag 96)⟩,⟨(R u50 (R u49 Xeg 49) 50),XyJ,(R u50 (R u49 Xeg 49) 50),(R u50 (R u49 Xeg 49) 50)⟩,⟨Xmw,(zp false [9,17,34] [] 0 0 (by decide)),Xmw,Xmw⟩⟩⟩,⟨⟨⟨XjH,XbE,(R XvX u116 116),XjH⟩,⟨XfZ,(zp true [14,22,26] [] 0 0 (by decide)),XfZ,XfZ⟩,⟨XrX,(zp true [42,59,61] [] 0 0 (by decide)),XrX,XrX⟩,⟨XkM,(R XyM u118 118),XkM,XkM⟩⟩,⟨⟨XiW,XDV,(R (R (R XEU u89 89) u116 116) u118 118),XiW⟩,⟨XdR,XDD,XdR,XdR⟩,⟨(R u11 Xav 11),Xzr,(R u11 Xav 11),(R u11 Xav 11)⟩,⟨Xms,Xys,Xms,Xms⟩⟩,⟨⟨(R XjN u66 66),XDM,(R XuA u118 118),(R XjN u66 66)⟩,⟨(R u96 XgT 96),Xwc,(R u96 XgT 96),(R u96 XgT 96)⟩,⟨(R u112 Xgx 112),(zp false [17,60] [15] 1 0 (by decide)),(R u112 Xgx 112),(R u112 Xgx 112)⟩,⟨XkH,XuD,XkH,XkH⟩⟩,⟨⟨Xhi,XAM,Xhi,Xhi⟩,⟨XrY,(zp true [28,38,44] [] 0 0 (by decide)),XrY,XrY⟩,⟨Xfj,(R XBJ u116 116),Xfj,Xfj⟩,⟨XmZ,(R (zp false [9,24,36] [] 0 0 (by decide)) u89 89),XmZ,XmZ⟩⟩⟩,⟨⟨⟨(R (R XIy u66 66) u67 67),(zp true [7,11,14] [] 0 0 (by decide)),(zp false [17,54,58] [] 0 0 (by decide)),(R (R XIy u66 66) u67 67)⟩,⟨XfG,(zp true [14,26,62] [] 0 0 (by decide)),XfG,XfG⟩,⟨(R u112 Xfd 112),(zp false [54] [15,63] 0 1 (by decide)),(R u112 Xfd 112),(R u112 Xfd 112)⟩,⟨(R Xkp u114 114),(zp false [3,20,36] [] 0 0 (by decide)),(R Xkp u114 114),(R Xkp u114 114)⟩⟩,⟨⟨(R XIz u67 67),(zp true [7,59,61] [] 0 0 (by decide)),(R XAF u116 116),(R XIz u67 67)⟩,⟨(R u11 XbX 11),XCX,(R u11 XbX 11),(R u11 XbX 11)⟩,⟨(R u48 XrZ 48),XBu,(R u48 XrZ 48),(R u48 XrZ 48)⟩,⟨(R Xkn u118 118),(R Xuc u116 116),(R Xkn u118 118),(R Xkn u118 118)⟩⟩,⟨⟨(R u11 Xfq 11),(zp true [11,22,55] [] 0 0 (by decide)),(R u11 Xfq 11),(R u11 Xfq 11)⟩,⟨(R u32 XcU 32),Xyf,(R u32 XcU 32),(R u32 XcU 32)⟩,⟨(R u112 XfW 112),(zp false [20,57] [15] 1 0 (by decide)),(R u112 XfW 112),(R u112 XfW 112)⟩,⟨Xkl,(zp false [6,20,40] [] 0 0 (by decide)),Xkl,Xkl⟩⟩,⟨⟨XeK,XFl,XeK,XeK⟩,⟨(R u98 Xsa 98),XvF,(R u98 Xsa 98),(R u98 Xsa 98)⟩,⟨Xls,(R XAh u116 116),Xls,Xls⟩,⟨XmR,XvA,XmR,XmR⟩⟩⟩,⟨⟨⟨(R u77 (R u65 XIA 65) 77),(zp true [7,13,25] [] 0 0 (by decide)),(R XtO u116 116),(R u77 (R u65 XIA 65) 77)⟩,⟨(R u83 Xsb 83),(zp true [14,55,59] [] 0 0 (by decide)),(R u83 Xsb 83),(R u83 Xsb 83)⟩,⟨Xsc,(R XFx u116 116),Xsc,Xsc⟩,⟨XkS,XsI,XkS,XkS⟩⟩,⟨⟨(R u11 (R u1 XiC 1) 11),XEf,(R (zp false [36,51,58] [] 0 0 (by decide)) u116 116),(R u11 (R u1 XiC 1) 11)⟩,⟨(R u96 XdF 96),(zp true [21,37,42] [] 0 0 (by decide)),(R u96 XdF 96),(R u96 XdF 96)⟩,⟨XfH,XxW,XfH,XfH⟩,⟨Xsd,(R (zp false [5,24,57] [] 0 0 (by decide)) u89 89),Xsd,Xsd⟩⟩,⟨⟨(R u77 Xse 77),XBk,(R u77 Xse 77),(R u77 Xse 77)⟩,⟨(R u32 Xcz 32),(zp true [25,61,62] [] 0 0 (by decide)),(R u32 Xcz 32),(R u32 Xcz 32)⟩,⟨(R u112 Xgc 112),(R XFL u89 89),(R u112 Xgc 112),(R u112 Xgc 112)⟩,⟨XlJ,(zp false [6,36,58] [] 0 0 (by decide)),XlJ,XlJ⟩⟩,⟨⟨(R u83 (R (R Xsf u67 67) u81 81) 83),(zp true [13,21,62] [] 0 0 (by decide)),(R u83 (R (R Xsf u67 67) u81 81) 83),(R u83 (R (R Xsf u67 67) u81 81) 83)⟩,⟨(R Xbl u97 97),(zp true [37,42,55] [] 0 0 (by decide)),(R Xbl u97 97),(R Xbl u97 97)⟩,⟨Xmf,Xtd,Xmf,Xmf⟩,⟨Xab,(zp false [17,20,34] [] 0 0 (by decide)),Xab,Xab⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Xjj 1),(zb 55 4 (by decide)),(R XxP u118 118),(R u1 Xjj 1)⟩,⟨XgB,Xzk,XgB,XgB⟩,⟨Xhc,Xts,Xhc,Xhc⟩,⟨(R Xkb u118 118),XDg,(R Xkb u118 118),(R Xkb u118 118)⟩⟩,⟨⟨XIB,XsW,(R XGz u89 89),XIB⟩,⟨(R (R Xgw u17 17) u57 57),XAP,(R (R Xgw u17 17) u57 57),(R (R Xgw u17 17) u57 57)⟩,⟨(R u98 Xgv 98),(R (zp false [5,24] [63] 0 1 (by decide)) u89 89),(R u98 Xgv 98),(R u98 Xgv 98)⟩,⟨XlU,XCO,XlU,XlU⟩⟩,⟨⟨XIC,XFi,(R (R XHj u116 116) u118 118),XIC⟩,⟨Xho,XGL,Xho,Xho⟩,⟨(R u48 Xdn 48),(zp false [9,60] [15] 1 0 (by decide)),(R u48 Xdn 48),(R u48 Xdn 48)⟩,⟨Xaa,(R (zp false [5,51,58] [] 0 0 (by decide)) u116 116),Xaa,Xaa⟩⟩,⟨⟨(R XfY u13 13),XFa,(R XfY u13 13),(R XfY u13 13)⟩,⟨(R (R u98 (R Xsg u97 97) 98) u114 114),Xxl,(R (R u98 (R Xsg u97 97) 98) u114 114),(R (R u98 (R Xsg u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Xch 49) 50),(R XzG u116 116),(R u50 (R u49 Xch 49) 50),(R u50 (R u49 Xch 49) 50)⟩,⟨XkN,(R XBH u118 118),XkN,XkN⟩⟩⟩,⟨⟨⟨Xjt,Xwo,XGT,Xjt⟩,⟨XcB,(zp true [14,22,55] [] 0 0 (by decide)),XcB,XcB⟩,⟨Xsh,(zp true [44,55,61] [] 0 0 (by decide)),Xsh,Xsh⟩,⟨(R u50 Xsi 50),XvZ,(R u50 Xsi 50),(R u50 Xsi 50)⟩⟩,⟨⟨XID,(zp true [7,28,62] [] 0 0 (by decide)),(R (R (zp false [24,51,60] [] 0 0 (by decide)) u89 89) u116 116),XID⟩,⟨Xey,XAj,Xey,Xey⟩,⟨Xcw,(zp false [5,60] [63] 0 1 (by decide)),Xcw,Xcw⟩,⟨XmG,XFH,XmG,XmG⟩⟩,⟨⟨(R u11 Xgs 11),(zp true [11,21,44] [] 0 0 (by decide)),(R u11 Xgs 11),(R u11 Xgs 11)⟩,⟨(R u96 Xhv 96),XDu,(R u96 Xhv 96),(R u96 Xhv 96)⟩,⟨(R u112 XgZ 112),Xxr,(R u112 XgZ 112),(R u112 XgZ 112)⟩,⟨Xsj,(zp false [6,9,58] [] 0 0 (by decide)),Xsj,Xsj⟩⟩,⟨⟨(R u77 Xsk 77),(zp true [11,42,55] [] 0 0 (by decide)),(R u77 Xsk 77),(R u77 Xsk 77)⟩,⟨(R (R Xsl u67 67) u97 97),XAk,(R (R Xsl u67 67) u97 97),(R (R Xsl u67 67) u97 97)⟩,⟨(R u113 XlA 113),(zp false [40,54] [15] 1 0 (by decide)),(R u113 XlA 113),(R u113 XlA 113)⟩,⟨Xlr,(R (zp false [9,24,54] [] 0 0 (by decide)) u89 89),Xlr,Xlr⟩⟩⟩,⟨⟨⟨(R u1 Xiv 1),(zp true [7,11,28] [] 0 0 (by decide)),Xwk,(R u1 Xiv 1)⟩,⟨(R Xsm u19 19),XGJ,(R Xsm u19 19),(R Xsm u19 19)⟩,⟨(R u112 XfF 112),XGZ,(R u112 XfF 112),(R u112 XfF 112)⟩,⟨XkC,(zp false [3,20,57] [] 0 0 (by decide)),XkC,XkC⟩⟩,⟨⟨Xis,Xzq,(R XBB u118 118),Xis⟩,⟨XaB,Xtf,XaB,XaB⟩,⟨(R u48 XdX 48),(R XCr u116 116),(R u48 XdX 48),(R u48 XdX 48)⟩,⟨Xkz,XEX,Xkz,Xkz⟩⟩,⟨⟨(R u11 XdN 11),XwH,(R u11 XdN 11),(R u11 XdN 11)⟩,⟨(R u96 Xha 96),(zp true [25,28,42] [] 0 0 (by decide)),(R u96 Xha 96),(R u96 Xha 96)⟩,⟨(R u112 Xez 112),Xta,(R u112 Xez 112),(R u112 Xez 112)⟩,⟨Xsn,(R XEO u89 89),Xsn,Xsn⟩⟩,⟨⟨(R u50 Xso 50),(zp true [13,14,26] [] 0 0 (by decide)),(R u50 Xso 50),(R u50 Xso 50)⟩,⟨(R (R Xsp u33 33) u53 53),Xtg,(R (R Xsp u33 33) u53 53),(R (R Xsp u33 33) u53 53)⟩,⟨XlD,(R (zp false [53,54] [15] 1 0 (by decide)) u118 118),XlD,XlD⟩,⟨Xnc,(zp false [9,40,60] [] 0 0 (by decide)),Xnc,Xnc⟩⟩⟩,⟨⟨⟨XIE,Xyj,(zp false [20,40,58] [] 0 0 (by decide)),XIE⟩,⟨(R u32 XcL 32),XAD,(R u32 XcL 32),(R u32 XcL 32)⟩,⟨(R Xsq u97 97),(zp false [3,54] [63] 0 1 (by decide)),(R Xsq u97 97),(R Xsq u97 97)⟩,⟨Xlg,(zp false [3,36,58] [] 0 0 (by decide)),Xlg,Xlg⟩⟩,⟨⟨(R u11 (R u1 XiH 1) 11),XEY,XEz,(R u11 (R u1 XiH 1) 11)⟩,⟨(R u96 Xef 96),(zp true [21,37,62] [] 0 0 (by decide)),(R u96 Xef 96),(R u96 Xef 96)⟩,⟨Xsr,(R (zp false [9,24] [63] 0 1 (by decide)) u89 89),Xsr,Xsr⟩,⟨(R u48 (R u32 Xkf 32) 48),(R Xxa u118 118),(R u48 (R u32 Xkf 32) 48),(R u48 (R u32 Xkf 32) 48)⟩⟩,⟨⟨(R u77 Xss 77),XCh,(R u77 Xss 77),(R u77 Xss 77)⟩,⟨(R u96 XaV 96),XDH,(R u96 XaV 96),(R u96 XaV 96)⟩,⟨(R u112 XcE 112),XDd,(R u112 XcE 112),(R u112 XcE 112)⟩,⟨Xst,(zp false [6,40,60] [] 0 0 (by decide)),Xst,Xst⟩⟩,⟨⟨Xsu,(zp true [13,25,61] [] 0 0 (by decide)),Xsu,Xsu⟩,⟨XbN,(zp true [37,44,62] [] 0 0 (by decide)),XbN,XbN⟩,⟨Xku,XAs,Xku,Xku⟩,⟨Xkx,(R XCj u118 118),Xkx,Xkx⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 XIF 1),(zb 58 4 (by decide)),(zp false [17,34,60] [] 0 0 (by decide)),(R u1 XIF 1)⟩,⟨(R XeX u81 81),XwK,(R XeX u81 81),(R XeX u81 81)⟩,⟨Xsv,XwZ,Xsv,Xsv⟩,⟨(R u113 Xkm 113),XEm,(R u113 Xkm 113),(R u113 Xkm 113)⟩⟩,⟨⟨(R Xiw u66 66),XwE,(R (zp false [24,36,57] [] 0 0 (by decide)) u89 89),(R Xiw u66 66)⟩,⟨XgY,XBL,XgY,XgY⟩,⟨Xbn,XuN,Xbn,Xbn⟩,⟨Xsw,XwD,Xsw,Xsw⟩⟩,⟨⟨XIG,XGg,(R (zp false [51,54,58] [] 0 0 (by decide)) u116 116),XIG⟩,⟨(R u32 XhN 32),XEo,(R u32 XhN 32),(R u32 XhN 32)⟩,⟨(R u48 XbK 48),XHc,(R u48 XbK 48),(R u48 XbK 48)⟩,⟨Xac,(R (zp false [5,53,58] [] 0 0 (by decide)) u118 118),Xac,Xac⟩⟩,⟨⟨(R u77 XeB 77),(zp true [11,37,62] [] 0 0 (by decide)),(R u77 XeB 77),(R u77 XeB 77)⟩,⟨Xsx,Xuy,Xsx,Xsx⟩,⟨(R u113 Xsy 113),Xxf,(R u113 Xsy 113),(R u113 Xsy 113)⟩,⟨XnG,Xvl,XnG,XnG⟩⟩⟩,⟨⟨⟨Xip,(zb 61 4 (by decide)),(R XEw u116 116),Xip⟩,⟨XaY,(zp true [14,25,41] [] 0 0 (by decide)),XaY,XaY⟩,⟨Xay,XCA,Xay,Xay⟩,⟨XkO,XDr,XkO,XkO⟩⟩,⟨⟨Xjv,(zp true [7,37,59] [] 0 0 (by decide)),(R (zp false [24,54,58] [] 0 0 (by decide)) u89 89),Xjv⟩,⟨(R XcY u89 89),Xxv,(R XcY u89 89),(R XcY u89 89)⟩,⟨(R XgC u75 75),(zp false [6,17] [63] 0 1 (by decide)),(R XgC u75 75),(R XgC u75 75)⟩,⟨Xsz,(zp false [5,9,57] [] 0 0 (by decide)),Xsz,Xsz⟩⟩,⟨⟨(R u11 XsA 11),XEF,(R u11 XsA 11),(R u11 XsA 11)⟩,⟨(R u96 XhS 96),(zp true [22,42,55] [] 0 0 (by decide)),(R u96 XhS 96),(R u96 XhS 96)⟩,⟨(R u48 XsB 48),XuF,(R u48 XsB 48),(R u48 XsB 48)⟩,⟨XkX,Xzg,XkX,XkX⟩⟩,⟨⟨(R u48 (R u32 Xge 32) 48),(zp true [11,44,55] [] 0 0 (by decide)),(R u48 (R u32 Xge 32) 48),(R u48 (R u32 Xge 32) 48)⟩,⟨XsC,XBg,XsC,XsC⟩,⟨(R u113 XkR 113),Xwj,(R u113 XkR 113),(R u113 XkR 113)⟩,⟨XlC,(zp false [9,34,57] [] 0 0 (by decide)),XlC,XlC⟩⟩⟩,⟨⟨⟨(R u1 XiA 1),(zp true [7,11,44] [] 0 0 (by decide)),(R (R XHg u89 89) u118 118),(R u1 XiA 1)⟩,⟨(R u83 Xgg 83),Xto,(R u83 Xgg 83),(R u83 Xgg 83)⟩,⟨(R u112 Xgf 112),XAd,(R u112 Xgf 112),(R u112 Xgf 112)⟩,⟨(R (R XjU u51 51) u57 57),(R (R XyY u89 89) u118 118),(R (R XjU u51 51) u57 57),(R (R XjU u51 51) u57 57)⟩⟩,⟨⟨XjB,(zp true [11,13,28] [] 0 0 (by decide)),(R XCy u116 116),XjB⟩,⟨(R u32 XgK 32),(zp true [21,25,41] [] 0 0 (by decide)),(R u32 XgK 32),(R u32 XgK 32)⟩,⟨(R u112 XcC 112),XDl,(R u112 XcC 112),(R u112 XcC 112)⟩,⟨Xmv,(R XFS u116 116),Xmv,Xmv⟩⟩,⟨⟨(R XhT u75 75),XDX,(R XhT u75 75),(R XhT u75 75)⟩,⟨(R u96 XhC 96),XCM,(R u96 XhC 96),(R u96 XhC 96)⟩,⟨(R u112 Xfa 112),(R XtW u89 89),(R u112 Xfa 112),(R u112 Xfa 112)⟩,⟨Xlx,(R XvJ u89 89),Xlx,Xlx⟩⟩,⟨⟨(R (R (R Xfl u66 66) u81 81) u114 114),(zp true [13,14,44] [] 0 0 (by decide)),(R (R (R Xfl u66 66) u81 81) u114 114),(R (R (R Xfl u66 66) u81 81) u114 114)⟩,⟨(R (R XaL u33 33) u53 53),(zp true [35,44,59] [] 0 0 (by decide)),(R (R XaL u33 33) u53 53),(R (R XaL u33 33) u53 53)⟩,⟨XjX,(R Xyo u118 118),XjX,XjX⟩,⟨XkI,(R (zp false [9,51,58] [] 0 0 (by decide)) u116 116),XkI,XkI⟩⟩⟩,⟨⟨⟨Xjq,(zp true [7,14,22] [] 0 0 (by decide)),(R XEJ u116 116),Xjq⟩,⟨(R u32 Xbh 32),Xui,(R u32 Xbh 32),(R u32 Xbh 32)⟩,⟨(R XgQ u97 97),(zp false [3,60] [15] 1 0 (by decide)),(R XgQ u97 97),(R XgQ u97 97)⟩,⟨XsD,(zp false [3,40,57] [] 0 0 (by decide)),XsD,XsD⟩⟩,⟨⟨(R u77 (R u65 XIH 65) 77),XFT,(R XFq u116 116),(R u77 (R u65 XIH 65) 77)⟩,⟨Xae,XvP,Xae,Xae⟩,⟨XsE,XGh,XsE,XsE⟩,⟨(R u112 (R u96 Xkq 96) 112),(zp false [5,36,40] [] 0 0 (by decide)),(R u112 (R u96 Xkq 96) 112),(R u112 (R u96 Xkq 96) 112)⟩⟩,⟨⟨(R u77 XeV 77),Xzt,(R u77 XeV 77),(R u77 XeV 77)⟩,⟨(R u96 Xbx 96),(zp true [26,37,61] [] 0 0 (by decide)),(R u96 Xbx 96),(R u96 Xbx 96)⟩,⟨(R u112 Xdg 112),(R (zp false [34,51] [15] 1 0 (by decide)) u116 116),(R u112 Xdg 112),(R u112 Xdg 112)⟩,⟨XmW,(R XvU u116 116),XmW,XmW⟩⟩,⟨⟨(R u83 Xfs 83),Xxs,(R u83 Xfs 83),(R u83 Xfs 83)⟩,⟨(R XsF u34 34),XBr,(R XsF u34 34),(R XsF u34 34)⟩,⟨XkJ,XtY,XkJ,XkJ⟩,⟨XsG,(R (zp false [17,24,34] [] 0 0 (by decide)) u89 89),XsG,XsG⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p38142 ok38142)
