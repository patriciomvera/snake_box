import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s21023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7526983236581629083676) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 945844441829752844) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448525) (lf 884810) (lf 14027448525) (lf 14027448525)) (lf 3260675)) (node (node (lf 5033271307) (lf 9150404802561591132190) (lf 5033271307) (lf 5033271307)) (node (lf 102816619602099) (lf 1157560356110778418) (lf 102816619602099) (lf 102816619602099)) (lf 14564368585) (lf 3359035)) (node (node (lf 12013756563) (lf 9150512894450206359592) (lf 12013756563) (lf 12013756563)) (node (lf 16711622809) (lf 9076491715581447454732) (lf 16711622809) (lf 16711622809)) (lf 729121) (lf 3277179)) (node (node (lf 10478020867438799962124) (lf 7822320309438543102010) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564833) (lf 7748371185964799000602) (lf 1564833) (lf 1564833)) (lf 69827109511223) (lf 9150341748868272947224))) (node (node (node (lf 1122437) (lf 8043537106642709839900) (lf 1122437) (lf 1122437)) (node (lf 12550791341) (lf 1157560353694859278) (lf 12550791341) (lf 12550791341)) (node (lf 117661972979858) (lf 999534) (lf 117661972979858) (lf 117661972979858)) (lf 3408145)) (node (node (lf 112710479126669) (lf 9150485867354883948574) (lf 112710479126669) (lf 112710479126669)) (node (lf 16443154611) (lf 1319034) (lf 16443154611) (lf 16443154611)) (lf 999920078253867162) (lf 3293515)) (node (node (lf 954862087519273106) (lf 7600878309163263246382) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 4094124061) (lf 945832893065281548) (lf 4094124061) (lf 4094124061)) (lf 9445732885817342951584) (lf 8043483056850111528976)) (node (node (lf 52231030431771) (lf 9372026955618059157562) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468220762355195910) (lf 91270471270436) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 113643749955258445950812216) (lf 9150368770466037219352))) (node (node (node (lf 9597689991) (lf 7896107269240841109532) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 10805788698) (lf 61026049777679) (lf 61026049777679)) (lf 48934106488855) (lf 3277083)) (node (node (lf 81605370723245044522893318) (lf 7379472340983537303592) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 65425170161687) (lf 141301337931858) (lf 65425170161687) (lf 65425170161687)) (lf 14832804045) (lf 3408225)) (node (node (lf 1253401) (lf 9372080992216517935150) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 7305658328797149446158) (lf 16980091053) (lf 16980091053)) (lf 68727060930605) (lf 6862891440528599253016)) (node (node (lf 270353) (lf 9372026966613175435342) (lf 270353) (lf 270353)) (node (lf 50033081278475) (lf 945846087204814884) (lf 50033081278475) (lf 50033081278475)) (lf 68727329366077) (lf 9371765728147973521432))) (node (node (node (lf 92918464454791) (lf 7379454321087469649950) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583703057) (lf 11141390374) (lf 7583703057) (lf 7583703057)) (lf 999917878962176198) (lf 3457321)) (node (node (lf 114908697059469) (lf 7600878305864728363048) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639543) (lf 90169080578056) (lf 8120639543) (lf 8120639543)) (lf 14967070935) (lf 3482023)) (node (node (lf 85232590831888008332066826) (lf 9371846809433940754486) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114325179) (lf 945846087204503574) (lf 17114325179) (lf 17114325179)) (lf 68727597867061) (lf 8855148807692109463576)) (node (node (lf 98967322140804) (lf 1157503178686709768) (lf 98967322140804) (lf 98967322140804)) (node (lf 61028197523471) (lf 91266847686694) (lf 61028197523471) (lf 61028197523471)) (lf 1153061708849987774) (lf 8043708241229526974488)))) (node (node (node (node (lf 155655) (lf 8855148809891132719132) (lf 155655) (lf 155655)) (node (lf 101716168335525) (lf 1157560353560641548) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027432137) (lf 999498) (lf 14027432137) (lf 14027432137)) (lf 3326211)) (node (node (lf 1155085) (lf 7600896314765679738910) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1318986) (lf 1482805) (lf 1482805)) (lf 14564270233) (lf 3440961)) (node (node (lf 12147957907) (lf 9372026945722454507560) (lf 12147957907) (lf 12147957907)) (node (lf 94905178124558541550665754) (lf 91268860657676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1827025) (lf 3416479)) (node (node (lf 10478164998020239958028) (lf 9298059835337991585850) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548449) (lf 91269800181786) (lf 1548449) (lf 1548449)) (lf 1684415537855774774) (lf 7379472332187444281368))) (node (node (node (lf 1351813) (lf 7379472334386467536924) (lf 1351813) (lf 1351813)) (node (lf 11068316686594672459788) (lf 141298384551958) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1531274456747122770) (lf 135248118464586) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 3211543)) (node (node (lf 774704907479523460) (lf 8043708244528061857822) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12685058213) (lf 141300532609094) (lf 12685058213) (lf 12685058213)) (lf 6241869909) (lf 3490125)) (node (node (lf 30238650343447) (lf 7600959373956556062766) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107765) (lf 945832895749701644) (lf 8389107765) (lf 8389107765)) (lf 195720855257124) (lf 8043564121643404345360)) (node (node (lf 105014032031887) (lf 9372062992111659581512) (lf 105014032031887) (lf 105014032031887)) (node (lf 118210990497927) (lf 801730901007810596) (lf 118210990497927) (lf 118210990497927)) (lf 16712130745) (lf 7379508360984463310872))) (node (node (node (lf 13355835527) (lf 8043699236229295472668) (lf 13355835527) (lf 13355835527)) (node (lf 11879702671) (lf 141297579540506) (lf 11879702671) (lf 11879702671)) (lf 65426781003799) (lf 3391773)) (node (node (lf 927828394321764486) (lf 7379481348182792060968) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802102669479) (lf 10805526636) (lf 135802102669479) (lf 135802102669479)) (lf 14832738461) (lf 3514795)) (node (node (lf 12416393353) (lf 7822320306140008218676) (lf 12416393353) (lf 12416393353)) (node (lf 4228341807) (lf 9530064910) (lf 4228341807) (lf 4228341807)) (lf 13429788193594314162220) (lf 6198817661073102192664)) (node (node (lf 1319057) (lf 9372081013107238862932) (lf 1319057) (lf 1319057)) (node (lf 59928551710733) (lf 97867675353126) (lf 59928551710733) (lf 59928551710733)) (lf 140754468896956) (lf 8043618169236979400728))) (node (node (node (lf 110510650499205) (lf 7895963155152276619294) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174686383) (lf 1157540564095877158) (lf 16174686383) (lf 16174686383)) (lf 5973401685) (lf 3391789)) (node (node (lf 7674638256168252850312) (lf 9150404808059149271080) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825541145) (lf 115457848393736) (lf 3825541145) (lf 3825541145)) (lf 14967038159) (lf 3252619)) (node (node (lf 102815008792731) (lf 9150512902146787754038) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 11945787414) (lf 12819226783) (lf 12819226783)) (lf 7852433461) (lf 6346436649659320827928)) (node (node (lf 1324083581899038726) (lf 1157559253780561928) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 122059751022790) (lf 11946262578) (lf 122059751022790) (lf 122059751022790)) (lf 1056893) (lf 7896161310237346398232)))) (node (node (node (node (lf 1204357) (lf 6346436651858344083484) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 1157516373229092878) (lf 12416524455) (lf 12416524455)) (node (lf 14027399313) (lf 135254024044626) (lf 14027399313) (lf 14027399313)) (lf 3482023)) (node (node (lf 42333143965709) (lf 9150422816960100646942) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363716799950966136882) (lf 1319020) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 50033349713947) (lf 3547567)) (node (node (lf 14295670931) (lf 8043618180232095678508) (lf 14295670931) (lf 14295670931)) (node (lf 12819325107) (lf 9395847180) (lf 12819325107) (lf 12819325107)) (lf 1810641) (lf 3539325)) (node (node (lf 12684861581) (lf 8043735281518988918842) (lf 12684861581) (lf 12684861581)) (node (lf 2105529) (lf 801725404254978074) (lf 2105529) (lf 2105529)) (lf 139654621749462) (lf 6715398552731947221016))) (node (node (node (lf 2617319431) (lf 9371765730346996776988) (lf 2617319431) (lf 2617319431)) (node (lf 12684992677) (lf 141300532297750) (lf 12684992677) (lf 12684992677)) (lf 14564368595) (lf 3375385)) (node (node (lf 918828892453707908) (lf 8043735266125826129950) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499191) (lf 141300532723782) (lf 1499191) (lf 1499191)) (lf 8389369941) (lf 3293523)) (node (node (lf 47830836371475) (lf 9150485876150976970798) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685107381) (lf 9529638926) (lf 12685107381) (lf 12685107381)) (lf 16711753897) (lf 9371765723749927010320)) (node (node (lf 999887088878043278) (lf 8043744299713359953998) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 117661167575174) (lf 11006459940) (lf 117661167575174) (lf 117661167575174)) (lf 68727731871803) (lf 7379517368183718068248))) (node (node (node (lf 13745036271621) (lf 9371927859933582409756) (lf 13745036271621) (lf 13745036271621)) (node (lf 12819226767) (lf 1157560354500165658) (lf 12819226767) (lf 12819226767)) (lf 103367511432038939215052822) (lf 3359007)) (node (node (lf 1187857) (lf 7379508369780556333096) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 141303753949302) (lf 135802505322663) (lf 135802505322663)) (lf 8523604059) (lf 3211631)) (node (node (lf 32437673631771) (lf 9372080995515052818484) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309023) (lf 134149948997646) (lf 4228309023) (lf 4228309023)) (lf 69826438094895) (lf 6715326495137909162008)) (node (node (lf 3020201989) (lf 9372026971011221946454) (lf 3020201989) (lf 3020201989)) (node (lf 120960239378572) (lf 115459861659686) (lf 120960239378572) (lf 120960239378572)) (lf 2089087) (lf 8043681219631762702360))) (node (node (node (lf 110512261243017) (lf 7379472335485979164702) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653521) (lf 1157560355305472038) (lf 11879653521) (lf 11879653521)) (lf 8120901717) (lf 3359023)) (node (node (lf 3422740499) (lf 7822257249148155150376) (lf 3422740499) (lf 3422740499)) (node (lf 12416639145) (lf 135249057988616) (lf 12416639145) (lf 12416639145)) (lf 14966972575) (lf 3408249)) (node (node (lf 120409073885339) (lf 8855401025763917086774) (lf 120409073885339) (lf 120409073885339)) (node (lf 516153) (lf 884758) (lf 516153) (lf 516153)) (lf 139104664330421) (lf 6862945483724127797272)) (node (node (lf 96218610196615) (lf 725164211797442572) (lf 96218610196615) (lf 96218610196615)) (node (lf 999913480378695822) (lf 11946377266) (lf 999913480378695822) (lf 999913480378695822)) (lf 2105597) (lf 9372026936926361485336)))) (node (node (node (node (lf 872488965) (lf 6862945485923151052828) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 141296774234126) (lf 101716168319113) (lf 101716168319113)) (node (lf 1522266157712302098) (lf 16509747308) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 3293449)) (node (node (lf 81000834017446539126980612) (lf 7600959365160463040542) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685058227) (lf 1056878) (lf 12685058227) (lf 12685058227)) (lf 104576584825608357357961242) (lf 3342663)) (node (node (lf 14295670937) (lf 9298140892434703007788) (lf 14295670937) (lf 14295670937)) (node (lf 855787295844221082) (lf 134149814779916) (lf 855787295844221082) (lf 855787295844221082)) (lf 2105561) (lf 3539327)) (node (node (lf 17044242358287) (lf 8855419042361449857082) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 10335649818) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1144050661371592886) (lf 7600842268271616311320))) (node (node (node (lf 4764852231) (lf 8855274910680699322396) (lf 4764852231) (lf 4764852231)) (node (lf 846773498580074636) (lf 17247879190) (lf 846773498580074636) (lf 846773498580074636)) (lf 16443482325) (lf 3490073)) (node (node (lf 43433863553039) (lf 9298140884738121613342) (lf 43433863553039) (lf 43433863553039)) (node (lf 30239992635415) (lf 17247862858) (lf 30239992635415) (lf 30239992635415)) (lf 14832853205) (lf 3359063)) (node (node (lf 84022336846697872777953286) (lf 9371873826633658515502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685058221) (lf 738668411596603406) (lf 12685058221) (lf 12685058221)) (lf 16644636840) (lf 9372080975723843518480)) (node (node (lf 1318945) (lf 9371909873022863589454) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 134151425392676) (lf 14564270279) (lf 14564270279)) (lf 1702428837122097210) (lf 7896026202248525037592))) (node (node (node (lf 40133852274697) (lf 6420223629252828135454) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703087) (lf 11006910500) (lf 7583703087) (lf 7583703087)) (lf 122609976631495) (lf 3260711)) (node (node (lf 82209907429036952849072140) (lf 8043591156435308150824) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974287311014) (lf 78074452492296) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 6376054815) (lf 3309935)) (node (node (lf 50029859659787) (lf 7822320307239519846454) (lf 50029859659787) (lf 50029859659787)) (node (lf 8523341855) (lf 801725399422943254) (lf 8523341855) (lf 8523341855)) (lf 140753663295664) (lf 7600770210677578252312)) (node (node (lf 99517145063557) (lf 9372081028500401651824) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535523139655) (lf 135251071254566) (lf 44535523139655) (lf 44535523139655)) (lf 115457138711704186634616894) (lf 9371846792941266337816))) (node (node (node (lf 7379454317793767399558) (lf 7379508364282998194206) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11289668611578937106450) (lf 97867340005426) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 14564384981) (lf 3309875)) (node (node (lf 5570453523) (lf 7822320299542938452008) (lf 5570453523) (lf 5570453523)) (node (lf 12416622745) (lf 78074720927756) (lf 12416622745) (lf 12416622745)) (lf 761937) (lf 3539321)) (node (node (lf 981886983952629915) (lf 9298140897932261146678) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 999446) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 138554908508340) (lf 7822176175558769311768)) (node (node (lf 95668787273862) (lf 801729253753634828) (lf 95668787273862) (lf 95668787273862)) (node (lf 7583965261) (lf 134153707094086) (lf 7583965261) (lf 7583965261)) (lf 3195139) (lf 6346391615862070296604))))) (node (node (node (node (node (lf 90117) (lf 7822131141761518780444) (lf 90117) (lf 90117)) (node (lf 10920724719606218145800) (lf 1157540562351046668) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027448521) (lf 901194) (lf 14027448521) (lf 14027448521)) (lf 3285391)) (node (node (lf 1812062219) (lf 9371765731446508404766) (lf 1812062219) (lf 1812062219)) (node (lf 100067639189650) (lf 141299190546482) (lf 100067639189650) (lf 100067639189650)) (lf 16711885013) (lf 3350935)) (node (node (lf 14161240211) (lf 7896161319033439420456) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 90169349013516) (lf 1531963) (lf 1531963)) (lf 106390194915959185433296928) (lf 3309947)) (node (node (lf 10478164982626875817996) (lf 7896107285733515526202) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 2105535) (lf 9076536759274302636058) (lf 2105535) (lf 2105535)) (lf 66528440148023) (lf 9297915701458217795608))) (node (node (node (lf 11074084997) (lf 9150341751067296202780) (lf 11074084997) (lf 11074084997)) (node (lf 1532077) (lf 88520216494094) (lf 1532077) (lf 1532077)) (node (lf 119860996235410) (lf 16375562356) (lf 119860996235410) (lf 119860996235410)) (lf 3440913)) (node (node (lf 112711552868493) (lf 9298059819944828796958) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622757) (lf 2105466) (lf 12416622757) (lf 12416622757)) (lf 999920078253867162) (lf 3342667)) (node (node (lf 954862087250788484) (lf 7896026214343152943150) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8389107771) (lf 76973196525580) (lf 8389107771) (lf 8389107771)) (lf 958573) (lf 6862900443329807499280)) (node (node (lf 34636696838159) (lf 9150539933640156676168) (lf 34636696838159) (lf 34636696838159)) (node (lf 1468220762757849094) (lf 7305658340891777351716) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 13872528070710259286072) (lf 9297942723055982067736))) (node (node (node (lf 11208302727) (lf 8043681221830785957916) (lf 11208302727) (lf 11208302727)) (node (lf 11142112670088899641358) (lf 10335821850) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 52232641470487) (lf 3293467)) (node (node (lf 87420906365063) (lf 7600833269868454576168) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424633159703) (lf 1157560358258262098) (lf 65424633159703) (lf 65424633159703)) (lf 16980353237) (lf 3440993)) (node (node (lf 31337759301641) (lf 7379517383576880857140) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091037) (lf 747675608435441678) (lf 16980091037) (lf 16980091037)) (lf 62129722466349) (lf 7379400274593406222360)) (node (node (lf 1319071) (lf 9372062995410194464846) (lf 1319071) (lf 1319071)) (node (lf 1486230763086635018) (lf 90168141365284) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 114852675792889672658288700) (lf 7379535382582227583000))) (node (node (node (lf 110510650499207) (lf 7527028273677414498334) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879702701) (lf 1157533967026012198) (lf 11879702701) (lf 11879702701)) (lf 1108007568621101266) (lf 3506473)) (node (node (lf 114908697059465) (lf 7822239234749645635624) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825639465) (lf 91268592222216) (lf 3825639465) (lf 3825639465)) (lf 14967070927) (lf 3506545)) (node (node (lf 85232590957988797898440714) (lf 9371864823832450269238) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819292335) (lf 90168141053974) (lf 12819292335) (lf 12819292335)) (lf 8121131093) (lf 9150296712871999160344)) (node (node (lf 98967590576260) (lf 141296371154952) (lf 98967590576260) (lf 98967590576260)) (node (lf 61029271330831) (lf 108863597101106) (lf 61029271330831) (lf 61029271330831)) (lf 140754602934462) (lf 9150512885654113337368)))) (node (node (node (node (lf 155659) (lf 9150296715071022415900) (lf 155659) (lf 155659)) (node (lf 92919941079177) (lf 141296773808142) (lf 92919941079177) (lf 92919941079177)) (node (lf 16174948557) (lf 14093746258) (lf 16174948557) (lf 16174948557)) (lf 3350935)) (node (node (lf 15944059559941) (lf 7896044219945569435678) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339638579237) (lf 2105418) (lf 31339638579237) (lf 31339638579237)) (lf 16711884953) (lf 3473729)) (node (node (lf 14295441555) (lf 9372062974519473537064) (lf 14295441555) (lf 14295441555)) (node (lf 12685107379) (lf 9076545758776975998988) (lf 12685107379) (lf 12685107379)) (lf 2105567) (lf 3441021)) (node (node (lf 10537361549) (lf 8043699252721969889338) (lf 10537361549) (lf 10537361549)) (node (lf 2105533) (lf 7748380193164053757978) (lf 2105533) (lf 2105533)) (lf 140204444672215) (lf 7600833261072361553944))) (node (node (node (lf 1105927) (lf 8043555121041219354652) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 141299189956630) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308438262711230546) (lf 135248118464622) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3227927)) (node (node (lf 918820095555379332) (lf 9150512888952648220702) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702859460773) (lf 141300532625478) (lf 134702859460773) (lf 134702859460773)) (lf 8389369947) (lf 3195219)) (node (node (lf 47830836387863) (lf 7822320302841473335342) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 1107962482335334412) (lf 4094009373) (lf 4094009373)) (lf 16712081609) (lf 7527091316375616405520)) (node (node (lf 122606218076303) (lf 9372081006510169096264) (lf 122606218076303) (lf 122606218076303)) (node (lf 118211393151111) (lf 9076599815166644076580) (lf 118211393151111) (lf 118211393151111)) (lf 9445854497302812229816) (lf 7600869289869380583448))) (node (node (node (lf 13356032135) (lf 8855419025868775440412) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 1157540563290570778) (lf 97318524477583) (lf 97318524477583)) (lf 65427317907479) (lf 3440925)) (node (node (lf 927837190414786694) (lf 7600842277067709333544) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015642841255) (lf 141303753916526) (lf 105015642841255) (lf 105015642841255)) (lf 16980353181) (lf 3539297)) (node (node (lf 14564139161) (lf 7896107282434980642868) (lf 14564139161) (lf 14564139161)) (node (lf 4228341791) (lf 115458251046926) (lf 4228341791) (lf 4228341791)) (lf 69826572574799) (lf 6346391613663047041048)) (node (node (lf 1351717) (lf 9298140915524447191126) (lf 1351717) (lf 1351717)) (node (lf 12249052440094493458444) (lf 7748434242956652068902) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1153060609204125884) (lf 7600959361861928157208))) (node (node (node (lf 92919001391241) (lf 8043537107742221467678) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686313) (lf 141298385125414) (lf 11879686313) (lf 11879686313)) (lf 8120901719) (lf 3440941)) (node (node (lf 7674638256168252833928) (lf 9371765736944066543656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 9127690248) (lf 8120639529) (lf 8120639529)) (lf 17114587351) (lf 3277175)) (node (node (lf 120407194837147) (lf 9298086854736732602422) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 13288128534) (lf 17114325167) (lf 17114325167)) (lf 139104933028053) (lf 6420223625954293252120)) (node (node (lf 1324087979945549830) (lf 88519813840904) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 999913480378695822) (lf 11946278962) (lf 999913480378695822) (lf 999913480378695822)) (lf 1056889) (lf 8043744270026546003992)))) (node (node (node (node (lf 1204359) (lf 6420223628153316507676) (lf 1204359) (lf 1204359)) (node (lf 11342766217) (lf 1157522970298957838) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 14093860946) (lf 1728595) (lf 1728595)) (lf 3514795)) (node (node (lf 42334217707533) (lf 9297996769550045495326) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363716799950966136868) (lf 1056876) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 67626072694811) (lf 3211591)) (node (node (lf 12147990681) (lf 7822320301741961707564) (lf 12147990681) (lf 12147990681)) (node (lf 105015911276699) (lf 115458116829196) (lf 105015911276699) (lf 105015911276699)) (lf 2105565) (lf 3359103)) (node (node (lf 14832345229) (lf 8043744288718243676218) (lf 14832345229) (lf 14832345229)) (node (lf 1450145) (lf 108861986488346) (lf 1450145) (lf 1450145)) (lf 139654621749430) (lf 6862972505321892069400))) (node (node (node (lf 4764803079) (lf 7379535384781250838556) (lf 4764803079) (lf 4764803079)) (node (lf 11611185293) (lf 10805133334) (lf 11611185293) (lf 11611185293)) (lf 134705007206611) (lf 3408153)) (node (node (lf 1171471) (lf 8043744273325080887326) (lf 1171471) (lf 1171471)) (node (lf 31339772796951) (lf 115459526115402) (lf 31339772796951) (lf 31339772796951)) (lf 6241820701) (lf 3342675)) (node (node (lf 30238650327047) (lf 7896134300734210031662) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685107373) (lf 6567779558648170446862) (lf 12685107373) (lf 12685107373)) (lf 16644964552) (lf 8043618164838932889616)) (node (node (lf 999903581619609754) (lf 8855401038958056620110) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 117661570228358) (lf 115459727441956) (lf 117661570228358) (lf 117661570228358)) (lf 69827243499579) (lf 7527091320773662916632))) (node (node (node (lf 22541129293829) (lf 9372026939125384740892) (lf 22541129293829) (lf 22541129293829)) (node (lf 105015105872015) (lf 141297579933722) (lf 105015105872015) (lf 105015105872015)) (lf 119311441748167) (lf 3162407)) (node (node (lf 9346855575561) (lf 7600869298665473605672) (lf 9346855575561) (lf 9346855575561)) (node (lf 855785096552530086) (lf 76974940848136) (lf 855785096552530086) (lf 855785096552530086)) (lf 6376087583) (lf 3244399)) (node (node (lf 50029859676187) (lf 7379535399074901999670) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341879) (lf 135249460641806) (lf 8523341879) (lf 8523341879)) (lf 1648386740299874350) (lf 6862900447727854010392)) (node (node (lf 3557072901) (lf 9372081014206750490710) (lf 3557072901) (lf 3557072901)) (node (lf 120960239378572) (lf 11140956198) (lf 120960239378572) (lf 120960239378572)) (lf 69827243729007) (lf 8855337958876459368472))) (node (node (node (lf 6198790635083801870468) (lf 8043555122140730982430) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16174686377) (lf 141298385240102) (lf 16174686377) (lf 16174686377)) (lf 5973385241) (lf 3195187)) (node (node (lf 5570224147) (lf 7896044225443127574568) (lf 5570224147) (lf 5570224147)) (node (lf 12416639129) (lf 9127804936) (lf 12416639129) (lf 12416639129)) (lf 17114587295) (lf 3424633)) (node (node (lf 120409073901723) (lf 9298122883533751631926) (lf 120409073901723) (lf 120409073901723)) (node (lf 499769) (lf 901142) (lf 499769) (lf 499769)) (lf 138555110105300) (lf 7379454317788934766616)) (node (node (lf 100616656707719) (lf 738678858970333196) (lf 100616656707719) (lf 100616656707719)) (node (lf 122059683840142) (lf 115462009143366) (lf 122059683840142) (lf 122059683840142)) (lf 2105593) (lf 9372062965723380514840)))) (node (node (node (node (lf 2483101701) (lf 7379454319987958022172) (lf 2483101701) (lf 2483101701)) (node (lf 12416524453) (lf 88520216379406) (lf 12416524453) (lf 12416524453)) (node (lf 1522266157846519826) (lf 999532) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 3244301)) (node (node (lf 86321394720901) (lf 7822320294045380313118) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702859460787) (lf 17248977012) (lf 134702859460787) (lf 134702859460787)) (lf 121510733439131) (lf 3195211)) (node (node (lf 14295670941) (lf 9372026947921477763116) (lf 14295670941) (lf 14295670941)) (node (lf 1548349) (lf 135249326424076) (lf 1548349) (lf 1548349)) (lf 1777825) (lf 5829873768000938803216)) (node (node (lf 34636696870935) (lf 9150566947541339553850) (lf 34636696870935) (lf 34636696870935)) (node (lf 1630279) (lf 135250265948186) (lf 1630279) (lf 1630279)) (lf 139654554370230) (lf 7822203197156533583896))) (node (node (node (lf 2617434119) (lf 9150422815860589019164) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 141303619682326) (lf 1433647) (lf 1433647)) (lf 1098999269854716114) (lf 3522841)) (node (node (lf 43433863667727) (lf 9371927861033094037534) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258023) (lf 17247879242) (lf 65424633258023) (lf 65424633258023)) (lf 14832853197) (lf 3359067)) (node (node (lf 84023517438318590189256710) (lf 9150548926545760272430) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685058205) (lf 9076536752677232869390) (lf 12685058205) (lf 12685058205)) (lf 136355549610152) (lf 5829873772398985314328)) (node (node (lf 270367) (lf 8855419053356566134862) (lf 270367) (lf 270367)) (node (lf 13490512009) (lf 135250937036836) (lf 13490512009) (lf 13490512009)) (lf 1702429936633724986) (lf 8043600154838469885976))) (node (node (node (lf 40134926082057) (lf 6641584558137745408030) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288702993) (lf 17248321572) (lf 3288702993) (lf 3288702993)) (lf 135804116164807) (lf 3309863)) (node (node (lf 82209907429036952849072136) (lf 9150395800859894513704) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1515577) (lf 747672307484508168) (lf 1515577) (lf 1515577)) (lf 8523604047) (lf 3375473)) (node (node (lf 50031738740763) (lf 7896107283534492270646) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325111) (lf 10334978070) (lf 12819325111) (lf 12819325111)) (lf 2007157) (lf 7822131139562495524888)) (node (node (lf 810742502202318980) (lf 9372081032898448162936) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 61028197556295) (lf 11141070886) (lf 61028197556295) (lf 61028197556295)) (lf 115457138711704186097745982) (lf 7600977376260437671960))) (node (node (node (lf 7379454317793767399556) (lf 8043591150937750011934) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1378131176279400466) (lf 141299190153266) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 14564384969) (lf 3326259)) (node (node (lf 1269907) (lf 9150485872852442087464) (lf 1269907) (lf 1269907)) (node (lf 16711622837) (lf 9395421196) (lf 16711622837) (lf 16711622837)) (lf 1056861) (lf 3195259)) (node (node (lf 981886983818403986) (lf 9372026953419035902006) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564861) (lf 7382859798) (lf 1564861) (lf 1564861)) (lf 1135043461982617780) (lf 7895963151853741735960)) (node (node (lf 100066833784966) (lf 10805673996) (lf 100066833784966) (lf 100066833784966)) (node (lf 5436448785) (lf 135253218738246) (lf 5436448785) (lf 5436448785)) (lf 3219847) (lf 6641539521041959993372))))) (node (node (node (node (node (lf 155653) (lf 7895918118056491204636) (lf 155653) (lf 155653)) (node (lf 10920724719606218129416) (lf 141296640294924) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 16174948559) (lf 16375513162) (lf 16174948559) (lf 16174948559)) (lf 3293443)) (node (node (lf 5033287691) (lf 7379535385880762466334) (lf 5033287691) (lf 5033287691)) (node (lf 102266662445202) (lf 13288874054) (lf 102266662445202) (lf 102266662445202)) (lf 14564368537) (lf 3375425)) (node (node (lf 14161436819) (lf 8043744278822639026216) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949019) (lf 9076536751577721241612) (lf 67623924949019) (lf 67623924949019)) (lf 1827037) (lf 3342715)) (node (node (lf 10478164998020239958042) (lf 8043681238323460374586) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548473) (lf 738675009471676442) (lf 1548473) (lf 1548473)) (lf 69826975031351) (lf 9371702677753190219800))) (node (node (node (lf 1155205) (lf 9297915703657241051164) (lf 1155205) (lf 1155205)) (node (lf 12483674284) (lf 141296774627342) (lf 12483674284) (lf 12483674284)) (node (lf 119861130453138) (lf 16509780086) (lf 119861130453138) (lf 119861130453138)) (lf 3457297)) (node (node (lf 112711552835717) (lf 8043699237328807100446) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025317) (lf 141300532330566) (lf 134702591025317) (lf 134702591025317)) (lf 122060556427418) (lf 3391821)) (node (node (lf 954862087519223940) (lf 9150404811357684154414) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 4094074925) (lf 1107962482066538508) (lf 4094074925) (lf 4094074925)) (lf 892965) (lf 8043492064049366286352)) (node (node (lf 52228882882575) (lf 9150548940839411433544) (lf 52228882882575) (lf 52228882882575)) (node (lf 118211393167559) (lf 97867541135396) (lf 118211393167559) (lf 118211393167559)) (lf 13872528070710125068344) (lf 9371729699350954491928))) (node (node (node (lf 13355786375) (lf 9150485866255372320796) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567662002190) (lf 17248239642) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 65426781003847) (lf 3326235)) (node (node (lf 113809185431687) (lf 6641611585233067819048) (lf 113809185431687) (lf 113809185431687)) (node (lf 101717107957927) (lf 141301338030162) (lf 101717107957927) (lf 101717107957927)) (lf 14832803997) (lf 3473761)) (node (node (lf 10330573028833030774806) (lf 9371765743541136310324) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564735) (lf 747675610851360782) (lf 1564735) (lf 1564735)) (lf 8389501005) (lf 7600761203478323494936)) (node (node (lf 1319069) (lf 9372081009808703979598) (lf 1319069) (lf 1319069)) (node (lf 1486237360156401674) (lf 945846089889234980) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 114852675792889672121417788) (lf 7600896311467144855576))) (node (node (node (lf 92919001325703) (lf 7600815249972386922526) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702697) (lf 91270270238758) (lf 11879702697) (lf 11879702697)) (lf 1108007568621101254) (lf 3522857)) (node (node (lf 97316510998665) (lf 7896026211044618059816) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639449) (lf 97865662087176) (lf 3825639449) (lf 3825639449)) (lf 17114587355) (lf 3539313)) (node (node (lf 85232590957989897410068490) (lf 7896134305132256542774) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819292319) (lf 11140382742) (lf 12819292319) (lf 12819292319)) (lf 66528305913909) (lf 9297870665461944008728)) (node (node (lf 1368103) (lf 10805641224) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 11945984050) (lf 114912858267791) (lf 114912858267791)) (lf 2105473) (lf 9298086838244058185752)))) (node (node (node (node (lf 1161938600137375748) (lf 9297870667660967264284) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11342766245) (lf 738678859104550926) (lf 11342766245) (lf 11342766245)) (node (lf 14027432081) (lf 14093762642) (lf 14027432081) (lf 14027432081)) (lf 3416479)) (node (node (lf 42332338626565) (lf 8043618172535514284062) (lf 42332338626565) (lf 42332338626565)) (node (lf 64324987412517) (lf 14094180434) (lf 64324987412517) (lf 64324987412517)) (lf 1794139) (lf 3506497)) (node (node (lf 12147990675) (lf 9372080988917983051816) (lf 12147990675) (lf 12147990675)) (node (lf 103916399648923) (lf 97865930522636) (lf 103916399648923) (lf 103916399648923)) (lf 1826977) (lf 3473789)) (node (node (lf 12684861595) (lf 7896134307331279798330) (lf 12684861595) (lf 12684861595)) (node (lf 1515697) (lf 747682207921127450) (lf 1515697) (lf 1515697)) (lf 140204444672183) (lf 7895981166252251250712))) (node (node (node (lf 1006706695) (lf 7379517370382741323804) (lf 1006706695) (lf 1006706695)) (node (lf 11879686309) (lf 1318934) (lf 11879686309) (lf 11879686309)) (lf 1531287651155091538) (lf 3277079)) (node (node (lf 918828891648401540) (lf 9298086841542593069086) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16443154597) (lf 1157559257941311558) (lf 16443154597) (lf 16443154597)) (lf 6241869853) (lf 3227987)) (node (node (lf 47832447000599) (lf 7896107279136445759534) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107757) (lf 738668406630432782) (lf 8389107757) (lf 8389107757)) (lf 16712081577) (lf 7896026197850478526480)) (node (node (lf 122608365592731) (lf 9372026965513663807564) (lf 122608365592731) (lf 122608365592731)) (node (lf 117661570236615) (lf 801730901813116964) (lf 117661570236615) (lf 117661570236615)) (lf 69827377979483) (lf 7896017195049270280216))) (node (node (node (lf 891803995215036551) (lf 9150566931048665137180) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 12819226791) (lf 141297579835418) (lf 12819226791) (lf 12819226791)) (lf 65426780905495) (lf 3473693)) (node (node (lf 927837191354318991) (lf 7895990182247599030312) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135802505322675) (lf 17247977582) (lf 135802505322675) (lf 135802505322675)) (lf 1826911) (lf 3391845)) (node (node (lf 972878685320454280) (lf 8043681235024925491252) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341883) (lf 9530343438) (lf 8523341883) (lf 8523341883)) (lf 69826572574767) (lf 6420178589958019465240)) (node (node (lf 3557105701) (lf 9371927891819419615318) (lf 3557105701) (lf 3557105701)) (node (lf 12249124504285802504204) (lf 108862791794726) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 140754468700348) (lf 7822320290746845429784))) (node (node (node (lf 110511187435657) (lf 9150341752166807830558) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686289) (lf 141298385141798) (lf 11879686289) (lf 11879686289)) (lf 5973401625) (lf 3457325)) (node (node (lf 1204243) (lf 7379535391378320605224) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 9127706632) (lf 8120639513) (lf 8120639513)) (lf 14967038111) (lf 3309943)) (node (node (lf 102814874558611) (lf 9371900852629469298742) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325151) (lf 606230) (lf 17114325151) (lf 17114325151)) (lf 139104933028021) (lf 6641584554839210524696)) (node (node (lf 1324087980348203014) (lf 725157614727577612) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 114363102445710) (lf 134152364916786) (lf 114363102445710) (lf 114363102445710)) (lf 1056881) (lf 9150548914451132366872)))) (node (node (node (node (lf 9798992004) (lf 6641584557038233780252) (lf 9798992004) (lf 9798992004)) (node (lf 97318121808009) (lf 10805690382) (lf 97318121808009) (lf 97318121808009)) (node (lf 50033618231379) (lf 901228) (lf 50033618231379) (lf 50033618231379)) (lf 3547567)) (node (node (lf 42333143932933) (lf 9371783745845017919518) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416622771) (lf 2105452) (lf 12416622771) (lf 12416622771)) (lf 67626072629275) (lf 3260743)) (node (node (lf 14295474329) (lf 7896107278036934131756) (lf 14295474329) (lf 14295474329)) (node (lf 12819325083) (lf 9396125708) (lf 12819325083) (lf 12819325083)) (lf 1810593) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 9298122885732774887482) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105521) (lf 10335371290) (lf 2105521) (lf 2105521)) (lf 1144050661371592886) (lf 7379481339386699038744))) (node (node (node (lf 1543626759) (lf 7527109337371195686940) (lf 1543626759) (lf 1543626759)) (node (lf 12684992653) (lf 17247584278) (lf 12684992653) (lf 12684992653)) (lf 14832804051) (lf 3424537)) (node (node (lf 25840603766799) (lf 8855419026968287068190) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772698647) (lf 141301337702474) (lf 31339772698647) (lf 31339772698647)) (lf 8389369933) (lf 3391829)) (node (node (lf 47830836371463) (lf 8043708253324154880046) (lf 47830836371463) (lf 47830836371463)) (node (lf 12685107357) (lf 90169483231246) (lf 12685107357) (lf 12685107357)) (lf 16644964520) (lf 8043708236831480463376)) (node (node (lf 8191210140627843104910) (lf 9150548944137946316878) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 11006738468) (lf 1646665) (lf 1646665)) (lf 1702429936701104218) (lf 7600878297068635340824))) (node (node (node (lf 40133315338245) (lf 9372080982320913285148) (lf 40133315338245) (lf 40133315338245)) (node (lf 855780697969049742) (lf 11006148641) (lf 855780697969049742) (lf 855780697969049742)) (lf 135804250415315) (lf 3211559)) (node (node (lf 26939175854089) (lf 7822230227550390878248) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651925158) (lf 639585915353808904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376054863) (lf 3260783)) (node (node (lf 50031738724379) (lf 8043618185729653817398) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 9530458126) (lf 4228243487) (lf 4228243487)) (lf 13577380161132323012656) (lf 7379409281792660979736)) (node (node (lf 99517413531813) (lf 9372026973210245202010) (lf 99517413531813) (lf 99517413531813)) (node (lf 120960239378572) (lf 11140972582) (lf 120960239378572) (lf 120960239378572)) (lf 69827243728959) (lf 9150485864056349065240))) (node (node (node (lf 7379382255801213173892) (lf 7379481342685233922078) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466419) (lf 11946696754) (lf 1466419) (lf 1466419)) (lf 5973286937) (lf 3227955)) (node (node (lf 3422773267) (lf 8043618178033072422952) (lf 3422773267) (lf 3422773267)) (node (lf 16711622839) (lf 1107960283043282952) (lf 16711622839) (lf 16711622839)) (lf 778329) (lf 3449251)) (node (node (lf 837756402579759250) (lf 9371909859828724056118) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 499761) (lf 16375513110) (lf 499761) (lf 499761)) (lf 138555110105268) (lf 7527028270378879615000)) (node (node (lf 100617059360903) (lf 1157515273583230988) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436465229) (lf 13288439878) (lf 5436465229) (lf 5436465229)) (lf 2105585) (lf 9372080980121890029592)))) (node (node (node (node (lf 2483134469) (lf 7600815248872875294748) (lf 2483134469) (lf 2483134469)) (node (lf 11342749833) (lf 141296774529038) (lf 11342749833) (lf 11342749833)) (node (lf 120410953392339) (lf 16375513198) (lf 120410953392339) (lf 120410953392339)) (lf 3211535)) (node (node (lf 95117487743109) (lf 7896107270340352737310) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170917) (lf 16510099574) (lf 12148170917) (lf 12148170917)) (lf 122610245066907) (lf 3244363)) (node (node (lf 810733705035399300) (lf 9372080991117006307372) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 4094124085) (lf 9396240396) (lf 4094124085) (lf 4094124085)) (lf 2105553) (lf 6715317483540607893520)) (node (node (lf 52228882915351) (lf 9298140900131284402234) (lf 52228882915351) (lf 52228882915351)) (node (lf 47834057990151) (lf 10335764506) (lf 47834057990151) (lf 47834057990151)) (lf 2039929) (lf 7895990173451506008088))) (node (node (node (lf 4764917767) (lf 9297996768450533867548) (lf 4764917767) (lf 4764917767)) (node (lf 26941189316623) (lf 141303753916438) (lf 26941189316623) (lf 26941189316623)) (lf 1761367) (lf 3195163)) (node (node (lf 81605370651179753903570950) (lf 9372026940224896368670) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 65424633258007) (lf 141303753916490) (lf 65424633258007) (lf 65424633258007)) (lf 16980353243) (lf 3318163)) (node (node (lf 84023517546404981246148614) (lf 9371909855430677545006) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091061) (lf 738668412401909774) (lf 16980091061) (lf 16980091061)) (lf 8389533805) (lf 6198808653873847435288)) (node (node (lf 270365) (lf 9150566958536455831630) (lf 270365) (lf 270365)) (node (lf 972891882211819656) (lf 11006853156) (lf 972891882211819656) (lf 972891882211819656)) (lf 2072701) (lf 9150404799263056248856))) (node (node (node (lf 79791760605869319544422404) (lf 6715371534432717832222) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288670225) (lf 90170758610980) (lf 3288670225) (lf 3288670225)) (lf 135804653068487) (lf 3326247)) (node (node (lf 82209907429036952849055752) (lf 9371756729744811786280) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655861) (lf 9126985736) (lf 3825655861) (lf 3825655861)) (lf 6375989279) (lf 3441009)) (node (node (lf 50031738707979) (lf 8043681236124437119030) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325103) (lf 945840589646282774) (lf 12819325103) (lf 12819325103)) (lf 8389599349) (lf 7895918115857467949080)) (node (node (lf 98967590600869) (lf 10805583994) (lf 98967590600869) (lf 98967590600869)) (node (lf 43435743043599) (lf 891803990651093030) (lf 43435743043599) (lf 43435743043599)) (lf 115457138711701987074490430) (lf 7822347312344609701912))) (node (node (node (lf 1006739467) (lf 7896026205547059920926) (lf 1006739467) (lf 1006739467)) (node (lf 1378133375302656018) (lf 141299190448178) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 16711885015) (lf 3391797)) (node (node (lf 1466515) (lf 9298059825442386935848) (lf 1466515) (lf 1466515)) (node (lf 12416524441) (lf 6051225687487578062860) (lf 12416524441) (lf 12416524441)) (lf 729169) (lf 3219847)) (node (node (lf 981886983952621714) (lf 9372062982216054931510) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564857) (lf 90170288537626) (lf 1564857) (lf 1564857)) (lf 2023543) (lf 8043537104443686584344)) (node (node (lf 100067236438150) (lf 17248124940) (lf 100067236438150) (lf 100067236438150)) (node (lf 5436416017) (lf 13288554566) (lf 5436416017) (lf 5436416017)) (lf 3227907) (lf 6862900449926877265948))))) (node (node (node (node (node (lf 90119) (lf 8043492070646436053020) (lf 90119) (lf 90119)) (node (lf 97318121824421) (lf 1157559254048997388) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448465) (lf 16509747274) (lf 14027448465) (lf 14027448465)) (lf 3318163)) (node (node (lf 5033385995) (lf 7527109338470707314718) (lf 5033385995) (lf 5033385995)) (node (lf 102266796662930) (lf 17248600134) (lf 102266796662930) (lf 102266796662930)) (lf 16711885001) (lf 3408193)) (node (node (lf 10537345171) (lf 9150548923247225389096) (lf 10537345171) (lf 10537345171)) (node (lf 11585104751533025091634) (lf 738667312890281996) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1827033) (lf 3391869)) (node (node (lf 85837127663781805736280076) (lf 9150485882748046737466) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 6567788572444494970906) (lf 1548465) (lf 1548465)) (lf 1684412239320891446) (lf 6420241640352802766872))) (node (node (node (lf 11074117765) (lf 6862963500321660567580) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 141297579147286) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 135247849963594) (lf 1744981) (lf 1744981)) (lf 3490065)) (node (node (lf 112711552966797) (lf 7896134291938117009438) (lf 112711552966797) (lf 112711552966797)) (node (lf 16443187381) (lf 1157540566243360838) (lf 16443187381) (lf 16443187381)) (lf 1810525) (lf 3457357)) (node (node (lf 954862087519273092) (lf 7527172397661583638574) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 4094074909) (lf 76974001831948) (lf 4094074909) (lf 4094074909)) (lf 958501) (lf 8043555114444149587984)) (node (node (lf 86441664369572614550765582) (lf 9372026963314640552008) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 113812943986823) (lf 7748434241857140441124) (lf 113812943986823) (lf 113812943986823)) (lf 16712130805) (lf 6715425574329711493144))) (node (node (node (lf 11208351879) (lf 9371846795140289593372) (lf 11208351879) (lf 11208351879)) (node (lf 11879702695) (lf 88521021407258) (lf 11879702695) (lf 11879702695)) (lf 47834326425623) (lf 3375389)) (node (node (lf 783713206245908614) (lf 6715398561528040243240) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802102669491) (lf 141303619682412) (lf 135802102669491) (lf 135802102669491)) (lf 16980353229) (lf 3490145)) (node (node (lf 10330573028833030774792) (lf 8043618184630142189620) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341815) (lf 97866064740366) (lf 4228341815) (lf 4228341815)) (lf 68726792233005) (lf 8043483061248158040088)) (node (node (lf 1319065) (lf 9372026969911710318676) (lf 1319065) (lf 1319065)) (node (lf 1486237360290619402) (lf 1107975676206366756) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 114852675792886373586534460) (lf 7896044216647034552344))) (node (node (node (lf 110511187370119) (lf 7822176178857304195102) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879702673) (lf 141298384846886) (lf 11879702673) (lf 11879702673)) (lf 1777753) (lf 3375405)) (node (node (lf 7674638256168252850316) (lf 8043600163634562908200) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 9127411720) (lf 8120639541) (lf 8120639541)) (lf 14967070879) (lf 3211639)) (node (node (lf 87421711769747) (lf 8855364996966898057270) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325175) (lf 91264431472662) (lf 17114325175) (lf 17114325175)) (lf 68727329169461) (lf 9371657641756916432920)) (node (node (lf 10846928735012546469894) (lf 17248092168) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 122609439662223) (lf 115460666966066) (lf 122609439662223) (lf 122609439662223)) (lf 1056895) (lf 9371873814539030609944)))) (node (node (node (node (lf 1106053) (lf 9371657643955939688476) (lf 1106053) (lf 1106053)) (node (lf 11879653543) (lf 1157515273717448718) (lf 11879653543) (lf 11879653543)) (node (lf 16174948553) (lf 134154512400466) (lf 16174948553) (lf 16174948553)) (lf 3449251)) (node (node (lf 24740957921293) (lf 8855274911780210950174) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363464596172608782372) (lf 884769) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 67626072694859) (lf 3522881)) (node (node (lf 14295474323) (lf 9371765739143089799212) (lf 14295474323) (lf 14295474323)) (node (lf 12685107355) (lf 9076599801972504543244) (lf 12685107355) (lf 12685107355)) (lf 1810649) (lf 3506557)) (node (node (lf 14832345243) (lf 8043708259921224646714) (lf 14832345243) (lf 14832345243)) (node (lf 1515681) (lf 97866870046746) (lf 1515681) (lf 1515681)) (lf 136905775308983) (lf 6641611576436974796824))) (node (node (node (lf 1543577607) (lf 7527091322972686172188) (lf 1543577607) (lf 1543577607)) (node (lf 11879686285) (lf 2105366) (lf 11879686285) (lf 11879686285)) (lf 1531287651155116117) (lf 3293463)) (node (node (lf 918828892453732493) (lf 9371873817837565493278) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9002857885867424759972) (lf 1157560357452955718) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6241820749) (lf 3277139)) (node (node (lf 30238650327059) (lf 8043681231726390607918) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107741) (lf 747675606019391502) (lf 8389107741) (lf 8389107741)) (lf 16174882985) (lf 9150404794865009737744)) (node (node (lf 855771900802187406) (lf 9372081008709192351820) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 113263121064070) (lf 108862657576996) (lf 113263121064070) (lf 113263121064070)) (lf 69827377979451) (lf 6863008534118911098904))) (node (node (node (lf 1122313) (lf 9298140883638609985564) (lf 1122313) (lf 1122313)) (node (lf 11745419407) (lf 1157559254988521498) (lf 11745419407) (lf 11745419407)) (lf 103367511432038939215151174) (lf 3490077)) (node (node (lf 927837191354310790) (lf 6715425583125804515368) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135801968418983) (lf 135250735743094) (lf 135801968418983) (lf 135801968418983)) (lf 6376087639) (lf 3178861)) (node (node (lf 1269787) (lf 9372026952319524274228) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 9530359822) (lf 4228309039) (lf 4228309039)) (lf 62129856700463) (lf 6641539518842936737816)) (node (node (lf 2751766533) (lf 9150666042126304673878) (lf 2751766533) (lf 2751766533)) (node (lf 14765654221) (lf 11140677670) (lf 14765654221) (lf 14765654221)) (lf 1153060609204125884) (lf 7896107267041817853976))) (node (node (node (lf 110512261177481) (lf 6862963501421172195358) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686381) (lf 1157559255793827878) (lf 16174686381) (lf 16174686381)) (lf 5973385289) (lf 3506477)) (node (node (lf 1812127763) (lf 7600896320263237877800) (lf 1812127763) (lf 1812127763)) (node (lf 12416639157) (lf 134149546344456) (lf 12416639157) (lf 12416639157)) (lf 17114587343) (lf 3375481)) (node (node (lf 120407060603027) (lf 8043744286519220420662) (lf 120407060603027) (lf 120407060603027)) (node (lf 9371806279240076607646) (lf 14093533206) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 136905641074869) (lf 6715371531134182948888)) (node (node (lf 100617059377319) (lf 88520081457164) (lf 100617059377319) (lf 100617059377319)) (node (lf 122059751022734) (lf 135251876560946) (lf 122059751022734) (lf 122059751022734)) (lf 2105599) (lf 9371909843336049639448)))) (node (node (node (node (lf 1089541) (lf 6715371533333206204444) (lf 1089541) (lf 1089541)) (node (lf 11879653541) (lf 88520216100878) (lf 11879653541) (lf 11879653541)) (node (lf 1522263958689046546) (lf 16375513196) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 3383707)) (node (node (lf 42334217805837) (lf 7527172388865490616350) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025331) (lf 1319022) (lf 134702591025331) (lf 134702591025331)) (lf 104576584825608357357961290) (lf 3293511)) (node (node (lf 12147957893) (lf 9150485875051465343020) (lf 12147957893) (lf 12147957893)) (node (lf 12550824091) (lf 9396142092) (lf 12550824091) (lf 12550824091)) (lf 1777873) (lf 3506559)) (node (node (lf 1302559) (lf 9371909862027747311674) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 115459056353306) (lf 2105505) (lf 2105505)) (lf 136356019486902) (lf 7527055291976643887128))) (node (node (node (lf 2617368583) (lf 8043618171436002656284) (lf 2617368583) (lf 2617368583)) (node (lf 103915460010125) (lf 141301337702422) (lf 103915460010125) (lf 103915460010125)) (lf 16443416787) (lf 3473689)) (node (node (lf 43432789811215) (lf 9150566932148176764958) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638307680279) (lf 10805411914) (lf 34638307680279) (lf 34638307680279)) (lf 8389369885) (lf 3424597)) (node (node (lf 47832447049751) (lf 9150512897748741242926) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091067) (lf 738668409180684302) (lf 16980091067) (lf 16980091067)) (lf 16107765928) (lf 9372026932528314974224)) (node (node (lf 999903581619609742) (lf 9298122896727891165262) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14027399367) (lf 11006754852) (lf 14027399367) (lf 14027399367)) (lf 1702429936701104186) (lf 7822239225953552613400))) (node (node (node (lf 22541666230281) (lf 6346436652957855711262) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719401) (lf 11007172644) (lf 3288719401) (lf 3288719401)) (lf 135804250415303) (lf 3227943)) (node (node (lf 44531361898505) (lf 7896017203845363302440) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974287311026) (lf 6124958618387998687240) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 8523604055) (lf 3285391)) (node (node (lf 32437673615371) (lf 9297996782744185028662) (lf 32437673615371) (lf 32437673615371)) (node (lf 8523341871) (lf 747682203089190934) (lf 8523341871) (lf 8523341871)) (lf 13577380161132188794928) (lf 7526983234382605828120)) (node (node (lf 95119098552453) (lf 9372063014101892137072) (lf 95119098552453) (lf 95119098552453)) (node (lf 1695823) (lf 134151559610406) (lf 1695823) (lf 1695823)) (lf 69826975227999) (lf 9298059816646293913624))) (node (node (node (lf 7379454317793297612932) (lf 8043564129339985739806) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 32439284441139) (lf 1157533967831318578) (lf 32439284441139) (lf 32439284441139)) (lf 8120901657) (lf 3277107)) (node (node (lf 5570256915) (lf 7600959370658021179432) (lf 5570256915) (lf 5570256915)) (node (lf 12416622761) (lf 6124958620587021942796) (lf 12416622761) (lf 12416622761)) (lf 761945) (lf 3506553)) (node (node (lf 981871590655615122) (lf 9150566945342316298294) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1056829) (lf 16509747222) (lf 1056829) (lf 1056829)) (lf 136355885252788) (lf 7600815246673852039192)) (node (node (lf 100067236446375) (lf 747686058225090572) (lf 100067236446375) (lf 100067236446375)) (node (lf 5436465225) (lf 13288456262) (lf 5436465225) (lf 5436465225)) (lf 3187075) (lf 6198817663272125448220)))) (node (node (node (node (lf 9463472261) (lf 7895963154052764991516) (lf 9463472261) (lf 9463472261)) (node (lf 6789194545579406164104) (lf 1157559254183215118) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 981902380739747986) (lf 16509747310) (lf 981902380739747986) (lf 981902380739747986)) (lf 3244303)) (node (node (lf 95118293082253) (lf 8043681222930297585694) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702322573477) (lf 17248993398) (lf 134702322573477) (lf 134702322573477)) (lf 122060556427474) (lf 3260747)) (node (node (lf 954848893111255172) (lf 7379508373079091216430) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4094124077) (lf 891789699281633292) (lf 4094124077) (lf 4094124077)) (lf 1712289) (lf 6862891436130552741904)) (node (node (lf 52228882915343) (lf 9371927876426256826426) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468216364308684806) (lf 9076743924857162055706) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 13872528070710259515480) (lf 8043564126041450856472))) (node (node (node (lf 4765048839) (lf 9371783744745506291740) (lf 4765048839) (lf 4765048839)) (node (lf 34637770711055) (lf 10805526550) (lf 34637770711055) (lf 34637770711055)) (lf 48934106587159) (lf 3244315)) (node (node (lf 81605370723237347941498886) (lf 9372080983420424912926) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34638307581975) (lf 17247977546) (lf 34638307581975) (lf 34638307581975)) (lf 14832853149) (lf 3375457)) (node (node (lf 84023517546408279781031942) (lf 9372062977818008420398) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992669) (lf 91268994875406) (lf 12684992669) (lf 12684992669)) (lf 68727060930637) (lf 6420169582758764707864)) (node (node (lf 270361) (lf 9371927887421373104206) (lf 270361) (lf 270361)) (node (lf 50033081294923) (lf 7748524313849688014884) (lf 50033081294923) (lf 50033081294923)) (lf 68727329366109) (lf 9297978751853001097240))) (node (node (node (lf 84122371432583) (lf 6862945487022662680606) (lf 84122371432583) (lf 84122371432583)) (node (lf 7583703081) (lf 1157522971909570598) (lf 7583703081) (lf 7583703081)) (lf 9076798002144061571270) (lf 3424553)) (node (node (lf 97316511015053) (lf 7379517376979811090472) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655833) (lf 84671522357256) (lf 3825655833) (lf 3825655833)) (lf 8523603999) (lf 3457393)) (node (node (lf 85231410240267290920763402) (lf 9150485880549023481910) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 11006148630) (lf 12819325087) (lf 12819325087)) (lf 68727597867093) (lf 8043492068447412797464)) (node (node (lf 94569275629700) (lf 1157502079175065608) (lf 94569275629700) (lf 94569275629700)) (node (lf 61028197556239) (lf 891803993067012134) (lf 61028197556239) (lf 61028197556239)) (lf 140754603131102) (lf 7896134288639582126104))) (node (node (node (lf 1812045835) (lf 8043600158137004769310) (lf 1812045835) (lf 1812045835)) (node (lf 1378133375436873746) (lf 1157559256599134258) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 14564384921) (lf 3424565)) (node (node (lf 1728659) (lf 7822347321140702724136) (lf 1728659) (lf 1728659)) (node (lf 16711622825) (lf 84671790792716) (lf 16711622825) (lf 16711622825)) (lf 1056857) (lf 3244411)) (node (node (lf 1286173) (lf 9372080996614564446262) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 738675006250450970) (lf 1564849) (lf 1564849)) (lf 69827109511255) (lf 8855193843688383250456)) (node (node (lf 1384489) (lf 88520081883148) (lf 1384489) (lf 1384489)) (node (lf 7583965201) (lf 14093533258) (lf 7583965201) (lf 7583965201)) (lf 3252619) (lf 7379409283991684235292))))))
set_option maxRecDepth 524288 in
private def p21023 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xce40544c9182fe296c13580a894b7296c52b8398965705fc6474b0780a2014c3a480d10036005c647811d01fa02a41358a5b14ae2e941cc830506661d4a2cfc17f0bee3244233850f0a321214244848b08fe2cac0928861113a226c450837b193a12cc2f58b071942156c21786b50c1a1b0437885030896167a650c5cb1772157c4514b0783aa02a2329c1e70332053c02880530166006400d80170ca632841be8b23160e1d24584820916052c1e17c82fd03c22c1a650c65303ce066402a805100a6070400c801b009e2c9c6548c91194132ae29787609953005c027801b0032070406b805300a201540f38653164e06646508c9d82fe17dc23384850912122c23f812510c2227444d88a1096617ac654887106563272654c1d51605329e32686110cda08a2652c1e31605328e298876299431d244facb03041a2c224f9c26b067207544fa89f307312cae0bf85f71656119c2428489091611fc438889d1136228419584b30bd632760c486490c96183430786c10d6e10fc2144bfb864e2fea64cc1270902130421d85310b9a15d2648c5f719220424244832710f1325e0e385f70a320e62648c5f70212042c244848b10f2226c45082e7096615940c482930c961bd433f4c8d874e0ef2593c14f0166070c0d7814f164205545934c8b83aa31ce19c82ae98e30bdc08e4c4986420b6c17c82fd05e6216c42e8bfb84ee0d1c642828e9657071c2fb8519090a1224092886116530ce41358398964f0e0405981b106d2141c27384f10bee1e7c05c87e09647070c0d74b21870202cc0d8835f06d2141c27885f711fb1f1405c87928df7217c17e87528d9f193c1bc86130d19131e26385ce8d5b1e0c30188fc8d3b012c00a465590ea180c3a6465382fe034400b80a90466006c5de462d890a17da30ec29d0239180e0e38489029917de0e3814c8b6b070c1af81ae8887187437e869a844731c432a41e783ce088c0298051033200642218b0c8a931a743564443800a000464b41e781fa079a1f1cc330d350ad6639841a83cf014c028819904460ad40f3824101720f8c00c8b2287c700140018001078e325434d83030bf60a1c31482b10271079e00280030002079c15882870606324215ac22300a601440cc82b5091a0f8c249849501fa07940598019009e005c22144978182195c227c6e90c3d110e592844f16410f8e2468223033202cc1f18491003203f40298051056a079402780171656113c59443e380322c9a111c0d1044609041f1443f888610fc28143c38d2617ec34d83c2889f0054026844188b610921f1c17f0036005c0548233176d0afe38a8680856b001400082c31919088e0298199000600042da817f01a2006c00b844f056a0cbc1bb83e302aa066424b84ad00a601440f382bf05860ac40bf800103d20f5c02880d70382034400b80050002195432c85fb0c061bec316813b087a1104054852317f60ecc0098223050d0ad61f184ad003600640e080d500a601440cc81e719320afc15a817f193a0624324864d0c1a184434386a71916014c0cc8003000216d42f6805301ae034400c801b002e312432985f70d9e152422746538002194c0f44c49877e0f2a1f1c0530332000c00083e30b6b030427dc61f0bfe195c0f4444f815208cc5da43e380a60664002800300020f8c1908c9087c7014c0cc8497000a000c0008c910032070406a805300a2079c27d86170e261ae434082b5057e32741618275000a00041838c4907c60f840f486550cb217ec30186ab0df618b42da813b0bce0de4343860d0c92062427b84b3089d31260f382bf058600042ee85b518921bea2eec5e709b61772648cc9102c9327e2f385dc89f7191c34284fa993b17a425b837903121a1c64dc7090c911a2e2f6855506f21b7c370868a99330cac11486690cda183430886870c9a13ee27d8c8a892f06640288053000a000424b8c978572323224bc17f092d3256002800302ca1904301869f078d324e35686ff8dd21bfa24bc0170036034405482331749110626a83e1088e0f7422085030d7e185c35d8713092e17742db4c91989218f2647c2330151323609c862d0c0619640f54c8b856a0afc1bc4c8981fa0052643c7150d712fee5fd8bf90b4e165a227c419089d321633e867f0c1a183c343864b06f213ee27d818883cf001400081e702721964641c6d70c59320600f83d498ff1af434b4607801a181630386048c17182c32e4c7d8cba0e8c63dc60b0d3131e637e861c98b7316c0f64c77807e17d42f985330a6a0ed40ff839f03d21a5c35e865a98eb106c1d18c738d2631c637e86aa8d3b1ba434e4c6f857609fa4b3c5510a9a259a636c6bd0d6131ae0498a0498d31b5c3574c67807e07aa632c41b04fe1ac435e867898c700dc12081ec98c31bf43394c5f8be617bc1c8838305a6164a62ec1eb18b719542fd867304fd3166014812484f30ae413c86730dfa00ec32a81ea98af01940a64c5580520052629c2b9147931462f985f1086e15ca33bc6d70ced313e1e28c4d801a1a7437485fc9897018c0744c49986607a249fc585127d311e2c189c2988b17cc2f8829f0ae91a8635e86a09887021c1e34c418092005261fc3db187b0f1c1d18c370d3530ee02080149873149452d4c378dfa1a4a61ac4610b2130ce37e865498630f6c1d14c2f81ee106a616c03f03d9) (ReplayFast.packedGroup 6 0x541bb84c70eb20e9c33581f303e21324181836f09de0fc2264c005000600043a9815f06c218f43b385fb0bce18a409d84d70ace10241f544c7868a1d540e080b90caa0d8c1b587510ece14bc29887610ec6152c170868a86ef013c00d80190382035c06a805300a201540a7819903ce1ffc0d7873b02c2005c354837b038a13243a4837f085a1d2c08d875b07061d54002800300020ddc18f832d0ea6057c3b2835b06c20d7431e87510ece19542fd80b90c521d6409d843d0b0a135c263856789c61d7c2548414898f102429084870b32131c1568bba885b04340cc87550166075410f8015009607c432a80b90eb2100c1de850707d50f2e0e284c9014e06520b0c04f003600640e080d701aa014c0288055029e06640f387ff035e1d54354874f195a195405c875907060dec39d81c50e92005c0b0874b064a14bc3b086671932065426284c90eb60f343ab41618d520dec0cc8051009e006c00c81c101ae03540298055029e079c3ff81af0e760714646875b02c2065425384bf0992132c3af87570eca1a942f48567195e16c42e1870b0e1a183c30886b70d4e10b424883ca82c3066402881af009e006c00c81c101ae03540298055029e079c3ff8c8d0eb61d543548cad0caa02e43ac840307061cec0e28005000600040c980a70eae12bc3528caf060632c43b3836f0bce0ac409c86290bf618f40b084d1082a1d7423d84e90a41105623484150a0610a4659c6c10d6b1c2435a4cb188060e0c1a2836709de1d442908653090e17ac3b14caf868a001400180010ea6057c1ad83610c7a1d443b385fb05ba179c314837902761a3423484d70d8f184c3638502995b0d7465687528d4b12bc3548345035e013c00d80190382035c06a805300a201540a7819903ce1ffc002800300020ddc18e875302be0d6c1b0835d0c7a1d443b386550bf602e4314813b08d2135c2c285030d7e1b0430b860d0e261a942ec83cb092a3252646c6a907060664028804f003600640e080d701aa014c02a814f03ce1ffc0d7873b038a1d543a480b3002e1314240810f002a32341818cad0caa02e43ac84030cd614840f984ef06dd32b61a2836306d61d443b38ca58bce194a646c04f003600640e080d701aa014c0288055029e06640f387ff035e1d5424086a90ea60d7432a80b90eb2100c64646a983320144027801b0032070406b80d500a601540a781e70ffe06bc39d86a9067607143aa87490166005c086811b0eb632443a5822b0732099432a80b9194a1d621e6c4af0a860f32652c015041e19ae1d3804c845717c42f985f50eca1d8c3b084b1065a157c2388541085e08ac35b86f50cd5324619d826b03aa296a354c19900a2013c00d80190382035c06a805300aa053c0f387ff035e1cec00b8c91067e0644652466f88ce11ec24384810eba1d8c3ad82e70aca12c422543cd84560f3433786c90d5132460e080d500a206640f3804f0036006406b805300aa053c3ff81af0e9e324439d81c50eaa1d2400b839904d609cc132874b0ec2195419285ed01721d643338c99032a129c26284c909961d6c3ab87650ace151c11585c70cda1b843864c99838a064c64c46678bda0c9400c801b000a000c00084cd09c613bc274875f0ece1d741ab854d195a04e431485fb0c7a057c2d982290bb632743334cad85ba1614654c379193e32863428c9d8e2a1c4a64cc4030e9e1484233847b090e12043ae876302461d6c17380ff0aca112c25484a10ebd324600d8005000600042f285ef0be217cc3b387650ec60ca42b082e7052619f4306868706f20d341a9815f027218f4642c6fd0c5131262f285ef0be217cc3b387650ec60d5c593c32905ce2c862b08b06835f013c00d80190382035c06a805300a201540a7819903ce1ffc05981c3035e06c41af836506d20db459083450a0e14242788871112e179c3298745178a2c9c3b580b90eed2f163ca80b90f952c9e1bf804f164e087c64c81fc978716042c287ec96572f142488bc2964f07541124653863a0b7413b83790ca60a3a451c7090cf9225e3d280b90fcd21c63c880b90f691d163c780b90f551cfe39f80b90e891ffe05981c70bee119c283850f0a321214244848b08fe06c4430889d113622843ff85eb022621e42b282e7069e112c25784b1112e228c1a18399032a0d140538871064a2c1e14983790ca719f43848686889717ac21786b50c1a1b043788503089616821a7c26b10e20c94149867f0c1e19ac11441e78332053c028805301aa070405980190036079c16d837d070a2c8c329874905ee0bc43a78751064e2fec37d831904ea0a3c33f8c850c1e0d3c335874d045227d6110874a8ca70e141be82db05f20bf41798c4910be217442d8319064e09d4147867f190a183c1a7866b10b208a42cfc22110ad079e0f3819900aa014402980d70382034400c801b009e005c593859f0e92194c00c801b13e918fe374863e8ca7013c0288b270332015400b801b003203440e080d700a6194c2cf87550e922c1c1c1837f06f605fc6488b2b043e14bc29887610ec617b464e80fd02221d6c65080a90ab6322a650c471096610bc35a86b70c1a183c378864b0b4a0dcc0c44c9d82fe047c24080ab002a102464cc04b077932460bf811d01fe32640554b07809e014459380530e9205fc068801b002e2c1c595817f1922)) (q (ReplayFast.packedGroup 6 0x148423384830faa160417082870bb21c4c30b86850dde0de42d0831f0ab6322c3c44483890611f43e683730f9d176e26885e7080a1f4c2a685db0d4f1c4c30b86db0aa91a06201863d8d4a0faa0d6c59906da0da41b2816102be01540288871178a225c31e84ed035a14c45e18595173518f602881610b320da41b2836d00aa2f1415981c3016600640d8889710e214c435385930b020c260c58b1a856716641b6836906ca0d7c1c1834502c2070c0af805500a2014c06a81c1003218f43b9873d0f0a1dc43b7876b0bce0c8405c81810eee191c32484f10806185c30686810d0e0de417082b30f020c2424385b30b5e14843be84bd0f0518f62cc836d06ca0d7c1c1837b068a05840e1815f00aa014406a81c10166006431e870b0d5213c436781b08d530db41b4836506be0d14354470b8e861f643e187b10bce0c840c086470c92185c30686810d0e0de417082b30faa0c242d985af0fa21f5c2b684bd0b951b3e36780fb0902005c08f46cf8806148400b80fb02f612e408f46a9838221c45e2889711fa1cfc2f3832103021924306868706f20b8429886a78fc602e43d0463d8b320da41b2835f02c2014406a80b30032006c31e84f10d4d132626487d88d4f070c34581b08d4b0e9c00a468b802e199e07d811c8c7b070443888fd0e7e1d1416e8bfa8b3305840e1805500a2014c06a80d7038202cc00c801b002e2c8c0db850b09ce13b427884f30b32059c0b4863d0cce1e143be877b0bce0dcc08d87788ccf0cec1cc8265178a199c29885910cdb083c16c466784ca225c438853117860a1c0c58595161e2c1415c8207161518f60e0863d0eda1e143bb8771002a179c05c83cd0ed61dbc0fa828505a518f633381c10c7a2f141148669850a10b231ec1c10a6218f4132874511fa0f3443882850b220b5a31ec18d0731166605981c3036e13cc27684e70a161414266816102be014402980d7038200642cc863d0e7a1e143be877b0bce12b41b981830ef2191c32486170c1a1aec3608503087e11ac24c87810b6616b42b787710f060cc42e546678bce18a429887d88c7b006c00c80d500a2057c0b085990c7a02cc59181c3036e139c07d817a8c7b02cc0e181b709e2142c0e08331073209ac132873f0c7a19361958ca7030118f63c380b90f1516660598b2301f61662314c5e70bd61fca2fdc6150d95166600b81610239159e2b585ca8993179c114442d83de0b4a114c7b10f520f343e141618386065c0af805500a6035406b81c10166006400d804f002e058416d837d070a0e4417c82fd05e60c0459181b7099a141427384ed09e213cc07d842d045205a408a84c90ace0f3447388e506e6238a2b3c8f311ea0dcc47844c991b223541b988d68453014c216822902f510b62f385eb121508a6181815f00a2014c06a80d70382006400d8229085a13240c0881f102a205c411846b035e15842ad85cb1049132600d800500021924325860d0c1e1a1c33f837909920a3c15b813904fe318431444c991ba0d4c467442d885a205419282211021131e2d1860f0de510b619388d911b6235c256846b0853060c1bbc5030c921c243604229838208a41bb832703021924325860d0c1e1a1c33f8379051e0adc4758357118d0dde40e80b9102508a646280b911a505860e185f708ce141c2878519090a1224245847f036206dc07d834506be0d941b4836d045205ac0898377082a05842f385eb1351058621484a902c2252c329895a88532534329895c882b268c4a489590bd6194a1bbc9870bd626044c1898506e712a40b04229868a08a447688fb11be206c19085eb05c20b063678180845304941a282c1105a211c42088451066160c2f382e106e60754414831f06f208a434387090cd10dce2cc8bba85830dfc1a282c103021924325864d0c1a183c30886870d821adc336837303aa0ddc25984290452245448b85eb087d0dde114891286e7087c0fe859900962ebc5dd8a59089a0de44d282e112b50b061bd837306420cbc4c08983130e2624259844b0ab6172a0f3c4a7097e13143af875b02c3133c20a415f8382035c06a805300a206640f381610166053c1be8b2305821d2417f876300020014001801b05ee1d3c17887510bd60f340af863d0bf618a409d846b0e760e441c282db06ee06bc2ad85650ac21d6c3b284c50b9d0f361a3865286ef070406b80d500a6014402a819903ce0584059814f06fa2c8c160874905fe1d8c17b874f0eaa1cec1c282db009e005c002800300020c9418e874b0df6057c1e5863d0eae17ec314813b08d60dbc3ad8565095e112a1b7c0b3021e0054110874d01721d64108866a85830e1416d814f00360014001800105f20bf417983010fee217442d886d022a219c2b28471035e0c9418e885702be0f2c31e88630bf612bc314844b027506be2f582930cfa183434386f106f20b042d0416182c21aa41bf837b03320144027801b0032070406b80d500a601540a781e70ffe06bc39d81c50eaa1d2400b811b0eb610b43a5836f0eae0f3419683770eca132c0ca43cd879a32aa1bbc0d106de005c027801b0032014402a81c101ae0354029814f0332079c3ff81af0e761d24354837f02c210b4056436f83320144027801b0032070406b80d500a601540a781e70ffe06bc00b873b0e921aa40b0811b0eb604343aa80b30812) (ReplayFast.packedGroup 6 0x6940d181c10a621e842f582e7046e1e7409b8183082a0d3c2f887a308530ca4590434f838a0d3c2904415897e13143cf83730f350d3e23582e70bd6138c277879f0f4a15fc0f38793082a09ac3c3832506f2131c34441e785ce17ac214413b802e013c00d801901ae0354029805100aa05840b3817f02be0704059874f03ce08ec1328cad087e1d446518167038a058402880d50382006c0028003000217ac17383cd069e1d4c06083350c3e0e642ff85f10c561d9409d83290ac211ac0d7443f84ca0d5e0f78254869f0b9c2f581c5079a1d4c19a83990bde17c42fa87670eca1d841a985810652152c21f85dc83cf07042b386550e9e31240e281e70a0e143c240866f02461d9407d834319320652160c3cb0ead079e0e2874f189214c43b185eb080608dc3ae82c1069e079c290434f85ce17ac26684e309de1d7c3b3857f06ae0d3c20a875308530c742d98482882b071419a835b07310d3e1ab82e70bd609ac139874b0ec20c942a68ca8846f100c11b42c18e9e071462485310ec617ac17384030eba11ac160875b0aca112c1b984a70c2e1d7a160c7630ea21d742c18403038a131429084ef056f16540c0c309173505fe0e085f70c06044c08a810708ce141c2878517091611fc0bf80b5034606041328415069e0adc16082dd05ce257a1a7c3630cd10b0615b82c1069e17ac4d2813712bd105619a835d192d0d3e3298415063a257c2b28b068583254c09b8982856f250c09b894a83030704495892d123e24c42b282e70bd6112c1b984af125e249c0c0818b07a1060621084a082ff17dc23f848b022a044c301817f113a226c3ff8879114215940c682e70bd60d3c1b98c97113e0d140b88885063a2c1a0b3c16102be0154028805301aa070400c816705b6060415b877310c2206c17c83010346234432688fa856f0b6c17b82fd05fe1ea43aa87430cce1f520c0c16705b605840af805100a603540e080190036013c00b842903021d2439e80b503461dac14782c106420cac3b882210ed10a3e2f585ed0f0214ac3bf418185b6070424482f905e60c040c081a3016e0a3c20182b701f618f215bc1e116f90a3e46989010c9a20720c0c7f710b621b442e83270bd60604324864b0c1a183c343867f06f20adc14746678346193619385eb0581191e05c80b70e9910a60b382fd05ee057c00d80170cce05a610d8b7c82cf05840af805500a2014c06b81c10032013c0b381690ee6218440d85f7034a119c242848b11f223ec25985eb085105a60b3816102be014402980d10032006c02780170c061d2405a80b70ed605a43bb45db86ba0e620b4c6030e9205a43458afe82d3180c2ed868b02d1176e20183630ede04dc3bd847b046f0e941de41698152098c0b4416782c2057c02a805101aa070406880190036005c0b382370bb61d5405a81a30f2a1d0c07d86670c8e19341bd838306d60d741b1870a8c9b19344f987888c8f02a411081748c2f138c29045db82ce005c11b81610bb6013c028805501f6047c0ba835d0c8e159e2b3831e8bb7176c11b816702c2015402880d10036013c00b80fb0c2e1aec35481748d9f138429046a984ca006419886a88d77159c18f868b81f61a2c08f46a993f627f41cc468b81f6191e20184810c7b1a941de4617815209ac0ea833914b5176e11b81670d151666271840307060e0425d852107720faa2b3c0b9016e1952264c4090d4a138c1f5449986d60d741b184c8863f1d6405a879884f31a1c1bc423782be006457f8017003603440af823682d329145be8aff148205a211bcc8f16f906b609b87b483071d4405a879082d308dc1cc416782c2057c02a80d10166006400d804f002e17dc2838517090a1224245847f02d2059c1bf81ad01f604940c1817506260d6c00a82790b2a2c3458d82bd12be256c2bf896084f302a40ea821f00960faa0c1c0fb03060d740ba41ad96fa03446478afe82cf013c2fb84850a32071c0b0815f00a6034400c801b002e059c07d8125165202a40d681750606006400d8b03051200640028207053a2c3413c8b08835b17dc24280fb024a06b464b41678bee121428c81c701a2059a0b4c0d102d20d8418f80fb02e90c7e2fb85170a1e2bfc0d8c3cf015505a62fb85190a0e178a0b3c16702d106b619881748307060c05c80b710e9060e44c80b51251059e084816704d6325c5be823715fd05a60928b2901522bfa0b3c0a903c62bf20b0c15f00a2014c06a80d7038202cc00c801b002e070c0b081ad05b60df459181b7099a139c27684f109e6060c0b4816703621e143be877b0ee2179c1a685b3063e0bd417787810eda15fc18e84838bb210fe6508378863f1e142f3877b06e61de43b783cd02361db20d8c38d06fa02cc17b82f105fe18a40d88015056707c412a41b183821d1443883cd11f9060e05981c306fa06dc27984ed09ce14142668391070a07040d8873d0f0a1df43bd85e7095a0dcc0c187790c8e192430b860d0d761b04281843f08d612643c085ad0ace1e0a0d8c0b306fa2c8c07d8c70835b05840e1805500a2014c05980170b320da415981ad0ee61dac05c877709e2100c0d881670c7906b6159859906da0da41b2835f07060d140b081c300aa014406a80d7038202cc00d8017035a13c40d8816702d61a043ec87c30f2a1ec426487d10bce16cc268818f0bb6))) (q (q (ReplayFast.packedGroup 6 0xe440e284c5090205a40f38403082a14843dc87ed09de16543f785810099079e3ef810f03ce00520b4c481098a0bfc1788391038a10f409b87b50f7a100c29084ef0b2a1f042bf804d821e05a40c58b050d4a0054104804c834b0bfc17882f705b607043aa874f0ea21d8c2f583cd0df606943ad84710aca06bc19289f4834b0bfc3b180b3021e069423580150eba079e1d481f0834b131417f876305e21d4417b874f07220e1416d81c106de1d2c19281af0ab615842e5876483070884056418185e205fc3238183063e060405a81370f2a1e7423d8236830305fc323831f05e2060c17f82f707220e1416d81c10eaa1d3c3b185eb079a1bec0c0875b08e215940d783250e96069423d875d06e6112c3af84af02e20b020d2c403046e079c3ae83730ebd0606323831f08060bc40c182ff0722071426284810a4208dc277875d0ece16542c2830905ee2e0c1b781e282ff0e4416d81c105f20bf4179830102fe06040d280b70456234446f88fb0bd60f34476811511f211c42b281af064a0884460422b86020bcc17e82f907220b6c24481150456100c0f382b7046e235c4838903120a17ac238856509520b7215bc13711ce233c47188e9095211c42b2844a84570b6c48088d311c223fc2f584710aca0f340d788ef064a0884461418186020bcc17e82f905b6216c42e886d0bd60f3408a86fb10ce11c42b281af064a167a0bfc17f10c202d4464417f82fe07042448115030202d44638137046e23320c0c40303ce21b4433886b046e17ac1b9886882ff05fc05a80b7119505fe42c80b910c904ee0b3816102be0154028805301aa035c0e080b30032006c0278017027605fc3a48773016a068c0d280b70ed61ddc0c0822b0bca17c42f986ad0f02046c18d877884570a3c08d818d08f61dec09b876f021a00540d6c1f50cd506063b681810bca17c42f986ad164e1e020c0c77308060a3c0c0818d0a0e0fba0c6c7790806079c11b877d06e61dea0c0c77309021dcc20181c5098a1484274877b026e1dbc1b181810732098c0ed8b7d03162c0a0c0c33f03b606345be417f816617dc30185070a2e218405b83ef11ed04ee0b381c502c20154028805301aa035c0e080b30032006c027801702fe04ec3aa80b50346069405b87950f9609940c0833b035a0e641b187b1026e1f3c086801503e70eac0f8c1f1009906b62f285f10be61f5c3ea811b06361f320c0c265038a1ea424c8181073217942f885f30fae2c9c3ea41818932099419a83430fae17a41ab82288277005c027801b0032035c06a805300a201540b0816702fe07140af813b067608ac0d6851908f6121c0f9826507320dac1b18595056e1ee43f78bc303010ade1b583630b2a04dc3e087bd0afe06020f9c0b50166159c3ce8137030604340f941ad816e06940d181c101660adc0d685e50be217cc08d8353082a1f8c3f287dd063711c418d4353887e17cc2f7859506a61ee43f78bc30c2d0d4e2f985ef026e1f0430f87bc85c31edc09b87e8835b099419d81c507320dac1ae83630a6218a40d684150fce1f143da87e30b020b8408d87dd08e213343f084bf09c2148420487db095e140c26386c2835b0cec0e2826507320dac1ae83630a6218a40d6840303ce046c1a287b90fda1fbc3e387e90fd611c45e184cc868b04dc3db83730f750ade0d280b50382159c11b879d02361e6c23482b70bca17c42f987a30f420c6e2af84b105bb140c659842e856f100c0f3879f06e617ac29887a084570cec0e281c1016608ac132843f0ea20b7428c847b090e0e643ae876306d6160c15b42dd887e1d441a28759082a1d7429887630b060c6c16e875c868b10fc3a883450bca17bc2f985f50ece1d8c3b084db06a616042a586a7193d0d1621f875104ca0cec0e28399068a0dac1ae87670ea6136c24185310ec6160408d875b08e210a4266875f097e1b3a266c5e7095216cc1a7c503069e1762241c33b038a09941cc836b0ece10fc3a8875d0b0a14c415b442989b6179c204840f0eae1d84257854b0a06327c1a7cc9d0d7d08ae0e080b30ace08ac283810d0d0108ae20182370eba14c43b185eb02361d6c1b9875f03ce0e0c1158c910e9507ce352801503e6013218dc5ef0b2a185a16ec7630bd6100c0f3875f06e6046c3ad41e7838a17fa09dc017009e006c00c80d701aa014c028805502c2059c0bf815f038202cc09d81a3034a02dc1a781e708ce146423d84870902120c0d6843f04ca071421487b90fda1fa416e85eb0aca0f340d787c70636176a214c265038a04dc3de87b70bd60b9c2ee856506e60e6422587bb095e16643d941ad8fbe10fc0d641e784ca133421484030a62105421f81c503ce1ee43f685eb079a1f1c19a835d073217bc2ca87ef0b02185a0f3c1370f7a17740f385ef0f82165430fc57f0c2f29440c58a0883cf07141cc836b06ba1f043d7857f03ce1eec2ffc4bf0c2d177617385eb06360d0c1bc87bf0d0e1584306867d052510a613281c5087e1ed416e85dd0a621f8c2f583cd0f8a0cd41cc85f108521f922eec36b06ba1f9c65287c4899b1eac20a84838f5a04dc3d3843f86c610fa20ac40309d20e941f8434f816a070405985670f1e100c1a784670a1e11ec24384810f3a1e843cd85eb05ce15941b9844b0f3e12bc3cb83d1014e13240f1816f82de2df21a7c403016a) (ReplayFast.packedGroup 6 0x1462f785f30bea275c03287f105da11dc04485f113b20e441c5805106ea0cbc194832d10a6253c48d818b0796027c147873707f60adc02780571212034402582da80a317bc2f985f513ae01943f882ed08ee02242f889d90bca0e5c02984f9096e12c425a8853138e0a3c0c5811b014e02844a7891b0e6e158412d818d00a222f40d185a4856f06fc0a380dd0c6a1bd431141a3837e1bcc37b860f0c26188c344863901b20de40d18144831b1464024804100aa0b82029c5ef0be617d44eb80650fe20bb423b85e500a60124023818d0b4616942be855b077e131a0c6c5ef0be617d44eb80650fe20bb423b81bf011217c44ec85e50a32142c1cb839107061bc437b860d0c26192431c8189028a214c0c581b3117a04ac09489d1014a1184169841304ea063415b8467938e046c4a743bf8bea17bc28c850b07220e0c23282d913a204b405240538bde17cc2fa89d700ca1fc423b81bf0112179428e85190a26142c1cb8383036e22f424c84db0256274426683eb08c2270462884e9083a27541e7828f077e119c55c8a1900a60c2405b8853013e1cda274c013001e01942f885ef0bea27642f989d7138e047c2af818b149e066450f44db8bde17cc2fa89d700ca1fc41768477037e02242f889d90bca144c2858a35028a131c319855b0c1a192438381890b86214c0c584a5144e12544ea44cd8bea17bc28e8397072a0eac02283a9138203a44d3873700b202dc4f044c9875214ca263c5ef0be617d44eb80650fe20bb423b81bf011217c44ec8a3b028a157c2b08633138e253c306811b0c92062442944998bde17d42858383072e06dc45e851d09ba13644e089d107560faa083c5f10bde17d44ec85f313ae157c2b089c70232253a032c39507220e2c1c18c97003e17d42f9810700ca0052083c3970be217bc2fa89d90be6275c289850b070603ec07f810b0212041c0d989c70af6214c45e855f149e054c25189d4891302241ea448385da16840a386f708f71b2431c446b808e00520c4c32f0311119e2fa85ef07f20fd44e0444b81fe108211bca7f14de0e441c18a3b05a608da21fc4150d7d10ae31a86f50d8510a6308862480cb019c032853a882b1c5432843d18a32142c07f8460879b17c42f78ac70be6276c2b189c886ef051c0d2818886e719cc1b7c6fd0dcd0dae010801486af0e441c182d28677196433b827a864b17cc2f8857507220e5454a838b07060ab42928a5a861317d42f885ef06120cec4ec4115872a0e2c11c83090649044e2f985f1022a044c2bd43538be617c42f789db0b06274a1a2c575023615ca19dc54312390c962f885ef0bea276428e8397072a0e2c07582390e722474049854314090c262fa85ef06110c7e1ca839107160e0c0218c9686372a046298a70861314fc2a3891a821b17cc2f8810f021a15ea170c5f50be614ca16dc5f50be6147428c82c1877a14ca15bc56106520a442d2867d0e121bc2147c5f50bde26b42f889af0a7a2a5211bc2b9014908ae12781f884530ab401481e283e317d42f9820d0a69079e15d80a4834b19243848632833f184436f4187803e08e2088c51d0a260f52052c5f50be614cc2f785f512f617c44bf80a512c614fc54a40a58bea17cc29a8a9503ce013c2f785f312fa17d44bd85f112fe147428c8513072215040f8890f034a1cc41ea83bd011202940538831033e25b411481870ac22514088869d01a108a62f785f312fa11ac23b89750f820ea40858014830f17c42f7897f065e12dc2fa897b07fe09840e085f312fa17941cb8186833f17c42f7897f065e12dc2fa897b07fe09840e085f312fa17941cb855f08e2061e2d286f10de6183430786490c461b0c0c380d90a06053c0cf80b300a2220a0f9c1810029079e2f785f512f617c44bf851d0a262a542a0853f121e258c1ea80890146029c39888310382098425b832f03ce18843068649031107c62f785f312fa14641c882ed03e217dc3e041e78112028c39881c103cd07c617582ed11d601c43e041e787fe03720edc495156906be13083ff0aad06b63848706834b14741cb8395014603aa0c6c55f08e212c42d2842b0d6a1bc20c1c6150c7506062898397071603ec0ca417f95620f6c566416f81f231920b6c41b02d3003435786d70c01059e07d801482c3197463d83a082bf0ae462d413b8206005206bc48f083103562f784ef0a41034613581d5043d015620483bc80a70ddc0c440518706142c0da404d80aa014402980d501ae070405980190036013c00b815f02c2059c09d82db072205fc02687490ee602d405b876b0eee0a3c20180d10ef20634233850f08f6121c3bd8781026e0dcc3b7877d05de1db42b2844b095e1dd41e880a703b605bc26440d188060e440e284c509021484274877b026e1dbc0d6810f002901360bf838505b6070406880b305ee0bc417f8181034a02dc02687b10f961ea43ea81370bd61f3c11481f302da060c3e684710aca06bc19283290f121f5c1e584cb02d1060e2748391038a131423c8169080214820b6c16d002905a61c281c503060652026c2ff05e20bdc16d804d02d2079c20a82e10f721eb43f684710aca06bc192878d063a08843e341e785fe0bc417b82db0f561ed43f187dd0bd611c42b283cd035e1f1419282210f1505a609b87b50f7a100c2f5834509c60fba026c2ff05e2)) (q (ReplayFast.packedGroup 6 0xa4034839b026e14642858391070605340db87f5117e016402b89ab121a039c1d289c5030202dc505812912fe322421640e78be217bc2f989db08ee0bb41c8838313a604ac26c81450c621c5435c84510afa0d4c4bf81f105b1028603689e680e302242f885ef0a3a144c0f983d510aa02444d7406f85d60812036c06907760b82034c2db0be217bc2f989db034a04b40d2825f052217bc2f880690e720704027806d0d92189c06d80a10dca1a4433286390be6276c037890d00e21fd423b8146814301442f28555051e2a1a037c20303ca0612036c5ef0be201a439c81a504be013c2f989db0cc606140f28213121a0bac1014069834a097c0278137064a17c42f785f313b60e5c28e839500d2039c037806d011224343fa82eb037e11dc05082e713920c2448e809f10aa00541598147064e18e44a886c9031a198c0e58204861317bc2f889af064a01442a183cc85cf0c9428c85130876028e07f8014814317c42f785f313b611dc04483250a32144c05180a1002a247442a832b0566272407f843a856712cc1bb4291809e17c42f785f313b601441cb851d072a13f427c83ff07f21ce44d780e700de01b405180a1011224343fa891d10aa0bac195837684bf01442f885ef04be0984486806f0e710a3e2f885ef0a3a142c1f083f11389061628e850b072a0e0c0c241a58be217bc2858383072e06dc45f81370bea17cc010853b042600542f985ef07220e0c07f80fd07a20b4c2ca8112826f17c42f7850b070604dc02180450a3a0e540318739030b0fc412a8180826f17c42f7813713560e5c28e85190a160e541c8838301d21ce40c2804b029a06dc3fa88bf00b2278405a8255128106162f785f10a3a0e541cb80e90e7204dc2fa85f30a160e0c29d83f1056606062f885ef138a01444a0854f030904de0c08136830b17c42f789c5128202e450e41378be217bc4e28137030a1ce41cb850b070606dc45f80b7143906263648626830b0e5c28e8395189504de2f885ef00a217cc28c850b072a0e0c2a7894104aa0c7c0fa804b0fea25fc2c981368303147428583a707e1036613083ff01b1053e2f985ef0b2104de23280d0825b0bac176890d00e21fd208bc1010029042608481170029046628e850b07dd044e2f885ef0be6276c28c850b07220e0c23182d713a602942c181371479044612780ce820f12dc0c481070b8d0436086828e81a317c42f7835301a2274a087c0fb18a9041e38786c90c9d03460968a3c80cb0194428883f02b6203a032c065112a054c4cf406582aa054445d40518bea17bc02880d110a60604083802100ca011400a406580a217bc2fa80d110a6041c0108181002a17bc2f985f513ae03444298111021e044c3f881bf020e013c2f28477090615f428c850b07220e0c02182d908ca0192087c107022201441cb85ef0bea147428583950706043c020804501ce287c0db8737117a02dc1f589c0821f01442f785f501a2214c083802103e5041e08785ef0bea14741ca839700a203ac39b81110a320e4419289e9020e242402b85f70fe104462f785f501a2214c2f889d90be6275c2af856108cd041e2f785f50a3a0e541cb805101d61cdc08885f113b217cc4eb8107129e15841928a9a82230a3c02885f50bde246c1848c6a81a301442f885ef0bea27642f989d70a3a0e5c1ca839107160e0c06880eb192e1cdc3f8810f051e02444ef805712120c945038561129e041c086c3091409041e1ca838b03aa08e2068c5ef0bea013c08889c701a21fc42f889d9096e0cbc0a785f313ae11dc0d240d1829e17c42f785f513b20cbc25b81bd00a217cc4eb85e50a3a144c1ca838b020e04644a781850c96193c30786130cfe1c3c06885c7039608e4086414f8bea17bc289850b072e0e0c0a741118bde17d4289850b072e0e0c088814f829e06cc45e8153094a2752088c5ef0be617d44eb84710be227642af832f096e06f40c281110c9506960de82ed028e06940c241118c1e1adc217410f80a20442086c3d306120a3a068c56105ce0a4a032c9d10b060292028c5f10bde17d44ec85f313ae022403287f1037e11dc17680d1077e03442f885ef0bea27642f989d70932253c2b0802500a200540868a3a81a317c42f785f513b217cc4eb8499129e158419688bd00ca1fc41768477011217941c883830252029406882d70afa1684378860d0c92068c429818b021d068e0df84b70311043e2f785f30bea275c03287f105da11dc2f285f113b212644a78561065a22f409480a507220e0c06882d70afa1684378860d0e0e19f4194802500a20e2c1488015021a043c52789c70962170c18281a281a317d42f780650fe20cb445e812b13a2009406880510a32142c2638463020a0052263c5f30bde0b3c2c94499804a034402881f10932063400a44998542126225ac6e10cc10dde0df837689330e4419280d1071607c415744618be617bc2c943fb8dea18d21e5c02502cd0cb60288025002a03ec19643bf90a612dc0c481a502890dd63448378865b142c1cb83830365068e18c89a081a3034402885ef0bea01943f88a2f002a17d42f7850b072e0e441c180fb01fa06cc16988bd025202920c6c391071603f415740d18bea17cc1ca8391004e007c10f853480c717cc2fa851d072e0e54074806300c214ea053c39507060aca029c57d0b45) (q (ReplayFast.packedGroup 6 0x1b2096c50b0be617bc28c8c350be617d429a81f30a32142c22f8513093e14741f483910706069428c850b08be14741f484b1063e05fc09683bf09420f6c0b042db8bea17cc29a81f384260b6a0d2c2e105aa069409bca7315062b4415d8136834b0e0c1c882d5077e07cc1ed8abd034a29ea0f9c5190a16117c0f9832a89432af42228ab482c3147428583e902c231da18fc5130a16127c5668ac11576123c18f4377849e011c06743258be617bc28c850b186905fe28e850b07d22afc0bf850b0a26128428c845f157e2b141bb832514a50a3e1fc85f30bde0a3a26cc03918790efe289850b093e146422f83bf14ce0f6c19544cd8c0200320edc24f008e07f2096c5130a16127c2f7832b025a0f6c18b8abd03b6174c4e64137814a2b342fa85f30a3a142c1f48abf12ce05fc09b44c794fa0aec56544b187220e0c18b81010255126624984188907125c0f64471889a0e8a233c493185d10fe5388241159510b628c850b0857119421243f98be617bc1fc8c4701490fe62bf858512d10f4e2fe800c826f0f4c09b40b7910202dc39743f1924217cc2f789390b0224da1e9c57f12d10f4636b86ea879b1b5c380428f851e26e20b0c50b0a26128c28c845f0bea17cc2f7823b02c20ddc0ed89bd137626fc2bf854d159505860b083d115990dde558837715a10efe1e68a7086a70efc1a98aaa87a317c42f785130a1626e44db832b0b5e128c18b898c879b298c2228a68877f0f7c1f08aa4872f1cb405a887c86ef1114562435387ba2aea04ec09d0471076e1a981db14950d4e249848f14910c7e5608acb14da1464285839107060b64231831f1471075e081849e8253075c51241278252049c2f880a5025216bc4bc434387060e4416a838b159a29b45658a7d15760aec1a18ac102060c64526830502510d0e05285f30be2123c4bc89770b5e15fc0b7432d81ee30bc0438168865717c42f789b7137216b44d8412d8be217bc0968127132e16b44ca43298dd21b4a192c49113610c7e161844912dd0c6e62683c68613021c24a83c6825b17c42f7812d13250bae0f682e7801a181432d4137807e04da170c38307220b542f88acd14da2b2c53e8ac10576111405289730b5e16b40b742c187060e4416a8185014a17c45668a6d14fa28e411b803f01e225cc2d78c5a85230e0c1c882d5030a02942f88ad1159629c45408a3d157a00fc07883db052216bc4b542b387060e4416a8aab15622abc53181a514ed090e2e986e90da6154a11bcacb089a28e20f9c1f304862aba0f9c23703e50a462fa829082c317d42f7816112650a4662d896701490a3e4b285811369097e2fa85f3139e16044b84243954e11245184237888a113451b4203888e00f40c64185830a28a418d82bd14bd07ce5618447147907be2dd8c930835079e35e86b10835075e1c1839105aa28745088a21142606962e981e6831b0e8c00686930dfa17e20c2c31b05760b0c51541818ba6154a088c5f30bde04420b0c9b90a9a26ca088c11102c216042bf892282c317bc2f98111014a160c49e414d8dfa1b4209bcc7d03d904b64e585af139904ae16c8286825317c405289550b5a255a093c5b30b62013a090c9110b5e246208ac5510a9e014205cc0b90e4a02ec39440b9816e02e443b407b8be617bc027855d138501e603d800f00f1044e0de82e9028d0446492893f127504361a185cc821717b42aa41098ae2130c2e540d98be20bec2b685aa81a30cbc2e240a1824e0044090407183760fd405d8503087e069a035c02903c101a607f84370845014e17684770a0610ac0a2404f8bde17c402787f500d201c402083250be6276c1cb850b07060084084801512a2042c07e80fb139206cc2b28237049e07e403580c6809f01a40388041009e17c42f785f313b617941cb850b070606fc1768477028e18e436486f70042005407f80fd01f606cc45f8053022501c62f785f10a3a0e541cb80a101d61ce40e085f313b614641c8814d0fea0bb423b80710dea18d406889ab00b2051a068c5f30bea14d42f785f10a3a0e5c05083910a3205343fa83bd00d201242f989db0bca11dc17680710dea1bcc2d1857d0a160e0c06c81f100520b6400a897f01a203fc23140d9809214741ca839701d6142c1c8838b0706087c12781fd018e0b5c0d98317012708e411240718bde17c428e8395072e0284075873900a20ffc13081c100d202cc2f285190a26188c36e80db01b206bc02c8057135624341ea83bd135e024c024811503ae01c2050c0690be217bc2f989db0bca0e5c28e85190a160e441c1802501420f2c00a80fd01fe05340d989e70fea22fc0df82ed08ee044c2be810d13560ef42d186f70d9218e40a28129025625fc4e982d3074a0442086c5f10bde17cc4ed847705da06fc03480b300a217941c8838300b6168c48686ef0dee1c5436486710c720514094897f085a0b4c4a081e504b20d5412140a180d217d42f9851d0a32012416040938bde17c44d7891d01260432036c16103d501a60368069141e0c942938a1e80d301a41cb851907220b841dd814d0141039e0128014814317c42f787f50bde17c428e8395072e01a417083bb01d21ce42858391070606dc45f80b5016e25044e283a513a6053c09580d113c625fc02b82d903de2432036c0a10bde17c428e8395072e01b407487390382) (ReplayFast.packedGroup 6 0x6d42738424893303dc24c4583890211e41d84109867a042220bc447082d15fe0fd836305de013a277c4bd02c1076600781d903f10bd610682fb05ea13bc0f04549891e1522290c5e507b109be011804504dd0866011821903c1144e11980270bfa0bdc0f1450b80960eba280c0230416077c19c81e089df003c0fd44ed80960eca264c48f0835118e27781f2822b123c08a44618426177a178c3df078d09ae178826a88870d9427681b681830f1c22180c086670d7c0db426b84d60ccc08743f3892a16ea1d4c20d0a710e2e023838a873307240e3804300460e621d3c1c3038a0c5c0ba4399841601ca1cbc1c903860e2a1c8c029038a071c07e861c8717093c063409d84da02721c1c2b901e20d5e17381ea869f11e420e8462859313dc27f85010b5e0d342c1428f804a04720f8c0b1015609b407441858a1e064c21a814f824a047c17c85f6824f084416481fa809f013c2e54119809e0fca088c04f0a41043e0278398816f185c45c40a782a620f2052c4df06b20d3a027c04f1545018e42488a502a2262a028c7f910e60554437404f809e30e454a404f952a013c2918a9a809f3144289850b093e07c4622835708c2013c0c28126809f3114027838b0706043c18c404f809e17d42f980510992053a028c5f50be61324028804b14e20e441c182d9009228445458119051e0f7c5364051951617d42f985350a66013c02483a70752018c053814f153e0e441c181e5029e0b6428581b7051e04440288a39143a0b0c1cb80a50be60f7c05b857f1595185e4ce8151109d1856080817c8c27012c0fd4611831602c2307c02519111836012818b01f60492304c1970476033a0f7c5d303dd1816020813a8c03010c00a45ff80960ec21aac08706a917f6119802703bd17ee011820b03bd16ae0ff85aa8bf319e413f45f1848200dc0f4436b808a0daa2f7c105084917960d682da813705d404d80c68bc703f4142409980fa02622f0c20b0bbf010c0fc4335866a06522eec4b9094909a613482588bb7012c0fe45d9806200ec56e426784ce03aa2e2c0f90b89160e1ec81ad04f109be10e83bb0b06077c1d7826f0aa9175615e80f104fd173e0d980ce8b9b0ab40f045cb8672098c1cc45c98052077a2e3ca0314020e622e2c2bb04f5170e1e48b088b6309bc12c45ab851207822d2c3d10cb1168e0d482d88b4300ec0f5454d81e61124161854c8b3f148c6074599880a0eba2cac20d03f1161614f8282854b086c15281e08b0708741dd85368af704141434571803e00522b3c67709991596077800c8ac70bd411b455f820a0a122acc0ff086a108a06fc0df0151155e10881f887870f6c1e18c308aab101412c4549878e152420c4551841e07e22a7c02d1661153601d813e8a8f0b0c01d81ec8a870124598453d990a04fa294c18b02e90e8601f83a085ff14dc29982ff08fb11f411b451d80362b8a28cc02d0c0d140e303867904f513f617882d689f3103407444e98552078a26dc365036d02660698098898f00f41d044b181f22e92250c3c708e310f41eb83b286ab12441d783b107ae10f41e38549085901c61aa807088bf040414241bd807206f221fc0fb031605ea216c491185d06f61ee83a280a706fc0294107837a041a215c03d08e1044e239811287f30bf462b40d18bd203421f9c2f716510fc62f585a487db17ac2d141c18bce176206ec1c101b9051e0df8146828b06fc0a243d98bd2170a006c68300190efe341867a873f1a0c32243958d7a190a1bcc6bd0c5d0d4e35e8618864b1c2419243438dae1902195c6e90c350c963668528863f1b2c28142e18d8a140a16dc6c10a050b5635f850285831a341bc400d8c120032159c5f90019036e0e080da834f06ec0d341098be20422086c5f1021906be2f681ae80ab120402a4291804e323a12fc2f7191503ae0e480ea81d307240744195838a06520dbc1c3036d06ce0e181b284b317d42ac42458be2173a11bc5f30b5506d60e181b483e717bc2f141a58bde17820bfc5ef0bbd05862f885cc826f17c42e4412d8dea197a095c3790a0617ec34741298d0a0de203dc3790d221a3a004c445091e01ec0038009022b0f1c2a4841a80f71114247807b001631d203dc445091e30f2036c3f30a120fb2027c2db00da013c62f8aa90a4601ec556406d85b617cc02785ef0b260ac40a7843d0bea317c2998535076a07fc0368a6b0a4629bc03dcc451871013e16d804f02560aca028c28f022a0442027c04f0bea17cc2f8851d0a160e541c8838307d214cc29a83b503fe04ac16a813700a212340968255025200e41a981a5073e1a5c35e865b02c20a3c1f885d3083a090403d857314dd0586538843f03d104b6285812b0a3a0fa428c817e80a30e0c1c8812b05aa147428583e9009e14641c581f300a2040c096846505220c640b0412b809e0414289850b07220e0c0f984a5062e04aa0f9c42d009d069601c8acb15760fe40428c3c826f0e0c1c882d5026d05fe232817f15762b2c566838307220b5453684c7014a175405985e5051e0b0411b83d904be09642aa82450db61c54338417f87060e4416a8291030a0a3c05283db0ba62afa0b0c28f07b62afc53382bb024d04b61c1839105aa2a0c54085d3030a0292028c50b009e14641a1842a809f0c940968ab115562abc2e98051009e14f4554406d807e))))) (q (q (q (ReplayFast.packedGroup 6 0xb9447a8955128e14b41a5899900ca0ffc26f807b048a08dc29886170afa261425b8475014901ee0e387c9038a20dc0e1888d0372156c2b7856d1322185c25984730a4101be05989dc80c7014406d80d900c6071c3e481c5106e072439981c3111a02cc0dc83890a2a0e4c160827906ea062423d807b035a04b44c280b711ea015c089899100de091430b852b096e0344102899903960ffc2a080dd1222022411c40b780a2036c06c8063016d036e0e1888d038a0d641a880650696255206cc1c500a220dc0e1888d07121454193832f128e067c30b40b7838e1f240e4873303720b0403d8531130901ee23d847505dd01be2ad856b0c2e12dc1ec406383921ccc12e826111ea14b44cc4051816607240e181b9038a02dc031815106421c9402884f509fe13dc239846d08ea11dc45888b3113e22dc037808f00ca036406d807b04ba0984435852f1169036e0e182e90a6221aa06cc51b071e070c38c8711038215f411b855b0ad6097a047c50d0702162c0d2406f838607141a3834d10fe0d2c03240518386018c0a881c90e4a0c8405b81b9038a0364435805704ba0ba406d806500f222d42f683ff02520d1c43f834b116e0adc174825d00ae070c0e28389072602240478051028e08e431b81cb096a01ba094c2e9030d036e05b82e90392070c0a88725064206e42f3834d030d03660e1806302a2072439280b7016606e40e283890a2a0b84094837105be0bb4172887f116e21ec29688b507fe0d2c03280d90afa163c45984d703821c5c36380db033f15b412240d9838607140a8834b00ca072439283ff0642146c0dc80d90ac6036c45c855b159e0f64386870f033e1b1c2eb85b4869714341c0858d034904a60e181c502520d34183c065057f14341c081f28253018c0a881c903861c9428f83930252098412c88b48253018c0a882e10392070c3928321016e06e41ba83fb05de227c0948531116d097e1ec88b88253018c0a881c3016e072439281b905c20c841ba83fb05de227c29788b502520afc03d87110df20e2428a825f048a156c1f8425f80c60c840a880b30386071406d88b901a20f642b085410ab621ec028825f04ea0c1a177c059028d0b860e185ed0bd622d429688b684b715b42b580a0830f015c12e861f028d018e0e28063109e01d628a838902c1018e0e181c5100e0d2c05b832300c621341768477038a070c059850d07022b2403a81a500ca070c0e2880709be17a40e48721037201e4425826107fe01ec09586f90b7e0fc203cc51f0726096203ac5e9038a072439081b90a3e15f41f686f900f6096c130882b0b62212a031c0b701662b240e281c90e42070c40382e1109614fc2a08063105601cc4f5805900ae210c298882080e7072428f8515038e0bbc03a8531190201ca03ac1c907120e4c0e3807900ea08740c342ef8082288c0cc8a3e85c307140e48721038e14b4295882100f2015c4f540b38a1a0e040f980b2834f07240e1872304c2223a0a1c1c3038a22440a9883a814f070c0e280a68243070c0e281c70e82054c3a940db82a212dc45c40b7838607140e3875f02a21d1a059c515071205840e481c3038a147c03280b705de1ccc05980db04b6098409085b11331036e0e288370a2a0e240b0899d096e0cbc0e1888d09be0d640e387c903921ccc2f381b901b601ec37c81431332069c4cd852b130a0ff423a812a834f14541c48161133a071c3e484770aba0fc20a1c1b900f61b940e485b50e65036e0e1888d09be071c3e481c90e66179c0dc82e905da23d44cd852d13320ffc298810b130a1b8c23a86c6816714541c481610386071403280b705de20dc4ce84b7065e223426f8359038e1f240e487330bce14340dc851f072609644cc826107fe152c4c783e907de02cc2d682e105aa04ac214841501b6050c0d345ad88da11d44c983a5130902de0e181c50b6616bc05b42ef838607142d680a7814e224a16cc2ef05b10c36080830d050909b613680ea8c7b03e40b6463b810a0f7c1e386350d36013463c80be81830f7c12080c08c730ec420183b28c6b00b41ef831a8c631a8c1e3462f862e0a741424629804630ea124c2510492043a313c1010c4b0a14177828684d70d6c0f1826b03c1188e00f8c3a815f145428680af0826127a310c011015507be22481ee8b8f0ed40ff8538874f04041d3415f839207141488a570a4a2a42057c0af039207140af8a1700fa189a0afc0af010202144f681c9038a0a445068525143502be314850d0392070c0e2851f0016001c05783e9019a03241bb823b001e004c05585c714ca27fc519807f02be291a2e3c1c3038a020404389f102ea0e9c31140af8c520e3c0e481c3038a0e241c983810016001c02480c7072e08ec3128081010e02bc4fb85c713e2040c4f78175074e0c0c31040af8392070c0e280af015608840088175148118a628f8515079d189611d81c3038a002c0038ab314ca28cc31289ff00fe291c081815f82ea0e9c181815f14f118960e481c50c49189e4ff8625852229742928ab68c470c0c0e481c504760884054800b000e27bc4fb862182be27e230fc3fb06e9187619783d88c37169c29c46198ace09fa2fac2f303f517ce17b82ef03f5179614e806a8bbf0eec02283ae8b9700e41ee818c8b6b09841ff810a836b04140da85b5050d06d608283650886) (ReplayFast.packedGroup 6 0x55c25644f5808a039a278c5f70a1e0652275c02118750f9e01d83e689d3177c1dd842e89bf0ab41b9c21d00d5056e641815b027d05be01e844702de30ba13bc5790ae60a242ce827b06e6161a129c2b904f609fc0dfc28904ee07840ff8c6683770b4412981fc827306ec0df813889b3179c2f485b689af123c1ed820484e714e4139825889a3109c1f6c677079a09f41f685b8899f196c2f844b3807612cc30344b5889212d2265c4911885131e275817e896f169c1c644b585860e72170c2e10b7512ce224837918da15340ac841a895b112415e84cd0c7a320c33b813f02b61752255c2e718c511ee6198c6288ef0aec631439d891e01941ce841a88eb08340ef447383320592236c03b05721862099c27f02660592228cc8708a1118e247845f810a18d222ec65b03d5115e27581f28733020c01a8199073213321d1c083006a06641d184cc87270e4c2c8442f8b4e015c29c82730aa90e66641813e846308c4274420b8732082a216c08501022bda214c5a70aed10661198228882f03f407d8b90882b08cc0f143ff8b4e16421fec495078902ce2d381e30aee02cc2ba43fb821e092418a822484c70c3c11a8224841714042f0820b0bf607ec0f0826306c617cc08743f98b2a08340f0857f03bd0fc616181ea809f17cc027438d8b2e16441c683b287db16f4144857885d700ec15c82ea87cf0ae428143e587ce0f9408843d988ba0f9c1d9431f863e09fa1eac4910d661a8c216843d07660f5c62142c1806a0b021d1c34302c90e7663686ec8727165c1c6c36708c50e0e15e806486eb0ee422b83b086e303f45b44359810e0f74174863086a30f7426c434f81fe2dba1a6c0ff18150d2e07d8b8885db0bb413f434781f6290a1a0c13f02b609fa197c39d08590c1e0cc8306865313c40d942ef85de166a193c07d0c0d0c8e19d81ea864303fc07e8be6863f05941ca8678860f113409f42ef8ba2154a176c53d0ce50ba601c82c18106003215ac447056a0b02172c30515e505be355816f190a055c09f42e1877e1c120a3c491010e051a16fc5050a220fa216dc447007a0e8a164c36903650b0622384c6857f138c2ee42b7887a13b2130c18b023d097e28884c103e1097605484f90161096e17c824588fe17da11cc3310af508ae0798205888e00f463a41e9841e043a0e3c2cf03ed070620683ce83730f3c0f841af83fa13f40fc41ad86b60d742ed41a7808607ea0d2c453077217fa0d1c50909490676082819c834303cc20b419f81fa06761678282833704141414189810e15920c3c0250245061602283bb0761060e2488087189d05e618b845e82d303fc0734155860a124c0b741538bee180c23f83ac82a304743168124828f05a420c4143805a18ea096c0850b9504ae01d83828137003c04d4129804a0612083c32f020d0486080862e8133006404c4113808e08aa086c0250c21042e270834e81bb00fc0f440db862e185206cc1c707f103460828420816f132c08640b5891a10f421240b38682130c0b040a786fe0e3416940a58482318c2a980918652195a047c4e503e501ee21786b50c6501e604384910c7901d60e481c50e4e024441540738392070c4548735016a24d2037c035063501962e9858880c70a842f14059843a077a028c1c3038a05e40288a4080af169c29940538b4e14d2028c1c500a2014c0ad81c302aa01e440480b30712147c28a8057048a2034564853f079e200202bc057038a0144029815b0392070c0aa871b00f220241ff82610bda071c39d80b30372156c03a880d09560c8c1ec870f0d8e11cc236847710062014405856f011e1fec03282e50591015e02881c5038614341c084d103e60192029c1c90386147c1c980530e46015c1ff8259111d015e028812100b2050c23b82ed00de070c0e280530ffa12b40e4872303720afc03284d1063e060c03982ef00c6221402b852f10bd01ce028812100b2050c23b81b90386071402987fd095a01bc15f806509a21b1c37186f705da0724391888f07e2148c0d740638306051a02cc06f0386014c02881c500c601cc02c84cf09a2222c047806480e7070c02981c500a20484236847511162214047806500e614ac0d381c3111e018c0e487230a1a147c298885f00ae03740c486e30216152c44483a507d101ce0e181c90e4607143fe851f0a2a022404883d5110d018e0e181c90e460ffc1fe888f0a56221202cc0510386071402987fd095a0724391812103721b1c16d831f0e1e326c0c18059111e14b4295885f110a0ba4177405980a2070c0e280530ffa12b409080b30712147c28a80590ab6091405380d10a7e221c24481a280b3070c0e287fd071214540e3861d1126096c12240538a2a0e240b081c9038a01440a9871f00f220e41ff826103860afc03285e700a6134c09080b30372029c2558ac90a8214fc413883500b2050c176847702561b1c2e086f707e101660e481c50e3e01cc4f5805900ae20cc298881880a707140e18359060d0146028851f0726014c12c899880a7071c02887c900c6266c03781c5106e072439981c3111a06e41c4851500a6058430b405384c211dc176832f00a606840ce82c108f60512029c32f096e0ffc130847705da04ac0cd805280c701bc02881c70f92071441b81c90e66070c44680b30a360e3c0dc83890a2a036403182e905be)) (q (ReplayFast.packedGroup 6 0x154e5a68525166915365e985418a4a2e82297cbe90a4a2e9228fc2bd17b1146e131815c8a3314945a64515802600445e781c5176114360098011038913fe1e48081091e313a201c4030a6d11462468c3e85ab114416a44fb8a4e307213bc2bd01e209da279c45b07590e1624e80b8866b1384232850f0949096e12d8420852f00843024187852e0a6c057417185420a141c2843700d202840c38171097e0cd2169c24105a50b8617085d4812b03cc04a44d7855a3162251c04b03f1125e01980190c0d122e0c580a885930aec0f540c981920b24065448980361462243c365015d0d861b0828288af003c27184e7019d107607984d686c305842bd43238b2e164c1b0845682c305840fe85f306450a3e0c5828e82e310740b880a088f3130405c442f887a0612215c2a10505101e14e828502220a0a1fdc48d055d06ee02381ba86d30c8c1b4817487f303f402842f180963152091c2ad086e15dc1808122858f021417841fb858e010c0cf82cf03f60a1c19181fc87d7004400783e588b60e9e2128421076618e427184b90b0602e21c9c487046d07d62d38393074a10ba027c1f5009d0e4601485cc866705dc199817a871f00940c5843f18820ccc0bb40c5801e03121c3c49b0ab1096e12d811e818b062c06240d5876618e406a4385886e10821c0c42b089a1a541e88382840703cc101436d85fa087a037c3df010a01ba028c0510b090d7621b844a86030c0424585f680cf019c301432386620d74057404f86c6013a18cc4070a4109561c3837b04aa089217bc3bf07a90b0607782c085cf13b431c84e301710b4e01b85470332125a0f9c4f306da07ca15fc317050d09ae1178247044905361ef814d078d09262928b988443108415f8424840b0e1417b811c83e314945be405180a207c2027c051009d075e02884788393014427f41c580a20fe20e1c05107f5057e02883e482330144124411180a209aa06ac05101a9043e02881188173014408840af80a2043a04bc54d0c12151a046c3db0611022e07d836a80eb10dc2a940518a2a147c028848902be27ea02cc02300b101ce24a83a280a3022c03983a702be27ec0468a4100fe28b40778aa10a1a07240e185151512129424a805107220e2c530803b001a0f4c351863f078e0f140b183d7012e03341108074812b11240b6408d803a0b9a045c30300e6143428a805103860714045810502ea1292045c0510a1a070c0e28515094604040ba4073863228b41c781c9038a0e0453a80f1151201cc1698a61057202bc05c830308da005c05589fb011a1cac045882e811b07240e28095011a1c7205cc50d0386071428a805103ae05d2057c1c3038a02bc0408177017227ea039caa115120c6453a8a2d01e214340e481c30a3e0e2c50a807304760fbc54b83df06462a141f58103151a123c10243eb8392070c1c58a15152e08ec51684fb091a050c28d89e4864707240e1838b142a0f7c04281c500960ecc21e8115151a040c22d84fb02ea2a742468303064501ce54481c903860e2c50a808515420c6453a8a2d01e214341c78515070201cc02585db05620b5c1f5852f093e2a34028848f060612842fc43eb945a00d4042810308b613ec00a83b3091a005c1c4c3d7063501ce51681c903860e2c50a803515120214550831914ea03c428681c50a3e0fac54283dd00e62a3408184fb091a0f1c351800d002e02ac300854113f501ce28685150826123c24f8072863314341c4851507020c6425280508aa70a842bc4391948228541d18a2c85cf0e4452b40dd807e0b9c06e454b87be132a2a0c01913c913ee0e181c502ed02fe27d80be8a7f01fc1e6453d8ace09f20fbc20d03ed02e60e481c50c4101ce0e481c3017201ca297c50d0386071428a849f02ed0e8e07783a287cf03c41f344a198da1a8400980ed06bf128420d4207820a0d7c1034239891a01a20cec2cf04720672296c4e50bdd07ee167816183f609940fe4137826e13bc1798160890b11fc24284208a570834035452184e203aa261cb43168a0f6c5a041d583aa15e223cc4790986044228dc0210c01140619f822488bb08cc1124215845a08540ef429f806e0c9c22e41f1853e07c2193c037064d0a06140810509ba046c0bd42f38866108a122c2f304890f3607b8606864706042e983cc858f0b1c14a8282832b078c0ef828903fe0c8a08ec11d024613140ca44ff897213940884473810603bc23944f989f213f627e84910926302227ecc13092a2ffa27ccb9d172e123c5ca44f789ee2e145c0848f16fd13de595849509262f0226ec105084509a62028268879b16ec1e686d4803f007c300415b848e056a16cc57b05b2157a0a6c69b029a0602259c10102ea081e1b2828682b7081c0ad4329818e0ca4065415b845a056a1ecc317044907c61358284818b02ac20380c503e10e5e1db85990a650d4603e84aa85db08742f2407189ba01c2157c08506a1030604280c08137004404d420b8086082a094c0ff0251041e2f48106846300a411841e980920f620ecc2f9055d05be20785b082bb044c0238397037608440f4415b83ba07640ef4159807a111c07c82b902b605bc0ae815905d9056e15c803d088e03e4266863d02b611b2256c18907a9069e10981a682af112407c803b096612b433c85d502ae057464286ab185d055e07c803b0a9a) (q (ReplayFast.packedGroup 6 0x8cc2e18099161106965ed8b3f034a2e221bec037090509c607984b484cb0994138436981fa101a17ec37d06d1081617e8204860f03bc18341d78a0a075a130c0fb04c1067e07e819e872f03d4228438981ee165a1b7c0fb0a510d8607e842a84b703fc12d418f831e2f6a186c0ff06d5063e039830d02a6063c5b28305092a021c024800707ae177c1d982e708660fb4266802f15c5001e0438c4306361a7c1a18677000d0c360248103031e0bce17983a705cf114c1d742c5810e125418d40c588b6061428f8103084a123424e80c505c20e24279418f898a2e82062c3b70772107a039c2c500e603140a98bdb092a0c32062c103031e116c212818507ca1084246849d0a3e10c420f83b709e60f5c20080c505c210b418d42e1979203c45b2418f967e2e845e4808517b22d945ea82bd006a03c4281806f051a12340348bd680e7063c0a982e706c201cc5998b2d167a2cec59c8305092a0b82039c2e7041e01cc5de42e78a32083c173436181fe15fa173c0730423149460d4073892a084418280f500e62b7422f8b7284232fac2eb8b68834b0c14039418f8206063c59a857f174a2edc5de83611775063e28c81030afe06941738459031e0edc1b7850b04220f5c034848d010a16f42df803501e20c6a1b7c04b072d0d8604282e716be10f401a80f106de0e0a162c2c506c22e821ccc31702f20afc08d84db02e90d8616282fe861b2f545b285d7167d0bfe2928bd2858b0414025858706c210f415882ff058a054c5af839916690bfe16281530a32161c21e810500960d8415883990b7d0b16082804b06c2161c22c857f058a041402583610b0e110c22c81a5076e02e424d80da858b142c1f78405058a0bfa0ebc4bd03ae1372162c2cb058a14dc2c5829b0619063e08180b90936063a108c2370ac60844309454f8a9e2b72179c10305e5063e0c78332898b149c5eb441f8172040c24d841f098a0cca179c49b05e506e628481b8801b021c07b800c80a7186c0b78052875f11641d7440f83fe103a2f4c12b039a0f9a141caef0a462baa139c28304e5179e2928c148bcb01fc58843c1810a01f458841e798ce072432d83c103cd003600686a309950fee03483fb06b9178e0738afa8bc3149c5ba4593856630cc15d85930591175e077806e85a70f7c169422384460fc21ddc36b15c90d5602283bb06a9175611780ae86b303dc24883588b9f149458a45cd8a4e305a2e5c3c90305171e2928c0086a30ae41a845c18a4a302a2dfc52516e116f62928be88b6f03f427545b58a4a30622d9c01b0b5b149457545a9806200dc56c45a58a4e2bba2cec527163116662938b508af700742928b1e812b00ec04a4489810612222bac52517e9133e2938bf88913080424484ce829b09040a6455181022c0219bc10500ea01a42ba833709dd06061208180862301a4188835c85f7020457f4283846e158c17d828288a303e40788b5c862310f422842b788921322143c02f012909a6247831a848f011c125855082db0c6c15b816c841f084c23083bb0bbe09a429b41c781e6123c037419d820a0b3c0ce857b050e0c442d480af048e083c0e343af81720edc1d7432388b6166400984b6850f0c8c143459988b6023c220459781f203cc5ac4595804a3102004c3db00110dbe1b782b28b27073428142438486195a1d7c049075e0ec22c8c0370ad510a6144842903410ade1eb82b68b1f0aec28186070512196c0f081ff059110a62138428822300a414e81108b1b00fc61b8c330742171c0f5458983fe0e42255c03709550ebe2c483ae8223066c088855e84330a8c10c447188e205b223cc40108f1162e33680ae8b13114c0af456d8ada2f3a0e4c03f18fa319a06ac5910392035213ec30504f9161e08282e681ab10942c8801301a911f625d84c1083d0b862e982e084cf0bec23e40c9819203ac133837f0b9d16165f885d317d50b9e21082e708490d6e31c835b076115fe220845b05ce10822bec447055d04960928b7083e3306c2928bbc82a707c45cc41258a4a2d7a08fc12502a6047a2bcc2c30a8e16942c445778a4614945dc436386c6007400c8ae086c72c0c00d8ad282a70be40a9435b877202e2049c36306b60dfc1bd80928aeb0a84142456d97b6123c5e84247848e0c2c05744078052101a173c04b05cd15ae04286068acf03cc08a456585320c322b0c3dd00110fee21e83fa8abb111c09f416182c20a0a12ac23504a909c61bf82708ab303141e5427184e20ca228fc51f096700ec259451f8a3e2cbc0188ad48a3f00dc01a851e8a670bf42fa451f805a2b6a259c035005e2b5a240c01b15b90bbe15882ee86cf0ae428f427384e614ca12dc25b0249023e2d383ff0b2e0d9c047419f8096067c167816182c20a1a0e4c48103910b9e25c858305cd103e2d380530a72103c1de438f81f60e3a1b4c37f06d102fe01b80be860f00f418342eb81e20baa1a8c03706a10b4e04182d2829b02140a641ef81e607ba1ccc0ef07310ad607982b4830703dc0c1414781ee051a1fec08707f90b9e02582e686270c4c25940c1806e030213dc0f904f50a3e07d828e87e300ec1f8417181fe05c2245c02509150d0607e81fa8417008c10542bf82020afa10ac0230429094e07a8340826703c41294007800e04ca18fc0f5063d11b6078846c867b169c2b9833d0851) (ReplayFast.packedGroup 6 0x3060438550817b02040d840a3823e003c02480c5014606b41b38b6d017a2de40a980f5060a030463740a3835a003c051817116c9028e0d6800f00920d9c05e815301ea05a405140c18cea1bfc33c86a107fa125406085b90a8a2dea051c1ad001e01240518093031e2d9a049c24f03b6155c04982d6835b003c02480c5035906c62ce81a4835b078c007835d086e01a421e82e7097a09da013c0270829028e00b80a2834b2c0c0408bb082e30124127811303b6082c2ab82d7035a0d9422e80cf0632031a091c0ff0245031607f8c548183174c1f940bd8206003c02482f2809b14cc2fb400f801e2d24060804d022205c402680c504de003c01b8ae717ca03c415c819503ba02f20bfcc010a4630120b8c04d018a003c5e74161898e14b40bf413f877e09fa085c30508d903a61c985348183003c5b640bd81e2300c5888351179d01360078bb1001e171a011cb11003a2ec2007c0bd00460414007804d06d60d8a026c04d017b0444011404d809a03a40118105001e042c0a680bd08820b842468153027e006c05280c115d904fe5af80c1176d02f6007802301d2013408580bd034a054a05ec14d066e02f400d85e115e20b4c57640bd96be2edc1698bba809b03a40118105001e005c00280010096161c0b08369027610f415882450216054c0528171033204fc315844f009a1694570404d8006000400d804d176e0f7c05e41298a462f4a074c023008a04142b840c18332030206ac0ff07c9029e5d0801d161102962408b5e8047029422d8185014a116c00782ef0046090c07f844b02520b84220822108621294279850901aa14c42fe402385de029422d800f002e03fc225857f088210d4218823d04421774279850909ca03542cd8531014e0784074811b0362029422d80ff0882112c11e85dd09ca166c158800f00060b1c15982bd00460c3211ec0a505c2003c11e82ef801e042c007832105de0d8c052845b000603fc094835d08820b840a984a509ca166c158802306cd0c865de801b15e50b8607f845b089610c4220800f002e062c24e841f05c21564055841109e50b8622d80ff05c10c3656f801915fd0bc6571801916110bbe5d2801b15c9053628e8ba0814b0294598814d04de053405280ff024604c2121caf900322b620a6c0a5001e090c59f8b3516a605345a34243841e0294007810b95b2006c59a40a582162da4052826f02160294007824305de2ddc002800105760652177c10b014a03145b242c795f6006456e410b814a09bc08580a508260c84091837c857b2b9400c8b0c82170294137810a85672bcc00c8b1c8217042c052800f04860ae400280010329090e052800f047b03fc091823c83bb03fc09181dc847f2bc400c8b1a847b0a0c0eec019025f2c642918b148217029408580c517b5042e052826f014a042c578800f00322f6458d80ff0096039a085c00f00060af4011810b018a2b8a085c00f0032077407f810b05e22e22085c23301fe042c09741dd818a2c22052c00f014a2d7c20981dc844f001400082bb039e074c19d82c883bb007400d8add069e01142f140a5801e0774052822717522eb45d583df0482090c2a34227814a089a0a6c2b9000a073c0e9833b07e102960a68bbd029a2eec0a682b9176e0f7c2e980a483bb003c0ee8ba5044f104c00d83210775077600781dd044e2ef400b80030276054c0cc8305092a008c64a82bd07be2f1a113c04b1741077600d801d03ba089c58e8af301fe15c2113c017000604ec0a98199060a12540118c95057a0f7c60f41dd8096011428e414d8826006c0a6852515d60d3427a414d861a0d8a011c199060a125418f400f80462cc40a68111001d04be170810c801f008c00780f1168d003e0118b47001e008c0a6812f01020ae401d8af9032b009c1198194825f04bc0118131969a148c5a8412f801e05340978023168d04be2c4812a8047008c088814c8047008c191812e8047008c5b48023001e2dcc5bb82c716f104be011809996ea148c5b840238132003c011813101da1104246812f17d504c622d8085006e15ac36c8beb07be090417784aa8133008c007814d07d6021409581ff03c20a241f34023801e04c4042800f006e05340e580f1057211b41f383d3056612ac144831d0656321409c838f0ab604ac17581ff05c608f411f81e103ba008c013822715322bb458b827901320f24192438f801e03c404282b9095630742918c1486fb2fb42918be880d70a8c0354239820a12741cc414d83c60cdc0a6411f8b6a2eea085c459004a04ec1c7818b008a0eac085811e829b053419181e2829b053411c85bd166508e6007814d026302145f78b6917d6161416183df048215e4255813106f905362a981e3029a003c0428b5f057203c42558bb6829b0214007814d16ee307c12082ea829b021401b859301e22dcc5bc823902990b1e1ef8241048611da097c2c701821a6c097847a86cf17845af435b8a1e141c229835a85c311f41e7840908020eb20f1c5770b9a2ed20d2c317034a0b64103836e834b0484039c317057e024c16c400f80e6044403980c505c2003a091c0290245003e0398111179201cc00780c5809600a40e2400f96ca069413a800f167e0214062400f97a6003c0428b3e801f01cc13784b3167e040c62a826f001e0f4c1958ae306ce140c14481e3044e)))) (q (q (ReplayFast.packedGroup 6 0xcf409b40398a4a00e407c8c0a8073170401680390b8e02141ee831b091e0842058c3e1040502861ee8308809b0ba434c8083037a08f4613402d809a2ebc0268ba5005a012c1e5804d166a013400784f702a60324050804b17622d7c1ea839f028900b6107800f009a00b407c8226805b0284026804b01620324247836315c200b459a40b1809a2ec2050c04d1779027e012826103b21832039c43704b501362ba85bd0a32035402580c901f20134576801b184201cc601404d819203e406a804d0036084423185c680f711241c1404d81f2012c5738af300ba02141ef848f06ea152408a80d7009a109c21e816d096e005c1b18aef04c20a3403d81528127007457d4047808e00cc0f18437024d011e01980ff008e039c02380928137006c57340338066032401980b70b8200ce01980fd021e076c1588047049e155c0898033002203b406a810302a613e409a8211027e07a40dd815d018a06cc04d80af06ee08d40c8822501620cc404f80a0827f16f40eb83051806301c0f78b6c826b2ec45d28bbd07aa0c1409f410f821e04d40aac575175d04d600081350bce000420e85be826b171c000410f806630246108bfd07b6043c27e822b16f1043e07d8b9c820703ec019c0330145026e127804706520c64290810f06ed00ce0c4809b020600cc2ca80d502a604d40b485bd03b60ac40898493060a055418f843d032e13b418c838a826b084408140338206026c023803309d6039c0a98169026a16f20b4c0870bc904d60ed82b101ee0c1413f867908d6005c09a4033813611ac0a984eb002e30245fe8c2100662bca09ac49301ee0e5463683cd02ca119c09a8afb16d6125c56e4103808e040c2ca80d508d6005c5d281871779040e0f98bae81d70d8c5d88b5f15c22eec5de81a5091e0a1a004cb6d16e600245bb409b8206026a05bc1f3177d026e0758c41016e026a0aec5f7060211fc1c640b783d20dac2ca824f02d2011c05b815d06ea127c0b9816b009a12e411283390141061e07c8bb116be2b840d2818681d713ac23580eb008e0f2c127818c839303cc2ae41af8356127a046c2df0119063602381fd035e0d940b4c047019e031c18c81f8824f06ec0238247024e0cf4057409b808e093c2ab85db02d20b5c18a809a8313040c127804703b6044c2ab82cb04ca02bc185828506720892075c113049e011c0ae8247042602dc131845701d6127a019c03304e503a6074853681d7144416f80eb0195060618b8101050a0afc31382cd0301061e247802f0441060614d8187023208bc1ec410f8a1206ca04dc24f04c6011c04d826b0352155c057409f8b0611e2046c4e3093d01ce247802c800f0c5c15f817905020dbc24e84da80032edc00081f31762001c0c082d31669001e5d88bbd000e054c04686a316be00f40c4400780e6078c00382bf059a0c5c313810f02f101ce00381f302060c5c313810507360b64039837b06fe081c12883130c46087c0e180db013e127406683e90aaa100a087c29b02320f6408780528207093c15f817907b20b2c0878112800f001c5db408f889a0e0a003c007000307cc5d8800300020a2a003cbb107b62e945de808f02a603d424a8305000e2d7a047cbb103e6040c0478b35007202141228270811f0634122808e831b00f45af408f83e6040c5d8824b174a0f6c0c681a50c462d7c13e8ba10572078c081839b011e10f422a840f039109f6127851a831b09f40c6424b97620f6c12542d3810a0a2e18881e284e30f6c138827d816a0c6a0f9c1f3176d09be043826e83e72d7c5d98bb1083a2ef205bc24f02ba0c3c280817a811f0ffc04785a703e605dc05b834484ef143c283849e84e70f6c0064271847a06341ed8b3684df124461f4145860a11ca048c47701220512125cb5f174a2ef41c08bba848b2d7c0788ba4848710dc0f1423d80720f840c64227974e03c45b0420b892215f20eec48b01860dba0c0c039007a2cb2032c44500c9057e2688498828b0f840c040d795b200d42a7407b85ee01d202ec05d0092082c06480f904ea0354113807b15e22d4c5bb8201010a04aa03dc049005603e413a80d5047a0804164865b18da16442a182b716a9017610580c901f209d406a822700ba2bc46128031091e0884043808103ba054a02ec27501aa032407c820b044e090c10080310a4e0b2432d865906a631b42c886070cee021c04085c502a60a2c122824b01ae1324234843d08920ec41d983b50772057c02e84a700f60512125c3cb163909161e58af88487082c064827501aa2bcc576827115b908f607c85a915b202140b142278002000c00d816315e100b6042802d044311c418d420b85fe075e06480f903ae006c292820b0a4a16d460a8c1b169a076c158839d08922dc2105c085005a05b42478c1a83bb0f2c58d41d784ea03542d64163844e164a083c5b9020e058a06ac08b01aa09bc0a941ad891e05b206ac0d5035a2f920d8c037053e16ac28141ad836206b406a8c0916da0ae42178154836303541078bce835b03540078bfe81ab0d5413780c9801e028e2e08bb280eb03d413e400f801e012406a80a3001e012408283a705ce14440eb845906b6039c03a83870b6e03241d28272831f021c17d41718b8e2ec2062c0490496099425140a3801e0314051852e82d3012404940a38146003c062c0490189) (ReplayFast.packedGroup 6 0x30c070838502ed023601b815280ff00dc0f1406b860a124c07c8c6902bd018609d80610151016618b82bf0c4e121a02bc317020205ea029c21d00a6016201bc0370222015c01b800f008204b202bc057006e01041be405780ae00dc0358057006e03fc0148c3b008204c41e08037008203fc007802902fe02640b480b118fe1a840de80b5078d01ae11980ff0ae200a409b85fd004e01840668291015a064c08d83cf0346108a02bc03702460df401b80ff001e00a400a802b0246026407882b9032a04bc141817f025a0204078801901a20f9c0ae846c808310dc114839100d205140ea833f09dd00de03582ed00d600dc1198058806f01ac01b811d00822dbc5f38b97181600ec048404180d600dc11882190232035408e8041042a01fc5f88b8f16d22f8c249822b056a043c1eb83b50d56032c6428c3301c6025c1be825900ae2fba03fc06b006e04741c484f909be01fc15c817f025e0dcc0c7828904f619e43508c6d078a106c1e4844717e901fe26f8098806f01fc5a58be700d600dc045808d17e500de6058b4b006e2e5c5b7809198260c1407a81270b12167a046cc13181600a460680910b3e304415680b280ff01ac06a84df02fe04c404c8161091e15f4096406b821601ac20c80c1011a17641be839700fd030603584190b5204cc20c837d01f201fe20c819505720262035c02901de030403f80eb00d501fe5898ae90032304c5f38b9700fe2dba060c02901de04ac0758c4101da176409080ed0bb204fc27c802902120ae40f081ff03d6196c636841b089205440b381350182301a0a8c17f031e1282095c06b09f21764095838902432b945f88121161904ae2ec802901f204fc15c810903c207fc09381eb0cb631b420d84470255042607c85d9027e0ae414482ad04f605fc0978679031e1a8408483c500320f24575406b80d603ba09fcb7116da2de456e80a115f504ae5c9830517f901ae07d806a82432f940508be882130a2415683e7013103be01480ef17ce2d2c5748b1300fa2dbc078810881df03bc1be8b0d057a2d1c5b4839102ce03cc0ff8bef05860a7a077c0290b5203e4077839102ce07fc09f80c502420acc1638113047d04861c881ff005204ac0a88b7681df00a4098809902fe04bc0908085057203bc32d8c6315d905a61ee83df17ed0486098812f064e0064141410b81fa037a03fc07f0215047607d862881bf00a414e8027024208c406f811c82a303e42c741278572317208ec1510239037e01482a3040a0782046c2330052062c06f82310a26070a035c23100d60232066c31503160bf422e408d8232049c06d80af03860c540d4817d02ea023425f80cd093e14241364167855a00a405941619846148c60d41138446044a0a8c4f102a1057632d81be828b03fc21b84d6818b0f04062413f827e050e1e08b48827f2d245888ae7180e006415d81b0826f08c410a8219015d04d611f860701ea03e45cf41338b3e302a096cbf90a462fd2093c22d042e1722084c2b901df00640d840eb8092059a06dc5fd0466085c0e140d18102125a058c65b0cf204ca052c315015d028600c84fe8137179c5db405d83960172041c02504c1011e023800880d7086c035403380660022037c00b03cd001659a800500862eca036c505037100160048ba100022ebc5d881e300da03540378005176e2ef4120848f16be050c570406f810a00dc5db824107be01bc258826880df02145d682eb16c501b65d8806306c20c5c1588153176e013663183e30a95012e18782548087003c016c001175d0026004802d1766010c004800f175d010e0048000805b00240168043082607cc0cf8bae8087104c0048001175e083c0048001175e00245d98009009600b407e80e701d5002628c85bf001200b40ce8083005a002404d804d008610f406882390bdd010e0218c06809b0024007806d0136020c01681b502a606640828161009a10f406885ef091a01bc00e801b184a02941ee8c95115e0c0c2d7855f021222b2037c161033203bc16083a30d460c0c2af810900de028461383e1115e16bc456406f985201bc615404d8332003c026801d0036309405283dd092a229c19a88a8814b2bd400f8b24809b03bc026409b81060024007802d089a171c1ee81bd00da1a5464181610136010e15f8043055d026e226800f005a06d40a98199060e22bc45382b10b020cd40cd88ab09ba15bc13340838012013e292800f17e9010e24685ef0886036a01cc2a102f100262e080390012008e5a48b4f166210745aa4009805a002401c82750046010c027837103f60292027c3dd000609d4223820b0ace105c0fd832080870d0404d4023805a0b3c15f815301060d6460180b116d900260938039073600b403680090006111c01183dd0ace013c19040238136008c021860e824f00e40938b7716f215845b6412781e6111c09685c6801300245bc411581ee03cc5ad40398aea012c01c802d041e183c1b1411381e60ada01cc0390a31035e27381b6807315d42e085bf006a03cc10885c7010a06b2016c02d0002146401c80d7005a044c1ee839b00da013a089c39b00da300c1f0804f83a607440e78213034e230c230804f11a5043e22384668207021c3508c6d079a0cbc26540d78b6600e62de80390a3103160408af88073078c016803907f6171a05bc5a70ae6)) (q (ReplayFast.packedGroup 6 0xdc0f1800f066e16f401d400f801e002401d802b006e17a4043808102a600ec00385ce801f005c01e8033007600ac0048037001e14641fd81e2801f00ec007857b099e001c21b8059003d00f62d9803b801200dc021402f801200dc08f402b8b8e002401b8bb08053002401b800f009e2eba013c07f0011007e225833500a1004e5a68c0b1836118c60a4009802600242958009055a0a8c009802902b60aa4057824d08ea07dc168801e80130024009401f803e0834074816f015a16c200fc02f05ea05bc1d440138a9a004c00f84191611004e013805f003e004c5e78089005600ec5ea8bd30b860f0c222805317b100ee01d801280570224178802700be004c5e78bd507b6080c5b2402780522f3c0408085167e007c01582a51612016c013402b97b6004c0158041007700f45b2402b8026017c030800300d6007c034803b179e123c1cd802b078e019c34f406980d201ae0a9814d014e017c0098bcf006a2cfc1058b6480d3007c20c82f08083017c0098bcf0082021c5c6841d16ad010602f80610082025c00f84cd00cf2f240358b8880c3007c2a6802907f1017e0208bd08027004c5e64041801e02c4094804080b70aac06d404180822f5a008c0111881016600880b680af00442ca4055802213aa028c0110845011e008836a8077004431440358022188a019c011187500560088014805f082402a402b816a130a010c0110c49004e5b28011179e004c01084f517b600bc0158595167d00be00880df029900ae0078bd1038e2f52010c01116122f3c015802f15c6008461d8117006a2e24028800f095a2f42017cbcf0102003c5e880f3005e00642b6822080572f3c584800f17a203cc015804517b62b8c0508bd280272f3c0078bd101aa2b8c0178013171200cc02c8bd28067153420c801e8027001c571802f001e2f440798bd3161202845ed4011808e004417f80110a2a011c019801300be111c01e801117aa09bc1a540138022011c01980fd179a2f6c5e980570695004601d860b002200dc019801300b62ebc07d8b7d07aa2ec202dc0fb04220184076803b00be0ae432c867704fe0c14124403b81f600ec00880370066004c076805b175e2df45d88491010e035a02dc06100be0ae42d0803701fa080402d806701aa0b940a9406780c2017c15c803b01da00cc293805b0b420804636801304fe073c33a83bf0dfe09240ab83d5181200cc2338493087a16ec0c285d115de0ffc578405b802215d201dc03300c2017c15c80ed0cf209fc13d831d007600dc0f685a104ae0d2417181cd14b2295413c88a30526156c0f1401180c2017c15c80370066019c6168c67002219e413d81cd000100460ff823b00be00cc2238061057200ec009801101da31fc1bc83a105b6072409e83b507ae065c05d814100b6033c03b8ad880cf017c019844700c20ae401d80ed0cb6196463f837918da19dc1d082db027207240d0841b04f6094c23783f709a612a42b4834705b9018607e852f008e00dc07e8bc8806703fc2e0806100662f42030c0371765017e0098011024a00dc0e28b64808f03f40098011038a011a019c50d0065016658482f10b9501460288bd280af2f3c2928ba101aa148c5eb841915c603dc58480a1005e2d92028c01701c601442a0405585ea14d2025c0f101f22dba00fc12917ad001e02a8083000e130421c80690219001e02580550106001c0488315061e0a3c119822f00c202ba003c01f00aa020c003818b004a03ec12f806d00bd012e0868057079d007e02a828f0106001c0c580fb0c4615c400f804b00b20c54033809f08760a9c05940678a0a12e41994055800e03ec03980550c4615c407081490096019c02c4055800e062c01280fb00aa01b4199849f04ee097c0a74091800e10fc1b784b9035d015607d8595015201cc052822f06da001c0c5802500aa09dc0a784b9093e1424060405581f602a403980a5045e0db411a8301031610fc0bb8315035602bc17c814b0c1a165401280c30156024402a80b9081614ea061c0c301cd0306180800704ee0ef429c40a58316009407d810d00ae0292054c18b004a03ec119810d00ae0384052c3cf0123143c260814e80e7001c0c5802501f600cc235815b0466038412e4061854e078a003c025031603ec09d8007086a10c40308091015210dc034c23303c50186003824300d2062c012823300c2077a034c007086210d4012818b00da02e402b82330486001a033c22f0149015e245840d0219001e012813b000e015c03980c101060d7403480fb090a036430682f900ce1384007861b08c9015e0c58233052204341c381c0800f001c02b40b185fe02c204fc50f0a0e017e24f833280b3062c01280fb087e0dbc273849f0a1e12e425d80830156017c0a7405783160c5c02b836f09ce127c25c84bb0c1a043414c822f00b1001e0c583130796033400340738c1a020c17c83cb00e6027c639833103b9038e2918bd681c303ec245805f0ae1030604f80fb031618341bd83310181035e3508c6d06bd03362b28179062e0a542ea81dc818305ec06b8174816b02d45ee83df17bd02d61f083dd17c102ce05780e5045e122a058c001174500d601a803b167d02b628b8237075102661ed82c4801300cc0238009020a062204bc09701ea03e45c54097970e03dc5e540738316009414b80728123) (q (ReplayFast.packedGroup 5 0x10c0038009002600a401f801b01f200545bc809316da2bec27f8b708027003c00c801b01f2002400a803709d2054c00f85d90a4a171c2df8aeb0572080400983570022020401285ce8037006c00ac009006e2df40078009006e2ecc0058ba501f2001400380510052011c024801515c200c45d881a50442123c5de4019801200dc00c8b7d000e00b40078009006e2ecc5dd8bb1177a123c0d28015012a2d7a00cc0190037002c2de4019805e00640218055001e0024003801b005200fc010820115d22b4c57380f90102058a010c007003600a40078009007e0b2432d804b02c600845768c0301a22c5a010c009007e0b2432c83d105760084222806500de3022010c00f1826023c5b7401b80ba011c0048037019230245738c0300620804164865907a201ec5b64019805e006401480470492001c00780090b52008400481630a4a2d3403e85ce8033006c0178043001200fc00380190286058a010c0f90b81006e004802f00ba010c0148007007e03140b1801981f20162005c00f001200dc0518009006e05c402780190016015c0238011002e01240048037091e006c0a9818f01ee0884018803c8037002c247801900ae011c00880170092002401b801b0bb20d9c07980bd0441006e0248011001200dc0f2831702f20afc010829b02320f6404e80cb018e07d42d1400b801200dc00285c70016002401b80050a4a2bac00c808b0032002401b835502a5005600b801f008a0052005c009006e00e40a9800b001200dc2e3800480170c5c0048037000a0804293801b0016001c0318b190b3213ec069824107be02fa00dc00f001200dc0028525003500e607b8039001200dc0028b490912300a01cc00f001200dc002852501ee006e00d80128047082c5bc4019808200640148023001e01040138009005200e402184f900a60d841588b6d009a2dca029c22b0afa0f846014041801e006400480370b82001200cc0410052014c004803703c6002401b8001001e170400482010032002401f806306c20c5c158804318ce14fc32d4059801e1702029c0410052002401b805300360002029c00f001200dc0518041001200a401b8053009e000400482010b6a171c08985be80a7002401f8037009e01442e781e30b8e0604021809b022a0262028c009006e0002027c009006e07c2020c0550081010e04680088083002401b803d8b5a2b8201dc047005300a40044033810e03dc018801b001a051c196818302c611b41fa846909aa12bc16a402b806e028a014c03702a9007e0038362801f007c0078b75001200a401f802b006e2dcc18880870102054c0038afa803f149c01d400f8012) (ReplayFast.packedGroup 3 0x2401b8007002a000c0028bb1010e2ef418280010052004400b846d16bd000e0078007001213f42928013002a002c6008211151e2a4c1828003006600a406a8aea8007005400383050026124c004800302b200fc07b8087028e01e40c1800d0206133429e8469095e1c0c1a181cd09b2059403880dc8007002401b801900060c8200cc03b003a004c0038003163a00d45aa80231811000e00a8007002603dc182852709260074001852503a601d433c8675072a1bfc08340158016002401b852e8027003c0158008800f001c02c8014800f009c00d80090032004c01485a7000e0ae4223858d0ce61aac214827a800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21023 : (runProg 6 (evenMask 217) (s21023,get4 s21023 0) p21023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h69 h74 h75 h85 h98 h116 h117 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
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
  have u52 := (R u116 Z2628 116)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have good : Claims4 f s21023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5064,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,Z6074,Z992,Z992⟩,⟨(R u112 Z2058 112),(R (R (R (R Z7743 u34 34) u98 98) u101 101) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3323⟩,⟨⟨(R u1 Z201 1),Z5255,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1281,Z6528,Z1281,Z1281⟩,(R u112 Z2279 112),Z3589⟩,⟨⟨(R u65 Z449 65),Z5394,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1458 96),Z6944,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2467 48),Z3870⟩,⟨⟨(R Z692 u10 10),Z5710,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1646 96),Z7404,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z3006,Z4949⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5083,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 Z1070 85),Z6164,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R (R (R Z7765 u34 34) u98 98) u119 119) u125 125),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3393⟩,⟨⟨Z288,Z5274,Z288,Z288⟩,⟨(R u74 Z1343 74),(R (R (R Z6566 u34 34) u98 98) u125 125),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R Z2343 u101 101),Z3668⟩,⟨⟨(R u74 Z508 74),Z5524,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u32 Z1522 32),(R Z7009 u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2487 112),Z4763⟩,⟨⟨Z740,Z5749,Z740,Z740⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z7491 u34 34) u98 98),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z3075,Z4976⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5151,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R (R Z6310 u34 34) u98 98),Z1167,Z1167⟩,Z2198,Z3446⟩,⟨⟨Z326,Z5317,Z326,Z326⟩,⟨Z1379,(R Z6640 u119 119),Z1379,Z1379⟩,(R u112 Z2385 112),Z3759⟩,⟨⟨Z565,Z5586,Z565,Z565⟩,⟨(R u96 Z1560 96),Z7098,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2749,Z4910⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5834,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1886,(R Z7539 u101 101),Z1886,Z1886⟩,Z3176,Z5001⟩⟩,⟨⟨⟨Z173,Z5198,Z173,Z173⟩,⟨(R u32 Z1221 32),(R (R Z6410 u34 34) u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2237 u75 75),Z3512⟩,⟨⟨Z383,Z5355,Z383,Z383⟩,⟨(R u32 Z1420 32),(R (R Z6796 u34 34) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2428 112),Z3830⟩,⟨⟨Z640,Z5671,Z640,Z640⟩,⟨(R u96 Z1602 96),(R Z7313 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2959,Z4933⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5960,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1996,(R (R Z7608 u101 101) u119 119),Z1996,Z1996⟩,(R Z3260 u125 125),Z5031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5069,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1017,Z6096,Z1017,Z1017⟩,⟨(R u112 Z2067 112),(R (R (R (R Z7747 u34 34) u98 98) u101 101) u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3327⟩,⟨⟨Z247,Z5260,Z247,Z247⟩,⟨Z1307,(R (R (R Z6538 u34 34) u98 98) u101 101),Z1307,Z1307⟩,(R u112 Z2286 112),Z3616⟩,⟨⟨(R u74 Z488 74),Z5414,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1489,(R (R Z6961 u34 34) u98 98),Z1489,Z1489⟩,(R u112 Z2474 112),Z3875⟩,⟨⟨(R Z697 u10 10),Z5715,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1650 96),(R (R Z7413 u34 34) u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z3025 u51 51) u57 57),Z4956⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5092,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1116 u21 21),(R Z6244 u75 75),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2158 u10 10) u34 34),(R (R Z7817 u101 101) u125 125),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,Z3424⟩,⟨⟨(R Z294 u69 69),Z5287,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u74 Z1350 74),(R Z6584 u118 118),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u48 Z2349 48),Z3677⟩,⟨⟨Z518,Z5543,Z518,Z518⟩,⟨(R u32 Z1532 32),(R Z7021 u125 125),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R u50 (R Z2548 u34 34) 50) u52 52),Z4821⟩,⟨⟨Z764,Z5787,Z764,Z764⟩,⟨Z1800,(R Z7518 u119 119),Z1800,Z1800⟩,(R u116 Z3087 116),Z4981⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5160,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1177 85),(R Z6320 u101 101),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2205,Z3452⟩,⟨⟨(R Z348 u69 69),Z5330,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1395,(R (R Z6686 u118 118) u125 125),Z1395,Z1395⟩,(R u112 Z2389 112),Z3763⟩,⟨⟨(R u74 Z605 74),Z5610,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1574 32),(R (R (R Z7129 u34 34) u98 98) u101 101),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R Z2758 u53 53),Z4921⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5852,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1934,(R (R Z7578 u34 34) u98 98),Z1934,Z1934⟩,(R (R Z3206 u118 118) u125 125),Z5007⟩⟩,⟨⟨⟨Z180,Z5202,Z180,Z180⟩,⟨(R u96 Z1236 96),Z6424,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2243 48),Z3528⟩,⟨⟨Z404,Z5360,Z404,Z404⟩,⟨(R u32 Z1430 32),(R (R Z6841 u34 34) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2432 112),Z3854⟩,⟨⟨Z647,Z5684,Z647,Z647⟩,⟨(R u96 Z1606 96),(R (R (R Z7343 u34 34) u75 75) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u50 Z2966 50),Z4937⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z6020,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R (R Z7692 u34 34) u98 98) u118 118),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,(R u48 (R u32 Z3280 32) 48),Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5073,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1024 116),Z6120,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u112 Z2074 112),(R (R Z7752 u34 34) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3335⟩,⟨⟨Z262,Z5265,Z262,Z262⟩,⟨(R Z1330 u10 10),(R (R (R Z6550 u34 34) u98 98) u118 118),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2313,Z3620⟩,⟨⟨(R u74 Z495 74),Z5459,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u85 Z1503 85),(R (R (R Z6993 u34 34) u98 98) u101 101),(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R u112 Z2478 112),Z3879⟩,⟨⟨(R u74 Z714 74),Z5733,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1654 96),(R Z7443 u125 125),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z3046 u115 115) u121 121),Z4967⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5137,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1126 85),(R Z6260 u75 75),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u74 Z2166 74),Z3432⟩,⟨⟨(R Z298 u69 69),Z5293,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1360,(R Z6600 u125 125),Z1360,Z1360⟩,(R u48 Z2360 48),Z3704⟩,⟨⟨Z525,Z5548,Z525,Z525⟩,⟨(R u96 Z1546 96),(R (R (R Z7058 u34 34) u75 75) u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u116 Z2674 116),Z4848⟩,⟨⟨(R Z772 u75 75),Z5823,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R (R Z7523 u34 34) u98 98) u101 101),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,Z3115,Z4992⟩⟩,⟨⟨⟨Z152,Z5186,Z152,Z152⟩,⟨(R u85 Z1188 85),Z6344,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2214,Z3460⟩,⟨⟨Z353,Z5342,Z353,Z353⟩,⟨Z1404,(R Z6712 u125 125),Z1404,Z1404⟩,(R u48 Z2404 48),Z3820⟩,⟨⟨Z621,Z5652,Z621,Z621⟩,⟨(R u32 Z1578 32),(R (R Z7134 u34 34) u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2807,Z4925⟩,⟨⟨(R u50 Z902 50),Z5859,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R Z1972 u98 98) u101 101),(R (R Z7590 u34 34) u98 98),(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,Z3211,Z5016⟩⟩,⟨⟨⟨Z187,Z5212,Z187,Z187⟩,⟨(R u96 Z1244 96),Z6444,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2254 48),Z3536⟩,⟨⟨(R u1 Z420 1),Z5366,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1444 96),(R (R Z6846 u34 34) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2436 112),Z3859⟩,⟨⟨Z654,Z5694,Z654,Z654⟩,⟨(R u32 Z1628 32),(R (R (R (R Z7357 u34 34) u75 75) u98 98) u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2991,Z4941⟩,⟨⟨Z968,Z6042,Z968,Z968⟩,⟨(R Z2028 u119 119),(R (R (R Z7696 u34 34) u98 98) u125 125),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u112 (R u96 Z3306 96) 112),Z5053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5077,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1029,(R Z6140 u101 101),Z1029,Z1029⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R (R Z7761 u34 34) u98 98) u118 118),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3357⟩,⟨⟨Z270,Z5269,Z270,Z270⟩,⟨(R u74 Z1339 74),(R (R (R Z6555 u34 34) u98 98) u119 119),(R u74 Z1339 74),(R u74 Z1339 74)⟩,Z2318,Z3651⟩,⟨⟨(R u74 Z501 74),Z5501,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1515 u125 125),(R (R Z6998 u34 34) u98 98),(R Z1515 u125 125),(R Z1515 u125 125)⟩,(R u112 Z2482 112),Z3886⟩,⟨⟨Z735,Z5743,Z735,Z735⟩,⟨(R u96 Z1658 96),(R (R (R Z7448 u34 34) u98 98) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z3050 u115 115),Z4971⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5144,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1147 u118 118),(R (R Z6280 u75 75) u119 119),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u74 Z2181 74),Z3437⟩,⟨⟨Z310,Z5305,Z310,Z310⟩,⟨Z1374,(R (R Z6612 u101 101) u118 118),Z1374,Z1374⟩,(R u112 Z2375 112),Z3716⟩,⟨⟨Z533,Z5565,Z533,Z533⟩,⟨(R u96 Z1556 96),(R Z7091 u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4903⟩,⟨⟨Z777,Z5827,Z777,Z777⟩,⟨(R u116 Z1852 116),(R (R Z7528 u34 34) u98 98),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R (R Z3130 u53 53) u57 57),Z4996⟩⟩,⟨⟨⟨Z159,Z5194,Z159,Z159⟩,⟨(R u32 Z1210 32),(R (R Z6363 u34 34) u98 98),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2226,Z3503⟩,⟨⟨Z377,Z5347,Z377,Z377⟩,⟨(R Z1411 u75 75),(R (R Z6738 u34 34) u98 98),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u48 Z2408 48),Z3824⟩,⟨⟨Z633,Z5665,Z633,Z633⟩,⟨(R u32 Z1582 32),(R Z7296 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2890 u118 118) u119 119),Z4929⟩,⟨⟨Z923,Z5871,Z923,Z923⟩,⟨Z1978,(R (R Z7595 u34 34) u98 98),Z1978,Z1978⟩,Z3234,Z5020⟩⟩,⟨⟨⟨Z192,Z5237,Z192,Z192⟩,⟨(R Z1275 u17 17),(R Z6502 u101 101),(R Z1275 u17 17),(R Z1275 u17 17)⟩,(R u112 Z2269 112),Z3560⟩,⟨⟨(R u1 Z426 1),Z5375,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1451 96),(R (R Z6891 u34 34) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2462 48),Z3864⟩,⟨⟨(R Z668 u69 69),Z5700,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1642 32),(R (R (R (R Z7361 u34 34) u75 75) u98 98) u125 125),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2997 u114 114) u121 121),Z4945⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z6058,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u48 Z2044 48),(R (R Z7738 u34 34) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3319,Z5058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5066,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1014 u52 52),Z6076,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u112 Z2061 112),(R (R (R (R Z7744 u34 34) u98 98) u101 101) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3324⟩,⟨⟨(R u1 Z205 1),Z5257,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z6532 u125 125),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R u112 Z2280 112),Z3613⟩,⟨⟨(R u65 Z450 65),Z5397,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1466,(R (R Z6949 u34 34) u98 98),Z1466,Z1466⟩,(R u48 Z2471 48),Z3871⟩,⟨⟨(R Z693 u10 10),Z5711,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1647 96),Z7409,(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z3009,Z4950⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5085,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 (R u85 Z1077 85) 117),(R Z6166 u125 125),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R (R Z7767 u34 34) u98 98) u125 125),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3394⟩,⟨⟨Z289,Z5275,Z289,Z289⟩,⟨(R u74 Z1347 74),(R (R (R Z6568 u34 34) u98 98) u125 125),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R Z2344 u125 125),Z3670⟩,⟨⟨(R u74 Z509 74),Z5526,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u32 Z1523 32),(R (R Z7012 u101 101) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u50 (R u49 Z2527 49) 50),Z4773⟩,⟨⟨Z741,Z5771,Z741,Z741⟩,⟨(R (R Z1791 u33 33) u51 51),Z7492,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R Z3077 u52 52),Z4977⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5152,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1169 u21 21),(R (R Z6311 u34 34) u98 98),(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2202,Z3447⟩,⟨⟨Z331,Z5319,Z331,Z331⟩,⟨Z1380,Z6648,Z1380,Z1380⟩,(R u112 Z2386 112),Z3760⟩,⟨⟨Z573,Z5588,Z573,Z573⟩,⟨(R u96 Z1561 96),(R Z7099 u101 101),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2750,Z4911⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5836,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7545 u101 101) u125 125),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3181,Z5002⟩⟩,⟨⟨⟨Z174,Z5199,Z174,Z174⟩,⟨(R u96 Z1229 96),Z6416,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R Z2238 u75 75),Z3514⟩,⟨⟨Z386,Z5356,Z386,Z386⟩,⟨(R u32 Z1424 32),(R (R Z6808 u34 34) u98 98),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2429 112),Z3831⟩,⟨⟨Z643,Z5679,Z643,Z643⟩,⟨(R u96 Z1603 96),(R (R Z7319 u75 75) u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u50 Z2960 50),Z4934⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z5968 u75 75),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1997,(R (R Z7688 u34 34) u98 98),Z1997,Z1997⟩,(R (R Z3261 u119 119) u125 125),Z5033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5070,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1018,(R Z6108 u75 75),Z1018,Z1018⟩,⟨(R u112 Z2070 112),(R (R (R Z7749 u34 34) u98 98) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3328⟩,⟨⟨Z258,Z5262,Z258,Z258⟩,⟨Z1309,(R (R (R Z6540 u34 34) u98 98) u101 101),Z1309,Z1309⟩,(R u112 Z2287 112),Z3617⟩,⟨⟨(R u74 Z489 74),Z5416,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u85 Z1497 85),Z6969,(R u85 Z1497 85),(R u85 Z1497 85)⟩,(R u112 Z2475 112),Z3876⟩,⟨⟨(R u74 Z702 74),Z5720,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1651 96),Z7416,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z3031,Z4958⟩⟩,⟨⟨⟨Z88,Z5097,Z88,Z88⟩,⟨Z1121,(R Z6252 u75 75),Z1121,Z1121⟩,⟨(R Z2159 u10 10),(R (R Z7851 u119 119) u125 125),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3425⟩,⟨⟨(R Z295 u69 69),Z5289,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1351,(R Z6588 u119 119),Z1351,Z1351⟩,(R u48 Z2351 48),Z3699⟩,⟨⟨Z519,Z5544,Z519,Z519⟩,⟨(R u32 Z1533 32),(R Z7036 u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u116 Z2671 116),Z4840⟩,⟨⟨Z765,Z5788,Z765,Z765⟩,⟨Z1809,Z7520,Z1809,Z1809⟩,Z3101,Z4983⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5183,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,Z6324,Z1180,Z1180⟩,Z2208,Z3454⟩,⟨⟨(R Z349 u69 69),Z5332,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1397,(R Z6696 u119 119),Z1397,Z1397⟩,(R u112 Z2390 112),Z3764⟩,⟨⟨(R u74 Z607 74),Z5611,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1575 32),(R (R Z7130 u34 34) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2795,Z4922⟩,⟨⟨Z883,Z5855,Z883,Z883⟩,⟨(R Z1946 u34 34),Z7581,(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R Z3207 u125 125),Z5013⟩⟩,⟨⟨⟨Z184,Z5203,Z184,Z184⟩,⟨(R u96 Z1238 96),(R Z6432 u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2248 48),Z3530⟩,⟨⟨Z405,Z5362,Z405,Z405⟩,⟨(R u32 Z1431 32),(R (R (R Z6843 u34 34) u98 98) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2433 112),Z3855⟩,⟨⟨Z648,Z5685,Z648,Z648⟩,⟨(R u96 Z1607 96),(R (R (R Z7353 u34 34) u75 75) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2984,Z4938⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z6026 u125 125),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R Z2025 u101 101),(R (R (R Z7693 u34 34) u98 98) u119 119),(R Z2025 u101 101),(R Z2025 u101 101)⟩,(R u48 (R u32 Z3283 32) 48),Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5074,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1025 116),Z6128,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2083,(R (R (R Z7753 u34 34) u98 98) u125 125),Z2083,Z2083⟩,Z3337⟩,⟨⟨Z263,Z5266,Z263,Z263⟩,⟨(R Z1333 u10 10),(R (R (R Z6551 u34 34) u98 98) u118 118),(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2314,Z3644⟩,⟨⟨(R u74 Z497 74),Z5466,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1504,(R (R Z6994 u34 34) u98 98),Z1504,Z1504⟩,(R u112 Z2479 112),Z3880⟩,⟨⟨(R u74 Z715 74),Z5738,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1655 96),(R (R Z7444 u34 34) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z3047 u115 115) u121 121),Z4968⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5138,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1127 85),(R (R Z6262 u75 75) u101 101),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2168,Z3433⟩,⟨⟨Z300,Z5298,Z300,Z300⟩,⟨Z1363,(R Z6602 u101 101),Z1363,Z1363⟩,(R u48 Z2361 48),Z3706⟩,⟨⟨Z529,Z5560,Z529,Z529⟩,⟨(R u96 Z1547 96),Z7084,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4854⟩,⟨⟨(R Z773 u75 75),Z5824,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z7524 u34 34) u98 98),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,Z3121,Z4993⟩⟩,⟨⟨⟨Z153,Z5189,Z153,Z153⟩,⟨Z1191,(R Z6348 u125 125),Z1191,Z1191⟩,Z2217,Z3498⟩,⟨⟨Z354,Z5344,Z354,Z354⟩,⟨(R Z1407 u75 75),(R (R Z6721 u34 34) u98 98),(R Z1407 u75 75),(R Z1407 u75 75)⟩,(R u48 Z2405 48),Z3821⟩,⟨⟨Z622,Z5653,Z622,Z622⟩,⟨(R u32 Z1579 32),(R (R Z7135 u34 34) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2813 u51 51) u53 53),Z4926⟩,⟨⟨(R u50 Z903 50),Z5862,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R (R Z7592 u34 34) u98 98) u118 118),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,Z3222,Z5017⟩⟩,⟨⟨⟨Z188,Z5217,Z188,Z188⟩,⟨(R u96 Z1245 96),(R Z6448 u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2255 48),Z3555⟩,⟨⟨(R u1 Z421 1),Z5367,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1445 96),(R (R (R Z6847 u34 34) u98 98) u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2437 112),Z3860⟩,⟨⟨Z660,Z5696,Z660,Z660⟩,⟨(R u32 Z1632 32),(R (R (R (R Z7358 u34 34) u75 75) u98 98) u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R (R Z2993 u114 114) u121 121),Z4942⟩,⟨⟨Z970,Z6046,Z970,Z970⟩,⟨(R (R Z2029 u101 101) u119 119),(R (R Z7734 u34 34) u98 98),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,(R u112 (R u96 Z3309 96) 112),Z5055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5078,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1030 116),(R Z6150 u118 118),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R (R (R Z7762 u34 34) u98 98) u118 118) u125 125),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3375⟩,⟨⟨Z284,Z5270,Z284,Z284⟩,⟨Z1340,(R (R Z6560 u34 34) u98 98),Z1340,Z1340⟩,Z2328,Z3663⟩,⟨⟨(R u74 Z504 74),Z5505,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1519,(R (R Z6999 u34 34) u98 98),Z1519,Z1519⟩,(R u112 Z2483 112),Z4751⟩,⟨⟨Z736,Z5744,Z736,Z736⟩,⟨Z1765,(R (R Z7451 u34 34) u98 98),Z1765,Z1765⟩,(R (R Z3051 u115 115) u121 121),Z4972⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5145,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,(R Z6284 u75 75),Z1148,Z1148⟩,(R Z2183 u98 98),Z3439⟩,⟨⟨Z320,Z5306,Z320,Z320⟩,⟨Z1375,(R (R Z6616 u101 101) u119 119),Z1375,Z1375⟩,(R u112 Z2376 112),Z3733⟩,⟨⟨Z534,Z5574,Z534,Z534⟩,⟨(R u96 Z1557 96),Z7093,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u116 (R Z2680 u114 114) 116),Z4904⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5828,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u116 Z1854 116),(R (R Z7529 u34 34) u98 98),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z3131 u53 53) u57 57),Z4997⟩⟩,⟨⟨⟨Z161,Z5195,Z161,Z161⟩,⟨(R u32 Z1215 32),(R (R Z6364 u34 34) u98 98),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2229,Z3505⟩,⟨⟨Z378,Z5349,Z378,Z378⟩,⟨Z1413,(R Z6766 u75 75),Z1413,Z1413⟩,(R u48 Z2409 48),Z3826⟩,⟨⟨Z634,Z5666,Z634,Z634⟩,⟨(R u96 Z1599 96),(R (R (R Z7297 u34 34) u75 75) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2946,Z4930⟩,⟨⟨(R Z930 u81 81),Z5872,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1989,(R (R (R Z7596 u34 34) u98 98) u125 125),Z1989,Z1989⟩,Z3235,Z5021⟩⟩,⟨⟨⟨Z193,Z5242,Z193,Z193⟩,⟨(R (R Z1278 u17 17) u57 57),(R Z6504 u101 101),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,(R u112 Z2273 112),Z3561⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5379,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u96 Z1452 96),(R (R (R Z6922 u34 34) u75 75) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2463 48),Z3867⟩,⟨⟨(R Z669 u69 69),Z5704,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1643 96),(R (R (R Z7388 u75 75) u118 118) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2998 u114 114),Z4946⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R (R Z6062 u34 34) u98 98),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u48 Z2045 48),(R (R Z7739 u34 34) u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3320,Z5060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5067,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1015 u52 52),(R Z6084 u118 118),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u112 Z2064 112),(R (R (R Z7745 u34 34) u98 98) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3325⟩,⟨⟨(R u1 Z207 1),Z5258,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1305 u81 81) u121 121),(R (R Z6534 u34 34) u98 98),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,(R u112 Z2281 112),Z3614⟩,⟨⟨(R u65 Z452 65),Z5403,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1485,Z6957,Z1485,Z1485⟩,(R u112 Z2472 112),Z3872⟩,⟨⟨(R Z694 u10 10),Z5712,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1648 96),(R Z7410 u125 125),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3018,Z4951⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5086,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6168 u125 125),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R (R Z7768 u34 34) u98 98) u125 125),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3395⟩,⟨⟨Z292,Z5280,Z292,Z292⟩,⟨Z1348,(R Z6572 u101 101),Z1348,Z1348⟩,(R (R Z2345 u101 101) u125 125),Z3672⟩,⟨⟨(R u74 Z510 74),Z5529,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u32 Z1530 32),(R Z7014 u101 101),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u50 (R u49 Z2529 49) 50),Z4779⟩,⟨⟨Z742,Z5776,Z742,Z742⟩,⟨Z1796,(R (R Z7512 u34 34) u98 98),Z1796,Z1796⟩,(R Z3078 u52 52),Z4978⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5154,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1172 u21 21),(R (R Z6312 u34 34) u98 98),(R Z1172 u21 21),(R Z1172 u21 21)⟩,Z2203,Z3449⟩,⟨⟨Z333,Z5327,Z333,Z333⟩,⟨Z1388,(R Z6652 u125 125),Z1388,Z1388⟩,(R u112 Z2387 112),Z3761⟩,⟨⟨(R Z588 u10 10),Z5597,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1572,(R Z7103 u119 119),Z1572,Z1572⟩,(R u50 Z2751 50),Z4913⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5837,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7551 u125 125),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3182,Z5004⟩⟩,⟨⟨⟨Z175,Z5200,Z175,Z175⟩,⟨(R u96 Z1232 96),(R Z6418 u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R Z2240 u75 75),Z3515⟩,⟨⟨Z391,Z5357,Z391,Z391⟩,⟨(R u32 Z1425 32),(R (R Z6829 u34 34) u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2430 112),Z3832⟩,⟨⟨Z644,Z5681,Z644,Z644⟩,⟨(R u96 Z1604 96),(R (R (R Z7322 u34 34) u75 75) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2962,Z4935⟩,⟨⟨Z936,(R (R Z5990 u34 34) u98 98),Z936,Z936⟩,⟨Z2010,(R (R (R Z7689 u34 34) u98 98) u101 101),Z2010,Z2010⟩,Z3264,Z5034⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5071,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u116 Z1019 116),Z6114,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u112 Z2071 112),(R (R (R Z7750 u34 34) u98 98) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3331⟩,⟨⟨Z260,Z5263,Z260,Z260⟩,⟨Z1316,(R (R Z6542 u34 34) u98 98),Z1316,Z1316⟩,Z2295,Z3618⟩,⟨⟨(R u74 Z491 74),Z5417,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1498,(R (R Z6982 u34 34) u98 98),Z1498,Z1498⟩,(R u112 Z2476 112),Z3877⟩,⟨⟨(R u74 Z703 74),Z5726,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1652 96),(R Z7419 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3032,Z4960⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5128,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1122 85),(R (R (R Z6254 u34 34) u75 75) u98 98),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R (R Z2161 u10 10) u34 34),Z3427⟩,⟨⟨(R Z296 u69 69),Z5290,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u74 Z1353 74),Z6592,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u48 Z2352 48),Z3701⟩,⟨⟨Z522,Z5545,Z522,Z522⟩,⟨(R u32 Z1534 32),(R Z7054 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u116 Z2672 116),Z4843⟩,⟨⟨Z766,Z5813,Z766,Z766⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7521 u125 125),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z3108,Z4985⟩⟩,⟨⟨⟨(R Z139 u75 75),Z5184,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u85 Z1185 85),(R Z6336 u119 119),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2209,Z3455⟩,⟨⟨(R Z350 u69 69),Z5334,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1399,(R (R Z6700 u119 119) u125 125),Z1399,Z1399⟩,Z2401,Z3776⟩,⟨⟨(R Z616 u75 75),Z5612,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1576 32),(R (R (R Z7132 u34 34) u98 98) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2796,Z4923⟩,⟨⟨(R u50 Z898 50),Z5856,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1950 u34 34),(R (R Z7588 u34 34) u98 98),(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R (R Z3208 u118 118) u125 125),Z5014⟩⟩,⟨⟨⟨Z185,Z5205,Z185,Z185⟩,⟨(R u96 Z1241 96),(R Z6436 u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2249 48),Z3531⟩,⟨⟨Z406,Z5363,Z406,Z406⟩,⟨(R u32 Z1432 32),(R (R (R Z6844 u34 34) u98 98) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2434 112),Z3856⟩,⟨⟨Z650,Z5692,Z650,Z650⟩,⟨(R u96 Z1608 96),(R (R (R (R Z7354 u34 34) u75 75) u98 98) u101 101),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2985,Z4939⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z6030,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z2026 u101 101) u119 119),(R (R Z7694 u34 34) u98 98),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,(R u48 (R u32 Z3284 32) 48),Z5044⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z5075,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1027,(R (R Z6130 u34 34) u98 98),Z1027,Z1027⟩,⟨Z2084,(R (R (R (R Z7759 u34 34) u98 98) u118 118) u119 119),Z2084,Z2084⟩,Z3339⟩,⟨⟨Z265,Z5267,Z265,Z265⟩,⟨(R u74 Z1336 74),(R (R (R Z6552 u34 34) u98 98) u118 118),(R u74 Z1336 74),(R u74 Z1336 74)⟩,Z2315,Z3647⟩,⟨⟨(R u74 Z498 74),Z5467,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u85 Z1506 85),(R (R (R Z6996 u34 34) u98 98) u118 118),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u112 Z2480 112),Z3881⟩,⟨⟨Z721,Z5741,Z721,Z721⟩,⟨(R u96 Z1656 96),(R (R (R Z7445 u34 34) u98 98) u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z3048 u121 121),Z4969⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5139,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1129 85),(R (R Z6264 u75 75) u101 101),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u74 Z2169 74),Z3434⟩,⟨⟨Z308,Z5303,Z308,Z308⟩,⟨Z1368,(R Z6604 u101 101),Z1368,Z1368⟩,(R u48 Z2362 48),Z3708⟩,⟨⟨Z530,Z5561,Z530,Z530⟩,⟨(R u96 Z1548 96),(R (R Z7085 u34 34) u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4878⟩,⟨⟨Z774,Z5825,Z774,Z774⟩,⟨Z1818,(R (R (R Z7526 u34 34) u98 98) u118 118),Z1818,Z1818⟩,(R (R Z3126 u53 53) u57 57),Z4994⟩⟩,⟨⟨⟨Z154,Z5192,Z154,Z154⟩,⟨(R Z1199 u119 119),(R (R Z6361 u34 34) u98 98),(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2218,Z3500⟩,⟨⟨Z359,Z5345,Z359,Z359⟩,⟨Z1408,(R Z6732 u75 75),Z1408,Z1408⟩,(R u48 Z2406 48),Z3822⟩,⟨⟨Z628,Z5658,Z628,Z628⟩,⟨(R u32 Z1580 32),(R (R (R Z7136 u34 34) u98 98) u125 125),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z2865 u52 52),Z4927⟩,⟨⟨Z920,Z5865,Z920,Z920⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R (R Z7593 u34 34) u98 98) u119 119),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,Z3224,Z5018⟩⟩,⟨⟨⟨Z189,Z5225,Z189,Z189⟩,⟨Z1254,(R (R Z6494 u34 34) u98 98),Z1254,Z1254⟩,(R u48 Z2260 48),Z3557⟩,⟨⟨(R u1 Z423 1),Z5368,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 Z1446 96),(R Z6861 u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2457 48),Z3861⟩,⟨⟨(R Z665 u69 69),Z5697,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1633 32),(R (R (R Z7359 u34 34) u75 75) u98 98),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R (R Z2994 u114 114) u121 121),Z4943⟩,⟨⟨Z979,Z6048,Z979,Z979⟩,⟨(R u48 Z2032 48),(R (R (R Z7736 u34 34) u98 98) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5080,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1031 116),(R Z6156 u119 119),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2110,(R (R (R Z7763 u34 34) u98 98) u119 119),Z2110,Z2110⟩,Z3384⟩,⟨⟨Z285,Z5271,Z285,Z285⟩,⟨(R u74 Z1341 74),(R (R Z6562 u34 34) u98 98),(R u74 Z1341 74),(R u74 Z1341 74)⟩,Z2334,Z3665⟩,⟨⟨(R u74 Z506 74),Z5508,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u32 Z1520 32),(R (R (R Z7000 u34 34) u98 98) u125 125),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2484 112),Z4756⟩,⟨⟨Z737,Z5745,Z737,Z737⟩,⟨Z1783,(R (R (R Z7452 u34 34) u98 98) u125 125),Z1783,Z1783⟩,Z3052,Z4973⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5146,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1154,(R Z6288 u75 75),Z1154,Z1154⟩,Z2189,Z3443⟩,⟨⟨Z322,Z5309,Z322,Z322⟩,⟨Z1376,(R Z6624 u101 101),Z1376,Z1376⟩,(R u112 Z2377 112),Z3756⟩,⟨⟨Z536,Z5576,Z536,Z536⟩,⟨(R u96 Z1558 96),(R Z7094 u125 125),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u50 Z2745 50),Z4905⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5829,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1866 u98 98),(R (R (R Z7530 u34 34) u98 98) u125 125),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z3158,Z4999⟩⟩,⟨⟨⟨Z165,Z5196,Z165,Z165⟩,⟨(R u32 Z1218 32),(R Z6370 u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2232,Z3506⟩,⟨⟨Z379,Z5351,Z379,Z379⟩,⟨(R u32 Z1414 32),(R (R (R Z6769 u34 34) u75 75) u98 98),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2410 48),Z3828⟩,⟨⟨Z638,Z5667,Z638,Z638⟩,⟨(R u96 Z1600 96),(R Z7300 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u50 Z2957 50),Z4931⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z5951 u125 125),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1990,(R Z7597 u101 101),Z1990,Z1990⟩,Z3236,Z5029⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5252,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1279 u17 17) u57 57),(R Z6520 u119 119),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u112 Z2274 112),Z3564⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5380,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u96 Z1456 96),Z6932,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2465 48),Z3868⟩,⟨⟨(R Z670 u69 69),Z5706,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1644 96),(R (R Z7401 u34 34) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2999,Z4947⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R (R Z6064 u34 34) u98 98),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u48 Z2048 48),(R (R (R Z7740 u34 34) u98 98) u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3321,Z5062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5068,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1016,Z6092,Z1016,Z1016⟩,⟨(R u112 Z2065 112),(R (R (R Z7746 u34 34) u98 98) u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3326⟩,⟨⟨(R u1 Z212 1),Z5259,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R Z6536 u34 34) u98 98),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,(R u112 Z2285 112),Z3615⟩,⟨⟨(R u74 Z486 74),Z5405,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1488 u21 21),(R Z6958 u125 125),(R Z1488 u21 21),(R Z1488 u21 21)⟩,(R u112 Z2473 112),Z3874⟩,⟨⟨Z695,Z5714,Z695,Z695⟩,⟨(R u96 Z1649 96),Z7412,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z3023 u51 51) u57 57),Z4952⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5091,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R Z6236 u75 75),Z1095,Z1095⟩,⟨Z2136,(R (R Z7813 u101 101) u119 119),Z2136,Z2136⟩,Z3397⟩,⟨⟨Z293,Z5286,Z293,Z293⟩,⟨(R u74 Z1349 74),Z6576,(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2348,Z3675⟩,⟨⟨(R u74 Z511 74),Z5542,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u32 Z1531 32),(R (R Z7015 u101 101) u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u50 (R u49 Z2531 49) 50),Z4808⟩,⟨⟨Z749,Z5785,Z749,Z749⟩,⟨Z1798,Z7515,Z1798,Z1798⟩,(R u116 Z3080 116),Z4979⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5156,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1175 85),(R Z6318 u101 101),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2204,Z3451⟩,⟨⟨(R Z347 u69 69),Z5328,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1390,(R Z6680 u118 118),Z1390,Z1390⟩,(R u112 Z2388 112),Z3762⟩,⟨⟨(R Z591 u10 10),Z5603,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1573 32),(R (R Z7118 u34 34) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2754,Z4916⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5849,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7562 u119 119),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3184,Z5006⟩⟩,⟨⟨⟨Z176,Z5201,Z176,Z176⟩,⟨(R u96 Z1235 96),(R Z6420 u101 101),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2242,Z3527⟩,⟨⟨Z403,Z5358,Z403,Z403⟩,⟨(R u32 Z1426 32),(R (R (R Z6840 u34 34) u98 98) u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2431 112),Z3852⟩,⟨⟨Z645,Z5683,Z645,Z645⟩,⟨(R u96 Z1605 96),(R (R Z7324 u75 75) u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2965,Z4936⟩,⟨⟨(R Z957 u17 17),(R (R Z5992 u34 34) u98 98),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z2021,(R (R Z7690 u34 34) u98 98),Z2021,Z2021⟩,(R u48 (R u32 Z3274 32) 48),Z5035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5072,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1022 116),Z6116,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u112 Z2073 112),(R (R Z7751 u34 34) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3333⟩,⟨⟨Z261,Z5264,Z261,Z261⟩,⟨(R Z1328 u10 10),(R (R (R Z6549 u34 34) u98 98) u118 118),(R Z1328 u10 10),(R Z1328 u10 10)⟩,Z2312,Z3619⟩,⟨⟨(R u74 Z492 74),Z5453,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u85 Z1500 85),Z6990,(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u112 Z2477 112),Z3878⟩,⟨⟨(R u74 Z704 74),Z5727,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1653 96),(R (R Z7434 u34 34) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3035,Z4966⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5129,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1124 85),(R (R (R Z6256 u34 34) u75 75) u98 98),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R (R Z2162 u10 10) u34 34),Z3428⟩,⟨⟨(R Z297 u69 69),Z5291,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1355,Z6596,Z1355,Z1355⟩,(R u48 Z2359 48),Z3703⟩,⟨⟨Z524,Z5546,Z524,Z524⟩,⟨(R u32 Z1535 32),(R Z7055 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u116 Z2673 116),Z4846⟩,⟨⟨(R Z771 u75 75),Z5816,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z7522 u34 34) u98 98),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,Z3109,Z4991⟩⟩,⟨⟨⟨Z141,Z5185,Z141,Z141⟩,⟨(R u85 Z1186 85),Z6340,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2210,Z3456⟩,⟨⟨(R Z352 u69 69),Z5340,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1401,(R Z6710 u125 125),Z1401,Z1401⟩,(R u48 Z2402 48),Z3810⟩,⟨⟨Z618,Z5649,Z618,Z618⟩,⟨(R u32 Z1577 32),(R (R (R Z7133 u34 34) u98 98) u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2797,Z4924⟩,⟨⟨(R u50 Z899 50),Z5857,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R (R Z1971 u98 98) u101 101) u118 118),(R (R (R Z7589 u34 34) u98 98) u101 101),(R (R (R Z1971 u98 98) u101 101) u118 118),(R (R (R Z1971 u98 98) u101 101) u118 118)⟩,(R Z3210 u118 118),Z5015⟩⟩,⟨⟨⟨Z186,Z5211,Z186,Z186⟩,⟨(R u96 Z1242 96),Z6440,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2253 48),Z3533⟩,⟨⟨(R u1 Z417 1),Z5365,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u96 Z1440 96),(R (R Z6845 u34 34) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2435 112),Z3858⟩,⟨⟨Z651,Z5693,Z651,Z651⟩,⟨Z1624,(R (R (R Z7355 u34 34) u75 75) u98 98),Z1624,Z1624⟩,Z2988,Z4940⟩,⟨⟨Z967,(R Z6038 u75 75),Z967,Z967⟩,⟨(R (R Z2027 u101 101) u119 119),(R (R Z7695 u34 34) u98 98),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,(R u112 (R u96 Z3300 96) 112),Z5046⟩⟩⟩,⟨⟨⟨⟨Z35,Z5076,Z35,Z35⟩,⟨(R u116 Z1028 116),(R Z6138 u101 101),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R (R Z7760 u34 34) u98 98) u118 118),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3341⟩,⟨⟨Z267,Z5268,Z267,Z267⟩,⟨Z1337,(R (R (R Z6554 u34 34) u98 98) u119 119),Z1337,Z1337⟩,Z2316,Z3649⟩,⟨⟨(R u74 Z499 74),Z5470,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u85 Z1509 85),(R (R (R Z6997 u34 34) u98 98) u119 119),(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R u112 Z2481 112),Z3885⟩,⟨⟨Z724,Z5742,Z724,Z724⟩,⟨(R u96 Z1657 96),(R (R Z7446 u34 34) u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z3049 u115 115) u121 121),Z4970⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5143,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1138,(R Z6268 u75 75),Z1138,Z1138⟩,(R u74 Z2172 74),Z3436⟩,⟨⟨Z309,Z5304,Z309,Z309⟩,⟨Z1372,(R (R Z6610 u101 101) u118 118),Z1372,Z1372⟩,(R u48 Z2364 48),Z3710⟩,⟨⟨Z531,Z5563,Z531,Z531⟩,⟨(R u96 Z1549 96),(R Z7087 u101 101),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4900⟩,⟨⟨(R Z775 u75 75),Z5826,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u116 Z1850 116),(R (R (R Z7527 u34 34) u98 98) u119 119),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R (R Z3127 u53 53) u57 57),Z4995⟩⟩,⟨⟨⟨Z158,Z5193,Z158,Z158⟩,⟨(R u32 Z1206 32),(R (R Z6362 u34 34) u98 98),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2223,Z3501⟩,⟨⟨Z360,Z5346,Z360,Z360⟩,⟨(R Z1409 u75 75),Z6735,(R Z1409 u75 75),(R Z1409 u75 75)⟩,(R u48 Z2407 48),Z3823⟩,⟨⟨Z632,Z5661,Z632,Z632⟩,⟨(R u32 Z1581 32),(R Z7294 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R Z2866 u52 52),Z4928⟩,⟨⟨Z921,Z5870,Z921,Z921⟩,⟨Z1977,(R (R Z7594 u34 34) u98 98),Z1977,Z1977⟩,Z3228,Z5019⟩⟩,⟨⟨⟨Z191,Z5230,Z191,Z191⟩,⟨Z1255,Z6500,Z1255,Z1255⟩,(R u48 Z2261 48),Z3559⟩,⟨⟨(R u1 Z424 1),Z5374,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1450 96),Z6888,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2461 48),Z3863⟩,⟨⟨(R Z666 u69 69),Z5699,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1635 32),(R (R (R Z7360 u34 34) u75 75) u98 98),(R u32 Z1635 32),(R u32 Z1635 32)⟩,(R (R Z2996 u114 114) u121 121),Z4944⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6050,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u48 Z2035 48),(R (R (R Z7737 u34 34) u98 98) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3318,Z5057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5082,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1036,Z6160,Z1036,Z1036⟩,⟨(R Z2131 u97 97),(R (R (R Z7764 u34 34) u98 98) u119 119),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3385⟩,⟨⟨Z287,Z5272,Z287,Z287⟩,⟨Z1342,(R (R Z6564 u34 34) u98 98),Z1342,Z1342⟩,(R (R Z2342 u101 101) u125 125),Z3666⟩,⟨⟨(R u74 Z507 74),Z5511,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u32 Z1521 32),(R Z7004 u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2485 112),Z4757⟩,⟨⟨Z739,Z5746,Z739,Z739⟩,⟨(R (R Z1788 u33 33) u51 51),Z7472,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R Z3073 u52 52),Z4974⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5147,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1165,(R (R Z6290 u75 75) u125 125),Z1165,Z1165⟩,Z2193,Z3445⟩,⟨⟨Z323,Z5312,Z323,Z323⟩,⟨Z1377,(R (R Z6628 u101 101) u125 125),Z1377,Z1377⟩,(R u112 Z2378 112),Z3758⟩,⟨⟨Z538,Z5585,Z538,Z538⟩,⟨(R u96 Z1559 96),(R (R Z7097 u34 34) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2748,Z4907⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5831,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1873,Z7532,Z1873,Z1873⟩,Z3175,Z5000⟩⟩,⟨⟨⟨Z172,Z5197,Z172,Z172⟩,⟨(R u32 Z1219 32),Z6408,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2236,Z3510⟩,⟨⟨Z382,Z5353,Z382,Z382⟩,⟨(R u32 Z1419 32),(R (R Z6783 u34 34) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2411 48),Z3829⟩,⟨⟨Z639,Z5669,Z639,Z639⟩,⟨(R u96 Z1601 96),(R (R (R Z7310 u34 34) u75 75) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2958,Z4932⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5956,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1993,(R Z7601 u119 119),Z1993,Z1993⟩,(R (R Z3258 u119 119) u125 125),Z5030⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5253,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1280 u17 17) u57 57),Z6524,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u112 Z2275 112),Z3566⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5390,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1457 96),(R (R Z6936 u34 34) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2466 48),Z3869⟩,⟨⟨Z671,Z5707,Z671,Z671⟩,⟨(R u96 Z1645 96),(R Z7403 u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3005,Z4948⟩,⟨⟨Z989,(R Z6070 u101 101),Z989,Z989⟩,⟨(R u48 Z2050 48),(R (R (R Z7741 u34 34) u98 98) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3322,Z5063⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21023 ok21023)
