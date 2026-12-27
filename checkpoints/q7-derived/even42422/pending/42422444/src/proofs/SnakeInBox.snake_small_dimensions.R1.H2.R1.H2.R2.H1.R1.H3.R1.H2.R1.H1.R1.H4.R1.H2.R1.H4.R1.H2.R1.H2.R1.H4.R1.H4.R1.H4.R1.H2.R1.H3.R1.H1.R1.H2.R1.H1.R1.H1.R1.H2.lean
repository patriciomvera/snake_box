import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s34241 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293467) (lf 7453232284685629177876) (lf 90117)) (node (lf 89464347826477860678582280) (lf 7527172381168909221904) (lf 7748542346939895201862) (lf 89464347826477860678582280)) (node (lf 8486466157489772093634) (lf 7527172394363048755240) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810641) (lf 1071946882073083940) (lf 1810641) (lf 1810641))) (node (node (lf 95118293049483) (lf 3293523) (lf 129752439291926) (lf 95118293049483)) (node (lf 26941189349391) (lf 6862972505321892069400) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465414) (lf 9371927868729675431980) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1648379043718479918) (lf 5460866824533992112136) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 98966516727957) (lf 878288798956634136) (lf 7305676355290286866468) (lf 98966516727957)) (node (lf 12148056213) (lf 7527046286976412385308) (lf 12148056213) (lf 12148056213)) (node (lf 134704738771093) (lf 8043735292514105196622) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781975) (lf 9224479997138087886856) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572181645) (lf 7600743184681767469072) (lf 9224317884044176670758) (lf 121506572181645)) (node (lf 12685107381) (lf 6862972508620426952734) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357895706) (lf 1125988427059118094) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711701987074490430) (lf 9224047654872394416142) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 22541666164741) (lf 3244331) (lf 7748542319452104507412) (lf 22541666164741)) (node (lf 32438747504683) (lf 6346382606463792283672) (lf 1126010965705162826) (lf 32438747504683)) (node (lf 972891882211819656) (lf 8043708250025619996712) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 958501) (lf 1125991177113255974) (lf 958501) (lf 958501))) (node (node (lf 9961593105863934074890) (lf 3260783) (lf 1071939182069088278) (lf 9961593105863934074890)) (node (lf 131403384971431) (lf 7600896311467144855576) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125297862) (lf 8855337970971087274030) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773255855) (lf 9127018504) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117658348617879) (lf 878304192522305566) (lf 7453376408669798318116) (lf 117658348617879)) (node (lf 2023591) (lf 8043591149838238384156) (lf 2023591) (lf 2023591)) (node (lf 119311441748167) (lf 738678858701897736) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979483) (lf 891789696731136012) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 105014031999119) (lf 8043483056850111528976) (lf 8707755008982864412714) (lf 105014031999119)) (node (lf 8523341871) (lf 9297996769550045495326) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 1157536164841340948) (lf 8389369947) (lf 8389369947)) (node (lf 1056881) (lf 7453232281387094294542) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1138699) (lf 3473723) (lf 10066542614) (lf 1138699)) (node (lf 33538124898341) (lf 7379409281792660979736) (lf 1126035154961088616) (lf 33538124898341)) (node (lf 8634058123378647646346) (lf 7527055302971760164908) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846266603) (lf 14094180434) (lf 16846266603) (lf 16846266603))) (node (node (lf 82209907429036952849055752) (lf 3424633) (lf 11140382746) (lf 82209907429036952849055752)) (node (lf 7583703087) (lf 8043744270026546003992) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 9371846808334429126708) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464107209818288) (lf 108860778528776) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7969822190145161560200) (lf 927848737299611694) (lf 1062939679261524004) (lf 7969822190145161560200)) (node (lf 12416622761) (lf 8855337961075482624028) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 88520081489932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144052860663447738) (lf 111060070252556) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1351717) (lf 7822176171160722800656) (lf 130855172161606) (lf 1351717)) (node (lf 466993) (lf 8043744273325080887326) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 1098966829831716886) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 1098956382189453326) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624500363) (lf 3424585) (lf 9224110709665224228886) (lf 13624500363)) (node (lf 130304812884139) (lf 7822176175558769311768) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306960629901) (lf 8043618180232095678508) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091627) (lf 1071965573770756166) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570224147) (lf 3506557) (lf 909835981346619418) (lf 5570224147)) (node (lf 8855234388183685070992) (lf 9297870667660967264284) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 981902380739748034) (lf 7822347331036307374138) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 138555110105268) (lf 9002920909869565952008) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 85232590831888008332066826) (lf 954875284275494988) (lf 129753513033766) (lf 85232590831888008332066826)) (node (lf 16845873339) (lf 9371927859933582409756) (lf 16845873339) (lf 16845873339)) (node (lf 14564368537) (lf 725160913396727822) (lf 14564368537) (lf 14564368537)) (node (lf 139105067180221) (lf 945832894541742092) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 161631296618535) (lf 7379481334988652527632) (lf 137453047332946) (lf 161631296618535)) (node (lf 1450145) (lf 7379481348182792060968) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 747687708901818404) (lf 17114587351) (lf 17114587351)) (node (lf 3522833) (lf 81370839990292) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597579) (lf 3473693) (lf 8781415872393642328084) (lf 1597579)) (node (lf 92919941079177) (lf 9371846788543219826704) (lf 9076707920249398837318) (lf 92919941079177)) (node (lf 1035945575865442498) (lf 8043681228427855724584) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1777825) (lf 1157518573862993958) (lf 1777825) (lf 1777825))) (node (node (lf 918820095555379338) (lf 3539285) (lf 137449020801046) (lf 918820095555379338)) (node (lf 61026049810447) (lf 7822203197156533583896) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300559) (lf 7822230230848925761582) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735783) (lf 78074452492296) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087519273109) (lf 900827138058944536) (lf 8781415881189735350308) (lf 954862087519273109)) (node (lf 134702591025317) (lf 9371720694350722990108) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070630109332) (lf 9372026973210245202010) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 113643749955258445950812216) (lf 7453124193896525578252) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990895282853224588) (lf 9297843639466133225488) (lf 9224443984833743274022) (lf 990895282853224588)) (node (lf 12685058221) (lf 9371729702649489375262) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 738678859507204116) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578824415) (lf 1107963581577773070) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 40134926082057) (lf 3375405) (lf 9076707892761608142868) (lf 40134926082057)) (node (lf 1342104577746755594) (lf 7526974227183351070744) (lf 1071972167417921618) (lf 1342104577746755594)) (node (lf 50033081294923) (lf 7896161319033439420456) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781959) (lf 1157536166317735978) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206245908618) (lf 3375473) (lf 9224443976037650251798) (lf 783713206245908618)) (node (lf 105015105872015) (lf 7822320290746845429784) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125265038) (lf 9371873826633658515502) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762365821102) (lf 7305649318299359805448) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 31337759285257) (lf 878300894658461736) (lf 8781541981979301953572) (lf 31337759285257)) (node (lf 1107989974287171734) (lf 7600896313666168111132) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122609976631495) (lf 765700456466169864) (lf 122609976631495) (lf 122609976631495)) (node (lf 1702429936701104186) (lf 6125057699778824273932) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 999903581619609750) (lf 6346391609265000529936) (lf 8707773023381373927466) (lf 999903581619609750)) (node (lf 12819325087) (lf 7822320294045380313118) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 88520752578582) (lf 6241820701) (lf 6241820701)) (node (lf 2105585) (lf 111060204470286) (lf 2105585) (lf 2105585)))) (node (node (node (lf 5033271307) (lf 3440961) (lf 1098960780235325462) (lf 5033271307)) (node (lf 59926403964941) (lf 7895918115857467949080) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132458688525) (lf 9371729710346070769708) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943819) (lf 15839010924) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059465) (lf 3539321) (lf 11408850970) (lf 114908697059465)) (node (lf 7583703081) (lf 6346391615862070296604) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 9371864822732938641460) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 129751499767816) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50029859676187) (lf 900827139937992756) (lf 8781713118765142343716) (lf 50029859676187)) (node (lf 16711622825) (lf 7822338307344378200092) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 747686058225090572) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 130851279847436) (lf 2072701) (lf 2072701))) (node (node (lf 2751766533) (lf 9371702673355143708688) (lf 115462277578826) (lf 2751766533)) (node (lf 1564861) (lf 9371927861033094037534) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 91270269943834) (lf 6376087631) (lf 6376087631)) (node (lf 3178761) (lf 6272568606372032331796) (lf 3178761) (lf 3178761)))) (node (node (node (lf 42332338626571) (lf 3244363) (lf 7748380190965030502422) (lf 42332338626571)) (node (lf 130304007577741) (lf 9150341748868272947224) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472298815628) (lf 7896107278036934131756) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 132507057627309) (lf 945866983227408458) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 29139004497941) (lf 3408255) (lf 1126008766681628698) (lf 29139004497941)) (node (lf 31339638464533) (lf 7379454319987958022172) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 8855419042361449857082) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 9002956938666584981512) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15944730714125) (lf 1117009268907638868) (lf 137450094542886) (lf 15944730714125)) (node (lf 1126004373065261226) (lf 7379454321087469649950) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1794139) (lf 747686058359308302) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 666610811921399822) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127005338443943) (lf 8043564121643404345360) (lf 16509747304) (lf 127005338443943)) (node (lf 1663171) (lf 7895990182247599030312) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 11006148641) (lf 17114587295) (lf 17114587295)) (node (lf 3277079) (lf 1125981278890573844) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 2483101701) (lf 3211559) (lf 115458653700116) (lf 2483101701)) (node (lf 101716168319113) (lf 7822347307946563190800) (lf 9224317901636362715206) (lf 101716168319113)) (node (lf 57730333745223) (lf 9371846801737359360040) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892547) (lf 909818394999078950) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 3408225) (lf 8781541974282720559126) (lf 1171471)) (node (lf 97318524510375) (lf 9297942723055982067736) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532717255) (lf 8043618181331607306286) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735727) (lf 7305577260705321746440) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1252017190694215698) (lf 878294296783290396) (lf 111061680865316) (lf 1252017190694215698)) (node (lf 9002857885867424645268) (lf 7527055294175667142684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587207) (lf 1319041) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 81373255860236) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 34636696870935) (lf 6346382602065745772560) (lf 11409358890) (lf 34636696870935)) (node (lf 16980091053) (lf 8043591150937750011934) (lf 16980091053) (lf 16980091053)) (node (lf 999920078253867210) (lf 1157516373631746068) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 9445881521099734106334) (lf 7453223274187839537166) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110511187435657) (lf 3506477) (lf 9076743921558627172372) (lf 110511187435657)) (node (lf 837765199746654346) (lf 8043483061248158040088) (lf 9003083080138081812562) (lf 837765199746654346)) (node (lf 120410416455883) (lf 8043744278822639026216) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121098345) (lf 1071950180607967274) (lf 8121098345) (lf 8121098345))) (node (node (lf 927837191354310794) (lf 3539313) (lf 909817289648668698) (lf 927837191354310794)) (node (lf 8781442908838841073806) (lf 9298059816646293913624) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465225) (lf 7600896326860307644468) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 9224110701968642834440) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84628054252200188107194376) (lf 981891932425502760) (lf 8781559996377811468324) (lf 84628054252200188107194376)) (node (lf 8120639541) (lf 9150422815860589019164) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 945844441561317384) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204713140443) (lf 7453223273088327909388) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 270367) (lf 7895918111459421437968) (lf 945849387216158762) (lf 270367)) (node (lf 2089151) (lf 9298059819944828796958) (lf 2089151) (lf 2089151)) (node (lf 14832853205) (lf 10805755926) (lf 14832853205) (lf 14832853205)) (node (lf 3227907) (lf 134149948997646) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2885902347) (lf 3547567) (lf 7305649325995941199894) (lf 2885902347)) (node (lf 90673421238059478307602444) (lf 9297870665461944008728) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 7600869300864496861228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 16375619700) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559497) (lf 3277179) (lf 13556596762) (lf 114910844559497)) (node (lf 11879702673) (lf 7379409283991684235292) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 9371900851529957670964) (lf 16174948497) (lf 16174948497)) (node (lf 8389566549) (lf 137448081276936) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738724379) (lf 981891933230809140) (lf 7305676356389798494246) (lf 50031738724379)) (node (lf 67624059232283) (lf 8043708243428550230044) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973286937) (lf 891801246301208588) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419804) (lf 891789699013197836) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 98967590600869) (lf 7379472327789397770256) (lf 134153975529546) (lf 98967590600869)) (node (lf 2105535) (lf 7379472340983537303592) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 108862456250394) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 7748308132271480815636) (lf 3244301) (lf 3244301)))) (node (node (node (lf 42333143965709) (lf 3391821) (lf 93468555034646) (lf 42333143965709)) (node (lf 130304812884109) (lf 6641602569237720039448) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523106831) (lf 9371864818334892130348) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080994218401956012) (lf 1108000967859552338) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46732801187861) (lf 3539327) (lf 7305658340891777351716) (lf 46732801187861)) (node (lf 11363716799950966136852) (lf 7895963154052764991516) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102762974726248130400632852) (lf 9371864833728054919240) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672215) (lf 1071931485487693832) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 51129237069837) (lf 5829855753602429288464) (lf 8781541983078813581350) (lf 51129237069837)) (node (lf 4094124061) (lf 8043537107742221467678) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905947) (lf 891801246435426318) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827243729007) (lf 6051207674188580175886) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1384489) (lf 7822230214356251344912) (lf 135255768875116) (lf 1384489)) (node (lf 1468220762757857351) (lf 7600869298665473605672) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056857) (lf 891802890870751265) (lf 1056857) (lf 1056857)) (node (lf 3408153) (lf 7305649324896429572116) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1122313) (lf 3326247) (lf 134150351650836) (lf 1122313)) (node (lf 828755251310133384) (lf 9298113855443775946768) (lf 1062960569982451786) (lf 828755251310133384)) (node (lf 12101532535098593320968) (lf 8043699242826365239336) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 958569) (lf 1062940782329954342) (lf 958569) (lf 958569))) (node (node (lf 43432789794827) (lf 3514795) (lf 9002920917566147346454) (lf 43432789794827)) (node (lf 131403519221927) (lf 7600869289869380583448) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717199) (lf 7600959373956556062766) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407411798191) (lf 7453160220494521352200) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 10671562903) (lf 954870333855924252) (lf 130852890460196) (lf 10671562903)) (node (lf 1564839) (lf 7379508363183486566428) (lf 1564839) (lf 1564839)) (node (lf 47834326425623) (lf 725160912994074632) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812229816) (lf 9076473701182937939980) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52231030431771) (lf 7379400270195359711248) (lf 135251339690026) (lf 52231030431771)) (node (lf 4228341807) (lf 7896044219945569435678) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967331868874) (lf 10805739540) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105473) (lf 9002749776382260445198) (lf 2105473) (lf 2105473)))) (node (node (node (lf 109961364504713) (lf 3391797) (lf 9076870022348193775636) (lf 109961364504713)) (node (lf 1053944579064422538) (lf 6346391613663047041048) (lf 1071986461069115496) (lf 1053944579064422538)) (node (lf 120410416439435) (lf 9371927866530652176424) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642313) (lf 13288874054) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361898505) (lf 3309943) (lf 1071946878649925658) (lf 44531361898505)) (node (lf 1450033) (lf 8043708241229526974488) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 7527172400960118521908) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107217) (lf 93467615510536) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715094446217) (lf 954870334929666092) (lf 8707809048879858073636) (lf 101715094446217)) (node (lf 1515701) (lf 7600959364060951412764) (lf 1515701) (lf 1515701)) (node (lf 8191327264458147414166) (lf 725157614727577612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578791643) (lf 93467883945996) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1319071) (lf 6641584550441164013584) (lf 111063962566726) (lf 1319071)) (node (lf 516153) (lf 8043708244528061857822) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 88520753217558) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 909805197034340366) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476770955) (lf 3260743) (lf 8707601875600417259542) (lf 11476770955)) (node (lf 103915460059301) (lf 6641584554839210524696) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629963) (lf 7527109346167288709164) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930637) (lf 909835987185123398) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675923) (lf 3391869) (lf 15972810778) (lf 1543675923)) (node (lf 16174686381) (lf 7895918118056491204636) (lf 16174686381) (lf 16174686381)) (node (lf 1522263958689046546) (lf 8855337977568157040698) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 139104933028021) (lf 8781541966586139164680) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50031738740763) (lf 918844288233209928) (lf 108862791794726) (lf 50031738740763)) (node (lf 11585104751533025091626) (lf 8043744272225569259548) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16711885015) (lf 88520082128908) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792886373586534460) (lf 8707773006888699510796) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12081004709) (lf 7895981161854204739600) (lf 129756465823826) (lf 12081004709)) (node (lf 2105533) (lf 7895981175048344272936) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 130852689133594) (lf 14967070927) (lf 14967070927)) (node (lf 3293455) (lf 9076473705580984451092) (lf 3293455) (lf 3293455)))) (node (node (node (lf 42334217805837) (lf 3539279) (lf 108861718052886) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 7822194189957278826520) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104534031) (lf 9371873825534146887724) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826572574799) (lf 1108015261510713452) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516339658901) (lf 900827137522073616) (lf 8781397866791225835556) (lf 99516339658901)) (node (lf 16443187381) (lf 6420241642551826022428) (lf 16443187381) (lf 16443187381)) (node (lf 119311307530389) (lf 9298113886230101524552) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130775) (lf 9003083039456151584776) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280084) (lf 6641512492847125954576) (lf 9224281855247157641254) (lf 85837127663781805736280084)) (node (lf 8389107765) (lf 7379472335485979164702) (lf 8389107765) (lf 8389107765)) (node (lf 50033349713947) (lf 1062938032275816462) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186634747998) (lf 675618016410648590) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 31338833174537) (lf 7527109330774125920272) (lf 137454926381166) (lf 31338833174537)) (node (lf 118211393167559) (lf 7527109343968265453608) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 945846092506480676) (lf 1827033) (lf 1827033)) (node (lf 3522841) (lf 8781388850795878055956) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155653) (lf 3326235) (lf 747678908983590932) (lf 155653)) (node (lf 89464347826477860678565896) (lf 7600959357463881646096) (lf 909835983359918150) (lf 89464347826477860678565896)) (node (lf 963883583378350274) (lf 7600959370658021179432) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1810593) (lf 1125990077601628196) (lf 1810593) (lf 1810593))) (node (node (lf 112710479093899) (lf 3342675) (lf 130851950936086) (lf 112710479093899)) (node (lf 25841409253391) (lf 7379481339386699038744) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 7379508373079091216430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740299874350) (lf 76974940848136) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 116558702772373) (lf 878294296514854936) (lf 7453250307880231714852) (lf 116558702772373)) (node (lf 16443154597) (lf 7822194192156302082076) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206549) (lf 9371900865823608832078) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144050661371723990) (lf 6051171644292049518604) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 846764701413179532) (lf 7822104113566684741648) (lf 1071947978162110502) (lf 846764701413179532)) (node (lf 12685107373) (lf 7379481342685233922078) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 725162013311025172) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578889967) (lf 738668406630465550) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 22541666230281) (lf 3260715) (lf 909808495569223700) (lf 22541666230281)) (node (lf 10994520702001000833034) (lf 6420169582758764707864) (lf 9076870052035007725642) (lf 10994520702001000833034)) (node (lf 972891882211819656) (lf 8855364989270316662824) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577847527) (lf 11409825834) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961593105864873598986) (lf 3285391) (lf 1107967979624923158) (lf 9961593105864873598986)) (node (lf 105015105904783) (lf 8043618169236979400728) (lf 105015105904783) (lf 105015105904783)) (node (lf 8191291231262545068174) (lf 9150485876150976970798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 74773770223624) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1253401) (lf 963877533244899358) (lf 7748524313849688014884) (lf 1253401)) (node (lf 2023575) (lf 9371756723147742019612) (lf 2023575) (lf 2023575)) (node (lf 135804250415315) (lf 738665114336788488) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979451) (lf 909804095509053452) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 122606218043535) (lf 9150287701274697891856) (lf 9224263843047671382058) (lf 122606218043535)) (node (lf 8523341855) (lf 9371783745845017919518) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 945844442366623764) (lf 6241869853) (lf 6241869853)) (node (lf 2105599) (lf 747675610448707598) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1006739467) (lf 3350935) (lf 82470351618070) (lf 1006739467)) (node (lf 24741897609229) (lf 7526983234382605828120) (lf 9224480053213180903534) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 7600842279266732589100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 852001) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724190736521) (lf 3449251) (lf 909818389160312858) (lf 79724190736521)) (node (lf 3288703017) (lf 8855401009271242670104) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 7600977391653600460852) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731607728) (lf 111059801817096) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 17044376608787) (lf 954870335063883822) (lf 1071946878650482724) (lf 17044376608787)) (node (lf 12416622745) (lf 9150485866255372320796) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 738667307118895116) (lf 1777753) (lf 1777753)) (node (lf 1144052860663316666) (lf 115458116829196) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 29140078370853) (lf 7895963147455695224848) (lf 134153707094086) (lf 29140078370853)) (node (lf 1056825) (lf 8855419026968287068190) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 1107974029086474262) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 9003074035555431710734) (lf 3482023) (lf 3482023)))) (node (node (node (lf 909820592747806859) (lf 3457353) (lf 91269531746326) (lf 909820592747806859)) (node (lf 130303739125901) (lf 7895963151853741735960) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472298815690) (lf 7527172396562072010796) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104127639757) (lf 1098987171535028294) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5570256915) (lf 3539325) (lf 945864778902454298) (lf 5570256915)) (node (lf 1532085) (lf 9371657643955939688476) (lf 1532085) (lf 1532085)) (node (lf 117661972979906) (lf 8043708259921224646714) (lf 117661972979906) (lf 117661972979906)) (node (lf 136355885252788) (lf 9076707886164538376200) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 85232590957988797898440714) (lf 981896882039767116) (lf 130853024677926) (lf 85232590957988797898440714)) (node (lf 12819325099) (lf 9298275991627431346204) (lf 12819325099) (lf 12819325099)) (node (lf 16711885001) (lf 725162012908371982) (lf 16711885001) (lf 16711885001)) (node (lf 139104664527069) (lf 8781596011980690964492) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 19730333735) (lf 7527055287578597376016) (lf 15838576744) (lf 19730333735)) (node (lf 2105521) (lf 7527055300772736909352) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 765702099425329185) (lf 14967038111) (lf 14967038111)) (node (lf 3277077) (lf 1062930883167862804) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1589386) (lf 3490077) (lf 9224137730163476873236) (lf 1589386)) (node (lf 97318121824393) (lf 7600977371862391160848) (lf 9224281872839343685702) (lf 97318121824393)) (node (lf 1646665) (lf 8855337967672552390696) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 11140382753) (lf 1712289) (lf 1712289))) (node (node (lf 918828891648401546) (lf 3391835) (lf 7453376400973216923670) (lf 918828891648401546)) (node (lf 61026049777679) (lf 7895990173451506008088) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967751) (lf 8043591159733843034158) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192058063) (lf 6051198663690790535176) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 954870333587488792) (lf 9076563786369625047076) (lf 1237015)) (node (lf 103915996881045) (lf 6641611578635998052380) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364884) (lf 88520216551438) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445145505848) (lf 666609712409772044) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615890572) (lf 9371630615761105649680) (lf 108863060230186) (lf 8117414157133615890572)) (node (lf 12685058205) (lf 6862999530218191224862) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356819) (lf 1157515274120101908) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578824383) (lf 1125977980355690510) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9740205152083120300036) (lf 3391789) (lf 9224281845351552991252) (lf 9740205152083120300036)) (node (lf 1342104577880973322) (lf 7600761203478323494936) (lf 1098993765584797778) (lf 1342104577880973322)) (node (lf 1486230763086635018) (lf 8043735271623384268840) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16577781927) (lf 945849391041364010) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394321764490) (lf 3457393) (lf 9224480004834669281302) (lf 927828394321764490)) (node (lf 131403384938639) (lf 7896107267041817853976) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 8043744282121173909550) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762097385646) (lf 7748371176069194350600) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 48929945329673) (lf 900827139132686376) (lf 9002902910864219226148) (lf 48929945329673)) (node (lf 1515577) (lf 7822257242551085383708) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 10805641224) (lf 122609976631447) (lf 122609976631447)) (node (lf 1702428837122097210) (lf 6272631652368769122316) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 999903581619609742) (lf 6862900443329807499280) (lf 8781559999676346351658) (lf 999903581619609742)) (node (lf 17114325179) (lf 7896107270340352737310) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 738678859641421846) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 115458251046926) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1812062219) (lf 3473729) (lf 6125057705276382412822) (lf 1812062219)) (node (lf 59926403915789) (lf 8043492068447412797464) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 6862999537914772619308) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 15973228654) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559503) (lf 3187075) (lf 1107978974740693018) (lf 114910844559503)) (node (lf 7583703057) (lf 6420178592157042720796) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 7822347327737772490804) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 130851011411976) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 32437539397651) (lf 918841538447507508) (lf 9224434976534976888868) (lf 32437539397651)) (node (lf 16711622809) (lf 8043699236229295472668) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 765700456734605324) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084845) (lf 134149814779916) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3020201989) (lf 6420241635954756255760) (lf 13556842570) (lf 3020201989)) (node (lf 1564857) (lf 9372026940224896368670) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 93469293232154) (lf 8523604059) (lf 8523604059)) (node (lf 3211529) (lf 82473304375316) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42333143932939) (lf 3260747) (lf 747680008495218710) (lf 42333143932939)) (node (lf 103915460010125) (lf 9297915701458217795608) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 9371846803936382615596) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 945866981079924810) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46731190542357) (lf 3441023) (lf 1098989367538040858) (lf 46731190542357)) (node (lf 64325255864357) (lf 7527028272577902870556) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972369429) (lf 9150566947541339553850) (lf 48933972369429) (lf 48933972369429)) (node (lf 205616728432726) (lf 9076743914961557405704) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 33537051025429) (lf 981902379597906006) (lf 7453376409769309945894) (lf 33537051025429)) (node (lf 1548349) (lf 7527028273677414498334) (lf 1548349) (lf 1548349)) (node (lf 51133398212635) (lf 765700456868823054) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513899808129212) (lf 6051198666989325418510) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15503532199) (lf 9371729694952907980816) (lf 16778215528) (lf 15503532199)) (node (lf 1728707) (lf 8043564134837543878696) (lf 1728707) (lf 1728707)) (node (lf 778329) (lf 11007172644) (lf 778329) (lf 778329)) (node (lf 3293463) (lf 6125057704176870785044) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1409392645) (lf 3227943) (lf 9932963860) (lf 1409392645)) (node (lf 6789194545579406164104) (lf 7896134284241535614992) (lf 1071965570348154950) (lf 6789194545579406164104)) (node (lf 48933166964745) (lf 7600977385056530694184) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 945847192018108454) (lf 1925315) (lf 1925315))) (node (node (lf 25840603766799) (lf 3440993) (lf 7748542320551616135190) (lf 25840603766799)) (node (lf 97318524510351) (lf 9371729699350954491928) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 9297996778346138517550) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507191861423) (lf 7453151213295266594824) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10256777031044749778962) (lf 878296495806578716) (lf 115459727441956) (lf 10256777031044749778962)) (node (lf 1515687) (lf 7600842270470639566876) (lf 1515687) (lf 1515687)) (node (lf 48934106587159) (lf 137449759055994) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775325369) (lf 8781316788803793485836) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 52228882915351) (lf 6420169578360718196752) (lf 129753781469226) (lf 52228882915351)) (node (lf 16980091037) (lf 7527109338470707314718) (lf 16980091037) (lf 16980091037)) (node (lf 1126021967399051474) (lf 765700457271476244) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881521099733975230) (lf 738668411193950222) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261177481) (lf 3359023) (lf 9224317874148572020756) (lf 110512261177481)) (node (lf 1053944579064430763) (lf 8855139800492854706200) (lf 9076870056433054236754) (lf 1053944579064430763)) (node (lf 129206509478091) (lf 8855401018067335692328) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584161865) (lf 1107978977626996778) (lf 7584161865) (lf 7584161865))) (node (node (lf 1187857) (lf 3211639) (lf 945846087204503578) (lf 1187857)) (node (lf 8781505959783715651726) (lf 9371846792941266337816) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465169) (lf 7822257255745224917044) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 91268592222216) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 84122774184073) (lf 1144021519011135528) (lf 9076707901557701165092) (lf 84122774184073)) (node (lf 3825541145) (lf 9297996768450533867548) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 74773770280968) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204713140411) (lf 7748371178268217606156) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 270365) (lf 8043492064049366286352) (lf 1071950177185366058) (lf 270365)) (node (lf 12819226783) (lf 7600977379558972555294) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 891801246972297238) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 135249460641806) (lf 3260675) (lf 3260675)))) (node (node (node (lf 5033385995) (lf 3162439) (lf 7453223278585886048278) (lf 5033385995)) (node (lf 97318390292645) (lf 9371657641756916432920) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124504285802504204) (lf 7822230229749414133804) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9224444023324234301610) (lf 17248977012) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7674638256168252850316) (lf 3309947) (lf 14093533210) (lf 7674638256168252850316)) (node (lf 16174686383) (lf 7526983236581629083676) (lf 16174686383) (lf 16174686383)) (node (lf 8855378520966094717072) (lf 9371909858729212428340) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727329169461) (lf 7453376393276635529224) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 32437673615379) (lf 1144021519816441908) (lf 7453250308979743342630) (lf 32437673615379)) (node (lf 34638576050203) (lf 9371873816738053865500) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901657) (lf 909815644810723340) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419772) (lf 8707754992490189996044) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 98967590600869) (lf 7527046280379342618640) (lf 135253487173706) (lf 98967590600869)) (node (lf 1548473) (lf 7527046293573482151976) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 111061479538714) (lf 8523604047) (lf 8523604047)) (node (lf 3293453) (lf 675621314945531924) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42334217707533) (lf 3457357) (lf 7453250300183650320406) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 7379472332187444281368) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232104534087) (lf 7822347323339725979692) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135037413930401964) (lf 130852689133672) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 83417800140907063963435012) (lf 878285499884830736) (lf 7453232293481722200100) (lf 83417800140907063963435012)) (node (lf 93091568025198314593222676) (lf 8043537106642709839900) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262509879316) (lf 8855365006862502707272) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114800375) (lf 1107960283043528712) (lf 17114800375) (lf 17114800375))) (node (node (lf 51131384569883) (lf 6198790635077291409424) (lf 9076689888258703278118) (lf 51131384569883)) (node (lf 8389107771) (lf 9150341752166807830558) (lf 8389107771) (lf 8389107771)) (node (lf 52232909840411) (lf 909815644944941070) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827243728959) (lf 6272568603073497448462) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 22542605918217) (lf 7896017190651223769104) (lf 137454792163436) (lf 22542605918217)) (node (lf 179225630408775) (lf 7822230227550390878248) (lf 179225630408775) (lf 179225630408775)) (node (lf 729121) (lf 891802896977936420) (lf 729121) (lf 729121)) (node (lf 3424537) (lf 7453223277486374420500) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 13745036271621) (lf 3424553) (lf 135249863294996) (lf 13745036271621)) (node (lf 828759099802173576) (lf 8043744265628499492880) (lf 1071967769371410506) (lf 828759099802173576)) (node (lf 114912455614601) (lf 9371864816135868874792) (lf 114912455614601) (lf 114912455614601)) (node (lf 860197) (lf 1071947981584711718) (lf 860197) (lf 860197))) (node (node (lf 43433863667727) (lf 3539297) (lf 9076707893861119770646) (lf 43433863667727)) (node (lf 131403519221903) (lf 7822230218754297856024) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491847) (lf 7822320302841473335342) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773452495) (lf 675614717875765256) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 118208171548823) (lf 981891931620196380) (lf 134151425392676) (lf 118208171548823)) (node (lf 1564823) (lf 7527082315773431414812) (lf 1564823) (lf 1564823)) (node (lf 65426781003799) (lf 725162012505718792) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410315055288) (lf 738667307118837772) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 34636696838159) (lf 7600761199080276983824) (lf 137450362978346) (lf 34636696838159)) (node (lf 4228341791) (lf 8043618172535514284062) (lf 4228341791) (lf 4228341791)) (node (lf 1810525) (lf 17248190484) (lf 1810525) (lf 1810525)) (node (lf 1056895) (lf 9076536752677232869390) (lf 1056895) (lf 1056895)))) (node (node (node (lf 109962438246537) (lf 3424565) (lf 9224443974938138624020) (lf 109962438246537)) (node (lf 1417261) (lf 6420178589958019465240) (lf 1099009158747635816) (lf 1417261)) (node (lf 129207314768011) (lf 9298239969427482083368) (lf 129207314768011) (lf 129207314768011)) (node (lf 66528037642281) (lf 13557309514) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361882121) (lf 3342711) (lf 1107975676205760538) (lf 44531361882121)) (node (lf 3288719405) (lf 8855364980474223640600) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 7600959377255090946100) (lf 5436416017) (lf 5436416017)) (node (lf 132507192107185) (lf 7453250292487068925960) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6789122479188201341064) (lf 981891932693938220) (lf 9002956954059747770404) (lf 6789122479188201341064)) (node (lf 1515689) (lf 7822320292945868685340) (lf 1515689) (lf 1515689)) (node (lf 9076798002144061571222) (lf 725160913262510092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578660539) (lf 7305676342096147333132) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319069) (lf 7379454313390888255504) (lf 115462009143366) (lf 1319069)) (node (lf 516145) (lf 9298086841542593069086) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 141297311350806) (lf 16980353237) (lf 16980353237)) (node (lf 3326211) (lf 945833994053369870) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13624254603) (lf 3293511) (lf 8781388851895389683734) (lf 13624254603)) (node (lf 95119232770189) (lf 7379454317788934766616) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 7600896322462261133356) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930605) (lf 945864784204152902) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1812111379) (lf 3416479) (lf 16375513114) (lf 1812111379)) (node (lf 11879653521) (lf 8043492070646436053020) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157712302098) (lf 7600977394952135344186) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 136905641074869) (lf 9002902895471056437256) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738707987) (lf 954873085252239432) (lf 111061815083046) (lf 50031738707987)) (node (lf 11585104751533025091610) (lf 8855419025868775440412) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384921) (lf 1062926485121409036) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245805) (lf 8781559983183671934988) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1368103) (lf 8043555114444149587984) (lf 130855977467986) (lf 1368103)) (node (lf 1515697) (lf 8043555127638289121320) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 134151224066074) (lf 17114587355) (lf 17114587355)) (node (lf 3440913) (lf 738671705165348884) (lf 3440913) (lf 3440913)))) (node (node (node (lf 80999653353768227677749252) (lf 3195219) (lf 111060741341206) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 7895981166252251250712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197556239) (lf 9371900847131911159852) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 1126029660020228204) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525703317) (lf 918841536031588368) (lf 9002758795676143108132) (lf 117108525703317)) (node (lf 12685058213) (lf 6641602571436743295004) (lf 12685058213) (lf 12685058213)) (node (lf 134705007206611) (lf 9371900862525073948744) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310323415) (lf 9076870015751124008968) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 85837127663781805736280076) (lf 6862873421732043227152) (lf 945847188192903206) (lf 85837127663781805736280076)) (node (lf 4094009373) (lf 7527046288075924013086) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694811) (lf 1071945231530573838) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186634747966) (lf 8781325797102559870990) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 57727112241161) (lf 7600896307069098344464) (lf 135256305746036) (lf 57727112241161)) (node (lf 127007486189767) (lf 7600896320263237877800) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827025) (lf 90166933094433) (lf 1827025) (lf 1827025)) (node (lf 3195163) (lf 9076536755975767752724) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155659) (lf 3391773) (lf 93468420816916) (lf 155659)) (node (lf 97318121824421) (lf 7822320286348798918672) (lf 8781560015069509140550) (lf 97318121824421)) (node (lf 1035941177416278210) (lf 7822320299542938452008) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1777873) (lf 1157562554194542628) (lf 1777873) (lf 1777873))) (node (node (lf 112711552966797) (lf 3391829) (lf 134150485868566) (lf 112711552966797)) (node (lf 61026049810471) (lf 7527055291976643887128) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300615) (lf 7527082325669036064814) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735787) (lf 630578721601978376) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116560313385109) (lf 878297595049787416) (lf 7748398213060121411620) (lf 116560313385109)) (node (lf 16443154581) (lf 8043555121041219354652) (lf 16443154581) (lf 16443154581)) (node (lf 1098999269854716114) (lf 9150548947436481200212) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2039929) (lf 6272532573176966791180) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489035404) (lf 7895891089861657165840) (lf 1107976775717945382) (lf 990879889489035404)) (node (lf 12685107357) (lf 7600842271570151194654) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 88520618360852) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889951) (lf 78072305106958) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 40133852274697) (lf 3309867) (lf 8781559987581718446100) (lf 40133852274697)) (node (lf 1342104577880981547) (lf 6862891440528599253016) (lf 9224480033421971603530) (lf 1342104577880981547)) (node (lf 118761216090248) (lf 9298086847040151207976) (lf 118761216090248) (lf 118761216090248)) (node (lf 16040911047) (lf 891806195512819754) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387275) (lf 3309935) (lf 9003074039953478221846) (lf 96216999387275)) (node (lf 131404458746027) (lf 7527172385566955733016) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781587041621250719886) (lf 7822338317239982850094) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372026984762366017710) (lf 1098953083653931016) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13745439023113) (lf 981891931754414110) (lf 891802893152731172) (lf 13745439023113)) (node (lf 16577454247) (lf 7379535384781250838556) (lf 16577454247) (lf 16577454247)) (node (lf 119311441748119) (lf 747672307484598280) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727731871803) (lf 76972793479180) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 855771900802154638) (lf 9371648630159615164432) (lf 7748542331546732412970) (lf 855771900802154638)) (node (lf 1564859) (lf 7527172388865490616350) (lf 1564859) (lf 1564859)) (node (lf 6241820749) (lf 1071945231933227028) (lf 6241820749) (lf 6241820749)) (node (lf 2105597) (lf 93468018163726) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1812045835) (lf 3375425) (lf 1062931982679490582) (lf 1812045835)) (node (lf 59926403964965) (lf 7600770210677578252312) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 7822203208151649861676) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1319016) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015053) (lf 3473785) (lf 945847186716147738) (lf 97316511015053)) (node (lf 3288702993) (lf 9298239960631389061144) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 7822338320538517733428) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011597390000) (lf 115457848393736) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 17044376608779) (lf 963877534318641198) (lf 1107975676206317604) (lf 17044376608779)) (node (lf 16711622837) (lf 9298059818845317169180) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 738678858970333196) (lf 5973401685) (lf 5973401685)) (node (lf 1135045110511911098) (lf 9396092940) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 24741763391493) (lf 8043537100045640073232) (lf 135253218738246) (lf 24741763391493)) (node (lf 1056817) (lf 9150566932148176764958) (lf 1056817) (lf 1056817)) (node (lf 1826911) (lf 90170758299674) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 6051207677487115059220) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155085) (lf 3490121) (lf 7305658333195195957270) (lf 1155085)) (node (lf 97318390243469) (lf 8043537104443686584344) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 7600959372857044434988) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104396091597) (lf 1107994370789785670) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1220629) (lf 3359103) (lf 108858631045146) (lf 1220629)) (node (lf 1523892) (lf 6346436651858344083484) (lf 1523892) (lf 1523892)) (node (lf 119860996235458) (lf 8043735281518988918842) (lf 119860996235458) (lf 119860996235458)) (node (lf 138554908508340) (lf 9224281838754483224584) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 85232590957989897410068490) (lf 963883583041880142) (lf 134151559610406) (lf 85232590957989897410068490)) (node (lf 16845889723) (lf 6346436652957855711262) (lf 16845889723) (lf 16845889723)) (node (lf 14564270233) (lf 88520215707662) (lf 14564270233) (lf 14564270233)) (node (lf 139104664527037) (lf 9076743917160580661260) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 19730382887) (lf 7600842263873569800208) (lf 15972810856) (lf 19730382887)) (node (lf 9445588753034933305504) (lf 7600842277067709333544) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 765702107411333156) (lf 17114587343) (lf 17114587343)) (node (lf 3211543) (lf 1071938082556821524) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 872488965) (lf 3359007) (lf 108861583835156) (lf 872488965)) (node (lf 101716168335497) (lf 8043699229632225706000) (lf 945864780378947654) (lf 101716168335497)) (node (lf 57729796874311) (lf 9150485872852442087464) (lf 57729796874311) (lf 57729796874311)) (node (lf 9445732885817342951584) (lf 11141390374) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 918828892453707914) (lf 3318163) (lf 7748524306153106620438) (lf 918828892453707914)) (node (lf 91277957943850287122169870) (lf 8043564126041450856472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 9371756733043346669614) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058031) (lf 6124985639985762959368) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47830433718291) (lf 981891931351760920) (lf 9224137738959569895460) (lf 47830433718291)) (node (lf 134702859460773) (lf 6862972507520915324956) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269854716052) (lf 88520619204628) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 113643749955257345633878072) (lf 6051198665889813790732) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1302559) (lf 5829873768000938803216) (lf 111062083518506) (lf 1302559)) (node (lf 16980091061) (lf 7379508364282998194206) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 747686058761961492) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204310388927) (lf 90169483231246) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 9740205152083657170948) (lf 3440941) (lf 945837292588253204) (lf 9740205152083657170948)) (node (lf 102816082665643) (lf 7822122132363240767512) (lf 1108000964973756498) (lf 102816082665643)) (node (lf 1486237360156401674) (lf 9298113868637915480104) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 15503777959) (lf 93469293740074) (lf 15503777959) (lf 15503777959))) (node (node (lf 927837190414786698) (lf 3482023) (lf 765702099425329178) (lf 927837190414786698)) (node (lf 7010555477762724118670) (lf 8855337958876459368472) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 7379535397975390371892) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 8781388844198808289288) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84628054252200188107210772) (lf 918841537642201128) (lf 9076689887159191650340) (lf 84628054252200188107210772)) (node (lf 3825639465) (lf 8043618171436002656284) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 891801246032773128) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702429936633724986) (lf 90169349013516) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 8191210140627843072142) (lf 7379409277394614468624) (lf 9076707904856236048426) (lf 8191210140627843072142)) (node (lf 1564847) (lf 8043681222930297585694) (lf 1564847) (lf 1564847)) (node (lf 6241755165) (lf 747686058896179222) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 9530310670) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2885804043) (lf 3506497) (lf 6272631657866327261206) (lf 2885804043)) (node (lf 90671650296583557193433100) (lf 8855148807692109463576) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124504285802504266) (lf 7379508371979579588652) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846250187) (lf 16375513121) (lf 16846250187) (lf 16846250187))) (node (node (lf 97316510998665) (lf 3219847) (lf 1125993373518610458) (lf 97316510998665)) (node (lf 11879702701) (lf 6641539521041959993372) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 8043708256622689763380) (lf 16174948553) (lf 16174948553)) (node (lf 8121131093) (lf 134149546344456) (lf 8121131093) (lf 8121131093))) (node (node (lf 50029725442067) (lf 954870335466537012) (lf 9224443983734231646244) (lf 50029725442067)) (node (lf 1531963) (lf 9371864809538799108124) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 10805673996) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084797) (lf 135249326424076) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3557072901) (lf 6641602564839673528336) (lf 129755928952906) (lf 3557072901)) (node (lf 1564849) (lf 6420241649148895789096) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 1318938) (lf 6376087583) (lf 6376087583)) (node (lf 3293449) (lf 7305586274501646270484) (lf 3293449) (lf 3293449)))) (node (node (node (lf 15944059559941) (lf 3293515) (lf 9002758787979561713686) (lf 15944059559941)) (node (lf 130304812884133) (lf 9371702677753190219800) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028331806795) (lf 7600977387255553949740) (lf 61028331806795) (lf 61028331806795)) (node (lf 1135039063399416012) (lf 111061479784522) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 46732801155093) (lf 3473791) (lf 6272640672762163413028) (lf 46732801155093)) (node (lf 33538661720085) (lf 7600815248872875294748) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135158293) (lf 9298140900131284402234) (lf 64327135158293) (lf 64327135158293)) (node (lf 205617131085910) (lf 9224317867551502254088) (lf 205617131085910) (lf 205617131085910))) (node (node (lf 51129237069845) (lf 1080983770423492698) (lf 7748524314949199642662) (lf 51129237069845)) (node (lf 4094124085) (lf 7600815249972386922526) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978075) (lf 10805690382) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872510601273245884) (lf 81373390077966) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15503581351) (lf 7379508356586416799760) (lf 130857722298476) (lf 15503581351)) (node (lf 1630279) (lf 7379508369780556333096) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 11006910500) (lf 778321) (lf 778321)) (node (lf 3326231) (lf 6272631656766815633428) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 2483134469) (lf 3260711) (lf 129752305074196) (lf 2483134469)) (node (lf 828759099802173604) (lf 8043708236831480463376) (lf 945866979402203210) (lf 828759099802173604)) (node (lf 57729259986953) (lf 7822338313941447966760) (lf 57729259986953) (lf 57729259986953)) (node (lf 15705358530) (lf 91266444738593) (lf 15705358530) (lf 15705358530))) (node (node (lf 43432789811215) (lf 3473761) (lf 909809595080851478) (lf 43432789811215)) (node (lf 131403519221931) (lf 7379508360984463310872) (lf 131403519221931) (lf 131403519221931)) (node (lf 131406606491851) (lf 9371783754641110941742) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203773485263) (lf 666607518621007880) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1252047977019793426) (lf 878300893853155356) (lf 11006705700) (lf 1252047977019793426)) (node (lf 1515671) (lf 8043564128240474112028) (lf 1515671) (lf 1515671)) (node (lf 52232641470487) (lf 725156514947497992) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058410315284696) (lf 9076464693983683182604) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 34636696870927) (lf 6641530507245635469328) (lf 130853293113386) (lf 34636696870927)) (node (lf 9298010295745849426076) (lf 7600896314765679738910) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1126021967399051466) (lf 1157518572655034388) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9445881521099197104318) (lf 8707601871202370748430) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 110512261243017) (lf 3506479) (lf 1125981278891212820) (lf 110512261243017)) (node (lf 1053937981860438154) (lf 9297861658262689251352) (lf 9224444009022999085138) (lf 1053937981860438154)) (node (lf 113813212455051) (lf 9298122875837170237480) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584161833) (lf 1125993376136511530) (lf 7584161833) (lf 7584161833))) (node (node (lf 9346855575561) (lf 3252619) (lf 90166933094426) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 9371864807339775852568) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448841) (lf 8043618184630142189620) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991730552880) (lf 7748380183268449107976) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 101715094462613) (lf 878300894926897196) (lf 9224281854147646013476) (lf 101715094462613)) (node (lf 8120639529) (lf 9371783744745506291740) (lf 8120639529) (lf 8120639529)) (node (lf 135804116066455) (lf 88519813693448) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067163835) (lf 8781388846397831544844) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 270361) (lf 6346436645261274316816) (lf 1107978974741200938) (lf 270361)) (node (lf 17114325167) (lf 8043699237328807100446) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 909815645481811990) (lf 16980353243) (lf 16980353243)) (node (lf 3285391) (lf 137448483930126) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033517067) (lf 3211591) (lf 7748371183765775745046) (lf 5033517067)) (node (lf 97318390292621) (lf 6346436649659320827928) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 8043591158634331406380) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 16510099574) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850312) (lf 3342715) (lf 851994) (lf 7674638256168252850312)) (node (lf 11879686313) (lf 7600770212876601507868) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 9371927873127721943092) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 891787499989942280) (lf 7852433461) (lf 7852433461))) (node (node (lf 50029859659795) (lf 954870335869190202) (lf 765703203097755686) (lf 50029859659795)) (node (lf 67624193450011) (lf 8043735265026314502172) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384981) (lf 945844441829752844) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658288700) (lf 9002902897670079692812) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11544101029) (lf 7600833256674315042832) (lf 137452510462026) (lf 11544101029)) (node (lf 1548465) (lf 7600833269868454576168) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 115459526115354) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 8707538824106122330132) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42333143932933) (lf 3490125) (lf 765694407004733462) (lf 42333143932933)) (node (lf 8707709976289488486564) (lf 7527046284777389129752) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61028197556295) (lf 7896134299634698403884) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135039063399170220) (lf 135250735710312) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 83418980732527781374738436) (lf 878288798419763216) (lf 7748380198661611896868) (lf 83418980732527781374738436)) (node (lf 12416622757) (lf 9150341751067296202780) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230484) (lf 9371873840927309676616) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905775440087) (lf 9003074032256896827400) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 85835946946058649289785356) (lf 6346364587667236257808) (lf 7748542329347709157414) (lf 85835946946058649289785356)) (node (lf 4094074925) (lf 6420241643651337650206) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195803) (lf 945844441963970574) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243663455) (lf 82472901722126) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 57727112241189) (lf 8043591143241168617488) (lf 134156391448686) (lf 57727112241189)) (node (lf 179226167279687) (lf 7896017203845363302440) (lf 179226167279687) (lf 179226167279687)) (node (lf 106390194915959185433296928) (lf 909817295487451172) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473689) (lf 7748371182666264117268) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 22541129293829) (lf 3457321) (lf 137448886583316) (lf 22541129293829)) (node (lf 828759099802157192) (lf 5829873772398985314328) (lf 1098989367538286666) (lf 828759099802157192)) (node (lf 119310502125705) (lf 7822347321140702724136) (lf 119310502125705) (lf 119310502125705)) (node (lf 958573) (lf 1098969579348983846) (lf 958573) (lf 958573))) (node (node (lf 9961448981879765196810) (lf 3211631) (lf 945838392099880982) (lf 9961448981879765196810)) (node (lf 105015105904807) (lf 9371756720948718764056) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439662223) (lf 7896107279136445759534) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773452463) (lf 8781325793804024987656) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429659287) (lf 878297595452440606) (lf 135250937036836) (lf 14429659287)) (node (lf 2023615) (lf 7600869292068403839004) (lf 2023615) (lf 2023615)) (node (lf 65427317907479) (lf 88519813054472) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153058410180837560) (lf 765688905285713932) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 52228882882575) (lf 7822122127965194256400) (lf 7453376411968333201450) (lf 52228882882575)) (node (lf 8523341883) (lf 8855274911780210950174) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 891801246838079508) (lf 6241869909) (lf 6241869909)) (node (lf 1056893) (lf 9224110705267177717774) (lf 1056893) (lf 1056893)))) (node (node (node (lf 109962438312073) (lf 3359035) (lf 9224480003735157653524) (lf 109962438312073)) (node (lf 26941055131685) (lf 6641539518842936737816) (lf 1126030756914511976) (lf 26941055131685)) (node (lf 8634058124478226456770) (lf 6641611587432091074604) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129453998121) (lf 13557047370) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907429036952849072140) (lf 3375481) (lf 1125990074983677978) (lf 82209907429036952849072140)) (node (lf 3288719401) (lf 8043735262827291246616) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 7822320306140008218676) (lf 7583965201) (lf 7583965201)) (node (lf 132507057660081) (lf 765686710423339016) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7969822190145161576596) (lf 1144021519279570988) (lf 9076743930354720194596) (lf 7969822190145161576596)) (node (lf 1515673) (lf 7896107269240841109532) (lf 1515673) (lf 1515673)) (node (lf 9076770979996205891734) (lf 1157506477490077708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 138004481663163) (lf 7453250294686092181516) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1319065) (lf 7527028265980833103888) (lf 13288407110) (lf 1319065)) (node (lf 1056831) (lf 9371873817837565493278) (lf 1056831) (lf 1056831)) (node (lf 14832803997) (lf 1062938032812687382) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 8781596013080202592270) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476787339) (lf 3342663) (lf 9002749780780306956310) (lf 11476787339)) (node (lf 130303739125925) (lf 7527028270378879615000) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 7822257251347178405932) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 108862456528966) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5570207763) (lf 3441021) (lf 16509747226) (lf 5570207763)) (node (lf 16174686377) (lf 8855148809891132719132) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157846519826) (lf 7822338323837052616762) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 139104664330421) (lf 909801898499457032) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50031738707979) (lf 963880284506996808) (lf 115459861659686) (lf 50031738707979)) (node (lf 94905178124558541550600218) (lf 9150566931048665137180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 1071945231396356108) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245789) (lf 9002920912068589207564) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 161631296618535) (lf 9371720687753653223440) (lf 134154512400466) (lf 161631296618535)) (node (lf 1515681) (lf 9371720700947792756776) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 135250735710234) (lf 14967070879) (lf 14967070879)) (node (lf 3457297) (lf 765693303332225044) (lf 3457297) (lf 3457297)))) (node (node (node (lf 81000833945388945089052676) (lf 3227987) (lf 115458787917846) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 9371720692151699734552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104501263) (lf 8043744281021662281772) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856700463) (lf 1126030759531855982) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136316053) (lf 954870333050617872) (lf 9076545771971115532324) (lf 117110136316053)) (node (lf 12685058197) (lf 6862963500321660567580) (lf 12685058197) (lf 12685058197)) (node (lf 121510330785941) (lf 8043735291414593568844) (lf 121510330785941) (lf 121510330785941)) (node (lf 17114783975) (lf 9076897037348888281096) (lf 17114783975) (lf 17114783975))) (node (node (lf 85837127663781805736230924) (lf 7379382255796850196496) (lf 8781596026274342125606) (lf 85837127663781805736230924)) (node (lf 8389107757) (lf 8043555122140730982430) (lf 8389107757) (lf 8389107757)) (node (lf 67626072629275) (lf 1098966829294845966) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634616894) (lf 9002686725987477143566) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57727112224777) (lf 7896044212248988041232) (lf 137455329034356) (lf 57727112224777)) (node (lf 127008023060679) (lf 7822257249148155150376) (lf 127008023060679) (lf 127008023060679)) (node (lf 1826977) (lf 90170758856740) (lf 1826977) (lf 1826977)) (node (lf 3244315) (lf 6272640663966070390804) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 141838208024580) (lf 3440925) (lf 765693307493105684) (lf 141838208024580)) (node (lf 101716168335525) (lf 7896107262643771342864) (lf 9002920943954426413126) (lf 101716168335525)) (node (lf 1035945575462789314) (lf 7896107275837910876200) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2105561) (lf 765703206922960934) (lf 2105561) (lf 2105561))) (node (node (lf 774704907479523466) (lf 3424597) (lf 135249997512726) (lf 774704907479523466)) (node (lf 34637770743823) (lf 7600842268271616311320) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967755) (lf 7600869301964008489006) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090831) (lf 639585915622244360) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 116560313417877) (lf 878300893584719896) (lf 765702103586127908) (lf 116560313417877)) (node (lf 101716973625493) (lf 9297933718055750565916) (lf 101716973625493) (lf 101716973625493)) (node (lf 990910679573217428) (lf 9371927890719907987540) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 66528440393833) (lf 78074720927756) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 990895282853224596) (lf 8043465042451602014224) (lf 1125991174495862822) (lf 990895282853224596)) (node (lf 16980091067) (lf 8043564129339985739806) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139083) (lf 141297176494100) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578889919) (lf 1098956382188814350) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 40134926016521) (lf 3326251) (lf 9002920916466635718676) (lf 40134926016521)) (node (lf 1342097980676988938) (lf 7379400274593406222360) (lf 1062964968028962898) (lf 1342097980676988938)) (node (lf 1663051) (lf 9371873823335123632168) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 909820594022334506) (lf 16040911015) (lf 16040911015))) (node (node (lf 113809185431691) (lf 3342703) (lf 9076870023447705403414) (lf 113809185431691)) (node (lf 131403384971407) (lf 7600959361861928157208) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 8043708253324154880046) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855513644349823500462) (lf 90169080578056) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 31337759301641) (lf 878296496611885096) (lf 8707755005684329529380) (lf 31337759301641)) (node (lf 16577257623) (lf 7527109337371195686940) (lf 16577257623) (lf 16577257623)) (node (lf 119311441649815) (lf 747686057956655112) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827243499579) (lf 1098955282677186572) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 999887088878010510) (lf 6198817656675055681552) (lf 909820590197129258) (lf 999887088878010510)) (node (lf 12819325103) (lf 7600959365160463040542) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 1125988427461771284) (lf 8389369941) (lf 8389369941)) (node (lf 2105593) (lf 108861181181966) (lf 2105593) (lf 2105593)))) (node (node (node (lf 2885787659) (lf 3408193) (lf 1071939182068449302) (lf 2885787659)) (node (lf 33538124898317) (lf 7822131139562495524888) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388921869) (lf 8043564137036567134252) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846282987) (lf 2105448) (lf 16846282987) (lf 16846282987))) (node (node (lf 97316511015049) (lf 3506553) (lf 1125991174495322138) (lf 97316511015049)) (node (lf 3288670225) (lf 6198817663272125448220) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 8043699249423435006004) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 9127657480) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 981891932828155950) (lf 1125990074984235044) (lf 32437673631771)) (node (lf 12416524441) (lf 7600977378459460927516) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 1157515273583230988) (lf 5973401673) (lf 5973401673)) (node (lf 1144052309766652090) (lf 129751768203276) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 3020234789) (lf 9297915697060171284496) (lf 137452242026566) (lf 3020234789)) (node (lf 96718788214909369626001440) (lf 9298140884738121613342) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 141298250317850) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 6124994653782087483412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 15944059559947) (lf 3195211) (lf 7453232285785140805654) (lf 15944059559947)) (node (lf 130304007577765) (lf 8855193843688383250456) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 7822320301741961707564) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 1126008769299300422) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 15944596496389) (lf 3383707) (lf 1098987168514752538) (lf 15944596496389)) (node (lf 1482805) (lf 6862945485923151052828) (lf 1482805) (lf 1482805)) (node (lf 119861130453186) (lf 8043744288718243676218) (lf 119861130453186) (lf 119861130453186)) (node (lf 2023543) (lf 945830695518486536) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 963886881576763476) (lf 135251071254566) (lf 1286173)) (node (lf 16845856939) (lf 6420223629252828135454) (lf 16845856939) (lf 16845856939)) (node (lf 16711884953) (lf 738678859104550926) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345131196) (lf 1071933684510949388) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11745435815) (lf 7895990169053459496976) (lf 16375513192) (lf 11745435815)) (node (lf 1630403) (lf 7822203205952626606120) (lf 1630403) (lf 1630403)) (node (lf 14966972575) (lf 1157518573728776228) (lf 14966972575) (lf 14966972575)) (node (lf 3227927) (lf 1098959680723697684) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1409359877) (lf 3522847) (lf 111060607123476) (lf 1409359877)) (node (lf 97318121808009) (lf 9371864802941729341456) (lf 9002956972751445442630) (lf 97318121808009)) (node (lf 44535120453641) (lf 9298059825442386935848) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925351) (lf 891803996489564198) (lf 1925351) (lf 1925351))) (node (node (lf 918828892453732493) (lf 3375457) (lf 891795196571336726) (lf 918828892453732493)) (node (lf 91277957943850287122137102) (lf 9150368770466037219352) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439695047) (lf 7896044228741662457902) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735759) (lf 81372987424776) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 47830836387863) (lf 878288799225069596) (lf 108862657576996) (lf 47830836387863)) (node (lf 134702322458773) (lf 7379481341585722294300) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 91270270689318) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 6124985642184786214924) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 17044242358287) (lf 6198808649475800924176) (lf 115460130095146) (lf 17044242358287)) (node (lf 12684992669) (lf 7600869293167915466782) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 747678910661312532) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204310257855) (lf 7305649321597894688782) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 92919001391241) (lf 3457325) (lf 8781596016378737475604) (lf 92919001391241)) (node (lf 102815948431499) (lf 7895909108658213191704) (lf 1126015363751673938) (lf 102815948431499)) (node (lf 1486237360290619402) (lf 9371900844932887904296) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1108016365720617126) (lf 1062942981353209898) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 927837191354318991) (lf 3506545) (lf 11006148634) (lf 927837191354318991)) (node (lf 8781505959783715651750) (lf 9150485864056349065240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465229) (lf 7527109350565335220276) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 9076536749378697986056) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210760) (lf 954870334661230632) (lf 7748542328248197529636) (lf 84628054252200188107210760)) (node (lf 3825639449) (lf 8855274910680699322396) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 909815644542287880) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204713140459) (lf 7305649320498383061004) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1318945) (lf 7526983229984559317008) (lf 9224281857446180896810) (lf 1318945)) (node (lf 1564831) (lf 9150485867354883948574) (lf 1564831) (lf 1564831)) (node (lf 8389369885) (lf 765700457405693974) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 130851414065166) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033287691) (lf 3522881) (lf 90170020102166) (lf 5033287691)) (node (lf 90673421238059478307651596) (lf 9150296712871999160344) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249052440094493458444) (lf 7527082324569524437036) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846250155) (lf 16375881844) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697043081) (lf 3244411) (lf 13288128538) (lf 114908697043081)) (node (lf 11879702697) (lf 6862900449926877265948) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 9371873829932193398836) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 135249057988616) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50029725442059) (lf 963877534721294388) (lf 93469628776486) (lf 50029725442059)) (node (lf 33539064422427) (lf 7896134290838605381660) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973385241) (lf 9396297740) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366109) (lf 137448349712396) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99517413531813) (lf 6862963493724590800912) (lf 130855440597066) (lf 99517413531813)) (node (lf 1564833) (lf 6641602578033813061672) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 2105370) (lf 6376054863) (lf 6376054863)) (node (lf 3178765) (lf 7453160227091591118868) (lf 3178765) (lf 3178765)))) (node (node (node (lf 24740957921293) (lf 3342667) (lf 9076545764274534137878) (lf 24740957921293)) (node (lf 130303739076749) (lf 6420241640352802766872) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523139599) (lf 7822338316140471222316) (lf 44535523139599) (lf 44535523139599)) (node (lf 1135039063399415980) (lf 1071967772794011722) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 46731190509573) (lf 3506559) (lf 91270471270436) (lf 46731190509573)) (node (lf 64325524299813) (lf 7822176177757792567324) (lf 64325524299813) (lf 64325524299813)) (node (lf 12544200349672429731860) (lf 9371927876426256826426) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204444672231) (lf 1062924286098735112) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 33537051025421) (lf 5756068777307456864272) (lf 891803992664358950) (lf 33537051025421)) (node (lf 4094124077) (lf 7895963155152276619294) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905995) (lf 17248141326) (lf 52232909905995) (lf 52232909905995)) (node (lf 2089087) (lf 675618011176157198) (lf 2089087) (lf 2089087))) (node (node (lf 126455515512999) (lf 7527082309176361648144) (lf 134156257230956) (lf 126455515512999)) (node (lf 47834058006599) (lf 7527082322370501181480) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 17248321572) (lf 761945) (lf 761945)) (node (lf 3375385) (lf 90169885884436) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 2483200005) (lf 3309863) (lf 130851816718356) (lf 2483200005)) (node (lf 792726454291169416) (lf 7896161305839299887120) (lf 8781596046065551425610) (lf 792726454291169416)) (node (lf 12101460473106039095304) (lf 7896125290236420390952) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 893033) (lf 91270270484518) (lf 893033) (lf 893033))) (node (node (lf 43433863553039) (lf 3490145) (lf 8707773012386257649686) (lf 43433863553039)) (node (lf 97318524477583) (lf 7527082313574408159256) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 7527172397661583638574) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773485231) (lf 82472499068936) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1252047977422446610) (lf 878304192388087836) (lf 129753378816036) (lf 1252047977422446610)) (node (lf 2023609) (lf 6862999529118679597084) (lf 2023609) (lf 2023609)) (node (lf 65426781003847) (lf 725157614459142152) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284664) (lf 82472767504396) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52228882915343) (lf 6862891436130552741904) (lf 134151828045866) (lf 52228882915343)) (node (lf 1564735) (lf 7822257243650597011486) (lf 1564735) (lf 1564735)) (node (lf 1126020867820241098) (lf 9932382228) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445881518900173848766) (lf 8781388847497343172622) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 92369178460297) (lf 3522863) (lf 9076861015148939018260) (lf 92369178460297)) (node (lf 1053944578930204810) (lf 6198817661073102192664) (lf 9224480037820018114642) (lf 1053944578930204810)) (node (lf 120410282221707) (lf 9371909852132142661672) (lf 120410282221707) (lf 120410282221707)) (node (lf 8121032777) (lf 13288128545) (lf 8121032777) (lf 8121032777))) (node (node (lf 26939175854089) (lf 3277175) (lf 1062939679260966938) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 7896134288639582126104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 9371783757939645825076) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279994892218925104) (lf 8781397851398063046664) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 119307280507017) (lf 900827139401121836) (lf 945846088681275428) (lf 119307280507017)) (node (lf 8120639513) (lf 7527172387765978988572) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 1071945231127920648) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067032763) (lf 91268860657676) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270353) (lf 6420223621556246741008) (lf 9224443987032766529578) (lf 270353)) (node (lf 17114325151) (lf 7896134291938117009438) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 945844442500841494) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 7748542316153569624078) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597722763) (lf 3227975) (lf 738672809240461334) (lf 9597722763)) (node (lf 130304007577771) (lf 6420223625954293252120) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 9371756731943835041836) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389533805) (lf 16778535034) (lf 8389533805) (lf 8389533805))) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 15838576666) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 7822131141761518780444) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 8043681238323460374586) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 8707754990291166740488) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50029859659787) (lf 981891933633462330) (lf 9002776811174164250662) (lf 50029859659787)) (node (lf 67623924883483) (lf 9150539909450900865052) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384969) (lf 1157540562351046668) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672121417788) (lf 7748542315054057996300) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12080971941) (lf 7822194185559232315408) (lf 14093713490) (lf 12080971941)) (node (lf 1548449) (lf 7822194198753371848744) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 10805379098) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 8781325800401094754324) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42334217674757) (lf 3457359) (lf 8781415873493153955862) (lf 42334217674757)) (node (lf 8707655931444491223180) (lf 7600833261072361553944) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 43435743043599) (lf 8043708252224643252268) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 137449758998632) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371454885892) (lf 878294295977984016) (lf 747687705076613156) (lf 83418980840616371454885892)) (node (lf 12416622741) (lf 9297915703657241051164) (lf 12416622741) (lf 12416622741)) (node (lf 134704738771155) (lf 8855392028460266979400) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130791) (lf 9076861008551869251592) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127537679366701088780) (lf 6420151563962208682000) (lf 8781559997477323096102) (lf 85837127537679366701088780)) (node (lf 4094074909) (lf 6862963501421172195358) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694859) (lf 88520216346638) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243663423) (lf 7305586271203111387150) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 26940786663433) (lf 9371756716550672252944) (lf 135255903092846) (lf 26940786663433)) (node (lf 179226167328839) (lf 9371756729744811786280) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827037) (lf 1157536165915082788) (lf 1827037) (lf 1827037)) (node (lf 3490073) (lf 738671709728833556) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 40133315338245) (lf 3195179) (lf 891794097059708948) (lf 40133315338245)) (node (lf 1400875) (lf 6198808653873847435288) (lf 1107996566927245386) (lf 1400875)) (node (lf 118761216090310) (lf 7896134297435675148328) (lf 118761216090310) (lf 118761216090310)) (node (lf 892965) (lf 1107976778603741222) (lf 892965) (lf 892965))) (node (node (lf 9961593097067841052682) (lf 3244399) (lf 9224317875248083648534) (lf 9961593097067841052682)) (node (lf 96218744414351) (lf 7379535382582227583000) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532684431) (lf 8043681231726390607918) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407143362735) (lf 9076473698983914684424) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14429708439) (lf 878300893987373086) (lf 137449960325156) (lf 14429708439)) (node (lf 1368215) (lf 7822230220953321111580) (lf 1368215) (lf 1368215)) (node (lf 65426780905495) (lf 738665108095639560) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 9395453964) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550765582) (lf 7895909104260166680592) (lf 891806191687614506) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 9150422816960100646942) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 909815645347594260) (lf 6241869901) (lf 6241869901)) (node (lf 1056889) (lf 91268994875406) (lf 1056889) (lf 1056889)))) (node (node (node (lf 900812294652559497) (lf 3391803) (lf 765694402843852822) (lf 900812294652559497)) (node (lf 26941055131661) (lf 6862900447727854010392) (lf 1108019656671527016) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 7379481350381815316524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 14093533217) (lf 16040960235) (lf 16040960235))) (node (node (lf 82209907429036952849072136) (lf 3408249) (lf 765703198936973338) (lf 82209907429036952849072136)) (node (lf 3288719377) (lf 8855392002071987912728) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 7896107282434980642868) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011731837136) (lf 9002776794681489833992) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7969822190145161576584) (lf 900827139535339566) (lf 9224317882944665042980) (lf 7969822190145161576584)) (node (lf 2039993) (lf 8043681221830785957916) (lf 2039993) (lf 2039993)) (node (lf 9076798002144061472918) (lf 725162012774154252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144052860663447770) (lf 108861046964236) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1319057) (lf 7600815242275805528080) (lf 129755660517446) (lf 1319057)) (node (lf 1056829) (lf 8043735266125826129950) (lf 1056829) (lf 1056829)) (node (lf 16980353229) (lf 1071945232067444758) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 1062927584633618446) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624270987) (lf 3375433) (lf 9076536757075279380502) (lf 13624270987)) (node (lf 103915460059277) (lf 7600815246673852039192) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 7896044227642150830124) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 1062958374515998790) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1812127763) (lf 3473789) (lf 16778215450) (lf 1812127763)) (node (lf 16174686353) (lf 9150296715071022415900) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 8043699252721969889338) (lf 120410953392339) (lf 120410953392339)) (node (lf 138555110105300) (lf 8781559980984648679432) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 85231410240267290920763402) (lf 1144024269602144328) (lf 11140923430) (lf 85231410240267290920763402)) (node (lf 12685107371) (lf 9298140883638609985564) (lf 12685107371) (lf 12685107371)) (node (lf 16711885013) (lf 1125988426924900364) (lf 16711885013) (lf 16711885013)) (node (lf 139105067180253) (lf 9076707888363561631756) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 161631296618535) (lf 6641611572038928285712) (lf 135254024044626) (lf 161631296618535)) (node (lf 2105529) (lf 6641611585233067819048) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 747687700647411745) (lf 14967038159) (lf 14967038159)) (node (lf 3490065) (lf 9932324884) (lf 3490065) (lf 3490065)))) (node (node (node (lf 81000834017453136196747268) (lf 3277139) (lf 10067181590) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 6641611576436974796824) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 9371909854331165917228) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 1108019659557224564) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136348821) (lf 981891930814890000) (lf 93469494558756) (lf 117110136348821)) (node (lf 16443220149) (lf 7379472334386467536924) (lf 16443220149) (lf 16443220149)) (node (lf 134704470319253) (lf 9371900864724097204300) (lf 134704470319253) (lf 134704470319253)) (node (lf 17114783959) (lf 9224470989938833129480) (lf 17114783959) (lf 17114783959))) (node (node (lf 103914386137229) (lf 7526956208386795044880) (lf 9076743931454231822374) (lf 103914386137229)) (node (lf 8389107741) (lf 9150359766565317345310) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357961242) (lf 1107974028549603342) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711704186097745982) (lf 9076473702282449567758) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 89462576903014139050622984) (lf 8043618164838932889616) (lf 137455463252086) (lf 89462576903014139050622984)) (node (lf 127008023109831) (lf 8043618178033072422952) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810649) (lf 1062939679260966945) (lf 1810649) (lf 1810649)) (node (lf 3277083) (lf 91269397528596) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p34241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c550818f0022003400781b70172007400f85150fd234f4289816702024cc618c8f0e8a270f3c0b3810b02764c0c2a185610aca159c2ad810716d22eac5d48baf0b521e7c9978b7906f6144a997c1cf1e5934f60c78d3ca64b076410e530585f6076269ec167100e28dc9929329265a34f47868d3b1e1e0bec982532d86023cb2995c6410ce14ca608081d91e194c9616a93252652040469e8f0d1a7609641f2532985aa0e240e78d479a8e35141f2532585aa4c94993c2d50712073c1395325820234f469d83e515730e0c172480782ce042c9818ab90a8615842b285670ab62de45d58ba9175e0dec2d4879f0a2705f440288070f7e1f0444888870a2613ba702ce031c0a0f92991c1bd2606181c1f25321839e087298fc17d05e6201c98ec8c310754c663278614957306f498c813a954302440dc81a51542054455c5309a612023a98dc62d0c294c660de93030c0e15842b2810716d24c5e1c482d507c94c561d28a3ea62706f409d4ab9879e02440d383b30bf217742f39303151a025c55c531183720692985c55d2613131c21253078c821852550c3cf0122069c1d483b30bf2179c9818aa1012e2a02975c80b078e1f144264d919b1a36441f252cf8b7e1db2535ca6b027e303a704ce071c120f92947c1651b4208a2938c00f201d0c1e183820703ad43b60809271020d400632392f49bef2e0c09f8a3a8a2b1fa40b3818f003602cc28a8059010e022412a826304be096c222800f0022000c00081110fca1ebc43390011bee10b42b48fef223e193c1b3874505ca1e942df83050ed9400602c92e89bef43cc6fb8df5262138a626e8de7a51e1f926d0c7ff1146208a28ad0010fd2059c0c7801b0122000c0008da125d61454085801b003a02cc0088003000204443f287af0ff6207c4338165069a0b947148339000208ec1c4822721da37946f38319034a4b3c1f252eb9b4240043f48167031e006c001800125d6145604b8514a5d7006c059800f0006000408887e50f5e1fec40f886702ca0d34172833905f60c047148001047609941138ffd06323652714c08f088a10b26d0c0111b4238a402d9110a59f0b3416a8b669c53368400892ce9b4340043f48167031e4bac02d800f1b4209ac1328e29069a4c2c17252eb803602cc00780030002021c135826502221f943d787fb02ca0d3417283390602366c7ff8d99261149c62b09302a003063c0b387e902a24c1c04b90010216006c059800f00220064001800102221f943d7881f10ce4bac938842b04764c3e222808ea61b0c040804d959b2636541f25271800208a28a9c42b24e208a2800d30702a21fa40c7800f00224c34004805b1c5236848799103226a0a2489886470c4e18526d0c1d903aa0ce417d8301200236846cf8319260938a600d80110006000411d81110fca1ebc40f930f0476000413582650452454c7138e2926230c4c984530f8452440a986c1670166021c11d81510fd2063c085801b001e004400c8003000204443f287af103e08a4975530b86720c048008da11b3e4c2618c83e4a60f05443f48167031e042c00d800f00220064001800102221f943d7881f04564baa982c20507c904fe0de8565027d4c0e0de813ea60311dc8dd47d58faa233443352eb9c46453c87f90050602041c080831325d54bfe9478810a5fb21a443e52fb911a234a97cd2e510ad4bde9278866a5234a4426e52f58c4a1852979c6510c294bc61f48f40a5df192c30a52ed8c964b6a975c561027d4ba61f4800aa5cf028c40992e5916a1f5a971c64907d24b6a970c3e90ca2110a3f4c18f0fd11456970842e8a27145428985f4a5c3219c3d787e502214b7e8cc92dd8c8e4b6e31186148fd3007400d87e8a5b30fcc96bc8550f5e219c21552d587d6002a966c64f25994b4e1f3852d09cd4b463248614907b239c41e47e980061fa2967c00b07d24442966c36704714b2e323861488030f9c20047818f36174c3c052c98f361e02963c8db10094b163d086b525870f1c45588ad10954b0613781d88f6b000c00081650ffe1ed4435842ea57f21f4467c8b5119d4af602c825b010d1fa608887e90f6a20540f152bba4e249da93cd279103d4ae640a92b791461fa295ac57b25254a6e94d83f290b7223442d52b3885e49c411552b1809a4abe141822aa55b036c00992aba516001c954d27d0ff94a2e06d928a8f7b1ef441352a7904a1ee600387b78f721eda92dc42f24e2496a933d26707e54a963de8818a54720641fb92a18f7a217294fc0df031e059405187fb253b23343ea529b90b6223440b529990aa1ebc433842ea52f137494ad29107ed4a4e28b83f724924a4642a928f919a21ea434c8b510d14a360228169002601fa945c16902c522064468880a513228c43f528785160792942c0db02d2004c07b47cf91961f3a941c26308c94a06216927f800e21a493ec8b50f6149ee0618057015949e692781e0a4ef0154216524780aa491a93ac7a70f4a0c0c3705273a4de10ba938c82524df2234436526d80a610ba935c47524d310bc1fb9267a4ae219a932c23b044d498e0b4807ea4c3184c92fc05700154976928822aa4b701441155259904a08aa92bc8cd10a9208645a8820a4ab492c929c1e524a3207c927c8cd1021493623a83f6a4970144142822aa493038c26e524788ea10ba922c3f9083d) (ReplayFast.packedGroup 6 0x7c00d801d016e02e40db800f001a004400c8287034a287451b8a4103761efc1e483cd07a2020404181870b7a17042e18a47148629447f781cf14720df4227408381021efc1e883cd0792063c00d80190022003400781b7017202dc00e801f0a260a1c0d28a1d0376290451b80ff148e4c8451c80831486113c1be83bf14a2170c0c4444f8b4a4cb452684cd0d8a195478743bf8166020c00c8011001a006c00f800f036e02e405b801d031e144c14381a5143a28dc3df83cd01024c84045805b030203fc5238a430b4a28e4085800300020efc1b7837d147e057c52883ab074e1fec5298df70f5e025c3f28a45022617442778a4b0bb21cdc2ca4083831e006c00c8011001a003c0db80b9016e007400f8513050e069450e87bf079206ec480808281031efc1e4818f00360064008800d001e06dc05c80b7003a007c2898287034a28740dd8a3d0102061c2cd85b70b7a17042e18a4b089e291a040c0190022003400781b7017202dc00e801b003e063c2898287034a1efc51e83cd146e4c943df83c9031e006c00c8011001a003c0db80b9016e007400f8513050e069450e81bb0102291c89e81890b3616dc2e085c31496113e5218a511e521e7436993150e4a1d5446e88df0f821f0c443887309e615e4227513d831e006c0d280190022003400781b7017202dc00e801f0a260a1c0408a471482042c3df83ad1bee025c52284c107a228740dd8003000206040428a430b4a0ec4529879b02221f943d787fb02c2172c2778a490aae177c30644ef8a8a135c2fa84ef112f2244442c8db11091f163e288970be93ca63df81a500320044006800f036e02e405b801d0036007c0c78513050e0db498a40818f7e0f240c7801b00320044006800f036e02e405b801d003e144c14381a5143a06ec48085bd031202040054ba9a25a146489e47bf831e006c00c8011001a003c0db80b9016e007400f8513050e069450e81bb146e1efc1c58ba9030e17042e18f0d1486294451c837d1e512ea60c7801b00320044006800f036e02e405b801d003e144c14381a5143a1efc1c581bb146e240407f8a471e1a28e441683e505ba29345d4932d1486020e2e0808303114cb62d2865d1e1d020e041800aa65317e42514ba98036007451b8a1d00223c3451c800300020dbc5d4482d8f4a1e9c3d48a51149e29342d3837d0d92153432d84f504a2221c461882c9e1b0e2c16a81cf1bdd1efe00c8011001a003c0db80b9016e007400d801f031e144c14381a5146e287451e87bf1e1a4ca40dd818707ca17042e182d51486294451c83791e513c360c7801b00320044006800f036e02e405b801d003e144c14381a5146e2874786932987aa0e3c9924ffd8a86155c2b1855d1492293c52383310d9e169c28e4f298b56197c787c25108a620c443ac89910e93c360db80b70036063c28980190022003400780b9003a007c14381a5147a1efc50e81bb148228dc08583e505aa0b741678a39149a37dc1ba87a1012e291478688390312166c2de85c10b86291c5218a510da6197c1288759105e22b446f48398376060441c4f0d8f420dd40068011000600042e285d90bca292c52983a10cf604443f287af0ff6057c1108727049a1dfc472882897630f1c9648baf908a239647388e490731304306855d02091efe0078011000600043cc87a30f4a1e9c5298a51149e0de4365833105e620e43df8847078e0e745d4c15f02222e963fd8b8d919a1f925bcc7990f461e943d38a5314a2293c1d08aa186f20cc43658806834b0064008800d001e06dc05c80b7003a006c00f818f0a260a1c0858091037206940d383b30bf217ec2f38aa11506025c5534ad1a27e15e489a4aa18032109241dc8db10710a1e0858091037a04ec98185430bf217fc30385610aca159c2ad81a716d22eac5d48baf15a21e7c07c8b8d0d9e0cc4143851d0b4a169c5d28bb107260f940c48397010a2de41ba880785e60f1c41c88db108d14763cf84f5110a1efc44888bf0bea1474384428785aa0b3c5bc8df706ea0bcc41c883b0f7e1f04423882d078e0a1c1264513831e042c00d801d0122144c3fec3cb26220cf419d8a368a27063c085801f0036007405c81b7001e003400c8aa1100e144c3fe8f109b2b158c38d47fd801a00449968f0c8fd3059443e8515916a1ff2289c0190036042c550818f003e003400781b70172007428988070fd2365400c801b003a28dc28a83cd043a006c0b380b3001e4af48028357262914561e685151e1b059c0804d958032006c550801d146e059c059800f002236547868fef05fa1c7c0b38def05aa021c02c8369147e0d5c87f4def9bde37ac1f24f0d946e059c95e830105f63c326cac01b003a28dc059800f002236540808fee9b2b4af40ec82d504d604046ca4f0d8e3e0da46ca8a3f040a0d5c7fe4d958e3e36541b48357147d201e0b3810b037a04ec98185610aca201c0838b69079a1456180821c8a271fa40c7810b00360074048800f001a004428a851307964c440b3833d146e0d040808f0d040e3c3a69ec4cd0d89144e00c8011001a003c0db80b9003a006c00f87e90a2a042c5508d3d02ce063c289932f1e524ca2998c6410ce53ca6794830126613ca618c8f28a65f006c00c810b1542063c00e8011001a003c0db80b9003e14543f48d3d0a2628dc99780190036)) (q (ReplayFast.packedGroup 6 0x1aa21bec05d00150cae027842a850f13740e8c00710fe228c3d941a58c461a8a0cec6250105066e410887c830f232c3e4417590324a841fa413f8aee136a05cc5b7031102de05b837306de2c1a05bcafd06fa2cca041c3e708110206279817c803b007c00d801d017206dc048800f0022006404087af02ea02dc19583df067a0cec51b8a5b0126025452b8a5f1e5213040c38a610c0e150c2ff85570ac6298c534808314ca0ce452c86cf0a3a169452e843108ca021409f4187920616f41ed83d3079606ec0c4800b00b20c4c156413b8b7a1fea05bc1750f5e0204085801f0036007405b80b9036e02cc00780110032069409d8a3714b6024c0cd819d012a295c52f81d1030e1e643d287a714d629a41438a4f14c10a1e07f8d9a830f0e2c48181bb050e061c53086070bf217fc2ab8a63010629941d683e5059a06ec2778189087210c404541d1821629640e887990f4a1e9c5358aa114d1181e53084c1149a327c532808314c50a1e260879b0f4229b453386a105a61b0a0e8c1bb075a07441f282cd027d07461c7813f83a242ba09dc1bb021606dc09d9303027e03e407d85430bf217fc2b3855b16d224ac5f68c05181a301c04a86cf0f3e0cc40418c030a3a30242d28dcf180106960ba87af0102007c00d801d016e02e40db800f001a004400c8287034a2904049819b033a2a0c3038a910f321e943d38ab1155e361c07f8a4f1551181e16781bb152a0eb430383e50f321e943d38ab115422aba303c38505c9069600c8011001a003c05c80b7003a006c00f87af02ea0a1c0dd810b034a0e2c4168a470bf217fc30385570ac6157451c82cf14a128e6049810b036e29144828a8b151e2a243cf808314722a32523ca53148d293e2a68a4e95230b3c1c581bb14a30eb41f24a47833a024c08581b7148a327c54581871512151452387990f4a1e9c5488a8f149f1b242d388978bea225c27a4a478982293454680830f3a1e7c5488a8f0db21c72416ca53105924062fa877d11ca223a416c901036e291441685f90bfe155c2b1855d1492293c523879f0106292c51cc00b087213ba416c4c1193e29245288a4f0f3e061c5238083149629341e8882d1e1a28e20c3c38b0376061a528c4c10f4e1c7436d8a4d0db2291c5258a510f3a020a0c3c5bd01fe061a526c1bb16f1069600c8011001a003c05c80b7003a006c00f87af02ea0a1c04081a514a629325bcc5b71b152936049810b036e291453f84c1149a150c2ff85570ac615745458a8f15121e7c19886cf0106147454685a5150a10c4232808503b242ba0d2c0190022003400780b9016e007400d801f0f5e05d414381a514a70b3c0f3821a947b1f943c041a5947a06ec08581b7148a37dc0d28a4d0bfe3ff45288393030d2936260842490730e143fdc1bb030d069651e8b79037606942fc85ff1ffa29441c98839031106960dd8a3d16f23274527879f0982327c52487fb034a18323fdc3310f3e17142ec85e51496294c37483a1149a2ec451f836d0e4e1fea5d8c1bb070a0e941f24a4d87420cc43cf82d505ba28e452683750cf62ec264fc4c11e153276260856308490a1e0dd810b036e04ec981813f01f203ec2a185f90bfe159c2ad82870126327416782e5070a0e9c9914c9d836e1ff464d8c9d127e320c65186cf06621e7c28e80830b4a327c64b8dcf886213be2718590850f059c14341758f5e020400f801b003a02dc0db800f001a05d419584ef1e1e296c5b48ae906860d2c0cd8bed1b9e3032787c32b06820d1c1a48a951482289c7878aae89df05d419587af0102006c00e80b7036e003c00680111e4a3c9c51b8a1f0126066c04a8a5714be3ca4277837706722962794c4c107be0f6c3cd87a114da299c35086c29e4f0d0c0eb90ae9e4b0cec0ba4f0f8336373e1bb879f09dd05de04b8095147505d63d780810216007c00d801d017206dc007800d003205d46e78a5b16d22ba4981819d0a8615842b38c05181a16a43cf81769b9f020400780110032373c7ef4f0b87f210826e7c10b027e040418090ae9b8f21541fa4d8b8bb21832522ca45108d34f63d48d3c974f16e423246c58f521b12522c097012a37da521cd8b1b120f92460c4310945211e5228093150d20ae42383c682eb20ac3d7801f003605d44608a4101260eb454148c18102003c7ef882b1182020400680110032290c5d34b839e4e18647924a438206157405990af039e4c22460c82b0102003c0808fde849b1ac4340417590561ebc040801f003602dc0db8091001e003400888c11482289c0498a83059e2e0c0ba8a73039e371c5214175859e0dec0ba88090f8620bc126821f03ce0ab25c1c1011b0a3f6c6c38f0b07ca09ac0ec48c190560204007800d002200644608b831fbd2ebe14181e0970702cc0818b83174f0c0478d4b839b9e290c985808e9487073c6e29316918304046c28fdb1b0e3c2c0ec82d504d60f92415c0810216004400c81bd02764c0c2b090af0602041a3fec7fd012e02545c147fd974e024c64c47fb8efa1f965d783c68f5f0ebc3d741a78372069a3dfc3e700151ebe085809126211b4e3e3889a8a271f04460417782ee13ce2fa880511b62242041c59d010513be9758174889f211c1dfc8db105506962cd85b70b7a292c52380838b8e13ba040c01d0036063c040809102161ff2040c513031e) (ReplayFast.packedGroup 6 0x8140f75345801e1ee2967c617259d414628b851b20a14c5e3b786aca5c337a436952cf8c3e44526e3c50f08d6020a6cac579080a101c235850f1b1710bc97e88a299df15e44518c09a5fa49da59ac2ab03dd2c1e3ae87449523218c37548db8266040a466c7c511dd230e6e384b8916b112c21548ad8d5a15a479448a38af2492244dc47707ed226635988958f5e223a423c6ed09ba1dbc2b48746810306cc04046b789761ada402c37710091aae3ce86aa8f93153c3e44179836605e20bbc177108d224e2a78d8a85831e841604417896a105a448c1b5160d22362d28b3490cb1e74548485186824c5a386c79f0e191c2e3cf870a82f706cc0bd417d836605f23bec79b0ef91dfe3cd877e8ef31e6c3bc477b8f361dea384c79f0e111d4e3ce8752818306dc06040bd836e02f2098c1b5026104b60da812c825f06d409747558f3a1d523acc79d0eb11d463ce87508eaf1e743ab46b38f421aca41bc851106d210e44c88648f5b210c3d648039086200a3f6c8430fd9200644688008fd722343f547d3911a1f4a3e6c88d0f9921de456887690e722b4439482f915a20ba443c8c3110d218646188609117236c445487191b621c241fc8db107d1ffe45187fe8fc7228c3f147d1916a1f423e5c8cd0f9517d644d85f4911f22542fa484d912617d2425c8910be91eee44785f4878f21341e347ab90960f1a003c7ab000d1eb63dd800689731eb400340bf836e02fa0cfc1b1033d0b2625c82c89183176446047a38f4633ba3d2c7a518111e9e3d38d94993f1e9464f40d3837e034a606c1bf181929ae0db8a6a8d9f1e8436740b9837602e25d3c4c7174d1ea63d292ce81af06fc06b40d5837e03520c2c1bb0309060e0dd8182831306ec0c4443f87d210fa0d6c1b9035906a60dc81a88d871ea436146c18f521b0235fc7a90d7d138e1f584e289c30fac270440787ce101a201c3e7080510161f3840489cb0fac27244e787d6139a21ec3e90879110e1f48442828306f40a0413d837a04f2220c3e908811db63d2876c8e3b1e9c38e47978f461e5a38dc7a70e351c663d387188e2f1e9c38b47158f4e1c520d5c1b903551e563d187948f271e8c3c947918f461e423b5c7a50ed51da63d287688ecf1e943b34ca380b24d12427c1bf194504760de811c90930184970420184020f1c424881b9186206a369c3c70bea1b4c42753518c36187c90c4845908a0f1a9a7c3c710a2213a9a6c625093e020a9a5c0570186022a9a4c42f268f4bf426e44ab8a2e15dc2558005252d366e30d8617222d12ae28b857724d11296145828922a10ade25585fb09490ac615883cd056d239e0258d9a9067239c4194a8d80ba2a3297dc3eb0c2921b639692fb10d94d163228263046d4d0e23f92968f671ecc003534180ba02c299fc05d046d4cf62bd84daa67715ec26e5339a5ce07923ecc88d0fb14cde28f83f6a66b15ec92447b18f62001a999c7070dd54cbe0fd81e2a65b216445bc8a3116d234645188d0a4cb0a0c0269264a64b0fdc991d257103d4c7e17181d8a62b086c0eb529ba5360792961d2c307ed227e45a889ea4ff49fc217530b8af24a4a984c7710e594a2e022928aa5d7014c2be842e8f6f001c3db8816955f05a455752c390ae1dc445a889f0d054aee1218228a4b7015492d52a98a3244f2950c85b07ed49f639692bf09b9454e06f851f2279209e413872d1086235289ec3f710ab001c42a88cd0f59371e4668dc69ffb1dc43414fdb90ce1a0c44ec8cd11393ca6235842e9e4f4a8c0f24f2580aa454a787c44b0492282a408c8cd10220792786c20903a9282e95d822893c7278c505809b135d27a66fb89b3013627a26fbc095012e2e1a6e7c0e309b533ce64c8cf50cf633ca501c7fd1405366e06f818f0faf028c003927d0fad362e0d980eb066604c235bc025058a01bc46542c98f420b2431e86b681a70b5c0694d878d0210ac93788a499df176c3cb4225a4a20892651c4d105be035264fc3930ed5230625f88c0993b131c2d9860c8d6b1e8435a4c0d899e034a160c2c10d65302636e85bb0ed1062e0dd818a95230dfc3ab411d823a0cf45484b798c7e1ab259ac4b508a51f762fa87dd033d105e2a58416960f1524087812c95c706cc1bd806f02f92abe00392a902bd2a861f584ff09c92a462ad813c951f031c107803a82eb05d40f14a8d853e08e219ac0590015080e19a82028f9303ac2d487c8951722bc3efc8990fbd29ae16584bd0179202e297812082f316bc1bf875902f2238444c880a949f1854326864108cd203e4078b61166a0564571480f949e2e8c0a48cee8f8f1f1c4074a69a5861ada527c151028e2f22526c3570451291e31286a2948b29144d2807913b92916038807316111f063e0888709e92906030800a903b22b440e47c9836a1f2251cc3c7025e21243f9c8c30fe5236642483c6889f113c1e348cb836a04c406088b38fe6230c3ed44f389e605ea3fbc8990fed22ae02f800a90ff047498147dd901a223a3e1c7c30fb92036473880c8d431a8444347c982621f240be4863919a22ca416c20903ad206618281068fc31f1c3f0480583664c7a3fcc2f310761fc23e4c80511b61fc23d7c7c311551e6645688628d9f0b2c25e86b68d570dfc2d7870d0eb222fc354c8db11b11a8646188dc8c0f1f1c3fc451d839e0852204c6ab0c1e))) (q (q (ReplayFast.packedGroup 6 0x61c01554bf85ae0752a11c5c30ff52296a1188a4a97b109420354bb876e17a40d554b98b6a1daaa5bc3b10f29512612d8235046e512495954b58bb61cec3c954b38ca20eb41d2941ea96317941d887928d471a8c35694a985a61b12a44c5d72911528612e8672a567096c95994a1295207629cac577272952bea088754a9530e04a5454ad8c9608d2a55c651284208d41d394a9859e0f92a53c5c1031552962de818aa94708440eb54a184b64acc1a081d8a93f155429f549d900621baa4dc4cd0d85526610481d50712075aa35c64504b20f540ec838d28d5525e030843ea92b0e040ec54938aee1372a48c4bf094d523e2f28794a69315dc9a4548d8b1e139aa45c239070608d2a44c5571939521e23d842e914322dc450542b84c650aaa42c33b28fd047e1d7811f0bc606b2a41c47b0fab10bc3ea80a2a903179c2f486aca8431944a10547f85aa0e0c1f2547d8afa1cb2a3dc3f9094551e66d58d1b261b06fc0de930ca8ef37240b48d8ca61b082401b4b6f837606f49864a1386ce164a4f3c29f015114d631485349363220c26c4099809a1eb2010c1bf142606e44d8809b13ce292404c818f01c2042c1ee83cf0652079c0f68b6f0106008401487ad10ba0fd46e84ab7837606f40814a49837e06e40de8ab7130a025452454758cde19c41c685bf0ed151cea3884c30d86128415b82df0bce02a2a38c4c30d260b4c361546f8c5a1012a36c60f28d719cc33784c989921b0aa34c5e3034d519e08b83f70fda2172a32c55528c7177c30654618c461e0c381545f8b1e11021d4c3a90bba06a2a2ed24f03c5516e3db81e2a8b3017c3268440a8af1be438a53f98ab21c6a29dc55509be14ea55cc389157117ce2f785f10be61c8c1ce93f88a6314c4271545586921c72198c3310d961c22a28c5e128a1514e05785e3023e0ebc0d4545187621bfc3c9544f8ace0d2c0a0544d85be035a29ac5350105512e1509412a893016411a83a7046d511e2d985b909c94f9e2ff818109fa041c081834326050f461e893e694a30f44528539f87a24e7a64ec3d1193921461e8885097630f445d8460d87a218321f2c3d107c9511612b8234a88715a42358442a88350bc5e34c9582922cca649cc93192a1c84648543f8926110a480c5d507462402a1ec5d507461b4a5bec8e50efd2dde5648b7d02a22ddaa1dc09501260f62a1cc0c30071197e46788210452197c395543786ae08aa94cc57d253150d61b986d2a867147c0ba4b6f96de307c04a89c2a863102c1f9542f99da051c5af542d8a5e139a92dc57d06ae496aa15c059011550a6289884ca84f063413f80b0974b063c0258165174a045aa12c77124f9508e3ec80a2a53f012c94f4ba38e422e8aa10c061046d507e0308238a7130094465526788ee499c1954d9580a63652959c25b03a913ce0d9837b00f213ca93ac1cf04e9394e0fa81e09c8f01549b343d187a2391a6f7c05525650f8e2358f2687b301541ec43df8c7e18521ecd38908550f4630c83e307be0f641e8861b1ca649d46f7541d831e028a413c8270455506e4688822a83307d40f1541785160782a0ac6450c29504e322826300b208d2a08c6a9109549ce9398824a81f015421553ada75a21f2a06c8e52591502e9918226a8131ebc4765407841207baa02c64300b6117421f487790ee23b2a01c047044d500619f871a878306dc447884d0f861fcc05f83c1026113be2ff85f90ac2156c27753ff8b6216529fec035068e0502200c55d0aaa10026b7cd6d1ade183242ac85507e54956172834d24a94fee16880d69b77048c01e4db99b7636e41f253f98eaa1aa4415465d913e21a4410805508f60a2432e8226a7ef4a9c11453f58fa21ec29f9c097017d4fc618082e4a6d308ec9b453ef8d8a0f543b653ed81b61ee29f5c7b30ffe05829f4c1a901614f9e1c482cd07c94f963128404a75f1d1c3a085b5275d355e6ab8d5507c94f8e36e8744a7c34a9c11353df8c3a185c8f353dd89921b129edc2fb26bd4f662b0813ca7af08ec9b481e2a7ab22dc40a53d38606075a9e8c5130e194f3e30b91d6a6e3036c9b853cb81c24f2a9e6c2df09a21b129e5c51b022d4f2628b83f4a78f03749b053c5898610129e1c3a10fcb1f943bf53c18682086a9c4d38910dd4efe28f93668cbb10ac32e8680a77b1ef445353bb88ea4cda9dcc27f04554ede753800f1fdd4ed606f87aca6cf03649b353b38e8a1d041d887a2a7631d1c39f83870ed94ebe1c6876ca75b208411453ab84520d343a353a98c2e44da9d3c4fd09c94d1606c9344a74b15a49d1c50f09cd4e8610a8036a73f16142c5860ca73b005c7ff539b8e8a1db41e48796a73345741418faa9813302426e5397801e1eca96bc47525ae49329cac42f27274bf426d5391a1b613b47ef538f89da13629abc82126ad362e2bc8d8aa71b074426c538b8c2e44529c4c7bd044d4e1e19b86d2a70b185c8a153838512089a9c0c0110f714dfe45b8846a6fb11ac934537b850607929bcd253044d4dde2ac8718a6eb04cc01e537380223aca9b8c0130f714dbe32383e725e94db61418226a6d70e343d4536983e20752528c82d04120c3452881eea6cf04940079365822a4adc3d9536390de10aa9b0c00f0f594d7e1b082e4a6bb159c082535b861607629acc5c30726062a9abc34d04514d56313829926a7) (ReplayFast.packedGroup 6 0x5241cf8997161a12f43488b2e944b06fc0dc89ab097a12cc5ce868f172922c60dc81bb037a28940a48a3e877b0eec1dc83bd0aea15b40dc81af0376182c1f085530f8a231c45786c50e121d2c3598b9d02922cba1aac71f0bfa0f3c09387950cee1e4c373860307ae1dac0df81b9035e182c1f081bd0d8a39e41aa8b9b13fe33b45518ceb19d21e741bf83370aa60b2c25e88b10fc2181c9a781950322397e535816902590d560df81b9035e0d441aa8c93028e2f145e389b31cbe2f0a73cc1bf035e06ec0de8b2d16be2d744d08a3116b60d441aa8e5f8f3a0cdc2a982cb097a4d3c458c8c911621c243a586b29b832d740a38bc49af3051c2d78bc6992706e40dd81bd1496051c51848cd8f3e0cdc2a994290e15049e30183d70e3e1dac0df81b90376182c1f0880f2a961c844ff8127119a0b2c67148cd83762cb430183d70e3e1dac67685af06fe06e45cd85d507461e6c0d7860b07c223349a788f125921b9c6498ce38d8a33a2649c1af037a2a8c0df89ff0c120f7425e86d30aa61c6c67548cd83722e6c2ea83a3037a2a8c0df89ff0f3618241ee81af066e0cbc6758cb5040233a425e871b2a721b9c37c8ce52592339c2a288cc8403182c1f086c4824f180c1eb871f0ed606e40dd880f2a961c845968ced0b5e0dfc5cd85d5074606f455181bf13fe1e6c2fe81af0c160f8433b86c119d219ec16584bd0cf2324c6718d790402128425380911b82223c3dd86d30f86203405f8127033d37062a4855119ce0fe466b4d79837a2a8c0df89ff035e0f841e782af056602440f38bff00460ccc193c0bf0f861eaa100c60307ae1c7c3b5954b0e42182c1f086770d8233a433c81bf13fe19ec3b881b9173606ec5968ced0b5e0dfc1d181bd15461e6c0d783cf064e1b1c6bc82b503b608040f38bfe84030b2c0118333269e080447186b10eb135e667186772a92182c1f086c119d206f455181b9173654246bc43278c060f5c38f876b2a961c84671860b07c21b0467481b9173633b40de8aa30bfa0c9c2548d79853e195c72f8e791c323c9c08783231b790c9e1f083cf09260ad46e0874b1cf235e40c783271b79370673f8d7d031e0c9c6e0554b837206ec393872328811c860dc81bb0e42325664a8ba0aa9317f4305805d00c2129aaa3c33906514e3e28b938eaa8b036c0718ff4aa8716dc3fd5541a23613b47f7553f86be0b92a5ed53129794db6026936caa7b175c29c4e158a2a0582699c34301fa15840a04d259c2a34cc0fa8d249c2b07cc0fe8e14aa770a7c0f754a781be044a364c2890d0115362a686c90e11525e3289496810b0214a535539868a1b6c38e55378c960a9c11c5535833a52249f2553380a21eb26c5c0531b151f5623d828b0fa954c620384c1010554be001818f02214cee1c882cd04e51fa699d857b0fd154b622084bf088554ae320875b0e893c3e0238f0eaa531a2c26186c2aa4f11ec93f552590de10baa91c3030dc95486151829307c9547e19c82e4aa3b17e42fd84250805546e32693b0a90b0e940ec948503ad4a66029847525324932a32c4bf288e139ca3284e4aa331924221551781ba15dc95fc4db257e1caaa8ac60b0c06118ca7c5513855e02a2a7bc51b284906963c181a4a9e335bc0218d4c9baf143c0904dc38a2e14646e14b698c3a3922500ce4f0c4237aa034d4f129ee18240df81b90c1601046ac8d4100863594a849513084637445008069086202aa59bca5b021e2da2500cdd7082a3472034c1bf037601a45008067166d544e02081bf29ee3564a788d4100863594a8495118c12543e30581bd29ff107c01c4d59a9e253fca7b81bf037206f4020804b008a34e4a8489e71aa23524a85846b015209fc6ac950d03e2078440b803910b650c2a86c1bf037a00da6acc0451a9235446ac860907ba06e40dd860b07c2345410d842303f61054574814516d1542e0df81b9015554260df81b92a0f124c0555505881600e2a78d4f729fe53c40df81bb2a074af46f595018c3e3922a7fce2300a23732a7ec1bf0376021aa7dd4fb00aa013c6b554fb9c4e01346b954f79c7653dc0278d6f8c1217f430586031add53e60df81bb011153dea7d94f8a9eb53dca7a54fb808206fc0dc80ab0bfa182c05482a70f7e1282405c1b9037a202aa7cd4f91c4e01446e954f980a601546e554f780aa011c6a954f59a96012471354f38fe62362a78c1bf08ba50aaa77c37f0ea953b60fd8dfca9d7024c6b354e9837e06f40f88023007e3452035c46b015501a60df81bb00d201ac4cc54e786c21d0213dc60f04220f9412c9495046d034e01b803d099e034a13bc27707aa09eaa72c4772279538e19c81d6a9c300f401b8557099e1832a6fc00905b60b3c05654dd859612f435a48b3866e154c0978541916602fa29ec5410bf214f2a6dc3e70bfe180420f54d9896e16944264a5387ce17ec2fc841e8bd30cec52941ad8bd206b208fc3af023e06ac2ee84e6a67b038c99e54d78aba155420354d58c5a165c2ca85d90a52020a135c5f70c02129a133c26d04ce0f92132c26504d60f92a69c3b10bc21bfc3cb54d1871a1e92a67c05f092610faa66c0830d4e10243239450a78b526c9e286c29a7b34f49e286c4a99718b4a3780830aae109259ac62716695326a4d86c309a200eaa63c62b0c2953163248499087d530e2ac8714a983)) (q (ReplayFast.packedGroup 6 0x64011932117fd05c60de8aa3037e27fc0dc8b9b032a06441cf88b31922006401185e917fd04b60cb84bd05961b4c1e3816d02e21f7c3fb8a6b031e04b20cbc2cb0332065c0c983c70fbe1fdc72f42038a9a07a40de8aa3037606fc4ff81b91736049c30485ed04060ccc1978bff196a08044758ce9101e12f42ea9455037a2a8c0dd8b2d03722e6c0d786c70db61b64672942f0b52153ca57454d83d2255c0dc8b9b024e06ec30583e10f421e6c3ce8d1319d2203ca17872f0d821a2430a420383d20b1c2f68203037a2a8c0dd8b2d037e27fc0dc8b9b024e18241ee81af078e20ac3fb86a90bd62ffc011889319ca153438e45eb83d20b1c2f68203037e27fc09382010bd612f467442c783722e6c0dd83a3058d17b60dd81e9165a06e45cd83d70c060ddc1bf8cb516ba50ba2f5c1bd154606ec59681b9173618240d783c710561fdc35494550a9a33942d4854f01d61b4c0c9812c8a9b1b1c36b942f0b5e1d52101c1bf13fe0b2c1008ce883d3049c0df81b9035e06ec64981e9028e0dc44d982030bd617c42f7854f0a92154c5df8bc1178a0c9c1dc880f0a9a17b437f934e8bdb18240dc8333065e2dc45c886db28a9153630483dd037223c4471877d0dce1c6436386d70d950ee630483dd0de21c6a193c1b903760e74163c8eb101d080e0dc81e9028e06fc4d983711926049c1ee81bb07ae0ee45b88023058e0ccc2a6880f064e2f0c25e88eb178a18ec2f688cb0182039407487db1722144c40d870d04061b1c0e083108bdb0ccc1638023037206ec1eb83e100ca01bc0b48b77026209f43fa81c1103a080a193c1bf037226cc0d7860b07c21b043478691177202bc5c384b31bee0e6468583268a9b324c19981bf0372051c4d982c700460dc40d7860b07c21e6c1ce8693269e0f1c0b488f10fbe03042f684bd0efe2f0c33b86c0877306e40f48147037e26cc6498127035e06ec1eb86030ef615341dc8337065e2f145c88201178612f4475880f162a1b9c37c8bc10ba21df447787c51af22d7636c876c962b18241ee871a91d718241ee86f30e3515360f481470372249409381bb0a9a0e641ce8b87101e079c3488bc30e162f1c3a7869711d628962fe83cf0e8a1e4a475c7830caf195c73d474f8bfa0f841e7874e8e1717f41eb8603079e1dac397870b0f2e231637e86148e9f1e54157864f0e891a4630583e10d221b022a6c1e9028e06fc0dc89b30a9a1bfe165874e8a9b07a40a3877b03720dc40938609035e4d3c47186ff172215345e294550d8e1b646bc86cb8eaa2f1a2a6c1e9028e06e40d7877b06e208045e18845107a4d3c47188c907ae180c365876d0d8e153237fc1af03d2051c3bd837111b21fcc64980e90dfe04c2365c1e906e2051c09381b903760f5c1f08d79178e21943aa86cb0cb62e445bb81cf04ea087c1ac477b83721e843a7c20117851bfe0f481b9028e324c0df89b3004a2eb400c86090c1610921aac06508d107a664983dd037e06e40d781bb07ae180c1f081bd15b626841cd835516be1db436381e90db21b5c590810916aa0db419780ed0a9e34343498af304022d6c16588d90fe64c7409882f30032070410e469380460b1ca79813083d3180c1eb81bb06aa2d7c3b5876d0d8e06e456d839b037e268448d8c930c160f845ae83370aa61b145ad82cb097a1bfc397869306de0db45828b210c2a07a457980230c761c3446283030f8609f403280c083d30f741eb83e1039e09d413e821500b207a411c4693837606fc4d082cb0aa60cdc3cf86c7035e1a4a3a6c10b03b60ca2385c69d0c291bfe0dd81bf13420f84305835516be324c5ae83370aa61b145ad82cb0f3e180c1eb876b0eda1b1c0dc8adb073606bc3a3864f0c8e0ef41a78693a69e23242a6c6310e190ef67188e2d0d6238ba1aac1b903762b6c1cd8c9306e60d545ae8749066e154c1de87430f3a06ec0df89a10bfa06bc30583e1079e1b145ad82cb097a4d3c464854d0e164b1437386770f2d15360dd83e10c161b143188b5a877b1e740dd81bf134206e456d81270bfa06bc30583e1079e39ec1de8793101e17542a686c516b60b2c35887e48a9b06e40dd8adb0baa1e740df89a1035e15345ad82cb097a4d3c36988c90e9e1c322a6c1b903762b6c2ea879d037e26840d7860b07c21b0433b877f11d623bc4788513269e1c3415f874f162a1f1434984b316a10ef637381271cf61e740dd81bf134218240dc81af0c16180c1f086c51cee2d6c35882cb269e23c4464877b0e12153440786c716aa141437f84e686ab0dcc3ce8749037206ec56d839b037e268464981270c120f740d7860b07c20d543a1880f1cf61b1438d871d1cee2d6c37386c70d620b2c3bd88e911e21aa49a78755065e169c59086db16a90d563a485fd079e1bcc3cb87930c8e1d12093c5fd079e1c7c09387930de6049c30183d70e3e1dac0dc81bb06aa0ef40ac81510e4a2b821dec71f0bfa0f3c3c986e70f2a06fc0dd8b31077a1d345128149132e12f42598b2f0d1e2ca23a6c8b10aa60cdc30183d70e3e1dac64a879d0aea15b40df81af0376182c1f087c5118e1b14384874d0da628fc0a4899705962cba51fc1bf037226ac1658b9c877b180c1eb871f0ed6325445885fd079e1e5433b87930dce28fc1de4b31837206ec5cf8149166132560dc81bb192928fe0df81bb144a) (q (ReplayFast.packedGroup 6 0x12f40b881950cee006c4078197073a1dac3bf8ae111d223942d083730d521eec3aa85530d8e1c7456f401b832a19dc0b881bb02de055c0ac81bf037205444c6820115ba12f43d0890f02b605740d783d70c060ee400d81e929ba22bc3e285a115c206643b541e982de055c0ac8151077206540b881bb037e06e44c6820115ba12f43d081270c120f740d783d70c060f840f486e70f061dac73d8ae10b420dcc32d884b109a2ddc35485130eaa1b1c38e8adf0c760cc45638acd039e0c8410a41e9837606e430483dd0e3618c456f401b837606fc0dc898d097a0b2c0de8a1d0c120f7431286270c461a7434d871b159602bc56a8adf012e35fc6b88d771ad218e431d945d286612e400d88b2832b17f41e781e9032a1bf43cb419583d2183c0dd816f02ae05640dc815104022b740938747032907a60dd816f02ae05640dc815104022b74487812707ae182c30181e90eda2b84101880f0e8639ec73e86590cf22b4c56a846308661852101c1bb02de055c0ac81b902a2080c566860307ae1db457083730b4205c40df898d04022b7425e82cb0f4206f450e81270bfa06bc30583e1079e1e541dc87451096223c326864f0d521f0c3ab86590cb62b4c5bb846704ea01940e780c100462b1a101c157037205bc0ac81510376180c1eb876d15c216840b881bf131a080456e84bd0f4217f40d783cf04061e5c37383b9109a144c19888eb15bd0ee60dd81b9037a28742a4855315b20ee456f420382de055c0ac81b90376054430183d70eda2b841008add024e1d0c32b41e982e206ec0b7815702b206fc0dc8151131a080456e84bd05961e840de8a1d024e06bc36381e915c216841b9875511c21f142a785490aa62b5c56c8adf0db60ee4566880f065e17ca0f4c171037605bc0ab8159037e06e40a8898d04022b7425e82cb0f42243c0de8a1d035e0f5c301876b03d21b6436e8adf15ae185498c83370aa6167439787c5101e0e741e3834f077907a630183d70ed605c40dd816f02ae05640df81b902a226341008add05961e840de8a1d024e06bc30583e1079e2b341b6832f03d2203c3a3839d0c9a193c1e3934f0fbe23c43bf867b15960acc0488a6b00ca119c13c8ad300e62dda0f4c1bb0372180c1eb876b121e0666397861482e305bc0ab8159037606e40a8890f0bfa0f3c2e385cb0ae615c42e48ad9101e2b54101815702de05640a881b90376172c40785c915aa1a6c34a890f0c29055e0df81b90c160f840ab89ab03d208040b788b102e22cc42a981af037206ec0ab8acf0b4606641dd880f0b961f1445788c7066e06fc4d58b9d0a9a1c3430e86ce8a9b06e40ab816f02e22cc43188b9c877705bc4588171166206e40dd8157159e168c2fe81af0c160f841e783bb0a9a1b043cb8b9d0dce18c4466454d8c160f8436281b902ae19dc0cc816f116205c4598855303762b3c2d181af07761f144578b9d147e18c435a43bb82de06e40ab89210b8e15cc2b885c917322e541dd86950d3618521ddc1b9124217f41e782038f2e1e5437d820306f3193430a42038bfa182c250852d1cd105c60cc81b902ae05bc0dd820306f205c42e385cb17320ee440741998372055c30583e10f4206621bcc1b902ae05bc458860907ba15245cc86f90e35080e0dc81bf1356182c1f081e9897a06620b8c16f037206ec0ab8acf0b4606bc3e2884b11c222140b841998d8a2e720b8c16f037206ec0ab8acf0b4622c4093860907ba05c4363871c82e306e40dd8acf07ae180ca778ba10eda1b5c5cb80eb09e9055e0b788b1037e06e40d781bb07ae180c0de81490b9a265c0ab880f0f36080459784bd02e21dac3b687470d8e19340cc8b310dae1b645958b17021216742a780ed1096367c442857909e106660dd816f0292080459785cd0372055c407879b037e265c25e860307ae05c43b686c70ed61d1c32688b1066e154c31881af1cda1c342b5942882e305c40dd816f029208045978157024e1d0c0cace7b1cfa1ac473b4171837e06ec0b78149132e080459784bd0372055c407879b02e2173445881270c120f740d783d70c0619dc3bf88ef032e1dac64a85a10f8a154c59881950e39065e3238746832b1b1c47486a911de06bc0dd85a10eaa1f141bc854f162e1b6c5954157837605bc0a4860b07c2055c3628b2e82af05c40b781970332055c4758b3082af19dc0df81bb0292265c5868093097a0b2c3d0815502ae173445881af0aa606543e285f5106a22bc3f0828f0d6a02fc31d81e300361eda0cac1bb0c1206fc0dc83d70c16180c2d08b330ed61cbc0ca86250d3602bc6bb8639083e2c920ccc16f029206ec2fe83cf0331065e0b781490bfa06ec1e7819703331e5c3ca86e711d62cc40cc85a116661cbc37e8194833305bc4588553066e06fc0dd8149132e12f416587a102e217340d783d70c060f8446686d30f8a18ec4638ae70e121b1c3b68c950e8a02dc1bc864f24ea2c5a0cbc1490d2e1a740cac1bb122e18520b8c1bf037605bc0a48997122e05540ab88b1024e06e41dd83a3032a06441cf880f161a1a444758b2f166212f4459802300361ee457388170e16079c0ee874f1c421a5c3c18a2482df07a430583e119c606f40f48aa3040633ac2a983370a9a06ec59681bf13fe06e45cd83dd035e0f8416584bd02e204b41bb837b02d605bc65a8c611196) (ReplayFast.packedGroup 6 0x6642e4879f0cca199c5da8b77011e01c41628d5f0f560d5c417824e83331e7c31882cb097a29a20cbc0bb016e15c43cf801b0a9a54ac3638dcd037e06e40d781bb037a246c59689a114622b6c2a98337024e203c2ea819706de0dcc1b68b0516be2c8433586670dba2d2c2e48b5529b218c49e84197832e06e40dd80b715b6373400d854d2a56246c093880f0baa2cb41cd80bb0ae206f451883370aa606fc4d0879f0d8e19540d782c7058a0b2c0cc8b050b9217ac334875316961aa425b85ab10950b1e3cf81af0c160f8446c88450a262394386877f0c6219dc1634197837206ec6e6801b0a9a54ac05b891b024e203c5968adb073602ec2b881bd14620cdc2a9879f0d8e06bc30583e106a2552c0cb819911b2144c3868631058f1b0c2e44199837606fc4d08b2d1b9a006c16282cb160a199c2e44197803618fc05b81bb123602ec2b886090c1618541de8625032e18dc20f8b3e832f373405b81bb165a06e400d854d2a56246c093880f2a9602ec2b886090bfa0f5c73a81970dd214dc5ac41278bfa0f3c09340b780361534a958dcd0bfa06e40dd83cf016e05440ac890f03321c9c40781278f2a0ef43c940b780361534a958e57037206ec0938acf0b9a06fc4cb8dcd116202ec59885530f3e006c32a81af0afa15b405b8b27096e212c438844c816f37342b681b90376049c56785cd037e265c45880bb1662154c3cf854d0d8e006c32a81af058e22fc46386a90f8a12f459786650cd2325405b8758858f049c6e688b101762cc419b855300361534a9586c70bfa06e40dd83cf0e121c3437386310f262cbc40786650e41049e6e688b101762cc42a9879f003619540df81b9035e05242d189ab024e32540cc857d0aea0b1c5c98665173a18c425e88950d9d0b1e25b8071109621c4228419980361534a958e56824f06e40df8dcd029226ac2d188b101762cc419b85530f3e006c2a6952b0d8e19542fe81af0376182c1f083cf06fe1d6435588d711ba238431888e50a262e7438486c30dce19dc3c9880f024e172c3bf87c5074212cc5c09471172902ee00d854d2a5637340dc81bb058e0bc40cc8149124217c440780bb0e42395a05dc1b90376373400d952b05e206640a489210be2203c2e5879b037e26ac2d188b10d8e06bc0de86d70db204245cb8b8b0a9e03ac19780ba8333373417888b1003654ac3638655037e06e40d781bb037a245c4cb8acf0be21734407879b064e1b5c36c810916562c5c2ce854f065e03b405dcda70afa15ec6cf84f10c86066444488851a76181c42580bb02610c9e0dc81bb159e0e8c2e6860907ba325439085a1064e1d42178c01b2a561b1c6e686550c120f740dc81bb02a2056448785f1101e1c9c2e5839d05e22b841b98753064f235c472877d0dce1c6a178c1b9037a06ec50e86d70db2042456b8acd01da369a163c60907ba1c6c6e682c70bda17243d08c9300361534a9586c7037e06e40d781bb0bde051c1b889b3124a0c9c16585f1101e17ccaa586d70db22efc5c880eb065e0bc22f9c1b90376373400d952b028e24942f8880f064e0dc43738c930d8e19542f985eb1af21d6446b88e50efa174437c8bc08be706e40dd81bd0dae1b640848bbf01d6369a2f7c54d0dce373416385ed0b921e84649801b2a5619541ee81bf037206ec1eb83e1079e246c4d08adb0be20b2c1cd880f0baa17bc73b877d0c3623a44788e050d5217cc1b7834f160a097471a45f38d8e06bc0dd8753269e2d7c19786d9164117be0dc81bb1b9a006ca95891b0be2203c56d839b19261b1c0d783512a961b5c36c8b5516420cbc07682f1905620ec17845ed858e006c6e681bb162a17b40a3891b0bdd17b60dc89250bdd17260dc81bb16b6051c5e142c78036255c1638ce90bde2c52163c60907ba1c6c0df89ff097a17b40dc8b9b0376373400d854d2a56255c2f8880f0baa0b1c32a86e7077a172431a863317fe17cc322863b259250241dc463b837206ec6e6880f07c20f3c33d8c910c73079c15745f399ae255c304860b0c2a18a420f45c992ae373400d83e1079e39cc33d8c910be6185431585c9055d17b60dc81bb1b9a006c2a6952b12ae17c440785ed0c362c5437b85ef077a185467485f38c8619142f945ef8c160f841de86c28bdb06e40dd8dcd00361534a9589570be2203c2f785ec8be739dc7398e6d1c5a19ec33c925a8be317f41e787950f261bbc1ef45ef83762cb41ee83d707c20f3c0de86d70db204246728cb501e2290a2f6c3dd0c1217ac38d854d0d8e06ec59685af003619541bf875911ae23940dc8b9b0baa373416383dd0c160f8437392c91bfa19dc3618ce90c6a19ec5ff8c9103ce08522b8cdcd0ae233aa2f5cdcd037206eca2045c984ba0f841e782370466017415a457384ba08ca2b8c1b9037637022a6ce4f0c3239122a4c05b0881119e0df81bb13b601c45824433837e06e45dc8a150126329a1dec62307bd0eee24c951887730b2c35943318cc2185213ac2cb097a2262101c553270d08063b886ec83d3190c0ccc05b08ba11020cbc2e50f4a13920cac60b0c060fa423141718c12182c0de9509083e50e20b7c3330d2505769a3842c82af11ec14483d8824f049c39287231791049e5d18b9a8037373430483dd037e06e40d781bb07ae180c0de812702de055c0ac8151143a26341008add0f42))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c4784e2d80a237f614287b9102e20946fe46e98bda124c37494ce9a270d342d04ceb99d6344a702c2851bfb089c9b481e09bef096c0ec4dcf8afa10b2289c6e30a261b826e0d499280e082478681d7059a0eb419c83e49af30ce41e84d138c965122686c73f1a170eac3cb4ceda89233ae12d94fc99d3127c1558690861b0c340ec4ce38dca1b7c66fc34527f1110632684408eaf19243ab4cd790de49da126c18f049929467869407059a29423cfc051254e492a05dc79f0175329e14580a2993f0e140c14bc780aa2f1a4d5c45f135532561228226992708ec5cd48e78512239a270c60d273e13ec2704bff818626c2246c49d091a18325e3d277293a05925e2c2831ca52f0e2bc888310de228c287808308d649b25e0c81703c92b7e0228f088b0f011c79144578f722b7a126c47b05120932220c4410b1a161c22b48a585124f82126c8a5049908769a6849f05562cd45da821d28a52ed69a6849f05562cd4a298033080924063ff81648883110c480844087530ea49a04bad8762523a5d2c415024a07ec016477b80a61dea26dc4ed09b52e8e0298477154654925d0c33f0e392e7e23b9268973b143c44d4b9b888a4d2a5cbc46b01612e4e28c88a297230a9ca0944f1910e13c25c5cb5d1e592e1e124807e961b063c5864b818bce06a25bbc40b00792dc63c1874696bf010c7c14b5d802a004c7f7438f83060e141c7823696b7004c8024b3f9e2e004c7e54b339e9e004c80e4b31806e303401e4b2f80861ee258bd019002e446a58ac47f0516239a586c51f022d2b9e059803a95c313dc2704adf904a4db256ec04b0f712b6619d81ee843b0b6c10e4ad7818600da566c0c3010d2b1e94a84d89547012c3d6475590ba220c3aa4a1d8a324a4450e4a6b83e200da10ec1ef06760872534c367046d1b062bc80530d810d1e1a3803a948717dc30084a093cf279c01b47a98f521d1251fc2d107c928e600880171d1d28c628c83f6944b0ecc0d44a1d8a320fd2505c51707ed279e989813d0aca00ea4edc5550a0d26ce2fb85ff0a7126c6043808b0b821fea4d5c4610c1924862ec93fe922f143c1db445780b6115c3068485087d243e16c82df01152406247845689531174254940482cf059c0b148eb8aaa1432470c0e1119b146494b48c787120e04a1046b583621ad23a5c74b0e550c4619c8310917f0eb41e848b388d60eda458c02313d9116e1d283e488af115c22d4899891e14a4a8e4895883600e2444c38728452196221952d28c520ee2fb85f90a1920d630086050a1920763c1873e901f0cf409e47c189c61f04273418189fa060408347e989161ae434847db837a06ec08047c18b6214323d2c4a30bb2177c273427184e209a41f244a98bb2512ca1584c509511e562bc8dce8ef715e421647578922110ca9a843e8eab4924a2183f68e9f0d5c925472f869a0b92227c3671945093e227824e8e4b16c42dc84408e2b157c38a472180a64ed238cc1e327aa4cca385c52509c51c261fb944309b91bfe1b382e48dfb163c319946508851bee2b484e68a1715e402992808a13142c2ff85088de309fc356445b88b61832374d48908851b6e02d858f0c6607a422d951a8d9f038428c953313611b2e12a829504691b060e884da8d6f0a1492a4203836a080a35ac79b287905ce2a78172817706d405d4275836e09d20b7c1b702dd1aae02794e48d2f06c448044f38b5a13ca34ac0dd271d1a4e0db94d88d231894a66468f81c61fa233dc0612955196e1d392b28cb3037c5d2465781b24e5a31dc5510d6d18de19d94e28ae7015450541798f3a05e21dcc6450ae50bc636c82f0843312f41dc421784320f6c10b41a58c8e069231ac05f2a0d14ee2eb853a8c671934a2f463180ba279a2f9c5af10c915b6328856c810b0e3c04245f18abe54e22f7c05d2a6d17b602f9508876f18b404141ad876e06b22f5c62d080d17362ac94568b931344a2645ab875652d22d0c651283d16662b293fc8b2f170c64f457587d24bca2b8c25d03b10d1e1a3813c8adb01842204513872212ce2dd876a88a30f9c98d439b88fe0a2c793435186be5482193c5990bee165a178c38d068a1da42ff871c858f16d43b442c5859a0ab215fc1b5065e20aa0ccc26f03a9065e1eb86030e661daa0b9c0eb025b04c427a88850fe1049e2fa87e1017d02ee2a98337147102de2d787588037373400d81bf037206bc0dd81bd0a9a1b1ca9580bb016e15c43cf81970332255c5cd8aa313fe049c2a9880f0baa04b41bd837702e605ac1bf8c61196a33b436e866b19ca337c3e094d8825b02dc0dc8199173606ec6e6801b0a9a54ac4ab8127101e0e8c05d8571037a2a8c19b8553037e27fc0cb879f0d8e19540d7812d18c20b1403788d90f56144c417870d0c360942096c0b7033206bc6e681b9173606fc4ff8197037a2a8c05d85710f3e0cdc0dd801b0a9a54ac4ab8127101e0e8c2a9812d19d2175436386550cce19a42f58cdf0b5e1d6425b94108333065c05d80b70ae21e7c00d854d2a561b1c6e68655037e06e40d781bb0c160f84649814706e20cdc4d98925024e203c1ce81990b920b1c2f5954b1af253bc46b88e30d8623949a78677057e1dfc5c385d328e22ee2163cdcd016e06bc00d8655017615c40cb837119260cdc0df81b9028e26cc0dd854d2a562494093880f073a) (ReplayFast.packedGroup 6 0x88c7138e2b0af2372aaddce111c2615e46e455b98bfa180c2c855b3ab5e0244a7d95a5047606fc0de81cf006e56cc113881f104a493c93782e3250e006c7088569290d56de1e783dd065156be1ee83d707c20f3cad755b5837206f41fe8120ab6717f430586770122129c1f083cf055e0f741eb8e271a52382423d828b13d156c6304860b084556be144828b1c1127a60df81bd150e27940118be4886706fc0dc89e9086556b623a847b1ae149ce9398226a5eb11ec23b8e4b25ea38e2ad5c6411b9a38ec2fe86030ad21644ad58deb0c120f740df860b07c206f4ad680111a5600e401b821508a2107aad6c457174638342288e38ab5706e40dd81bd01be036c6d88d990242137c08155a98c42393aad3c5fd0c06165450155a59bd6186c72252958bfa180c11792949b5336a46c180df1b09568e23f83f6ab430f741f082152a19240606f8900a507182c301928308c5567e0fe81fb1bc156760148982ab3734a46938d370d6e3472accc3e90c29565e1e782c50ffa35a46bb81fb1a2d1ff60df81b90ff956563148614ab2712641574da981b2036c6d44a0380360f5c1e78368935b280c4d68d82940726b406e8db6935b038406c8da28ffb1ff450189e1013626b2501c1bf0372280aac8c5fd037e06e430580a901560aac250558f8ad20d3400d558dab1a35ec6b4828508ea0f62ac6c47702ae0f641418e1aab170b5410d54e3840e538a9aec55f26b9562618186e2ab0f156c09e55858bb6139aac1c4e709ca15542ef853eab031d9c3b685850b761392abfc53f0f8155f6190871b27f2157c271557b84160a5c0f75579853207bc16e8690aaef0e1cabac767297255843b555738f2e1e8c2f084e68ab7156c2b084e2aae315f432c5211883600ea8c0c5612301482e36183bd0d8948062aa85bb0c1943a602d8594a1c70e343b450e1a1c643849059200a1c743a4908857d21c543a62bc857721d1120e1f784829bff0b3c01b4d5b8c1e19b26a1cd431bfe090c6ad4a3f875a28faab7c4cb08c9393616b82729c7f0e941944d43848a09246a14d979c7e365c2768e4caadb094cab5c20f03a954de1c59536aad32cbc73b4e159c2a21f2ab3c51b09b155963168dc0aac7016c005556189f61392940c33d250121fe19e887eaabf011c00984b8a86707ec20a943288b70ce422d555d81c61ee2aadc28503c14d4e14b9352917f0ce453488bf259916f63ad86412a561d042ed85b10b21040608081050b7a0622940c55b10fd460607e813ca2eb012c06f928099d30a9467450b1a162431686285790af64752862d1e10afa4722858d0df21a615dc8684ad195a242f4859857721612b46568857d0af644ba861c319063e06a273fc8eb09c921964329181218a15f48ba486590ca15ec2bb90c290cb39fc86347258e4a2192a50c645294155662d984310b29555e03086510469555618181d2aa8f551c172555390ce554644e8ffc9c5338a408b554fa2ba45942768ffeaa9b1b142045527840a549a5c0c0a9170202b2a9cc36d2a71134626886c2aa97170c0c455498b2e170ca098188aa730cb4422553781f21feaa9ac36306ce1e4aa93c25303a95496181948505c954261d682d307c9541e37286df0ac60d1438d48658aaa219240ec647103953ce20a8854a9df0ce419f86e0a9cb159c1a5871aa5fb228c97e877aa9b34654145914ea2fb0a0c144917ca99b010c99054b583e2074aa57c85d11061c2213dc20f04f549d60719274974b003c5d24b9f809e2e7a10ec625043905ce2d4817284eb1e8413a47d5809e1f5234bc79b0d2d33b602c8cec8dfb193437e417180b605c2534c64f14d11b2e02c86caa957030c01d4d8d837a06ec0818d8ca93b1f7c05e548f89725196927937aa8c70fa4520545f87ce497a69ec2a10c4e07ba1bcc3e906f133a614a83e48fd318b46748b350fd20b7469e54578c8211421c8c2d5072209e2a26c75b0e7d512e3f180f4833b12440ce54498246040aa21c059289133ae02c8cea8dd3017c24986e8a8830fa4455543d8926020a998c75b266150de02985790a2e2e7a676c64f19d939f63268e7ca85f1d6c33743098612528aa15c475261550a63fc8130844b075c0ec81f1047608940f054238aee11d4466541f80a607445c954098c924b6a98bc5172849293698b872c895312a40f448e380a229323acc759051e20dc47149db9366276a905c57b24154ff628b9334a7c3205ca0b53d18eb619b29c3c645270d49b62bc926c81ab0b6c06a4bb58bc21e423f4c49f269a0aac5da84050aae1fa421253b58af60d5c9cbc771104d4e4e13f8e74a71f08ec9fb4e7d8eb639f27dec2831f7939f637286e10e4a39f29c3c26308ba19c29a3c2891ce94d0602593218f6e4a1a686c75b1a1a54aa98dd24f250d4bce20e8402a58b1d6c37252b3824a045294ac59100354a4612e81d49f6f014c0258fb6a503063c0b252758af24e4c3bd5269851208aa875d0eb009e3e1a92ac51502c5492e137934aa2f301542174f278b7a141a791c7bd17853c2602795269cff15e48bc4e7d8abe141a73dd4010dc539e63cb873e9cef205c0f14e7580a250da739c357256139a6025818f1c6b38d43d946e9880a1ba40414457809a115a480c04b031e24043d94bad975a1c0a72fc60711e138d695b81169c5f19342214dc1a61a37023e3d2c9033e)) (q (ReplayFast.packedGroup 6 0x11dc0078dc322790086ad28b6f00da0c7c0f589ad0c1217f429f860b09464c340dd83e3086600846978d171a62346423b8a49169e03ac563402188662dbca7d84a51b3e35846d184770041129621994fb26cd10ce28c851f1ce10f8e6968d711cca367472d81250a3629220f5d5a516de1824301806d063e17f429f84e309ce14341f5806d2b4a4f4c18182e503d60f8c30a4423914a38e21f8c62707bd0086010801d2279073e00481ce87b31f2c25c41cf8a6a1852036d5a50866073c5b786090bfa0f740dc83cf037a129403686230a6e39b2036c06d00124b2cad342c587ba0f8410d41cf9c760b1430483d92b4a2dbc25283dd0c461c6c0368041086608ec0df81b907ae0f841e781bd0652048428785ab1c0e35a47078d911c3e372402b8d4928ee004c21180370072073c20582e5069a08a440f882524ae1f4c40083f100fe10a494544239c2e383c30483dd0376182c1f0821b0846349c9e984151c3a1c1c5a14573888a15ca2d5c3dd16de01040dc83cf037a0ca409085ab1c4a35c46ce8e5d1ba2015c06d8d51140634b4997924f2abd280e30481bf2a1d279630483dd037e06ec30583e1037a086c2118d2d1332289c0118ae88b57143c30481bf0c1606f42d581d7006e0b8c211801b0ad222940ba83f510ae217443492a5085e0794235827f28a6565a452ce45082a34aa2d5c3dd037e0f840de81f1043654140ba42c580da0104219823b037206f404882c50242143c71185ab0e7a383c5cf889b0ad2215c9ab801a8b571cf470842c5886617f430584a3079e0b141ec95a516de1294311806d0c120f8429f954709ce16ac031826f2a99129603684330476129234cc2831c6112960208699037206f425281211406143c7088e071c36383c44d95af281512960df81b90bfa182c25083e1079e0abc05780410d3234dc5c784a5114a0a0c1448e1a914b01040df81b9037a089c54389e5170a207c92b83f307ee102c012810f0072346a252c3e1079e0abc0dd81bd1cc212946ce8db316262a1c06c80e7114934de69b8e592b5a398269bc47708fe39ba5c7c3e1079e0abc2fe860b094206e40dd81bd1c4e38c47128daf1b2611dcad780d916262a1c5c280e7021e44f2501c1b9037a0484287873d1c620e6c712473da6da1a7e928937a8d3306fc0dc85fd0c1612841f083cf055e02bc6bd8d6b1ad20a149bc43e38e7a569a1ecc1bf037217f4305843300da0f6429a84a107c20f3c15780af07c6138c273806307ba0f3c03681bd0372048419485fd0c0643a439e87390e0617c41724535801217f41eb860307c20f7c323827921d2280a1f1c3e1079e0abc2fe860b086612840df94530a1e38347258d6d073638e21ecc06d00121852036c06d1c1908961e7954680db01b469b95a5037e06e405480ab04fe1a7c34c83d900360d3471182e304490f662fe860325f616420bbc27f07c501b60368d731c46384414194fb0476089c0368d731c463844141881f249e07840f8950d0a6a34ba036ce23086617f430584a3079e0b14a7d95a51ada01b423b8e3880db08ec6ae8d7d1bb23c941ec940f28760dc41cc82830502219c4348e0f24ae05dc03687b1029637220bbc1b9037a05dc1f98d0f037e06e40d781bd0816009425d8d27018200fc3ef81cf078e0cbc5c74dd99afa06f40dc817704761114a7c80711a9235449b68283103e495c92794309afb06e40dd8b1301262b526aec1bf13ca0a0c7064d37886656942fe83dd037e06ec1eb860b07c20f3c0de84a1055e542c6be826f1a6e389c7188e091c4a35ac6a595ad05162c4c4f280b500e234a4a8292669a6f56946be826f0bfa182c21984a12a1653ec1f083cf055e08ec0df81bb1bb234dca748e611c3635ec6ae84770506544aa74cd3707c20f3c15781bf037656b4a748d691a720a14a89cb1300e22792a74c3e1079e0abc0df81bb037a56bc1138b13150e279440f807124ae493c6a48d5128630784a1894e89bb317f430584a11cb238447378d7308fe0a2c4a0800a9afb0f841eb95149a6f56346b881571cc110ce0df81b907ae0f841e795b304f210cc02b8d7d2a2510cead38433047634dc0f8936f1c62386c6bd8da5a6da0a0c93c4d37ab4a2dbcad38433047606fc0de803726de38c46ec8da51af634dc06d800f08ae386aad9d5a504de569c21983e704760f740df81b907c20f3c0de8b6f260e18a431282af1c62386c6d28d5d1bb2004c06d84571af602bc1ff8e6d82420ca26bec1bf0372127c055453583f639b2219c3e70bfa0f5c30183e1079e1efc219805704f214d430a864106d256ea29ac7bf086606fc0dc83e1079e19dc15780af07ae015c13c853507ba18a41944a6b850a079229ac3e70bfa06e41eb8603079e06f440581210b220ffc00d930706d110ce3df8041047610ccad28b6f0cee17f40dc860b037a129c6b58d691ac20a1453582271ac6207c412880b0a6a048443188811aea35fc28780dd09b21bac27484ed0e0a56246be4a6b850a089c40f924f104a06fc0de93452ab629ac68b443387c20f3c33b82af0bfa182c04884a72b6656f4adc95bf08655456a8a8278ab7f373471d85791c8156f6314852d010556de9838278ab6756ccadb55bb8b2a006aad9c5fd0c1619dc04884a707c20f3c157823b101656cc172834d2b7210ccad7809129f656ec0f288131042) (ReplayFast.packedGroup 6 0x127c6f949e980360d3400a824313d227f468e8d1901b64fda4fec1bf037606f40f994771322008c51049e980360d340df81b903762f6c5b28ae5136a01c40a48f251ba50d4e21a819700420f841e7831f055a27a46b681bf1c4638346958deb05060d4a4f4cd6f037a06e40cb812107c20f3c18f82ad0c06182c0328465004217f403684a307f21f4a4f1ce25158e35c24c9cd9d02d2354234cc0db1c5916ae06d86aa886b065c01081d9033e0b8c00d427993c6567c70b4197863e09e40cf801b037206f409082e325d2010402d87db032e10d42d5801b079e0f5c1b4864d087a143c1f082ad069a264c4f486991add27a61f083d704e6006c1e783690c9a10f41bc95290ce1264e304860b1e151a661f083d704e60f7410981bf0d32381c70c8d271bc2385c6a482452b3e02d44da469988d61a64248899313c6078c40b881310b620841fb92af1c491a661f083dd042606fc0de86992b36278c4dbcbe1136e009452b45ab87ba0f8498a4435833e006c1e783d706d219340cb843d037206f409086090c1649143e94197833e006c1e783d725d20da402d83e90c12182c0cb87d3083e182c30195b5149d065e9748435032e102c2d593e50845264e68a8d2d1a32348468e8015162516ae1ee831f07c2067c00d92e905c60f3c10d843504f20ab40eb8e0d1ade566c0df81b913c616ac34c89b7012a2d9a34cd5af0d3116ae0df81b913d226fc0498b6c832f4ba421a819f00360f3c1eb836905c61f6c02d832307c209e418f82ad0c9a06e40de8121003618241ee871b0b5627f44c9860b07c255340cb86e093fb17f430586031a1a11a22d5c6090bfa182c1e789fd0f2e10942d549fd8c1217f430586030a1a109427293e50a6d278e0f994ec93271d6c3704279837e06e41f083cf00be02a40558499063e0aba0cfc1bf03720f841e7831f033e09e402f80a92b2602aa13cc2791ad9229606d92aa84f309e40de81b90242137c4fe89e3063e067c405858f079e264c1f082ad07d201a4588800b156e016c21b843916860a0c9bd881310422294932806c968734a46e58d4b1b260034589c0db037e06e40de87b9118644f440b81e503c64dec04d80971a5200a44b84b1193fa278c13c831f033e202c2c781ed132527f64f18279063e067c2c783cf07ae0da417283e1055a0fa403485691ad2381c6e48e2106ae27f426f8b111a4e002c0df81bd00b610dc21c80371a924c9c0364b1186ae0fa40058d8d00b6003c06d92ab1a9127f60df81b9191e2e6404989fc93c706e40de8dd6932738946e88d711cce0d5c56348a58b1e350473a8d5e84f306f40dc8dd704f10d4e05a8243139509e6191819f07d2558c1f083cf063e0ab4034856907ae0d4c1398b6f04f235d469c8d6101ba004c1434279833e0f5c1f082790c8609cc5b7831f0c1217f41ee81bf037206ec30183cf037a048429b85932b324dbcada87d3114a278c7158d571a6237548be8da3016a05a44c949e380d215a421d8286914b22946a6443b81ba038c6c2435387c20f3c18f82ad033e0fa41a98d691a9210ec21c800a88770fa4036843700150d4e1a981bd0c1217f40dc83e1079e0c7c156819f07d215a4090800b0a6e10dc21d843913c635d46b58d65249221ec92788630dda1dbc0f282851af6189435649e380da35546a58d4126f64bfc924406d837e06e40dd806d13c62c4c620806f16212c4e049809717650d4e18f8e711c66387c6bf937b102e22042b492491bb9067e2fe86030b2238ec711880b00420d4c589819f101a35420cfc19f0372202c58981bd06a6048426f80690ad206fc55b8dd11b3a036c5a180af04fe4dc45e04b4390162adc6ce81b9064639940de81210a1e0c7c30483dd037e0f84235842f10ce21bc43193611a5a00dc38d8e5d042a4cccac48e629627067c0dc81bd06a60484287880b00d215a40df81ed16264df40574b1384fe079440b885b08460fd20bbc1bf037202a40bb80aa833f0d4c010831f033e3524406c05729f9067e0dc831f1016383c68781bd06a6048426f809100d2042c0d78d8d033e37221a9c80b0372008418f85690c160f841e781bd0f4a0ab46b683531c1e375c5cf4353901615a40df81bb05060d4c3dd9277088a01b40478d508f775194433435380d215a423b842f1022219a0cfc0db0ad205a400995330f621ecc43785150fc649dc217928b02c211242238473069a0d4c0cf82e5101a0b9c3dd92850a9e03ca563ce0f0d3f1a7c9584a4995f628840768b0293ab016ca7c49ad8bfa180ca318594914b003469547d3837e06f401c467983e607822d5c60b07c21b0c1ee821b079e0ad43fe8d691af6345c6bb8cf303f6302c33c8c108a6b0114aae44a59c92185c72244339b9a15e471d43e3837e06ec05a8169132907b60df81bd006e00e40e7c1f1081605d2036c1bf037201b40e781ed00f226a404d89ca83db06fc0dc81bb1326026c4c641cf837206ec039809500e22b22036c06d00e235f2036c1bf0376275403c899a804301b4190806d0042569c0e780212b4e01b42fe81bf03720f5c30583e12b22002402b827907e24c1c25081ed015d073e1eb83e107ce18b492f95b6804301b4010862d07ce569498685fd0c16002c0e784a7299507ae23d82891ff90086036831f2b4a2dbca7d81c103d626b401094791ac636d46c18db31b6e))) (q (q (ReplayFast.packedGroup 6 0x53e049880b025206e400c831f07ba06fc1f0814f0436269a0a7c143028b0514a2d412980f6065c2fe81bf037206ec30181bd004e00a44b789710292051c4c38a1312f5024e03d81970bfa06fc0dc81bb037a053c049802703f200a40fb896f12e2051c4bd83232a6a262c2ea83a3025237cc95e8b6f132504a63cd807b035e104c207812902d716ac6cc412982da05ac369409380320c7c1ee83e10436053c03d812b01260654a2d409380f604ac0cb81bf037206ec0de8025143e28dc0a28177257a2dbc4c9814503da04a40498d3902d235820bbcdf303da04a4a75414f803201ec18f83dd03760f840de81c103e6084c0bb8069032a009450f814f14c9065603481bf0376263c0a789c482ef01ec0f983e1063e0f7400c81c10426516c095c1b9037606f40958025143e050c51b412b837e06e40dd898f0286269a094c1b9037a1eda03dc197037e06ec0ca83e1063e0f74111801900f62dbc1098177037e06e40dd8129012253c41a9812b1aa2383c5898df3016a07cc015898f134e1f2c0a184b882570d4c094809129e2088c03d8b6f063e0f741eb83e1079e202c0958d571a92351407181f30022516a0c3c3d9005504ae0948223016a00340dc81bd0242143c4058353032e0244a78807b16de0c7c1f1812b1c26038c3d98287251215a40c3843487c706f40dc81210a1e202c0cb8df901c60a1c2b4857b00360d9c7014353844604a403d8b6f063e37246a0849f1b8a02d4095c1f300561f3473b412982ee04ac6e881291ac904ae0bb812b025238e2095c07b16de088c0bb831f1ae253c469c8d691ace202c00681f31aea557473b407b8446065c0dc81bd149e279440581210a1e01ec09594f11a7235d46b28d61278e003421d8883050e4cd42b48d81030f0d9c00d412b93ca04a61f3837d032d01ee0dc81bd13ca048428783231016293c111809129e201ec6ea8ddd1b0a127c21d93c7050e220c45d856909b21bac00d84e909da1c1417186e31bb501ee5278197012253c411181bd03722794090850f101601ec69d8da3001a10ec14385690af6006c1b38da680f7293c0cb809129e2088c0dc81bd13ca0484287880b063e0f741eb83e1079e003c06d807b1aae35241a9955d1aa60a1c40b81e500c215ec13f92cd1abd01ee06d8223001e06e40de81210646202c0cb85fd037e06ec30180b502d226344b78999000e04a409583f9030e1f3c4cd802b00f601f425782c3088a525c2c8801b134254d4171859f134a0f8c1ba86b493cb293c0bb8d511ba236740b4831f044600640bb89e4949f05dc71c8197140701643df422382ee088c5018d2c844705dc527880b07ce065c2fe860328c6002c2c8929500360b8c11181d9158d088e0cb83e700160104a3181bd03720484287880b1a3a34c41118d2e949f293c5888ac71a2a00546904b139aa200546f94b11832e06fc0dd819580b20224a7e8263032a002a563c31f2b41293e0cb85fd037e06ec30192bd16de293c1f3880b28c6002c2c89295263e006a527cd51002636723fecb6f0f4b0c145004537832e0034008800f0a6e16ae5b78dea8a6f06fc0dd8d3b257a36220bbc31f1c1a06e40de8dd70b5600641f686090c160fd442e92a503ca14dc0bb8421037e06e45038093175505de0bb8d6c8a6f05dc6b6860907da17f4191853707ea217495281e504fe16ac0bb8019032e182c21087fd28c61e924f4c0db26c11ede6eb81768b570fb45018d2a82ef065c02e8176893f065c0df81bb001a00446a092bd1b8910d618f8dc91c264cd471041ed8f6e07820eec47b24d9067e15384a0832f10d40cb819f00360c7c24f804105c61f6c0ee805703da389c6fa8e111ba6367c6b9801701b6523a0f6c1bf0376065c01081dd011e111424f8057033e06e400d81bd05c61f6c090850f063e10d41ee83d707c20f3c0f68e071bc237246c88d69002e036c3558e0f101633bc70941ed833e006c17187db086a07b42d58de5002e364a2d5c435093e067c00d82e30fb6077402b81ed0b56278e1a6869e8b57359c00b8d6083db06fc0dd8197004207740478445093e015c0cf81b9003606f417187db0242143c020831f086a0d344f4880b13c607b42d5869f1ace35946b08d1701b627f60f9945a8b57372c6c985ab1ad527a64f48dcb1b2638ac2bc80db050d27a634f8d6519de35d20eec1dd093e0c7c6a48197033e006c0dc81bd05c61f6c69d89e91aa2202c1e783d707c20f7421a8d47002e354c090850f00820d4a4f4c3cf07ae0f841ee81dd086a351c00b81b9037a0484287804103da34540f981e31a824fb440b449f864618242fe81b9037a1efc090800b07d614da1a9cd411aaa088e0718579050d077618f81dd037a10d41ee81bf07c24e820eec19700ca53d421a819f00360d341a9827f03ba088c6938d210456207c92781df03ea34d2111ce0d03ba0d4c13f8435032e0194a7a819f00360d3417187db044637146c4937124b1088e12181f324f2088a0eec3e1079e0d4c13f819700ca53d421a819f00360f741eb8e091a52379417181f303ba205c3ed8dcb26e2364a1a9c1b9037a065c1a981210a1e0194a7a84350042067c00d83dd07ae0f841e782e30fb6127c7048d291bca372c6c981f3001a036ca2d449f837e06e4057846b07c20f7410989e91bc234846e28d89001a036c35b913d1c02) (ReplayFast.packedGroup 6 0x11140cf860907ba06fc0dd860b0c060f840de818f029e366409581031c76118c01094fd00b2388cad39277178e219c1a6929d0036137c5b78deb2b5608941108039006e028c10a88b3083d053e04881bf037206ec1f083cf037a003c00b8d2b1bd64af49868e23055a38341418acb01ce28ea095c0671c8206f40dd810309fe393c03f8d4d00d211745b4407f82d6019c72086030c1601a4032846500fe38e42f6812b028f053c1a682790b1e006a095c6030c1601a4032846500c21efa03fc0671c82180c305806900ca119403f814702560184a10834d029e108c235950a828f019c72086030c1601a4032846507b2373402284690c86163ca46801b0a1e0d340a7805f03f2110a095ce230c06182c034806508ca09e40cb814e80ff180c305806900ca3734022844507b2001c3e7823b00fe05a46cc84690cd62dbc6f595a900f713fc18286e480cf180c3058069028e019423284d5033e019c02f84371b9a35b40c7812a80cf180c3058069028e019423284d500f618242fe81bf037206442f68e390a72064c055819f0a3203840df81bb08d610c489e8b5900ce286a0c9c6030c1601a403284650bda18240df81bd001a53fc6954191828e05ac0a38d6d008601940cf80e109aa373424f81691b3216ac55b414780d235340c88193028e00840d7c19f29fa373402b840e80434a0c01041938c06064426a85fd0b21051e26a812b828e135430481bb0c0606f43ed812b0205064604c8d4c828f06ec0dc8adb037a292c30486031b32141c0758bbe813301a422e84a480db187c6f5406980d206bc0cf80691b9a01b46b6818f009602641ec83d707c201940a38569003615b41a6827316de05ac5578d98828f01b46b68dcd00960f640b5849f029e05a41a682231b3101b603483d900da051c0cf409980da01a46e683d9033e02640c78d6d028f017c2f682c528b218cc71c846b0ad223347204069887615a40df81bb00da18c46b680690042023c6a6816b033e373404c8191032638ec711805301be34440dc83fb2a661ee41a7814710de209426c9277085e043c2258447089211ac72480af266209fc113823f00e6080c4cf85cd134510ee0df81bb00da18c46b680690042023c6a6816b1c76388c6e68053033e037c304860300360d3435884331c8213943dc88250452090c1248deb0876392226cc1bf037606f426c8a2100e625ba358c01b069a0fea318c19f1b9a063c04c80211c76014c06f806d0dfe18c46a6816b093e05a43fe8d98813306fc0dd808f0132353224fc19f0f661ffc24f4631837e06ec047808900b200822d5c60907ae180c0de85070a0a0c14080453781be119e142881109710266233809889b306ec0de8a29037e06f453a806f12fd127e0c7815f2b1e084a233c1bf037206ec2338ad300de26ba233c1bf037206ec03c8073131910ee5b793310a1910d628c82868827017ca6242c580be542a116c569120101b603682c50bfa180c71184131a9a05ac116856d292e15a42c9846b08473734022816b033e037c0a785ed1c7244f4452850f1b32138c5b784ff140108b66e68045033e037c72b85fd037e06e43018e3b0b2a15f400d814f0f5a1ec44378515085e10b40b1846b00f202bc1168466882701b471181bf0376023c1319502881f063c6b6406d837e06ec10f806d1a9a023c4ea802080db087c03695a687f706fc0dc87ad06a621bc13f842f08d602ba1f1c51b050d02660df81b903762dec5648071135101b616281971ada0f641f4816b008e0d4c13f828900da392c2358491013238e20b5c013002a05aa04cc19f008e1ec404c882110ba08a499b82491caa0ef47244197808e065a1ecc19f01be37320cbc19f0bda38e402f821f037e06e41f083cf015602a4235849904fe0abc115881f24ae4cdc1908e5480db011c032806d043e0f5c1f0823b04e608a45b78825032e1ee21a9c7b924b10b161a6801b135a09e66e68e5706ae388a112c0111a55088e5b787a505c9084e0c793ea83f311ac89e41f7802e0a1a0d7c9d51a99067e03d8db0832f01ec6d44195801253f2034c05d00d105de0748aa8829f01ec6e68d6d120236c2034c1bf037a01a4a85814f02ee0fec01c4177837e5444034414f82ee0de40a7417787ce4c62034c0690bda06fc0dc863100f618242fe860306ce089400d86290b2214b4a5e4145809222d2034cd2b037e06e4318807b07ba06ec1eb860b07c20f3c03481772b6206540a28dad043636e496e841503f636fc36189bb15d2302c3588dbd032e36ac95e825d1a7e01bc5e8419787c20f3c1ee807b07ae051430d8db8832b0fa40a741458846193c0bb95b11a5606fc0dc863107ba0f5c30183e1043606541b38a69003605140cb819f04f209749e9876d118a1d020cfc1b9037a2cda0cbc1bf037a281c5558023180d065603d86090bfa14e41f58701263105de0df81b90c620f741e7807b065101a6695807b1b6606fc0dc86311c1e0d9c9668dd1003609fc06f806902ee205c0f081fb1cb905de03d8db3268a4e046ce8b6f1be5053e2fe81bf0372182c055819f015105162fe860301270fa41f5859080f7024c03d840b0fa634aa095c3050a0904a6022937081270c7c29b8e0d1b9a006403d81b9037a024c405812902ee04ac0ca814f004a051451b4195837e06ec0de898f004a287a0bbc31f0589)) (q (ReplayFast.packedGroup 6 0x51325bdc0e128452dc6a00958896df0bf49af4b6d80be099a5b4c52f00db01b42714a49808a4ab235ac7370d69126e371944f149104b62a7812c8917126c2454b6580a62d925b3c5b902b92d9607181b3036215e470a88a2822703840da81b10a3212e45c6811296bf0c144f1c9e305c91fb699981170fda22ea5acc30116ab06bc1724b4f8ad22e7a5a4c5d70b292d0e5a18e8f001a3c425a1c013001e3a0a59bc329040a053a589c3cd0632086a588cec5001e4042473c47f11cd2b6e8c886172325084e02182128b0f0154028858695a73f6c5644acb8c0a4ca2564c04f290d2b1e02f943e956f18a4557c52d1517139c534c4e3010654c42ec85b129ae0572528c52d0f81293e1618375078d0eee322944484e3016c138438187020eea525c0e1097128fe02d8266947713a42229274855b0f241ea82ac92f7188c4bd4a37809a49a2514c47707e528861f49562943f0d9c500ca0105c9286ea09938728e25012291c4e509c6160c291815c8e1713e43854a139336041a503c2852805280619c85a1284252cc0c949e585c64eca4eac1f1135526be09989aa935b018413349ab807a00dc267841e93531a9c3c98a46934f0a440a749a5a6023eaa4d1c58f09c926860718045001a1eca1e8c4e707a213924cfc0e12551266e1c3954a93270b7419d814e931b0b1c8718393020d1f1e2e5879b03660dc43e3498785ba482a4bdc7830c8e1a923e3c7270fc919feaa483a506d1026e2ea809b0cfe1f1a4b8c36507621d1a4acc5d9094d1e4e1da87928ce319b499d86708a830e940cb43c589761544012832f01d2232a1e1c07101d23a0205fd4dd151602fa1e0c3c107860f142a08130924313fc27140b786fe02da466c1b30b5e50442f948c585ba526a31ec54b112d127631e84188843108424e951c917f199423448b5916a29c40758c52916b03c40748a788b47168c45a8b490b3a2d2a45ac59f0b4a2d522d1c5a90b5a168c67e434b8696159c98148b38b722296263815c8907173c24140bf897a02fa42ac8a510aa46841258f3a914b449c79782492201215612282431ea50d76197835c90a3132c23448278b6e0612408c0ed101b12ec197938890170e041d3814e8ffb18b40f781d703aa0f961d683e48ff701549bc47db8a3e04523e9c51726851ede07182868f4b01145af47578e5a08ac3b7827f16f11c9687b861921f51c163a388648dfb460c0fe90f88d6b137c37246b19fd607ec7fb467b83ea3aca32dc1f51d19195e30d8fd28c67186c76a4631a0ca41bc28b90688c1b457c305c61b21dd0afe1bb80e90b5a05f46c792c7057d18261b8837b06ee312a301c1c3100917f688585ed8c3646d2245c48b02b9178e0f9801103d917761218015254e500a0d5c3af03551736aa091128b8f463c27690048b5747442bc90da8adb209440081628a9b0b54337435d81da04c20bdc17b06ba0924121914a89e3171c26b854509e2213229cc2d904e50b2e0fd8d1e817f0b2c05f44e181be2a8a26cc5d92a390ede31683b72a6217640ae44a58012400224fc1e5031e4b9a109c0db002605a4109406d82421584036448d8bba178c273445b83ca4ae408b444988f6554c21744478ee20d5c1428826888304cc090443b86ae209a106c20b041a053a21bc5c307261fea219c64716e1108e271892109cd103e95181e087f7256430a401b803654921f2c01b1af10f8600d8a3e87bb006c67443d9803648021ebc01b2a110f4600d8724879f006c45f43bb8036116a1a8c01b13550d3e00d8a50858b006ca21427b8036138213cc01b091909c600d844084cf006c37e426580361d5a112c01b04e1088e00d83508407006c13241f9803609ea0dfc01b04cd06f600d94e08377006ca9041b9803652220d7c01b2909067e00d867a832f006ca3f41958036196a0c9c01b07a1064600d939e82e3006c64e416b803621420aec01b0c19053e00d83e4828315dc0ae412ba796509c0f2409980be0eea03fc04f08ee2152036c33d028101a623a92ea80cf147c38c40218cae1f8c079401b80d2182c30180670ad201b400d807f08ca0084a7e81af0866015c7208d6d029e3664550854c80ff0264036801b02d63532036cd591b99006e036806700d2182c3018dcd0036119471d8463004215f40ca880d1cae35b432092f48037067c6e680df00da11ac033856900360f5c1e7884906d21934221805b00be35346b6849f02d236645b78ab71bd601fc2d5406d8c06182c034806d08ca0f646a687ad10ba56940958e41033e05c46b685ed146238e20b8cdcd07b205c2095d5a500da0f646a68dcd025635b40b8c49f02d22dbc6cc412b8c06182c034806d08ca0f6403385690bda38e49d1913c80ff019c2b48aa12b5101b603f8e3b07b21ec4410805b29fa01a422e8e4900ce15a400d834d037e06ec11d82291c464af4036407f80d211149b1819f0e423732033c12b1ada01fc6a680671c82051e1f5925e825704ac0338e41012205c40a3807f1a9a06fc0dd92bd1bd601fc6a6806902e21174a80417180d2008471d812b00fe3534222819f29fa373402c80df1546335c711412b82e235b40958dcc82e301fc6a6806900ae53f401081911b32003c0b88d2a832301a403f8d4d00ae53f4010845d1c92019c72081bb037a040c27f861d1c9d04ae001800100fe35340338e4100d2) (q (ReplayFast.packedGroup 6 0xcb41ba82eb0cee1a2435d898b0ed617441d0871f09010bae35f87970cca262c4bf879b0ba20e8425a85a50da50ba60db81b512f225d44be81c31bf6347c20a81fb1be217ac6ef424b8f021db437b87150ece539434382e907b60b7c9fc871b0e2e17fc2fc824b036e06d44b9424b8d8e0b7c16982d907aa0ae41e6879f078a0bac22284b506aa092c32a86bb0f2e16042bf8bf7179e1e6c2e880730c1115fe241857e8b0325cc2c085d11391120e03984828aff169425a8bdd14aa1e6c2e880ed0c79120e2d284b51022223453688710f361744425435597b2298c5fa859713850bae15c83d505b20b4c16f83c50f3e0bac5318c1717ea270c332835510210bae16f82d305b20f5415c83cd0f3e092c33286bb17de2f8c52e8bd3137a1e5c19780ed06ea12ec4088c1b0c76198c0328aeb0172167a125c1d30d7e1dac33b86890d16189438f82eb04962f7c5f88bf7090626e2125c71f0afe0bac3cf824b17ba2f344da83a1004a1dfc72f835c8aff0bac52f8a6d14ae25cc241c4b1012e0e8424188770efd092e1ba803f0f3e0cbc076857f184e27241f7802510223b5c1258ea88aff0bac38f803f09020e844db8be507de041474844818f361f921e2c79f14c22f9c5f98bd718520cbc1ba83c5182a199435f876b0cee1a24345871f185e0bac3cd93c2878b270401284bb17e60cbc5eb807311960f14072843715dd0ba637b94e50e2a1db43c086870f3e1d9c36286c32a52199433386770d121a3431281d3280217fc2fc85590f4e0ba460a8c2f14c22f9c5f98c1d17ae30a425a879b0742174415d832f07de0dd49a7866311e221e42cf877f09021c7c213859485d3539438a87a70f3e1d9c1748bef17c629746098bd31836305c19780ed057612c41ba879b0742198c46c85a90fe62bac19f889107262dac1d7814e85d312d42d282e90f8e30dc5ec8be917ea307c3cd83a10ba615fa3e3c5a5096a1f0c1f78bd5184e2f945f8837505760cbc33147c3a37a186c88742eb8b9e174461342e98b4a12d452c8a5f14aa29b452b8a630ba60aec1ba879b07420fbc42686d3221e221c17482eb09e91e9e0da8a5f14c60fbc71b479f8a96154453047818dee158c3d383db0d86189420f476d8dee1d9c16e86c50d86199c31387268d0f1bdc3b394e514b62fb40da832f0d0e300433293dd29521afc15c83d505b22f8433b86890d162f446088c0306ea1e6c1d0884511ca16fc3b585d30dfb1c7c3bf46878dee539452d8715180a153c0da87670b4a1a1c36286c32a52199c344868d0df91c5636b87148ecf0d1436c87168e4f0d240ec82148dfb2f446018c1117c22fb452d85d3095e1e6c1d0857f85760cbc2bf4687879a0ae41ed82d905a60b7c16e93f90e361e9c5f08bd1180e17e42a1856717da26ec52d832f06ea06dc25b866318221a1634487968cc71e6c1d085d10da50bb625a854b0b4a18f417686d28cc30dd40e192e08c1316942a5888f10e62232301c1c31d4d172e01485c79d4e168e33d8ec68b2f01cc40845818a9e06d44dc89bd139226ec07685a5096a1e6c44b457f86ea1b4a278c4292b3a2812214c02700462aa2198c0df0f3d06ce0f98eb882f7054437e8eb682a307cc0fa8ef0817b171c8cb4081817a0f541ed80810e3a17fc198876c8103020445a875b25ba1afa05ec081116a4b74361408181020cc436283d50ecd020617888b50dce1b1c36b920b130e18541e682b907aa0b6416982df0cc2198c0e986bf0b2e52e433b868525da5024343808f09e21e6c04080bd1882313c5808bd318da0e840d98377065a28f205ec5a30dce05441b480bd02f505462d18b4b198e306467e8b09141902f60a880bc82f732bc5fc8cdd164e2c244fc41518f360e74393878111d22394963883f02a22bac2bf8b1a817b304c5a38cc319b60cb41ce87c68103023c2d181d30dce0da404080bd0c0610a40bd89fb19623384594858117f505ee21485cb0f360e7439392c911d22394963883f02a2283c2bf8b1c82a30dbc0a8817a8c072f0403c8073132e26544c78727038644d205ec603017a0e741d08c90817b1e6c3c088e9017a4b1c5968cb519ca27fc0788ae28c0728545a88ccd184234042c0c0730c0502f647687c311ca12bc2c0857f15e6271405e8bea8b0312bc59089f5191602f603c8097017915fe0e195391a86378a040c79b0dce02045828c6118aa2f6c63b81b3073a174ca06953881031b9c37c85cb0f3602041ce872713224b24474888b0b0215fc2148c7509ae31ca040cc5f139e312c57e8c5d0a8a12dc304807101e202024c8c5cb0e4e054457d8ae5132206dc5be4a0f95e610a457644f1811e168c37c84e3141e0da42784a0f98362d345078cc889e329145a984f118ad2d4e5df8bc116a610a45b08d070c0630e25e0cbc11e792efe65b8cd5191a333c1108bbe941f283c6388cff16130cb40e180f1100b01bc40244f193ba2c246408c7f18f631e40db84b701e2135c2148e6b09e12d4e5a98d03184e180e078832d0c052f067ac82451e612efe2148f3c916b2efc38d85ff0c2a198436286bf07aa191c45a4bbf87b60cc43624b7d8f360e745be95388b3f2efc2cf85a518552efe60c859d182922d61ef876a8cc716fc331876a8efb1cdca5c43a387461df224dc8b509352ece8c9861f21fd2eae326843c9733157ca004b8f8c82) (ReplayFast.packedGroup 6 0xe4c1744221872631cc1748c5c82df19540ff87670e2a0944014816f0052154419981b50caa1c543b394e5048e33146688ccb096a1e6c1d085d3051e0884369837b086e2c7a110c59b0b5a2c7c41c9359196601941b78221049d0a3e3cd81b501ca042409883930fde1fdc47283c70efe0dbc38f867f1965091e0148551066606d432a87150ece539414787ef0fe21fd43f9860711ca21c44428799048e0394084839305860e84240836f0596330c65782e98ba61dfc38f867e859712d42d2888d018201944cd8cb08587332466785a5082e13d41f786c72986334a123c2c31992223403c8246858712041bd836f048e223458d8889195d0a3e0148551066606d43b3889302620394123828f086e2c72147c551026203940da8767086e0a3a146c4b105190a3e2588b1b16460a363cd85d30c11091e0329359163a2c8c58d83a10f36169425a85d30182213444786d3106e21844398247082e113423b828c83ff1d9c38a80290aa20ccc0da81ff051e32346448c85190e1e6c25a85a50ba6213430487f300ca01e40988b0b057b03949ac428f805205be0e1816f1d4d07fe2a881b503fd09460148551036a0b0c15e81ff988a31046218c3d1892025c25a85a50c0e0302039d4e500e60b0c15e8a6e80e71c543b394e500e62a2453f8a93150a29bc543854b065a1e6c25a85a50ba619840ff8609073a01e45408a23067e2ec2039c7150ece53940b780e91a4a01cc0e18a7504a229e2039ca9b152e12d407481ff04a2070c54e8a990f36174c304806500e6035c4bc42518b4a12d42a58a7114fa29dc196879b0742174c17682ef0da507fe6f48e0b03ea390a038c76d0dee1d9c03786c50cce074c3c087150cca1b0c313868d0d1219dca94824b29ca01c40b7d4e5007903063cd85d30be9025e2a7835c80e319540388cbd152a320c6608cbb1972153c0da879b095e174c2d2884b0bea21c43f0809713da17240328452812f0af401193f280e3195403880c1025e319c4e88c6b187e3194631854f01da008c04b84af0ba616941e0412f838603a6753911503f643ba060c6550b92019407482c3018103a60da8c6718d63194631854f0f3612bc2e985a5109621c422940c1865a0dd40e18251106220bc43a80c119f633d467884af0b4a114a060c1b50f361eac1d08c9b192e32642a785a5095e174c3e24071865a2a0c5398ab3154e2a9415e83a106ea070c3cd807112fa172442780650122094441483bf106620ac14782cb1bf501c625782bd065a06dc04b8073293a293a037c24b0f021db437b87150ece53941e682b907aa0f6c16c82d305be4fe438d871703a600fc2ff85f90a861b1c174868500e201bc074832d01822a0c5398ab306ea070c240931d0b3e0bca060c12f018213c2097c12f02de0bac4e8412f865a33ec64d8c670f360e841ba81c3149e12043fb881b025e1d340ff42eb86ba1fbc3f988e502de31a46358c3f0ba21e6c1d086930b02318a0b7c32d06ea070c1e240e98d0a32f454a8c83197e27b46608c4d074217443cd859f00460ccc307813102de1fcc1b78693195a32e433286bf08c611a43be868b00b6110a037c6c700de13c407488b1152903a619680c114e625f451381c301e216a440240c1865a008c0768a0913c227443cd83a106ea070c403406f8d8e01bc4be89ed01d22742037c109018205dc65e8a9516320ccc1bd806f0f9105de0e18e8b02ee2cec0768a2682ef03c40bb40c1821229cc6268c6b187e126c57f879b07420ddc0b740718dee0f341ed871b0bf21a1438b86c70a8617fc3c0876d29ca0b7c01f876705b2074c9fc824b0e2a0bac0138071018204242bf86650d761d6c0478e830b2e126c747459780e6070c0378eaf1d5a3ac43b88b4c8aff042435f86270316180c24d418b9d2a196c74540c184961bdca7287670e2a1e041ed93f90eda0b640e982df007e1c6c2ff85f90a861c5c36382eb004e165c038824b0dee53943b387150f020f6c9fc876d05b2074c16f803f0e3617fc2fc85430e2e1b1c175802709760f3434282e907aa0ae42bf863b031603043f0860314f629e453e85a50f3617442fa418b89760194039818b14f629e453e80e50b4a1e6c2e888968c7718f42cf880c8aff0cb401384bb07b61c6c2a182d305b20ae4a72857f0c76019406087df0d0e20446378ca50cf633fa343c32d156a29d4542867b8742293a31dc3db0e3617fc1ea81888aff1e6c69181c318e101c612586f729ca1d9c38a878107b64fe43b682d903a60b7c01f871b0bfe17e42a187170d8e0bac01384bb07aa0ae4038857f0b2e2a5c199863b0c7b01940c4463b9196167e07284368b2f199435f86270b8d15fe084802705be0b64307857f1d06023c33286bf0c4e1b2c753867b1dde3a5475e8245093515fe03288bf189e01bc58d4071804e0b6416f803f088a15fc0478e8300e601c457d457f820a10da175c3cd0d0a0b6416f82e905a60f5417583330052165c07489f713e2277c4f985d1074215fc07280eb086e26522bfc79b026215fc3f789ef11ca16022cbc9d7139a272c4ec89dd01da0d743cd85d107421fbc472857f13a6160633286bf0ed619dc37e457f896a169431e44818f360e8446c40e986660dd40e183c528520394074843713390f1607687f906b90bae16f82d305b20f5415c83cd130a25e44c1897512ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20f43d7835504320b244cc43559466172c1b641b795da2ba44c78aef15e22bdc2e784b1036e0d521adc4e30b2105e61c0817906fe02dc46b88df107a1ebc1ad821901d6299a1adcbfd17ce0e641ad4381985a30d46128c3b0b5209d2179c98f12e627044e380eb05e50ba60758a171422286450285cf05d10db666c8ca106da2d0203cc0790852009c5588aab155a2a9c2d382758b9e09d21bdc98512de26044be82cb131101e61bd8ac3158a28cc55f8abb155a1e742d385f30b9e1aa403c437b897a1acc45488af107a210c24e8a9f1506289c1b6c39906e20d6a176c75b03164b1436f8cdf068a1904336832d05da1d1421884e306d90bb6134875b0dbe4b141a2818b0e3617e41b783ab0f2e1a6c1ef42698eb61904176874083171d6c320866d258a0cb41c486df068a1c3c0c58269029e1e1c1c087408317115422c815d0b1a1e145c7408b8316022c35843778a8a0d52134c75b0dbe190433683770dea09a21bbc36f260d0dd62d3875086ab1e742d3835484d30cb4134836f0eb61b7c32084e30c2a0d743778b8e86df4b14196875b0dbe0d141f483eb05da0db632087450e82176c2c885ff0c0216cc38d866d0f060b64361435d8b6616442fd846486ab212c354875080f306dc2a3807886970ed40c9432f8e821e2c3c386c30c0a1c6a196c75b0dbe190433792c505c61d143a085db07621bcc3cb86bb05190c962d985d702b90bce2d384f50d421d42178c61b24190bbe00a890085db0b8c96242eb8c364272174c4b111990b2e2e784b10f3a2332161c5d70a7e17fc2ca42bd879e1bfa147c0e30af23c22146c2f905fe053a132c30509fe0412128c28b093d093e326858f0879092e07083e2848f18a42ba4221891e12140ae855f0a4507fe02f8264832b28dc1449551103d05de47183570ad905ce1a191808263328c0ca9412825f4e74877409b8bf6192404d4005800a0a1492e955a825b015c0618b8082130b3c1d686388043003c09280d9004103c631681ee81db556c9288a068183013464a4097826600e2049c0ab144a02b2046c517252d022e0f981fd200501c67e680711fb101e625d884a80e3145c7e8406f8b2610f2012c109070e00941a482dd074a053a012c09300de01c49ae85630ace0fa404b81ff001200f401282df01ae10dc046402580e2159c2b1806f007a024c9ae855f0bfe04241c383e9012e07fc0ec800901164d64060812f004a1c3c03c865527dd0096308833f07ae1c5c0f786c702ee24a447b890312220cbc01240798ac6157c2b3935d0012022c9ac812f018200f42ac85430bfe0e1c0ec83eb0c221c3c38987691b2e1ccc1eb83a503de053c0bb82b9125224b4123892680e301c4a004025804a05ca038c0790bee04241c380ed0ed21c44037809307d6088407883e7083e00240ff876b025a00ec098810507d2025c0459359018204bc2a5865503b2184437986f907ae0e940f7807105721aeca398177125224b449387a7048f23dc241835482ef03a42d18027005223ca098d4e506460d2a097c105007607644a48937125623e40bb8023121103c6a0082df00f217dc084838701da1da438883a500e103b603c85c500de0fac110812d07ce107c08483e9012e024c0ff81d90c26184438f81310e6e2e843ad94a90d8a1afc35181ef29020ae41ed82df0cee177c38d803b0dce03c4076803b0c2207bc309824b025e24dc1fd892b127e23e44af895d06ea0cb40db84b70a8a198a097c54b025e091c25a84bb11f5092e2d2859d12c504be499812f1279091e3cd87790d2e23bc47a81b70f8903c64a4894d1296254c48f854b096a169434b407982ba01e43ae875f0e3a0f6c362407980de00240ff83e9012e05742e1808d07d6088404981070b6a04b41f3841f0496091c497892d124e244407880791e21092e004808d07d60fa44a4894d129624d448a89510a9612d403c90c51a9e4bc47a1856f09e5091e03783eb0442024c0ae85c3020e16d41f481ff048e24e449d891301e2403c80885772039091e084815d0b8616d403783eb012607fc0ec81c304421d241a6810707d60fa48899111223e3fbca8b857701e2246a110c6d70b76141204bc5bf012d04b61a49455025a1c6a0ffc2d90cce1b120b7c3e7082a443a098c7850f121c6c1ed86c2825b0cfc04982dd0d8a01c433383250e4d042604982e481db24e4097892e818300f448c895b121625844a6892f11fa00a41e1409380de0d1417886d90ece1c742ff85f90de6184c17180930e8d026e24a86a2812f19942314081873e026a039c2dd042901c63628765029d01be04086f70ece1c543b68781049601bc36286c32a52195433286670cee1a24346862703a601c403981b50666154401481ff02de025c6278c5718a6314425a85a5051a03040328607112604c415e8afa812f1d9c38a82510052154419981b5021208843cd83a1012e31bc63984b50ba603b4369837706da2c0c4448c5c81db16b421b8b02812f1e6c0da80970fee0f1c1bb836d01da2c044448c5881db03b42d2812d05de3fba110cc7b01da404c7ff81f51fdd04262a881b50e2a1d9ca7280e5021204c43f787f10fea1fcc30388e510e222143cc822118e231e463d85a5082e13d41f786c7298631fa110c3a109020db4110824718b2316c25a85a50181091e32a824718da2234032899a848f) (ReplayFast.packedGroup 6 0x1702037c09b0bea124431286490372525c21f843d0082016c2b48405033a155c2eb806f0c0216dc2d881ff084a41f48f08f43231e434c1ab88db2022176c94541ff892219240dc843d0bea10fc0ce85d700de16c42db856900b60104a4b91d923c23d0c8c790d304920d5c114882510462004468928b0e96404440c91dc837306e49e791d88373026c248862508b241f404185270489026e0ce81ff013606e431c8491280a3d0c22a810b0c4a1924287863b0b260c9416f884904fe463c20290d30a8a109406f956507f6444a31dc4910aae4f9231cc09b037217d424886250c9207fca4b843f087a01042b490d31f5647848c780df031e0d5c0b285db8ffe200441188d30ead06e62fa84910c4a1924202819d0aae14b42948593087a160c0dc815c8b2711642c945c182ba1484271459388aa05720afc4910c4a1924202819d0a52137c1a5843c8137026c2fa84910c4a19240af843f087a016c2c48583080a06742ab852d0c0606e626689a882bf067424893e50a5206e41a584e4813717d4248862503fe476431c809b10925464020805b080a0674263850f21a63eac8f0918f08d23d0c06f818f06ae17042dc82490452207c4128b8d1002529c0af812302d2040c808409b8c7216cc2fa86250b26176c04d4639a3b217d4248864903fe525c21f843d0082016c2b490d31f5647848c78f4301be063c1ab8249251d18c60f293d50dd918267ff8e8f2026406c80c81fb0e31181e30e861f2235180e0ae84690bae10f22fac62506f117ce8f185e18c3247ba2eec5dd002a003475345dd9e5a00447414545a0fa3eac869915d2732037c2a245d5809a01447c1453383e603a2122c405010614cc4524227844e09241228f2c8ba703643dc45d1850a494c5034207840a081c0a745cf860a0b922e5c66526d5172630b90d68b8b186486a45c38c3e489a0fcc33b0bd20b3c1d68109042a0ad402e81f88b7f0d8c0a740b180be104c04c84990b6602c40d1859288b7063c141845a8b7b2a8c3aa45ad8a2e226a2d4d07f05471864842429385260a8c0c9880b267d169e1af85a684fb09f411945a7871208ca2d2c14f0376169208cc1190151169602e80c71701168e1af814e8b4312fc232459f8ec2539a07fc0ff2949165e1af805d0b030eec0a740d1807200f406882148aff01841e84575809e1ee22b9c3b10e050b4614684f0814b00f401b80a505a230322b7c7450e86191ca69456d87920f541b084bd0e86191cab94567ab020e349af4563a8a252c4041455981c24d222a8c47f264a28da2a7c00f0a97037428b84ed2719151e23b84aa8a8b063c22d45438a1e2d3a2a0c70b135d14fe2b48a48830b06142db956089370f3424d445d88ba104a291c20d03dd1476026828303d902260438089047615ca285c47b051237ba282c363062e053a27ac47f266d13ce225816900262e1a278d35f09a30c4c0a744bd8e8a0b941c68339029d12de5b78315029d125e24b815c896b190c30a419586ae0652258c1fb2ab512be19e9312893f234c395449d80a2011c7904495892a057224dc2db17011216025941c834f51a40d385e70105120e00987b28903004474b4463802a3c1a226cf2311c511260c783ce853b0a740a74275889209d47cf4449a9b20a0c1449162888f160c0ae443b8c4a0f9c1ef44378dc22e6437244318bbe51ea214c2cd05a226c220bc41706950ede2d894d7076d10862da898c882f17ec21043fb808e17721f1c5bd004505ee0e0817a82ef01440bb4251809609421ebc33b166d0f3e0279482878f11ec56943c580a210ea1e1c04f08910f060288446877f0384a7b43b581be39a21d1c0e114390e7e071850a873b038c360438185aa14721bfc0531b9d0dee1e58b1286ef538cabe43758c4e55e2165c0e505950dce2ea83a2861f01349c141af861e06ba1b7c055044d0db619d854086ab0e1c3be434b8aba22ca199c64b0d95035602a927e8067133c01980d4865f0a0c23b81e125ee503a196c9711cf1045692b83f5249e2e3408a82f38052078a176c625080d0ba62ec955885bf177c2f086ac8597005c5c542c98676085213ac2751f5d0ae62ab84cf02b909d61428fa484d30154939421985be13420dbc621247d06d69c2914883170f5415740ed848603b20bcc2cf055d03ae31880eb22e614648bf40eb8a36147c8b640b78c3641d2042c56924d501e60c884e680471d6c96286df068a0cb41c4802305b2053c1b286410eb60cba013c5e11a15008e96282e30eb61904336832d258a0c14042836f0c2a548c36f818b19be0bb41a2826906961c6c2a185f90bfe541ca7283890caa1b1c38f874506b611742d08273264e39341e682b9007e1e8c33b862700f205e4045802301d202dc0b48e830052009c1bd40b79a4a172c1bd8a2b145e28b425d85cf06ee28d2011c023144e26645a08b39167a2d1459d8b0f164a06d419987a1097a173c2d383992869008e075879d016e008c174897c81d72ac40758cf88047237446f87f30f5e08645568cf70046224a0bcc1b702f226ec6078c071816300c2d7827482f305e41c084bb0f3a02dc46688df0f5e086461985cf184505e64e189bf0596271a03cc03f059201e40bc82f280f3022c1aa80eb00f20dea1aac4f11d410b2601f81b705920d543a9837506e62caa1aaca350b962d12164c8d711be)) (q (ReplayFast.packedGroup 6 0x71a33dc1f30cf507b623f9325140d071e14181ed038e115a3c4c51f07691d569a0937b23651c0628b87548db7145c3db46c18c3e3b2234ec62906f100ae50f802a8d37164c29345498c3618d2293c61b0c3e478a265c61b1f5904de29381370d090f463108ecc8057288401541518c3647920a4c6211e95046e3108fb0805706240a4811b0a9200ac2ee809b0c360144aae8817104a0544aad91e480571934563858d299e1514249805f036617d401580451e7100ae071955d0972205c3e581e104fe02b405984cb01ae05742938403081600ac75c415183e605441e88e848237062404d814903b619342a4805f299e124c2a28ac70ad2163408d815d083a100c287861b232218d402887b68c6b00547a245bb8c3e3efa2a4c14901c6186c7a291911f5a11a600a8468891f0114028804b1e09121e14180c088d3090c22b444383ea14721e8c243140d0eae22b81c70a390d1e28d879c8343187c8df4149829209c20bcc6212455046e249841b0996100c31a8093015a046c0d08179007d09c630d91d683d352342e085290a42164a0c2c58f0c9a09c436d81e90a9217e40c2427b8b1e0d1c32684432a5a0ffc247827a868f148457041898c3646f20c2c79707920eac3d441498b1e0de432683d109ce139451f80410aaa1c040a486290c4a50b41ff83fd0a5210f4196859307b2159c26584ff068e05445a181e3102e1ee406f908282930de4380858f09ce13942aa864d147e2db408f857f03121b0427f81850b76121c23485931f4e2ecc14181490d3a1cfc36e89e288d317ec3c48b8f08d106262c7864d0afe462c3808b6d0b76188c0c48fa68b77186c9094189850619342c78b6d147e139c2728555023e15fc0ed862f0f8e14ac2dd84870a1a164c5b7951b03121a740a445bb8b1e139432694470b76093c34d873e8f934e9c04b841f090d1f1e2c784e70a1e116c83c47018f8e1c0213bc6212385052613b81488e03076c2c7867709ce1c0431747c78c9a163c2bf81db0cee139c272855512e218a4a1683ff0a52551c21e832d06c2164cac086dd0d6e2eca3e2c1f327024f822e0c9a3291a163c32692d30a5217023d5c61b1f7517d600a8f388293215457c8c4702922dd22e0c5f50b761d142e0873e88b7037c22d47a780ba0a9ca5647a385160f0a3d0d26f22f11e7e867862521b11e760f288150c1e4a249bf479989fe008a3c9c19304710e6e28b839a8ec701ec55085cf0ec60e1ca5c478785163ff237ac05d0b2e1bd4172476380f62a84490876316910216550808512411e160248f1e83ef03740fb478189c60214272477d8092015478e40858a1e02123bcc51b29251db628793668ed33f8430c8fe68ecf410c30c90488ebb44f43a9d3a524fd1d469d291788e9b033c44a474b85fa05fc0c086b321d9032e5b7814f01961a2e2c293a6819714a4290815d0d160a5c065945282d705ac119474380223a8239cc64f0ace279437f473790da45e2354c6a909c507469d2889a827f01540e8813e8e670384ab3472f88ea12aa207c1f308ea0a1428b840e8bb71dc42ed472985ce1cba372c56909c9101e37284068e4f186c86a471d881652aa38cd0d50c3642ba389d2cf216d1c4627480228e07538c0df95548c7318e410042d186320b4237ec2e5086e0d343a487288df311ac48b428d851a0b9237ac2930471165e11183630b2d0b2623f828b081d025e04b937505b60b221aac30305ca10dc1d283550e6e1d942b8836887af338c272802307ad1bce09287da8ddf4f6c0a746e58d16101236cc0d925651b5e2978a6928591b4e41d93fe87af16d42ca437b860610dc1bd831f07ae0e1c17246cb85ca0e94194833b067a00f2360c5852ac11ace0ae848b08364f9226dc0dd09b51ac630a873909291aa6311878328c2157c24a44a58dfe0d9c15e864f0dba12949d946a39b8e0a1a1a3c347007115862b0855d007112fe25f8b668417033410580368d43105479f4697a2221a4e30d91ca8d1b186c91c468b8a4209e22e8c2430ba117962f287908d134a8c0f1468789861a92342c1ab024119fe12e933e8cf7090c6d2422b80aa08aa332c41b02b912ce882904d285a440224acba10e050e4e1c9954a874f3ad477381f51d55062e1d3818b06d1121e324843d090e125224bc3870965122624484968cc70f54322867300f21da22abc55d0aae138a32dc65b299d0bb6176895928591986563865b8c1e50f231ec16902ed088631482211759107e263841e833f067c500463b831a02ba15cc05f01260ae4202419f86760d7c1b18197033d18e645c87eb25650d161a293768beb4ec4013939a82cf059c08345db850a18c22e0c06f0b81035e04980d727f60f349f445c786ae39d46d091748b8314b401345b3831e41e22a2d4cf0b662b1a299c15d032214ac2734311862212461c689e484930d5c0718248876f18b427183b709cd116631592d30a5a0edc27144478a322e7a212d2a526f50fee8f9861f223d07f630d8ec681d3171c074853303fa457a192cf6d001e3a2216fc4dd1bce4aca124c57b24f9091606e80e11f9507fe2e290da837341fc30d904e82bf15ec0718357266a49f443e876f10424e4c356409b8c921894acc406f80de057c248809b27ca17ec2fa84910c4a192426686a7148e138c29687928137026c272419d8b12111a04dc5890b06) (ReplayFast.packedGroup 6 0x1d5406f86570fae186c06f804b20ea0e7423d936f2141195e32b942d0a5e4dbc2b485850b1604dc0ae841b080611ac4278861a50e217e97b8ac88eab186c02584b9249e4dbc3aa484590be036c42241aba85a1f5c2c581aa90bf047c42280df0e2221243ebc52f08810566141839d0fae0d4c0ac927e8cf711ec12842eba5fe078a00fc47505d61c02002c4cb000a005400f867b10a63d0a33dc01f000a005c8c7901116be19ea0a2d20d0c32483a00fc0050056007c0a241a588ee0a0c0d2484f81824022424c61b2129207624292f914611eae0e581c91b491c4630d9022838b2084187401f802a007c15e80591e8211dc2bc9293088e3d341918f16834b09a48bc81c510ce493c5d7401f803e11dc2bc929301824664223832320e103063d087f6803f005c38f900f231a2dbc141801f239e472c72988171026205442d8821116e03048e6871123a60c5c18e814f0d7606942358323146241ea388d1cb0dce145c03f933323a1007e000861b003d16ee30d8edc8a7346e45018f40889f186c7784145800a05e40a243a78c363bca175d26f24d905e630d936f23790516037815103ba219c92781c9282d01be0158692800b01bc00287aa80ff0c143ad8436804b51840f2827f12f61ab426180250946176440e4005828a01bc00280df06460baa002c145000a00ac03783731f6e1ecc25c861b00fe4adc927840b064642740f1818f022207c46dd83a6828b0014015806f06e611dc7db814501b60e748c783670c3640b42e78178828b11dc3d684b90f72186c437924f0fee48b48d887890c9e0af41b3909d00b20b9419c831b1ec24d040f28145245209fc91382270b4e053a221c15302862ca21cec2830fee1f6493780a302aa10ba037c06f0056212430d839d0b7501be002802b00dd0bc68d58443243501be30d806f06ce188430f827b243a0f8c90c427b81c615e45d1406f81c6186c551885d15ba1fdc8d386ab0b5a14648da832320e9001600285390f55001629c81c7005601bc29c82f1089e0dcc8c7871101b619ec1f1843b04f60d34816902f03ea0012388c5750fed0e76310839d0e223f0229cc4cb00de14e40d0884f10a7016415e484f8056213c071804b0f5a21bc0ee861b0c3e4dbc91c484f8096557440b861f23522f1490c4539805601bc427861b0a721f7a427c04b2aba205c227918d0506394c8e5484da75e0b921d3c1db03e60e9a425cf550c323d42424c61b1f71056e0118a3b02b521169b79341100b186c90d44698c36480a037c02b00de071c23487c98c3e3d1a234d351073e186c8f144198c4247ba1cfc44b073d01be138802b00de038c20c8f411e7e3c1c3d6886f03ba4dbc7a44419899600ac23484188b83186c8f34539804613a41ce446981c601bc3d6886f0d26077423485390c42479c0fa95688a730f8c21d8367232910668dc839d09d2008c13b43738c36485213dc3e7060a4c1c3ad8629086d056e1f193070eb64cc41b383610a72356a0a6c56902b605540a687470e8a52ec1c98ace844f19041b38257052a08ca037c05300962b7a015c27b147e09ec5b6806f005642ba037c06f07da212413d858f0056076c1138f8d1716139c272850f0aaa177441e91190f92116c827422780de2124015827b0b1e0fa47c684e70a1e20f4113904f0f120dca113c02b0b9a2124037827b1f1a163c273850f0506445411380db1fde2a8440642278f7244f4412846b044e211488b406f909200ac887827b0b1e50b420c806f0056139c28788050b1e139c29492d309ca01bc3268379065a1adc1ff83d90dba093c22a85c0900b201422d905a909300ac13d858f0c9a15fc87f427b80561064889418586f2016c037869d04f60612015c02b0e4d2116a46824f0a4a14ac2c94843809a4c82419d0cf0136436220cc419106642ba41ec47f25421fda41cd4c110a520de30d919e8faf013414187d690671c9c20cc4d5083110766cd914082e310740b84831a0ae186482e482f9f3218647c9482b87d24b72414d38b222d208e3fc912490373e4c30b8f94900f416430b9056900b3e3c04d8f968e1344b496e91288d07440404d91088b9b01140258f028a23220442d85170e1112ee27480230b991066a208a2110090fde9d4913886e7446496e911c803f0a0c071847f0e02216c3ec8add14160fdc1f980a10146144400f84bb0832217c47283730d0610944534805943e00ac889880700563e34402802b16be204688a880d8c32446a403c02b1f1a00ac5c5880690173cac0098fec900f123caae881726f6201601590fe8ff3186489547f7902e4dea3fac51f0d111fce141870108fe1fc63ec84848fc3014429b45c3802e401226bc61b20fd059e07184e909ae059a0fec0170fc907b600881fc8057288401581ec838f186c2e1402b8056071c30d89ad23ad071e01581c7008a0054aae88170fc11fbe30f91f08fcb186c80947e180be4b3413f81e48fbf18848f347c78c3640b23d4c61b200d1c0640b8a6a805707b40e38b6d04e2071c02f802b0c9a005402280e30f5a1c04aae882507d21e7430d91910486281c96e91e48f3b186c8f441c7943e071a33dc62123b9071e2658797091e071c0f6c61b1e89071e01583ed03b6186c121867b038e3b1c07180db01be475c809907f0b1e52344d184f90f92143c0f691e48f2f186c8c841c7802a))) (q (q (ReplayFast.packedGroup 6 0x447440b846b0a6f188c3c186f103c9110e00f8718829b4c84943814d10bd029e2b080a708050696003910e82f7001c88940bfa8be3c52003c007017d03b692f8f38817f186c05f80050e3203b425b80510a6e069205fc06f000f02fc30d800500561c6407691cb0d92001c1f58844800f001c0a187de800f090c00a805107d64794809864701b604a4003861f104a1f3c8f186210452498c8f3834d088a008c17293e30d7213dc0c840ed800a15048c840bf8c361d52037c06f017e06240bd81890dae186c31291e4817f01bc05f844280df186c03780050a8246443aa91bd20fe00140768842908b497c7a240eda85a16142b4852f050a076c121826908d6100c2ab8533083603a40764843a8be3d123aac0bf23ad1ae6983875b0d72356a0d2c755237905e602e87be817f00142a080bf0c3606940bc8843002e004431a91911d8e404c002805702161c64388801f23d2150c8f2484382f206943fac7190f330384a0f4179834a038400284b7232201542338178896f18d4a2f91bc82f305e48f240bf800a15043cc806f0c361354002809100561fd400b80110c6a464483f90131d8e1f3492f813301861c64a1c831b006e007c52994db096e0b742c888ff017e25b23fad07f0f9a464438c80550db60c8c8f447998f32062430d92cf0c42478c8f3864126de1fc6011875b1732279437047ed89d213b401191d08f9b15e438c47998646135a3aad36f23c91cfe902945f1eb51c76904945f1ebd1c4628d88a31b1621ec2358b8d249e04aa385c01700223a4a380c0d900aa119a364c05308ea1c0442d926f249a4e9421746b580a2011479e46a983e21c72346c0df01b63f2a013c73f004e1d1232bc61f0d1918ce14d8b808a872dbc2a145bb8a2e14648434543862e0c74096829b029d150602e82bc8a73186c8d944338c8e188c3c188ad086514ae3209331285e11143578d86800b001438c4487aa56009c5c7444f8d5e1b22221c61b241a4dbc914432b88ea49b210bd2f9090906f63d6886f24d906ce23d832a800b0014265415588ea1d720a1caa11242173c18286b4826f0f3425240a39ef218647be4097a85a14bc2c581370f81022e550854312410016002809703d90016045800500de186c05186ff060a1f7a051c61b08ee05648c8402d8c424742002c1bd01be022c04b80050056076c10b814303e60554051818903e600b40bdd36f210500b6025942d0a5e15a42c586850246078c40b87cd24de00b42058f29080505561f584692002047c42491cf0a5e138c0908d330d6e1bfc8c6414387d6050c80086328287055406f81db088606cc778817b1d3a047c191870b0a5e3bec27189210242500477c80fb0e0e2bd40a18b728367037c23d80a302b207d40d98e9b0dfe047c29784e31a660482221ced91daa07d4051415581be3b4c74c811f0dae14bc31284e302423b7c69986b70dfe3aea051c04b051611eca0b88170fb249bc0518155159106f604b80050056113c02584b9249e121c02581bd0b75022e04b800503b614ac29c80df01b6022c22184770c363f4c08f86890a1e01b2221c0db01be186c80f84431fa514e6025852b000a06f4227c44f009627f2227c0972682113c04b861b26de3b52295c02b012e14ac06d87108a57012c25c85bb249e121e0f981e28887047c5b442c9a82e0b2440b850f24de139c2b48ac8862314b49698a5109c618144ac840085e341e455b908683fb188484241bd88ee1d7205bc017201d025e05b81bd00960014015811f057a1bfc02c81fd060a0bc400a8f4108ee18d404b81f51e2e1a243fa818f0a1e3d3499c86a905163d22178c00503fa047c0de804b0c360bc423b875d01be025c83f42f1816e1bfc30d81fd060a00ac310921c83fb02dc15e805903fa005400b8f1083fb00140de804b0c3601bc23b875d01b6404a0a5c44315aa052c5ca41a58056472a05bc1bd000a047c0fe80b700060bc423b81a5012e047c1f683eb0056076c838818f06224b7c28f946686230adc158827517090bc605b8003000a047c0158097231a0a0c1f591cb20f6394c0c787f31026473c4108487239a1e648e881cf25ba474a0e7c51f0fd902de002811f039e11dc0ac809705e2037c05b42f188ee012c3ae41cf800a047c1f5802b231a025c0e780df1091073e30d8843212a0c44178409787da076c22085410a1e073c04b41fd837a001401581fd002e403c3d481a5834a1fdc2b4885b173a139a0fec005037a012c295847702b207f43d4452b809600ac38880db0972186c927937b234d0c463c492dd243d07f606d875c82b3012c0ac41bd800a0fac0de801503fa14ac00580590056047c188936f1e923c5c33d85388a570af402c8f3e83fb06f40c4802b000a07f49b781ab03b609d4349861b2322479483f847b0fe21fda1ced1bd0c32470a0dec39d037a001408f861b06224dbc29580df20fd14ae30d934123c9129610a8b3086231bfc32783230a5e1f5c9b784e3094a0c420dec005073a193c08f83670c36195c06f80db211e407c18d868b088204cc25b852b037a0b3c16a82328caf0af402c86ff05ce186c7a883670c9e012c3d987e3256e195c847818f076a0444287812309c613a4942901f09f22754ab446578972493c19c831b03ca09fc2d38233029e095c0d0439d83120e7406d8754873b00ac0028845023e) (ReplayFast.packedGroup 6 0x19043f84135a85a162c297868509c606ac09a41b393ca10da050c04f08f60a2c43092870ad2205c40984e709ca009c3ec926f113e14a41ff83fd07b202840d986810166111435784d2826b03f409a887983ae562c0ec47df8afe12ce55b80d3003600fc0698b59116a109c17684b30fbe421c84490830f4615f482047df8aba036406f8fde8abb013c2ba9321102e1fdc0f18879232912ce39a87df01b2013c99084b285db14bc27187c1106a15741768402919741fc06c9012916b22d43128aae916b18941f380d307be22d445fc303086e55dc17248b581a600fc45a86250dae2d641f383df0e6a03643ef48b58aea1fdc31283e707be1f3c3fc48b39faa036c82245f3a7be17ca457c61720851f7e80a861d20311cd6842861d210112ce8fa861d23d9115e22b93690a3905368cb81118c324642069c03f0e6a001c7c688af007e1cd4003911901a61cd401f8719000e13541f6847b02b20444259856910c10446027864f06ce0af402c814c81a700fc39a8719031e013c06f87b125ca22c425c8b8d0aea205c45780070fee07940f19109022209fc0f8864f06ce0af4091823300b2034c3ef48b1809e11ec65348af8e6a15fe312857e8e6b2adc39a48a5869a1cb239ac5c1007e013c39a88951142229488e88af0ad250b488c904f0ffa3fba457d1190f46447a43fd2cf282a21fc8a048a58c36013c8f491eb202647943d187fd0ad250b483f48a187ce18941ef841c906307ac838482f81b2119a3fec0d9264106de88e861b036d1f7e02780df0aea4c8440b8ead265e450a3e7c3e70fbd1cd6027803f084e0f0c27d843b023e1c6430383d701be4c8488c46df8ca61852303c52f285a0484271855b27fe1f043eb84d8883b4b3c293841c8b83132c7c64561902213ee31085c088334c6c43343d783fa20c208dc11b105d0f0e3038419222d00fe1e1862d08b20edc29083190626500436f803f25f60c0c5b8834f05ca1b841bd87350e06125a01fc3c30dbe2294213856111420edc290862d0dae116444a880f06260c6429483e7282a1bc41eb84fb02ba106ca379491098a130c33a803f0eca08322b0c3c30c5a1b7c22c8895114a0edc28786d707ce2284a2b94150ac23dd48439071009e169c0f590888ac31b7c1e188a128ae1f3c1f3862d282a116444a88a5111218b41db850f0dae116402787fd0c3615823fec04f0dae169c45781eb0ff922be8cd8eb90c724012454cef726ce40da3feced126ce407236fc3c311520c6436f93db040e1ff2248c313063213c4248814e8dbf0f0c3168319084e0f9c36f88a9282a22b403192d4915b066496082fb040d22a61e1862d0dae1f3c38c888910da0a8a36fc8a507860c4c18c84270dbe0e7c445d527029e1d5617d953e8dbf0f0c3e787190c2e222a245c3e70c5a0f7c22c83b70a425004189831909160bfc3aa448baaea053c36f837509f6122a377d3550ddd229621d83c306260c644509355029e0bec55c81d89143366c3e7488d8f7e1d2c0314299829e0a64291488b8c5a1b5c445886d11191ac630c90188623228429684e325a618a41f3831109f21ac2450c629114121de43b906a84fb1bfc1b382bd06060bfcaa38059079a0eb413e48a187ce4b2a24ac4e3124213e4a5b8494879f0a241e7489589fe248429083051cf50f0e8af86190786006c8b248939f46461c8c2915503d6460a448c637065117ae2f5946f0a42122a447c87512423ffa446c6192149222e30c8fc29113186c7c648878c323b32442c61923f921fea0a8d9a901b203488f487983e24a4243bc61920d921d630c916490e309742b892912782191416e94748df7186c8af43c3a1de186c3e741eb83d60a2428786fb078521b61db850f076907a604d81e88c73036431c42ed8a5e0bb2110c09b0441217e1f386148a0b0d7c28244bd92e212f2279c04509e5126e167849a88530f54214443581c210d2427c0df161916d62fb85b48beb17d487f41f98c8a1bd20f3c1e703f113c618c84f0882f157420b44d98bae13620c2c4d503091df6029877c8cff191433f47dd87d60fc22bfc3eb25951306328857e87030d041c04431898210c207fc38b01fd001e0e08006836306c43ee484380a615f493f480d8c4247f23fcd1970c3a464a3e7c7cf22bd1f7e31292ee8f9f0edc18f850f0e3241fc1da8fac8eab0b941c384368e131bc4a2385b50ce91bc655c822504e60b3429145b58b6a0f6427246b99eea3db49b38e888b4f3b2c80b9367210507ae10088a103d5158682f8eaf26ce3fea29bc50f10fe0994221d07f1d8e4d9c809439f8ca61142113c62122c906960f593bd061d056e0d2871902f60f9c003802b259e517c88b815b101906960bd81a50886089a0dec0530379089e0bd8227073e1c6402980070af21b6c13d83231f350e7e0bd82270e32014c0bd800701c61eb4441827b17263dc2113c00722023e3c32782bd06ce013c00480590e320b9479780e30af24d04aae8339073e1eb48948817224e220c0f2822704fe169c924814f0e120c6c82844438a6e110c2b045378ac21c6402a80070af209ec36d955d037a3e5c7cd881708d6191c29b4561800e3e3c3fb857501ba3fc45af87f8834b0694003854121fd06960bd81a50ac106f607181bc834b110c0d2456182f606943e6800722321c643238055000e038c36d955d24fe)) (q (ReplayFast.packedGroup 6 0x50b4271856909b24ffc4308007223101e6443842700e601e400881fd0cf63b2a03cd04f0cf64462039c1430ec500de019803f00060edc5ac831f0a1e4a043ef871911be09940c781170fce4b9401b83d11d4d00de0008011003a446423d809e806700fc08f83e7066a0004213807300f200cc297942d0c0e048418f84e3084615a400d812f0b62100c2e188b300621eec39e89e3085a08eca9b930e806701e40398ab707ce0cd421383ed0066006c01b80fb0a1e025c31283df0e6a07fc34080cf08b61fe2067d1650c3a458204bc42701f6143c04b80ce81f7139c36984e2819f418c0678f811ede3dcc7bd8f7f0afa0f02067d08905e220c484140978d02025c86f90dd21b207ac8644097812e116c33d9194812f21d444940378c5a0edca718209280e0c6408e820303a600dc17d83e0806701e4039803f07ce0cd438c85c311ea00cc09788b301f61a7c00b8357203900ce01f83e7066a01cc2e188f50e3201e41db850f0a420c64189880f0416053c55c874d0066122c58b861923d60d5cab88fac80670edc294852102ba511c316831900f20f9c19a8427056603c49e2803309ca0f6433a839e8067109ca6a94470b6e09ac047803328dd01e69b78ab707ce0cd403980cf012e1a149ed801b056201e427284e711d620d441d85b5065a15bc320836516aa1afc17a814f0406083c06682e0812f2adc01f8719025e001c7c685c313c603ec47a852f0dae025c271860f0c4a1b740d940fb8cf6116c88c850f0c4a2a2a03cc42700f21814290855712b2100a03cc80f00f1033e55b83b7063e0c642908313101e082c278814f071a15b403cc74d032101ce5ac842700e61d8c08f87d70e3201e406786251516148429486b3274e13f42db81810ad2040c17b812307ae00fc08d86251516148429486b30c02143c55b818f294e1f9c972851522ea0d34aa38563079a0eb4000821501f611ac1fc8ae7013d03ee312869116f21b12067c07900e6047c3eb8ab707ce0cd407d817d09ca139c9d384f9070214a41fe815d019e00e20bec60f084e1c643b1856907ae05f408d818f06a21f5413a91f90b8e46521c0c13902e638fc172435181ca223c449417d884e1d8c38c856907ae143c294853b0b2a108430094470b6e512408d818f294e1f9c28a9175069a551c1e686c30cda0f0a07dc079023e1f5c55b8a8b0a4214a407d84e5274e0d440ae40fb951614a428783e7066a01cc213803f0e321d8c08f87d701ca01942b493ff0b2a166c2db810302461b7c32a811b07ae000c000818f294e1f9c28a886922ea0584216842f06e211bc0be880910e6114a03cc11f0fae0f9c19a84270c5a0edc290852906320c4c03c888d053101e6316831306320edc2948521084e01cc1f3833500f213949d3815d0836033ca3786df007212fc37880fb011d01e63168319076e14a421394d527fe511c2db818104d6040c17e946f0062148c1f2808e80e7047c3eb8ab716de1a2c47e80790a4214a40ae841b0d960c0408f87d7156e2dbc34588fd00f214a4290815d08361b2c067803902e601cc2724079956e138c27c807906a3106c06786cb01fa00e2039c3810b162dbc34588fd0286047c3eb8ab70a420ffc1fe81910d96033c17b803b00e6134c1a883c28703162c5b7868b11fa15fc08f87d7156e109c54585210322106c06786cb080a00e401d953729220e0404748fd8c5a0edc18c85210a520c4c291820d02ba0f8490848fba02e003c76548f99e8a004c80948f79e9a004c80d48f5a09e005c7e548f3a23a005c80d45c38b8643fa478c87522bd23be8f4861923f523b630c8f4491bf120482748dd9d42003c7ef48db9da2003c80e48d99d2e003c7e548d79d72003c80248cd9d66003c7ff48bf94724eda45ad11f00223b42459cf8d002e3db2457cb5d05963c4244fceb9002243fa443d37321dd1ff678380131ed9118e2318f8c8fbf3a240088f8c8abb3a9430c8ea284a3221c76340d38afa171a051c0151e9902863ee8828807f034c2138b59007e006c176403f8142034c01f801b014500fe21380d3007e04d4050855d04a219043f8868084a3034c00d82508abb15fc01fc0d3003602842138ab7007e014c87581598c323e1201fc0a10aba00fc069815903b62d64085868106060b941d283290676555412e87df0f7203647b647df83b6205c13a81e48d033ec430c8fac82b300fc05081db01a6042c0ac857586060b941d2832907a655d4a77455d8c4a2abc05080d309660f9c31283df02b112ce1f3862507be22fa188c817104a3812128c0a102b34f7c2f08fbe8143109c06984b3014204d600d831081431f7c25980d3007e076c050855d026a19745ac857508f6094435789e302b20c0c3b34251809e09422bac575208d157625980a10fbe034c01f81db0d0a09f43408b5908f6013c12888b30aba1abe7e480db207d1a1608f852f285a04842718b590b0a0d54286c55b0a191a060ed827d208e2d642bad0771fae1fdc06d85748abb0564457425188ce41c2050c03f01a612cc12887df0c820f9c98380a116b21a142ae465d8dfe0d9c17a8329075a0ee2128c03f01a612cc08581db0fbe09f45ac825084fb193c13e873884a3013c340847b0ffa4a1c1288fdd102619747f146818d021a1606f80d91fc91a062ba87f7232904d6297942d0b161a142ad81350f82) (q (ReplayFast.packedGroup 6 0x1e406781e98a5e50b409084e316b20d542c1850c819f00740be80cf01363ebc00e9463003a026c098817d019e07a403c8b59144208548ca83570d3e458a10ac04b2152462459991b701be523a0f4c17d019e007404d807928c60edc510850f16b2559424785a682fb04c400e809b00f218a429692d309c6006c2c18589044212542008a50819f01e4067817180361a02067c01d28c6033c03c813102e2006c8389089268e207c927928710ed04de00d85f2819f063c00e809b02e20ac4025813103fa01e45ac811f144204dc0be8289019e2e243b888f682fb006c09b81fd01be05f49a0818582e623da0bed1550c32455a09bc0df00962ccc99091688263007450f83790d3a04c409b4171803a01e4a3183b71442123c2878b592aca1ae403c801d28c60edc22c8a212aca01bc5ac8b430a1e21b48449071268e207c412886304023c640948fd882c3100c2c4817082870ebc98840438086013478e41378b1e1354a4681e907fe2eaa098c01d0b1e0614326809b00f252344d18487004e1b740eb839103b1007609b801d07ce04c43128214826301e40a18b59003a472c8e7900f0c2e47340be918d0ae204c41818f4105da4344009816120f505f603c801d13c60c0c0be4143828600748ad801d08b2474a10ac3df0129082ea7186ee8287050c00e915b003a1f7404a4143803a050c8ad801d0dce01e43168319030206cea71888b25f60d3c329837b0e05050e0a1801d22b5050e00e83e70c5a4c1c04ad1cb0c2e473203cc5c100f206cc117824d012a093c0a18247041608548854247836608b6191904e8417082c85d414381360fb4116826521721a0c0258142845b280412384c1069a08b485d426587ce099431484b51051099685d87e1221502560d98079013644641f680790136047c0d9822f049a093c132802b0dce07f40ed83e705161dc4827852f285a085409082b10016156c5c48439033a32a42018095099e27aa132c02b0dce07f40b990b900960ed406f818f0a1e1ee43d984e7102e1ffc2b481e526f6059413f8d130d05093e0d98079045e00ac04d914d049a047c85e816120c214bca1682150242138c96a910d0ab610e44f1819d0806106c699416180960582126c1b3023e093455b911c849b01e404d822f00561b9c0fe81b3223e09340b9904f144217743eb88ae849b026c88c41738216076c1458771250e18c4409850f119e139c27185690e5a0d341728a0102e60ac4549810f171108be0d990ef00f206cc09ac1351051082e1ab869e83fb2ed4ac28790836701e40d983e70c36149c8f486432b2906ce0fe81b300f2026c105861b0206135c0a8915f285a08543b8828b0ad246441e290d4842b518c03c420b8dce07f403c809b0216186c0a884fb22be22544659013002e4d0486a41fd80f207ae09a8526836701e4a4683790a4214a41ff869b049d06ae06f945a8303472c0bec61923a101e600e80792221058606f932082870a0c0674137803a3ea209ac64308a1040e30d91ea81a30d5c19840cf81be027e1ab835280f30074349406f8c9a1142031cf41002a444201ad053000e419a002cfa1000a3e42019d0990c32425200ec01d084e00cc01a92d4807f004c01bc6b1202500ce2138033006e006c00e8b5901f6148429492d500c600ee01d815d0b6a511ca5085f28077180441a859509c900de2138033026a00fc00d801d0d0a2d645a192d500c61ce432e825d1e1900ce00e84270f7e00cc01ac7cf00c500ce019803f003a177455b88af0f7e109c08f80630ec61f5c01a803709ce138c21184030b6213e41c0841b174e00ec1af822f02020bdc2528663078500ee172954705ee04da01bc01d007e118c21387190bba00cc4578763023e1f5c01a83d70a4214a401b815d274e13f42db85690206048c0018001031e54bc3f3851510d20584564842d00ea3d2201bcab70c02106c2ca86cb09ca0bdc0b980d0806b00743df842700c618b41db85210a520c641898037094e0574a3793a709fa16dc0818107006a0bf44d381ee806f0c64300841b29aa51bc27284c5007200ec07e953f041900ce01f801d0bba2adc45787bf08c6109c1f383ed0e3e2dbc34588fd023e1c6403181ab043e193c37f827d05ee0ca432a8397079a25c41d884a5042a53242b4858b024613bc1c0815d09c612b420d850f007602cc019906300de413a019c003000219640c7952f0fce4b9428a8869013a027c0b08ac908f20dc41ac8841107e1ebc47482c10efe2f2a00ec03f006600dc45f801d00f233ac46b4079807e00cc01b8325084e22fc00d82ed003a236403c936f11b6233414180ce823b18647634079917e0edca71850f0632222c37788dd11ae236c2be83570cb1007601f8033006e23ec21388bf00360bb446c832500f2233400e88db11ba034e0c7857d0fa9033e06988dc812f18648fa401d80f200dc0198853007e233446b8275007e109c45f801b05da2364192800111ba063c3fb87d91162027400e8eca80f300fc0198037084e22fc00d82ed11b20c9400083b729c6143c18c888b088623742d388ad11ae09342f0403796b200dc3e7803f006600dc03c87df0c4a1b5c9b7888711be227c45a828301a61c6203cc0330c4a1b5c9f38427076e17ac290852906320c4c218874b06ea053a01bcb59006e00cc01f87df110e109c38c80790a5e) (ReplayFast.packedGroup 6 0x3b60e383f681af186c8bd40958c324772049c01d0073475c30d911280630884011401d803a00e429784e30062124c32d8161082e100a018c031007214bc27184e7012605f2018c0390dae183c29784e709c60edc0768093003a4d34a2f80d708464ffc20181a3174e181c090801b063600c405782af05a619c404a4161807214bc00e84930cc2058432d40ed80721b5c307852f09c6139c21380ed03b6024c00e934d08464ffc06b840303461364303812128be006c18d8031174e02bc15782d30ce210720bec4d927fd03b6213809300722adc29780ed16b206ca076c0390a5e0edc30640a78c323b82049c3e7003a0df412680930302024c00e80390a5e139c2b4934d07ce158492f877d01da05f40538b590f82155c201846b22f2219c437924f042a186486a901313d23b1a117d1e9265e3b3a10acecd23ce12c48fa40a7803a00e429784e307ce002c5ac80a682fb024c0a640ed807214bc1db88f1012700e429784e701262adc1aa4093803a00e429784e70b0a138c27b82790a66100c26386d70c1e13349e8841c80732adc049803911dd032e771909b26ce40a2049c01b00720562010c169004100e601c801d0196006ca208180807718648e54039819603b45ac84270126076c0d985210a5200e40be803a8403014c3c2417d860615c42ba40398196109c076801d07ce497c5ac81b30a1e00e40be41b389ce0d5407d417da11241c48208f171f9600fe2be8357149100e600e83e70196497c3be803901da2d645a18427012600fc22184b3057205f40fd821481db00e400e83e70196497c2a082f10efa2d6407684e70ad20d543e08557080611ac0d9907120823f2c06ac0db01a906ce0d980d924fd06ce8028fdf01be03520beceb905c23a82076c0cb003a0f9c92f8b590a821df401c80930a1e006c2d4803f83b618249b382508073109c04981db003a0f9c065925f06fa006c01c8b5901f6143c2d481ff01da189401f40ed87ce497c0ff803f07be17ca01fc0c9007e1c8445d8201012d032644291ea807f00fc15880ec8073007496a801b16b205f45aa82f52b0e00e427180a78f82155c053403996aa0bd430793db003a14841fe8a8f0072053c064819112e105f61f3801b151605f498385850ace15bc1b288908127007406581b3048e2d6413582a322b608bc049914e845f032c00e83e724be06cc1238b5904d60a8c7ff8f371d66011c11742a3803a0edc3f482b30a1e475483d91cf201e18e4761426baaca51048ad4247803a0934196915a836700740bc81b2845f418c8b480cb268a234c47884b3060609ac37e41b385da00741f380cb24be1df45ac8b43036643047ef8ea120820edc06c81250a1e4d920d9c0cb05da0cc400e83e724be2d643be8427069e10ec117907f20c618b418c81b3054508be06582ed003a0f9c92f877d06622d641a7843b16860d44123801d07ce032c92f8b5916860edc28782b9045e169a1a8ced1203a45a43b683b6869f00741f3925f069e422483890811e2e15f41ab8f0e869f00741f3925f16860d3c3f48247848e453a1a7c01d07ce497c5a184270ca62b6c2288246866300741f3925f0efa0bc41969063229e4304123ceb31e6e109c06f87b30fc62d647ff812502d203d427484e30a1e091a196d3db29c60c640a7862d26a50bc65ac8b4285db032cab282c1803623c20d5c57d06ae4a2a065c0cb01af05e400e40cb9142032ca20801c8197032c02180d7058222fc0d58fef22324444380904e8357032c06b82c1117e06ac021421583c6085440b88150fd622dc36c8201203906ae0ed80e90e32093c0d584d685c33a5c3f08eca858322542b042b9a33640148ca90710c723ae2065c0cb21de0ae406580d7102200741db850f0fd222547539119223e413c31c8fee8573032c03c90ee81970074a2080cb00861bec26b80d70ac200741db85210a1e1fa444a82150572015476191d50c72403a15cc61b0a6d032e06b80430df6093c00e83b70632143c18980cb0c36110a159c01d1132124c31683b72996180415c42b19e9e176c7a440d7883a035c00e945f00860ac4796904f008e158421d8895223222bc4178fee856300741f383ed0c3613ec21d8845096e41fc44a91e5008e20bc80940d7883a183400e862d076e0874abd93c502fa14a418983190c021c22049c01d00ba194406b801d00ba124c32894cf158e15142c48093058a214213ec1e923c9035e00e849301ad08be06f83572a662354117426ba2c61dc48b44265976a1794041424f80aa0144868419d80ae2ffa06bc43f158e501422a8589033a035c29092f2849b007402f84930b1e38ba123d15b1d66391c7ff422f8ee251f2110c53b090d08568e780550b4d025e04b91e483d3186c88c417d82fa2a2a0c2c6430dd105f62948521003a199420341738b9243520acc79d223904c6081911e819f4fd42794079a8ae1072021c79721fd007603c801d023e05f40f480cf003a0fb4419801d28c6033c098804302b23e1a021c2150262033c02187668263006c03c404380f204c40be8b59019e007404d81fd023e288400d8043044206143b480d9218205cc23390ca830b06148604221a19a431c599882f1fd10856067817d0262007403c9463076e28842878b592aca410410a8f891f163da431c8e86842b010c7ef93671d41033e0be801d023e))))) (q (q (q (ReplayFast.packedGroup 6 0x4d4069815321fe109c5688719223e06143148bc30f7a1d3c8774185841a43ba0a9c13521fe034c0a981b10c52447c8779111030a052c0688712836343bc88f81b1217623cc068424d8af605b20a9c0d3049a18a4191815320a50936877911f076e42bc106c3c1223906c628d85da82a706144034135826a43fc2138ad10e32034c0a981b1064244720d8d11f02db0d5c1df41538e32038c190831f20c2417c1ab817c826b046c09a8f91226a440c38c8ad100960a241ab85c7272e414c1919132829728844574135826a034a08dc321288244d488191330e322b441ab83bf063e414a07fc0530aee037414283570e9e0f1492d850b104a1ddc3ba846d100222040b18165267a05b407784eb01a206c207ec01d221d034e01a910e810b3cb45978f8c806b4464000c279003e0fb401a800107ca03fc23a8781010a0af437f8059115e17742318b6f09f203f406990ef05920a2c0f88b772535034e18c820d1355021607f83e5006a000413c814b02a61c6488f806910ce493c06980850e4a4a1c08d40d3825e22cc06988f482a709e401a83e501fe052c191911f023e1c642be92990a1e054c22087df110e1e8c88e4153825e22cc3d188f282970c7c88f871925320c84827851f223903fe13c801f07d62904888403584f2007c1f681530a820af41b38a1f0dfe047c38c82b7008201641c0814b01fe287c2a08f9107c243cc58a8034829709e400f81530a82287c1c082bd00b201041f682b70e32047c37f83670c9e0c8c18f89e50726052c12684b91f224c6c879415384f20cac1f281530e32014c12680df01b63f1404283d682a70fb4195842707ca0adc13c832303fa047c38c911f00d221ac468857d08ea3e3488e8ba30ee24c240a98bbc87cb007c02e92d504f10cae1f680b907ca0fdc888801f07da0cac25490af0096206a1fbc3e5222209e400f84c1140215a41a6831f064242bc1fb83f92612234c3dc80df209d0fe67cd890120bd0fde7ce890120c10f96a20911081ff05543c080ff02950f862a08a1f07020af40208321063e44cc8a9905287b30fac1be439b8afa2e8a126c475084e1d4c12643718ea61aaa195c5cd0f4a3c6a13cd119003e444c1b8911104f23e341958359215d0cae888904f0656447c397839a84f344442a0911f16f61cbc13c439b864644721b8d463003d0cae50f87190a820dc41cd832320a63dc4825841906550e6e1c0839b26160cac87e84191f350e6e7c890f3073644ca1b8ca1f0e320c8418f837087a3038c38c43b78af642ba0bdc17b21e90e0623a847f1f210dc682f942b20a509361c8913d08ea3e420e8c425018221740e8401fa23243fc00f824d06e20e0423a87190d92413c8778f8d051212149728857064213d488e43b58f42205a1c0c24d0702007a1b8c24d003e0dc41db83b507d6497c19083190e3255cc02a8475209e3cb488e80df2776147c3ae885724d64b5c41085690896445c03b864127550ed61da83b7a1de1b2438c43b5864211d488f911d069e1c621c6d25f0bb90dc6126801f06e201541f5800b00ae22bc042856086e309341b8801e87031c643648380870b0b442b0434f8ee215f41a7437180aa0dc438c80db1fde021440842d389ca527c27342a3870a0da2126c01f22220a8c82794411f1a0a24169824d21dd0b4ea208f8d08fe0c8488e90af042e13d2151c01f07d60c8c88e831f21de00ac88f82d305450dc62338380803f4464889801f21fe413c28c8371222201541c64371a09e51047c68331215d01ae0c6806a803f444c87f8371076a1c6400f90ee876b11d4190839f8e324c2c88e4371a2220dc487f439188fe44f21c6d26b0af242ba1b8d44106e200ac1c0c31f21dd0dc61f6911f1f1a11fc1448371064202e21bac34d0b9d0dc61b892c322390dc6889851722390d662bc844686a7497c4054351a276186489b434f86ae1cda198c47f05122072196c47f05124b0a178c0471e610bb602f84891c5d0b860068214813f5514028809e832b11fc0ca42d3884a229c23f87868597011415942b9808a120a158c0130a9507a61ee85808173443c0f4911121de02e432492e305720ac488a911d0056186488d911f16be173c18290ff069a10dc03090af0e92038c2bd8511093d0ae688a82cb25c6447428b88290c9222247f7805f08ba0374a5788af1e5a0ae43d6804721fd0b2e971911d0a2e20a43248fef01ba0ae487f804d084a1fdc3dc94af00b60b2a15cc02b223e280450d90af069a3cb42bd8a48856715ec36d40b9a22a43bc88982b1215e02e487f87f70ac22d7c7f7812914423cb205cc4c10ad228041af834d1b36158450d8f2d017229247f784ff10310ac61f482a391563e320e7c0df031e073a0f4c1e92221091e7988013264107a688a81e9221e43bc1f482470562087c45582a28563518c87f42a3a1fe222441e85170a3209e6116911c848f4444123910e84d70d8c2d24247a22643bca20911900560fa413590b5228e3e4c23f824720ae0c8c3179145032a21fc8834247851611fc123426b87d2366c1268643064618bc30a42518c86017c2448593087d091e12387f3220d0936857904f1f1a1fcc23f828b21fe091e50084c1069a15a494f42219f3a1dc47cd4215882a230a0d9c1610c19068e351927e82fb15dc3b894250df21cda0b0c52728ae04c2090c01d04e1) (ReplayFast.packedGroup 6 0x18b48ea919b1e9e2f0c12187bd04520dd44064089810a510419380930e32517c0c683210c5a087413280f1223a43fc88f8089223103c60429441043a024c08d9130810b024c1909441064e05b438c80f10556189c59a831f0a7a42c40c380852372462c8e2907900a6146c4b5925f02c9021618f8093064216ec4b5925f063e02120c3d1c723aa47fc844930b0f3211ac00a88b524f63d3a0b2c3570af615641248ce708d61dbc1b68b7910aa31f2078c327064242c40d8818901260c840788187049e497c0b24187830e4632078c31f0a7a03c428c896a82cb0c8418f80f1086a00540b241b1a38e47548fc942b23fd05b6a20809306422b4488f871901c605b41558627063e444488e910f21fe413c029851709560d5c5c98249181211ac43e876f0cbe2de488b41a3813e506c984418d80a61ad20c3d1950e5e46620bdc047254e027a0b6c279221d05967a0815b96f63d22078d07b21061cbc84340d38aee10d2065c27104f2448a042c61b010a062426b8635086902fe315814b0a4d01c6038809380ba0a7c18f80930c1e2a3411a948b06c62e0416b84d081270c7c02e829f2a762b6418c849b029e0d7c1728389046102262be83570ee20d3c9cb846b0cfa09fca378d09118a03c2038c071012601c410e808928821c6406587a901c60c84316824f01a615e40ad8357089a2f0c12188030f7a059473a818d04fe0c7c05f817d1fae3c4c28d8057172e362a0adc61b2069034e8149025205615ec0b6831f1f9d032e038944101121e5c00b871901c60874316824f019615e40d140cb81c60c841f691d50af6034c18f88490e3a05b439f408980e208743168001221245347fc9441226215dc38c83571786200c945945f1e69020641b910080e31f0c1908071231e51040388719064e093c04083730196056c8f083570afa02243e3857d01b6034c7a1415b82b61f1c2be83570c4e036c00b861f0f7249fc41288d308d61d5c8ec415b83620c7c84f40cb819647841ab857d0112056c0a9903101aa3d920add02f1ec6035606d80d28113497c02b80c312ae02241d282a28197032c2be815b24663bac8188475002203520add1db02a711d41a740cba46a40cc776847501b6005ca79922e8103510413c90b315a23fd489f912f05560d5c0ad831f063204b45248f3280e3510403880810e32032c155918d0bda15e402986270a2e228c43d88630dda1dbc0a984ab08d62de45d9415383ee402a065d18d0bda4c2c23a8538810301c4a208327215a2b4488591030a2e0c7c826853d0f3225ac1a94071a8820c9c127820d037a0aac3138719063e0c6429e8071025a0204065815302f63f6478a80150f3105ee2bc80e3002e034c3cc8f1882a740f485580170f31032e18c831f166a0aac985817b08d6203c01785f9218602ba040c0e323aa15ec040902901a63d7a040c57b0a2e25ac30f861b07be4862038c31f0a7a2cd418c8627055612bc06585790a7a038c0f8817b02a6020428c8071002e034c0c380571e3102061ab85791b164bf44518cab04921a3c235887d0ede020432f8b791151054e780903d02a642aa0bdc5790cee145c9858b65114632ac560846b08e621ec43e886310421bb437586210c361dbc3cd83a10aa60cdc204870d132622f4464836b11ca4d3c3bf82bb11c5032e0bd80cb0a32426a0bdc70b01c6189c28b82150af610d44b5817a837b510410681bd04421c6411e8247051e40e400b879904810a3e5bd861b063e428a123c61b248108f628b930b114611ac23a887d1042186c91e8e7511c609fc121927b1ecd088612790d104424894814857b002e10d418f909a8443038c8ea857b06ae4c5c40241bd849e088438c809103b608f41d38011037a1e6423a8241863e429a11ec57901c6145c98588a308ea21f428a8821119e188430f824706ae092473a88e30e56058c3b98241047a16bc3ac424783ee40ea110c24f21a21c2c8e980e30566085628b8ee5042a4882106d441049e09e456882ab0e320c7c18c820d025a2e2c21a904e841b22fc21a86db20bd06c691b9033277e3bb20c3c0dd24fe07dc23583ef0a2e02b474f80b3030d05ee1ef861f212d056e02a8ff51d560c7c82a93670642147c5d4415381ba146416f414b87d212d2069c2430c7903067a691ff0486238a04fc0472575021630d9191008e3d12015c0e10a3238a2002c13b09c90006002801d0cee00048874005a22619dc069809f010a1c642a083e7018219dc069809f010a00ac38c9545029615040ed83e7000a3fcc0258335048d052e33b80d3010a027c87780d18c9e1142015c677010a034c1bc802b0c5a43ba042c09f0cee034c1f380d10e320214060cf8d051e0cd45c54085a222052c857867701a62884aa280d1013e0f9c88f857b10fe18a4500911d069a4c2404288d2813f030433b809f036205ea060d0ff02b6054c106911101823e320adc67701a60f9c04f820d02a6444488a815b24be2e2a106d0ef036319dc0698079013d030623d87cd0181061602a82f082a719dc04f802b21de19dc069806f013d04d6a31911081a3027c0bc80d2813f444c87f813502a6447c04f90ef0e320a14068847b24b5027e88f90ef050a027c4578a212221027e04f90ae81a33dac06e82850baa3e0c2bd874f06ae0f144128221100222041918163267a3dc407780d082a7)) (q (ReplayFast.packedGroup 6 0x36c19a8b8b042901e601890ee80df00c400e910f003a02e4877804d88ee0742018c031004e013407e9112809b009c01880a1222500c619080271f1a009c88e84d5004e01340188719286e4442018c4d5004e01bc013804d0e32038c0188ad10a36063c924887b171a045a018c031004e191c313885f221d01be18f904e809b06c4018c031004e3e32018c027006a443c0139113004e44643168027063e069c026806f0e3200c4899910b20be15e4144844880631c64316904f031e01e41328ad1064e00c2037c027223a009c02687bf008201bc87f911f05124ed4857404d804e0c7c3df862d01a201841328ad1064e1c6488e81a7209e063c018cbc90ee2447a013c4cb009a009c31383eb0481009e013831f09ad009e190802702ae030402687190062143c28f84e70ad247dc0c783cf23a5044e2be8b9e806303040ab8719006247dc0608157004e1c64018816b239d00c623f8289042e568a013c15701820134013851f21ba47dc28f81a311cd009e08f80270062436406f91f906ae05845108f48806311fc14495a310ae4b9424290dd065a437a013c10b003a0c642c789a3147e1934a468113004e55ccac18747087a00c41a6866b0e2a15448fb90d923ca3d248fa818f0e0e090c5bf41578642013400e81a5056e055c060811f0e3246640c7804b07d606cc0fe817d0a1e138c2738569038a00548ff81b708ee1ed45de834d0e460b94a688bba838b07f40c780df09c22404437834d05ca53440e2819b244611fc5de8723177507169128f09248505f60c7810b003a0fac0be801523fe06dc23b857d176e0b0c5dc41b7866a3d7a0bec0df02f906ce32786ff06ce4ecc24882910466095c39c91f723a61b743c041a582ae466402684c1140215a41a690dd1202068e00a825082af030428f815702d7226c42c92b7109e1c620abc61f0d26030428f804d02ae147c00e816b0a4e068c86c9195098228042548569069a0bbc7a441a389ea1dc442b8797119e13045008569114905ae8f990df233647e4254804b01be03b41c8415784ce287c020823d2192465406f8390822700742c789a3147e1934a4682d32b0615542fb85fb0c05030603f804c817f007423440b781be54ca026c27109960c840d280bf009a02dc34984770182000c858808d063e421a060c3590e3102de02680110006069405f8113016e11dc06087cd0119030631388f303663b3a05bc627018206cc05b4113809a02fc0d2811302d60c7c843908320f641c40e2815707ad05ae0d28113017e1c6408581a306b20cc48c64113834a0fb405f82b7009a000c18f87190a7a16ec11091cf00c611fc4b28334809b069405f804d21621c640f5804b0db621bc8e9819b23fd01360db816b063e16ec026907b04f61c62026c0e1009a1aac8e9404d809a292c4319257022603849c6824b0b5a282c9e4859d1c7a11f4238861f239a1fb413c91ca836f0c7c38c85bb043a012c3558391239d02fe13884cb017e06dc5108548847b28842fa41b7847a06da14cc6a11e8908f6313823c851f038c06e8fde847b0fa4120421d81c6038482041b7834a06dc10e827d049a08f213ec0e30e4d09e62089333112d093628b879c836f186c3ce81b721a908f61c8827c83d7038c55141a583120f9c3168241034906ce18c8b6f06260a620d2c321047a0c7c0f584cb04e201e4126879d03b6072c3cb81b304fa0694349424d87ce00541289563049909465108f4c849b00542fa80ed1e2e3c7c1268f48849303843bc41eb83d6132a123c04b0af61eda120c3df0a4d07ae0c4832103d608f4138804d063e076c0d9869309ae1e742bb824a847b18b41f394150a4d05ae18c864705420d9c69e816b0dfd0286050803484634ad428b846b02bd07162d6885703962ecc0e28656844311dc2bc9296809b0134027918c843b013402590c8842b11dc0278370841b10548e541bdaa564cc41a6938e836f018432880e30a2e16f20d8c3e90c4e4b420d1d1cf23b60d64841419b88ee4baa0c3c57d251505f6551885d0096226c1c8922282f7059c99a41578c8211ec144804d0a5608ec1878157103e111444e844f27a1059600a8f1682c300540bd40ed802a3d3a000c189000101fe00e818880030004894407180e203b4320845100fd03b6414807f00e21c7c0b040e5818a26c2065c277104501fe06580e500fe01c459a816504e20d42065c07f0195039603f80ec813f0e4c64f88270e8901fe03f818900e2027c03f80e509f505b632386a50b3e264a072cb3502ca149a04fc07f00e2039404f832102da06dc0b685170c42186c016923b08ea362c38c416d8c820c843f8409f80e213ec02f864106421d6c04f89e51cf90396293807f80e20394967912700fe2cd40b2882280ff4b3c89391290002208c190807e81cb00d4313807106320c7c1558321166a10740b280e507ae447428c80350c8e3fbc5b789930d4a1a9c3b7846b0dda4cb451840e58a7a00d407284bb0a120f5c28c89672595059632382d10eb61aec2a6411b84f24402078c7ed201d03060088ec2813f008c280850304a2163417640938a2e211a044c0012231021699e819b11c501c60388271222601c6038832101260214a2f862d043a510438c8089216203c408d8bc30f7a1e5c0718357018205f404f8f48823746348e991cf1e820d5c0d140f1831a) (q (ReplayFast.packedGroup 6 0x61c340834d0bde025a04eced105c247aa02dc2991d05014650084c1069a14fa01ec01b0299008600d802121b61714010c01b003a00848e18289004300840288b59000a006c189901901b600f47a54051804201445ac805b05d501b60a781bf2ad5016e02d80db007b05a408b812900661f8c40b840b16aa0b9c079812303ba00f202dc00511d901465ac8005009b186447c402180424324010801d231600840028b59009900ce02280db022e00cc461404d96863ce416490051d72464406d811705c200ce3f1850f00cd008600e8033219e00cc010800507d63c7c75080470b8a436c02690d925ba014486a4033806600145ac801d1e7e3b048068129102e4cbc8de403380b600840028b5916860fac036803320320c0c35b901725ba404c028c355082a07ec0ba84e68067014406d87b90f66205c3f1809d00ce143c170803323cd0276002932f1e8901b6028800516b22d0c7668e8f01b600ca02dc05b16b20baa02dc11d00a200145ac8b4301b60cb43d9885d0fc623b40b480670a1e016c1fa406782d2036c27184e709d215a407b87291491016e3d987e30f72205c17980f50daa03ca026c28506060b94535834d24b900ce3dc881706060b940f1834d03e24fdc11d81d2804300145ac801d16aa0b9c010918b21922d0c79c82c9200a3ae408b812901b605a43f1881701e603dc27484e30a1e0bcc46140218042006c0ff402180422d6400d80db006d008600d81ff16aa0b9c00d8b59006e001400d805116b22d0c3d987e3009a00845aa803305f6060a026cf4b23fa4a141ab84e90dca2922019cb5505f600145ac8b4300a2006c3d987e30c323d140b4928509d21b3436884e509c614c4163834516c500860028b5916aa0b9c0198f39059243248028eb9004241c2019cb5505ce00145ac801d0066127479f90cf20f23b04010900c8067001400d803300a2011c5c1403396b201343468032809b04dc0028b5916860fac25c84670f962e340268fdf1d42410486c8ba50de60ef48f4404d800a2d645a1846716aa0b9c00d83eb0b522d645a1804d077a0d440648357069d013680b8ecb00423d22019cfdf01b24102002cb5903b6001402d80331bee280412d9557118e0bd41b181bb07ba10a415a400587d60cd40368005009a0664960821105f60c6c195400580da001400d801d009a06640f8809d23164664838919700ce464204ed2c105f60664108820f063a053a036c13b19da04ec9ed801b07d62d64026819904de0cec04e925f0636047c0a782dd2656118422f833103221494036409d809a06640f8800516b2235c96a804128b6023e35780d901be3f72026c00500361fe2019c01b029a001651083eb03ca497c00d801d16b2076c127821b026e0664960826f03e2083c10882fb029e001419b8641260e0d944b8862f0b1619dc3c5831b075a0d1c3a08acb0812172c04780b300663e9c141937b102e1f6404e85b30f3d00ce18d824f03c6205c3ec86810506013404e90d1031e00ca19bc31b0585086e0f2801b16b20c5c191821b026e4b0417d83370655086e18b93db063a0caa0f2c13b27b6086c12783eb003a087c00d8b5903b604dc0cc92c104de1904983833b27820b7416780e5265619bc2228461066215a44608731081218bc13a81e50646205c937927720f6403c9a28ec286a3404c7478fcb2866406a1a7c0d90ba64fdc40b93d6800b550c00242c38346007416180fa8347139441d81a2868f0074abf433781f6007419b831d05850cde272883b063a068a198ce7f09cd086e5aa82f50036076c1e6821b033217ca072c05701c904ee00d8b5903b62d5417d8137033209bc9e082db0276139427185d70b2a550c198413b81f604ec4758331a88e023a072c14f04060392196c0db2a650cae0a782032ad50c4e7a5801320310c3e79f801320190bc680880131e850bbe5ad8f3884cb09948ef42ed96b200da175c61920250b261648f3885bf15dc26d42d380a20b460238f1e8593011486441758a1e05d215cc7e325090ace1f592da85570d8c2d142a38d86132430090e329410a7e1758248852318648f54289803a09e630c91bc816b07ec05a41678f2a059c451426984060752133c1bf03a909968e4882b23b5025604a91d684af0a1423a826884a316ec26e423d8c323ba2110c6191df9085e1428fbc838b071487341fd8c323b6a0f5c055008e3d5a0eec1f103c502d605a8839145106d60da92f72ab5074691486192461071630c90e4836f481c30c9202836b15dc923418d831a1df486841b38aee49da0d8c34d1499030632780c0834f08241bd41a58c6a44520d1c01d05a503b6076911e82fb19049e8416b8cae06d209ac01d2b05045e06d82b881a3185c2f0407980e243d2013c1c1004d01c6038803080df03841a340259f1a01bc8898079004a443c0688117026a1c6488c8157a50e4bdc0ee411781a220440448b5f21fd034631283e707be20a2027d3c71106136a012c06f222601e4068802508ee0e7a012c06f01a2045c01a88110f0600942b48b8f105100963c186230c8e013c23b842707da10bc5cf88670a1e493c012411782ae0f4423b8427022e44720abd11f0aee111c116411795a20232049c881116e024a068c3ed006202e2060c367109902861f592ec80df0074887803100de007405c83eb21fe1c64408808b1fde) (ReplayFast.packedGroup 6 0x5a4276870716ad0256191809396b20a3c5a180831d96420c86c8f4923ea405c09289a102d213b4a2540839c5a0b446fe406f800a03048c74051801e04dc041806d00764b8c04d800516b201bc04d8005026e4b8c007806d0a7a02d438b8677084e2d64284864101260254169800f026e01b45ac824501364b8c3dc84b90f5a205c5c6805120f2039c8e2805f093204aa028c88300da02d432082510ad225c40284095848a0c3c1898b3f11f223dc2dd87072666341445c939109da14440e7805f1ed9024e83e8f4323ba099480891d723760364aaf87070a3e2a42041c14d007602cc5ac8b4325c6026c14782d30f721eb440b888301ee4cbc117901323ce152c8de406fa31e023c064403b80760532036c0b5063601469ed806c8077003c09b803b016a025496082fb00da0c6c04980cf013a0d940cc820f03e2190400284bd0ad20eb44f2875f0b22175c2ec927b00a2020c0ed827511de01bc2d4409d801e04dc05a92c105f601b40cc820f03e2024c00283650c8212f42b483ad13ca1d7c2c885d924f6085c0ef881724de047a04ac03b01262d640078137012a02d49ed806d06360914127804d01dd025601d8093000a2d64178800f026e025405a864127b601b41e68365063625c4172809d06ba279404b875f050a16442fd86c3265608ec3fd40958c82027c18e80fa812704dc05a800f0c822d6421d80cf01264b040cc826f05f607c4036819d06ca0c6c3c587470ad2014600281e3102e220402881e3102e49bc8e489a522f1024e09b800f0876033c12780b516b20014284864127b601b41b2831b0f1625c429e8741075a1d7c1ad85d90812199c0ea81f1012a09140f1945b102e2054187809311ed01465ac80df006d00ee0a6824f01a204dc08992c105ea0bec13781990076003c5ac81db27820f3416e80e526561114028811d01e103460688005231d034601d824f000a2d6458880d0818300145ac91db0182404208fd1db23922b247d54113829a044c0c68b59168600ec0284113807606345ac8b4301a300145ac8113006e036c869405181a203ba01dc14d007604dc0cc81f125820bd417d826f001e2d640ed93c1079a1aec995844500a2093c072811f21a203c4071851d1f51047e08f811d91ba0c943dd877a81e349c47614051826e003c137819903b64b049e086bb265611141e681f105ea0bec21d800516b203948e48005028a0cbc7d5403b8166003c09b8b5903b6047407890d10c6e21e4173803b00a104765ac800f026e0474059818d08762d0c091831b0c6e06fc0ea81f1023d048e12287ad110600dc47780df0af215740e2854f0b55047e068945a823b188c3c1831d0c6e06fc0ea85e902d9034606e80d08227119c0e840fb816a01b40df836105f61d841ca40cf816a4f6c18e806c813b46948109217212607ac417400f801e03ec04e83030ae255b405a81d904b2144c0a780cf063a1c6a07fc0db0f6221a41bf409d81f60c0c007857103b6027207dc00f0be603ec322825d2ada02d40ec82fb28ea01b41518363054a0ee207dc5f3001e076c43840f781ee3a3a007c01b001d027604e93d2819302f4177918b059216ec9c6400f829a003c51080c881ef3b3476086951d9d032600d82ed0192003ca2080dd16b21a0422b804d809a0c4a079c46723f103be233809681cf4dec7d340df81ba136c12891c281a3038c3b440cf8bfe157c3b595228193006c05940c18d32434a007c03d0036060406780c101660bb400791fd0aee037406480550f720a1c18880f28193003c8fe85771ca20374002805516b214248f3832721b60d5c07f91f50c4a36545e180d1100606640b1859901ce03bc55e400f801e032427680dd027d003e148800f05be186443e882110d206cc22280df1ce64352079c50f23ea4d3422b8fb0818302cc067818105da015406e80c1238647f42bb80f3086a0a1c8428517064647ea079c577001e3b345ac85f303324b0413781f105f606743408477076a2eba060c27909da0374060800f052213b406e805505be4e5430c887d08ee21a40d9844501bf17cc7d6924b1d8d033e00280b3019e2d642c38f41201e474400980dd0f5a220c85884da819f2d6401b805516b20374067831323fa3d2c3d885150356436a067cb5901ba13b402680c18c3204fc8f540b585ea528a059c0050129029630c86171de902760ec8513069221e202dc0db019d01468138f5d00430ae408b4005800a008402890db060615c40b940518b8a001600e80050053006c1ce400580420fac00293db06ce1bfc18182f5013a17ca002c029004200141f58b5906fa006c1898fb123fa3d2c80c805101b60e6c8e84029804200141f58b590d8e00a402d93db0c9e0af41b386ff05ea027406083b1029e094c1078233014a0f74ac383230e710276a0a929107720f740f3405b96b20bac01083eb06fa00145ac80db013a016c028803a813b1b1c21380fb0a1e02743558680813b2ccc08987fc805300145ac8b43004200a402d809d201e067c30e9291202902760198051041a3b0a02dcf41033e18749488f4680532d0c100805b0a821bfc17380291d1e3c448098f6d082a02d2014c0db0f721ecc40b87e311da078c03381690066143c07986ab00523a2202dc201084e2d0c363801d01f6143c17586c701b61ec489e86ab1186145423a805b013a)))) (q (q (ReplayFast.packedGroup 6 0xfc0029441004900fe001803f00aa001401283e724be00140c2808300be173c182911922220d34142822b104a20044408167215d017e002808880ab000c00288a0807f0014001801d222500ee083817f06d1003e2e7830500f613fc50940038006007c0028025001e186c00290d50ac2036c5af9012803f00142e0400f8f560eaa001c00f003e000c0c4402b81ba404a001d4410d2609c4003802b043e076c02a803f00be019c00180570076030c8fb91f90a2e12ac2bb81f708d6405c93d80ab02660ecc15782cf15ad000e003800323fe47e47a785170486281c991924c800701540028577000601bc7a691f70486095a033c091000a019c92f92610c22186c03b91e880cf15dc02a800500061e7436d87268007015400180151e9a145c26e807d10fa0d3441081cb0451017e0158271000e017c03391ff23f2103c768406780aa15dc04a81f3002206d403391f6812b3b3c3978eca80df15dc39780678db6436202fc2710056001c081824d0aee0014003805f00aa09f4143405f802222d41c68ecf0c22184c1188742807f09c4015853d0b760154003803f00be497c193896b0aee422404d806680bf0154003805f09ae019e858843480bf001c00280ed002a05940338f4c807f0154003803f00de00140dc403f800e00140088481116a3b3c0e4829e80571a4c138802b007e0c8c02b805500be030c01d9083013601aa02fc0050372001c002805f00aa038421a857701e5017e0088481116a2dec765403f864600fc78b85d1210500fe002800700aa017c070803e80bf03b400a815b02c900ae138805f0646015c02a809505ca0c7430d802b0186026c83f806b81c214644cf806b1c69026e00381cb03921fec0f1827f102e49ec42d926f08d628c48bc8577211100ae19c8007000a00ac03783d71d2e173c0f98fcb01ba516a015ca39090222d417e85190aee15640a7802b08d6031414d863a812b026c93080050372188c02a80050a32025402a855908d6057c38c409b800a07b40dc805501a6024204ac34d000e47ac0fa94190d12204c2358821277249ea048c0070205017e191800500be0d3430d907f0fea01f645780150b9e052202fc00709ae152402f406f81c214645258435022a15dc768405f80aa038421a81610aee3d3a00fc00f000a076c02f806f00660014889910f223a145c10f801f222201f488f92cf222e024418d871919de11142b08315044a4cc2048c00500ae444c88e904f0e2242ba03ec00524be4984308807784621c62037c05f001e01f40028f2d008e444c887911d0a2e444403792cf222e02440238005069a1c64071857919de492403b82868123024479691131fde0ac41f1911a80df00148888f2d008e444c887911d0a2e447c2bb8095000a01bc0238003292601dc0a040958f6e42ba048c5cf102101de03b93ac80cf03840028577053e092412583a303e221ec2ee840b171a36ec3ed405f800a003c10f801f00ce4b8c002821f003e443c888832300aa188c0029113209e146402f92610122447c2b08543063a030c02b831713ce07c4a2e8867012a10cc14d828c812b0d840cb89b0812301542ac846b02be42ba02fc51901c201540028ea70122025488f831d0136017a04ac0051d4e15dc1d1816f2229024600280910129026e3c186471d4e015c31188bf16de0c5c0a7829b12f61ab4487846b222a111420a92d88123001475385770746105488a4067800a087c00f910f001e444c03e911100ce02441918009000a413c04d911f063a02744578799215d02765b78317029e031c319409b8a32038479680470aee524c0a0843510fa01dc457882104520d342e7856081230c8c002911322223cb4887821f003e413c0488095a5ba447a048c51901c2011c2bb8141086a01d403b8177215d019e0028ea70bba3cb4887822d008e038428c805f822a292a02dc5790db5003e0078082807f119c0a8400f80be0fac92f800f00e6001438c80070c363d148e59013007e47aa007c00503b6443c0078033884e02e2007c00507d601cc04d911f222a497c0028fef0e32036c88880551bd237b40488f2d115e025408b805b00660cb43ae87b100321f8c88b8411081a21bc23987d100ce008c00784df088a06f204dc3eb24be00147f791111e5a00fc38c4095800a22bc7968fef1d4e10540198718812715f406a405f80be4b52041c0050ac101f6002842703b602e2037c3570e31007e00f910e80db001420e40518612080c186832a807711d414280550076207c433836f192610aa027c47710ba21bc3a8889a809b014c07f403ba49e495c1f986a903c1008602b8acc8027190497d400f82d2004c02a9277251a01f42b5823f024d00160ed800f026e006c00283670eaa097433f83b903aa0eb419d82cf07ba0ad2002c03b1442003c01d813716b20144010806d000a013417782451e724654a2094cd1f490136007813700da01340078b59048a020c86c91f5202e420c19684ed11061b3c39991c10d3a47da026cb5900990016002918f00a22d6400282f1018100865ac8b4300a204dc0078641000a01bc1478093017a3ae48cb90c9200a0b2479c804f134205a401085690fc603d4173812520e225c418a81bf296a516a049c00f00a22d645a1806f012a024c9ed8183062a0a3c00285090e2e0b4c6fe90d91e9247d480b91e523ee) (ReplayFast.packedGroup 6 0xf9c1f4806500d6021c3c682b700f1021e7cf83e70c260fa43088087056e02a634384a2810f0f9c30983e90c221ab403cc06f128101ae1f583e70c260fa42fc878f027a24141d283af123a043c4a2953d0e0a251a032c051074a008400283eb00fa3e7c30982c5005e418c8a7828100a2019403580790036553a035c39707d6184c1f493d90a12021c054870f1e4e141c2d88b070b72050c2f8886500d6246c48682bf12c502a63088572810f0fac1f389da80f30fac03e8021000a184c162802f20c601448ae83e907ce0fac309861122b209d428c878d0d5a1a944b38acb0bbe130c4d9815c80a300841019305065500be3098021058a00141f5807d001200640858323063601441348203065601e405481d906d60c2c156838b0e2e1424aa780871286255449c8969005e0e6415d80bb121502a60108203065603440ec40798042080ca4a832a80df01bc8b5847b22e101be23f847722ed01ae4a7891f021e241a01fc0c3019204b2010c3eb00fa0f9c004806b005601bc03c803f018603245c0832900ee015408d8007018603241f5807d00120424157818b15ae0f54166802105c901de309829304460b9201fc02b0e320f9c0048613004a01dc01f83a5075a08e441b403f87ce0fac04f83e921c20c9c9888329124a00fc0c78fa6807f0fac1f383e91eee42348458157007e424203bc0a9013e00941f4871907d601dc83e8f75211241ec0ab854721060164843407787d6027c1f490b1064e01dc7d5818f0286249203bc3eb013e0fa4858832707ce14644b594690a7a24940c78fa900a649ac03b8fae8153027c01583eb07d242c47d2918f231a111c8384079815201e417c84fb004902a61e983db079601ac1f4871907d60b9419d833f01a6009404f832706d202a486289511262070c49d40a9813e098c28983c280df0c54004861300de0b9418d80a90f2608da037c06f015301ac01590ff00d60236015879680df0024309836306be053c0668255136208d40998dfe80d70fa41f5807d22b61c64035802507d601f47cf806f019e038c1f3857922b211dc046832322cd01be7cf83eb22ba0fa41f3906322b60d648ac406b80d60f9c06983cd05c601bc56b94ab01aa1594166841f269501be1ed83cd01860024037849b059e065ca6f813301524d2c2f3943906960412010c0c3004203e44d840d58186002408c812c81a7034c19e833b15ad034e1d28bb1029e0e0c010407986860d0456b406b87d601ac067807881a30e2c01040cf87d601f406b406b87d601f41f380d300d6019a064c009019d01ae06983eb00fa0344831871901920d647cf80c300d604bc2e7822680d7014c004806a81a70fac03e90ee81a31c6406483eb00fa43bc1f5807d07ce019c18d832305ca0ce41f5807d22ce4c2c23584771f3e49ec0c9851717364bf2067c3ad075e02a2064c3eb00fa0fa48ad407d8c2201f2063d4e3063252fc0a740c19f6a3ebc7d4872f1f6502f60d383190e05024618381bf0122075205cd4ef029d02ce06d80b188ea210a056c01f01423e7a055c03106060ddc18c82e50dc21b8c1b48765092d02860b88030813f00140038024812b538c04a82668137538c04d9527055502760eb81d904da081a04dd52701360ee4a35829c811302248a8409b85420ee2019c033046e08e413083dc80eb1bd41e982f700e9026603883d90061025610281bf040e1d84a3640938632082a048c207037e4d6a03ecdc100e101d609c810080c3001438c4049800a443c00391c680670d7c1b181e8800701f431280330c3601240019190809300cc03e827100921a4c003861b23d6189400287c30c46056428b841d00c2286c7d681a5048e4352024c0070c3647ac31280050f86188c0ac841d0a8e15dc7d680030f2e1e9c1318f45034a012436d90d48067189403e8005222600cc03a8091000643fa048c0050a82009203ac005222218943e1862302b2145c012841d223e15dc01590ff0f4e17bc38c8263069a038c0298f2d11464bf4143887d00ea4952019c07d000a18943138032811300148808007234501f603e8627010b006c3064061854e17bc0308499013202c41d4407d8c4e158400288f080c30184209849901320a9c3d3873b081202b433493cc80df0f5416a89b080cf186c8b7402da5c600b418b806f26a1017e199805e80b30ccc02c864b062e141411b823905ca0a940c9402d80fa001438c8007005a192c9768009010a019c14a83bb26a1021600484d5071e0c9c978900f216201ea03ed2e301420dca02fc7a70bde097c2df403f807e015402f8077031101ee0b4891a80ef01dc18b806f0a4d01de213800709aa0c9c00287190af2014c97684fb00ee10d419181b880ef22bc0e6830512a1017e01f805f00a901be651941306be0f72033c5050b9d017e325861b0566475a02ac02b0f2e00fe0158005004a00fc2f78005004a445430b83170b2e445a01fc00521fd00ae01f805500be00ac3d584ca80bf000ca2f8055007e017c3108067002a00ae30d80050ac23eb45af802b0755019e78387ab00cd017e001803f00aa186c7a283e71156090c30d800500be479450388251102200400391eb0ac2011c03785cf060a1c641a6817b010901be30d91cb000a001c8f5901301261c62033cf071e960eac5af80dd1e21017e1f38625048101560018121007f)) (q (ReplayFast.packedGroup 6 0x457a007c001000e003c75a8ee7000201c400d80010479003e000915d0017000403880b50412007418f9499018e279a003c0010056001c8c78007288200040058ec50002004c002802f1e86444c8dd91e1002a003c22591d90c8a01d480880270bde01fc8ed40278002004c002834d0e3242c4524400f80020014889802f1e86005400991e10e32013480881c70c8a01d2005c001000a0dcc8974007800a5104005800723723b0c027802f00c63d0416590d0800f51040058007001e000428b80050026009c030857928564a4c924803708d621f4467816b0006192c2f782a70361009e009802700c200de002805b00e63b42013c0050aee158400283d10171003ea20800b000e00140078ec1221e01242bb81a10c8a01d480680dd0c4202e48e1400f805e3b02003c02b000e00bc75c4007805600140ed8027001e1c7c0038089220600c602d8060801f00ac013800503b6003c01f91af1e7a0b2c38c400f8056009c002800f0101009e00285f4801f00ac0ed805b001d002e01580052882009c005805d0bf9002e005802f0062474c0008037057a184c0028f4d203647fc2bb8719071e0c9c03d4037800a00ac2fe403180564664309802f000a447403a87ee804f00141d38eae80470014160401d800201c4180882c8027150404f400f80c242fa000c00f000204da007c41d000300dc1908027017a00ec38c8031003a008c0008013001e3d047a781531e99003e0118027001e00dc3ee8001064202f401a804700761c64018801d115e0c7c34681550d2500ee01b8027002601bca2080aa8063009c01b87dd00020c8405e809a803b00c401b400f804e00740074037804e006c011802b0c19009e01b8321004d00de01b8023005623c418f806b00764fc42b0403b80760f2404885608077004c037831906d100c60a38031063222b201bc03728820fac011802b0002004c056915f07e2025c8f591e9032a435201bc643004600ac000801307d6186430a88f10c4e47d4a2088ef23fa436c0ca80ac804f008c01588f08047008c03780270fba453a013c02700de0442013c02700de008c8a740278002009c02a8034804f0c8403780bd232d008e011800503b601bc30d80cc804701bc8c8400180020014061401d802601bc2e7830509fe0e9401d400180fa000400e81470061007600e800100fa0c8405e8a21004d007603e8321084e00745ac80bd063e01aa00ec07d0062051c000c07d000200dc01180a9003a022c41140238046109c172801300de0c641b48387063e0c8421b806a806f0b94009806f06320da41c181d88003007400082ff05f6032a000c07d0046109c190801d006e02f40548041000100de190801300de019402b932700f200c47268273006e0a5c1e682d9063e03246ad80af05d204d203cd4e3063206fa02bc023084e015c0ea8319040d01ae00982c280af01ac313805680d700c40098065063e0ce401b8319011e264c0a780c90cea0b6c05794470b41015e00980650c1e51b4a3a86730d7a511c2324037806207bc19c808e804f00740db402380f2008c00e8321017e448405e81b68047008ca20808d063e00740128b59002601bc05580a1034615a401380370426212a013c01d20f1008ea208026802719041f580130c2a008c1f88056804719041f580130c2a001401188f10eb60c0c035402380260014011405786320252011c8f100461d6c1818b990dc1004e02b80070026183202bc01300de0332009c64107d6531c01880130c4e0e1402b8b6d04320b5c062932b288e55ba02bc31900620e1414b831f0192004c3138b6d003a2e0402b80af026a290c2ec84a1098616840be85608137054401a408f852e0aa40a7408d8c56052a045c01d04ed01ce01780ec8083006c020831f0c1a010418f806f011a033202ac06f0f2d013e888800723a9010600d8719008200c405d805500563e7c8ad804f00e604ba027c02b009e022c05b832d1f8d015605d80410e3201bc039808f006200940378073015a02cc8a7806f00aa026c10a907281372a8c437806f0f12026c0cd91ac8177010405d40cda1de00ac87f40c9891a06a2020c0410fba1072020c07325aa015c020860d115e01bc015808f0972493c87f94192321030e037801d00560202059c5c3005604ba03fc0b30e3101be03783d9015901be06184fb01920264002806f0e3201fc061801701b60852064c06f084e01cc3f280c3813200141ec802480df518c037407f80fe026400280fc817701fc012409b800e0eac10a91ae80df01bc04c408381060262036c06d0133026400d8099010a026c2f940998132021205cc6450dea0f2c1ed83d32a3e0be405c834d067e1d2437184e9257d021604288f080b7014c02d40338c9600ca031c00500c502a62e781af00e20fac007925f0061021e03890f080fb00748ac4079803a433a037c0050d2d01ae37b86e080cb534416384e480a306fc10381d4807f456c015919c8043008419a402fa4be008601080b5004200141f5807d07ce184c1f48611005e014401f853d01d601947cf806b035a0ecc03782b70bce02a2037c3e70c260fa430889650d5a01ba035c3eb00fa0084002802f20c601947cf83e7007e14f40758923031e4302032c0c30192014201fc02f00ca00fc1d6805080cb01441d6802116b2008400283eb00fa3e7c028802f20c6) (q (ReplayFast.packedGroup 5 0x538c04e82fb00a1001e01180058002000c03890ee800700ac000800f01320014003800902f2009400183e704810026000800f0132001401c800f28c6003c04c80050d2e00240058577001e02640028561083a07e405c83150439002e0078099002600140984009800e0f9c00780090c52003c04c8005004a1e74007809900260014012861b02a2132c86a91eb0ee20a2c2bd83c728c61a4a004c099000a505420e4007801e02640028007004a132c00a800f0132001434b8001001200540078099002642c400d800d000a001c012800b08ee4a4c3ce40098002003400a800f0052004400d80e30132004c19390b1000a001c012800b062e00b400c8ba30c3e073400b92ed0012254401983052029006600f8098802300540068007001e02640058013003200447da8fa91f5e2dec1918f748023000400c8015001a003c04c800b0026006c8588011064641ec0ab908280330054006800f0132001400380250016004c0608001001e026400d90b101c6012c00c87d30f8a474c767827b0042028a00cd1cf286e47da008c8e1088e11fc8e7400d8002001c0078099000a09c401240078002001c00c800b001e0264009800503b6004400a80270c8a1bd419390b100360c5c18a80450a7a0cec19e800d00060f7c0748930801b0004006800f0132001401a81f3003a30c4a2d8a65021a41f2014c083001d009e036800e803b003c04c801b03c614d440b401180220056a31800e8023001c005800f0132001400a8011003a107200ac001000e003c04c800b000a00548898f432392071c000800f0132004c8f080052226098ca0990d30f4e09fc8ed867925ee01a200ac007001e002c00a8645004e0c5c37a4027803a003c04c80130c36009c0149413003609fc07186790bc6205c029888123aa4ff48e940299e9e3d047a6872f1e91009e00787a704c63d1200ec00f0132001401a8b911e59005600780990016001400a801d222200c488e401d8132002c3f7803126a100560078099000a005418b801d0f924d4402c8323003605ac10e80b0803b003c04c8005006a017c7964015801e0264009800507f5001e00a80068037003c0308098802b003c04c8015000a0c5c75381f90d81005602e837d06460c5c3098077291609ac11c400f807a010a005c00b000200a4007807100cd003e0008086801700143e14007802a002c003800100e2182a005c00705820054007800b003607f2007c0152882003c005801b014d003e00a800b001e006c110400f8002001c04c800f002a002c28b801d28564c2c23586190036029475f8ef9012618fc001815f1dfd0076005801b0ab90056763800b000e) (ReplayFast.packedGroup 0 0xc0428005000201c2002c1c1000a04dc00280070632)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34241 : (runProg 6 (evenMask 217) (s34241,get4 s34241 0) p34241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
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
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h34 h50 h66 h67 h73 h77 h89 h91 h98 h116 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u27 := (R u91 Z1360 91)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34241 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3447,Z7219,(R u1 Z4 1)⟩,⟨Z1014,Z4859,Z7769,Z1014⟩,⟨Z1812,Z5373,Z1812,Z1812⟩,⟨(R u112 Z2478 112),Z6386,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z281,Z3704,(R (R Z7357 u34 34) u98 98),Z281⟩,⟨Z1151,Z4968,Z1151,Z1151⟩,⟨Z1998,Z5502,Z1998,Z1998⟩,⟨(R (R Z2810 u51 51) u53 53),Z6714,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4056,Z7503,(R (R Z506 u66 66) u73 73)⟩,⟨(R u89 Z1341 89),Z5093,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2178,Z5818,Z2178,Z2178⟩,⟨(R u91 Z3045 91),Z6883,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z715,Z4743,Z7617,Z715⟩,⟨(R u96 Z1546 96),Z5224,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2319,Z6166,Z2319,Z2319⟩,⟨Z3236,Z7067,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z155,Z3521,Z7265,Z155⟩,⟨Z1044,Z4906,(R Z7807 u116 116),Z1044⟩,⟨(R Z1866 u98 98),Z5392,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6446,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R Z323 u3 3),Z3822,(R Z7384 u116 116),(R Z323 u3 3)⟩,⟨Z1187,Z5004,Z1187,Z1187⟩,⟨Z2024,Z5547,Z2024,Z2024⟩,⟨Z2833,(R (R (R Z6783 u34 34) u77 77) u98 98),Z2833,Z2833⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4212,Z7531,(R (R Z560 u67 67) u73 73)⟩,⟨(R u91 (R u89 Z1401 89) 91),Z5122,(R u91 (R u89 Z1401 89) 91),(R u91 (R u89 Z1401 89) 91)⟩,⟨Z2217,Z5974,Z2217,Z2217⟩,⟨Z3108,(R Z6937 u77 77),Z3108,Z3108⟩⟩,⟨⟨Z767,Z4763,Z7655,Z767⟩,⟨(R u32 Z1581 32),Z5266,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),Z6204,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7099,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z194,Z3594,(R (R (R Z7297 u34 34) u77 77) u98 98),Z194⟩,⟨Z1100,Z4927,(R Z7842 u116 116),Z1100⟩,⟨Z1922,Z5422,Z1922,Z1922⟩,⟨(R u113 Z2712 113),(R (R Z6542 u34 34) u98 98),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z379,Z3860,(R (R (R Z7413 u34 34) u77 77) u98 98),Z379⟩,⟨(R u32 Z1210 32),Z5042,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z5616,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2890,(R (R Z6839 u34 34) u98 98),Z2890,Z2890⟩⟩,⟨⟨Z617,Z4392,(R Z7552 u116 116),Z617⟩,⟨(R u96 Z1450 96),Z5153,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2241,(R Z6042 u77 77),Z2241,Z2241⟩,⟨(R Z3153 u121 121),(R (R Z6993 u34 34) u98 98),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z883,Z4792,(R (R Z7737 u34 34) u98 98),Z883⟩,⟨(R u32 Z1636 32),Z5298,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),Z6282,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3333,(R Z7160 u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3654,Z7319,(R u65 Z239 65)⟩,⟨Z1130,Z4945,Z1130,Z1130⟩,⟨Z1970,Z5459,Z1970,Z1970⟩,⟨Z2762,Z6586,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z421 1),Z3878,(R Z7453 u77 77),(R u1 Z421 1)⟩,⟨Z1250,Z5071,Z1250,Z1250⟩,⟨(R Z2130 u121 121),Z5725,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R (R Z2994 u114 114) u121 121),Z6860,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z640,Z4596,(R (R Z7592 u34 34) u98 98),Z640⟩,⟨(R u89 Z1499 89),Z5186,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2281 112),Z6102,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3193,(R Z7016 u116 116),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4816,(R (R Z7753 u34 34) u98 98),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5330,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),Z6350,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3399,(R (R Z7196 u77 77) u116 116),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3455,Z7234,(R u65 Z30 65)⟩,⟨Z1018,Z4867,Z7774,Z1018⟩,⟨(R Z1817 u67 67),Z5377,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u112 Z2483 112),Z6404,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3715,(R (R Z7361 u34 34) u98 98),(R Z295 u66 66)⟩,⟨Z1164,Z4972,Z1164,Z1164⟩,⟨Z2007,Z5514,Z2007,Z2007⟩,⟨Z2818,(R (R Z6738 u34 34) u98 98),Z2818,Z2818⟩⟩,⟨⟨(R Z511 u66 66),Z4084,Z7508,(R Z511 u66 66)⟩,⟨Z1348,Z5101,Z1348,Z1348⟩,⟨(R Z2186 u98 98),Z5865,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3075,Z6893,Z3075,Z3075⟩⟩,⟨⟨(R Z721 u77 77),Z4749,Z7629,(R Z721 u77 77)⟩,⟨(R u96 Z1556 96),Z5234,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,Z6178,Z2332,Z2332⟩,⟨Z3251,(R Z7080 u77 77),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z161,Z3527,Z7270,Z161⟩,⟨(R (R Z1067 u17 17) u53 53),Z4912,(R Z7819 u116 116),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1873,Z5397,Z1873,Z1873⟩,⟨(R u113 Z2615 113),Z6464,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3826,Z7394,(R Z347 u67 67)⟩,⟨Z1191,Z5014,Z1191,Z1191⟩,⟨Z2028,Z5565,Z2028,Z2028⟩,⟨Z2837,Z6797,Z2837,Z2837⟩⟩,⟨⟨Z579,Z4264,Z7535,Z579⟩,⟨(R u91 Z1411 91),Z5140,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2226,Z5982,Z2226,Z2226⟩,⟨(R (R Z3127 u53 53) u57 57),Z6946,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z773 u77 77),Z4769,Z7662,(R Z773 u77 77)⟩,⟨(R u96 Z1601 96),Z5270,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R Z6234 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7129 u34 34) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3616,(R Z7304 u77 77),(R u1 Z201 1)⟩,⟨Z1105,Z4931,Z1105,Z1105⟩,⟨Z1933,Z5430,Z1933,Z1933⟩,⟨(R u113 Z2719 113),(R (R Z6550 u34 34) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z386,Z3864,(R (R (R Z7424 u34 34) u77 77) u98 98),Z386⟩,⟨(R u32 Z1219 32),Z5058,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2070 112),Z5624,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,(R (R Z6843 u34 34) u98 98),Z2958,Z2958⟩⟩,⟨⟨Z622,Z4432,Z7557,Z622⟩,⟨(R u96 Z1457 96),Z5158,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),Z6050,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R (R Z6997 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u50 Z899 50),Z4798,(R (R Z7741 u34 34) u98 98),(R u50 Z899 50)⟩,⟨(R u96 Z1643 96),Z5306,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),(R Z6298 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3351,Z7176,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z251,Z3665,Z7325,Z251⟩,⟨Z1137,Z4949,Z1137,Z1137⟩,⟨(R Z1976 u98 98),Z5467,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2776,Z6602,Z2776,Z2776⟩⟩,⟨⟨Z471,Z3882,(R Z7460 u77 77),Z471⟩,⟨Z1321,Z5078,Z1321,Z1321⟩,⟨Z2136,Z5743,Z2136,Z2136⟩,⟨Z3005,Z6866,Z3005,Z3005⟩⟩,⟨⟨Z676,Z4664,(R (R Z7596 u34 34) u98 98),Z676⟩,⟨(R Z1516 u77 77),Z5198,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨Z3207,(R Z7038 u77 77),Z3207,Z3207⟩⟩,⟨⟨Z969,Z4821,(R (R (R Z7757 u34 34) u98 98) u116 116),Z969⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5334,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2437 112),(R (R Z6361 u34 34) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3427,(R Z7201 u77 77),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3500,(R (R Z7250 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z1029,Z4876,Z7781,Z1029⟩,⟨Z1826,Z5381,Z1826,Z1826⟩,⟨(R u113 Z2513 113),Z6418,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z3759,Z7366,Z300⟩,⟨Z1175,Z4977,Z1175,Z1175⟩,⟨Z2015,Z5537,Z2015,Z2015⟩,⟨Z2822,Z6755,Z2822,Z2822⟩⟩,⟨⟨(R (R Z533 u3 3) u27 27),Z4128,(R (R Z7523 u34 34) u98 98),(R (R Z533 u3 3) u27 27)⟩,⟨Z1359,Z5106,Z1359,Z1359⟩,⟨Z2191,(R (R Z5915 u34 34) u98 98),Z2191,Z2191⟩,⟨Z3082,(R (R Z6907 u34 34) u98 98),Z3082,Z3082⟩⟩,⟨⟨Z736,Z4753,(R (R (R Z7646 u34 34) u98 98) u116 116),Z736⟩,⟨(R u96 Z1560 96),Z5242,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2343 u77 77),Z6184,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3258,Z7087,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z185,Z3533,Z7276,Z185⟩,⟨(R Z1089 u81 81),Z4916,Z7827,(R Z1089 u81 81)⟩,⟨Z1899,Z5403,Z1899,Z1899⟩,⟨(R u50 Z2639 50),Z6478,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨(R Z352 u67 67),Z3832,(R Z7403 u77 77),(R Z352 u67 67)⟩,⟨Z1197,Z5019,Z1197,Z1197⟩,⟨(R u48 Z2035 48),Z5600,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2841,Z6805,Z2841,Z2841⟩⟩,⟨⟨Z591,Z4296,Z7542,Z591⟩,⟨(R u32 Z1426 32),Z5145,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,Z6002,Z2231,Z2231⟩,⟨Z3134,Z6951,Z3134,Z3134⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4778,(R Z7667 u116 116),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 (R u91 Z1605 91) 96),Z5275,(R u96 (R u91 Z1605 91) 96),(R u96 (R u91 Z1605 91) 96)⟩,⟨(R u112 Z2375 112),(R (R Z6254 u34 34) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3321,(R (R Z7134 u34 34) u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3620,Z7311,(R u1 Z211 1)⟩,⟨Z1121,Z4935,Z1121,Z1121⟩,⟨Z1948,Z5435,Z1948,Z1948⟩,⟨(R u113 Z2726 113),(R (R Z6559 u34 34) u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z398,Z3870,(R (R (R Z7445 u34 34) u77 77) u98 98),Z398⟩,⟨(R u96 Z1235 96),Z5063,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),Z5637,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u50 Z2963 50),(R (R Z6847 u34 34) u98 98),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z628,Z4452,Z7569,Z628⟩,⟨Z1476,Z5167,Z1476,Z1476⟩,⟨(R u48 Z2260 48),Z6066,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3179,(R Z7003 u116 116),Z3179,Z3179⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4803,(R (R Z7745 u34 34) u98 98),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1647 96),Z5317,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),(R Z6314 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3375,Z7181,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z262,Z3672,(R (R Z7333 u34 34) u98 98),Z262⟩,⟨Z1141,Z4953,Z1141,Z1141⟩,⟨Z1984,Z5480,Z1984,Z1984⟩,⟨(R Z2783 u114 114),Z6646,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z478,Z3886,Z7492,Z478⟩,⟨(R Z1330 u25 25),Z5082,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2159,Z5760,Z2159,Z2159⟩,⟨Z3031,(R Z6870 u116 116),Z3031,Z3031⟩⟩,⟨⟨Z680,Z4734,Z7601,Z680⟩,⟨(R u32 Z1522 32),Z5203,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2308,Z6134,Z2308,Z2308⟩,⟨Z3222,Z7054,Z3222,Z3222⟩⟩,⟨⟨Z989,Z4831,(R (R Z7761 u34 34) u98 98),Z989⟩,⟨(R (R Z1786 u33 33) u51 51),Z5344,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2466 48),Z6365,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3433,Z7206,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3506,(R (R Z7254 u34 34) u98 98),Z141⟩,⟨(R Z1039 u116 116),Z4887,(R Z7803 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1844 u34 34),Z5385,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u50 (R u49 Z2524 49) 50),Z6430,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨Z315,Z3763,Z7374,Z315⟩,⟨Z1181,Z4983,Z1181,Z1181⟩,⟨Z2019,Z5543,Z2019,Z2019⟩,⟨Z2829,Z6771,Z2829,Z2829⟩⟩,⟨⟨(R u91 Z544 91),Z4164,(R (R Z7527 u34 34) u98 98),(R u91 Z544 91)⟩,⟨(R u91 (R u89 Z1397 89) 91),Z5117,(R u91 (R u89 Z1397 89) 91),(R u91 (R u89 Z1397 89) 91)⟩,⟨Z2204,Z5962,Z2204,Z2204⟩,⟨Z3101,Z6930,Z3101,Z3101⟩⟩,⟨⟨Z740,Z4758,(R (R Z7650 u34 34) u98 98),Z740⟩,⟨(R u32 Z1574 32),Z5262,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2347 u77 77),(R (R Z6194 u34 34) u98 98),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3264,Z7092,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3564,Z7288,(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1094 u81 81),Z4922,(R Z7833 u116 116),(R Z1094 u81 81)⟩,⟨Z1912,Z5411,Z1912,Z1912⟩,⟨Z2645,(R (R Z6534 u34 34) u98 98),Z2645,Z2645⟩⟩,⟨⟨Z360,Z3856,(R Z7407 u77 77),Z360⟩,⟨Z1201,Z5031,Z1201,Z1201⟩,⟨(R u48 Z2047 48),Z5608,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2869,(R (R Z6819 u34 34) u98 98),Z2869,Z2869⟩⟩,⟨⟨Z605,Z4344,Z7547,Z605⟩,⟨(R u96 (R u91 Z1440 91) 96),Z5149,(R u96 (R u91 Z1440 91) 96),(R u96 (R u91 Z1440 91) 96)⟩,⟨Z2237,Z6030,Z2237,Z2237⟩,⟨Z3145,(R (R Z6972 u34 34) u98 98),Z3145,Z3145⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4786,(R (R Z7733 u34 34) u98 98),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1628 32),Z5287,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),(R Z6270 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3326,(R Z7146 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3647,Z7315,(R u65 Z226 65)⟩,⟨Z1126,Z4939,Z1126,Z1126⟩,⟨Z1958,Z5455,Z1958,Z1958⟩,⟨Z2748,Z6570,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z408 1),Z3874,(R (R (R Z7449 u34 34) u77 77) u98 98),(R u1 Z408 1)⟩,⟨(R u96 Z1242 96),Z5067,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5713,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2985,Z6852,Z2985,Z2985⟩⟩,⟨⟨Z634,Z4556,(R (R Z7588 u34 34) u98 98),Z634⟩,⟨(R Z1488 u25 25),Z5178,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2274 112),(R Z6078 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3184,Z7011,Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4807,(R (R Z7749 u34 34) u98 98),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1651 96),Z5321,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),(R Z6334 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3388,Z7186,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z267,Z3688,(R (R Z7353 u34 34) u98 98),Z267⟩,⟨Z1145,Z4959,Z1145,Z1145⟩,⟨Z1992,Z5487,Z1992,Z1992⟩,⟨Z2795,Z6682,Z2795,Z2795⟩⟩,⟨⟨Z497,Z4012,Z7497,Z497⟩,⟨(R u89 Z1337 89),Z5088,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2166,Z5772,Z2166,Z2166⟩,⟨(R u91 Z3035 91),Z6878,(R u91 Z3035 91),(R u91 Z3035 91)⟩⟩,⟨⟨Z694,Z4738,Z7611,Z694⟩,⟨(R u32 Z1532 32),Z5212,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2313,Z6150,Z2313,Z2313⟩,⟨Z3232,(R Z7062 u116 116),Z3232,Z3232⟩⟩,⟨⟨Z997,Z4850,(R (R Z7765 u34 34) u98 98),Z997⟩,⟨Z1796,Z5364,Z1796,Z1796⟩,⟨(R u112 Z2473 112),Z6374,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3439,Z7211,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3449,(R Z7221 u116 116),(R u1 Z5 1)⟩,⟨Z1015,Z4860,(R Z7770 u116 116),Z1015⟩,⟨(R Z1813 u67 67),Z5374,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2480 112),Z6398,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z282,Z3706,(R (R Z7358 u34 34) u98 98),Z282⟩,⟨Z1160,Z4969,Z1160,Z1160⟩,⟨Z2002,Z5511,Z2002,Z2002⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6721 u34 34) u98 98),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4060,Z7504,(R (R Z507 u66 66) u73 73)⟩,⟨(R u89 Z1342 89),Z5095,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2181,Z5822,Z2181,Z2181⟩,⟨(R Z3046 u121 121),Z6887,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z718 u77 77),Z4744,(R Z7619 u116 116),(R Z718 u77 77)⟩,⟨(R u96 Z1547 96),Z5225,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,Z6170,Z2326,Z2326⟩,⟨Z3248,(R Z7068 u77 77),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z158,Z3522,(R Z7266 u116 116),Z158⟩,⟨(R Z1063 u17 17),Z4907,Z7813,(R Z1063 u17 17)⟩,⟨(R Z1869 u116 116),Z5393,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2612 113),(R (R Z6454 u34 34) u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3823,(R Z7386 u116 116),(R Z326 u3 3)⟩,⟨Z1188,Z5007,Z1188,Z1188⟩,⟨Z2025,Z5548,Z2025,Z2025⟩,⟨Z2834,(R (R Z6787 u77 77) u116 116),Z2834,Z2834⟩⟩,⟨⟨Z565,Z4232,Z7532,Z565⟩,⟨(R u91 (R u89 Z1402 89) 91),Z5126,(R u91 (R u89 Z1402 89) 91),(R u91 (R u89 Z1402 89) 91)⟩,⟨Z2218,Z5975,Z2218,Z2218⟩,⟨Z3109,(R Z6938 u77 77),Z3109,Z3109⟩⟩,⟨⟨Z768,Z4765,Z7659,Z768⟩,⟨(R u32 Z1582 32),Z5267,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),Z6206,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7101 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3613,(R (R Z7301 u77 77) u116 116),(R u1 Z195 1)⟩,⟨Z1101,Z4928,Z7851,Z1101⟩,⟨Z1923,Z5423,Z1923,Z1923⟩,⟨(R u113 Z2713 113),(R (R (R Z6545 u34 34) u98 98) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z380,Z3861,(R Z7415 u77 77),Z380⟩,⟨(R u32 Z1212 32),Z5043,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),Z5617,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2891 u116 116),(R (R Z6840 u34 34) u98 98),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z619,Z4396,(R Z7553 u116 116),Z619⟩,⟨(R u96 Z1451 96),Z5154,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2242,Z6045,Z2242,Z2242⟩,⟨(R Z3154 u121 121),(R (R Z6994 u34 34) u98 98),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z894,Z4793,(R (R Z7738 u34 34) u98 98),Z894⟩,⟨(R u32 Z1638 32),Z5303,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),Z6286,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3335,Z7164,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3656,(R (R Z7322 u34 34) u98 98),(R Z244 u77 77)⟩,⟨Z1131,Z4946,Z1131,Z1131⟩,⟨(R Z1971 u98 98),Z5464,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2768,Z6590,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z424 1),Z3879,(R Z7454 u77 77),(R u1 Z424 1)⟩,⟨(R u91 (R u89 Z1281 89) 91),Z5072,(R u91 (R u89 Z1281 89) 91),(R u91 (R u89 Z1281 89) 91)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5727,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R (R Z2996 u114 114) u121 121),Z6861,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z643,Z4604,(R (R Z7593 u34 34) u98 98),Z643⟩,⟨(R u89 Z1503 89),Z5190,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2285 112),Z6106,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3201,Z7018,Z3201,Z3201⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u27 27) u51 51),Z4817,(R (R (R Z7754 u34 34) u98 98) u116 116),(R (R (R (R Z960 u3 3) u17 17) u27 27) u51 51)⟩,⟨(R u96 Z1656 96),Z5331,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),Z6353,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3417,(R Z7197 u77 77),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3456,Z7237,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1021,Z4868,Z7775,Z1021⟩,⟨Z1818,Z5378,Z1818,Z1818⟩,⟨(R u112 Z2485 112),(R (R Z6409 u34 34) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3735,Z7362,(R Z296 u66 66)⟩,⟨Z1167,Z4973,Z1167,Z1167⟩,⟨Z2009,Z5516,Z2009,Z2009⟩,⟨Z2819,Z6750,Z2819,Z2819⟩⟩,⟨⟨Z512,Z4096,Z7510,Z512⟩,⟨Z1350,Z5102,Z1350,Z1350⟩,⟨(R Z2187 u98 98),Z5883,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3077,(R Z6902 u77 77),Z3077,Z3077⟩⟩,⟨⟨Z723,Z4750,(R (R Z7643 u34 34) u98 98),Z723⟩,⟨(R u96 Z1557 96),Z5236,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2333,Z6180,Z2333,Z2333⟩,⟨Z3252,(R Z7081 u77 77),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3528,Z7271,(R Z164 u3 3)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4913,(R Z7820 u116 116),(R (R Z1068 u17 17) u53 53)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5398,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2616 113),Z6466,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3829,Z7397,(R Z348 u67 67)⟩,⟨Z1193,Z5015,Z1193,Z1193⟩,⟨Z2029,Z5572,Z2029,Z2029⟩,⟨Z2838,Z6799,Z2838,Z2838⟩⟩,⟨⟨Z580,Z4276,Z7536,Z580⟩,⟨Z1413,Z5141,Z1413,Z1413⟩,⟨Z2228,(R (R Z5990 u34 34) u98 98),Z2228,Z2228⟩,⟨(R (R Z3130 u53 53) u57 57),Z6947,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z774 u77 77),Z4773,Z7663,(R Z774 u77 77)⟩,⟨(R u96 Z1602 96),Z5271,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),Z6238,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3317,(R (R Z7130 u34 34) u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3617,Z7307,(R u1 Z205 1)⟩,⟨Z1114,Z4932,Z1114,Z1114⟩,⟨Z1934,Z5432,Z1934,Z1934⟩,⟨(R u113 Z2720 113),(R (R Z6554 u34 34) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z389,Z3866,(R Z7432 u77 77),Z389⟩,⟨(R u32 Z1221 32),Z5059,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),Z5625,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,(R (R Z6844 u34 34) u98 98),Z2959,Z2959⟩⟩,⟨⟨Z624,Z4436,Z7560,Z624⟩,⟨(R u96 Z1458 96),Z5160,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),Z6054,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3163,(R (R Z6998 u34 34) u98 98),Z3163,Z3163⟩⟩,⟨⟨(R u50 Z902 50),Z4799,(R (R (R Z7742 u34 34) u98 98) u116 116),(R u50 Z902 50)⟩,⟨(R u96 Z1644 96),Z5309,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),(R Z6302 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3352,(R (R Z7178 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z256,Z3666,(R Z7326 u116 116),Z256⟩,⟨Z1138,Z4950,Z1138,Z1138⟩,⟨Z1977,Z5472,Z1977,Z1977⟩,⟨Z2780,Z6603,Z2780,Z2780⟩⟩,⟨⟨Z472,Z3883,(R Z7465 u77 77),Z472⟩,⟨Z1322,Z5079,Z1322,Z1322⟩,⟨Z2140,Z5744,Z2140,Z2140⟩,⟨(R (R (R Z3023 u27 27) u51 51) u57 57),Z6867,(R (R (R Z3023 u27 27) u51 51) u57 57),(R (R (R Z3023 u27 27) u51 51) u57 57)⟩⟩,⟨⟨Z677,Z4676,Z7597,Z677⟩,⟨Z1519,Z5199,Z1519,Z1519⟩,⟨Z2304,Z6122,Z2304,Z2304⟩,⟨Z3208,Z7039,Z3208,Z3208⟩⟩,⟨⟨(R u91 Z971 91),Z4825,(R (R (R Z7758 u34 34) u98 98) u116 116),(R u91 Z971 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5335,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2457 48),(R (R Z6362 u34 34) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3428,Z7202,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3501,(R (R (R Z7251 u34 34) u98 98) u116 116),(R u1 Z40 1)⟩,⟨Z1036,Z4877,(R Z7783 u116 116),Z1036⟩,⟨Z1827,Z5382,Z1827,Z1827⟩,⟨(R u113 Z2516 113),Z6422,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z308,Z3760,Z7370,Z308⟩,⟨Z1177,Z4978,Z1177,Z1177⟩,⟨Z2016,Z5540,Z2016,Z2016⟩,⟨Z2823,Z6756,Z2823,Z2823⟩⟩,⟨⟨(R Z534 u3 3),Z4132,(R (R Z7524 u34 34) u98 98),(R Z534 u3 3)⟩,⟨(R u91 (R u89 Z1388 89) 91),Z5107,(R u91 (R u89 Z1388 89) 91),(R u91 (R u89 Z1388 89) 91)⟩,⟨Z2193,Z5951,Z2193,Z2193⟩,⟨Z3088,Z6913,Z3088,Z3088⟩⟩,⟨⟨Z737,Z4754,(R (R Z7647 u34 34) u98 98),Z737⟩,⟨(R u96 Z1561 96),Z5259,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2344 u77 77),Z6186,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3260,(R Z7089 u116 116),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z186,Z3536,Z7277,Z186⟩,⟨(R Z1090 u81 81),Z4917,Z7828,(R Z1090 u81 81)⟩,⟨Z1900,Z5404,Z1900,Z1900⟩,⟨(R u50 Z2640 50),Z6486,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z353,Z3852,(R Z7404 u77 77),Z353⟩,⟨Z1198,Z5020,Z1198,Z1198⟩,⟨(R u48 Z2039 48),Z5601,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2864,(R (R Z6808 u34 34) u98 98),Z2864,Z2864⟩⟩,⟨⟨Z593,Z4312,Z7544,Z593⟩,⟨(R u32 Z1430 32),Z5146,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2233,(R Z6005 u116 116),Z2233,Z2233⟩,⟨Z3135,Z6952,Z3135,Z3135⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4779,(R Z7674 u116 116),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1606 96),Z5277,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),Z6258,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3323,(R (R Z7135 u34 34) u98 98),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3642,Z7312,(R u1 Z212 1)⟩,⟨Z1122,Z4936,Z1122,Z1122⟩,⟨(R Z1950 u34 34),Z5436,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2731,(R (R Z6560 u34 34) u98 98),Z2731,Z2731⟩⟩,⟨⟨Z403,Z3871,(R (R (R Z7446 u34 34) u77 77) u98 98),Z403⟩,⟨(R u96 Z1236 96),Z5064,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2079,Z5642,Z2079,Z2079⟩,⟨Z2965,Z6848,Z2965,Z2965⟩⟩,⟨⟨Z630,Z4468,Z7570,Z630⟩,⟨Z1480,Z5171,Z1480,Z1480⟩,⟨(R u48 Z2261 48),Z6070,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3180,Z7004,Z3180,Z3180⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4804,(R (R Z7746 u34 34) u98 98),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1648 96),Z5318,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),(R Z6318 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3378,(R Z7182 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z263,Z3675,Z7335,Z263⟩,⟨Z1142,Z4956,Z1142,Z1142⟩,⟨Z1988,Z5481,Z1988,Z1988⟩,⟨(R Z2785 u114 114),(R Z6658 u116 116),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z480,Z3976,Z7493,Z480⟩,⟨Z1333,Z5083,Z1333,Z1333⟩,⟨(R Z2161 u34 34),Z5764,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u91 Z3032 91),(R Z6872 u116 116),(R u91 Z3032 91),(R u91 Z3032 91)⟩⟩,⟨⟨Z681,Z4735,Z7603,Z681⟩,⟨(R u32 Z1523 32),Z5205,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2310,Z6138,Z2310,Z2310⟩,⟨Z3224,Z7056,Z3224,Z3224⟩⟩,⟨⟨Z992,Z4832,(R (R Z7762 u34 34) u98 98),Z992⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5345,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2467 48),Z6366,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3434,Z7207,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3510,(R (R Z7255 u34 34) u98 98),Z152⟩,⟨(R Z1040 u116 116),Z4889,(R Z7804 u116 116),(R Z1040 u116 116)⟩,⟨Z1851,Z5389,Z1851,Z1851⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6434,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z320,Z3764,Z7375,Z320⟩,⟨Z1184,Z4984,Z1184,Z1184⟩,⟨Z2020,Z5544,Z2020,Z2020⟩,⟨Z2830,(R Z6773 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z545,Z4172,(R (R Z7528 u34 34) u98 98),Z545⟩,⟨(R u91 (R u89 Z1398 89) 91),Z5118,(R u91 (R u89 Z1398 89) 91),(R u91 (R u89 Z1398 89) 91)⟩,⟨Z2205,Z5966,Z2205,Z2205⟩,⟨(R Z3103 u116 116),(R Z6932 u77 77),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z741,Z4760,(R (R Z7651 u34 34) u98 98),Z741⟩,⟨(R u32 Z1575 32),Z5263,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2348,(R (R Z6196 u34 34) u98 98),Z2348,Z2348⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7093,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3566,Z7289,(R (R Z190 u66 66) u67 67)⟩,⟨Z1095,Z4923,(R Z7837 u116 116),Z1095⟩,⟨Z1917,Z5413,Z1917,Z1917⟩,⟨Z2646,(R (R Z6538 u34 34) u98 98),Z2646,Z2646⟩⟩,⟨⟨Z366,Z3857,(R Z7409 u77 77),Z366⟩,⟨(R u32 Z1203 32),Z5032,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),Z5609,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2870,Z6821,Z2870,Z2870⟩⟩,⟨⟨Z612,Z4352,Z7549,Z612⟩,⟨(R u96 (R u91 Z1444 91) 96),Z5150,(R u96 (R u91 Z1444 91) 96),(R u96 (R u91 Z1444 91) 96)⟩,⟨Z2238,Z6034,Z2238,Z2238⟩,⟨Z3147,Z6973,Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4789,(R (R Z7734 u34 34) u98 98),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1629 32),Z5290,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),(R Z6272 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3327,(R Z7152 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3649,Z7316,(R u65 Z227 65)⟩,⟨Z1127,Z4942,Z1127,Z1127⟩,⟨Z1959,Z5456,Z1959,Z1959⟩,⟨Z2749,Z6574,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z411 1),Z3875,(R (R (R Z7450 u34 34) u77 77) u98 98),(R u1 Z411 1)⟩,⟨(R u96 Z1244 96),Z5068,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2108 u33 33) u57 57),Z5717,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2988,Z6853,Z2988,Z2988⟩⟩,⟨⟨Z637,Z4564,(R (R Z7589 u34 34) u98 98),Z637⟩,⟨(R Z1489 u25 25),Z5183,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2275 112),Z6081,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3189,Z7012,Z3189,Z3189⟩⟩,⟨⟨Z936,Z4808,(R (R Z7750 u34 34) u98 98),Z936⟩,⟨(R u96 Z1652 96),Z5322,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),(R Z6338 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3394,(R Z7188 u77 77),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z268,Z3699,(R (R Z7354 u34 34) u98 98),Z268⟩,⟨Z1146,Z4960,Z1146,Z1146⟩,⟨Z1993,Z5493,Z1993,Z1993⟩,⟨Z2796,Z6686,Z2796,Z2796⟩⟩,⟨⟨Z498,Z4016,Z7498,Z498⟩,⟨(R u89 Z1338 89),Z5089,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2168,Z5773,Z2168,Z2168⟩,⟨Z3042,Z6879,Z3042,Z3042⟩⟩,⟨⟨Z695,Z4740,(R Z7612 u116 116),Z695⟩,⟨(R u32 Z1533 32),Z5213,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2314,Z6154,Z2314,Z2314⟩,⟨Z3233,Z7064,Z3233,Z3233⟩⟩,⟨⟨Z999,Z4851,(R (R Z7766 u34 34) u98 98),Z999⟩,⟨Z1797,Z5365,Z1797,Z1797⟩,⟨(R u112 Z2474 112),(R Z6377 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3443,Z7213,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3452,(R (R Z7228 u34 34) u98 98),(R u1 Z12 1)⟩,⟨Z1016,Z4861,Z7772,Z1016⟩,⟨(R Z1814 u67 67),Z5375,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u112 Z2481 112),Z6400,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z293,Z3708,(R (R Z7359 u34 34) u98 98),Z293⟩,⟨Z1161,Z4970,Z1161,Z1161⟩,⟨Z2004,Z5512,Z2004,Z2004⟩,⟨Z2815,(R Z6725 u116 116),Z2815,Z2815⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4068,Z7505,(R (R Z509 u66 66) u73 73)⟩,⟨(R u89 Z1343 89),Z5097,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R Z2183 u98 98),Z5840,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3052,Z6889,Z3052,Z3052⟩⟩,⟨⟨(R Z719 u77 77),Z4745,(R Z7621 u116 116),(R Z719 u77 77)⟩,⟨(R u96 Z1548 96),Z5227,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2327,(R Z6174 u77 77),Z2327,Z2327⟩,⟨Z3249,(R (R Z7076 u77 77) u116 116),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z159,Z3524,Z7268,Z159⟩,⟨(R (R Z1064 u17 17) u53 53),Z4910,Z7817,(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5395,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u113 Z2613 113),Z6458,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z329,Z3824,Z7389,Z329⟩,⟨Z1189,Z5012,Z1189,Z1189⟩,⟨Z2026,Z5552,Z2026,Z2026⟩,⟨Z2835,(R Z6790 u77 77),Z2835,Z2835⟩⟩,⟨⟨Z567,Z4236,(R Z7533 u116 116),Z567⟩,⟨(R u91 Z1404 91),Z5138,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2219,Z5977,Z2219,Z2219⟩,⟨Z3115,(R (R Z6940 u77 77) u116 116),Z3115,Z3115⟩⟩,⟨⟨(R Z771 u77 77),Z4767,Z7660,(R Z771 u77 77)⟩,⟨(R u96 (R u91 Z1599 91) 96),Z5268,(R u96 (R u91 Z1599 91) 96),(R u96 (R u91 Z1599 91) 96)⟩,⟨(R u48 Z2359 48),Z6218,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7108 u34 34) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3614,(R Z7302 u77 77),(R u1 Z199 1)⟩,⟨Z1102,Z4929,Z1102,Z1102⟩,⟨Z1924,Z5424,Z1924,Z1924⟩,⟨(R u113 Z2714 113),(R (R (R Z6546 u34 34) u98 98) u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z382,Z3862,(R Z7416 u77 77),Z382⟩,⟨(R u32 Z1215 32),Z5052,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),Z5618,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2892 u116 116),(R (R Z6841 u34 34) u98 98),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z620,Z4400,(R Z7555 u116 116),Z620⟩,⟨(R u96 Z1452 96),Z5155,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),Z6046,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3156 u121 121),(R (R (R Z6995 u34 34) u98 98) u116 116),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z895,Z4794,(R (R Z7739 u34 34) u98 98),Z895⟩,⟨(R u32 Z1640 32),Z5304,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2401,(R Z6294 u77 77),Z2401,Z2401⟩,⟨Z3337,Z7174,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z247,Z3658,Z7323,Z247⟩,⟨Z1133,Z4947,Z1133,Z1133⟩,⟨(R Z1972 u98 98),Z5465,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2774,Z6594,Z2774,Z2774⟩⟩,⟨⟨Z459,Z3880,(R (R Z7455 u77 77) u116 116),Z459⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5073,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5733,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R (R Z2997 u114 114) u121 121),Z6862,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z644,Z4628,(R (R Z7594 u34 34) u98 98),Z644⟩,⟨(R u89 Z1505 89),Z5193,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2286 112),(R Z6110 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3202,Z7020,Z3202,Z3202⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u27 27) u51 51),Z4818,(R (R (R Z7755 u34 34) u98 98) u116 116),(R (R (R (R Z962 u3 3) u17 17) u27 27) u51 51)⟩,⟨(R u96 Z1658 96),Z5332,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),Z6354,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3424,(R Z7198 u77 77),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3460,(R (R Z7248 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z1023,Z4871,(R Z7776 u116 116),Z1023⟩,⟨Z1824,Z5379,Z1824,Z1824⟩,⟨(R u112 Z2487 112),(R (R Z6410 u34 34) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3756,Z7363,(R Z298 u66 66)⟩,⟨Z1172,Z4974,Z1172,Z1172⟩,⟨Z2010,Z5520,Z2010,Z2010⟩,⟨Z2820,Z6751,Z2820,Z2820⟩⟩,⟨⟨Z516,Z4104,Z7511,Z516⟩,⟨Z1351,Z5104,Z1351,Z1351⟩,⟨(R Z2188 u98 98),Z5887,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3078,Z6903,Z3078,Z3078⟩⟩,⟨⟨Z724,Z4751,(R (R Z7644 u34 34) u98 98),Z724⟩,⟨(R u96 Z1558 96),Z5237,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,Z6182,Z2335,Z2335⟩,⟨Z3255,(R (R Z7085 u34 34) u98 98),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3530,(R Z7272 u116 116),(R Z165 u3 3)⟩,⟨Z1070,Z4914,(R Z7821 u116 116),Z1070⟩,⟨(R (R Z1896 u33 33) u53 53),Z5401,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2617 113),(R Z6470 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3830,(R Z7399 u77 77),(R Z349 u67 67)⟩,⟨Z1195,Z5017,Z1195,Z1195⟩,⟨Z2030,Z5598,Z2030,Z2030⟩,⟨Z2839,Z6802,Z2839,Z2839⟩⟩,⟨⟨Z588,Z4280,Z7537,Z588⟩,⟨(R u32 Z1424 32),Z5143,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2229,Z5994,Z2229,Z2229⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6949 u34 34) u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z775,Z4774,Z7665,Z775⟩,⟨(R u96 (R u91 Z1603 91) 96),Z5272,(R u96 (R u91 Z1603 91) 96),(R u96 (R u91 Z1603 91) 96)⟩,⟨(R u48 Z2363 48),Z6242,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3319,(R (R (R Z7131 u34 34) u98 98) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3618,Z7308,(R u1 Z206 1)⟩,⟨Z1116,Z4933,Z1116,Z1116⟩,⟨(R Z1945 u34 34),Z5433,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2724 113),(R (R Z6557 u34 34) u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z391,Z3868,(R Z7433 u77 77),Z391⟩,⟨(R u96 Z1229 96),Z5060,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),Z5627,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u50 Z2960 50),(R (R Z6845 u34 34) u98 98),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z625,Z4444,Z7563,Z625⟩,⟨Z1466,Z5164,Z1466,Z1466⟩,⟨(R u48 Z2254 48),(R (R Z6062 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3165,(R (R Z6999 u34 34) u98 98),Z3165,Z3165⟩⟩,⟨⟨(R u50 Z903 50),Z4800,(R (R Z7743 u34 34) u98 98),(R u50 Z903 50)⟩,⟨(R u96 Z1645 96),Z5313,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z6310 u34 34) u77 77) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3357,Z7179,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z258,Z3668,Z7329,Z258⟩,⟨Z1139,Z4951,Z1139,Z1139⟩,⟨Z1980,Z5473,Z1980,Z1980⟩,⟨(R Z2781 u114 114),(R Z6606 u116 116),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z475,Z3884,Z7489,Z475⟩,⟨Z1324,Z5080,Z1324,Z1324⟩,⟨Z2146,Z5745,Z2146,Z2146⟩,⟨(R (R (R Z3025 u27 27) u51 51) u57 57),Z6868,(R (R (R Z3025 u27 27) u51 51) u57 57),(R (R (R Z3025 u27 27) u51 51) u57 57)⟩⟩,⟨⟨Z678,Z4696,Z7598,Z678⟩,⟨(R u32 Z1520 32),Z5200,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2305,(R (R Z6130 u34 34) u98 98),Z2305,Z2305⟩,⟨Z3210,(R (R Z7043 u34 34) u98 98),Z3210,Z3210⟩⟩,⟨⟨(R u91 Z980 91),Z4828,(R (R Z7759 u34 34) u98 98),(R u91 Z980 91)⟩,⟨Z1765,Z5342,Z1765,Z1765⟩,⟨(R u48 Z2458 48),(R (R Z6363 u34 34) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3430,Z7203,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3503,(R (R Z7252 u34 34) u98 98),(R u1 Z41 1)⟩,⟨(R Z1037 u116 116),Z4878,(R Z7797 u116 116),(R Z1037 u116 116)⟩,⟨Z1828,Z5383,Z1828,Z1828⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R Z6425 u116 116),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩⟩,⟨⟨Z309,Z3761,(R Z7371 u116 116),Z309⟩,⟨Z1178,Z4981,Z1178,Z1178⟩,⟨Z2017,Z5541,Z2017,Z2017⟩,⟨Z2827,(R Z6758 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R (R Z536 u3 3) u27 27),Z4140,(R (R (R Z7525 u34 34) u98 98) u116 116),(R (R Z536 u3 3) u27 27)⟩,⟨(R u91 (R u89 Z1389 89) 91),Z5110,(R u91 (R u89 Z1389 89) 91),(R u91 (R u89 Z1389 89) 91)⟩,⟨Z2202,Z5954,Z2202,Z2202⟩,⟨(R Z3099 u116 116),Z6915,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z738,Z4755,(R (R Z7648 u34 34) u98 98),Z738⟩,⟨Z1570,Z5260,Z1570,Z1570⟩,⟨(R Z2345 u77 77),Z6188,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3261,Z7090,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z187,Z3542,(R Z7282 u116 116),Z187⟩,⟨(R Z1091 u81 81),Z4919,Z7829,(R Z1091 u81 81)⟩,⟨Z1901,Z5406,Z1901,Z1901⟩,⟨(R u50 Z2641 50),Z6490,(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z354,Z3854,(R (R Z7405 u77 77) u116 116),Z354⟩,⟨Z1199,Z5028,Z1199,Z1199⟩,⟨(R u48 Z2041 48),Z5603,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2865,Z6811,Z2865,Z2865⟩⟩,⟨⟨Z594,Z4320,Z7545,Z594⟩,⟨(R u32 Z1431 32),Z5147,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2235,(R Z6006 u116 116),Z2235,Z2235⟩,⟨Z3140,Z6955,Z3140,Z3140⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4784,(R Z7676 u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1607 96),Z5280,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),Z6262,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3324,(R (R Z7136 u34 34) u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3644,Z7313,(R u1 Z213 1)⟩,⟨Z1124,Z4937,Z1124,Z1124⟩,⟨Z1953,Z5438,Z1953,Z1953⟩,⟨Z2734,(R (R Z6562 u34 34) u98 98),Z2734,Z2734⟩⟩,⟨⟨Z404,Z3872,(R (R (R (R Z7447 u34 34) u77 77) u98 98) u116 116),Z404⟩,⟨(R u96 Z1238 96),Z5065,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,Z5646,Z2083,Z2083⟩,⟨(R u50 Z2966 50),(R Z6850 u116 116),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z631,Z4528,(R Z7572 u116 116),Z631⟩,⟨Z1482,Z5173,Z1482,Z1482⟩,⟨(R u112 Z2269 112),Z6074,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3181,Z7006,Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4805,(R (R Z7747 u34 34) u98 98),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z5319,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),(R Z6322 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3384,Z7183,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z265,Z3677,(R Z7337 u116 116),Z265⟩,⟨Z1143,Z4957,Z1143,Z1143⟩,⟨Z1989,Z5482,Z1989,Z1989⟩,⟨(R Z2786 u114 114),(R Z6666 u116 116),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z481,Z3984,Z7494,Z481⟩,⟨(R u89 Z1335 89),Z5085,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2162 u34 34),Z5767,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3033,Z6875,Z3033,Z3033⟩⟩,⟨⟨Z692,Z4736,Z7605,Z692⟩,⟨(R u32 Z1530 32),Z5208,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2311,Z6142,Z2311,Z2311⟩,⟨Z3225,(R (R Z7058 u34 34) u98 98),Z3225,Z3225⟩⟩,⟨⟨Z993,Z4833,(R (R Z7763 u34 34) u98 98),Z993⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5346,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6370,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3436,Z7208,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3512,(R (R Z7256 u34 34) u98 98),Z153⟩,⟨(R Z1041 u116 116),Z4904,(R Z7805 u116 116),(R Z1041 u116 116)⟩,⟨Z1853,Z5390,Z1853,Z1853⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6438,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨(R Z321 u3 3),Z3820,(R Z7377 u116 116),(R Z321 u3 3)⟩,⟨Z1185,Z4990,Z1185,Z1185⟩,⟨Z2021,Z5545,Z2021,Z2021⟩,⟨Z2831,Z6775,Z2831,Z2831⟩⟩,⟨⟨(R u91 Z548 91),Z4200,(R (R Z7529 u34 34) u98 98),(R u91 Z548 91)⟩,⟨(R u91 (R u89 Z1399 89) 91),Z5119,(R u91 (R u89 Z1399 89) 91),(R u91 (R u89 Z1399 89) 91)⟩,⟨Z2208,(R Z5970 u77 77),Z2208,Z2208⟩,⟨(R Z3104 u116 116),(R Z6934 u77 77),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z742,Z4761,Z7652,Z742⟩,⟨(R u32 Z1576 32),Z5264,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),Z6198,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7094,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3589,Z7292,(R (R Z191 u66 66) u67 67)⟩,⟨Z1096,Z4924,(R Z7839 u116 116),Z1096⟩,⟨Z1918,Z5418,Z1918,Z1918⟩,⟨Z2647,(R (R Z6539 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨Z377,Z3858,(R Z7410 u77 77),Z377⟩,⟨(R u32 Z1206 32),Z5037,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),Z5610,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2882,(R Z6823 u116 116),Z2882,Z2882⟩⟩,⟨⟨Z614,Z4368,Z7550,Z614⟩,⟨(R u96 (R u91 Z1445 91) 96),Z5151,(R u96 (R u91 Z1445 91) 96),(R u96 (R u91 Z1445 91) 96)⟩,⟨Z2239,Z6036,Z2239,Z2239⟩,⟨Z3151,Z6974,Z3151,Z3151⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4790,(R (R (R Z7735 u34 34) u98 98) u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1631 32),Z5291,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2387 112),Z6274,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3328,Z7154,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3651,Z7317,(R u65 Z232 65)⟩,⟨Z1128,Z4943,Z1128,Z1128⟩,⟨Z1960,Z5457,Z1960,Z1960⟩,⟨Z2750,(R Z6578 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z415 1),Z3876,(R (R (R Z7451 u34 34) u77 77) u98 98),(R u1 Z415 1)⟩,⟨(R u96 Z1245 96),Z5069,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2109 u33 33) u57 57),Z5718,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2991,(R Z6857 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z638,Z4568,(R (R Z7590 u34 34) u98 98),Z638⟩,⟨Z1490,Z5184,Z1490,Z1490⟩,⟨(R u112 Z2279 112),Z6086,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3190,Z7013,Z3190,Z3190⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u27 27),Z4812,(R (R Z7751 u34 34) u98 98),(R (R (R Z957 u3 3) u17 17) u27 27)⟩,⟨(R u96 Z1653 96),Z5326,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),(R Z6342 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3395,(R Z7190 u77 77),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z269,Z3701,(R (R Z7355 u34 34) u98 98),Z269⟩,⟨Z1147,Z4965,Z1147,Z1147⟩,⟨Z1995,Z5494,Z1995,Z1995⟩,⟨Z2797,Z6698,Z2797,Z2797⟩⟩,⟨⟨Z501,Z4024,Z7499,Z501⟩,⟨(R u89 Z1339 89),Z5091,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2169,Z5797,Z2169,Z2169⟩,⟨(R u91 Z3043 91),Z6881,(R u91 Z3043 91),(R u91 Z3043 91)⟩⟩,⟨⟨Z697,Z4741,Z7614,Z697⟩,⟨(R u32 Z1534 32),Z5217,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2315,Z6158,Z2315,Z2315⟩,⟨Z3234,Z7065,Z3234,Z3234⟩⟩,⟨⟨Z1005,Z4853,(R (R Z7767 u34 34) u98 98),Z1005⟩,⟨Z1799,Z5366,Z1799,Z1799⟩,⟨(R u112 Z2476 112),(R Z6378 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3445,Z7215,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z3454,(R Z7232 u116 116),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨Z1017,Z4862,Z7773,Z1017⟩,⟨(R Z1815 u67 67),Z5376,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u112 Z2482 112),Z6402,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3710,(R (R Z7360 u34 34) u98 98),(R Z294 u66 66)⟩,⟨Z1162,Z4971,Z1162,Z1162⟩,⟨Z2006,Z5513,Z2006,Z2006⟩,⟨Z2816,(R Z6733 u77 77),Z2816,Z2816⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4072,(R Z7506 u116 116),(R (R Z510 u66 66) u73 73)⟩,⟨Z1347,Z5100,Z1347,Z1347⟩,⟨(R Z2184 u98 98),Z5846,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3054,(R (R Z6891 u34 34) u98 98),Z3054,Z3054⟩⟩,⟨⟨(R Z720 u77 77),Z4746,(R Z7622 u116 116),(R Z720 u77 77)⟩,⟨(R u96 Z1549 96),Z5230,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2329,(R Z6176 u77 77),Z2329,Z2329⟩,⟨Z3250,(R Z7079 u77 77),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z160,Z3525,Z7269,Z160⟩,⟨(R (R Z1065 u17 17) u53 53),Z4911,(R Z7818 u116 116),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1871,Z5396,Z1871,Z1871⟩,⟨(R u113 Z2614 113),Z6462,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z330,Z3825,Z7393,Z330⟩,⟨Z1190,Z5013,Z1190,Z1190⟩,⟨Z2027,Z5561,Z2027,Z2027⟩,⟨Z2836,(R (R Z6796 u34 34) u98 98),Z2836,Z2836⟩⟩,⟨⟨Z573,Z4256,Z7534,Z573⟩,⟨(R u91 Z1406 91),Z5139,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2224,Z5978,Z2224,Z2224⟩,⟨Z3121,(R Z6943 u77 77),Z3121,Z3121⟩⟩,⟨⟨(R Z772 u77 77),Z4768,(R Z7661 u116 116),(R Z772 u77 77)⟩,⟨(R u96 Z1600 96),Z5269,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),Z6230,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7128 u34 34) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3615,(R Z7303 u77 77),(R u1 Z200 1)⟩,⟨Z1103,Z4930,Z1103,Z1103⟩,⟨Z1928,Z5426,Z1928,Z1928⟩,⟨(R u113 Z2718 113),(R (R (R Z6548 u34 34) u98 98) u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z385,Z3863,(R Z7422 u77 77),Z385⟩,⟨(R u32 Z1218 32),Z5057,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),Z5620,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2946,(R (R (R Z6842 u34 34) u98 98) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z621,Z4404,(R Z7556 u116 116),Z621⟩,⟨(R u96 Z1456 96),Z5157,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),Z6048,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3157 u121 121),(R (R Z6996 u34 34) u98 98),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u50 Z896 50),Z4797,(R (R Z7740 u34 34) u98 98),(R u50 Z896 50)⟩,⟨(R u32 Z1642 32),Z5305,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),(R Z6296 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3339,Z7175,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z249,Z3663,Z7324,Z249⟩,⟨Z1134,Z4948,Z1134,Z1134⟩,⟨Z1974,Z5466,Z1974,Z1974⟩,⟨Z2775,Z6598,Z2775,Z2775⟩⟩,⟨⟨Z470,Z3881,(R Z7458 u77 77),Z470⟩,⟨Z1307,Z5077,Z1307,Z1307⟩,⟨(R (R Z2135 u73 73) u121 121),Z5738,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2999,(R Z6863 u116 116),Z2999,Z2999⟩⟩,⟨⟨Z671,Z4652,(R (R Z7595 u34 34) u98 98),Z671⟩,⟨(R u89 Z1510 89),Z5194,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2287 112),Z6114,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3206,(R Z7023 u116 116),Z3206,Z3206⟩⟩,⟨⟨(R u91 Z967 91),Z4820,(R (R (R Z7756 u34 34) u98 98) u116 116),(R u91 Z967 91)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5333,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2436 112),Z6356,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3425,(R Z7199 u77 77),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3467,(R (R Z7249 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z1027,Z4875,Z7779,Z1027⟩,⟨Z1825,Z5380,Z1825,Z1825⟩,⟨(R u113 Z2511 113),Z6414,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z299 u66 66),Z3758,(R Z7364 u116 116),(R Z299 u66 66)⟩,⟨Z1173,Z4976,Z1173,Z1173⟩,⟨Z2014,Z5536,Z2014,Z2014⟩,⟨Z2821,(R (R Z6754 u34 34) u98 98),Z2821,Z2821⟩⟩,⟨⟨Z519,Z4124,(R (R Z7522 u34 34) u98 98),Z519⟩,⟨Z1353,Z5105,Z1353,Z1353⟩,⟨Z2189,Z5903,Z2189,Z2189⟩,⟨Z3081,Z6904,Z3081,Z3081⟩⟩,⟨⟨Z735,Z4752,(R (R Z7645 u34 34) u98 98),Z735⟩,⟨(R u96 Z1559 96),Z5239,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,Z6183,Z2338,Z2338⟩,⟨Z3256,Z7086,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z184,Z3531,Z7274,Z184⟩,⟨Z1076,Z4915,(R Z7822 u116 116),Z1076⟩,⟨(R (R Z1897 u33 33) u53 53),Z5402,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R Z2626 u116 116),Z6474,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3831,(R (R (R Z7401 u34 34) u77 77) u98 98),(R Z351 u67 67)⟩,⟨Z1196,Z5018,Z1196,Z1196⟩,⟨(R u48 Z2032 48),Z5599,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2840,Z6804,Z2840,Z2840⟩⟩,⟨⟨Z590,Z4288,Z7539,Z590⟩,⟨(R u32 Z1425 32),Z5144,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,Z5998,Z2230,Z2230⟩,⟨Z3133,Z6950,Z3133,Z3133⟩⟩,⟨⟨Z777,Z4775,Z7666,Z777⟩,⟨(R u96 (R u91 Z1604 91) 96),Z5274,(R u96 (R u91 Z1604 91) 96),(R u96 (R u91 Z1604 91) 96)⟩,⟨(R u48 Z2364 48),Z6246,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3320,(R (R Z7133 u34 34) u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3619,(R (R Z7310 u34 34) u98 98),(R u1 Z207 1)⟩,⟨Z1119,Z4934,Z1119,Z1119⟩,⟨(R Z1946 u34 34),Z5434,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2725 113),(R (R Z6558 u34 34) u98 98),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z392,Z3869,(R (R (R Z7444 u34 34) u77 77) u98 98),Z392⟩,⟨(R u96 Z1232 96),Z5062,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),Z5631,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2962,(R (R Z6846 u34 34) u98 98),Z2962,Z2962⟩⟩,⟨⟨Z627,Z4448,(R (R Z7568 u34 34) u98 98),Z627⟩,⟨Z1474,Z5166,Z1474,Z1474⟩,⟨(R u48 Z2255 48),(R (R Z6063 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3175,(R (R Z7000 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z920,Z4802,(R (R Z7744 u34 34) u98 98),Z920⟩,⟨(R u96 Z1646 96),Z5314,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z6312 u34 34) u77 77) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3372,Z7180,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z261,Z3670,Z7330,Z261⟩,⟨Z1140,Z4952,Z1140,Z1140⟩,⟨Z1981,Z5474,Z1981,Z1981⟩,⟨(R Z2782 u114 114),Z6614,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z477,Z3885,(R (R Z7491 u34 34) u98 98),Z477⟩,⟨Z1325,Z5081,Z1325,Z1325⟩,⟨(R Z2158 u34 34),Z5746,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3030,(R Z6869 u116 116),Z3030,Z3030⟩⟩,⟨⟨Z679,Z4733,(R Z7599 u116 116),Z679⟩,⟨(R u32 Z1521 32),Z5202,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2306,(R (R Z6132 u34 34) u98 98),Z2306,Z2306⟩,⟨Z3211,(R Z7053 u77 77),Z3211,Z3211⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4829,(R (R Z7760 u34 34) u98 98),(R (R Z985 u67 67) u81 81)⟩,⟨Z1770,Z5343,Z1770,Z1770⟩,⟨(R u48 Z2461 48),(R (R Z6364 u34 34) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3432,(R (R Z7205 u34 34) u98 98),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3505,(R (R Z7253 u34 34) u98 98),(R u1 Z43 1)⟩,⟨(R Z1038 u116 116),Z4883,Z7799,(R Z1038 u116 116)⟩,⟨(R Z1840 u34 34),Z5384,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R Z6426 u116 116),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩⟩,⟨⟨Z310,Z3762,Z7372,Z310⟩,⟨Z1180,Z4982,Z1180,Z1180⟩,⟨Z2018,Z5542,Z2018,Z2018⟩,⟨Z2828,(R (R Z6769 u34 34) u98 98),Z2828,Z2828⟩⟩,⟨⟨(R (R Z538 u3 3) u27 27),Z4148,(R (R Z7526 u34 34) u98 98),(R (R Z538 u3 3) u27 27)⟩,⟨(R u91 (R u89 Z1390 89) 91),Z5116,(R u91 (R u89 Z1390 89) 91),(R u91 (R u89 Z1390 89) 91)⟩,⟨Z2203,Z5958,Z2203,Z2203⟩,⟨(R Z3100 u116 116),(R (R Z6922 u34 34) u98 98),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z739,Z4757,(R (R Z7649 u34 34) u98 98),Z739⟩,⟨Z1572,Z5261,Z1572,Z1572⟩,⟨(R Z2346 u77 77),(R (R Z6193 u34 34) u98 98),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3262,Z7091,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3543,Z7285,(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1093 u81 81),Z4921,Z7832,(R Z1093 u81 81)⟩,⟨Z1906,Z5407,Z1906,Z1906⟩,⟨(R u50 Z2642 50),(R (R Z6533 u34 34) u98 98),(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z359,Z3855,(R Z7406 u77 77),Z359⟩,⟨Z1200,Z5030,Z1200,Z1200⟩,⟨(R u48 Z2045 48),Z5607,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2866,Z6814,Z2866,Z2866⟩⟩,⟨⟨Z600,Z4332,(R Z7546 u116 116),Z600⟩,⟨(R u32 Z1432 32),Z5148,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,Z6014,Z2236,Z2236⟩,⟨Z3141,(R (R Z6961 u34 34) u98 98),Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4785,Z7684,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1608 96),Z5286,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),Z6266,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3325,Z7145,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3645,(R Z7314 u116 116),(R u65 Z221 65)⟩,⟨Z1125,Z4938,Z1125,Z1125⟩,⟨Z1954,Z5442,Z1954,Z1954⟩,⟨(R u50 Z2745 50),(R (R Z6566 u34 34) u98 98),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z405,Z3873,(R (R (R Z7448 u34 34) u77 77) u98 98),Z405⟩,⟨(R u96 Z1241 96),Z5066,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,Z5712,Z2084,Z2084⟩,⟨Z2984,Z6851,Z2984,Z2984⟩⟩,⟨⟨Z633,Z4536,Z7575,Z633⟩,⟨Z1486,Z5175,Z1486,Z1486⟩,⟨(R u112 Z2273 112),Z6076,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3182,Z7009,Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4806,(R (R (R Z7748 u34 34) u98 98) u116 116),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1650 96),Z5320,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),(R (R Z6326 u77 77) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3385,Z7184,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z266,Z3684,Z7339,Z266⟩,⟨Z1144,Z4958,Z1144,Z1144⟩,⟨Z1990,Z5483,Z1990,Z1990⟩,⟨Z2787,(R Z6670 u116 116),Z2787,Z2787⟩⟩,⟨⟨Z484,Z3988,(R Z7495 u116 116),Z484⟩,⟨(R u89 Z1336 89),Z5086,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2165,Z5770,Z2165,Z2165⟩,⟨(R u91 Z3034 91),Z6876,(R u91 Z3034 91),(R u91 Z3034 91)⟩⟩,⟨⟨Z693,Z4737,Z7608,Z693⟩,⟨(R u32 Z1531 32),Z5211,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2312,(R Z6146 u116 116),Z2312,Z2312⟩,⟨Z3226,Z7059,Z3226,Z3226⟩⟩,⟨⟨Z995,Z4837,(R (R Z7764 u34 34) u98 98),Z995⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5351,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z6372,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3437,(R Z7209 u116 116),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3519,(R Z7259 u116 116),Z154⟩,⟨Z1042,Z4905,(R Z7806 u116 116),Z1042⟩,⟨(R (R Z1865 u98 98) u116 116),Z5391,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6442,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨(R Z322 u3 3),Z3821,Z7382,(R Z322 u3 3)⟩,⟨Z1186,Z5002,Z1186,Z1186⟩,⟨Z2022,Z5546,Z2022,Z2022⟩,⟨Z2832,Z6777,Z2832,Z2832⟩⟩,⟨⟨(R u91 Z557 91),Z4204,(R (R Z7530 u34 34) u98 98),(R u91 Z557 91)⟩,⟨(R u91 (R u89 Z1400 89) 91),Z5120,(R u91 (R u89 Z1400 89) 91),(R u91 (R u89 Z1400 89) 91)⟩,⟨Z2209,Z5973,Z2209,Z2209⟩,⟨Z3105,(R (R (R Z6936 u34 34) u77 77) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z749,Z4762,(R Z7654 u116 116),Z749⟩,⟨(R u32 Z1580 32),Z5265,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),Z6202,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7097 u34 34) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3591,(R Z7295 u77 77),(R Z193 u66 66)⟩,⟨Z1098,Z4926,(R Z7840 u116 116),Z1098⟩,⟨Z1920,Z5421,Z1920,Z1920⟩,⟨(R u113 Z2708 113),(R (R Z6541 u34 34) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z378,Z3859,(R Z7411 u77 77),Z378⟩,⟨(R u32 Z1209 32),Z5038,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z5611,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2887 u116 116),Z6826,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z616,Z4384,Z7551,Z616⟩,⟨(R u96 (R u91 Z1446 91) 96),Z5152,(R u96 (R u91 Z1446 91) 96),(R u96 (R u91 Z1446 91) 96)⟩,⟨Z2240,Z6038,Z2240,Z2240⟩,⟨(R Z3152 u121 121),(R (R Z6992 u34 34) u98 98),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4791,(R (R Z7736 u34 34) u98 98),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1635 32),Z5293,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2388 112),Z6278,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,(R Z7158 u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3652,Z7318,(R u65 Z233 65)⟩,⟨Z1129,Z4944,Z1129,Z1129⟩,⟨Z1966,Z5458,Z1966,Z1966⟩,⟨Z2754,Z6582,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z417 1),Z3877,(R (R (R Z7452 u34 34) u77 77) u98 98),(R u1 Z417 1)⟩,⟨(R u96 Z1247 96),Z5070,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,Z5720,Z2110,Z2110⟩,⟨(R (R Z2993 u114 114) u121 121),Z6859,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z639,Z4588,(R (R (R Z7591 u34 34) u98 98) u116 116),Z639⟩,⟨(R u89 Z1497 89),Z5185,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2280 112),Z6098,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3192,Z7014,Z3192,Z3192⟩⟩,⟨⟨(R (R (R Z958 u17 17) u27 27) u51 51),Z4813,(R (R Z7752 u34 34) u98 98),(R (R (R Z958 u17 17) u27 27) u51 51)⟩,⟨(R u96 Z1654 96),Z5327,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),Z6349,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3397,(R (R (R Z7192 u34 34) u77 77) u98 98),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z272,Z3703,(R (R (R Z7356 u34 34) u98 98) u116 116),Z272⟩,⟨Z1148,Z4966,Z1148,Z1148⟩,⟨Z1996,Z5498,Z1996,Z1996⟩,⟨Z2807,Z6702,Z2807,Z2807⟩⟩,⟨⟨Z504,Z4032,(R (R Z7502 u34 34) u98 98),Z504⟩,⟨(R u89 Z1340 89),Z5092,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2172,Z5801,Z2172,Z2172⟩,⟨(R u91 Z3044 91),Z6882,(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z714,Z4742,Z7616,Z714⟩,⟨(R u32 Z1535 32),Z5219,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2318,Z6162,Z2318,Z2318⟩,⟨Z3235,Z7066,Z3235,Z3235⟩⟩,⟨⟨Z1010,Z4854,(R (R Z7768 u34 34) u98 98),Z1010⟩,⟨Z1808,Z5368,Z1808,Z1808⟩,⟨(R u112 Z2477 112),Z6381,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3446,(R (R Z7217 u34 34) u98 98),Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34241 ok34241)
