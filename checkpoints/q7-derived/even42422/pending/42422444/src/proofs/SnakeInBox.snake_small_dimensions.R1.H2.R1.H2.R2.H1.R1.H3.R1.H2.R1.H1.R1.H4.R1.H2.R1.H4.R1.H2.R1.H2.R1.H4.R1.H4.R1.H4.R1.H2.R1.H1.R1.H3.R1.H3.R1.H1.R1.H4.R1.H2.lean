import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s17470 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 573454) (lf 2113540) (lf 2113540)) (node (lf 4228309023) (lf 1126029657402867782) (lf 4228309023) (lf 4228309023)) (lf 15906726091) (lf 6420169578360718196752)) (node (node (lf 1270064576834273307) (lf 1125981278890934292) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 181425459019851) (lf 9445818464107210014896) (lf 8855419025868775440412)) (node (node (lf 15637881001) (lf 945840589646643226) (lf 15637881001) (lf 15637881001)) (lf 64327135043605) (lf 3219847) (lf 9371927876426256826426)) (node (node (lf 64324987297813) (lf 945849385739665450) (lf 64324987297813) (lf 64324987297813)) (lf 14832853149) (lf 3195205) (lf 1062942981353209898))) (node (node (node (lf 13691617436) (lf 15570108430) (lf 13691617436) (lf 13691617436)) (node (lf 499769) (lf 129756465823826) (lf 499769) (lf 499769)) (lf 1639378441399271468) (lf 9372080975723843518480)) (node (node (lf 14832345237) (lf 738675003700232214) (lf 14832345237) (lf 14832345237)) (lf 13758980293) (lf 2056315) (lf 6863008537417445982238)) (node (node (lf 59926403964965) (lf 945846087204519972) (lf 59926403964965) (lf 59926403964965)) (lf 14899937495) (lf 3457297) (lf 130852689133582)) (node (node (lf 8120639529) (lf 9224317886243199926314) (lf 8120639529) (lf 8120639529)) (lf 14967038159) (lf 3457357) (lf 14094180434))) (node (node (node (lf 1712273) (lf 1062930883167830036) (lf 1712273) (lf 1712273)) (lf 9445588753034933305504) (lf 9298240007367613317292) (lf 6862900449926877265948)) (node (node (lf 270353) (lf 1044950569250865174) (lf 270353) (lf 270353)) (lf 61029271330831) (lf 1135045110511911098) (lf 9298086841542593069086)) (node (node (lf 26941189349391) (lf 1071946879053185060) (lf 26941189349391) (lf 26941189349391)) (lf 67626341195803) (lf 3178789) (lf 115457378631702)) (node (node (lf 12685107371) (lf 13153910852) (lf 12685107371) (lf 12685107371)) (lf 1810641) (lf 3162479) (lf 1125981278890524686))) (node (node (node (lf 1252047977422454807) (lf 8560054943508725055508) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 179226167279687) (lf 140203773485231) (lf 7600842270470639566876)) (node (node (lf 125355869667493) (lf 90170288537626) (lf 125355869667493) (lf 125355869667493)) (lf 16174948559) (lf 14093889002893577273406) (lf 8043708253324154880046)) (node (node (lf 3288670225) (lf 1062977062656868390) (lf 3288670225) (lf 3288670225)) (lf 138003407855771) (lf 3309867) (lf 11007172644)) (node (node (lf 4094009373) (lf 1071964471239229508) (lf 4094009373) (lf 4094009373)) (lf 16040927463) (lf 3187075) (lf 909820588183601166)))) (node (node (node (node (lf 1384593) (lf 1071967769371164686) (lf 1384593) (lf 1384593)) (node (lf 12819325111) (lf 16778215494) (lf 12819325111) (lf 12819325111)) (lf 16040943787) (lf 6420178585559972954128)) (node (node (lf 119857371906203) (lf 909808496374530068) (lf 119857371906203) (lf 119857371906203)) (lf 119860593524939) (lf 1007733) (lf 6862945487022662680606)) (node (node (lf 163830319906859) (lf 8560235090792355086362) (lf 163830319906859) (lf 163830319906859)) (lf 121510330785941) (lf 3293443) (lf 10805583886)) (node (node (lf 12685058197) (lf 93466273562666) (lf 12685058197) (lf 12685058197)) (lf 16980353229) (lf 3162439) (lf 107762944622660))) (node (node (node (lf 43433863553039) (lf 15838576654) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564861) (lf 137453047332946) (lf 1564861) (lf 1564861)) (lf 139104127639725) (lf 6420178589958019465240)) (node (node (lf 52228882915351) (lf 1125990074983677974) (lf 52228882915351) (lf 52228882915351)) (lf 14027432133) (lf 8389615675) (lf 7600896314765679738910)) (node (node (lf 130304007577771) (lf 765702101304426532) (lf 130304007577771) (lf 130304007577771)) (lf 8120901657) (lf 3293463) (lf 88520618328084)) (node (node (lf 12416639129) (lf 8781713122063677227050) (lf 12416639129) (lf 12416639129)) (lf 778333) (lf 3424599) (lf 17248911468))) (node (node (node (lf 46731190542357) (lf 693635711173345300) (lf 46731190542357) (lf 46731190542357)) (lf 1459212463857270853) (lf 62129856700463) (lf 7822131141761518780444)) (node (node (lf 1319057) (lf 127551134302230) (lf 1319057) (lf 1319057)) (lf 122059751022794) (lf 114852675792889672658288700) (lf 9371927861033094037534)) (node (node (lf 61026049777679) (lf 882798990016725030) (lf 61026049777679) (lf 61026049777679)) (lf 67626072629275) (lf 3162407) (lf 88521021112346)) (node (node (lf 12819325083) (lf 909834884653596740) (lf 12819325083) (lf 12819325083)) (lf 1712289) (lf 3309935) (lf 738675003700232206))) (node (node (node (lf 10330573028833030774806) (lf 7453367392674450538516) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 12101532535098593321028) (lf 9372026984762366017742) (lf 8043600157037493141532)) (node (node (lf 161631296618535) (lf 7231889373497756303386) (lf 161631296618535) (lf 161631296618535)) (lf 14027399313) (lf 9445881521099197104318) (lf 9150666020136072118318)) (node (node (lf 11879702673) (lf 129750157590566) (lf 11879702673) (lf 11879702673)) (lf 9224371956933029609626) (lf 3506477) (lf 93469293232166)) (node (node (lf 12685107373) (lf 945866977925742662) (lf 12685107373) (lf 12685107373)) (lf 66528037642281) (lf 3441021) (lf 1071950177184858126)))) (node (node (node (node (lf 13490266257) (lf 1044950569250865166) (lf 13490266257) (lf 13490266257)) (node (lf 12819292335) (lf 129755928952906) (lf 12819292335) (lf 12819292335)) (lf 1941613) (lf 9297870661063897497616)) (node (node (lf 1286173) (lf 945837293393559572) (lf 1286173) (lf 1286173)) (lf 1679437) (lf 68727597867093) (lf 6862972508620426952734)) (node (node (lf 129205167038635) (lf 1044919783730774042) (lf 129205167038635) (lf 129205167038635)) (lf 990910679573217476) (lf 3416479) (lf 88521021014030)) (node (node (lf 846777897163456660) (lf 8781559999676346351658) (lf 846777897163456660) (lf 846777897163456660)) (lf 6376087583) (lf 3342663) (lf 111061479538758))) (node (node (node (lf 1216014783430656015) (lf 1126030756914511886) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 2105535) (lf 137454523727976) (lf 2105535) (lf 2105535)) (lf 132507057627309) (lf 8043492068447412797464)) (node (node (lf 86441664369572614550765582) (lf 945849385739436054) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 8707854109071898132676) (lf 69827243499579) (lf 9150422816960100646942)) (node (node (lf 15906218155) (lf 9224254832549881741348) (lf 15906218155) (lf 15906218155)) (lf 14564384921) (lf 3522841) (lf 765700457271476244)) (node (node (lf 16711622837) (lf 9224443987032766529578) (lf 16711622837) (lf 16711622837)) (lf 1056857) (lf 3440993) (lf 2105460))) (node (node (node (lf 116558702772373) (lf 6272631656766815633428) (lf 116558702772373) (lf 116558702772373)) (lf 117111747322053) (lf 1648386740299874350) (lf 9297870667660967264284)) (node (node (lf 1315075283132653572) (lf 950294) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 130856783569098) (lf 1153060609606910172) (lf 7600842277067709333544)) (node (node (lf 1071961176731410602) (lf 11408850982) (lf 1071961176731410602) (lf 1071961176731410602)) (lf 138003542139083) (lf 3309863) (lf 1062938033081122842)) (node (node (lf 16845856923) (lf 8707809066472044118084) (lf 16845856923) (lf 16845856923)) (lf 1925351) (lf 3482023) (lf 84670180179982))) (node (node (node (lf 972878685320454292) (lf 882786898610257940) (lf 972878685320454292) (lf 972878685320454292)) (lf 14564270277) (lf 9372026984762097385646) (lf 7822257242551085383708)) (node (node (lf 31338833174565) (lf 882790194058133530) (lf 31338833174565) (lf 31338833174565)) (lf 6107619411) (lf 1056889) (lf 7896134305132256542774)) (node (node (lf 16174686377) (lf 16778215462) (lf 16174686377) (lf 16174686377)) (lf 6241869853) (lf 3350935) (lf 115459526115366)) (node (node (lf 12685058205) (lf 1062964968028782662) (lf 12685058205) (lf 12685058205)) (lf 136905372803273) (lf 3359103) (lf 1062957271447273486)))) (node (node (node (node (lf 13758734481) (lf 14093533198) (lf 13758734481) (lf 13758734481)) (node (lf 9371806279240076607646) (lf 13556940874) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 68726792233005) (lf 9297996761853464100880)) (node (node (lf 10478164998020239958036) (lf 9224434967738883866644) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 114912724082885) (lf 113643749955257345633878072) (lf 8855220868584682405918)) (node (node (lf 128655344107691) (lf 130852219371546) (lf 128655344107691) (lf 128655344107691)) (lf 48934106587207) (lf 3211535) (lf 107762944606222)) (node (node (lf 3825655833) (lf 8560235099588448108586) (lf 3825655833) (lf 3825655833)) (lf 14967070935) (lf 3195211) (lf 1071967772794011722))) (node (node (node (lf 10035389090458612408334) (lf 765693303332192276) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1515697) (lf 1126030756914561134) (lf 1515697) (lf 1515697)) (lf 9298240007368016167084) (lf 6198817663272125448220)) (node (node (lf 1318945) (lf 13153894422) (lf 1318945) (lf 1318945)) (lf 52232104534031) (lf 138004481663163) (lf 8043699237328807100446)) (node (node (lf 130304812884133) (lf 8781596025174830497828) (lf 130304812884133) (lf 130304812884133)) (lf 16711885001) (lf 3440925) (lf 945844442366623764)) (node (node (lf 67624193450011) (lf 945863679390826564) (lf 67624193450011) (lf 67624193450011)) (lf 1827033) (lf 3539297) (lf 945837291111350286))) (node (node (node (lf 47830836387863) (lf 7231889370199221420052) (lf 47830836387863) (lf 47830836387863)) (lf 125358554284229) (lf 140203907735759) (lf 6862963500321660567580)) (node (node (lf 125905692598437) (lf 738675005982015514) (lf 125905692598437) (lf 125905692598437)) (lf 5436416017) (lf 1153060608667254972) (lf 7600959373956556062766)) (node (node (lf 130854635823274) (lf 13153894438) (lf 130854635823274) (lf 130854635823274)) (lf 138003676356811) (lf 3162411) (lf 10805788698)) (node (node (lf 4094124061) (lf 9224317900536851087428) (lf 4094124061) (lf 4094124061)) (lf 15638241445) (lf 3408249) (lf 11006148622))) (node (node (node (lf 50031738724379) (lf 1062930883168223252) (lf 50031738724379) (lf 50031738724379)) (lf 50033081294923) (lf 111225898279995991730552880) (lf 9297996768450533867548)) (node (node (lf 128104984289445) (lf 8781532969282489057306) (lf 128104984289445) (lf 128104984289445)) (lf 14631485651) (lf 2105593) (lf 8043735281518988918842)) (node (node (lf 1523892) (lf 882798993238163498) (lf 1523892) (lf 1523892)) (lf 8389369885) (lf 3506497) (lf 882798996258062378)) (node (node (lf 4228341815) (lf 127551134302278) (lf 4228341815) (lf 4228341815)) (lf 9150666052579048063144) (lf 3539327) (lf 127550328717326))))) (node (node (node (node (node (lf 2483200005) (lf 137447141326862) (lf 2483200005) (lf 2483200005)) (node (lf 4228243487) (lf 1126030756914511942) (lf 4228243487) (lf 4228243487)) (lf 15906726059) (lf 6862891436130552741904)) (node (node (lf 1270064576834289691) (lf 8560199058696801173524) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 120410416455883) (lf 9445818464107209818288) (lf 9150566931048665137180)) (node (node (lf 1044936280432255140) (lf 10335338522) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 119311307530437) (lf 3227907) (lf 8855365006862502707272)) (node (node (lf 12416622757) (lf 1044928579018211370) (lf 12416622757) (lf 12416622757)) (lf 14832804045) (lf 3227973) (lf 1071950180607967274))) (node (node (node (lf 112161730035856) (lf 1126027458379579406) (lf 112161730035856) (lf 112161730035856)) (node (lf 499761) (lf 9224435001823744327762) (lf 499761) (lf 499761)) (lf 132507057873101) (lf 5829873772398985314328)) (node (node (lf 8117414157133615939732) (lf 90162503909398) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 14832738507) (lf 8523849851) (lf 8043600158137004769310)) (node (node (lf 11068532865974057410602) (lf 11006165028) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 5973401673) (lf 3490065) (lf 1318926)) (node (node (lf 8120639513) (lf 8707908131370195288106) (lf 8120639513) (lf 8120639513)) (lf 17114587351) (lf 3490125) (lf 17248698450))) (node (node (node (lf 1220629) (lf 81371645263892) (lf 1220629) (lf 1220629)) (lf 1613893) (lf 1957999) (lf 7379409283991684235292)) (node (node (lf 1319071) (lf 1062964968028782614) (lf 1319071) (lf 1319071)) (lf 131405666967755) (lf 1144052309766652090) (lf 8855419026968287068190)) (node (node (lf 25841409253391) (lf 130852890460196) (lf 25841409253391) (lf 25841409253391)) (lf 67626072694859) (lf 3195173) (lf 1318934)) (node (node (lf 12685107355) (lf 1126007667170000964) (lf 12685107355) (lf 12685107355)) (lf 1810593) (lf 3211631) (lf 115454224023566))) (node (node (node (lf 1252047979033116695) (lf 8781415872393642328084) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 179226167328839) (lf 140203773452495) (lf 8043564128240474112028)) (node (node (lf 125356406538405) (lf 9224110711864247484442) (lf 125356406538405) (lf 125356406538405)) (lf 14027448465) (lf 115457138711704186097745982) (lf 9150512897748741242926)) (node (node (lf 7583703057) (lf 127551134302246) (lf 7583703057) (lf 7583703057)) (lf 138003407790235) (lf 3326251) (lf 17248321572)) (node (node (lf 8389107757) (lf 13154287684) (lf 8389107757) (lf 8389107757)) (lf 15973810407) (lf 3219847) (lf 945849385739436046)))) (node (node (node (node (lf 1646737) (lf 111058459639822) (lf 1646737) (lf 1646737)) (node (lf 12819325103) (lf 115462277578826) (lf 12819325103) (lf 12819325103)) (lf 16846250187) (lf 6862900443329807499280)) (node (node (lf 981886983952629915) (lf 9224281845351552991252) (lf 981886983952629915) (lf 981886983952629915)) (lf 128656686547147) (lf 958547) (lf 8043537107742221467678)) (node (node (lf 163831125213227) (lf 8707809043382299934746) (lf 163831125213227) (lf 163831125213227)) (lf 117112149942421) (lf 3318163) (lf 10805583910)) (node (node (lf 12148056213) (lf 11409080362) (lf 12148056213) (lf 12148056213)) (lf 14832738461) (lf 3211591) (lf 909834887673495620))) (node (node (node (lf 43433863667727) (lf 1126029657402867726) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564857) (lf 1062977063193772136) (lf 1564857) (lf 1564857)) (lf 132507057823917) (lf 6862900447727854010392)) (node (node (lf 34636696870927) (lf 107756703236118) (lf 34636696870927) (lf 34636696870927)) (lf 15906513101) (lf 68727731871803) (lf 7822257243650597011486)) (node (node (lf 11611234469) (lf 7748398213060121411620) (lf 11611234469) (lf 11611234469)) (lf 14564384981) (lf 3408153) (lf 725164212334313492)) (node (node (lf 16711622839) (lf 1062942978333311018) (lf 16711622839) (lf 16711622839)) (lf 778321) (lf 3318163) (lf 1126029660020228204))) (node (node (node (lf 117108525703317) (lf 693635714260353044) (lf 117108525703317) (lf 117108525703317)) (lf 1459208065542299652) (lf 69826438094895) (lf 8043492070646436053020)) (node (node (lf 1351717) (lf 1126027458379579414) (lf 1351717) (lf 1351717)) (lf 130855844045002) (lf 114852675792889672121417788) (lf 9298239963929923944478)) (node (node (lf 131403519221931) (lf 93463186325542) (lf 131403519221931) (lf 131403519221931)) (lf 121510733439179) (lf 3211559) (lf 765700457674129434)) (node (node (lf 16845889723) (lf 111063828348996) (lf 16845889723) (lf 16845889723)) (lf 9445732885817342951584) (lf 3342703) (lf 882790193923571726))) (node (node (node (lf 10330573028833030774804) (lf 7748515297854340235284) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 128107132035269) (lf 9372026984762366017710) (lf 7379535384781250838556)) (node (node (lf 161631833489447) (lf 7748398207562563272730) (lf 161631833489447) (lf 161631833489447)) (lf 1728595) (lf 1153061708313116862) (lf 9298239972726016966702)) (node (node (lf 16174686383) (lf 15838576678) (lf 16174686383) (lf 16174686383)) (lf 6241869909) (lf 3522861) (lf 141298653020198)) (node (node (lf 12685107357) (lf 1062960569982206022) (lf 12685107357) (lf 12685107357)) (lf 1621357445551554600) (lf 3473789) (lf 93466273333262)))) (node (node (node (node (lf 109962438312080) (lf 1062964968028782606) (lf 109962438312080) (lf 109962438312080)) (node (lf 12819292319) (lf 1071967769774112842) (lf 12819292319) (lf 12819292319)) (lf 68727060930637) (lf 7600842263873569800208)) (node (node (lf 33537051025429) (lf 115458653700116) (lf 33537051025429) (lf 33537051025429)) (lf 59928551710789) (lf 68727597867061) (lf 7600842271570151194654)) (node (node (lf 102266259734699) (lf 127553684439066) (lf 102266259734699) (lf 102266259734699)) (lf 990910679573217428) (lf 3482023) (lf 90170758299662)) (node (node (lf 1499191) (lf 909820591002435626) (lf 1499191) (lf 1499191)) (lf 8523604047) (lf 3375433) (lf 130852689133638))) (node (node (node (lf 1216014783430770703) (lf 950286) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1548473) (lf 15838642284) (lf 1548473) (lf 1548473)) (lf 139104127590605) (lf 7600842268271616311320)) (node (node (lf 104464343359642) (lf 93466273333270) (lf 104464343359642) (lf 104464343359642)) (lf 1695823) (lf 8255135803) (lf 9297996769550045495326)) (node (node (lf 11879686309) (lf 1044925280483328036) (lf 11879686309) (lf 11879686309)) (lf 14564368585) (lf 3277083) (lf 1157518572655034388)) (node (node (lf 16711622825) (lf 11409457194) (lf 16711622825) (lf 16711622825)) (lf 1056849) (lf 3473761) (lf 17249026170))) (node (node (node (lf 116560313385109) (lf 765693303332323348) (lf 116560313385109) (lf 116560313385109)) (lf 125908377247941) (lf 132507192090799) (lf 9371657643955939688476)) (node (node (lf 1315079681179164676) (lf 16778215446) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 5436465169) (lf 1153060609606910140) (lf 8043618178033072422952)) (node (node (lf 130853696299178) (lf 945863679390810150) (lf 130853696299178) (lf 130853696299178)) (lf 122610245066955) (lf 3326247) (lf 1071945232335880218)) (node (node (lf 138001260044443) (lf 8781596042767016542276) (lf 138001260044443) (lf 138001260044443)) (lf 15705358564) (lf 3506545) (lf 10334978062))) (node (node (node (lf 1269787) (lf 107762072190996) (lf 1269787) (lf 1269787)) (lf 15638012101) (lf 9372022478413690945710) (lf 8043618171436002656284)) (node (node (lf 57727112241189) (lf 7748515301152875118618) (lf 57727112241189) (lf 57727112241189)) (lf 1522266157846528083) (lf 1056881) (lf 8043681238323460374586)) (node (node (lf 12550856885) (lf 882798990151155754) (lf 12550856885) (lf 12550856885)) (lf 6241820701) (lf 3375425) (lf 130852689133606)) (node (node (lf 16980091061) (lf 14093533254) (lf 16980091061) (lf 16980091061)) (lf 136905372803241) (lf 3383707) (lf 1071964470836232206)))) (node (node (node (node (lf 11544002704) (lf 1126015363751493646) (lf 11544002704) (lf 11544002704)) (node (lf 516157) (lf 137452510462026) (lf 516157) (lf 516157)) (lf 1639378441600868428) (lf 9371783738148436525072)) (node (node (lf 10537361557) (lf 9933062164) (lf 10537361557) (lf 10537361557)) (lf 14027432139) (lf 140754200232120) (lf 9297942726354516951070)) (node (node (lf 128655344124075) (lf 10335715354) (lf 128655344124075) (lf 128655344124075)) (lf 47834326425623) (lf 3244303) (lf 10805100558)) (node (node (lf 3825639465) (lf 8781596028473365381162) (lf 3825639465) (lf 3825639465)) (lf 14967070927) (lf 3244363) (lf 13557309514))) (node (node (node (lf 10035389090458612408334) (lf 81368558256148) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1515681) (lf 137454926381166) (lf 1515681) (lf 1515681)) (lf 8855504637150434525356) (lf 6346391615862070296604)) (node (node (lf 270367) (lf 573462) (lf 270367) (lf 270367)) (lf 61028197556239) (lf 1144052860663447770) (lf 7896134291938117009438)) (node (node (lf 15906218149) (lf 115459727441956) (lf 15906218149) (lf 15906218149)) (lf 1794139) (lf 3473693) (lf 1125988427461771284)) (node (node (lf 67623924883483) (lf 1044942872669372484) (lf 67623924883483) (lf 67623924883483)) (lf 1827025) (lf 3211625) (lf 1071938082556772366))) (node (node (node (lf 47832447000599) (lf 765693305211404308) (lf 47832447000599) (lf 47832447000599)) (lf 125358554316997) (lf 140203907735727) (lf 8043555121041219354652)) (node (node (lf 125906229469349) (lf 7748371185964799000602) (lf 125906229469349) (lf 125906229469349)) (lf 7583965201) (lf 2089087) (lf 8855337970971087274030)) (node (node (lf 3288719401) (lf 573478) (lf 3288719401) (lf 3288719401)) (lf 138003676356763) (lf 3195179) (lf 10335821850)) (node (node (lf 8389107771) (lf 1044942873474957380) (lf 8389107771) (lf 8389107771)) (lf 15906676933) (lf 3449251) (lf 1125990074983677966))) (node (node (node (lf 50031738740763) (lf 1071938082557181972) (lf 50031738740763) (lf 50031738740763)) (lf 1486237360290627659) (lf 111225898279994892218925104) (lf 9371783744745506291740)) (node (node (lf 12416524453) (lf 882790197145141274) (lf 12416524453) (lf 12416524453)) (lf 1744981) (lf 2105585) (lf 8855419042361449857082)) (node (node (lf 1523894) (lf 107763548586026) (lf 1523894) (lf 1523894)) (lf 14832853205) (lf 3522881) (lf 93469293461546)) (node (node (lf 4228341807) (lf 1126027458379579462) (lf 4228341807) (lf 4228341807)) (lf 8855486620552901755048) (lf 7600743184681767469072) (lf 129749620408334))))) (node (node (node (node (node (lf 4630683653) (lf 1044946171204288526) (lf 4630683653) (lf 4630683653)) (node (lf 8523341871) (lf 950342) (lf 8523341871) (lf 8523341871)) (lf 16846282987) (lf 7600761199080276983824)) (node (node (lf 120409073885339) (lf 8707773011286746021908) (lf 120409073885339) (lf 120409073885339)) (lf 129207314784459) (lf 9445818464106941382832) (lf 9298140883638609985564)) (node (node (lf 1400875) (lf 1125984577425817626) (lf 1400875) (lf 1400875)) (lf 119311307530389) (lf 3252619) (lf 9371873840927309676616)) (node (node (lf 12416622741) (lf 1062942977796128810) (lf 12416622741) (lf 12416622741)) (lf 16980353237) (lf 3293509) (lf 17248370730))) (node (node (node (lf 25840603766799) (lf 1071986461069115406) (lf 25840603766799) (lf 25840603766799)) (node (lf 466993) (lf 130855977467986) (lf 466993) (lf 466993)) (lf 132507057873069) (lf 6862891440528599253016)) (node (node (lf 17044242358287) (lf 90167738400790) (lf 17044242358287) (lf 17044242358287)) (lf 15906480331) (lf 69827377979483) (lf 7379535385880762466334)) (node (node (lf 11068532865974057410596) (lf 1125990074983694372) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 5973385241) (lf 3522833) (lf 2105358)) (node (node (lf 12416639157) (lf 1044928579823796266) (lf 12416639157) (lf 12416639157)) (lf 14967038111) (lf 3277139) (lf 17248878696))) (node (node (node (lf 15944596496389) (lf 9932292116) (lf 15944596496389) (lf 15944596496389)) (lf 46734412161093) (lf 69826572574799) (lf 7526983236581629083676)) (node (node (lf 1319069) (lf 1071972167417741334) (lf 1319069) (lf 1319069)) (lf 131406606491851) (lf 2072701) (lf 9150566932148176764958)) (node (node (lf 61026049810471) (lf 11006804004) (lf 61026049810471) (lf 61026049810471)) (lf 50033349713947) (lf 3309861) (lf 137449758998550)) (node (node (lf 16845873339) (lf 7748542345840383574084) (lf 16845873339) (lf 16845873339)) (lf 1777873) (lf 3244399) (lf 180238))) (node (node (node (lf 1253401) (lf 93468420816916) (lf 1253401) (lf 1253401)) (lf 1646665) (lf 140203773452463) (lf 6862999529118679597084)) (node (node (lf 125356406571173) (lf 882790193923670042) (lf 125356406571173) (lf 125356406571173)) (lf 14027432137) (lf 140204578824383) (lf 9298086850338686091310)) (node (node (lf 11879702701) (lf 15570108454) (lf 11879702701) (lf 11879702701)) (lf 9224371956933029675210) (lf 3391789) (lf 1125990077601628196)) (node (node (lf 8389107741) (lf 1126007667170377796) (lf 8389107741) (lf 8389107741)) (lf 1908841) (lf 3391869) (lf 1044928579017981966)))) (node (node (node (node (lf 1384601) (lf 13556596750) (lf 1384601) (lf 1384601)) (node (lf 12819325087) (lf 127556905664586) (lf 12819325087) (lf 12819325087)) (lf 16846250155) (lf 7600770206279531741200)) (node (node (lf 119859250954395) (lf 8560235087493820203028) (lf 119859250954395) (lf 119859250954395)) (lf 128657491853515) (lf 1007699) (lf 6862963501421172195358)) (node (node (lf 163831125229611) (lf 8781596019677272358938) (lf 163831125229611) (lf 163831125229611)) (lf 119311307415701) (lf 3326211) (lf 10805583988)) (node (node (lf 101716973625493) (lf 1125993373518839850) (lf 101716973625493) (lf 101716973625493)) (lf 6376087631) (lf 3227975) (lf 13154656324))) (node (node (node (lf 1215997190170869775) (lf 130849669234702) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1564849) (lf 129757942218856) (lf 1564849) (lf 1564849)) (lf 139104396091597) (lf 7600770210677578252312)) (node (node (lf 52228882915343) (lf 129749620146198) (lf 52228882915343) (lf 52228882915343)) (lf 14832738501) (lf 8523833435) (lf 8043618172535514284062)) (node (node (lf 130303739125925) (lf 8707628904894762926116) (lf 130303739125925) (lf 130303739125925)) (lf 14564384969) (lf 3424537) (lf 88520618459156)) (node (node (lf 12416622761) (lf 9224434979833511772202) (lf 12416622761) (lf 12416622761)) (lf 761945) (lf 3375457) (lf 17248927854))) (node (node (node (lf 117110136348821) (lf 84672327663636) (lf 117110136348821) (lf 117110136348821)) (lf 1459212463588810756) (lf 1648386740367253582) (lf 8855148809891132719132)) (node (node (lf 24741763391493) (lf 129750157590550) (lf 24741763391493) (lf 24741763391493)) (lf 1071978771065200842) (lf 114852675792886373586534460) (lf 9372026940224896368670)) (node (node (lf 131404458746027) (lf 1062942977795899430) (lf 131404458746027) (lf 131404458746027)) (lf 138003542139091) (lf 3227943) (lf 88521021374490)) (node (node (lf 12550758555) (lf 9224281871739832057924) (lf 12550758555) (lf 12550758555)) (lf 1892581) (lf 3408241) (lf 84667093172238))) (node (node (node (lf 12416393365) (lf 8560172037099036901396) (lf 12416393365) (lf 12416393365)) (lf 14027399365) (lf 8855513644349823500462) (lf 7527109337371195686940)) (node (node (lf 161631833538599) (lf 765696606833295386) (lf 161631833538599) (lf 161631833538599)) (lf 5839167571) (lf 1056895) (lf 8043618184630142189620)) (node (node (lf 11879686313) (lf 15972810790) (lf 11879686313) (lf 11879686313)) (lf 6241869901) (lf 3359035) (lf 10805100582)) (node (node (lf 16980091067) (lf 1071967769371164742) (lf 16980091067) (lf 16980091067)) (lf 132506789404841) (lf 3506557) (lf 1125993373518610446)))) (node (node (node (node (lf 11611119761) (lf 1071972167417741326) (lf 11611119761) (lf 11611119761)) (node (lf 17114325175) (lf 130855440597066) (lf 17114325175) (lf 17114325175)) (lf 68727060930605) (lf 8043564121643404345360)) (node (node (lf 51129237069845) (lf 9224317874148572020756) (lf 51129237069845) (lf 51129237069845)) (lf 12249124504285802504266) (lf 66528306077753) (lf 7895990176750040891422)) (node (node (lf 1053944579064430763) (lf 1062934182240288794) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 990910679573102740) (lf 3514795) (lf 10804838414)) (node (node (lf 31339772698647) (lf 111062083518506) (lf 31339772698647) (lf 31339772698647)) (lf 6375989279) (lf 3424585) (lf 1318982))) (node (node (node (lf 1187857) (lf 137447141703694) (lf 1187857) (lf 1187857)) (node (lf 1548465) (lf 137454792163436) (lf 1548465) (lf 1548465)) (lf 139104127590573) (lf 8043618169236979400728)) (node (node (lf 999903581619609754) (lf 107756837699606) (lf 999903581619609754) (lf 999903581619609754)) (lf 61028197556295) (lf 140204713140459) (lf 9371783745845017919518)) (node (node (lf 130304007577765) (lf 11006427172) (lf 130304007577765) (lf 130304007577765)) (lf 16711885013) (lf 3293467) (lf 88520618721300)) (node (node (lf 1531963) (lf 137450362978346) (lf 1531963) (lf 1531963)) (lf 106390194915959185433296928) (lf 3490145) (lf 882786895388639246))) (node (node (node (lf 116560313417877) (lf 882786895388786708) (lf 116560313417877) (lf 116560313417877)) (lf 116561924391109) (lf 140203907735783) (lf 6862945485923151052828)) (node (node (lf 1315079681447600132) (lf 738675003834531866) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 5436448841) (lf 1153060609606779068) (lf 8043618180232095678508)) (node (node (lf 1071961176731410602) (lf 1062957271447273510) (lf 1071961176731410602) (lf 1071961176731410602)) (lf 138003676356819) (lf 3424553) (lf 88521021751322)) (node (node (lf 9224227824150619963546) (lf 945863681672626244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15906709733) (lf 3539313) (lf 90162503909390))) (node (node (node (lf 32437673631771) (lf 909808493555925012) (lf 32437673631771) (lf 32437673631771)) (lf 1044953874766045380) (lf 62129856946281) (lf 8855274910680699322396)) (node (node (lf 10920940896786848227364) (lf 8560172040397571784730) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 14363033811) (lf 2105599) (lf 8043699252721969889338)) (node (node (lf 12483739828) (lf 7453367404769078444074) (lf 12483739828) (lf 12483739828)) (lf 8389369933) (lf 3408193) (lf 2105382)) (node (node (lf 12684992669) (lf 1126015363751493702) (lf 12684992669) (lf 12684992669)) (lf 132506789159081) (lf 3473791) (lf 107759924707342)))) (node (node (node (node (lf 13691486352) (lf 1071984262045827086) (lf 13691486352) (lf 13691486352)) (node (lf 516153) (lf 8707908153360427843666) (lf 516153) (lf 516153)) (lf 1639378441600868396) (lf 8043708236831480463376)) (node (node (lf 14832345243) (lf 1125981278891311124) (lf 14832345243) (lf 14832345243)) (lf 121509793849541) (lf 1153058409375531192) (lf 7600869293167915466782)) (node (node (lf 1417261) (lf 137449289236506) (lf 1417261) (lf 1417261)) (lf 12617996333166656897046) (lf 3293455) (lf 111061479538702)) (node (node (lf 3825639449) (lf 945849388021465130) (lf 3825639449) (lf 3825639449)) (lf 17114587355) (lf 3293515) (lf 13557047370))) (node (node (node (lf 1225023082331373585) (lf 909808493555531796) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 1450145) (lf 16778215540) (lf 1450145) (lf 1450145)) (lf 9298240007368015970476) (lf 6420178592157042720796)) (node (node (lf 270365) (lf 1071967769371164694) (lf 270365) (lf 270365)) (lf 52232104501263) (lf 1144052860663447738) (lf 8043708244528061857822)) (node (node (lf 8707709976289488486564) (lf 1044925281288912932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 51133398212635) (lf 3490077) (lf 93469293232150)) (node (node (lf 11585104751533025091626) (lf 1071964470836248644) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1826977) (lf 3178861) (lf 81371645247502))) (node (node (node (lf 47832447049751) (lf 7453250299084138692628) (lf 47832447049751) (lf 47832447049751)) (lf 47834058006599) (lf 132507191861423) (lf 9297933718055750565916)) (node (node (lf 125906229502117) (lf 8781388854094412939290) (lf 125906229502117) (lf 125906229502117)) (lf 14027448525) (lf 69827243663423) (lf 9371846805035894243374)) (node (node (lf 3288719377) (lf 13556596774) (lf 3288719377) (lf 3288719377)) (lf 138003407855819) (lf 3244331) (lf 1125988427864424474)) (node (node (lf 4094074909) (lf 1062957271984472132) (lf 4094074909) (lf 4094074909)) (lf 15906676901) (lf 3506553) (lf 311310))) (node (node (node (lf 1270046982769180699) (lf 81371645657108) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 181424653697099) (lf 132507192107241) (lf 8043699236229295472668)) (node (node (lf 128105521160357) (lf 107762474844186) (lf 128105521160357) (lf 128105521160357)) (lf 64327135158341) (lf 3162371) (lf 9150566947541339553850)) (node (node (lf 1482805) (lf 9224254835848416624682) (lf 1482805) (lf 1482805)) (lf 14832853197) (lf 3547567) (lf 909820594022334506)) (node (node (lf 4228341791) (lf 1071986461069115462) (lf 4228341791) (lf 4228341791)) (lf 16040960235) (lf 7895891089861657165840) (lf 130849266253838))))) (node (node (node (node (node (lf 4630814725) (lf 1062960569982205966) (lf 4630814725) (lf 4630814725)) (node (lf 8523341855) (lf 137447141703750) (lf 8523341855) (lf 8523341855)) (lf 16040943819) (lf 8043483056850111528976)) (node (node (lf 102265185861787) (lf 8781559987581718446100) (lf 102265185861787) (lf 102265185861787)) (lf 1053962173398221003) (lf 9445818463007429755056) (lf 9371927859933582409756)) (node (node (lf 32438747504683) (lf 111061009776666) (lf 32438747504683) (lf 32438747504683)) (lf 121510330785989) (lf 3260675) (lf 9372026963314640552008)) (node (node (lf 12685058213) (lf 1071950177185087530) (lf 12685058213) (lf 12685058213)) (lf 14832803997) (lf 3342661) (lf 1125993376136511530))) (node (node (node (lf 43432789811215) (lf 129750157590542) (lf 43432789811215) (lf 43432789811215)) (node (lf 96718788214909369626001440) (lf 14093811794) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 139104127639757) (lf 8043483061248158040088)) (node (node (lf 34636696870935) (lf 11006148630) (lf 34636696870935) (lf 34636696870935)) (lf 130306155323589) (lf 69827377979451) (lf 7527109338470707314718)) (node (node (lf 97318390292645) (lf 7231889378995314442276) (lf 97318390292645) (lf 97318390292645)) (lf 5973286937) (lf 3277079) (lf 137449758998542)) (node (node (lf 12416639145) (lf 127554758180906) (lf 12416639145) (lf 12416639145)) (lf 17114587343) (lf 3342675) (lf 1126027460996972648))) (node (node (node (lf 29139004497941) (lf 1125981278890541076) (lf 29139004497941) (lf 29139004497941)) (lf 42336097181701) (lf 69826572574767) (lf 7600770212876601507868)) (node (node (lf 1319065) (lf 1126015363751493654) (lf 1319065) (lf 1319065)) (lf 1071978771065200842) (lf 68727732084845) (lf 9298140884738121613342)) (node (node (lf 61026049810447) (lf 137449960325156) (lf 61026049810447) (lf 61026049810447)) (lf 67626072694811) (lf 3326245) (lf 738678859909857306)) (node (node (lf 12819325099) (lf 8781560013969997512772) (lf 12819325099) (lf 12819325099)) (lf 1777825) (lf 3285391) (lf 137447140933646))) (node (node (node (lf 84628054252200188107210772) (lf 882786895523250196) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 57729259987013) (lf 140203773255855) (lf 6863008536317934354460)) (node (node (lf 30239724216359) (lf 10335076378) (lf 30239724216359) (lf 30239724216359)) (lf 16174948553) (lf 1153061709118423230) (lf 8855419035764380090414)) (node (node (lf 11879702697) (lf 1071986461069115430) (lf 11879702697) (lf 11879702697)) (lf 8191345281055680184474) (lf 3457325) (lf 1157562554194542628)) (node (node (lf 12685107381) (lf 137452107808836) (lf 12685107381) (lf 12685107381)) (lf 66528037642313) (lf 3416479) (lf 1062942977795899406)))) (node (node (node (node (lf 13490135185) (lf 1126010965704917006) (lf 13490135185) (lf 13490135185)) (node (lf 17114325179) (lf 9224416983027188301898) (lf 17114325179) (lf 17114325179)) (lf 15772246187) (lf 8043492064049366286352)) (node (node (lf 119859250970779) (lf 8707809040083765051412) (lf 119859250970779) (lf 119859250970779)) (lf 128657491869899) (lf 8389599349) (lf 8043555122140730982430)) (node (node (lf 102816082665643) (lf 115459056353306) (lf 102816082665643) (lf 102816082665643)) (lf 121510330671253) (lf 3350935) (lf 88520618311694)) (node (node (lf 103915996881045) (lf 8560199070791429079082) (lf 103915996881045) (lf 103915996881045)) (lf 8523604059) (lf 3293511) (lf 17248583748))) (node (node (node (lf 1216014782356914191) (lf 15972810766) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1564833) (lf 15570206824) (lf 1564833) (lf 1564833)) (lf 139104396091565) (lf 7895918115857467949080)) (node (node (lf 52231030431771) (lf 909820588183601174) (lf 52231030431771) (lf 52231030431771)) (lf 15906480325) (lf 8523833403) (lf 8855274911780210950174)) (node (node (lf 130304812884139) (lf 93469494558756) (lf 130304812884139) (lf 130304812884139)) (lf 16711885015) (lf 3490073) (lf 141297176592404)) (node (node (lf 12416622745) (lf 130853293113386) (lf 12416622745) (lf 12416622745)) (lf 761937) (lf 3408225) (lf 1126030759531855982))) (node (node (node (lf 98966516727957) (lf 738671705299648532) (lf 98966516727957) (lf 98966516727957)) (lf 1459212463857246212) (lf 1648379043718479918) (lf 9150296715071022415900)) (node (node (lf 1315079681447624741) (lf 1126029657402867734) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 130856783577295) (lf 139105067180221) (lf 9372080983420424912926)) (node (node (lf 104465417232554) (lf 1071950177184858150) (lf 104465417232554) (lf 104465417232554)) (lf 121510733439131) (lf 3260711) (lf 909815645750247450)) (node (node (lf 16845856939) (lf 8560235113882099269700) (lf 16845856939) (lf 16845856939)) (lf 1925349) (lf 3457393) (lf 945840589646282766))) (node (node (node (lf 14563877013) (lf 8707745989688981749780) (lf 14563877013) (lf 14563877013)) (lf 128107668906181) (lf 9372026984762365821102) (lf 7600896313666168111132)) (node (node (lf 1384489) (lf 93468823470106) (lf 1384489) (lf 1384489)) (lf 6107603027) (lf 1056893) (lf 8043618185729653817398)) (node (node (lf 16174686381) (lf 950310) (lf 16174686381) (lf 16174686381)) (lf 8389369947) (lf 3473723) (lf 111061479538726)) (node (node (lf 12685058221) (lf 1126010965704917062) (lf 12685058221) (lf 12685058221)) (lf 128108608430249) (lf 3539325) (lf 945863679390810126)))) (node (node (node (node (lf 13758603409) (lf 115456506216462) (lf 13758603409) (lf 13758603409)) (node (lf 17114325167) (lf 9224444004624952574026) (lf 17114325167) (lf 17114325167)) (lf 62129722466349) (lf 8043618164838932889616)) (node (node (lf 10478164998020239958042) (lf 9224416953340374351892) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 12249124504285802504260) (lf 13872528070709319761976) (lf 8043564129339985739806)) (node (node (lf 128654538801323) (lf 129752707727386) (lf 128654538801323) (lf 128654538801323)) (lf 1761367) (lf 3547567) (lf 93469293232142)) (node (node (lf 12752191671) (lf 9224281857446180896810) (lf 12752191671) (lf 12752191671)) (lf 8523603999) (lf 3162443) (lf 2105414))) (node (node (node (lf 1225005489071464462) (lf 16778215438) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 1548449) (lf 15972860014) (lf 1548449) (lf 1548449)) (lf 139104127393965) (lf 7896134288639582126104)) (node (node (lf 122058542678175) (lf 945863679390810134) (lf 122058542678175) (lf 122058542678175)) (lf 43435743043599) (lf 140204578660539) (lf 8043681222930297585694)) (node (node (lf 12684992677) (lf 111061680865316) (lf 12684992677) (lf 12684992677)) (lf 14564368537) (lf 3391773) (lf 909815645347594260)) (node (node (lf 34638576050203) (lf 909834881834991684) (lf 34638576050203) (lf 34638576050203)) (lf 1827037) (lf 3514795) (lf 909808493555515406))) (node (node (node (lf 30238650343447) (lf 9932423188) (lf 30238650343447) (lf 30238650343447)) (lf 125358017413317) (lf 132507192058031) (lf 8043537106642709839900)) (node (node (lf 99517413531813) (lf 6272631660065350516762) (lf 99517413531813) (lf 99517413531813)) (lf 5436448785) (lf 9445872513899808129212) (lf 8043618181331607306286)) (node (node (lf 130854635831471) (lf 1071964470836232230) (lf 130854635831471) (lf 130854635831471)) (lf 122610245066907) (lf 3506473) (lf 10335035418)) (node (node (lf 4094124077) (lf 115461874925636) (lf 4094124077) (lf 4094124077)) (lf 15638241477) (lf 3252619) (lf 909817289648668686))) (node (node (node (lf 50029859676187) (lf 1044916484390305812) (lf 50029859676187) (lf 50029859676187)) (lf 1663051) (lf 111225898279995991998988336) (lf 9150422815860589019164)) (node (node (lf 11879653541) (lf 8707745992987516633114) (lf 11879653541) (lf 11879653541)) (lf 14631469267) (lf 2105597) (lf 8043708259921224646714)) (node (node (lf 1491124) (lf 7748515309948968140842) (lf 1491124) (lf 1491124)) (lf 6241755165) (lf 3473729) (lf 137449758998566)) (node (node (lf 16980091053) (lf 1062977062656868422) (lf 16980091053) (lf 16980091053)) (lf 136904835670185) (lf 3506559) (lf 13153894414)))) (node (node (node (node (lf 13691617424) (lf 127551134302222) (lf 13691617424) (lf 13691617424)) (node (lf 516145) (lf 127557442535506) (lf 516145) (lf 516145)) (lf 1639371844329504812) (lf 9298140877041540218896)) (node (node (lf 12684861589) (lf 137448886583316) (lf 12684861589) (lf 12684861589)) (lf 130305886871749) (lf 1153058409375531192) (lf 8043591150937750011934)) (node (node (lf 33538124898341) (lf 882795691481808932) (lf 33538124898341) (lf 33538124898341)) (lf 122060287959250) (lf 3440913) (lf 115459526115342)) (node (node (lf 3825541145) (lf 115460130095146) (lf 3825541145) (lf 3825541145)) (lf 14967070879) (lf 3342667) (lf 17248632906))) (node (node (node (lf 1450129) (lf 945837291111366676) (lf 1450129) (lf 1450129)) (lf 2105521) (lf 9298226494919463764140) (lf 6641539521041959993372)) (node (node (lf 270361) (lf 13556596758) (lf 270361) (lf 270361)) (lf 61028197523471) (lf 1144052860663316666) (lf 8855364983772758523934)) (node (node (lf 1433647) (lf 1062939679798427684) (lf 1433647) (lf 1433647)) (lf 52232909840411) (lf 3490079) (lf 111061479538710)) (node (node (lf 11585104751533025091610) (lf 107759924723780) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1810649) (lf 3309933) (lf 9932275726))) (node (node (node (lf 1252030385236410391) (lf 7748398204264028389396) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 179225630408775) (lf 140203773485263) (lf 6862972507520915324956)) (node (node (lf 98967590600869) (lf 738675009069023258) (lf 98967590600869) (lf 98967590600869)) (lf 14027448521) (lf 14093889002893577404510) (lf 7822347324439237607470)) (node (node (lf 3288702993) (lf 14093533222) (lf 3288702993) (lf 3288702993)) (lf 120410684874907) (lf 3260715) (lf 909817295487451172)) (node (node (lf 8389107765) (lf 129755526299716) (lf 8389107765) (lf 8389107765)) (lf 15369543845) (lf 3539321) (lf 882798990016725006))) (node (node (node (lf 1270064574955225115) (lf 9932685332) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 181425459003467) (lf 132507192074417) (lf 8043708243428550230044)) (node (node (lf 15637749925) (lf 909811792090808346) (lf 15637749925) (lf 15637749925)) (lf 46734814781461) (lf 3195139) (lf 9298140900131284402234)) (node (node (lf 64325524299813) (lf 909820588183830570) (lf 64325524299813) (lf 64325524299813)) (lf 16980353243) (lf 3178821) (lf 945849391041364010)) (node (node (lf 8523341883) (lf 129750157590598) (lf 8523341883) (lf 8523341883)) (lf 16846266603) (lf 5829873768000938803216) (lf 7785201678))))))
set_option maxRecDepth 524288 in
private def p17470 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x136627b84d889d713d4275449d89f2127224dc4f9093502d606180b489d313d427444e789ea139a26bc4f709ad135627b84d489a713dc26944d189ee13422aac5db0aa92a9e26284c08af7089c1da8aa70af515ce11381bf0ada15ca168c573044d0b2e113857d0af5056616883bb0595054e0a9822d02b12ba6052869295cf073408d4ae5880604c408c4ae394ba0a02283c50700012b8607980ce95872b0c12f4adf81d6064c0bb4add84ce0922546ca8d01d914762d5851c8eeb001c127461584c6175e525855a8b8b175c2e24509800214242a842318c2a08c43ba47b38dd603b23d8c2630b1700042c585e309fd1c162cc84510b87178c2e1470394fe03b230ac7b309121ec2251c4a30dfd10662f1841902f500ae36c860f0056185236cc02700521a5a223c6d90e0a111c3814a69814a146e019800114d2146a2e4c7a90b912b6e1ce84ea80db01b40294aaf85ba2aba56cc2e506fa0f2a23cc4f308f12b5e1c284d495ab0794265458587ae1612569c3db04ad2b4619683a105be0f2a380c0c106ee02622a9c0bd03c202620d0c55301d503d60d080f48d0f0f841fc467b854200721b9c04906e61442291c5b70a4500e60b182db007114f62db853c8ca71c04343867b00f6194a380cad10d6a01dc38045e18bc211ea568c07900ea1b22567c1bb02152b361ef8258958f02fc1bc8047158d14b62ed852c959702fc035803d159314b42ed851e8a5f16dc2974ac783ca02620efc49303bd14861da852d0bb616c2289c5130a41179e1ed825a8b0b09cc12b45258b0a034a28bc5170a49173e008801e8a6f14dc2f3852a8883144c2e7443d88820f3c21e4ac581fe0382561c24d0afe1622560c04306292afe0b182db08f5077e0ef84cc8bb307941bc8499099a17642f2c5e70bc92af6003824f0b0e151c06a478f8f1e03aa2c2c5450a6316ac2c24511817e01ac29585110a6e0262238c5170a6111be23883d108dd29de0e6817a82eb043c0ba4a4d83a205ea2d2c0010b4a171c28345538aa629dc130465d8302293224fc3f3093d078e0f181db03ae19720f1c65903c619e2552caa5013106be0d78176886710cc1e943f789f20fda55dc0c503d608241204ab9835e06a40bb4ab787b2038a55ac029004e18a2555c2df07362ac455583cb05060ccc12d448789f60b9c2434ab389f6121a558c37b06fa096a557c28305912ab631680250c6515d62ba822695570b7c16445f38be6089a554c213041a05ea553c5170b712a961da85370bce16ba2b2c5e70ac916d60d681a702ed145628a85b507692a8e1dc82c88b4716dc2d145f38ae617c62f985f095430f5c12c43f787ee127a3b3c3ff08751d963b2876704812a7e1288310953b10341e94a9b87aa0f4a3b5c3ff07a51cbe15b825e8e5b1cb439782408ed31da43b58240953313dc1c484d88abf14cc2e3855e952f0a4413f47338316013a398c7310e660902532c27d14ca042a54ac2b7137102ce061820d0165146628c85e30b312a4e0198a9195161632547ca430b311d8e0f28762951b00cc2a68a8b8bae146a536c17b02f208543d2c1a5032d1e7e207828e8f2f10343cb456d8be615b23cbc1cf02351e1620283d28a0b146c282854d01d114060c985008ec713bc1bc8227013215d4392c5e70a6d178611385cf0ba215da2dec13b01c9167618582f68a9f04ac00d45278bc216f2280c1b502f5105e2a7823f8b8e149a118c4fb09ee13d411f8231082e101425e81cf0a02053c235458f8b56163a2b1ca6d0501152e544810c8a07140c000450b82860432280c797082e0f841e6840509ee13d425e81cf036a12ec19d85630f0a1e7c3d287250a022a2c086450189f613d42ad85610a02142c2a5859d01d20a0409f82b308dd1c963b1811d02161584285859d05020adc392478f8a8215222b1c797082e0f841e6840509ee13d425e81cf09762a340da84fb09ea08fc11887850f4a158c0a7846e8ac70acc141878f04be1644086850f8a1e158a546c7851517050c3924a898ac22a1e00085098a161422542c28114ca0432541ca5d04bd2a06287855294ff154c1318a778a1e16423d1c5e30a311d8e07780f301c21d8a3c7c26504ce095c3c7459b8bae166a20bc4f709ea105c3d184ba8f5b001c06a45478a1e151a3d1c7ad14ee1e8a53ec2a104b529ee150802094f303542a0855894ef122c3d84a518002294406a4a75828a0422539c14901d91eb620b84f709ea0d7425e81cf0f5929c6133825e8a8317842a04a6f84fe29b6000859b14d3175c28147ad8f5a06d419d8a6894d7001c0684a698f2e1e1451f879f0ac20ad4533c7a9050129962b087a98b561672374c29304fd105e27b84f507fe102c20686e9097e1ea420b878494c70ad4530c28114bf098c52eca4b0b31296e2cb857f8bc215fa20bc79f046208fc0a884170f592966002824e8dd7064c0bd4417867605ec0a284170a0210662a5819301d9105e2ad8599021209fc27d84f7082e106437546e9881a0ffc1e781b504620f4427c823f02a213ec3c287ad028a296407783f909f613e427b87a90f621e9423a86e9091e1baa52cc145147e295e2ad8a558a02152c0744a5381a60004528c5410bc213f2527c293049d293600180d49497178c2c5455d8bae1572524ca3f148f03b4522c55b1487178c2a54a41856a098a51fc1450219) (ReplayFast.packedGroup 6 0x85c23284ea97970e0405141f5870207d25e4c1c302f12f1e0e08178978b051c2274bc3800e0a5a5e0c1b109392efe14f828c8a330aec0a48518977b29e40854bbb87fe130a5dcc28d05ba0a3a5dbc18702f12ed60bc8bb3834a05ea144c2a105112e6e20183dd17352ec620581ec97130b7459282f917120bda550c30315412ebe24a839b05192eb61e483c305622eae06480c500392ea638f835f0e212e9e1e380c90792031c13a81038206004a263c4c70ea912a62548420820708ec11e81028a6f086c10e853701312e96246873a96530a4408e80228a4b01240238524956f062c55b4ac982ee079c0bd4a7187aa2ca223cc2b70f610e7e15f8a708273058c16d8478816b068c1948069159200ea059c0b5016605ea05ac213074a02d41cf82f8826b04e409a8240974704cc09b8240974308541d184ea89ef07cc27b4b9f854a04ec00f439d873a12dc2734acd86720cd45664469881e0844104811a82d711a4239816b1565178e1ef85e3051a095c199839b06f60b7c1e54ad987322b625cec13f022d2e6e08c811701c203945cd81e70416059c1204b9b81f603825ccc0fb01c506b60958b5d035a0392173c2f905ee0cac190418f85ce121204fc18f013d2e5e1cd83a105f12e561ae82f895b30cb456c4b9385760a021d2c213074a02da5c8c2bb0a330a0428c8032971f103c08c41e982da07a41204b8d86020932399c0c3018a07340434637818a031c399462f85fe093a2fec0c90186031c31b85fd004e18ba1c4c38909a90b86170845d02d612125c5c3db0616096c12c82f505ee09c41cc8ad897130cac5c3c3a107950fde1ae828c83eb07d405141b383660fda5c2c3790bca1c942b284cb012e06ec0914495853e1252229c42508a6120a04fc09f009d14de29b806697070d7417b4b81822e082c08c4b7f87c211f42364b2586fa0e0c17b443b88fa10ea54dc3ff153508c61188b2495f308c457c4b0184622c0256cc23115b12b461188ad0955708c45554abb84622aea1e5c231079509061188240825304a408b4b7d96de025a5bdc29105660a2a5bccb6b0d8d2dde03b86788a4b14941264b7585421612347c20709c51a3633e86b900ea1bd231dc63b0d1e01e43464b73804e009457a4b71812e00e45b7c5130a752db60dd810c96d71bfc03a8684954b04845524b69862609525b3c009003d2d5e0018b5696cb001c1254b638136008235ac4a50d692d86150828a96bf04f400d4a83856e2a0c13e4b5d825603825adc0f301d12d661578ad296af06040694b55832605f40bb4af595ea09f25a9cb4708ed2d460528032969f03bc5354b4d829203a25a5c4030262045a2bcc5e50af1299e5338560969314240754b47888217d25a2c401054a0a2a5a1c3dd07a513760c88178892b100414540bd82c60b6c0f28379017a17b42e984cb099a11dc23d849509ba089a5a0c1ab09392cfe1bd8368967b0d8417b458b8b16097a59dc26507f529260bc8177036a064c5244b39856a09f259bc3a7058d2cd62f2857496670a4c1278b3184fe0bec19d82f696572c5410a8b2b09b12cbe0c58178965b0bec17a4b2b876e13aa594c3e107a52c9e1b082f895ab047456a407f8a0e14cc03f4b2583de05941204b23898612f41bf8b129643120c1fc4b1f830e0712527c0010afe293a58ec33700e12c6e0b784828be717cc2714b198b3609fa58bc0050602293a57acaf50b3d09ce1398aa0962b130425e821509e907b626184bb03da1362589c1f309b12c460d5849a961b2c3400e4b0385ee0bd412a83551605176615b85d8961f0a4412a45d98bb2097a54bc33b152d2c360fa813c96172bac1274b0986120bda583c33b160b0c5c17c4b03865a0c82580c34d06aa0f2a42ac00310a92bfe26084d9045213aa4a9c95302861fba57ecaeb0495171e0e885c695f706d42e34af98112031404e83ca95ef14742b04af58a1e0422579c147021114fe29f822695e30cec1404aef828603b2523ca4702112bb61eb83d295d715fc0004adb867609fa56bc14302112a660f98a9895ab03bc0704a5f856e297c13e41c5838a05e255fc3df01c92ad6156825a955b084c05b4a5985260bfc52c4aa58a0600042ae85410b77042c06a81b50b7507de0fb84d88ec714542fb45e387be096a2edc1d102f1176613e82650522095a2e8c4ff149609822e3c09b011916ee0be81788b730adc13145b788ee16ce22085ae8b5702f4552437389de1762192c32506e515f655a8aac8ae302f43b144f989de2b520efc4f103bd127e27c849e893313c424c449789e2125a04bc0bd012d026605e809889c313b427044e389da138a26fc4ed09bd00de0608036807b030401e447b89e611ea035c0bf00d5019e05f806680d302fc03444c989de1322266c4ef0999132e27784ca88ef13cc23b456b8afa15aa29fc5b70a7d14362b8850c8a6b16ac29a45298b5614a22d0c5d10b41159e2e885668b53176c2d445958bb61652299c5c70a6516c62f185ba876b16e41da45af8b660ed22d6c5b1076915e62d783b48aef16b41da42278af2089a27ec577044d000627e80008a1b143400044ff89fe000201dc0c1007502c605d80b0955f0e6c55744f589ea2b6a27bc4f715ad00e6060803889f713cc55f40a3818a028a05bc0c3016d121627d8484890713ec241448189f61202038c0c700e1)) (q (ReplayFast.packedGroup 6 0x193a24bc0c3018e031431183c70786068c248806b1582192207ac45f018603141e4823d1566114c32883e5019217fc0638623047608dc5f08bdf0c9e18e40d1849302c203d431f806b0196010c0c8445f8186031c0628623064e0ca43218be10c9d036605e80c3036601ec03c80c5079208f424184530ca2076c2778443019217fc0638623094602e41d582d305b2191c3218be308ba2f84329863d0c9e07fc0ae81a30be502f60d984a30192030c05c80c5046e0f241e1823d0c4a15b4320860b0e8a13b433b81a3017a0eac16d82d30d5e1aa42418be308ba136422186530d222ddc102815d03ca17ca05ec1b30c4a13b433b83290e8a030c062856d0c820dc4064860b094602e41e4823d01b2194c1c78515076a17dc05e84830886138c10f8138817b06cc31284ed0cee0ca405c80c3018a15b432083710e8a0364329838f0a2a17742fb81a30946125c05e844309bd02f606180c90ada182c0d98625018a1904276867706521d141b880b901b2194c1c786af0a2a128c11b83c309b2030c062865316ee12fc05e84750f5d03663a281b30c4a13b433b8329018603142b6864106e202e406c83b50a2e032430587a70d52117c0de869102ba00a401d445f818615b43a281b30c4a13b433b8329018a19041b880b901b20ed4064845f0c151e9e3a281b30c4a13b433b8329018603142b6864106e202e406c83b50192182c5f1845f97aa04e628b803c81b306cc2768677018603142b684a3046e0f0c11e838d0d522f8c35781390d3e117c233846317ba135c3d587a716ee105408d83e90c760f4c34480d902792f7611b83c317b904e62b680c303660e343548be3077a08bc09c84ea97bb1364260413987ca15b45ea80c30d5e032430584430272174c2918bdc97c70f2411e845909051d16061856d046e0f0c277874497c30f2411e83f115652f7606180c9007a182a3a2c4d90d6515b611b83c309b215b425184bf0e892dae20284c28cf30fc4009456d819203140d980770c0615b433a81bd0cbe0094391456d83660f1c11d856d0cf2126c33b46798192031403b86030cbe009416d816309e60e4431280b9065219e41ca469f877a08bc275456d83660ef411784eb0192031403b860307221894233866f004e19e42b684ed0ced15b6194856c8cf3031411b83c306de136433c456d8192031430182db02c613cc05c8395876a145c01d41b3818603140d986ad0ada1bec1ca82070406194c0de86d6872b03140d9867301861ab41e4823d0ada1bec241845316d607941bc8443018e18d427686fd0652068c34f80c90c2e128c05c83950ca60e5c27185f70bf2145416582d302ba1bdc22e86d6872b0f2411e84830192185c06186ad017206f422c86d70dee05741ca82d30af51a3e1cb868e8adb031c0d9863509da1bf434f80c50ce6032430b80c30d5a02e411b83c30d8a15b201ccbdd05b6058c2bd8227012a148c2978039014a019a5eec16317b91b160b181a303ca1b145eec0af015a089c29180388d8b07941bc82db02c60ca40d1857b076a02ac28b80388d3f06cc06186ad018a08dc1e184ef0ad91a1606186ad04021184377456d89b22daa2aac52317b906ce06186310d0a01d40d983290d8a13b61e3823b093507e606181f908c21a8a0d9c0c30d0a01d4064860f03b218c4251823b0172031411b81b30d1605840cf84ed0ca615b436184f305b62f440fc86a308c21b141f48acb007a010c023851f0d3e155407a80cb03212f460cf81610ec7089c384c523007915b606480c30c1e02e41e4823d090611640de86bd0d2e0b4c36c81fb0e1214fa276c631033e032406180750c1e05840ec80b9079208f427681ff0596089c2fc8523007a0eac16d84e30d86110c24141b381861a1403a8631036606640d186a30d8a11861e38b1083671a1403a80c3018a06cc0fd81ff0d2e194c229839308c20ef411784c109cd0e4e1de823d045e0e4a229c237078613621c9c4e902a20b4620684c0837b0f2411e845b090506ce342807517a20324061860f094602e4062823707920f0c11e81b302be05740b1863b0d2e1b0c229848317be110c22e845b0d6e1af432984c305b20e4c26b84e317a61d8a0d9c68500ea2f4406480c30c1e07641e380b9044e148c5ee86b7037a06cc36241bd8d0a01d406180c90c1e02e45e881d9044e148c5ee86b717be1b0c168856d059617bc11b83c309b21a140ec80750946030c0628237047a2f4c36384f90992124c20a869f0c76035c09e810503792f7e1e4823d07ea2aca5eec2d900792f4606184f309e21b0c5e886c497b3102c1e94685818a08dc1e18bd909b21a125edc44309d52f662628bd9097e128c06280c30c961d1639380a50e892f6626283bd045e13ac27385a9880a1302251c3bd045e128427384a2863b16b42d4831c97af030c062807b00f212ac3284bd58192030c30581630d5d19de06180c50d6201dc33b4b77818603145bb462b8192030c30582db05a61abc22c86a88c4b030c06280c70c4a01dc31546838d0601d43624bd380ea0de4363463181860314063863100ea189a5e8c3c9047a0fcc55944a38186031425186528a7f00ec28984fc89470f0c11b84a109ae2f445e784a28163015c0cc853f01612f4606180c50962129c5bc4bcf818603142528b7796ee1aca5e6c23d046e03140648b5e842f) (ReplayFast.packedGroup 6 0x18d406186ad011610441e383bd047602e411780a90086025402480470df21bb418a819107b6114c065843307a6130c09284f10652159427585750886119422a80af040602f437340a98192185c03386d502be024c0638635017202a41d883ad0652154c219853d0d0a089a054c0c90c2e019c36a815f018e18d405483af159502a606386350126144204cc0c90c2e019c36a815f018e18d406186ad01160de405484330652068c04c80430ae2029c29b4099815210cc24886f909261bb404c80c90c2e019c36a815f012600a420883c7047608dc1e18191062a032c12881250de615542b440a98192185c03386d502be088437d84ef0126031c31a83c7047602e424e8685093e0fc436986f3033e155411340998192019c062802280cf024c0648617018e18d406186ad011600a41e3823b046e077422684ef06f210a4112816102c61b4c37d849f086210cc37a849306520b5c37680d70322010c04c85ab0a7202a429680668853077422683790192185c06186ad005210441de83c904421bec21886f505ae10a428985a100760a54012802704ee1b5c37b845d059910a606486170052077422682210df610c437a8093018e18d411d82370a761c0456380430dda04ec0c8422189de024c0648617018e18d406186ad011600a420883c7047602e43628433093a1a141f284fb0baa0b2c0f2c19908c210820eec029046e0f0c21484d514da130a049c08b0052088411181e103ba024c0f286d50dda1bfc21786fb0192185c16d80c70c6a00a420883c7007a2b2c29183290ba610cc23d83e51781128e0b182db0bc111ae06280c90c0e19cc045802902be058c32d842f08ad117e16d85b309f5115e06180c50d0201d43614433811610cc37e4453878e2c440bd444d8116030c0628b788867030c06286828843022c06180c50dde1a8403b8666883f0ffc219441b87fe29c220ac3e115d9022e06180c501161d62209c0c901861af430e80250dc10b461fe847d07c211aa0dec3fd14e1054611e822f08ae054206cc16308ed02f60b182db0b6d025e20082a5051900a606280c9012e03d411b8029017a030c062808b01920f0c06c84d70eba06f416884130956129430d44138c3212c431042d1877a08bc27341bd817a030c062808b0eba0f0c11b84d700521d4406484c70c3d036606c840b17b9036606c80c3018a022c05e874b0e9e11343a9840517b900a601480f585222eaa014c0c5019200a404bc11d003500a605e80c3018a022c06c874b0052025c3a78b730e21025e06180c5011602f43a880d9047a1d2c014822f0e921c440a7802515ae15642938421083e058c16d803d012e198c36b81db06f22df204bc0c3018a022c05e875101b21d2c3a4871115ae15642938421005203d43a4874b018a08f41178711029e0094285865f0ab20dc42938421083e07940b182db012e2dbc01e41078192031400d40f5895603d4205875c81eb030c062808b154e1d7206cc0c50786030c04580bd046e13643aa82d109121d72014c3c3046e136406c81bd03b203d401480c3018a022c05e875108361d4c260840b081a1d3c3a58107082a104c226c711083b0aec0a38af4882b0ef406480c307921b1c308837116e20aec16686c0820f030c11e822f082a041c0aa869a883716a407a41bd846e0f0c26c80f50b52036406186ad06e2032430581bd01ea00a4062808b017a1d443a98bdd0816103425a874f0e961acc0f28413082a299415d8b70837b03d422984be836706cc25584a70d9106ce35a86ac81eb030c062808b017a1d743a884c70186031404580bd0eba0f0c11b84d70d8e12cc3594029817a030c062808b019208dc1e483c3047a00a426b875d0366120c20d86c70d66184425886cf037a107407a869a8837030c01480bd018a022c3ae84c70ea106ce35786c309561b2a014c45f0052030c11b83c3083606cc251841d8186116422986c08837117c01480bd0186031404583c9047a120c35f841b098a13042058b3688371d443a980c909b6031422685c10a4e106c594841c88bf00a406183bd079208f45b584c30906102c16386be805302f406180c501160f2411e822f08be00a45b584c309061d4c20686cd0896055434c40298192030c26481bd0e22114c30880290d3513261e182370186128e26c86ca88bf02f406180c5011613140d987530982102c22f874e836713142d440d9818603143258641011602f406c875308a61944255875d097e1304205874f0366117e15d87108367030c06283c9166e191a06cc0c501860364229865081eb00a438840d9818603143258641011602f426284ab0b521d7205ec0c5036602f403d80c300f20f0c11b84d90ca20dbc07a80c90bfe036432682db02c613cc05c845f092f16bc289803c88bf031406180c70c460ca4276864e81eb06cc06280c3077a08bc1c7865309d603140d980bd00f201ec0618237078603d40ed84d90ca103d605e81b300f601e406180c5071e194c1c6864708ce18f40fd80c70c4613b432781a3019217fc06c864d05b6058c27980b90ec503660d980bd00f201ec06180c5079208f424180d9071e0e3432984590c8d03660d980bd00f601e422f80d9018603141e4823d1566114c32881db06de13bc1f284a3078e08ec05c8515076a16b42f6855708e2165426480f50c8609a412184970936))) (q (q (ReplayFast.packedGroup 6 0x584062864106e20ca42788411077a02e411781390baa0ed41c686a901521abc22c84ea81530fa427d409981860324305808b005203141e4823d01322f540af815d0c761a4421886a705ae0124054845b0909026601b80c3018a19041b880c90c16011c045862503460ca42788029082202e404c8653071e02d435280bd02a2012416b82db05a61a9c35786a9086210b4170863b16ee1a440f084cb040a2cd2024c08b006e030c062865302a20e3c3208371008e189419484f10052104405c8237078614542f684f900922dda0a8c2370786128426a8bce817b030c064860b01720f941fa80bc816b0b6424b4099806e030c062864106e2032430580470116189419484f10052104405c8099016a0f9405480bd88be1aba054c3bd045e02a205ac0c30192182c05c83c9047a02d435784850c56125a05ac411077a02e411780af97b602f204cc0c3011600dc0148411077a08bc1d5838d0d52026405686af09d6030c064860b0886036409c85d4815b0f2411e84590909026606183ab08220ef411783e5013211ec35780a988fa0fb454d84e88133030c1a080c50c820dc420883bd046e0f0c11785cd0bca13e45bb84d5083613aa023c08b006e011c03c80c300ee13b43584047806e022c27680c3018a19dc03d864e806f022c1e3823b0192031401b86730c0e011c0b081630cae115c04c849f0865026601b8047018a0894061864b018e189c11d822f065202640548068813300dc023846b089a0314064860702be196c014808b0ce6058c22b84310cfa0dd411184110a56179405784ca80cf0294056852100d1011e01480c5006e026402380c30c96032430380250cc6009c33f806701630ef41e4822f08ce085c27482cd083e0ffc1464093846e0f0c26a4047878e08ec04980c5019200dc30380470186192c0638627047608bc05a80a980ae065c3344099808e031401b80c90c0e02a401d80c5006e19cc22681db09de030c32581fd018e189c1e3823b0172148c04c82268153030c06280370c9603243038029047a08bc012866301522b940aa40a9806e0314061864b0192181c013867f004a198c04580a90ca602bc023867300521044221845d0d1e2d4c22b40a9818a030c01b864b0192181c0a8867f015200943318467072502a601b80c5089a02a406183a90ce6076c27780470c9607f406386270192181c05c80b082a3031401b844d0152030c1d4867303b613bc023864b03fa031c31380c90c0e02e401380b1816219a42308433034614fa054c44d015202be25083bd045e030c062808b089a00dc33984a709ce194a054c0c5006e19cc0ed84ef0186192c0fe80c70c4e00a420883c7047602e426585ef059602660d18093893610ca023c0c5006e19cc061864b03fa031c31380c90c0e022c0148411078e02e41d983af05ae0b6c169868d08ae19fc218842d089a078c02384cb0bde0b2c0cf81990346195c334843307e62d02023c08b077a030c062822f0942129c01cc65308b213a201bc08b0052104406480c3007218c403a860f012602a4023821d037207ec0fc8433065202642268bd309f217a42f585ef0a5a144c035813900d201141698a69006d026604580390c6201d404980a9008e07e42198329018603140ff865303f61a5c0db80c90c1e07640148411077a02e41e4809908ae0b6c057863b086e1ae41bb81510ba6148c2d1851500760a5415c82770d7a119c16641518192030c30782db077a08bc5ed80d8815f0b6c09180ab8e1215a204cc3bd045e0262054c0c90186022c01c80750052031427984ef08ae1b1c216842f0045025622d84c109d1024e06480c3011600e403a860f02c6115c01480c502be18ec215842502ba1a5c572815107a5011e04580390c62011c19484ed0865011e061808b007201d431880470332068c35184610865019e0148237078601265dd84d4808f0324061808b007201d430781d90c6202e427e82cb0aea089c2b385a1088217bc392852f0aaa011c5e8804900ce15ec04a806a80cf022c01c807501861a2c35b80c90c1e07640148411079208f41d4806708ee115c1fa84850126113426581b308b2116c36c86bc8127030c045803900ea0764318802908220314217842d0c761ae40928553052e2f0c29240678186022c01c8075077a0f2422182c1059e1af2024c0b9007207642ba80470192030c04580750a7e183a023c0c90186022c01c80750c1e07640148411018a0b5c16d868d08ae10b4218844d170a18ea01cc0c70c6a019c219832909e2012404980c90c2e030c356808b0172011c37d816305b600e405580a70169011e06186ad01160ef4062822f008e081c10186530dae026622d84ea808f031c31a806708660ca42788049008e024c06486170052104405c80c5079208f404c83e5090a02a416584290bde008c216844d06f21332054c0c70c6a019c219832909e2011c04980c90c2e030c356808b0052104405c80c502be057436a86d703ba10c422d844d0dea194c1bc84cd05ae0e5c2bc409989e210441b984990dfe177c21782cb02be1b52033c049008e024c0648617018e00a420883c7047602e4342870d093a0f9425186fb093e19e2024c0c70c6a068c0f28432808f031c31a83c7008e06640d18421162210ca023c029046e0f0c04c86ff09aa0ffc064861700ce1b540af8093018e) (ReplayFast.packedGroup 6 0x1484035432f857e05245344329800e0014427432586c60a3a18ac121177901ee13385910b0e097c5bd807a85bb0a5405282dc8613158456b4301857e1ec217ec12115ad0b864ee83d513b50346068819916b5063607d818d01bd0b76548802e82d70f3c1e6816a85a70c341388254859b27e41ea89fe8597122c46f42c1839e046215cc31b0ba10126227804916b50a5e14b8a288557122444842978912289a14ac31b04c509be1a28a590526094658c8582844b0d142d282f284470c6c130422181e6207210fc7f509161fba10ec01b003e0e2c051421b8136014210bc3cf038e05ec108811a840b07040f781188407048452841fd86560c520f3c1ef03ce2e3a0fcc191039e2eca0f2c211046105561558041003d021604281e482a305440aa41e583d6028a0f1c28f17722e1a0f0c3b707720c520efc3c1078a0c520edc2b50fd106a60d4807081430bd40ed82f880ab0c24050805483bb031c062804e83b70dec18a41b986fe13420dbc1cf15c906ce1bd83830519068e1338260833f073c0bc4199823a2e72057c35d015e2e241474161868a29ba0aec1cd02f105563dc8301102d054617e82ff0f7904e60a28a4881830304251412d8bc60a2a045c3e1011501e616e807882470a7c5d740d988022efa05ec26f154102d60968b9a81630ff45bf40af88160fda01dc3dd007502b619a8bc081530f742de40a7865e2c4204cc20f07390256207811a81270f7c12b408b88fa0fe203dc26716c901e61e083c505be2da2034c2bf02921c0a033c14914e61144024c5c50a99011e0b2814e807704ec07040398422053a01bc163007900a61de80c3018a08bc0148411011600dc01c807900f60124329804700760ea41d5838d0c8e019c32881db099617ac220806909d20ffc2604069818a032406185ff0886116406c864c80cf030c062808b0092194c01b803900f601e4014804700760e3432380670192024c1ff841f07a610d40114067877a08bc23184ea808f08dc1e184a109aa2f5a01dc0c3018a022c0248653008e00dc01c8079018e01ec3118329019217fc278802908220ef405c822f00ce086c0fd863d00d200ec32884cb0bda145416b82db0c8a19342118094807700a402384f1011600dc01c807900f6030c06380c50c460ca4033821b0092194c0fd863d00d200ec2b581b7043e03242ff8411077a02e41178123013218ea034c0c3018a08dc1e1836f06da1944322869f08ca107c26a40678186031404580490ca6011c01b803900f2031c03d8623065203242ff84f1005210441de822f00ce1754034863b03ae057c01d83af06de0db43288645085a19345ed8476807717bc20880c3017203141da84cb00761942034c0c50192030c2ff80b900d20ed416b82db0c8a10c43264069818603140534067808e022c01b803900f2030c06380c500f6188c0d180c90bfe13c401480b900d218ec03380a786de0db432884370c89019e04580c5018600dc01c807b0172011c2788079019217fc0638623034601a431d80490ca60ca40148411077a08bc0338651013310bc057864c80d3075c0af82ca80cf011c0458037007201e406180c7018a01ec31181a3065203242ff84f10052104405c81db09960b2c2f6816302be1454326863b05ae10c43224049808e022c01b803900f2030c06380c500f6188c0d18329019217fc2788029082202e4258838f03fe0124328836f03b6132c2f685ef0a2a0b2c16b82db02be191432684310c75012601c81ff006e0e3c2588047011601e406180c7018a01ec31181a3019217fc2788029017201241b68645085a10dc326863b02c6075c16585f909c10126014808b006e00e403c807b007607fc1c784b1008e030c06380c50c460ca427880b90aee17c4270403b818a032406185ff05ae0b6c322842d0c9900e6014808b006e019c1b78b77009201dc062836d0cda109c11b83c309aa0dac33880c90c0600e433a80470c4a104401d8025004e197c33780b1098500ee06480c50c060b6c0b181a306520f1c1e1803b0a3e148c29685d300d613ec02183e7062a094433540678192031401b808b009201dc30180390cea0b6c0b18391008e18940d1832909e202e40334039818a00dc045804900ee0e440238625065213c401480b9016a00e432a8069076a145428b84710bda029c04c8658814f02d4062862503460ca4208823b046e10bc5bb81df0cca035c0c8804300d5026606480c50c06057c01e4069806e022c0248077018a00e432a80c90c06011c31281a309e200a406182d705a60b64336866f0cd610c41fa8659015a057c329820702a2026201cc029011600dc03b80b5019203143018391008e18940d1832909e20ef406180b9045e02a416b82d30cda19bc2168b7700d21284252803880d301dc06280c90c0602e43128391016a02a416b866d085a2ddc21881e302c2104404c84cb014e17a42968068816b03141b7836d16ee10b433640a982c2019e0338394813303240628603082202e41d782d70cda10c421681e316ee0b2c2f784ca8093011c04580370c4a068c1948029078e032406180c50786182c32083710132012416b82db0d4e1abc218863b03c20c9428882af15821aaa04cc0c301321a24064860b008e00dc0458029077a08bc05482d705b618ac35386af09d2108c21684c08153189406180c90c16)) (q (ReplayFast.packedGroup 6 0x76403b871f0192031433d83bd0786041c0e983670052123408787970e4d074e06e807703a5009606e80c5019219ec2a78025020d106615d827c82070324063810281bb03743c643c18782051427f81b50831124e0da854a892305f40cf4483869229ba23dc1470a9511de53c8ad680ff029403f40dd975603740834473878e0f0c54f40d1950e034220ec30b05e90d960e7817a83bb05cc0ee42cf8522024a13dc4090829089e15d842683b31c4c001870e833b0f843c241418b32167c52180f58a1e035e57785010a15030e002850c804f009c28540b9800e034a03bc0c5018e0c2c0284075856e16e452e827a80bb0a7c56940598a0a00c202bc31b0f41011e1de83c90592030c02385fd0de2015c35d4047808e1e441b28792808f0adc15f8798808b2b5c013ca4515dd0096012871d00b21dbc0a1811d0212009438e80590ede050c3c8822f008e156c5258a4315de03a407780c90186031c009826504c21cfc02d805d0c51009602c83bd07920b241178047059e1c8c08e80c90186031401282b70eda2b5c0a185610f52009c304860101ea09fc19d807701121d32013c143056e030c06280c70afa009c31e8309008a18dc39a4025823a01d401280f514ca2bd413e8b7303b207ec0a181410b321db452580c3018e15f412f870b0192030c05c80c704ca0b6401e80130a46035c113819d0d39009606180c50cc200943234075823a032406180c50c261834302814301ea030c0628a65036a01d4043874880b30ef41e482c9045e011c11d80c90186031411b823d018e1df43b4877b0e2e0adc20e860d0bf600741488a5f00b21cf2231c0ef0025107606180c70afa0adc06480c5018e00741488a8314be09f413285991486004c077873d00b603aa209c3ff168500ae06480c30056104a1b2c2b505761c6a187ca6702110b3e1678baa829b15740a6810a859f08f411b813d023a0a4406e82af0f161de45d387190f1206f423941d3877a030c06283c30112021c0e9836481bb047414880dd000e03240638afd000209942a08b4f0025037606e812b0ec10a161f082ce8507050c07440dd84860474148822f061e04ec5d68285008e0374141841d0c6e090c5d6835f06ba0bac117823703aa0cec11d823d08c61e04398874b0f0e1c5c39e8005150e0e3c2df84a888c7118c0028a870ac211dc3a48acf0eed11de23b8ad70e4d11de56783091751118e11d80c3046e08f4117870f0e5a1cec394872b028606ec0528690883b090c5d683c7077a11dc18f841d08f6120c2318005044a2e9223dc23b046e08f41178731000a11ea231c23b018608dc11e822f09060014387872d0e521cac39a81430636029434a441d8efe1ce4002849081bb090c09d8bad083a0a3c1de823b07920f0c11782cf1762118c0cb80dd17b1107601483c7077a030c11b83c9045e1072248c4830ee20c2438f44838a1a140c2c3855d0c5e08ec11b823d045e1c3c56b872c88f708ec11b823d045e1dfc39882ff161511de1e380c50786031c188805081bb03740bb4285878e0ef40618237079208bc142840b0052107657c81d4861f107411b823d027a0a94187441d87860f241218277056204c409d829104ee090c08e83bd079208bc5d38047059202c423b87930e3610743bd44778476030c11b823d045e031c23b87830ed21c5c39e82bb0292297c31980590d2511de23987210e2a051415a8af488e70adc20e8af502861dca187c11d0ebe1df4003876f06121c72186c30d061e0f2a212c3d9084901c62338070870b134c26c834d070a0bda238c321014111ae27584f507460be2233c331066e0bd2232c5e704e911861ec8ac4868f0cac1c283ca86870d0c47f834713d10d0e1a189f5069224021a1c3450686241222fc209032d11761ef80e088b704ac08942c182e60bdc026808c83cb069416081e50f2d08161e78205178d05360da8178829705340a541fd83fa0bda229c1b308a5045e2078116888311042b7445982f61e940bc445788e611bc1f08ab288ab021c109817a81470e1c05144538656078a12cc25904b62b6417b444d96360fea200c0ff156d030627980c0815f102c05742c1881a0b02045c3d50115048e2008122886f026c043414b82960902212c0ff01c50c9624588b2848b292c521825f084a03a2112c40b0649058618d8161044a091415c4335814a052419a443589162692219c401080e120a068c5450aa20342218c0ff00750d1e1a389ee885f122c48d442b89162342214ca5509fd109e1a28280884b03bc59d44238a1229ca210c50915dd107e5408a728837029404143f98916264a068c0f301a10e3e052838f0a0d0fde245894487db051454385510ac20fb21f9c48d091622721f8c14507db042456a80e887d704ac07243e9841e13aa155c2ab11290f065448a3e872b03cc1ca43b58b620faa1d9c14900650ec60a18a68875f048408443ad828e29a21d5c9ab07aa26921d4c82707aa207a1cec14702190e562848b4c8333066453543938a122d6a184ca8706110e4624587bc871f14cc041438d891621c21c5c3450dd10dee15b856286f30adc530437788ea01221bac3170b710b8617083d707b628aa1b9c2b714d10dae1b583dd07aa24f21b7c8cd07aa23221b6c96907aa258a1b5c93f07b228aa1a0c91107aa24520b7c16f15650cd6549825e80d7) (ReplayFast.packedGroup 6 0xa220d9c25504b60b7c0d9432d86660cb21dcc3b707720c4a1a5c34b031d11961ef8b5c86db0c0c1b6445d90760294424441b865612a2156c30705590f261838ab48757048426541ed83da0fa457f429d84da01da11ec29d060e119411e8256853b0a7426241e383c613021d4c1bb16da157c20d43a187320e8414342a7814a22d20fcc2a704da2b4a0f9c1f906ca07cc1e4438d86360de207aca8101e90e1624687c686df122c41a436d86a611721b5c38d10d50d46245889a864f122c4d9424f89161f420a6c24f157a160c0be814c817f1eb455e854505f61ea456d82f680d70c9c05f82d900d50d062168a9880c702940a18062858f0f3c0e5817b02f2085459141b3879e2e5c16381b306a20bda0d9c1b3066601da170c12709a5033e09080ce859b070402b41298252015a0d1c3cf038a12ea05cc0f3000e02e426685910345092e0bd84c1097e10145d041c5870a07cc0e2423f83122f220ccc2bf0c2a0e72073c31706760de2032c50d0b3e0a0458387b08003000427f85411486034c0be8ade805f14141d58217059a0ea41a08505075613e42c3859106d60b8400383cf06da092c132836f005e0acc3cf805f86760e3c0da8094805f001c0008541005e0664534402f89fe1e8c283823f01de0294534802f01ce00d402f8065002514161b6836b05c2001c1d484fd82862a1c2a8849381da064c249817a81732a042a380b889f30dac17080070a19085e1e78217068510ee281850d0b36161c599437d85520952198c33106f90ff61fe83d5087510a60a1842889ef05ec260817903e6069402b44f589162502162c2c500ed13ce1d78af716a113c640b848910350ab6156825489df029445e439380060e4a276c48b1391132624589e288eb122c4bc445d869601da22ac47f0d0d10f61d082c882d305940b4821c83eb07d40bc4011854a004219cc2bb067107ee0e4845481270f7c049419b872e13220bfc48b08e905c60e08bb681272d64157813b007602a40b88767012505b60b68b0c812711741ef85e7012613dc21e843f07fa05c20adc057026a03e422e40d5800e04842a2856114d6035408581090336056c0bf81fb0ae513ae2078b6089d3123444b404b80962f2c1198b1c89c7032417c43e987460fa21bec37d073201da26fc8bb117e0adc3e244dd8b3e143c2cb8541024216ea1dfc39906420efc1b4449586ca074e0e9819e8687073457383430231093628685d10b0e0932232c40b06ba0a1a091c3db053e1254091825b04ae0b7c0f2401196b20abc054813b007609b413884650022008c0f8804d0145092e125825e89b700ec0048b9e89af015c09a84d381ee037a194c32910aa247a266c5870a8e160452180b981d62d5405c44cb8286295c56b401b8136006a167c265059d12b62ad85c3095a1142264c20709c1131e0638256898b0a6403b40dd84ce0372252c4a5165d02de07980b6896b0f5c11b44b183120712072c3d901c912ae04d804e89530c1c03b44a787be12960c581f581ca05da00ec01d03ea007a251c0030a19127e23584ba874b0e94047449d868a0dea0d1c267049a068a196c32d05e9126e53e82a109330f3c145402782f205dc0da8193004d125e02b813501f2038223ac48d147911ce23989e5091a2752239c48909162762234c9c3091226fa229c48b1425105e24588fa87eb0afc1d643cb8916262219cc70517250cde1e28aa2835f163c3d485d88253100c09441078672126a072c20901ca038c0d38106835301c419b81a9035d0a96157858481bb00145c64097839e02560bc809502f501e657982bf0bae097a02ec097168a0e6c152805d07b601e42f38333156201da04ac1a5012a2e3c23480dc879305cc58a40b78f1e034a046c089016e0232126c317165a09321e3c2931505092e5bd824a83bb0d7c17c83cf06be07721e1ca950fdd0ef61cd8aaf04aa0b7c164835185ea0d2c063434785f207760ee82f6868705e45da80dc863f29340e9815c8477102c11d420d8396130c10a817a831f0c1c17b417182e20fd40c740b7841a02da186c983130a11d44c3427d829205143f640d9892a0f6c06c80c500b9040e150810284d70ad40a28a8484b308d41148119022610240ab4241857e052402c423d85be01da11dc351051908de185802484630d8452682c10bb5018e076841700c508be1358256804b009417a41e994fe03a2012c02504b1052e012814a83cb009418641e3804a0d1a0eec02508a5076601281e283a700940f240af804a02ba09ac025174504b60128134816b009405a4111804a2b62087c0251715041e01281e88207009409640dd804a08c2064c0251601031e0128ad0818b00945554077804a0f2a02bc0250481011e59181788053099c571825e804b00a45d582910e460094286859f0f361e54015c2b704f900a606e80c5019219ea012c025047608dc01484dd092e1ccc06e80c5019219ec0ec83bd079200a416481070786043c0e783690056009406e80c5019219ec11d8237047a08bc02380030ebe1d1c1a48764808f1cdc39583490e7500a624b810703b2009406e80c5019219ec5d58743078e0ef41e483c3018e01dc0e983670052043c08881dd05920c7c015805108e6040c0e784150686015c0234497804a03745d582af1799076601280dd018a03245d582af046e08f45af80dd004a)))) (q (q (q (ReplayFast.packedGroup 6 0x894020840b1202001c0a1850d0182140c03d890d0aba24240de83af12150106112809711d500be112807f059601fc017840b018a087c08280410fa6244c4268143072500be03f802f000e105a034c0690a020662017c23b00fe03c401787cb09fe2a1c0a184290182158407988f9075e23d447b83e1168a11f41ea82b3048900be11d807f01e20514127840b0a1a2a1c03d848b0aa215840178911033a24620a2c24f01830c2415f8121018103c610f84fd0f9903060a283090446143421484ff072a108c08f82010b9603c43d18bc5018200c2112c363044a102c0e88269074e130a134ca4d03a22ab4047423b80fe087a111c1430a35087e245809711d906e60a2849281a7005c49d807f802e0fda025c143057e0cac2c7851d04c6097c018803306320b6413485930be2066c22880f50b95005e04b807f0096005c03980af0372034c02089cf0fde25dc4a980f3050615442a6851d0aba2d441d782b3168a2742020c40b0081034e057821f01a622dc09188c30242132c3e1421f815e22c20dcc017015e012c171840b000e143403d8a1e80ff0b8c00b804b00fe102c057821f000606e43dc886b028603645b0888f107e0acc279421f802e02bc171804b00fe087c543854504461ee440880f316ae205a111ca870aa2102c4cf83b102860acc5ad8b61139d087e0578017009622c43e1842901a703cc460407f800e102c057807f01a62a1c286856100f620440a183b1075e0acc5a28a1c81a7001c460850d00f501fe42f8999018601ea025c0170816031402580af13ad01be0a1832b057e14745a8404b802e0b8c057804b07c2001c54d899f150e15840378aa51025012e0578007009602bc45888c5000e0f02037c143075e2882025c04b0fc60f0440a404b950e0cbc2a8856101ae266a00bc097002d00760018858802f00742058073002e01061508123051a08ec1ac827105a6012c0208076802f0074171807f0856034c00382eb002e2a0428780d7043d005e18d82eb081616442d382950446122c1598265168a0a2c14782a305360cec1ac807705e601bc17d8051002e087c4ee801301de0eaa069c31b0816143415c8a870f62169c132854505660a2c14782a305360cec1ac807705e60bec037805300a205f400b846301a501fe00e82e3064a01fc003847480ff11d4286840b0b22161c245829505660a2c147829105460a6c19d83590eea01dc17d806f00a2024403f87ea803b0bfc150840b16c20acc171801d05ba000c27f8a870b16290c2b082650916095c017883285bb007420582ff018a000c2828434803b01cc17f82a108160a3400e803516c20acc171884505ba0e4217fc40b05c610ac1c18003063614342c885a7052a0acc5a2828f06760bcc17f897b0fee10bc4ef43838f7e21cc432800709f90cae2b08551028a107451f425386ba16720d1c3db06ba0b1c0d18b95170611ac1958252853f2d54529429985320e0c14f841a893f102c1ae83a1093d106e1ae8b95083613061d18bb0897715842a880d6893f0714106849e87d312ec1f484c0805f050c1d78b5b005d05b607983aa80970a8412a867b003e012c0b68012818b0a845b0828d07ae031412b450793061416079800085c70b8c254c48b14090e861ae82f905ee0cac205829f074208f2217c12106110b8e05789f284a7094c183828683e710bc48780b7822a125448188e1016e241c48988ef11ce03cc3e982b70952050c19d8b0503d102de08a8495016d067e0f9819e816f0b8c48380b70a0a0f3411b83e111c2240c48c884d00061342282c2e3120e02dc28283e111ca23e447888e909a61f2a282c50507c2240c48c800709a114161f088d511ae236446e87c909a703d4254859109a5137617a84dd05ed13e618582f50b3a137618b833b14c510e623e843889a72c1c52044d1856a0192266cb070ac5131e15a84c5948212ce5838280895f0d3458444ad84ce097c561858d05f6166c57882f689530adc253c14105010db6090836c89330aa412b4491960e16e220ec1b50f650db60a28a750ab6290c5ad42f1862e2902177c24b05f102de47380b702290ba6148858484d70c2c2ce83bf05e902de05b88e104d6244c0e9891705d2125447742e981e6048426587d284d7238405b826b05c710bc487426b87ae2a6c11b8785153a245c426891911de051409083af0ab2150432e891a83a70f6c3b540b7816e0452086c145056a043425784b308a21724140410d856a051413584ad0219045648e848912350356149802a817f047408a40b791fa035405f819311c2239c489800703a623bc24880b683a7239c0c98007016e05f401387d2829b048414980070299035621780bf0942241c3ab875b11c223f44878a9b122e246c06a81d311dd035600380d50a621ea4599414d89ba2cc40a640bf920e238447388fd017e244c079800702ee05f452940bf885e23844878a9b122e0a4c1b2817711de05f409080be858b129c59742c3857e05240f4429d83c22cfa144c267078d09c6138829c84a3122446f42498512098417682f104a20922144c5890b1a15fc2cd824905de09fa0dcc85f000624aa0c7c4d10372063a143c407050e0b0c16240c7883a0c2c063825483b30c1c254830b03b20db400e82e905c6126412b41d986060c1c17c81d90512031c1e7825689530d7c0ee82f9098e) (ReplayFast.packedGroup 6 0x34c42f883910b6010618d85b8807b0744526831f01a6217200dc4b10136006c0fd803f00ad002e00b802b03e629340c9807d015a000c020803d00ce012c0058045024228742458a2a801729340c98045023a2d64157800b003d012e001800710da171c4dd833b0095019e0e88a4d063e034c430403d802e00ac0f980ad008229340c98075007a050c03383d7033a039c1eb84bb0f5206bc4fe82e90831019e0a18a4d0326000c00380e70bb629340d2886f013607ec0cb403d802e00ac0f98a4d0326000c250806b007a0f5c0ce831f00f6218a01ec2bb029229cc0338a8d0aa2153410383970a3a1ea42e280310832113c16b816309c200f428b85f880f7161413985c705520d6c0f24075802e00ac0f980ad00fa01045268193063e001c1ff83d50106050c03a81d3082a03d40a981590976291c2cf81af019a030415d84190da20a441f7825680eb29340de81430822064c00384a115de12ec03a854d0a3a274c03d89b880eb050c0038aef0976153428e855d0b8a122c4f08075137d020e00b802b03e601f418f8083133d01ae0e88a4d063e000c00380d310b101065268193063e000c00380bb008201ac0a180c501cf048452340c583a22934069888480d7001c250897512fe01ac1eb819d132102ee0e88a4d01a6220a020c31f0176050c1ff8411149a064c0e884a1008203b42a8854d0a3a15742e28075018a105443480d38b8e10dc1ad8aac818b0a944e340bb931e0a944ba40ad815a005c01581f300fa206403f80ad8056005c0f98a4d0326108403e831f133e005c0f98a4d03261084041c31f064d01f659383610bb629340e88231049606940c884cf038901ee2ae85c500eb0afc1ce8af3178a00c422881ff023e13ec22081be80d70afc0a48a730aa2153428e855d0b8a265417e8bc500622a3422884fb168e066a031c2b5084d00be09f83728057018c017802b00fa01ac0038075002e20343fb830b0b3a08dc27c882f07b60b1c1aa82f516060c8422c8aaf010501d60358007005e00ac03e84b50fed01ae00b802b005e018c03e806b096a1fdc03a84d1087601ea03ec02f00fa00bc0358017005600bc031807509a202b405d83d7033a1eec4168181054a209410184950fd102ee3da87f30fea06f40c087f1040612543ef40ad8056018c21d84d1005e01ea03ac49500e901f600187be80f720a40de882e80eb2a1c2a887e100f606e40de880880d714144104063900200be24a802e80c30c2c2ce80e705e900be017802b00d612bc031800700c202b44bd830b0b3a0bd419d8355062e01d41388b0e80c3018c003802b002e01f44ca89cb06160bd418b806080fb12d44e5406380c600aa035c02f0056005c0358007000601f405d80ad10c902ee434885d1106050c5ad85510a9a163c2ae82fd110a07e45ac8265065a02ec130407d8006001c03e80ad10b2161405e82910552297c05dc31709c502b602584bb0676163c1ba82f880fb21a442e83d7033a20f4037888680d700ac01780638092018c00b85051419018e017802b0092005c281855d00c606f44ca82fd1421018e54384bb115e0cbc4c84049856e0192017c495005e000c003802b00e6005c0248063095e2704185810f046e167417a80c5058e0cec1aa827104aa0a44557806b01e601f422c8321010712dc1e2816a80fb09fc2cc814114862d344c3406b861612bc2ce835504e20954148833b1306050413f406390ee216c433845d01e6050c25d84cb01a6147408e82af005a00d400f4049809212d44e0404990b6219c43a883b02860f5c152819d10f221ec15d84f2806710340cf402f892a2a1c25d898a805700ac40c807f0057125400b802f0092018c505899f0286012c19f833d005615442b0806b050500ae15b858f0a3a1ea42dc872f16a200cc01582d5064602ec3a0831c80d70334084406393e6012624a802f095201241a2804b071a0c92025c2b702860512024c495002e00bc25480f1009226540258405082a01860a180030f3a22fc50680a500c606540798b5b032607a42a8817b057a163c28e85290a6a06d4130802d00c201f4041837100d5012e18d88be809300bc254801702b2054c4ca804908a60afc1618263019a16342ae8af28093005c50a84a1057e050c00384bb0272012c2c783e50092097c1f382ed0dc602b436f40f1892a03c20a2c30f050203342cc8a43050503c600380f1056e0d14253897a81e3001c27640d9897a0dfc26c40d390ee05b443c40c592fe28340b68a1081830a944de40bf89162862020c2a5136d00be0178819005e13fc5438a43008212ec4cf402f805e01fa03dc807154a1f82017c017005e2a1c2a8807b008310340e7836502f2064c0be80ed027e010203dca87097614342cf83f9056e109a017c02f103200bc03d849513e210bc4c0407b805e06dc27e8980805f01fc05f802f092a2a1c2b0855100f6141c17e89f6805f005c286859f150e03041eb802f044e12541eb8a870ac206744fe82fd130d0306060850d0b3e13f424a8985071625ca060ca870ac227ac17e849512fd01ee079807a817f06dc27e83ca80ff122c419407b853e03aa017c19d13da108c25d8193005d010605f8a50805f0d944bf4017815e005c01780d3044a236a00bc0af002e00bc02082250f9d0106020807b044a102c47980d9018a242c0b6890880f7)) (q (ReplayFast.packedGroup 6 0x2dc25283dd001e03a407a81030222099c0c58b2f096208c416381b5005201a43e984d7031a2ae4036811d009e0bec08580910ab6158452585350a62097c56e8279010100a60c583d907ba0f3c1e684d7047216d40c68ab900a6053c02780150026121c13a83bb05be0b9c236833b00520adc0ed4111820603a425283d9022201a4410411187b2269a081c18b132a009c40640f5820603a407a800f00d21fda081c00f12f503d600789ca81d312941ee80e901ea040c0888a3304ce0a4c1448249102d044625283d9145d040e50c80f581d212941ec83dd091603d45108a1f0512206207ac48b141503a600784c9001e275a06cc40b17620e8c0f6403d89ca00f2063c1630b1e1ea426340b7839e2cba01ec0d90985003e007800b007a08dc1ef805a807b003c00582c507ee00f203ac40b020501561ef82b502c6163c3d4825f059e2ce2028c0eb01d2064c09f8218801f02240b4808906160bdc17a80c7001e0e64185825506fa0ab4198821b06d1003e02d8089046e0f6c07a80c706160bd418b83d7079a0bdc1cc833b016e09941368075022209c41a7838100aa01440be8189001e008c08e813d02de08b40b281d508da05ec0c9818f008a06bc0cc87fb0ff20db43fe419986160bd418b823707ae068427c8220831f06dc0c780f315c206842a1830d0769063e3f283791305031e044834b016e0a840638b6081eb022411b821701e902c605883a705a104c61b7881a823f0a840ec405b80b61f62023c1d1008d01ee201813080b7047c03d805a82630f6c1578ae50262096c010843f070e07ac26a411f843e01ee08f807b092a24ba03dc935023e01ec49b8017124501ee4918069856e01a202fc05f00f505b60e9816c82ff200c24487fe821b04340bb415d931a05262448988828b233c0de88ca821b05ec0be81b50629031605282b7028e03145a8833b15160be42c682f081370c1c1ae8b950982026a078c823037a20aa05bc3cf046d028e0018a86811305fc14b407d80fa1b6c36e8445088d01f609f844708961124383406f811e2aec044406381460bda02dc3f700f9012e0e68a7702ba0b0421b8357155900ce4a1802b092a018c0378225006600ac13b804b016e016c49180f1031e1f6202dc2b50fb62494498810d1151012e26e8a7702ba012c0334033844a018c01584f9006601bc031822509f209dc0ac84dd005606a403380b3016e016c3ec88a7031e248a02dc2b50fb6067c49280a5029205043168a8d1516016c2c68a4080df018c03782248097012c1604067839a05745da806681eb03d4135410d8292080c0868b5082470aa4117406f856a09dc266806e81eb0c2c2ce83bd09d5018e11e893b043e00ac04b831f03e60d940c9893700c6248c0a287d880fb00f4490406f86021ec415a87d6805700ac4a1406981ea129c2c88490805724bc11d806904ee0ad40ac806f00fa02dc059802b0fb2051c0a98ae9114504363d18247048901be034823b021a134c4914069926e08ec09181e5015e1f640a38069114e01bc0cc831705f20cec1d48250833306ec0cc406f91c601bc492406986be0be418b806903322bec19441e5847602bc11d824b0fb20afc0f283ad11c1079612781e51141092e1af82f9062e092c3ec424f91c61f6c1fa88a8849706640da83a502f509162cc8b388247048c4a141a3868a0e32091c92f0476048c01589228247068c49b410d8faa04343ed405d8246017211ec4f51271068e0d1823b87ee24ea11ac2bf1789087e4a3848d1275068e10f89470346127a0cac19502f5089e0e68ae4830b0c0c271405388ce0c140c280528253052c0944225844a24da0ddc1bb11c108964918223802e047a10fc489128906ce15081d90366126a103c2670499080e15f8334833724b400589ac806f0d1411382bb0292146419c859903361e8c2e185f50062113c28982db006d034e069889a840303dc07041ff800a2a1a0f7c9cd091227220f4c00b037107960dd847a837f0d7c1a341b7836e265a0dcca1b091228620dbc489132506be40784891015067e4238003115106560bb8ac9032208ac0ea418f814a0d2428c416b85f20a7417a401d82d600720c0c17708be05e2078c8b9000e03c20b6c4d9097d007600e892682d7001c002885082d30f7c11b41638aa215841f84145951e29ca0a0c2bb0765012e1ab804a823f251424489468213279c24489e281e3229424488a881db25e4244897c81cf26d424489b281a7122444f40cf91a6122446840cd906e122441940c5828e2e42060c48912e102ee4b8848912dd02b6593836103a20714125409b860608f2046c20d09ed021e11a8168810b0f6c1d04083838a063a03dc40f068d01d616f843c80d70e04042400b8196002a033c19103de0962026ca7706860844573404b839a057453b804d155a021a020c3b7013a0d3c046403d801624ea015c2b50656163c3d484c4803710ec3f3400b815a000c00b802b03e629340e8807d0016034c1c887b88017005c01581f30bb629340c9817d00fa07440568003000e002c07980eb0aa215242c7854115c2047401e80cf0036019c02580d3111e2104020887880cf01f400b80c500972d6415785e700422d8c199809d0625006e526819301d615443d4801b06d6171c54b8b628037176c52681a5003621a201ec07d03a2293418f8003007a) (ReplayFast.packedGroup 6 0x11bc2168b66807300dc004805d006e024c00a8037001200341ee802107fe2c7c00881cb09ca08340bc817b097a2ac4108803906ce0ee41cd825b068211ba01ccab103f20d6c164827108de10b412b4037802a00dc04b8039064e00f401cc00d008e0d440238039007e011c0208050807f122c1e08a368073003400a803f001200e402083271302266442f899d12ee03740028aea807f0104023800d06a200fc028c0050991011e0208009001a011c4498005150e12ec40c40478012275a020c03700ea005201bc015092a00da01ec009133d00e600d8b1f007a00e402b403d87c20f6407c845508fe041c1fd4037801201440048041006e00f402a8015079e2c7c023800d00d60162023ca4d03a22cac023403d801a0154031803d00d7122c1a8891b04de28ca031c03700aa01661ef84c880ab00dc1ef8009001a275c449800500aa13f40a8405594420014527403d802a2c7c52685db03a2060c01e819680a30c9c4cf4041817e282a01bc03703e900e60e5803c806f00e405f8015030e060c04d81cb007a010401c80150942122c48d8a37006e01fa01ec4050079010600a8183030e026c1168039149a084c037833b017e12a4215838d00fd00e6004899f008200245058009001a224c0048051000a00e2028ca2513e601544eb40418306061c00a84050136072c01e403f950e12ec03f403987da289201ac2910f5209fc505402d891a13fc52185030aba035c1b74023959a2f02010c1831731006e1ec818301fa038a00ac009011100461ee80108027061c5e4401180ae04b410040098012004c00883df004a0f240fa8303030e060c04d8aa90392023c1ab8271093201da009c217039a05c40d68a7708b602041088056802300340048015015a074459e8361164e0ffc0ef81e103c50026006801307be07d40c3806300221194004854e8023004c1ef81f50306061c01283030022026c041801501ea00660e582ee802b00540734013801a0064009806d012a04ac08b81e70306071c0a5808702ad004e00c80af002a0034009897b02ba00540068865000a093413389a68033003400c849501bd00660598015001a006401d80a901de03fc07b80fb030e015c06f841303960f8c272897b10ca0144002850880330054006898b12f62194002899500ca006412e824c803311e400d4015801a005400f801906be077408581f5054602740c1802103f604d200cc015003e02bc006801902f605e40c98187019a050c25d80450a3a034c067811d043a108401a8005005a029447e4019802a02bc00f800d022206d419d810901a6033c0668115000a0e3a009c01f07b2109407f8461030604cc038811106a611c41e2832d0026006401183d3050a0a2a011c3d108660fea00fc3df023e009200ac00d01d2008c020810b06760d8400a803b015204ec07780f701f600240c38057003e07241488102802b008c00680e90082042c1ab8471065a119c00a8337078a0d8419d82b1007211640e1806b00fa060c05b4039845a0724559817b042a084423780cd0976034c0dc84a7150e00140484015884a03fc2308183002604d400a81fa804703a40068039007602a409d80ef01fe03dc07d818700ae018c06f83ff0826072c10683e302f60d542728193042211c425e833708de0d040118035007e20040a18aef0aa21474016805910fe00142144059854e23c201fc0b300a2154428e803f028601a40168059120e029426f403f8fee07fc3df4039801a049c01c8801097607fc43f4039801a03a404f8b1f00c600e404c80270306026c02b807d01b600fc59282b100e20b940094099807201a44838143001a027c58f806301d2072c163817b02f2064c10a8aef02222c8c2a8834d06aa101428e8471008a0f1408e82b10046038401a80ef005a0904277403981d2003404f8b1f00c6041401c8459018e0c5c17a82f90142077c1a684b901320cdc158807d0472060c0a78457027220ba063c039020a0034074809f024e2c7c031811106760d341aa84b9013211c41e28337056201f411c814f08ae058a03ec13500ae00fc0114039820a0034074809f026e049c11681cb058e05ec0bc8039042a04445918355080a11c40ac8481065a20bc063813d00f9058e4178a63078200143db4137838a2c7c1ec80ff08c2067408981cb02f62c541e8811106aa11c41e2832d0899049e0748136813f03a40068127013e05fc0b184ba824f1fdc093846882c707fc069413d84ce201209bc7f71382049e03489ca82270f640fa8183092d018e5e5806282230bdc0f082e6821707f417c40df82d6037c1df82f681bf078406f410382f6064c07585510f5209fc0dc40e987be00941e481f50606061c0c180e90136072c0bd821501ea08341e8816c81eb0f241aa80c904e21262074c09f00a5037e59f82e6813f033403481b88137015c09a820080a72814027c489141100a6042809b17050036597818b02ee082400682e100a60b32006cb2f031605dc1048029009e075404f8137001a037a05bc0270199024615b82bb1379020609380e102ce044a036c3eb025608141e780df170205dc0d384d680a704ac0c6404f831605dc0bc8209047e12ac55c84d6805300a4057804e805302dc014818b1316009c400404f801e062c2588b2f0396135c0c68ab901f601b40278387002a0c4419980128053))) (q (q (ReplayFast.packedGroup 6 0x1ea023c25300c22572021c48900a600043f6807100860afc1bb4045929e002c02240318062011c025c001134d011e018802d12c900c60188047001225ba023c033017225ba018c031009600cc02680b9008e2572026c267078e02e43ee404b8062002413387dd078e01bc023c0af018100c60068001008e032c004804b12ce253402a8267073e0afc03c81470b1a2a2c2ae85c500620e7411a815f03ae0b6c0558124809700345164047801a011c51680330172012605780ba808f00cc0068001008e268c05c894c808f00b40198007001a25744b38961056a12b2022c4891361010e004800d0002066a006c00d008600b405d4043801a009e00080e6802b00040a48044801b005412184a100020034022802712b500360068014807f08a411581910301005600a80470012215c1ff80151686002401f843107c60014035895a807f00540048958807b00044a84021818a1f7200ac015001600844ac40158042000400a402180b6002c010800b000e00ec54d83e112b613444b6403b80ca256a014c001005202ea017c001005300b4073401d805a22ac0a688ac802b247c0168926801f00740168328800301dc00080390016033a000c00f000201dc0148038801f00ec007802f000201dc01d827700fa0052017c055007a00ec13b80770072002c004804b03e601f4017403d8076003e01e8072800300fc2448077001e00f401c803b04ee0024000850d01e60154033801303e627e41748482807f00fc01e80770072002c01d8043147213445034043807e00f403b8039001600ec02784d1147500fe01e80770072002c13d8505146100f603b80390016000c01e800f01a500f601c8007005201da01cc03900ed00ee03b800900b600ec03b803f000e103c00b804d007900fe01d840f00ee005c084804d001e034c001803d80aa033c02f8114807701dc004893703d201da017c00700ee143427f859f0b0e1e8c017840901a200ec0de81b9002600fa00ac00900b6014c17589c313de0054440403b941e004c01e402f814a143401780130282280a017c9ef065e285a00ac05504ee000c065801503e600bc0218049005a00ea021c00b000601242868227008500be0058a28802b002c00180c30b2201540168015134201745a588c7005e27d200ac003005a005402285b9160e0dea02ec0770016030c2c3805d00fe29644fa407f801628d202ec003018601dc005807f1446058402e407f8b0e167c52c80d510350056001807700160054061804300e7012402a40438b0e167c01fcb33140100560398003008601dc005841108062d2c572813f0416021c0688157007e110c00a8373028901f62448a0480f713444ae4077892a02ea03ac40110ad0036042800c80e3014c13e406f80122572036c009001600ca035c1bd00cb081c4b2400d80a600344ae4019801a01a43ee82b700ca000c00c805a80d31f740308856801b043c42b87dd056e00345ac805b04ca000c2c54063833a02ea010c0af12b9006604183df004a0c0c58f802101ea006404d4057810a015a02ec49d0709015602a80cc80b3001421d405786ba2e0c5ca834b05320c0c14380d880ab1f74029c0090016016a023c3dd0949011601d894a807f02d402d803f007a0344003807b138500fe01f823307aa0114080808b036206ac0ba8046807f00fc08c811b025e052a022c11b05a2083c02240178012005a028c18505e9011e21c838907f9011605884e705a101060fb8b13157d00fe0e081c7025100f60048933001627ea01dc0091252002c4c64037891625ba016c02d006e002c0294037805a002449a402d806e00b401d803d0976002400b80cc807b001c543403b8012088c016c037007200b4003800b09fa06ba016c0370072001c016800b00d20332016c00b09fa00b427840398012016a01bc027001200a402d4027806e00ec01c800900b612ec013805d001e00fa013c00900b6009c0be800f16ea00f201fc00b01462264246888e807b002c09083ab08ee03cc00184e9111900e6004805b0072101c0d94039804e003c0058105001206fc0ca8193034a01140c8811d03e229ea01bc039006e002402d800b03dd00de004805b0fee00dc0058468806f01a401b4039807200f4007800900b6002c25d803f0146220201fc489014621f201ec00900b6002c0bf40398072002402d800b007a04c425d80a3001e0fcc44a403d8012016c005848d007a12ec051800f055500f6244848d102d00e601c8a87097600ee004805b0016033201cc00f0012016c0058003007212243e08069111500e644480690f7900de0058472806b002c04440298016042200ac0f11061004e15b85910b3e12cc2dc401187be00a2006c03b02760abc2e78b58801300dc26d80370862004c00a803707ba00840548187002200e40e5803b01ee03bc1ff808d06761bac004800d006a13245a4848b000a212c43e87bd1112068c421403581d615443d48035169200144494035938a0f0c1404013806e0f74010801507fe004c5268011032608b4106833b006a00f401d813b01de05542428767052203ac2a887a904fe02fa01ac015006e0ffc1ee802100260044106833b045a29340c98009007a00ec09d80ef02aa03ac2428551006a1d9a01ec015006e0ffc1ee802100260044106835b03a2293410a84bd042200ec09d81550592) (ReplayFast.packedGroup 4 0x2c0bd81cb1592044c00840018052002c0bd81cb159200440008113001d001600a802900da004c4ae80011292214c002802a802f05344ab40138092005c017400b803600940008013005a0054019800b032603b44d7800708460152009c049002a006c0198001006200b400581b7002a006c0198031001600b4012800101da005400d8033006200b40008193001a001c009843b1351004e0098054806300944ac895d002a006c019800700e500ae0068001129a10ec4a44013883e004a012c015003600cc000801107ae08dc01f8025005a002c073402580220f5c05d800d0106048c02880bd01920fa4053819707a208e42da8b20803700441ec8009004a07d40c38173003602f4006808302b6048c10a80bb019212fa012c009004625744ac800d001200444b5805900e9008e0048048802b009400a40118022008c012c02d12b5008e000898b0023012c0228031008e010c01587dd028e0afc4ac80bb0002054c00683df002200940ac8307008207d43728023091e1b8a026c00d12d5012e018802b0086011401987dd028e02ec05787dd001a2574009850f075e25542518068808f25bc022c02d0055010e015802d12d900ae00080430056002401e40438062012c02180011365010e0008045008625243ee80bb0002011c4298003015e)) (q (ReplayFast.packedGroup 3 0xe02d8009000601244ae40038016001402d80090fba00344b7800f12b225ac0018856801f016c004895a8017016c004800b12ba02ec00c895a8017007c02d400580b605a4004802312ba00143ee8b2f031605dc072895912b60a244b2400580120132001c0d514b62c5a000c013002a00a4036895d000a004400083d7046e002c0bd81cb1592215c08984d1000600ca002c015005201b44b6400180260054014806d12ba002c0bb800d0002062c019803d000a005c4b34005801a004c00a802900da257400581770002062c0198a4d03e6008400e4001802a00a4036800d00160014000800f006604344b5400f8052) (q (ReplayFast.packedGroup 1 0xc0008053004d000e0168001809a0124001895d007a00040a689588003000400283d700c5001605d800512b2256c00c805712b9001600180070075) (ReplayFast.packedGroup 0 0x1802d000a000403b8035007100161938001133d000e01b895f0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17470 : (runProg 6 (evenMask 217) (s17470,get4 s17470 0) p17470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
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
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h59 h67 h68 h70 h73 h89 h122 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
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
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s17470 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R Z7143 u59 59) u71 71) u99 99) u123 123),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1578 32),(R Z7790 u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2713 113),Z4754⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7264 u99 99),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z2888,Z5183⟩,⟨⟨(R u68 Z1035 68),(R Z7454 u99 99),(R u68 Z1035 68),(R u68 Z1035 68)⟩,Z2156,Z3320,Z5746⟩,⟨⟨Z1327,(R Z7653 u99 99),Z1327,Z1327⟩,(R u112 Z2378 112),Z3633,Z6474⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),(R (R (R Z7161 u59 59) u71 71) u123 123),(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨(R u32 Z1632 32),(R (R Z7825 u59 59) u123 123),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R (R Z2759 u50 50) u53 53),Z4903⟩,⟨⟨(R u70 Z715 70),(R Z7293 u75 75),(R u70 Z715 70),(R u70 Z715 70)⟩,(R u70 Z1957 70),Z3105,Z5247⟩,⟨⟨Z1102,(R Z7494 u83 83),Z1102,Z1102⟩,(R (R (R Z2240 u75 75) u99 99) u123 123),Z3395,(R Z6154 u71 71)⟩,⟨⟨(R u32 Z1431 32),Z7672,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2432 112),Z3675,(R (R Z6646 u59 59) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u68 Z392 68) 70),(R Z7183 u75 75),(R u70 (R u68 Z392 68) 70),(R u70 (R u68 Z392 68) 70)⟩,(R u96 Z1658 96),Z2786,Z5062⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7377 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1997,(R Z3156 u121 121),Z5290⟩,⟨⟨Z1151,(R Z7561 u122 122),Z1151,Z1151⟩,Z2311,Z3488,(R Z6267 u75 75)⟩,⟨⟨(R u89 Z1497 89),(R (R (R Z7739 u59 59) u99 99) u123 123),(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u112 Z2478 112),Z3818,(R Z7052 u71 71)⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z7232,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2828,Z5107⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z7409 u59 59) u123 123),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R u112 Z2064 112),(R Z3234 u59 59),Z5561⟩,⟨⟨(R u32 Z1218 32),(R Z7618 u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2340,Z3524,(R (R Z6394 u59 59) u123 123)⟩,⟨⟨(R u32 Z1533 32),(R Z7763 u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2602 113),Z3866,(R Z7110 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),(R Z7148 u71 71),(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,⟨(R u96 Z1599 96),(R (R (R Z7796 u59 59) u99 99) u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2720 113),Z4770⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z7269 u122 122),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R (R Z1919 u69 69) u97 97),(R u57 (R u49 Z2898 49) 57),Z5197⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z7468,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z2169,Z3325,(R Z5883 u71 71)⟩,⟨⟨(R u89 Z1339 89),(R (R Z7657 u99 99) u122 122),(R u89 Z1339 89),(R u89 Z1339 89)⟩,(R u112 Z2388 112),Z3642,(R Z6534 u99 99)⟩⟩,⟨⟨⟨Z310,(R (R (R Z7165 u59 59) u71 71) u123 123),Z310,Z310⟩,⟨(R u96 Z1643 96),(R (R Z7832 u59 59) u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2769,Z4923⟩,⟨⟨Z737,(R Z7319 u75 75),Z737,Z737⟩,(R u70 Z1963 70),(R u57 Z3112 57),Z5260⟩,⟨⟨Z1125,(R Z7503 u99 99),Z1125,Z1125⟩,(R u48 Z2261 48),Z3428,(R Z6170 u75 75)⟩,⟨⟨(R u96 Z1445 96),Z7678,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2456 48),Z3719,(R (R Z6684 u59 59) u123 123)⟩⟩,⟨⟨⟨Z472,(R Z7193 u99 99),Z472,Z472⟩,(R (R Z1733 u33 33) u50 50),Z2797,Z5066⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7385 u75 75) u122 122),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R Z2025 u71 71) u99 99),Z3181,Z5306⟩,⟨⟨Z1167,(R Z7568 u83 83),Z1167,Z1167⟩,Z2315,Z3498,(R Z6298 u83 83)⟩,⟨⟨(R u89 Z1504 89),(R Z7745 u122 122),(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u112 Z2485 112),Z3824,(R Z7068 u71 71)⟩⟩,⟨⟨⟨(R Z590 u4 4),Z7249,(R Z590 u4 4),(R Z590 u4 4)⟩,(R Z1844 u4 4),Z2834,Z5133⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7424,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u112 Z2074 112),Z3261,Z5581⟩,⟨⟨(R u96 Z1235 96),(R (R Z7624 u83 83) u122 122),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2345,Z3533,(R Z6402 u83 83)⟩,⟨⟨(R u96 Z1547 96),(R Z7769 u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2646,Z3876,(R Z7114 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),(R Z7152 u71 71),(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1603 96),(R (R Z7810 u59 59) u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2734,Z4782⟩,⟨⟨Z671,(R Z7275 u122 122),Z671,Z671⟩,Z1924,Z2958,Z5224⟩,⟨⟨Z1077,(R Z7476 u122 122),Z1077,Z1077⟩,(R Z2183 u122 122),Z3331,(R Z6110 u71 71)⟩,⟨⟨(R Z1359 u122 122),Z7663,(R Z1359 u122 122),(R Z1359 u122 122)⟩,(R u48 Z2405 48),Z3651,(R Z6570 u99 99)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z7169 u71 71),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1647 96),(R (R Z7842 u59 59) u123 123),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2776,Z4932⟩,⟨⟨Z749,(R Z7336 u75 75),Z749,Z749⟩,Z1971,Z3121,Z5265⟩,⟨⟨(R u70 Z1131 70),Z7530,(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u112 Z2275 112),Z3439,Z6186⟩,⟨⟨(R u96 Z1452 96),Z7684,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2466 48),Z3760,(R (R (R Z6704 u59 59) u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z7203,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z1749,(R (R Z2813 u51 51) u53 53),Z5071⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R (R (R Z7395 u59 59) u75 75) u122 122) u123 123),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R (R Z2029 u71 71) u99 99),(R Z3205 u122 122),Z5332⟩,⟨⟨(R Z1196 u83 83),(R (R (R Z7576 u59 59) u83 83) u123 123),(R Z1196 u83 83),(R Z1196 u83 83)⟩,Z2329,Z3505,Z6330⟩,⟨⟨(R u89 Z1511 89),Z7749,(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u113 Z2511 113),Z3830,(R (R Z7079 u71 71) u122 122)⟩⟩,⟨⟨⟨(R Z614 u75 75),(R Z7254 u122 122),(R Z614 u75 75),(R Z614 u75 75)⟩,(R u68 Z1859 68),Z2838,Z5141⟩,⟨⟨Z991,(R Z7444 u99 99),Z991,Z991⟩,(R u57 Z2095 57),(R u48 (R u32 Z3283 32) 48),Z5681⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7632 u59 59) u83 83) u123 123),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2352 48),Z3613,(R Z6422 u83 83)⟩,⟨⟨(R u96 Z1557 96),(R Z7777 u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2671,Z3880,(R Z7132 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z289 70),(R (R (R Z7156 u59 59) u71 71) u123 123),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1624,(R (R (R Z7815 u59 59) u122 122) u123 123),Z1624,Z1624⟩,Z2754,Z4857⟩,⟨⟨(R Z697 u6 6),Z7286,(R Z697 u6 6),(R Z697 u6 6)⟩,Z1951,Z3078,Z5231⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R (R Z7484 u59 59) u123 123),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,Z2191,Z3384,(R Z6130 u71 71)⟩,⟨⟨(R u32 Z1419 32),Z7667,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2428 112),Z3663,Z6614⟩⟩,⟨⟨⟨(R Z377 u6 6),(R Z7176 u75 75),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u96 Z1652 96),(R Z7850 u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2782,Z5057⟩,⟨⟨Z777,(R (R (R Z7360 u59 59) u75 75) u123 123),Z777,Z777⟩,Z1992,Z3151,Z5280⟩,⟨⟨Z1139,Z7548,Z1139,Z1139⟩,(R u112 Z2285 112),Z3454,Z6206⟩,⟨⟨Z1482,(R Z7734 u99 99),Z1482,Z1482⟩,(R u112 Z2473 112),Z3764,(R Z7046 u71 71)⟩⟩,⟨⟨⟨Z519,Z7228,Z519,Z519⟩,(R (R Z1762 u66 66) u97 97),Z2821,Z5091⟩,⟨⟨Z922,(R Z7402 u99 99),Z922,Z922⟩,(R u48 Z2048 48),(R Z3210 u122 122),Z5543⟩,⟨⟨(R (R Z1200 u71 71) u83 83),(R (R (R Z7595 u59 59) u83 83) u123 123),(R (R Z1200 u71 71) u83 83),(R (R Z1200 u71 71) u83 83)⟩,Z2335,Z3517,(R (R Z6342 u59 59) u123 123)⟩,⟨⟨(R u32 Z1522 32),Z7753,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2552 113),Z3859,(R (R (R Z7093 u59 59) u71 71) u123 123)⟩⟩,⟨⟨⟨Z628,(R Z7260 u99 99),Z628,Z628⟩,Z1873,Z2865,Z5146⟩,⟨⟨Z1028,Z7449,Z1028,Z1028⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),(R u112 (R u96 Z3309 96) 112),Z5733⟩,⟨⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z7649 u122 122),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R u48 Z2364 48),Z3618,Z6454⟩,⟨⟨(R u32 Z1573 32),(R (R Z7784 u99 99) u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2676,Z3886,(R (R Z7139 u71 71) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z43 1),(R (R Z7144 u71 71) u99 99),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1580 32),(R Z7793 u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u113 Z2714 113),Z4757⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7266,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1899,Z2890,Z5184⟩,⟨⟨(R Z1037 u83 83),(R (R (R Z7459 u59 59) u99 99) u123 123),(R Z1037 u83 83),(R Z1037 u83 83)⟩,Z2164,Z3321,Z5764⟩,⟨⟨(R u89 Z1335 89),(R Z7654 u99 99),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u112 Z2385 112),Z3635,Z6478⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),(R Z7162 u71 71),(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u32 Z1633 32),Z7826,(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2763,Z4904⟩,⟨⟨Z720,(R (R Z7307 u75 75) u83 83),Z720,Z720⟩,(R u70 Z1959 70),(R u57 Z3106 57),Z5253⟩,⟨⟨(R Z1119 u6 6),(R (R (R Z7499 u59 59) u83 83) u123 123),(R Z1119 u6 6),(R Z1119 u6 6)⟩,(R u48 Z2247 48),Z3397,(R (R (R Z6162 u59 59) u71 71) u123 123)⟩,⟨⟨(R u32 Z1432 32),Z7673,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2433 112),Z3677,(R (R Z6648 u59 59) u123 123)⟩⟩,⟨⟨⟨Z459,(R (R Z7185 u75 75) u122 122),Z459,Z459⟩,Z1712,Z2787,Z5063⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7378 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2006,(R Z3157 u121 121),Z5303⟩,⟨⟨Z1160,(R (R Z7562 u59 59) u123 123),Z1160,Z1160⟩,Z2312,Z3489,(R (R (R Z6286 u59 59) u75 75) u123 123)⟩,⟨⟨(R u89 Z1498 89),(R Z7740 u99 99),(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u112 Z2480 112),Z3820,(R (R Z7061 u71 71) u75 75)⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z7234,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2830,Z5110⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z7410,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,(R u112 Z2065 112),Z3235,Z5563⟩,⟨⟨(R u32 Z1221 32),(R (R Z7620 u83 83) u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2341,Z3525,(R (R Z6396 u59 59) u123 123)⟩,⟨⟨(R u32 Z1534 32),(R (R (R Z7766 u59 59) u122 122) u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R (R Z2626 u83 83) u99 99) u123 123),Z3868,(R Z7111 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),(R (R Z7149 u71 71) u122 122),(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,⟨(R u96 Z1600 96),(R (R Z7801 u59 59) u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2724 113),Z4773⟩,⟨⟨(R Z667 u73 73),Z7271,(R Z667 u73 73),(R Z667 u73 73)⟩,(R (R Z1920 u69 69) u97 97),(R u57 (R u49 Z2901 49) 57),Z5203⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z7469,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2171,Z3326,(R Z5903 u83 83)⟩,⟨⟨(R u89 Z1341 89),(R (R (R Z7658 u59 59) u99 99) u123 123),(R u89 Z1341 89),(R u89 Z1341 89)⟩,(R u112 Z2389 112),Z3644,Z6538⟩⟩,⟨⟨⟨Z320,(R Z7166 u71 71),Z320,Z320⟩,⟨(R u96 Z1644 96),(R Z7834 u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2773,Z4926⟩,⟨⟨Z738,(R (R Z7322 u75 75) u83 83),Z738,Z738⟩,(R u70 Z1966 70),Z3115,Z5261⟩,⟨⟨(R u70 Z1127 70),Z7505,(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R u112 Z2269 112),Z3433,Z6174⟩,⟨⟨(R u96 Z1446 96),(R Z7679 u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2458 48),Z3756,Z6686⟩⟩,⟨⟨⟨Z498,(R Z7199 u122 122),Z498,Z498⟩,(R (R Z1735 u33 33) u50 50),Z2807,Z5068⟩,⟨⟨Z883,(R Z7387 u75 75),Z883,Z883⟩,(R (R Z2026 u71 71) u99 99),Z3182,Z5308⟩,⟨⟨Z1178,(R (R Z7569 u83 83) u99 99),Z1178,Z1178⟩,Z2326,Z3500,Z6302⟩,⟨⟨(R u89 Z1505 89),(R (R Z7746 u59 59) u123 123),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2487 112),Z3825,(R Z7072 u71 71)⟩⟩,⟨⟨⟨(R Z591 u4 4),Z7250,(R Z591 u4 4),(R Z591 u4 4)⟩,Z1856,Z2835,Z5138⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z7427,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2083,(R Z3262 u123 123),Z5582⟩,⟨⟨(R u96 Z1236 96),(R (R (R Z7625 u59 59) u83 83) u123 123),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2349 48),Z3534,(R Z6404 u83 83)⟩,⟨⟨(R u96 Z1548 96),(R Z7771 u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R (R Z2651 u50 50) u51 51),Z3877,(R (R Z7115 u71 71) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z193 u66 66) 68),(R Z7153 u71 71),(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1604 96),(R Z7812 u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2748,Z4818⟩,⟨⟨Z677,(R (R Z7276 u59 59) u123 123),Z677,Z677⟩,Z1930,Z2959,Z5227⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R Z7477 u59 59) u123 123),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,(R Z2185 u122 122),Z3335,(R Z6114 u71 71)⟩,⟨⟨Z1360,(R Z7664 u122 122),Z1360,Z1360⟩,(R u48 Z2409 48),Z3652,(R Z6586 u99 99)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R (R Z7170 u59 59) u71 71) u122 122) u123 123),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1648 96),(R (R (R Z7846 u59 59) u122 122) u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2777,Z4971⟩,⟨⟨(R (R Z771 u71 71) u75 75),(R (R Z7340 u75 75) u122 122),(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,Z1977,(R u57 Z3124 57),Z5266⟩,⟨⟨(R u70 Z1133 70),(R Z7533 u99 99),(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R u112 Z2279 112),Z3446,Z6188⟩,⟨⟨(R u96 Z1457 96),(R (R (R Z7685 u59 59) u122 122) u123 123),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2468 48),Z3761,(R (R Z6712 u59 59) u123 123)⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),(R Z7215 u83 83),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1755,Z2817,Z5072⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R (R Z7397 u59 59) u75 75) u123 123),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R u48 Z2039 48),(R Z3206 u122 122),Z5368⟩,⟨⟨(R (R Z1197 u71 71) u83 83),(R Z7590 u83 83),(R (R Z1197 u71 71) u83 83),(R (R Z1197 u71 71) u83 83)⟩,Z2332,Z3506,Z6334⟩,⟨⟨Z1512,Z7750,Z1512,Z1512⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3831,(R (R (R Z7080 u59 59) u71 71) u123 123)⟩⟩,⟨⟨⟨Z618,(R (R Z7255 u59 59) u123 123),Z618,Z618⟩,(R u68 Z1860 68),Z2839,Z5143⟩,⟨⟨Z993,Z7446,Z993,Z993⟩,(R (R Z2105 u9 9) u33 33),(R u48 (R u32 Z3284 32) 48),Z5712⟩,⟨⟨(R u89 Z1281 89),(R Z7643 u99 99),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u48 Z2361 48),Z3614,(R Z6434 u83 83)⟩,⟨⟨(R u96 Z1558 96),(R (R (R Z7780 u59 59) u99 99) u123 123),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2672,Z3881,(R Z7133 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),(R Z7157 u71 71),(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨(R u32 Z1627 32),(R (R Z7817 u59 59) u123 123),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R (R Z2755 u50 50) u53 53),Z4858⟩,⟨⟨(R u70 Z702 70),(R (R (R Z7290 u59 59) u122 122) u123 123),(R u70 Z702 70),(R u70 Z702 70)⟩,(R u70 Z1954 70),(R (R Z3101 u122 122) u123 123),Z5233⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R (R Z7486 u59 59) u122 122) u123 123),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,Z2204,Z3385,(R (R Z6134 u71 71) u99 99)⟩,⟨⟨(R u32 Z1424 32),Z7669,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2429 112),Z3665,(R (R Z6622 u59 59) u123 123)⟩⟩,⟨⟨⟨(R Z378 u4 4),(R (R Z7179 u75 75) u99 99),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1653 96),(R (R Z7851 u59 59) u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2783,Z5058⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R (R Z7368 u59 59) u75 75) u99 99) u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1993,(R Z3152 u121 121),Z5286⟩,⟨⟨(R u70 Z1140 70),(R (R Z7550 u59 59) u123 123),(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2295,Z3455,Z6230⟩,⟨⟨Z1486,(R Z7735 u99 99),Z1486,Z1486⟩,(R u112 Z2474 112),Z3794,(R Z7049 u71 71)⟩⟩,⟨⟨⟨Z522,(R Z7229 u99 99),Z522,Z522⟩,(R (R Z1763 u66 66) u97 97),Z2822,Z5097⟩,⟨⟨Z924,Z7404,Z924,Z924⟩,(R u48 Z2050 48),Z3211,Z5547⟩,⟨⟨(R u32 Z1206 32),(R (R (R (R Z7603 u59 59) u83 83) u99 99) u123 123),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2337,Z3519,(R (R Z6343 u59 59) u123 123)⟩,⟨⟨(R u32 Z1523 32),(R Z7756 u122 122),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2554 113),Z3861,(R Z7094 u71 71)⟩⟩,⟨⟨⟨Z634,(R Z7261 u99 99),Z634,Z634⟩,(R (R Z1893 u5 5) u33 33),Z2866,Z5147⟩,⟨⟨(R u68 Z1029 68),(R Z7450 u122 122),(R u68 Z1029 68),(R u68 Z1029 68)⟩,Z2136,(R u112 (R u96 Z3310 96) 112),Z5743⟩,⟨⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R Z7650 u59 59) u123 123),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2375 112),Z3619,(R Z6458 u99 99)⟩,⟨⟨(R u32 Z1574 32),(R Z7786 u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2677,Z4743,(R (R Z7140 u71 71) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z44 1),(R Z7146 u71 71),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1581 32),(R (R (R (R Z7794 u59 59) u99 99) u122 122) u123 123),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u113 Z2718 113),Z4760⟩,⟨⟨Z654,Z7267,Z654,Z654⟩,Z1905,Z2891,Z5185⟩,⟨⟨Z1042,(R Z7460 u99 99),Z1042,Z1042⟩,Z2166,Z3322,Z5767⟩,⟨⟨(R u89 Z1336 89),(R Z7655 u99 99),(R u89 Z1336 89),(R u89 Z1336 89)⟩,(R u112 Z2386 112),Z3639,(R (R Z6488 u59 59) u123 123)⟩⟩,⟨⟨⟨Z308,(R Z7163 u71 71),Z308,Z308⟩,⟨(R u32 Z1636 32),(R (R Z7828 u59 59) u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2764,Z4910⟩,⟨⟨Z735,(R (R Z7317 u75 75) u122 122),Z735,Z735⟩,(R u70 Z1960 70),Z3108,Z5258⟩,⟨⟨(R Z1121 u6 6),(R Z7500 u83 83),(R Z1121 u6 6),(R Z1121 u6 6)⟩,(R u48 Z2255 48),Z3399,(R (R (R Z6164 u59 59) u71 71) u123 123)⟩,⟨⟨(R u96 Z1440 96),(R Z7675 u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2434 112),Z3703,(R (R Z6668 u59 59) u123 123)⟩⟩,⟨⟨⟨Z470,(R (R (R Z7186 u59 59) u75 75) u123 123),Z470,Z470⟩,Z1723,Z2795,Z5064⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7379 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2017,Z3158,Z5304⟩,⟨⟨Z1161,(R (R (R Z7564 u59 59) u122 122) u123 123),Z1161,Z1161⟩,Z2313,Z3495,(R Z6290 u75 75)⟩,⟨⟨(R u89 Z1499 89),Z7741,(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2481 112),Z3821,(R (R (R (R Z7066 u59 59) u71 71) u75 75) u123 123)⟩⟩,⟨⟨⟨Z565,(R (R Z7236 u59 59) u123 123),Z565,Z565⟩,Z1818,Z2831,Z5116⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z7413 u83 83),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R u112 Z2067 112),Z3252,Z5564⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7621 u59 59) u83 83) u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2342,Z3528,Z6398⟩,⟨⟨(R u32 Z1535 32),(R Z7767 u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2628,Z3874,(R Z7112 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z175 67) 68),(R (R (R Z7150 u59 59) u71 71) u123 123),(R u68 (R u67 Z175 67) 68),(R u68 (R u67 Z175 67) 68)⟩,⟨(R u96 Z1601 96),(R (R Z7806 u59 59) u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2725 113),Z4776⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z7272,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R (R Z1922 u69 69) u97 97),(R u57 (R u49 Z2910 49) 57),Z5211⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z7470,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z2177,Z3327,(R Z5943 u122 122)⟩,⟨⟨Z1347,(R Z7659 u99 99),Z1347,Z1347⟩,(R u48 Z2403 48),Z3645,(R (R Z6562 u59 59) u123 123)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R Z7167 u71 71) u122 122),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1645 96),(R (R Z7835 u59 59) u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2774,Z4929⟩,⟨⟨Z739,(R (R Z7327 u75 75) u83 83),Z739,Z739⟩,(R u70 Z1968 70),(R u57 Z3117 57),Z5263⟩,⟨⟨Z1128,Z7507,Z1128,Z1128⟩,(R u112 Z2273 112),Z3434,(R Z6182 u83 83)⟩,⟨⟨(R u96 Z1450 96),Z7681,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2461 48),Z3758,(R (R Z6696 u59 59) u123 123)⟩⟩,⟨⟨⟨Z504,(R (R Z7200 u59 59) u123 123),Z504,Z504⟩,(R (R Z1736 u33 33) u50 50),(R (R Z2808 u51 51) u53 53),Z5069⟩,⟨⟨Z895,(R (R Z7389 u75 75) u122 122),Z895,Z895⟩,(R Z2027 u71 71),Z3184,Z5309⟩,⟨⟨Z1189,(R Z7573 u83 83),Z1189,Z1189⟩,Z2327,Z3501,(R Z6314 u99 99)⟩,⟨⟨(R u89 Z1509 89),Z7747,(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u113 Z2506 113),Z3827,(R (R Z7073 u71 71) u99 99)⟩⟩,⟨⟨⟨(R u68 Z605 68),Z7251,(R u68 Z605 68),(R u68 Z605 68)⟩,(R u68 Z1857 68),Z2836,Z5139⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7431 u122 122),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u57 Z2086 57),(R u48 (R u32 Z3274 32) 48),Z5603⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z7628 u59 59) u83 83) u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2350 48),Z3589,(R (R Z6414 u83 83) u99 99)⟩,⟨⟨(R u96 Z1549 96),(R Z7772 u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2661,Z3878,(R Z7117 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z287 70),(R Z7154 u71 71),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u96 Z1605 96),(R (R Z7813 u59 59) u123 123),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2749,Z4821⟩,⟨⟨Z678,Z7277,Z678,Z678⟩,(R Z1948 u6 6),Z3067,Z5229⟩,⟨⟨(R Z1090 u81 81),(R Z7480 u122 122),(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R Z2188 u122 122),Z3337,(R (R Z6118 u71 71) u83 83)⟩,⟨⟨Z1368,(R (R Z7665 u59 59) u123 123),Z1368,Z1368⟩,(R u48 Z2410 48),Z3654,(R (R (R Z6594 u59 59) u99 99) u123 123)⟩⟩,⟨⟨⟨Z353,(R (R Z7171 u71 71) u122 122),Z353,Z353⟩,⟨(R u96 Z1649 96),(R (R Z7848 u59 59) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2778,Z5007⟩,⟨⟨(R Z774 u71 71),(R (R Z7353 u75 75) u99 99),(R Z774 u71 71),(R Z774 u71 71)⟩,Z1989,Z3133,Z5267⟩,⟨⟨Z1134,(R (R (R Z7537 u59 59) u99 99) u123 123),Z1134,Z1134⟩,(R u112 Z2280 112),Z3447,(R Z6198 u99 99)⟩,⟨⟨Z1466,(R (R Z7687 u59 59) u123 123),Z1466,Z1466⟩,(R u48 Z2471 48),Z3762,(R Z7043 u71 71)⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),(R Z7217 u83 83),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R Z1760 u66 66) u97 97),Z2818,Z5077⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z7398 u83 83),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R u48 Z2041 48),(R Z3207 u122 122),Z5459⟩,⟨⟨(R Z1198 u71 71),(R Z7592 u83 83),(R Z1198 u71 71),(R Z1198 u71 71)⟩,Z2333,Z3510,(R Z6338 u122 122)⟩,⟨⟨Z1516,(R Z7751 u122 122),Z1516,Z1516⟩,(R u113 Z2549 113),Z3832,(R (R Z7082 u71 71) u83 83)⟩⟩,⟨⟨⟨Z621,(R Z7257 u99 99),Z621,Z621⟩,(R Z1865 u99 99),Z2841,Z5144⟩,⟨⟨(R Z1015 u4 4),Z7447,(R Z1015 u4 4),(R Z1015 u4 4)⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),(R u112 (R u96 Z3300 96) 112),Z5720⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z7644,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u48 Z2362 48),Z3615,(R (R (R Z6444 u59 59) u83 83) u123 123)⟩,⟨⟨(R u96 Z1559 96),(R Z7781 u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2673,Z3884,(R (R Z7134 u71 71) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),(R Z7159 u71 71),(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨(R u32 Z1628 32),Z7818,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R Z2756 u50 50) u53 53),Z4878⟩,⟨⟨(R u70 Z706 70),(R Z7291 u122 122),(R u70 Z706 70),(R u70 Z706 70)⟩,Z1955,(R Z3103 u123 123),Z5239⟩,⟨⟨Z1095,(R (R Z7488 u59 59) u123 123),Z1095,Z1095⟩,(R Z2212 u59 59),Z3388,(R Z6138 u71 71)⟩,⟨⟨(R u32 Z1425 32),(R Z7670 u122 122),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2430 112),Z3668,(R (R Z6623 u59 59) u123 123)⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),(R Z7180 u75 75),(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u96 Z1655 96),(R (R (R Z7852 u59 59) u122 122) u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2784,Z5059⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7373 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1995,(R Z3153 u121 121),Z5287⟩,⟨⟨Z1143,(R Z7554 u122 122),Z1143,Z1143⟩,Z2304,Z3456,(R Z6246 u75 75)⟩,⟨⟨(R Z1488 u25 25),(R Z7737 u99 99),(R Z1488 u25 25),(R Z1488 u25 25)⟩,(R u112 Z2476 112),Z3810,(R (R Z7050 u71 71) u122 122)⟩⟩,⟨⟨⟨Z531,Z7230,Z531,Z531⟩,Z1770,Z2823,Z5100⟩,⟨⟨Z927,Z7407,Z927,Z927⟩,(R u112 Z2058 112),Z3226,Z5550⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z7610 u59 59) u83 83) u123 123),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2338,Z3521,Z6346⟩,⟨⟨(R u32 Z1531 32),(R Z7760 u122 122),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2555 113),Z3863,(R (R (R (R Z7105 u59 59) u71 71) u83 83) u123 123)⟩⟩,⟨⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z7262 u99 99) u122 122),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z2867,Z5160⟩,⟨⟨Z1030,(R (R Z7451 u59 59) u123 123),Z1030,Z1030⟩,Z2144,Z3317,Z5744⟩,⟨⟨Z1307,Z7651,Z1307,Z1307⟩,(R u112 Z2376 112),Z3620,Z6462⟩,⟨⟨(R u32 Z1575 32),(R Z7787 u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2708 113),Z4745,(R (R Z7141 u71 71) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z45 1),(R Z7147 u71 71),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1582 32),(R (R Z7795 u99 99) u122 122),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2719 113),Z4763⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z7268,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R Z1918 u97 97),Z2892,Z5186⟩,⟨⟨Z1044,(R (R Z7466 u59 59) u123 123),Z1044,Z1044⟩,Z2167,Z3323,Z5785⟩,⟨⟨(R u89 Z1338 89),(R Z7656 u99 99),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2387 112),Z3641,Z6490⟩⟩,⟨⟨⟨Z309,(R (R Z7164 u71 71) u122 122),Z309,Z309⟩,⟨(R u32 Z1642 32),(R (R (R Z7830 u59 59) u122 122) u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2768,Z4916⟩,⟨⟨Z736,(R (R (R Z7318 u59 59) u75 75) u123 123),Z736,Z736⟩,Z1962,Z3109,Z5259⟩,⟨⟨Z1122,Z7502,Z1122,Z1122⟩,(R u48 Z2260 48),Z3427,(R Z6166 u71 71)⟩,⟨⟨(R u96 Z1444 96),(R (R Z7676 u59 59) u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2435 112),Z3706,Z6670⟩⟩,⟨⟨⟨Z471,(R Z7187 u75 75),Z471,Z471⟩,Z1725,Z2796,Z5065⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7382 u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R Z2024 u99 99),Z3163,Z5305⟩,⟨⟨Z1164,(R (R Z7566 u59 59) u123 123),Z1164,Z1164⟩,Z2314,Z3496,Z6294⟩,⟨⟨(R u89 Z1503 89),Z7744,(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u112 Z2483 112),Z3823,(R (R Z7067 u71 71) u75 75)⟩⟩,⟨⟨⟨Z588,(R Z7248 u99 99),Z588,Z588⟩,Z1821,Z2833,Z5127⟩,⟨⟨Z941,(R (R (R Z7421 u59 59) u83 83) u123 123),Z941,Z941⟩,(R u112 Z2073 112),(R Z3260 u123 123),Z5577⟩,⟨⟨(R u96 Z1232 96),(R Z7623 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2343,Z3531,Z6400⟩,⟨⟨(R u96 Z1546 96),(R (R Z7768 u59 59) u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2645,Z3875,(R Z7113 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),(R Z7151 u71 71),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1602 96),Z7807,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2726 113),Z4779⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z7273,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R (R Z1923 u69 69) u97 97),(R u57 Z2947 57),Z5217⟩,⟨⟨Z1070,(R (R Z7472 u59 59) u123 123),Z1070,Z1070⟩,Z2180,Z3328,(R Z6102 u71 71)⟩,⟨⟨Z1350,Z7661,Z1350,Z1350⟩,(R u48 Z2404 48),Z3649,(R (R Z6564 u59 59) u123 123)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R (R Z7168 u59 59) u71 71) u123 123),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1646 96),(R (R (R Z7840 u59 59) u122 122) u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2775,Z4931⟩,⟨⟨Z740,(R Z7335 u75 75),Z740,Z740⟩,(R u70 Z1969 70),(R u57 Z3118 57),Z5264⟩,⟨⟨Z1130,(R (R Z7510 u59 59) u123 123),Z1130,Z1130⟩,(R u112 Z2274 112),Z3437,(R Z6184 u83 83)⟩,⟨⟨(R u96 Z1451 96),(R (R Z7683 u59 59) u123 123),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2462 48),Z3759,Z6698⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),(R Z7202 u83 83),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R (R Z1737 u33 33) u50 50),(R (R Z2810 u51 51) u53 53),Z5070⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7391 u75 75),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R (R Z2028 u71 71) u99 99),Z3193,Z5312⟩,⟨⟨(R (R Z1195 u71 71) u83 83),(R Z7574 u83 83),(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,Z2328,Z3503,Z6318⟩,⟨⟨(R u89 Z1510 89),Z7748,(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u113 Z2507 113),Z3829,(R Z7075 u71 71)⟩⟩,⟨⟨⟨(R u68 Z606 68),Z7252,(R u68 Z606 68),(R u68 Z606 68)⟩,Z1858,Z2837,Z5140⟩,⟨⟨Z989,(R (R Z7432 u59 59) u123 123),Z989,Z989⟩,(R u57 Z2089 57),(R u48 (R u32 Z3280 32) 48),Z5658⟩,⟨⟨(R u96 Z1242 96),(R (R (R (R Z7630 u59 59) u83 83) u122 122) u123 123),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2351 48),Z3594,(R Z6418 u83 83)⟩,⟨⟨(R u96 Z1556 96),(R Z7775 u99 99),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2664,Z3879,(R Z7130 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z288 70),(R (R Z7155 u71 71) u122 122),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u96 Z1607 96),Z7814,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2750,Z4854⟩,⟨⟨(R Z695 u6 6),Z7282,(R Z695 u6 6),(R Z695 u6 6)⟩,(R Z1950 u6 6),(R Z3077 u59 59),Z5230⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R Z7481 u59 59) u123 123),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,Z2189,Z3339,(R Z6122 u71 71)⟩,⟨⟨(R (R (R Z1411 u75 75) u83 83) u123 123),Z7666,(R (R (R Z1411 u75 75) u83 83) u123 123),(R (R (R Z1411 u75 75) u83 83) u123 123)⟩,(R u48 Z2411 48),Z3661,(R (R (R Z6596 u59 59) u99 99) u123 123)⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u6 6),(R (R (R Z7172 u59 59) u71 71) u123 123),(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨(R u96 Z1650 96),(R (R (R Z7849 u59 59) u122 122) u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2780,Z5030⟩,⟨⟨(R (R Z775 u71 71) u75 75),(R Z7355 u75 75),(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,Z1990,Z3147,Z5272⟩,⟨⟨(R u70 Z1138 70),(R (R Z7544 u59 59) u123 123),(R u70 Z1138 70),(R u70 Z1138 70)⟩,(R u112 Z2281 112),Z3452,Z6202⟩,⟨⟨Z1480,(R Z7733 u99 99),Z1480,Z1480⟩,(R u112 Z2472 112),Z3763,(R Z7045 u71 71)⟩⟩,⟨⟨⟨Z518,(R (R (R Z7225 u59 59) u83 83) u123 123),Z518,Z518⟩,(R (R Z1761 u66 66) u97 97),Z2820,Z5083⟩,⟨⟨Z920,Z7399,Z920,Z920⟩,(R u48 Z2045 48),Z3208,Z5537⟩,⟨⟨(R (R Z1199 u71 71) u83 83),(R Z7593 u83 83),(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,Z2334,Z3514,(R (R Z6341 u59 59) u123 123)⟩,⟨⟨(R u32 Z1521 32),(R (R Z7752 u59 59) u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2551 113),Z3854,(R Z7087 u71 71)⟩⟩,⟨⟨⟨Z622,(R Z7259 u99 99),Z622,Z622⟩,Z1871,Z2864,Z5145⟩,⟨⟨(R u68 Z1027 68),Z7448,(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),(R u112 (R u96 Z3306 96) 112),Z5727⟩,⟨⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z7645,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,(R u48 Z2363 48),Z3617,(R Z6446 u83 83)⟩,⟨⟨(R u96 Z1560 96),(R Z7782 u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2674,Z3885,(R (R (R Z7135 u59 59) u71 71) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),(R (R Z7160 u71 71) u122 122),(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨(R u32 Z1629 32),(R (R Z7821 u59 59) u123 123),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R Z2757 u50 50) u53 53),Z4896⟩,⟨⟨(R u70 Z714 70),(R (R Z7292 u59 59) u123 123),(R u70 Z714 70),(R u70 Z714 70)⟩,Z1956,(R Z3104 u122 122),Z5242⟩,⟨⟨Z1100,(R Z7491 u83 83),Z1100,Z1100⟩,(R (R Z2237 u75 75) u99 99),Z3394,(R Z6142 u71 71)⟩,⟨⟨(R u32 Z1430 32),(R (R Z7671 u59 59) u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2431 112),Z3670,(R (R Z6624 u59 59) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u68 Z391 68) 70),(R Z7181 u75 75),(R u70 (R u68 Z391 68) 70),(R u70 (R u68 Z391 68) 70)⟩,(R u96 Z1656 96),Z2785,Z5060⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7375 u59 59) u75 75) u123 123),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1996,(R Z3154 u121 121),Z5288⟩,⟨⟨Z1148,(R Z7558 u122 122),Z1148,Z1148⟩,Z2310,Z3465,(R Z6262 u75 75)⟩,⟨⟨(R Z1489 u25 25),(R (R Z7738 u99 99) u122 122),(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u112 Z2477 112),Z3816,(R (R (R Z7051 u59 59) u71 71) u123 123)⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),Z7231,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2827,Z5104⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z7408 u122 122),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R u112 Z2061 112),(R Z3232 u59 59),Z5559⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7616 u59 59) u83 83) u123 123),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2339,Z3522,Z6370⟩,⟨⟨(R u32 Z1532 32),(R (R Z7761 u59 59) u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2558 113),Z3864,(R Z7108 u71 71)⟩⟩,⟨⟨⟨(R (R Z640 u5 5) u9 9),(R (R (R Z7263 u59 59) u99 99) u123 123),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z2873,Z5167⟩,⟨⟨(R u68 Z1031 68),(R Z7453 u99 99),(R u68 Z1031 68),(R u68 Z1031 68)⟩,Z2145,Z3319,Z5745⟩,⟨⟨Z1325,(R Z7652 u99 99),Z1325,Z1325⟩,(R u112 Z2377 112),Z3632,Z6466⟩,⟨⟨(R u32 Z1576 32),(R (R Z7788 u99 99) u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2712 113),Z4751,(R (R (R Z7142 u71 71) u99 99) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17470 ok17470)
