import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s21850 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 111061479538730) (lf 1204357) (lf 1204357)) (node (lf 7583703085) (lf 78072573739022) (lf 7583703085) (lf 7583703085)) (node (lf 8389369941) (lf 91266444984358) (lf 8389369941) (lf 8389369941)) (lf 7379409281792660979736)) (node (node (lf 113810124972175) (lf 666607514460258312) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819325103) (lf 1125981278890917908) (lf 12819325103) (lf 12819325103)) (node (lf 140203773255855) (lf 111057922768946) (lf 140203773255855) (lf 140203773255855)) (lf 9372080988917983051816)) (node (node (lf 963870386017198226) (lf 1071931485487726600) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 59929625468997) (lf 945838392368316438) (lf 59929625468997) (lf 59929625468997)) (lf 3482023) (lf 9372081008709192351820)) (node (node (lf 270353) (lf 945832893065232396) (lf 270353) (lf 270353)) (node (lf 119311307530389) (lf 84669643948058) (lf 119311307530389) (lf 119311307530389)) (lf 3293515) (lf 141296774479886))) (node (node (node (lf 110512261111941) (lf 17247862834) (lf 110512261111941) (lf 110512261111941)) (node (lf 29140480991253) (lf 909805197034340366) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967070935) (lf 111055640870954) (lf 14967070935) (lf 14967070935)) (lf 9372026936926361485336)) (node (node (lf 10134659219) (lf 693629116653715464) (lf 10134659219) (lf 10134659219)) (node (lf 1548449) (lf 7305604289999667413014) (lf 1548449) (lf 1548449)) (node (lf 2072789) (lf 1126010965704917060) (lf 2072789) (lf 2072789)) (lf 9371873825534146887724)) (node (node (lf 1269787) (lf 9224038646573628030988) (lf 1269787) (lf 1269787)) (node (lf 114912858300615) (lf 1125984577425539098) (lf 114912858300615) (lf 114912858300615)) (lf 3162391) (lf 725162012505718792)) (node (node (lf 11678318759) (lf 1125976880844734476) (lf 11678318759) (lf 11678318759)) (node (lf 14967038163) (lf 7248101412) (lf 14967038163) (lf 14967038163)) (lf 3342697) (lf 1125988427461771284))) (node (node (node (lf 352283) (lf 141300532609094) (lf 352283) (lf 352283)) (node (lf 12416639157) (lf 693635708891643924) (lf 12416639157) (lf 12416639157)) (node (lf 1810641) (lf 108858899480618) (lf 1810641) (lf 1810641)) (lf 7379454321087469649950)) (node (node (lf 99516071190675) (lf 74771354435592) (lf 99516071190675) (lf 99516071190675)) (node (lf 179226167279687) (lf 7453232285785140805654) (lf 179226167279687) (lf 179226167279687)) (node (lf 8389615707) (lf 1126008766681940038) (lf 8389615707) (lf 8389615707)) (lf 9372026952319524274228)) (node (node (lf 981871590655615122) (lf 9224065668171392303116) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8781650092566125265038) (lf 84669643440154) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3195173) (lf 725160913262510092)) (node (node (lf 101166882300040) (lf 7305604285601620901902) (lf 101166882300040) (lf 101166882300040)) (node (lf 14564368585) (lf 909835981346619428) (lf 14564368585) (lf 14564368585)) (lf 3449251) (lf 88521021358106))) (node (node (node (lf 112710479126669) (lf 141303216980076) (lf 112710479126669) (lf 112710479126669)) (node (lf 137451705696443) (lf 81367216242708) (lf 137451705696443) (lf 137451705696443)) (node (lf 68727060930637) (lf 1126030756914511914) (lf 68727060930637) (lf 68727060930637)) (lf 7379508369780556333096)) (node (node (lf 47830836387863) (lf 909801896486141960) (lf 47830836387863) (lf 47830836387863)) (node (lf 114362699792520) (lf 945838390623223830) (lf 114362699792520) (lf 114362699792520)) (lf 14093889002893577273406) (lf 8855355999663247949896)) (node (node (lf 8117414157133615890572) (lf 76970377691148) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5839167571) (lf 1071941381092048922) (lf 5839167571) (lf 5839167571)) (lf 3326259) (lf 1157540562351046668)) (node (node (lf 1433647) (lf 7453232281387094294542) (lf 1433647) (lf 1433647)) (node (lf 122610245066955) (lf 909818389160345638) (lf 122610245066955) (lf 122610245066955)) (lf 7379454313390888255504) (lf 111061479538724)))) (node (node (node (node (lf 10000375941) (lf 17247830058) (lf 10000375941) (lf 10000375941)) (node (lf 11879702697) (lf 909805195021025294) (lf 11879702697) (lf 11879702697)) (node (lf 14832853205) (lf 7453376409769309945894) (lf 14832853205) (lf 14832853205)) (lf 7379508360984463310872)) (node (node (lf 113260302041231) (lf 666607518889443336) (lf 113260302041231) (lf 113260302041231)) (node (lf 12819226783) (lf 7748542319452104507412) (lf 12819226783) (lf 12819226783)) (node (lf 1974385) (lf 115455969345586) (lf 1974385) (lf 1974385)) (lf 7527109346167288709164)) (node (node (lf 13745439023113) (lf 639588116256112652) (lf 13745439023113) (lf 13745439023113)) (node (lf 121509793849485) (lf 1125982378402873366) (lf 121509793849485) (lf 121509793849485)) (lf 3211529) (lf 9298239996915272777818)) (node (node (lf 1319057) (lf 7453376395475658784780) (lf 1319057) (lf 1319057)) (node (lf 14832803989) (lf 9224443978236673507354) (lf 14832803989) (lf 14832803989)) (lf 3277139) (lf 725162013311025172))) (node (node (node (lf 756688309946753156) (lf 108862456250436) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 31339772796951) (lf 945833994321805326) (lf 31339772796951) (lf 31339772796951)) (node (lf 14967038159) (lf 130849266090026) (lf 14967038159) (lf 14967038159)) (lf 6862963500321660567580)) (node (node (lf 14161207443) (lf 74771354386440) (lf 14161207443) (lf 14161207443)) (node (lf 2105529) (lf 693636813235109910) (lf 2105529) (lf 2105529)) (node (lf 17047683286) (lf 1126015363751493700) (lf 17047683286) (lf 17047683286)) (lf 9372080991117006307372)) (node (node (lf 3959660571) (lf 675616914483101708) (lf 3959660571) (lf 3959660571)) (node (lf 131405666967695) (lf 7305658335394219212826) (lf 131405666967695) (lf 131405666967695)) (lf 3326231) (lf 88519813185544)) (node (node (lf 22542605918217) (lf 666610813532012558) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134423) (lf 108856349179940) (lf 14430134423) (lf 14430134423)) (lf 3162479) (lf 141297310842902))) (node (node (node (lf 1155085) (lf 141300801011786) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 7305604288900155785236) (lf 12416622761) (lf 12416622761)) (node (lf 2105561) (lf 111057654333482) (lf 2105561) (lf 2105561)) (lf 7379517371482252951582)) (node (node (lf 86321931657349) (lf 74773770354696) (lf 86321931657349) (lf 86321931657349)) (node (lf 13826064583) (lf 82466727870486) (lf 13826064583) (lf 13826064583)) (node (lf 140204713140443) (lf 9224317903835385970762) (lf 140204713140443) (lf 140204713140443)) (lf 9371846811632964010042)) (node (node (lf 15944730714125) (lf 945832893064970252) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436448785) (lf 891797393312727066) (lf 5436448785) (lf 5436448785)) (lf 3326245) (lf 88520081571852)) (node (node (lf 1417261) (lf 9224065669270903930894) (lf 1417261) (lf 1417261)) (node (lf 16711884953) (lf 945866977925742628) (lf 16711884953) (lf 16711884953)) (lf 3219847) (lf 141297579786266))) (node (node (node (lf 774704907479523460) (lf 7453115184498247565320) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 137451705688218) (lf 945837291111530516) (lf 137451705688218) (lf 137451705688218)) (node (lf 1639378441600868428) (lf 6979878962) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 7527172394363048755240)) (node (node (lf 1252047977422454807) (lf 7453376393276635529224) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 6107553867) (lf 1125982378402398230) (lf 6107553867) (lf 6107553867)) (lf 1056893) (lf 9371900862525073948744)) (node (node (lf 86441664369572614550798350) (lf 76972793610252) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 120410953375891) (lf 891797395594592282) (lf 120410953375891) (lf 120410953375891)) (lf 3195205) (lf 725162012908371982)) (node (node (lf 61026049777679) (lf 78069889318926) (lf 61026049777679) (lf 61026049777679)) (node (lf 122610245001371) (lf 1071947978161602598) (lf 122610245001371) (lf 122610245001371)) (lf 9371720687753653223440) (lf 17247830052)))) (node (node (node (node (lf 40133852274697) (lf 141304022384682) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653521) (lf 1071934784022282254) (lf 11879653521) (lf 11879653521)) (node (lf 14832803997) (lf 9224281855247157641254) (lf 14832803997) (lf 14832803997)) (lf 7527172385566955733016)) (node (node (lf 82209907429036952849072140) (lf 9224047651573859532808) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 499761) (lf 945837292856688660) (lf 499761) (lf 499761)) (node (lf 140753663541456) (lf 137447141605426) (lf 140753663541456) (lf 140753663541456)) (lf 8855337969871575646252)) (node (node (lf 119307280507017) (lf 8781289767206029213708) (lf 119307280507017) (lf 119307280507017)) (node (lf 990906280989769868) (lf 84665751076890) (lf 990906280989769868) (lf 990906280989769868)) (lf 3375377) (lf 9372063014101892137072)) (node (node (lf 160532187676709) (lf 7748542315054057996300) (lf 160532187676709) (lf 160532187676709)) (node (lf 52232641470535) (lf 945847186716147748) (lf 52232641470535) (lf 52232641470535)) (lf 3375457) (lf 88520618491924))) (node (node (node (lf 900812294652559497) (lf 115459526115396) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416639143) (lf 1125977980356329486) (lf 12416639143) (lf 12416639143)) (node (lf 17114587295) (lf 115454224400426) (lf 17114587295) (lf 17114587295)) (lf 7379508363183486566428)) (node (node (lf 29139004497941) (lf 747672307753074696) (lf 29139004497941) (lf 29139004497941)) (node (lf 9445588753034933305504) (lf 82466727821334) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17047404726) (lf 7748542346939895201862) (lf 17047404726) (lf 17047404726)) (lf 9371783754641110941742)) (node (node (lf 120407194837147) (lf 693631311247785996) (lf 120407194837147) (lf 120407194837147)) (node (lf 122609439694991) (lf 8781397861293667696666) (lf 122609439694991) (lf 122609439694991)) (lf 3375389) (lf 141296371531784)) (node (node (lf 57727112224777) (lf 675618012786769934) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191327264458147414166) (lf 7248166948) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3309935) (lf 88520753217558))) (node (node (node (lf 5167620109) (lf 115459526295634) (lf 5167620109) (lf 5167620109)) (node (lf 1531963) (lf 693635713723482132) (lf 1531963) (lf 1531963)) (node (lf 9445732885817342951584) (lf 115455700910122) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 9371783745845017919518)) (node (node (lf 6641530511650192507012) (lf 74771354501128) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 57729259987013) (lf 945838390623158294) (lf 57729259987013) (lf 57729259987013)) (node (lf 138555311210682) (lf 115455969525842) (lf 138555311210682) (lf 138555311210682)) (lf 8855364999165921312826)) (node (node (lf 85837127663781805736230924) (lf 747674507313201164) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16174948559) (lf 84669643505690) (lf 16174948559) (lf 16174948559)) (lf 3309863) (lf 141296639754252)) (node (node (lf 59926403915789) (lf 78069889269774) (lf 59926403915789) (lf 59926403915789)) (node (lf 67626072629275) (lf 115455700910116) (lf 67626072629275) (lf 67626072629275)) (lf 3506557) (lf 1157562553523453978))) (node (node (node (lf 918828892453707908) (lf 639585916293333000) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8389107741) (lf 1125981278890704916) (lf 8389107741) (lf 8389107741)) (node (lf 1957999) (lf 909835981346619442) (lf 1957999) (lf 1957999)) (lf 8855355982071061905448)) (node (node (lf 100615582834835) (lf 909801898767892488) (lf 100615582834835) (lf 100615582834835)) (node (lf 13826097355) (lf 7748524306153106620438) (lf 13826097355) (lf 13826097355)) (lf 2105597) (lf 8855365009061525962828)) (node (node (lf 122606218076303) (lf 76970377756684) (lf 122606218076303) (lf 122606218076303)) (node (lf 119861130453138) (lf 7748542322750639390746) (lf 119861130453138) (lf 119861130453138)) (lf 3342661) (lf 88520215838734)) (node (node (lf 131404458746023) (lf 78072305238030) (lf 131404458746023) (lf 131404458746023)) (node (lf 138003407855771) (lf 909818389160411174) (lf 138003407855771) (lf 138003407855771)) (lf 7822320286348798918672) (lf 1157536166049300518)))) (node (node (node (node (lf 1188989886728962057) (lf 141300800766002) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3959873587) (lf 891790798524825614) (lf 3959873587) (lf 3959873587)) (node (lf 8523604059) (lf 9224317884044176670758) (lf 8523604059) (lf 8523604059)) (lf 8855337958876459368472)) (node (node (lf 114908697043081) (lf 7305604282303086018568) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564849) (lf 9224443974938138624020) (lf 1564849) (lf 1564849)) (node (lf 1007667) (lf 945864778902454340) (lf 1007667) (lf 1007667)) (lf 9298077842039919706156)) (node (node (lf 7969714099905612644488) (lf 666609714020384780) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 61028197556295) (lf 945840589646364698) (lf 61028197556295) (lf 61028197556295)) (lf 3195157) (lf 17247862817)) (node (node (lf 161631296618535) (lf 945832894541742092) (lf 161631296618535) (lf 161631296618535)) (node (lf 119311441748119) (lf 108856349114404) (lf 119311441748119) (lf 119311441748119)) (lf 3514795) (lf 909815645347594260))) (node (node (node (lf 614413) (lf 17247862852) (lf 614413) (lf 614413)) (node (lf 12282290327) (lf 675621311321653268) (lf 12282290327) (lf 12282290327)) (node (lf 1827025) (lf 137447141310506) (lf 1827025) (lf 1827025)) (lf 9371864809538799108124)) (node (node (lf 1243022086335823893) (lf 7748380183268449107976) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1630279) (lf 1071939182068531222) (lf 1630279) (lf 1630279)) (node (lf 2056315) (lf 945864780378947654) (lf 2056315) (lf 2056315)) (lf 9150666020136072118318)) (node (node (lf 102815008776339) (lf 7453178237092054122508) (lf 102815008776339) (lf 102815008776339)) (node (lf 131406606491791) (lf 891797393312661530) (lf 131406606491791) (lf 131406606491791)) (lf 3359007) (lf 945844441561317384)) (node (node (lf 101166882300070) (lf 693632410356760590) (lf 101166882300070) (lf 101166882300070)) (node (lf 8120901657) (lf 115454224400420) (lf 8120901657) (lf 8120901657)) (lf 3482023) (lf 747686059164614682))) (node (node (node (lf 42334217707533) (lf 1157562557281550418) (lf 42334217707533) (lf 42334217707533)) (node (lf 67623924883483) (lf 1125981278890655764) (lf 67623924883483) (lf 67623924883483)) (node (lf 66527500509225) (lf 7248609322) (lf 66527500509225) (lf 66527500509225)) (lf 6420241649148895789096)) (node (node (lf 7822230220957683957892) (lf 74773770420232) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 114912455614601) (lf 1125982378402332694) (lf 114912455614601) (lf 114912455614601)) (node (lf 14020102025498287898684) (lf 1126015363751706706) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 9298239979323086733370)) (node (node (lf 121506572181645) (lf 747674510937079820) (lf 121506572181645) (lf 121506572181645)) (node (lf 14027432081) (lf 909811792090791962) (lf 14027432081) (lf 14027432081)) (lf 3162419) (lf 891801246301208588)) (node (node (lf 11812577420) (lf 1125977980355772430) (lf 11812577420) (lf 11812577420)) (node (lf 121510733439131) (lf 137447141638180) (lf 121510733439131) (lf 121510733439131)) (lf 7379382255796850196496) (lf 17247387684))) (node (node (node (lf 3154255887) (lf 7453124191697502322696) (lf 3154255887) (lf 3154255887)) (node (lf 12684992669) (lf 81371108622356) (lf 12684992669) (lf 12684992669)) (node (lf 69826438094895) (lf 1071965570347876402) (lf 69826438094895) (lf 69826438094895)) (lf 9298140890235679752232)) (node (node (lf 118209782145171) (lf 8781596009781667708936) (lf 118209782145171) (lf 118209782145171)) (node (lf 59928551710789) (lf 909809595349286934) (lf 59928551710789) (lf 59928551710789)) (lf 3252619) (lf 9150666036628746534988)) (node (node (lf 8191210140627843072142) (lf 76972793675788) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 48933972254741) (lf 945840591123136538) (lf 48933972254741) (lf 48933972254741)) (lf 3260743) (lf 141296774184974)) (node (node (lf 1071953480082833550) (lf 891790796242960398) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9224371956933029675162) (lf 1071947978161668134) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8855355968876922372112) (lf 10805084202))))) (node (node (node (node (node (lf 1196164) (lf 141300800765994) (lf 1196164) (lf 1196164)) (node (lf 3288670225) (lf 1071934784022134798) (lf 3288670225) (lf 3288670225)) (node (lf 6241820701) (lf 91266713419814) (lf 6241820701) (lf 6241820701)) (lf 7379454317788934766616)) (node (node (lf 113811198713999) (lf 666607514997129224) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819325087) (lf 7453376399873705295892) (lf 12819325087) (lf 12819325087)) (node (lf 139654084813006) (lf 1071967769371164722) (lf 139654084813006) (lf 139654084813006)) (lf 7600842279266732589100)) (node (node (lf 963870386419859607) (lf 1125974681821478920) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 59928551661581) (lf 8781596017478249103382) (lf 59928551661581) (lf 59928551661581)) (lf 3514795) (lf 9298239990318203011150)) (node (node (lf 1319071) (lf 76973062258700) (lf 1319071) (lf 1319071)) (node (lf 14832804051) (lf 1125984577426096154) (lf 14832804051) (lf 14832804051)) (lf 3539277) (lf 1157555955648282638))) (node (node (node (lf 92919001391241) (lf 141303216980018) (lf 92919001391241) (lf 92919001391241)) (node (lf 12685058197) (lf 8781559984283183562766) (lf 12685058197) (lf 12685058197)) (node (lf 14967070927) (lf 115454224252970) (lf 14967070927) (lf 14967070927)) (lf 9372080980121890029592)) (node (node (lf 10403094675) (lf 9224065665972369047560) (lf 10403094675) (lf 10403094675)) (node (lf 2105533) (lf 7453178242589612261398) (lf 2105533) (lf 2105533)) (node (lf 1745077) (lf 115455700910148) (lf 1745077) (lf 1745077)) (lf 9371900847131911159852)) (node (node (lf 2080612379) (lf 6124994649384040972300) (lf 2080612379) (lf 2080612379)) (node (lf 131405666967755) (lf 747682203357724698) (lf 131405666967755) (lf 131405666967755)) (lf 3211543) (lf 725164211529007112)) (node (node (lf 12215189671) (lf 5682263785514463297550) (lf 12215189671) (lf 12215189671)) (node (lf 122609976631447) (lf 130849266024484) (lf 122609976631447) (lf 122609976631447)) (lf 3178861) (lf 725164212468531222))) (node (node (node (lf 614427) (lf 1157555959406379078) (lf 614427) (lf 614427)) (node (lf 12416639145) (lf 693635709294297108) (lf 12416639145) (lf 12416639145)) (node (lf 2105565) (lf 1071965570347876394) (lf 2105565) (lf 2105565)) (lf 9371720695450234617886)) (node (node (lf 117108257235091) (lf 891787497708011528) (lf 117108257235091) (lf 117108257235091)) (node (lf 179226167328839) (lf 7748380190965030502422) (lf 179226167328839) (lf 179226167328839)) (node (lf 68727731871803) (lf 945866979402203210) (lf 68727731871803) (lf 68727731871803)) (lf 9372080995515052818484)) (node (node (lf 981886983818403986) (lf 76968632811532) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1712209) (lf 1071941381091835930) (lf 1712209) (lf 1712209)) (lf 3227941) (lf 725162012774154252)) (node (node (lf 3154485291) (lf 7453178238191565750286) (lf 3154485291) (lf 3154485291)) (node (lf 14564368537) (lf 945864778902454308) (lf 14564368537) (lf 14564368537)) (lf 3473785) (lf 891801247240732698))) (node (node (node (lf 112710479093893) (lf 5682227753418909384712) (lf 112710479093893) (lf 112710479093893)) (node (lf 1126004373065261210) (lf 81368424202260) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 68727060930605) (lf 108856349327410) (lf 68727060930605) (lf 68727060930605)) (lf 8043618178033072422952)) (node (node (lf 47832447000599) (lf 945830694041976840) (lf 47832447000599) (lf 47832447000599)) (node (lf 118760746303624) (lf 82470351814678) (lf 118760746303624) (lf 118760746303624)) (lf 17114816751) (lf 9298077857433082495048)) (node (node (lf 1302559) (lf 891789696731267084) (lf 1302559) (lf 1302559)) (node (lf 1522266157846528083) (lf 1125984577425801242) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3350935) (lf 88520082128908)) (node (node (lf 25841409253391) (lf 7748380186566983991310) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003676356819) (lf 945847186716180518) (lf 138003676356819) (lf 138003676356819)) (lf 6862963493724590800912) (lf 141300800765988)))) (node (node (node (node (lf 81373256810629) (lf 17247862826) (lf 81373256810629) (lf 81373256810629)) (node (lf 16174686383) (lf 945833992576860174) (lf 16174686383) (lf 16174686383)) (node (lf 14832853197) (lf 7748524314949199642662) (lf 14832853197) (lf 14832853197)) (lf 8855247886883911794712)) (node (node (lf 113261375783055) (lf 675614713715015688) (lf 113261375783055) (lf 113261375783055)) (node (lf 516157) (lf 909808495569223700) (lf 516157) (lf 516157)) (node (lf 62129856946281) (lf 1071972167417741362) (lf 62129856946281) (lf 62129856946281)) (lf 8855274919476792344620)) (node (node (lf 84628054252200188107210772) (lf 7453124193896525578252) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 120960239378634) (lf 9224443976037650251798) (lf 120960239378634) (lf 120960239378634)) (lf 3293449) (lf 9298276025712291807322)) (node (node (lf 29140078370853) (lf 7748524300655548481548) (lf 29140078370853) (lf 29140078370853)) (node (lf 990910679573217428) (lf 91262283989028) (lf 990910679573217428) (lf 990910679573217428)) (lf 3424597) (lf 725164212334313492))) (node (node (node (lf 900803498022609028) (lf 141300532297796) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 34638307680279) (lf 8781596013080202592270) (lf 34638307680279) (lf 34638307680279)) (node (lf 14967038111) (lf 137447141163050) (lf 14967038111) (lf 14967038111)) (lf 8855211860285916020764)) (node (node (lf 14161240211) (lf 909801896485879816) (lf 14161240211) (lf 14161240211)) (node (lf 1450145) (lf 8781343815899115896854) (lf 1450145) (lf 1450145)) (node (lf 17047683254) (lf 137447141605444) (lf 17047683254) (lf 17047683254)) (lf 7379508373079091216430)) (node (node (lf 6107144219) (lf 7453160222693544607756) (lf 6107144219) (lf 6107144219)) (node (lf 122609439695047) (lf 7453232287984164061210) (lf 122609439695047) (lf 122609439695047)) (lf 3408153) (lf 141296371318792)) (node (node (lf 57727112241189) (lf 666610814739972110) (lf 57727112241189) (lf 57727112241189)) (node (lf 14967038151) (lf 111055640870948) (lf 14967038151) (lf 14967038151)) (lf 3211631) (lf 88520752775190))) (node (node (node (lf 1946296333) (lf 141300801044554) (lf 1946296333) (lf 1946296333)) (node (lf 12416622745) (lf 7453178241490100633620) (lf 12416622745) (lf 12416622745)) (node (lf 1777825) (lf 111057922768938) (lf 1777825) (lf 1777825)) (lf 8043618172535514284062)) (node (node (lf 117108257235077) (lf 74774038790152) (lf 117108257235077) (lf 117108257235077)) (node (lf 14362935495) (lf 82467935830038) (lf 14362935495) (lf 14362935495)) (node (lf 139105067032763) (lf 111057923014730) (lf 139105067032763) (lf 139105067032763)) (lf 8043699252721969889338)) (node (node (lf 51129237069845) (lf 76973061996556) (lf 51129237069845) (lf 51129237069845)) (node (lf 7583965201) (lf 909811792090644506) (lf 7583965201) (lf 7583965201)) (lf 3162407) (lf 141296639705100)) (node (node (lf 24741897609229) (lf 747675606019506190) (lf 24741897609229) (lf 24741897609229)) (node (lf 9150562459341049888920) (lf 111057654333476) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3391869) (lf 88521021685786))) (node (node (node (lf 918820095555379332) (lf 7748263089678137262088) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4094074925) (lf 81370840121364) (lf 4094074925) (lf 4094074925)) (node (lf 1639378441600868396) (lf 7248314418) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 7822320299542938452008)) (node (node (lf 1252047979033067543) (lf 7748524298456525225992) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1486237360290627659) (lf 909809593067536406) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1056889) (lf 9372026963314640552008)) (node (node (lf 87421577519247) (lf 76973062045708) (lf 87421577519247) (lf 87421577519247)) (node (lf 119861130461395) (lf 891797395863027738) (lf 119861130461395) (lf 119861130461395)) (lf 3227973) (lf 1157507577135939598)) (node (node (lf 97318524477583) (lf 891790796242894862) (lf 97318524477583) (lf 97318524477583)) (node (lf 138003676356763) (lf 1125991174495354918) (lf 138003676356763) (lf 138003676356763)) (lf 7379508356586416799760) (lf 17247862820)))) (node (node (node (node (lf 40134926082057) (lf 10805084210) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686377) (lf 1125977980356034574) (lf 16174686377) (lf 16174686377)) (node (lf 16980353229) (lf 945847188192903206) (lf 16980353229) (lf 16980353229)) (lf 7822320290746845429784)) (node (node (lf 79724190736521) (lf 693629111821877256) (lf 79724190736521) (lf 79724190736521)) (node (lf 1056817) (lf 8781596016378737475604) (lf 1056817) (lf 1056817)) (node (lf 1153054011731607728) (lf 130849266565170) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 9371846803936382615596)) (node (node (lf 119309428007063) (lf 9224011624975863758860) (lf 119309428007063) (lf 119309428007063)) (node (lf 120960038027404) (lf 84666959036442) (lf 120960038027404) (lf 120960038027404)) (lf 3457297) (lf 9372081028500401651824)) (node (node (lf 1368103) (lf 909804097522712588) (lf 1368103) (lf 1368103)) (node (lf 47834326425623) (lf 1071947978161569828) (lf 47834326425623) (lf 47834326425623)) (lf 3408225) (lf 141297176625172))) (node (node (node (lf 122893) (lf 141301337702468) (lf 122893) (lf 122893)) (node (lf 105015642742935) (lf 1125977980356362254) (lf 105015642742935) (lf 105015642742935)) (node (lf 106390194915959185433296928) (lf 6979878954) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 7379517370382741323804)) (node (node (lf 46731190542357) (lf 747672308289945608) (lf 46731190542357) (lf 46731190542357)) (node (lf 178125984563269) (lf 82467935780886) (lf 178125984563269) (lf 178125984563269)) (node (lf 2039929) (lf 909835983359918150) (lf 2039929) (lf 2039929)) (lf 8855337970971087274030)) (node (node (lf 102814874558611) (lf 693631311784656908) (lf 102814874558611) (lf 102814874558611)) (node (lf 131405532717199) (lf 9224119719063502241818) (lf 131405532717199) (lf 131405532717199)) (lf 3391773) (lf 1157533965012746248)) (node (node (lf 97318121824393) (lf 675618013994729486) (lf 97318121824393) (lf 97318121824393)) (node (lf 1777753) (lf 130849266090020) (lf 1777753) (lf 1777753)) (lf 3342703) (lf 141297311350806))) (node (node (node (lf 5167751181) (lf 141301337882706) (lf 5167751181) (lf 5167751181)) (node (lf 32439015923739) (lf 8781343814799604269076) (lf 32439015923739) (lf 32439015923739)) (node (lf 66528037642313) (lf 115455969345578) (lf 66528037642313) (lf 66528037642313)) (lf 7896107270340352737310)) (node (node (lf 7822122132367603810436) (lf 891787497708077064) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 40136939708425) (lf 82470351749142) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654822838458) (lf 1071972167417921618) (lf 139654822838458) (lf 139654822838458)) (lf 9371873833230728282170)) (node (node (lf 86322065875085) (lf 747674508521160716) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027448465) (lf 1071941381091901466) (lf 14027448465) (lf 14027448465)) (lf 3326247) (lf 88520081686540)) (node (node (lf 90673421238059478307651596) (lf 909805195020763150) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 104576584825608357357961290) (lf 115455969345572) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3359103) (lf 141298384551972))) (node (node (node (lf 7527046286980976582788) (lf 639585916695986184) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12685107357) (lf 891794094777843732) (lf 12685107357) (lf 12685107357)) (node (lf 69826572574799) (lf 945864778902454322) (lf 69826572574799) (lf 69826572574799)) (lf 9371864816135868874792)) (node (node (lf 118207768879251) (lf 9224281838754483224584) (lf 118207768879251) (lf 118207768879251)) (node (lf 14631403723) (lf 9224263832052555104278) (lf 14631403723) (lf 14631403723)) (lf 2105593) (lf 9298086866831360507980)) (node (node (lf 122606218043535) (lf 891789696731332620) (lf 122606218043535) (lf 122606218043535)) (node (lf 1744981) (lf 909811794104107034) (lf 1744981) (lf 1744981)) (lf 3162439) (lf 88520215904270)) (node (node (lf 131403384938639) (lf 78072573673486) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003407790235) (lf 945847186716246054) (lf 138003407790235) (lf 138003407790235)) (lf 7896107262643771342864) (lf 141298385092646)))) (node (node (node (node (lf 84122371432581) (lf 115459526115378) (lf 84122371432581) (lf 84122371432581)) (node (lf 1378133375436881971) (lf 891790798793261070) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 6376054863) (lf 1071947978162110502) (lf 6376054863) (lf 6376054863)) (lf 9298059816646293913624)) (node (node (lf 7674638256168252850316) (lf 7453178234893030866952) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564833) (lf 693636808403271702) (lf 1564833) (lf 1564833)) (node (lf 679987) (lf 945866977925742660) (lf 679987) (lf 679987)) (lf 9371864818334892130348)) (node (node (lf 7969822190145161576596) (lf 7453151215494289850380) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 61028197556239) (lf 84669374955546) (lf 61028197556239) (lf 61028197556239)) (lf 3277077) (lf 725156514947497992)) (node (node (lf 161631833489447) (lf 945832894810177548) (lf 161631833489447) (lf 161631833489447)) (node (lf 14564384967) (lf 111055640805412) (lf 14564384967) (lf 14564384967)) (lf 3178857) (lf 945844442366623764))) (node (node (node (lf 221199) (lf 141303216980036) (lf 221199) (lf 221199)) (node (lf 8120639543) (lf 7453160227091591118868) (lf 8120639543) (lf 8120639543)) (node (lf 2105567) (lf 909835981346619434) (lf 2105567) (lf 2105567)) (lf 9371900838335818137628)) (node (node (lf 1243039680132481045) (lf 8781397851398063046664) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1468220762757857351) (lf 1125982378402283542) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523849851) (lf 945864780647383110) (lf 8523849851) (lf 8523849851)) (lf 8855337974269622157364)) (node (node (lf 120407194820755) (lf 7748326142271943819276) (lf 120407194820755) (lf 120407194820755)) (node (lf 8781650092566125297862) (lf 909811792090578970) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3408159) (lf 88519813693448)) (node (node (lf 96768366002312) (lf 693632410759413774) (lf 96768366002312) (lf 96768366002312)) (node (lf 14564384981) (lf 6979878948) (lf 14564384981) (lf 14564384981)) (lf 3252619) (lf 88521021145114))) (node (node (node (lf 42334217805837) (lf 17247862888) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001394393243) (lf 747678905359712276) (lf 138001394393243) (lf 138001394393243)) (node (lf 1621361844068098120) (lf 130849266532394) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 7379481348182792060968)) (node (node (lf 7822230220957885309060) (lf 74774038855688) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 119310502125705) (lf 82467935895574) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980599005) (lf 9224444009022999085138) (lf 16980599005) (lf 16980599005)) (lf 9298276008120105762874)) (node (node (lf 8117288054694580748428) (lf 747674511205515276) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16174948553) (lf 945840589646626842) (lf 16174948553) (lf 16174948553)) (lf 3195187) (lf 909815644810723340)) (node (node (lf 103365905588364) (lf 747675606287958030) (lf 103365905588364) (lf 103365905588364)) (node (lf 138003542139083) (lf 91262820892710) (lf 138003542139083) (lf 138003542139083)) (lf 7379400270195359711248) (lf 10805084196))) (node (node (node (lf 5301739535) (lf 7748272096877392019464) (lf 5301739535) (lf 5301739535)) (node (lf 16980091037) (lf 1125981278890770452) (lf 16980091037) (lf 16980091037)) (node (lf 1648386740367253582) (lf 1126008766681628722) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 9371927866530652176424)) (node (node (lf 118209782210711) (lf 9224317867551502254088) (lf 118209782210711) (lf 118209782210711)) (node (lf 42336231399437) (lf 8781559988681230073878) (lf 42336231399437) (lf 42336231399437)) (lf 3350935) (lf 9298239989218691383372)) (node (node (lf 270367) (lf 76973062111244) (lf 270367) (lf 270367)) (node (lf 51132995510293) (lf 945840591391571994) (lf 51132995510293) (lf 51132995510293)) (lf 3293511) (lf 891801246435426318)) (node (node (lf 1071961176731410574) (lf 909805195020877838) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 9224371956933029609626) (lf 1125991174495420454) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9298077826646756917264) (lf 17247535146))))) (node (node (node (node (node (lf 9463472261) (lf 115459526115370) (lf 9463472261) (lf 9463472261)) (node (lf 7583703057) (lf 1125977980355887118) (lf 7583703057) (lf 7583703057)) (node (lf 6241755165) (lf 1071947978161815590) (lf 6241755165) (lf 6241755165)) (lf 7379472332187444281368)) (node (node (lf 113811198828687) (lf 7453151213295266594824) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819292319) (lf 7748524305053594992660) (lf 12819292319) (lf 12819292319)) (node (lf 139654084812974) (lf 1126010965704917042) (lf 139654084812974) (lf 139654084812974)) (lf 8855220876281263800364)) (node (node (lf 963870386419851410) (lf 5682236762817187397644) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 100344827939109294114947084) (lf 9224317875248083648534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3547567) (lf 9298239993616737894484)) (node (node (lf 1319069) (lf 1071933684510654476) (lf 1319069) (lf 1319069)) (node (lf 121510330785941) (lf 1071941381092376602) (lf 121510330785941) (lf 121510330785941)) (lf 3162451) (lf 1125988427059118094))) (node (node (node (lf 110512261177481) (lf 137449758998578) (lf 110512261177481) (lf 110512261177481)) (node (lf 103366442524820) (lf 9224281842053018107918) (lf 103366442524820) (lf 103366442524820)) (node (lf 17114587355) (lf 6979731498) (lf 17114587355) (lf 17114587355)) (lf 7379409283991684235292)) (node (node (lf 14161191059) (lf 74769609555976) (lf 14161191059) (lf 14161191059)) (node (lf 1515697) (lf 7748326147769501958166) (lf 1515697) (lf 1515697)) (node (lf 138555109834932) (lf 115455969345604) (lf 138555109834932) (lf 138555109834932)) (lf 9371927868729675431980)) (node (node (lf 32437673631771) (lf 675616912738271244) (lf 32437673631771) (lf 32437673631771)) (node (lf 114912858300559) (lf 747682203894595610) (lf 114912858300559) (lf 114912858300559)) (lf 3277079) (lf 88519813136392)) (node (node (lf 12215238823) (lf 666610812592488462) (lf 12215238823) (lf 12215238823)) (node (lf 14430134471) (lf 137447141097508) (lf 14430134471) (lf 14430134471)) (lf 3244397) (lf 88520752660502))) (node (node (node (lf 614443) (lf 945866983227408458) (lf 614443) (lf 614443)) (node (lf 12416639129) (lf 693635709831168020) (lf 12416639129) (lf 12416639129)) (node (lf 1810593) (lf 1126008766681628714) (lf 1810593) (lf 1810593)) (lf 7379481342685233922078)) (node (node (lf 99516339626131) (lf 909801896485928968) (lf 99516339626131) (lf 99516339626131)) (node (lf 118211393167559) (lf 747680008495218710) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523833435) (lf 945866979670638666) (lf 8523833435) (lf 8523833435)) (lf 7600959380553625829434)) (node (node (lf 981886983952621714) (lf 76969169682444) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5436465229) (lf 1125984577425588250) (lf 5436465229) (lf 5436465229)) (lf 3260709) (lf 725164211797442572)) (node (node (lf 3959791659) (lf 7748326143371455447054) (lf 3959791659) (lf 3959791659)) (node (lf 16711885001) (lf 1071965570347876388) (lf 16711885001) (lf 16711885001)) (lf 3506553) (lf 909811792090505242))) (node (node (node (lf 112711552835717) (lf 630578717441228808) (lf 112711552835717) (lf 112711552835717)) (node (lf 1126004373065261210) (lf 891794094777778196) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 62129722466349) (lf 111055641018418) (lf 62129722466349) (lf 62129722466349)) (lf 9297996775047603634216)) (node (node (lf 47832447049751) (lf 74773770567688) (lf 47832447049751) (lf 47832447049751)) (node (lf 118761216090248) (lf 82470620250134) (lf 118761216090248) (lf 118761216090248)) (lf 9445881521099197104318) (lf 9371864833728054919240)) (node (node (lf 17044242358287) (lf 909804095509184524) (lf 17044242358287) (lf 17044242358287)) (node (lf 120410953392339) (lf 7453376403172240179226) (lf 120410953392339) (lf 120410953392339)) (lf 3440961) (lf 141296640294924)) (node (node (lf 61026049810471) (lf 9224119712466432475150) (lf 61026049810471) (lf 61026049810471)) (node (lf 122610245066907) (lf 91266444771366) (lf 122610245066907) (lf 122610245066907)) (lf 7379472327789397770256) (lf 115459526115364)))) (node (node (node (node (lf 1122313) (lf 141303216980010) (lf 1122313) (lf 1122313)) (node (lf 11879686313) (lf 78072305451022) (lf 11879686313) (lf 11879686313)) (node (lf 14832853149) (lf 9224263840848648126502) (lf 14832853149) (lf 14832853149)) (lf 7379517368183718068248)) (node (node (lf 113261375897743) (lf 675614714251886600) (lf 113261375897743) (lf 113261375897743)) (node (lf 516153) (lf 9224281845351552991252) (lf 516153) (lf 516153)) (node (lf 62129856913457) (lf 7248609330) (lf 62129856913457) (lf 62129856913457)) (lf 9371783753541599313964)) (node (node (lf 84628054252200188107194376) (lf 7748272099076415275020) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 990906280989769868) (lf 747682203089272858) (lf 990906280989769868) (lf 990906280989769868)) (lf 3326217) (lf 9372063002007264231514)) (node (node (lf 160531650773029) (lf 891789699281633292) (lf 160531650773029) (lf 160531650773029)) (node (lf 1761367) (lf 91262820859940) (lf 1761367) (lf 1761367)) (lf 3490139) (lf 88520618442772))) (node (node (node (lf 900812294115631236) (lf 111061479538756) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 30239992635415) (lf 9224317870850037137422) (lf 30239992635415) (lf 30239992635415)) (node (lf 17114587343) (lf 108856349327402) (lf 17114587343) (lf 17114587343)) (lf 9371720694350722990108)) (node (node (lf 945840594210685075) (lf 945830694041714696) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 2105521) (lf 9224065673668950442006) (lf 2105521) (lf 2105521)) (node (lf 139654621479094) (lf 137447141638212) (lf 139654621479094) (lf 139654621479094)) (lf 7600896323561772761134)) (node (node (lf 3959676955) (lf 9224047653772882788364) (lf 3959676955) (lf 3959676955)) (node (lf 131405532717255) (lf 7748380193164053757978) (lf 131405532717255) (lf 131405532717255)) (lf 3424537) (lf 88519813251080)) (node (node (lf 57727112241161) (lf 7748299121773691174926) (lf 57727112241161) (lf 57727112241161)) (node (lf 14967038103) (lf 115454224252964) (lf 14967038103) (lf 14967038103)) (lf 3244399) (lf 88520752922646))) (node (node (node (lf 3020038157) (lf 1157555959674814538) (lf 3020038157) (lf 3020038157)) (node (lf 12416524441) (lf 7748326146669990330388) (lf 12416524441) (lf 12416524441)) (node (lf 2105553) (lf 1071967769371164714) (lf 2105553) (lf 2105553)) (lf 8855274911780210950174)) (node (node (lf 99516339626117) (lf 1071931485487185928) (lf 99516339626117) (lf 99516339626117)) (node (lf 14362984647) (lf 891795194289405974) (lf 14362984647) (lf 14362984647)) (node (lf 139654890217690) (lf 1071967769371410506) (lf 139654890217690) (lf 139654890217690)) (lf 8855355991966666555450)) (node (node (lf 85837127537679366701088780) (lf 1125976880844144652) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14027448525) (lf 945840589646479386) (lf 14027448525) (lf 14027448525)) (lf 3211559) (lf 747686058225090572)) (node (node (lf 59926403964965) (lf 78068144439310) (lf 59926403964965) (lf 59926403964965)) (node (lf 1794139) (lf 1071967769371164708) (lf 1794139) (lf 1794139)) (lf 3416479) (lf 141297579819034))) (node (node (node (lf 918828891648401540) (lf 9224002615577585745928) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4094074909) (lf 81371108556820) (lf 4094074909) (lf 4094074909)) (node (lf 1639371844329504812) (lf 130849266237490) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 8855337967672552390696)) (node (node (lf 1252047979033116695) (lf 7748542312855034740744) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 120410416455883) (lf 1125982378402545686) (lf 120410416455883) (lf 120410416455883)) (lf 1056881) (lf 9372062992111659581512)) (node (node (lf 122606218076311) (lf 1071933684510441484) (lf 122606218076311) (lf 122606218076311)) (node (lf 117661972979858) (lf 8781541976481743814682) (lf 117661972979858) (lf 117661972979858)) (lf 3260741) (lf 725164211931660302)) (node (node (lf 131403519221903) (lf 909805195020812302) (lf 131403519221903) (lf 131403519221903)) (node (lf 138003407855819) (lf 91264028917798) (lf 138003407855819) (lf 138003407855819)) (lf 7379517363785671557136) (lf 141303216980004)))) (node (node (node (node (lf 1188989885655154697) (lf 17247535154) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 8855234388183685070992) (lf 7453376396575170412558) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832738461) (lf 945847188461338662) (lf 14832738461) (lf 14832738461)) (lf 7896107267041817853976)) (node (node (lf 114908697059469) (lf 693629112224530440) (lf 114908697059469) (lf 114908697059469)) (node (lf 96718788214909369626001440) (lf 9224317874148572020756) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 140753663295664) (lf 137447141638194) (lf 140753663295664) (lf 140753663295664)) (lf 7600977387255553949740)) (node (node (lf 119307280490633) (lf 5682263784414951669772) (lf 119307280490633) (lf 119307280490633)) (node (lf 120960239378572) (lf 891797393312612378) (lf 120960239378572) (lf 120960239378572)) (lf 3522833) (lf 9372081032898448162936)) (node (node (lf 1324087980348211239) (lf 909804097791148044) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119311441748167) (lf 3355787300) (lf 119311441748167) (lf 119311441748167)) (lf 3473761) (lf 88520618557460))) (node (node (node (lf 221197) (lf 10805379140) (lf 221197) (lf 221197)) (node (lf 12819292327) (lf 5682272796012252938260) (lf 12819292327) (lf 12819292327)) (node (lf 1827037) (lf 7248314410) (lf 1827037) (lf 1827037)) (lf 7527172387765978988572)) (node (node (lf 46732801155093) (lf 747672309497905160) (lf 46732801155093) (lf 46732801155093)) (node (lf 178126521434181) (lf 909809593067274262) (lf 178126521434181) (lf 178126521434181)) (node (lf 1693423836756377656) (lf 909835983628353606) (lf 1693423836756377656) (lf 1693423836756377656)) (lf 9150485876150976970798)) (node (node (lf 120407060603027) (lf 693631312992616460) (lf 120407060603027) (lf 120407060603027)) (node (lf 122609439662223) (lf 84665751126042) (lf 122609439662223) (lf 122609439662223)) (lf 3473693) (lf 909815644542287880)) (node (node (lf 101716168335497) (lf 7748308128972945932302) (lf 101716168335497) (lf 101716168335497)) (node (lf 8120901717) (lf 137447141163044) (lf 8120901717) (lf 8120901717)) (lf 3408241) (lf 1157555956185153558))) (node (node (node (lf 24740957921293) (lf 141301337915474) (lf 24740957921293) (lf 24740957921293)) (node (lf 67623924949035) (lf 9224065672569438814228) (lf 67623924949035) (lf 67623924949035)) (node (lf 66528037642281) (lf 1071972167417741354) (lf 66528037642281) (lf 66528037642281)) (lf 8043681222930297585694)) (node (node (lf 7822230220957885309074) (lf 909801896485994504) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 57729259986953) (lf 82470620184598) (lf 57729259986953) (lf 57729259986953)) (node (lf 2072701) (lf 1126015363751673938) (lf 2072701) (lf 2072701)) (lf 8855419042361449857082)) (node (node (lf 121506572230805) (lf 7453232280287582666764) (lf 121506572230805) (lf 121506572230805)) (node (lf 14027432137) (lf 1125984577425653786) (lf 14027432137) (lf 14027432137)) (lf 3244331) (lf 88520081833996)) (node (node (lf 103365905588364) (lf 945833992576598030) (lf 103365905588364) (lf 103365905588364)) (node (lf 121510733439179) (lf 1071972167417741348) (lf 121510733439179) (lf 121510733439179)) (lf 3383707) (lf 10804871204))) (node (node (node (lf 1171471) (lf 639585917232857096) (lf 1171471) (lf 1171471)) (node (lf 16980091067) (lf 909808493555761172) (lf 16980091067) (lf 16980091067)) (node (lf 69826572574767) (lf 108858631045170) (lf 69826572574767) (lf 69826572574767)) (lf 8855392010868080934952)) (node (node (lf 100615985488019) (lf 945830695518486536) (lf 100615985488019) (lf 100615985488019)) (node (lf 14631420107) (lf 7748542320551616135190) (lf 14631420107) (lf 14631420107)) (lf 2105585) (lf 8855392030659290234956)) (node (node (lf 8191210140627843104918) (lf 909804095509250060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 51132995625029) (lf 909811794372542490) (lf 51132995625029) (lf 51132995625029)) (lf 3211591) (lf 141296774037518)) (node (node (lf 855780697969049742) (lf 1125977980355821582) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 9224371956933029675210) (lf 91266444836902) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8043681215233716191248) (lf 10804936746)))) (node (node (node (node (lf 92918464454789) (lf 141301337702450) (lf 92918464454789) (lf 92918464454789)) (node (lf 1482805) (lf 9224263827654508593166) (lf 1482805) (lf 1482805)) (node (lf 8523604047) (lf 4563812394) (lf 8523604047) (lf 8523604047)) (lf 8855355973274968883224)) (node (node (lf 7674638256168252850312) (lf 7748326140072920563720) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2105535) (lf 693636808805924886) (lf 2105535) (lf 2105535)) (node (lf 16980582613) (lf 111057654333508) (lf 16980582613) (lf 16980582613)) (lf 8855364991469339918380)) (node (node (lf 7969822190145161576584) (lf 7748299120674179547148) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 61029271330887) (lf 84669643391002) (lf 61029271330887) (lf 61029271330887)) (lf 3293461) (lf 725157614459142152)) (node (node (lf 161631833538599) (lf 9224317869750525509644) (lf 161631833538599) (lf 161631833538599)) (node (lf 119311441649815) (lf 115454224187428) (lf 119311441649815) (lf 119311441649815)) (lf 3211625) (lf 141297177133076))) (node (node (node (lf 352271) (lf 1157536168196784198) (lf 352271) (lf 352271)) (node (lf 8120639529) (lf 7748308132271480815636) (lf 8120639529) (lf 8120639529)) (node (lf 1826977) (lf 945864778902454314) (lf 1826977) (lf 1826977)) (lf 9372026939125384740892)) (node (node (lf 1243039680132513813) (lf 9224119709167897591816) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1468220762757857351) (lf 747680004334469142) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 69827377979483) (lf 8781596043866528170054) (lf 69827377979483) (lf 69827377979483)) (lf 8855355988668131672116)) (node (node (lf 120409073868947) (lf 693631315408535564) (lf 120409073868947) (lf 120409073868947)) (node (lf 8191291231262545068174) (lf 945840589646413850) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3440927) (lf 141296371826696)) (node (node (lf 101166412513416) (lf 693632411296284686) (lf 101166412513416) (lf 101166412513416)) (node (lf 14564384969) (lf 130849266237476) (lf 14564384969) (lf 14564384969)) (lf 3408249) (lf 141297579278362))) (node (node (node (lf 86321394720901) (lf 141303216980072) (lf 86321394720901) (lf 86321394720901)) (node (lf 138001528610971) (lf 7748380189865518874644) (lf 138001528610971) (lf 138001528610971)) (node (lf 1621357445551554600) (lf 137447141605418) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 8855220874082240544808)) (node (node (lf 1237015) (lf 1071931485487251464) (lf 1237015) (lf 1237015)) (node (lf 118761216090310) (lf 891795194289471510) (lf 118761216090310) (lf 118761216090310)) (node (lf 16980598973) (lf 1126030756914511976) (lf 16980598973) (lf 16980598973)) (lf 9372062984415078187066)) (node (node (lf 8117414157133615939732) (lf 9224119711366920847372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14027399313) (lf 84669375217690) (lf 14027399313) (lf 14027399313)) (lf 3277107) (lf 1157536164304470028)) (node (node (lf 12617883788) (lf 747675606824828942) (lf 12617883788) (lf 12617883788)) (node (lf 121510733373595) (lf 91264028852262) (lf 121510733373595) (lf 121510733373595)) (lf 9371648630159615164432) (lf 17247535140))) (node (node (node (lf 25840603766799) (lf 9224011622776840503304) (lf 25840603766799) (lf 25840603766799)) (node (lf 8523341855) (lf 909808493555908628) (lf 8523341855) (lf 8523341855)) (node (lf 1648379043718479918) (lf 945866977925742642) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 9298239969427482083368)) (node (node (lf 819742003801809042) (lf 1071931485487693832) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 59928551710733) (lf 9224281846451064619030) (lf 59928551710733) (lf 59928551710733)) (lf 3416479) (lf 9372026965513663807564)) (node (node (lf 270365) (lf 1071933684510507020) (lf 270365) (lf 270365)) (node (lf 12544200349672429731860) (lf 8781596019677272358938) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3342663) (lf 945844441963970574)) (node (node (lf 1071961176664227982) (lf 945833992576712718) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8389369947) (lf 909818389160558630) (lf 8389369947) (lf 8389369947)) (lf 9371864802941729341456) (lf 108862456250410))))) (node (node (node (node (node (lf 10000343173) (lf 141301337702442) (lf 10000343173) (lf 10000343173)) (node (lf 11879702701) (lf 891790796243107854) (lf 11879702701) (lf 11879702701)) (node (lf 8389369885) (lf 1125991174495567910) (lf 8389369885) (lf 8389369885)) (lf 7527046284777389129752)) (node (node (lf 95668115996815) (lf 7748299118475156291592) (lf 95668115996815) (lf 95668115996815)) (node (lf 17114325175) (lf 9224263830953043476500) (lf 17114325175) (lf 17114325175)) (node (lf 139654017433774) (lf 115455700910130) (lf 139654017433774) (lf 139654017433774)) (lf 9371729710346070769708)) (node (node (lf 1253401) (lf 639588115719241740) (lf 1253401) (lf 1253401)) (node (lf 114912724082829) (lf 1125982378402840598) (lf 114912724082829) (lf 114912724082829)) (lf 3178761) (lf 9372081014206750490710)) (node (node (lf 1319065) (lf 1125976880844406796) (lf 1319065) (lf 1319065)) (node (lf 14295916693) (lf 1125984577426128922) (lf 14295916693) (lf 14295916693)) (lf 3195219) (lf 1157562552718147598))) (node (node (node (lf 110512261243017) (lf 141304022384690) (lf 110512261243017) (lf 110512261243017)) (node (lf 1499191) (lf 945833994053369870) (lf 1499191) (lf 1499191)) (node (lf 14967070879) (lf 7248166954) (lf 14967070879) (lf 14967070879)) (lf 7379454319987958022172)) (node (node (lf 10403111059) (lf 74770146426888) (lf 10403111059) (lf 10403111059)) (node (lf 1515681) (lf 693636812966674454) (lf 1515681) (lf 1515681)) (node (lf 17114521783) (lf 1071972167417741380) (lf 17114521783) (lf 17114521783)) (lf 9372026947921477763116)) (node (node (lf 50029859676187) (lf 675616913275142156) (lf 50029859676187) (lf 50029859676187)) (node (lf 114912858267791) (lf 747682205102555162) (lf 114912858267791) (lf 114912858267791)) (lf 3293463) (lf 1157516372826439688)) (node (node (lf 1384489) (lf 666610812995141646) (lf 1384489) (lf 1384489)) (node (lf 118211661586583) (lf 4563812388) (lf 118211661586583) (lf 118211661586583)) (lf 3309933) (lf 88520752709654))) (node (node (node (lf 9814001136677396004876) (lf 1157540566511796298) (lf 9814001136677396004876) (lf 9814001136677396004876)) (node (lf 16711622839) (lf 693635711039127572) (lf 16711622839) (lf 16711622839)) (node (lf 1777873) (lf 945866977925742634) (lf 1777873) (lf 1777873)) (lf 7379508364282998194206)) (node (node (lf 117108525670547) (lf 945830694041763848) (lf 117108525670547) (lf 117108525670547)) (node (lf 117661570236615) (lf 8781397859094644441110) (lf 117661570236615) (lf 117661570236615)) (node (lf 69827243499579) (lf 8781596046065551425610) (lf 69827243499579) (lf 69827243499579)) (lf 8855337977568157040698)) (node (node (lf 1286173) (lf 909804095509135372) (lf 1286173) (lf 1286173)) (node (lf 7583965261) (lf 84666959151130) (lf 7583965261) (lf 7583965261)) (lf 3309861) (lf 1157509776025010188)) (node (node (lf 1342104577880981547) (lf 693632414920163342) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14564270233) (lf 1126008766681628708) (lf 14564270233) (lf 14564270233)) (lf 3187075) (lf 909815645750247450))) (node (node (node (lf 112711552966797) (lf 630578717978099720) (lf 112711552966797) (lf 112711552966797)) (node (lf 137451571470490) (lf 909808493555695636) (lf 137451571470490) (lf 137451571470490)) (node (lf 68726792233005) (lf 115454224400434) (lf 68726792233005) (lf 68726792233005)) (lf 9371783751342576058408)) (node (node (lf 1252030385236410391) (lf 1125974681821151240) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1663051) (lf 1071939182068645910) (lf 1663051) (lf 1663051)) (lf 2105473) (lf 8855392028460266979400)) (node (node (lf 86441664369572614550798358) (lf 945832893065019404) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 120410819158163) (lf 7748524308352129875994) (lf 120410819158163) (lf 120410819158163)) (lf 3178821) (lf 725160913396727822)) (node (node (lf 61026049810447) (lf 78068681359374) (lf 61026049810447) (lf 61026049810447)) (node (lf 138003676356811) (lf 91266713206822) (lf 138003676356811) (lf 138003676356811)) (lf 7527046280379342618640) (lf 141301337702436)))) (node (node (node (node (lf 22541666230281) (lf 137449758998570) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686289) (lf 78072573886478) (lf 11879686289) (lf 11879686289)) (node (lf 14832804045) (lf 7748542329347709157414) (lf 14832804045) (lf 14832804045)) (lf 7379535382582227583000)) (node (node (lf 1187857) (lf 7453160220494521352200) (lf 1187857) (lf 1187857)) (node (lf 499769) (lf 945837292588253204) (lf 499769) (lf 499769)) (node (lf 111225898279995991998988336) (lf 130849266532402) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 7527172396562072010796)) (node (node (lf 119307280507029) (lf 639588119879991308) (lf 119307280507029) (lf 119307280507029)) (node (lf 114362968260748) (lf 84665214205978) (lf 114362968260748) (lf 114362968260748)) (lf 3358987) (lf 9298276037806919712880)) (node (node (lf 160532187643941) (lf 9224263826554996965388) (lf 160532187643941) (lf 160532187643941)) (node (lf 48934106587207) (lf 91264028819492) (lf 48934106587207) (lf 48934106587207)) (lf 3318163) (lf 141297176576020))) (node (node (node (lf 900812294652502148) (lf 141300800766020) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 101717107859607) (lf 78072574181390) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966972575) (lf 111055641018410) (lf 14966972575) (lf 14966972575)) (lf 7379481341585722294300)) (node (node (lf 1220629) (lf 1125974681820889096) (lf 1220629) (lf 1220629)) (node (lf 2105505) (lf 82466190950422) (lf 2105505) (lf 2105505)) (node (lf 16644751542) (lf 1126030756914511940) (lf 16644751542) (lf 16644751542)) (lf 8855274920576303972398)) (node (node (lf 87421711769747) (lf 693631310845132812) (lf 87421711769747) (lf 87421711769747)) (node (lf 113813078204559) (lf 747682207518474266) (lf 113813078204559) (lf 113813078204559)) (lf 3490073) (lf 88519813398536)) (node (node (lf 57728185999397) (lf 9224038647673139658766) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430036119) (lf 6979731492) (lf 14430036119) (lf 14430036119)) (lf 3285391) (lf 945844442500841494))) (node (node (node (lf 5167521805) (lf 1157562556744679498) (lf 5167521805) (lf 5167521805)) (node (lf 16711622809) (lf 693635713455046676) (lf 16711622809) (lf 16711622809)) (node (lf 1712289) (lf 1126010965704917034) (lf 1712289) (lf 1712289)) (lf 9297996769550045495326)) (node (node (lf 117108525670533) (lf 1125974681820938248) (lf 117108525670533) (lf 117108525670533)) (node (lf 1646665) (lf 909809593067323414) (lf 1646665) (lf 1646665)) (node (lf 139654890217658) (lf 1126010965705162826) (lf 139654890217658) (lf 139654890217658)) (lf 9298077849736501100602)) (node (node (lf 85837127663781805736280076) (lf 747674506776330252) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14027448521) (lf 84669375070234) (lf 14027448521) (lf 14027448521)) (lf 3227943) (lf 88520081621004)) (node (node (lf 59926403964941) (lf 78068681310222) (lf 59926403964941) (lf 59926403964941)) (node (lf 67626072694859) (lf 1126010965704917028) (lf 67626072694859) (lf 67626072694859)) (lf 3441021) (lf 1157555956453589018))) (node (node (node (lf 918828892453732493) (lf 5682236760618164142088) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8389107757) (lf 1071938082556952596) (lf 8389107757) (lf 8389107757)) (node (lf 1639378441399271468) (lf 137447141310514) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 9371846801737359360040)) (node (node (lf 87421443301523) (lf 909801898499457032) (lf 87421443301523) (lf 87421443301523)) (node (lf 119860593524939) (lf 7453376400973216923670) (lf 119860593524939) (lf 119860593524939)) (lf 2105599) (lf 9372081006510169096264)) (node (node (lf 105014032031887) (lf 1125976880844193804) (lf 105014032031887) (lf 105014032031887)) (node (lf 119860996235410) (lf 9224263834251578359834) (lf 119860996235410) (lf 119860996235410)) (lf 3293509) (lf 88520215789582)) (node (node (lf 105015105872015) (lf 945833992576647182) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410684874907) (lf 891803990382493734) (lf 120410684874907) (lf 120410684874907)) (lf 7527172381168909221904) (lf 91270270189606)))) (node (node (node (node (lf 1188989886728896521) (lf 111061479538738) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3691421747) (lf 7748524301755060109326) (lf 3691421747) (lf 3691421747)) (node (lf 16980353181) (lf 8781596026274342125606) (lf 16980353181) (lf 16980353181)) (lf 8043681219631762702360)) (node (node (lf 114908697059465) (lf 693629112761401352) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564861) (lf 1125981278891212820) (lf 1564861) (lf 1564861)) (node (lf 1007699) (lf 1126030756914511922) (lf 1007699) (lf 1007699)) (lf 8855355984270085161004)) (node (node (lf 6789122479188201341064) (lf 666609713483513868) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1695823) (lf 909811792090529818) (lf 1695823) (lf 1695823)) (lf 3178773) (lf 141300800765985)) (node (node (lf 1324087980348211239) (lf 9224281840953506480140) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14564384979) (lf 4563746852) (lf 14564384979) (lf 14564384979)) (lf 3490145) (lf 88520618704916))) (node (node (node (lf 352269) (lf 17247830084) (lf 352269) (lf 352269)) (node (lf 12819292311) (lf 675621310784782356) (lf 12819292311) (lf 12819292311)) (node (lf 1827033) (lf 130849266237482) (lf 1827033) (lf 1827033)) (lf 7822320292945868685340)) (node (node (lf 46732801187861) (lf 7453232278088559411208) (lf 46732801187861) (lf 46732801187861)) (node (lf 178126521466949) (lf 945838390623109142) (lf 178126521466949) (lf 178126521466949)) (node (lf 2040025) (lf 9224281872839343685702) (lf 2040025) (lf 2040025)) (lf 8855355985369596788782)) (node (node (lf 120409073885339) (lf 7305604284502109274124) (lf 120409073885339) (lf 120409073885339)) (node (lf 131405532684431) (lf 84666959085594) (lf 131405532684431) (lf 131405532684431)) (lf 3490077) (lf 1157536164036034568)) (node (node (lf 828759099802173576) (lf 9224047654872394416142) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5973385241) (lf 111055641018404) (lf 5973385241) (lf 5973385241)) (lf 3457393) (lf 88521021095962))) (node (node (node (lf 42333143965709) (lf 1157555960211685458) (lf 42333143965709) (lf 42333143965709)) (node (lf 67623924949019) (lf 81366679322644) (lf 67623924949019) (lf 67623924949019)) (node (lf 62129453998121) (lf 1126015363751493674) (lf 62129453998121) (lf 62129453998121)) (lf 9298239963929923944478)) (node (node (lf 7822230218758660702340) (lf 945830694041829384) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 57729259970569) (lf 1071939182068580374) (lf 57729259970569) (lf 57729259970569)) (node (lf 14020102025499227422780) (lf 1071972167417954386) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 9150566947541339553850)) (node (node (lf 121506572230797) (lf 7748380185467472363532) (lf 121506572230797) (lf 121506572230797)) (node (lf 16174948557) (lf 891797393312874522) (lf 16174948557) (lf 16174948557)) (lf 3457325) (lf 141296639967244)) (node (node (lf 12617908397) (lf 78072305188878) (lf 12617908397) (lf 12617908397)) (node (lf 138003542139091) (lf 1126015363751493668) (lf 138003542139091) (lf 138003542139091)) (lf 3506559) (lf 17247322148))) (node (node (node (lf 2080514063) (lf 639585918440816648) (lf 2080514063) (lf 2080514063)) (node (lf 12685058221) (lf 81370840186900) (lf 12685058221) (lf 12685058221)) (node (lf 62129856700463) (lf 108858899480626) (lf 62129856700463) (lf 62129856700463)) (lf 8855401018067335692328)) (node (node (lf 118208171532435) (lf 945830695786921992) (lf 118208171532435) (lf 118208171532435)) (node (lf 1679437) (lf 909809595080851478) (lf 1679437) (lf 1679437)) (lf 3187075) (lf 9298140910026889052236)) (node (node (lf 8191210140627843104910) (lf 945832893065084940) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734814781461) (lf 8781559990880253329434) (lf 46734814781461) (lf 46734814781461)) (lf 3227975) (lf 88520216051726)) (node (node (lf 1071961176731410598) (lf 78069889384462) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8191345281055680184474) (lf 91266713272358) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9371846788543219826704) (lf 17247387690)))) (node (node (node (node (lf 92919001325701) (lf 17247830066) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538661834789) (lf 7748542316153569624078) (lf 33538661834789) (lf 33538661834789)) (node (lf 8523603999) (lf 108856349179946) (lf 8523603999) (lf 8523603999)) (lf 9298077831044803428376)) (node (node (lf 7674638256168252833928) (lf 693629116385280008) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1548465) (lf 693636809342795798) (lf 1548465) (lf 1548465)) (node (lf 2040021) (lf 111057922768964) (lf 2040021) (lf 2040021)) (lf 9298086849239174463532)) (node (node (lf 7969822190145161560200) (lf 666609717644263436) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 61028197523471) (lf 1071941381091786778) (lf 61028197523471) (lf 61028197523471)) (lf 3326229) (lf 725160912994074632)) (node (node (lf 100617059377319) (lf 1125976880844701708) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564384919) (lf 6979665956) (lf 14564384919) (lf 14564384919)) (lf 3309929) (lf 141297177165844))) (node (node (node (lf 614415) (lf 141300532576326) (lf 614415) (lf 614415)) (node (lf 8120639513) (lf 9224047658170929299476) (lf 8120639513) (lf 8120639513)) (node (lf 1810649) (lf 108858631045162) (lf 1810649) (lf 1810649)) (lf 9372080982320913285148)) (node (node (lf 86321931657363) (lf 74770146476040) (lf 86321931657363) (lf 86321931657363)) (node (lf 179225630408775) (lf 747680004871340054) (lf 179225630408775) (lf 179225630408775)) (node (lf 69827377979451) (lf 9224317901636362715206) (lf 69827377979451) (lf 69827377979451)) (lf 9298239976024551850036)) (node (node (lf 837756402579759250) (lf 693631315676971020) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8781650092566125297806) (lf 84669375004698) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3178789) (lf 725157614727577612)) (node (node (lf 828759099802173576) (lf 693632412504244238) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14564384921) (lf 137447141310500) (lf 14564384921) (lf 14564384921)) (lf 3424633) (lf 141297579343898))) (node (node (node (lf 112709673787525) (lf 141304022384744) (lf 112709673787525) (lf 112709673787525)) (node (lf 104466222637210) (lf 747678908983590932) (lf 104466222637210) (lf 104466222637210)) (node (lf 1621361843598065704) (lf 137447141638186) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 9150368779262130241576)) (node (node (lf 30238650343447) (lf 1125974681821003784) (lf 30238650343447) (lf 30238650343447)) (node (lf 972891882211819656) (lf 909809593067388950) (lf 972891882211819656) (lf 972891882211819656)) (lf 2089087) (lf 9372080998813587701818)) (node (node (lf 8117414157133615939724) (lf 76969169731596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728595) (lf 84669643653146) (lf 1728595) (lf 1728595)) (lf 3309875) (lf 945844441829752844)) (node (node (lf 103365905588364) (lf 747675608032788494) (lf 103365905588364) (lf 103365905588364)) (node (lf 138003542139035) (lf 891803990382428198) (lf 138003542139035) (lf 138003542139035)) (lf 7379409277394614468624) (lf 141300532297764))) (node (node (node (lf 43432789811215) (lf 5682263782215928414216) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325111) (lf 945837291111743508) (lf 12819325111) (lf 12819325111)) (node (lf 132507191861423) (lf 111057654333490) (lf 132507191861423) (lf 132507191861423)) (lf 9372026945722454507560)) (node (node (lf 963857191877664914) (lf 1125974681821446152) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 59928820162629) (lf 945838392099880982) (lf 59928820162629) (lf 59928820162629)) (lf 3449251) (lf 9372062994310682837068)) (node (node (lf 270361) (lf 1125976880844259340) (lf 270361) (lf 270361)) (node (lf 14564368595) (lf 9224317877447106904090) (lf 14564368595) (lf 14564368595)) (lf 3244363) (lf 88520216346638)) (node (node (lf 7583703087) (lf 78072305303566) (lf 7583703087) (lf 7583703087)) (node (lf 6241820749) (lf 945847186716393510) (lf 6241820749) (lf 6241820749)) (lf 7379400274593406222360) (lf 141300532297770))))))
set_option maxRecDepth 524288 in
private def p21850 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ce02c84f109e6112422182a905460e2c31e405989e213bc27987150182113422482bb00aa016411f82dd00121bbc0018453014a028418e883f10a61ecc1c9870680b3016413b8009015e012427884ef09ce110c21d82af05460a740018639014a02840ba85650d5218b4138817d080e054429b85030ba2135c25c826307f203ca2b2c6fd0aca126c3f381cd100d15963ec81cd0fed016602c823f057501662ee856509de113422182af055a0a8c0b085cb014e08fc010853300b2026c04f816b000613bc02c801b0c760e9c07f45338a66008231ec2250949172e22185dd05460abc0b085cb047e0abc151844302c2008433987650c7719cc42a879f09de1124221838b10720ddc31d805b0d45172e2ee856508760abc14e80ab047e0084339876510720bec42583ef0282172c0bc46218b3214da2b2ccf5053a0a8c13285648bd31f3c24587c88bbb0ab415181de8acb173c2c585648b9f13c427784ce8acb0a8c15681d5018213c427786df0aca1a322e5c32f05e917060548ce08b17162c2e0825704b21fda2e0c81104a6209a2c5c7bd0fa209543df40f389e213bc35486430d4a170434640cd818213cc27786dd08aa199a02cc0590bba016c2f4405980ae016431640c189de13d4079863d0546030422182af02c2346c27984f1019a033c25245338ce61d9227ec2a3053a098227bc271080e135c3ee85ca86cb0d941c540f381e6030411fc44d08860c52079c0c109ea13bc15682a30042077c353867300b61d92078c0070005030627884ef09ea1c4c279871101e61b0407880c10c4208fc1dc804909ce12d42de84fd0a66162c31e84f702a6000c05585ce8b1705fc20380b10b1513de0788443055e0a8c27b815c8b83049c68f40f381e61704226844905520a8c172800d044a13bc27984f50e22030431083b902fe139c057810c8b8303c4060802f0d3503ce07980af09de13d42798711018218841dc817f09ce0ab4154810d001a0702296c5c10a5919be22682af055a020c04e40f1855a0aa400281c1000a030407845cf89e613c422484430716129213bc0090146000a079c2a905460892078cd170d350306060827709de13cc07980f1095909de00180c388920abc1548009000a047a060c2ad05520a8c14e8277000a000c15782a90892046c27884f301860304252452f9a12053a086c23f096a04342e285990a5d16d627a84ef03e612122c9c83f10920c6442e458b84e2054229fc0a506d914e6372873110560b5441b4513903e126c429450189ea13bc28084530cfd140627a84ef0cde1baa27fc433012213642ca44f78c72000a26cc5010a250df62ea8538863b112421d80a501420ec215dc0af004213d427984f109de139c22684491042129410e8d3710721c643f5885b1a72210416e82d10dd21bb437586ef07fe0ed41a38455031e14fc27b85730576015434942bb840209bc26c85cb0b9e13f427f85930b6a162c219848f06fa0c741c882ba9a7334dc67486fc9a6f34dc01048218042208469bc0550ce534d627b853f031920861c386fc8e670ab4151806b03bd1bf642a849b10411b9639882d70dc919ce27a84f109de19cc37e87128dff348415a467f88b219fa009c68108a6004a337c4550cdd1bf623286a88ce713d427786728dcb0b4c41f469b89ea13cc27787110c4219fc37584590027004c39e467388c2119c353463989e613c406380c5094917f628a82b28b7f0adc28acd21031d141628285148acb118c68e40218042015615182ad03ad008627784f30dfe13c438084f50dfa0ab4154869b08c6216c22984550dca19cc0e08025004217f402a863900da346a14ac2950aca13fc2df84b48b9b0acc2dbcd21031914ae29985cd0a5501ce28085b680ab051c0e4846300aa01cc3b247318e661cc4168873c9a67029c0014d1b9a36000a698c2c11a5f0ad4696cceb0ae534ae2de8d298b9a172a693c2b71a4b15c42a481909a4733f40cd4d218a8e15be2c7856e9a3f130c3e84d1d90161d940e587ea9a37110c15782a302c2028c0af4d1982d6050268bc44d089200141724d158a96141e2e3850699f313c427784cd07e233d22a9c55319f20b02689c0ab00053446277842d08a1342e21d84ef1a15174e09980028b2310cc27085d30b211e3e0c2840d084611423abc7550eae0ac224ac4f509291e363c7878d0561343e24d89329a1b122c23e4d0b890a0d02684c4330a6617342c945978a06165c21945d38baa174a291c5c90a451f7627e85bd09691f6e3ee87db05611d263a58749056109de0c3811d08920ac2106c277041a0ac208bc187022d341e3fb87f5056109fe13f825e8f271e443c982b0823b061c08e4d05870e0dba258c4e30961340e2e685329a0313a4276846a8b47171c2d145258b5e14922bdc58f0af533fe0cc818f19fb33c42a544fb89f6154a67dc553058633e627d857c8b0f15ec2c785508aeb15d42e485868aff16ec2bf454989f615222c2cceb0b09145e2e385168b1316bc2c44cf78142000a67ac4f109de0a8c14e825f099d33ce16882be8ab31564678c5c70a7d15762d7855c99db33b44064cef8126022a676c0410f9d16062c7858099d7171c2b34ce989e613bc1d284a899cf01044054ce585f20ada671c5c90ae915562dd855489f3067427c854e99c30e9c1b8454d8b92153266fc3190585) (ReplayFast.packedGroup 6 0x113422183fd05da02ac18a805b055e10ec14e817905c6050403185d2819b0ff4176805b0c5a13c4277843b05460a740ba82650b16033401e88110f7a1ea40b284bc819b0ff431c82ed19da13cc27784ab0c5a0a74151826507fa0ccc27a844d1a161e1c3c081f5033e0332325c7b506661daa31cc3fd0eea0cbc3e7803b0f0512f6325864f097a19421fec62d05460a7431c826507fa18e429bc62d0b150ff602d843b053a18e40ba83fd09ea13bc226844908860ab4356853703f6022417a82f1062a024c02f800306d20b3416f85390d8a1b1a356c63907fa33b229bc5370d591b1636284730d91016e1d4805a8ea3075c034474b99d2215a371c4f509e21b8423186e28d430ab415181d70d411c2e1c682c08db7206467c849b108d1b5e24d88228cf30ebc16546659a3a19943eb81cf0e9519960e681d10ea1198e2e7884a8baf33a4423849b1031173e022880a8b1b06ac0cc44c38b9a1f5a22ac4fb0b41033622a80cd0986175a22ac4f509e613c42c684c3097a1b6436d84550cc91636278858d0b9e115433c84bf0cc5173e27984f10e1612fc36b45ab90ba0b4442141f589ea13bc156829d03ee07d4199848284bf0a8c14e85cf0b56097a3bccd2505651dd627a84ef065a120a3b0c1ab03351cf624d88148d6307a40cc413d827a000a357c0f502e91ab635684f509de1ac423986ae8e630afc286857c8d0f13d427786868e4f08e40d24719808a204238ac04510111316424883d05a220ba260c4c1098a004a343c6a108f21a1a350c40709ea13bc34e84750d411c4e168871185661c3669682be88a70684229870d0e21114e3e987e90fda1f5c0f284528e231c4439e81ab0e4d1c460d481b10fe51c36002802c8e1304bc0ba470788120fea380c08502ef0a240bb4027804e093408f46fd8eee1de422846ef87e202ac1b745a583c21692376c37319c91bae1b9836c8dd30fc405583708dcb1d843af82b08dbf27dc16988748913122422e46dd844e066a369c2d3113d1b4657182d115b51b3e1a882c88d970b5c34046c386e60dba360c06b040e09e40eb46b989aa137c26646b5814a0e141b743e387ae0f8c22846b3849a06e2354ccf10d451a9e245845c8d4b05040c2815708a11a8e0d4818c8d370bdc23646958a4603b2346c1e303391a260e681908d0b135423445d585aa0b022e5c2d71131105e12d825d056109ee20b827b01b516f62de8d2909ad17260e685ae8b8f0b4c16045bb86a2084c24a45b985f20ddc15b45af836206322d2c227034916761c683170599166e0f981a089b7136c268458f834e158e0f081a085c702ac17144f78142172a274c4e909ed0436275810c82c313b40b0420d849208320a7c17d029d05360be814c82a305f40a844b589d612d2048c1810121042e0bf810a89af13a426b45618ac61582294c5630a51147e2b1851e8a1b158c28645278b1e149a28ec58f0a39142e2c7850a8aaf16e42ab40478baa011a28dc5af0a3516562dd85a48a1f17242ce45098b921422219c5c70b3510662ca8432808f143c02343fd89ea13bc24143d389d2106425e83fd07a5059e0bd816682d305ec0b440f3830203ca04fc189013d02760c4809c82bb06140ae409b8312026a0adc18502b5057e0c2815e82f3060c0bc4175830605d2249c4f50925124627a8490823f061c08f4119830e046208dc187023505de0c1817689cb13bc272468382d6022214cc337059907f6049806c83f307e414c81fc8d030be4159467f99c6150233dcd2d0581159e2b985c70ace0ada339c2d10ccf34bc15f465f892e211a32ec2d504c516ae27884ef0b5518fe27984ef095612a4113838d0a0118f6157844d055a0274002809a8c7706b40cd463987de0bd2316c4f109de0fb426645cb8006032c07f445389e6114a2d5c3f30999114e2d585cb0cbe114c32d45d789e613bc060870d08aa19ea2ccc44308760fec05583f48b1b13d427880c10e1212fc36a44e18b5a15da1e9c3d309c216342cc85d68b5b16ec2d646298a9a15a2311c4610041178e413849b10b116ae27a84f30b5517763c384990ee9172e22a84570d6916ae35c865d08b21aca2b2c0a702d604122a9c0a702d6051229bc40709ea13bc36884750da513e627c85ac8a6705ac04645038b9216aa280ccfb0339131e1c682c28987131c2618012891f13c401086cf097a1b2a23cc68508e61a0a02bc6890c52015c2f1447785a20aca203c47908ee03021a5c02109ea13c437884730d2a118c37942e3828a0dc4215817885c30b8422382e283ff0d54205845082c307fc24740db830a058206ac0db0002035218ec3bd08520d3c22842bb814a3412131c553033508162db82b481e708141a5809080b713bc27984a880b30014001401389e213bc00980550d51004e27784f104c6128c361805b002603cc02c82af08860a8c15d831d1a26057215dc4f109de13cc38a844d08920ab415481c105ca1a0428082ba863b016c00981c900d213c4277863f04c6128c361805909e61c54060831d0dde114c3f4879d031602c434080230c450c7627884ef09e61c54060802504c61a0425184550d860aee0c587e880b7016427884ef055e110c15185dd047e058435487010a66016c31f401389e213bc279871501820ab41548d170186001437786230382004a131c2a300b20aa427884f30c79)) (q (ReplayFast.packedGroup 6 0x120c242866f089a015c221830b09e2112430f85fb0023004417286e2826f1cac15182ad03ae179c3038011001e130a010c44d00ae110c06081df061604f40018d13026e201c40884fd0b320f3c01041df827a015c226844308760a8c14e8cf50f7a20441fd826507a20c2c010c4f100421bdc25f848e827b202c17c87fa826f13c427784cd099e33d409b807081830a7427780c1008a0a8c15482ad09e233d468384cd07e2126c40340c18182015c22684430622077c09e871883bf0a8c15681df09e2199434c413d80ae1134221831109760082060c2ad05520a8c14e80c105fa1d5c17c80c190720bec3b24055839a0be42e6401380aa015c06088031096213422684430fc607340fe830b00ae0304425884d00260ab415488490382122c066823d027a1d720fec44d08760ab414e833f03f61a1a09ec05710960c0c41740cd800a07f2060c5cf01821fb4066883a818304f424580c0827b1fa406688368183004c15682a9089a015c221830b00aa070427a843b05460a74060823d05f20bf43ed87fb0eae073400281fd067e07ec3508478819b113402b844306160be427984f1027a129410e80cd0042004c0d384ef031e151c2a185810b2a08fc245847305d60f3426084cd10bd08fe11e81c908d904f600981a706e604f43f6880d039a16dc672413d80aa0be4226805708860c2c09e823d80260ab415481c100ae13d4226843b053a1a5c332800503fa0cfc0fd834b080e1ada09ec48b0e29004e066825f0026122c38a813c802704f4226805708860c2c00982af04be13d427984ef055a0a8c2548ce9047e0be40eb85130df219c4378869708b20b14371413d855e015c2eb4013819a015c27a84f1089a110c1858013004204f423986fa8027113402b844306160334009831b062e0abc12f844908760ab415482a3053a0be417e86fd0eae0b2468b82cd05ca000c049806d01121ccc07b8708827b033412f844d00ae110c18582e300260c5c15784f50ce20b24167813d008a1f5a09ec44d00ae110c18584f509e61be406082ad054604f415981d70ff6073434b413d847a15ac2ca846d097609bc0c586bd09461bd420083b509ae34ac25a4013819a0c5c157825f00ae13d427887170fc604f40098473083a19f416482cf105e13d4278844d00ae110c18586fb05fe0c04279870f047a0f4c1b984a3056a1afc2b5818b0b2a11aa1e9c4f109e613d438784e70e0a0ed42cb85c5096904f612f80cd00ae1134221830b027a0b8e2398622827b030402b87e3089a110c1858317055e097c27a884905c6119c0e886710eba06c439b800502790b8e15682a303ae015c060882f089a110c18582af04be13d434b83030eba0b2468b813d80ae13c42778443087612ec42784cd099e33a409e83f6855f097c02b80cd09ea113422482ad0546075c17183d307fa07341578057008a0ff640183190ffd0f4e3f183190fbd0b8e15182ad03ae015c226843b0676097c27a84f108860b8c34f870308ca0c2c37942e385460ab40eb8057089a10ec19d825f019a110c1e9846705c50f4e15182ad03ae015c226843b0676097c06684f508861a7423082e386160d2a157c2dd0b261314245869084bf015c331423f99d21cf441941f582a601c2066c86100ae2134226844310760c2c17c80cd0dae1d2a066c83b10c2113422482ad05460b742d581d70dc61a3a02bc0cd00ad076e10e805b8012054c05180d880af016c02b8499103905960f0808c82bf165423640cd892e016e02b825f0bc5015e02b805b19ce1f3202dc05707fa0c5c1f780ab055e03341b8836f05ee0cbc1c68373108220e42b382c280af18b4151829d00b6058c0fa8056810306a4131405780ae020424587c909160104404408180b6058c1fe862d05460a74171826501020bb40af816305c614da0afc4f509e20ab415186d90d9a119c0eb868a8103058c17180c104fa18b414e82a304ca0d7c173858b018213d427886d907a61b5202dc05708e20ff402d84f5089a112421d82ad05520a740af816503b611d40bc81750102021419782af1a2608fc00282df038214e4229866c88eb18b4151829d03ea13d4278865705460a7413287d1097e19320edc15f00ae11c42f4816500ae11d424581db05c718b4151829d03eb0fbc05581f483b7015c23883fd00b61134224843b055a0aa414e817902ea0204042832f055e344c11f8065000a0b7c40487e903820734229865882cb0ff402d84ef089a112421d829d0182004c2308463004205940bc8175065e344c11f8065000a0b7c29c869282cb0304009846309de0ab415181d70c85057e02d862d09de10ec151829d024205d4132815f0b1619420afc62d053a0a8c090826500b610ec0ba805709ea057c2c5864c82bf0a74151812104ca10ec0ba84f10916057c40482590976193a0afc041102103360b282ae80af12f402b82e3019a0abc03a815f09e613bc00183690951057e22182ad0546002431e815d0137075c0374057819a0abc31682a3053a12f4132858b055a0a8c0ed844d00ea026c221815f00761f343a387bd039e015a25ec62d019a0abc1fe8ced06661772171c0cd05e50abe1f782f2819b0ff402d862d09e613bc17b82ed019a02ac1b8836f071a0dcc0b280750666192c41d84ab044e0abc0b182b70d2a15a2157c2a3053a07d6130814482cb) (q (ReplayFast.packedGroup 6 0x24002807f01ca02c405982b50ae215240c881c900de04940078189030606140ca871d01121ca402080450e461cd41768140832b00f439440e58002004c0048005024a003c03f82a7030a0a84072872c824b01fc1538183030a0a8415581870a52189431381b7024a067c07e863301be08940c2863104421eaa092c1850306189403f82a703120a84043862f00fa1dcc072c225044218c203fc2a70312060c0c282ab030e1c94084800f0f4a03f403f86250c4e06dc0cf808701ca18ba03fc18703061c9408487a501fa003c1538189055602c403f86610c8e06dc0cf80870d56039603e876e80ff0a9c1508224802706240c180130bbe0614312819701ca192403f82bd0c82067c322808700f21cfa018c187030614da009c001030606140098251027e04b43a24013824a01fc3aa8189030a00c42ed80e501661d4c27980130abd00c6092807f0eaa0a9c15082ab053613f415e80310e9a065c2788227032a14542a5403180fe0af40928755054e062415082ab0536061c0df871b00621d2429484ef033e13c20dfc12509ea01fc0008183030e04243a180ff071a14aa092c4f500fe00040c181870e82001c38d81bf032e04940ea85350e8614de11c80fc8a6b038429541d58e82001c38d81bf01ca07543a9829b05560a9c15087490436156c2848535002d0756003871b0eaa06140c3821d01aa0dcc0ea84610569075614d82ab054e0a843a48189031607542f244f5854e062415082ab0536061c27a81a700621c6c3a4853583621d8a27acce30ae601fc3aa82a705420aac14d84f50e8214563a480b599d633c415a80b5031d13d615382a105560a6c27a874889e702c410d42bd8312061c0d3800f00621c6a03fc755000206240c18185030e17642ff8601032e039430682390e860af41c682cb0eb20e4c3af836d06e634bc15f818903060c5c03f80890e7d0af607580770a4a1cfc2bc82bc824b00040c1818504a2049409f874481cb065c11380e5034e068a072c001030e060c11380fd0e861d54153818905420aac14d87490a2a1c6c00387410a52176430084f301ca18541b28613016e063c2a08ce30a5701dc15e873e8a5302cc05881fc8a2b1d5414d82ab054e0a843a48001030e060c11380fd0e86003400584f519c6142400c80e3057a144e39f803d0e9d0af60c4818301120c5c3a782bd008a1d64197875a89eb06140c385410ad2144a0cbc75500020a9c0c4818305420aac14d81870e9a065c018871b09ea1d043a481a90bc2190430184fd0a2a065411380df01fa1d0a28ac185030e15442a5856f19e2144e15a818f06e6087406a44fd8312060c27e44f58312061c0cb8031015e002a1b2c44b088a0d92279c1870306180400081850282185c0938744832f1d340008183030e13cc3a08197044e03f43a1822d0ea5065e0d381890306061c27a85d90c02065c27ec1e100fa021c39f41978eaa0a9c15082ab05361d240cb85510a9615bc67882b5016e063a27ac1a70eaa0a9c15082ab053602cc05881fd0e9113ce15382ab000e06da0dfc00d054e06240c282ab030e176c2ff800f0c4e13bc0df84f1830e06142ff81830c4a000407e863301be1d0a277c185030618940c485db010e18bc03e873e89cf0fbc17683e3076101460c48185009e01442ed44cf848a068a262c8e311ea0b444754241849209040d141dd82d6154c053813f081a036a0ecc1d9053e0772261c02f00520ef41ae82a289830c7c67941bf833e06fa25fc3c107760b2a249c1ef010e0a140d243e3865e0bc21adc35b0d9e124a105c20b07c60d6c16444bd8156308a25dc33305e1125611981a4891f0d4424842e585ca0b2a23fc48708f3082c24a447585920b340ffc42103fd11ce245846c88d7105406d446785ae0aca1adc35b0925118e0f981a488c3114c00b445998ea0b4c6344313875e0402187c31308820c3a229c50d0ae1114616982b2889b093407e444982120062221c3d108bd10ee211842906e110c61f6837083ff0ef40ff441d885e10c4243441785ee0ada203c261027d10060d481990d52152a1fec57319d60aca1fbc49b0fe90f8e1a8847f0416124a1e9c2d108ba0afc1e8c57b0b3d0e1607682c30a5215f21a5c3bb067f10a4151433d89c612a218ec485090e16ec0d0431b8002338c284854d058200640cd838d020e089c080431181260014066806b04f2057217ec0a907520db2127c3c9049e047a171c3bd078e0402068c00901a1092e295810a841f0fb417940d98816103c1b7407180e201ac107809c81a710fc0ac838501b2034c125811c8023004435242b180220f8a157c011082d07fe00881fe855b004418e42a980221e3a106c01104190a8e008845084d30044158426784ce0a5c134429d800a04440604265879a097e18b82f4847f0bdc18b82f0847b0c5c15f41fd8a2a0ad20efc239034504f61d782cc826f107c13e8590818702ac1f881408183024c015405789b214d2010c0051a25004e2b782b48023004402b84ef09e20304267884f002633a432f401380ae004427a84ef002612140f08483062e113421d80210679030600880570db613f2010c5b5107a18fc3f84011808a03043fd844d00ae110c185813d101613d42778013090a120c22482ad0546075c0108005018619bc395813703be118c30e80110bf1077e27784f50026) (ReplayFast.packedGroup 6 0x11340d141f183e206941438486882f138c266440f836a068a08dc24502351026035827900d9101e1a98340880b10a41a0440389c612aa1ffc32d07ef0bd423a82f0878f07942c643b7835200621d8c1e513dd0e2e204840f05e50df616882c086cb14342d0432386460d2e18382f0869315cc1604305820e0062172c39906d90b7e1f6820f01b20bd215ec40905450aae31482b4854f07842c642a583560b440fe42a1882e0bca14dc2d3035207f2147c309054505ee0ff82f4826f05ec09b426d881e09b2069c00901a504360bf810c851b028407841bd800a34ca060c005018106ee0de82a5037507d600481f481f70a1407d4027878e009a145c2d7056909f6126811a84e30be4389426d8716111c18a424b856a0acc1ff8304840716b42a741d7874a0dc20eac33305e906fe01e876c81bf1f04225844f01be003e16f800e836f0a8415581d6833f0fb4107836b081e12fc151419785560a840c281890ea1065620584da830f0544172416983ce11f207dc0fb085605d20b3c23908c50546165834f0599053e08c83bf07860daa09fc2f3069a0bd2095c2d7036216bc22e81258a1e1502085c0011a3103961bb866681c702ac1f7837081b30d3406c837106960dba03cc51b0a89014603c805107ee011424d881680a30f3403c810b05da038c0288037006a0392028c31703120614095838d0726049415c844b0306113c0c3800101fe1d0c3d6800505be1c84169805082570ae422582a70542113c155829b025604fc3ab800505be1cbc02882d5106904fe15c844b089e04fc004800505be0144169871f06ee0536161857506c504fe15c844b089e0b743b182d100a104ae0c48185024b01ac24d875281c704ac07180b7024904ae08582ed0312061404dc2a10556026a085c0e10215049e2718482824b1ff401b8758824706240c380050055042e03c810b0ee201043b6849707e61e12085c079007600f4072c7bb07e6125c40740e381c6144a028c051001d038e01b80330ee103860c48183011101460c4818500a217bc0258634816f06240c180b3865e0222058ccfd031901fe16981a90b9901f60c48183030a0004059407980f201fc03e80b7008200dc05882a705420aac14d86e507de1d12058c2a1055602c206fc7c305a61c8a05bc07f00fa01e415082ab100a0fbc3dd80350e9e02c60eb818903060614058806e816701ac058c2ed011101fe03c803b007a1eec1f7880480fb01e43be877107de01043b6407983060614150829b00ee01f40228079100901f60c1818505420a6c42280798156030c203407780ee200402087c680ef010c02287ba806300c402bc045006e1d6a018c74f00722002009c7fd05a61ca2007c189030a061c00785db0bb2004c05980b10be2128c2f540138312060c00785df030e17640c285db00260024000803100ee0d9402b85f10f12100c1db80fd00f201f403f8167083e129c2fb407f8312060c2ef81850246176a03ec53b0a7a340c2968151051e042a03cc28b051a092c0a840778312060c2ef81850bb605042fa81270f15015e0c28189001e176c0098009000200c41b285f10806060c2ef81870bb2037c2f68123029a14c41be8057094e17dc20f827d02d1015e009800900fd00c60c481830bbe061c2ec80ff0be603843c4400f8002004c00480050062015c0078183030a01e403b81410caa04ac3c540798002004c00480050062015c0078183030a01dc0a081230f15003e38f800f054e060c0c282ab030e189431381b700f2067c07e863301be1e2203cc185030618940c4808700fa18ba03bc01300120014018871f00ae003c15382ab0002060c03b8641036e112c21e82a70312060c15082ab0536061c03c819f01fa19243c480e30ca601fc3b380890f260104022878b09ce1e6203fc03d0f2101e60c48183010e191403c876680ef1e5c15082a705560a6c3c6818903060614227844500ee1d9c044807f0b9a072403782ed061501fe0c4818505420aac17b809a80af060c0c281870bfe1804091805680fb01f43b34057830a004c00480310002060c3c5814100ae0fbc3cc80450f21015e00081850306004c00480310f1604fc0a081870bfe112c21e84450716184c201814d0c42174403f805707e901fe25c84cb0c3609c426b40578062061400980090f3600040c1878b02820fcc24b87a08063004c0048001089610f40c48183030a113c2228187006217fc30080770246015c03f86fd0f82039404487ad0ff2011441683ef065e20c441483b10726185202bc187030600c430081850bfe004c09180090002015c3db8141024a184c1bb80b70fc904960c181850282112c222838b016f0fbc3f080450fa9015e0c38183006218040c285ff0026048c00280090002112c22280570e4605040928613016e0e2a092c3770e7202de1f78735008a1ca202bc187030600c430081850bfe004c091807700120a9c15080b7056a15a42b885090a3e006405d820304da062c30280650c2210141a4814f00ae0242072c187030a17fc1538183054203fc1b28613016f02dc112860880ff061c0c18601030a17fc0a08617024e1f02018c013000a00240008183030e01fc3978109001e1eb407f80fd044e00c41c6872f02121eb422582a7030a111415587ef036e098c313882901660e9c1c5866a80ff004c0c481850002)))) (q (q (ReplayFast.packedGroup 6 0x16b45c882a98ac63432125c2f106660c5c000809300d6019c05f80a500522f545e88bd3034e122c1e940e9857e15cc2838cf1002e005424081a70362068452f8109158903166458c890a6a321a048c23d05e20ccc18b8091018a126c5d38c6911a231b429a8c6a812308f41788333064a124418b82f305ce012406282e10552126c24b80e91926236c646847503621c4c15f83d30ae60d1c246850719d6092c00b85830a0a0242074c2f1062e0bcc07482d3057e15cc1568c9107e617fe5a7830180823092156c1b109e903a61788333064a0c5c179842300fa237446c88df09160b441ed86e105460c041d982ad015e0284446839301d10ab6178831701ca220a154c49b092e2ed41f981599622031e0208b94818b0d7c178832505e6108c03e8001012617ac0358067018a02fc0ac80c7055203041fc82ad078a129426484a88a6b0b540d883d1857e0f4435344c3847212ba240c00103521a8c29a801688eb0b4c46d423d80561dec4fc823d142e11d418483070932180450e4475805627e411e8a17041e0d4e24c8a1c847b00ac24d89f8813b0b5c0d885cc80e3005c29a85ae80db11d4236402b805601b44e889f7141a282c24c80a9014a284c4d9848113560fb443b82f5062e1772036c02b00da029413b842a80db00ac240823d00c100ae24d89cf13ee27fc50082d100da02844d884f10ae633ac27a847703620bdc015887480db1204036806180020bcc178806706a60274038829f026a0182240c02b060e0c24036823d141627dc3bb84990c02284a11ec2f7047a17fc30284c3090211dc2b88549031e069c0d582ed07da0fcc4f181df015918161838309144e1dfc300c3ed05ea0e541b5849f06fe344425445ff85ee17fc23b85710a92180424c89af146608840c881cd13e918064fe80ab137a01044f345ff93fe17de24c8a30847b27544e789d709320b444ec82b307da15a417a8ce30479120611084811359130e4fe848187da0bb617a80f9862e1c4a036c30706120bdc03682f5062e126c4ff871313ed01b617b82ed092e126c2fa89cf0ee627fc50089a913ee0f9c23f82a305a211dc1bb8a03076615a42b585710a1e165428f818a805701b4052827708560bc4179842300da00ac1a080a1062e000424d85f5139e1dcc4ff8a0113ee26c41ed8137054615cc08a84b709ea0cf40d384c28057000404c802b017e01aa036c06d01f2282c4fb820f0932284a07cc06d05e20bcc211806706a60d040c483170bee17fc15180f9041e0da43008499146228cc16884b70952120415f857309ea069c0d581a113c9180618b89ff14020b4415f8573096e12a427a8481034e06ac0d089dc81f327f424c80f9145917fe1ea83db0bf727f42fcc499145917de4ea89cf041e100e24c89d880db0bc4179842300ce0d4c1a0806d06be17d407cc3f3096e100c05680f9067901b617982f100ce0d4c0c484230bed019e00085eb00da01ac13c80668bef0a8c1ed85f5892e126c502402b800202641a7802a8be70ddc11085be8bdf126c5d4453786ee14da03cc079017517b6176813b011117ae00082f3026a01aa2f4c2ed0b5513ce54488ed15ea330c64d8cc503620b542b385090a1615042b4859f0b5e13cc15945e7808a2a722f2c3770569178e16985e186ee144a21cc51b087210dc16e827d8126000413e45df85a60afa2eec2d50e62159a2edc093000211041a6830b087e10d416e81f303da0304359802c84fb030413e802c8883024c00086c1019910d621a8441067517660208c3c8baf109c212808d08f2120a2e9cad118a2231c23b84530acd17460208c308b8b171416882bf0ae633c40208b7b0b9222720afc15f0ad5173e62885c580822de22ddcb7d00823152101c47d040616322dbc08f012623d41698109002916d60208c2c8b57024c28d84270111166615680c08b2f29240208a648a53122c294459389160734095459186ee06c408482d70516114c00c445788da115c0c6458b8916073423644e980822ab223fc4e308fe049a0c5c48b0d4e11b4234845b035e062c27480bc8b0b0adc2c283628b03298c0208a468aeb2d7c0208c348ab7122c23d84df0ab5159e16a855f836211222adc2f3099a0bdc342453d987201045b1453b96c2010461b42ff96ba0104619413787260b0a086ca51008229b2074c2c30ae633ac23b82d10af214942bb85ad086613d417f81b10916116c23d84eb021a04dc074453994a6010453745378726053229ac1c9011e01b2150c1b1002d0536161814d0ae60f3467582a08a632c64296c041173914a617982f7056e15a42b585030b2a14a2295cb1300822e5a294c47b0d7211a228dc09319de02241448174854f0a9c243415d89160b4435383d30b3e0c5c2b7815d05e114560d386a68a270ad469684f089fb26fc02089e889eb0b446788ceb0866063423b84f388ca1172278c393058113be1bb84e7872610361688d3082bb0bdc23b406782ba019c206406182ba0184206c40d05e5136e034806d082a057226bc045008626ea190c28f05460c8417844cb85ea0bc4210840b07f112fe195828e895706140c48068894f142c2a3446f832211bc23ac5950a85113633f82be8857271420fc04113dd0a3e183828e880b0da417a813f08090e561b4839705e60c24143433f872a12fc1b6428785ea04fc19f422f845e) (q (ReplayFast.packedGroup 6 0x3e411e833305ea02441fc850d07da14dc29e856380822c4229ec49900822c8229bcb950a6312645d2450d80fa14c2282c04116310fe603e82b901f208f419982f5012202ac1f98374878b010458d4091857203e411e833305ea0f1404883f9015202942d585050a1a092429ac26f0a92010429a450d983a147c286826e8a6b2d442e488968a3f29845648567117d141615c80f9047a024419982f507f202a42d583ed014a0f1404182f7093214f423b85690ae214242a484c900822e1c2e488a287f3024415c80f9047a0c8c19982f50bae020c184847f07f102461e282b901f208f419982f5010601f405580a3014e0fcc09d8091011a07840f9848304de0d9a264cad914e2159c46744838a1a13ec2c68ac314ba159c45c43c5857203e411e833305ea0c8c03e83c509321204241848d87da31740208b82890711fc176448181560fcc17643c5990e30940558041169d04de01e8b9c81f301f419183c508ea03e409b4479807a307209bc03b007a2cd207cc07d0646126409b82ad007600f45a2820f08fe0bdc07c44758076109e01e8b3e878b02ac1d983c507fb00f461143c5815612641e283d1807a30c21e2c0ab007a315c23f83f3062e0bcc17b8712876700f46284375975a12645eb436980762d1a1b3cc67093232a2176cc8709323352156c03b055300f459e42a1871a0daa137c2d10afa15c4132c2bf047e11da125c37f06d5090e17b82ec826f00ec01e8b3680fb125c24d807d18de2e9c6348c6b183a07341218c6d0916092405383f315b60bd4179831705ee04dc23685a30ae509260208b468487126c03e8c1d092e31bc15c832308fe0ccc01e802a83db12cc22f418b84421a220aec22d0ec1048e10881c081cb024c01440bf99c604da03ec0bf05e2048c15c807d062e0394168815d0316029c01d849b169d062e24d8ae282470ae403e803b02ba062c13b80a10245062e0ae849b02cb28e40538a4482bb02fc17883170a6e0ae403e803b01ba02fc17982b900fa0d7c01e849b092e053413b8b34829b02b41f98a7a81df0e4c077412389362a7a07ac3fd09e103be0a682650b0903a611881a4817f02fc15c807d01d2126c16886d1014e00ec5a740e985ee126c1c980dd05a200ec5a780a3049629dc18b837705ea0f342c240bf893602fc18382b900fa03a41bb8667007a125c18b824281d302fc18382f7057201f41598569092e00ec67184f1057e0c5c17a80e901de09dc23f8aac81df28d41f98a3e81d30284053847f14a902fe15c807d05ee02fc168849b191e0c7c01d8b4f0146029c12540bf856615a401d8ce309e20afc18f849b011f2d4c0538ae680fb020c11e80bf02ba048c24d82f500fa0bdc07782b30ad21424074828f084e0f9c044808f0126125c46f82a1192103a6159856919c613c42a682f5079a03a41248c8d15ca0ddc2c2838d096e12bc11382390ec22fda074c3b3056615a467184f10ae2147c2b585950a1e153417a83cd092e07b40c58585071a03a40d78ae3096e12bc11380f502ca06720d7c1ab0d4d062e159856b0b2a15a4287837706ea062c57180a114ed062e24586a708b611a423681af096a09bc2de40e9892e0ecc1c6836101d2122c353818b08da069c0e682a9034608e456442a9957e028452d40e997ea03a457141ed991e2b9c1cf84b7055212bc0d586dc81df0b3c16982d111b2024c67780c1011217b4144842701de05d2091c2f7062e048c0f6871082470c5c17b81230e210aa657380e917f1048e1988317059e0304091828f053a045424d824b85a21b4429b8a7682bb0d7c18382f7066602440f682b30ad215c4671854909e2126c24b82430496057423f8c9482bb17240e686a302b9092e23f88de849329e40508ae4848711fc61541ed85a60b440dcc49b11b105765fa816715c503861698710817f020c17b823d017e038207bc70d08a1038624d8baf114e2e5416884510ad201046718b1109e2029c55840bf812602fc17a80e1011217b421385e9051e03dc07a829d078a12ba074c4b7098502fe05f831705ee1c4205fc2d109362eba048c093060e0c24000833305ea038467785d70bda11e40f981ed051e17a41fc8483053a044426483c1078a00a425282490371020e11e82f1062e0ccc048807102ba02fc12180a9014a083c033808f0106092c07482d518d21264655424b91a21264473424391c6328c6538535194902fe1788333062e0004049806b00ce02fc05280c10052328c6538ca5059e069c1e8415d97722e9c10780c589322efa038c2f106660c5c12582ad00e202a4052820f00ce023c04180c505a603a2062c2f1062e0314168815d057d07060d081a5048607020aec2d10ae633c4219815d055213d40c7822111110aa60d381ab0342126445e415d91ba236c35381a70356068445940c591b2126447f407185e20ccc18b82f30002057416980c5057e15cc2838cf1055206c403842a9893233541f985c518a105761788333062e23dc47c84c511ea0afc0ae8577034e06ac2d682a911710ab617883170002024c066806b00ce072405f80c100520b3c0d3844d0319092e1788333064a0c5c179842300fa092c17082ad014a083c1b4836707aa019c151808f08ea0b4c15f85730a0e005408384b7079511d64538499115d0ab65ea88ad17a22f4c169848b057e0f4c2bb81a7035a) (ReplayFast.packedGroup 6 0xfc17c84d708ee1c4c24d8569062e2cf428480a9014a2a7452184390ace22520a6c14d014e028c055802b093612646238a6918ae00fc17c82710ba627bc18b831919de3154220847f06ae049a0a6c0ab0097126c6284047806e0432015c0470156012c015814d006e0104497414d809600ac0a680351285053602380ab00962c3a023c02b008e012c4a48037008e012c5ce40679602029c5bd404b809600dc033804b008e00ac020814c80cf012c01580670156060401b804112690606025803700ce02ac025802b008212640c040678096011c015806704db00dc4c04067809600dc02580470056266403385470082266c0c5893b014624720adcae1014e2d3203dc07b01460284552407b947a029c526404b82b602ac02582a100f609b2156c42f02e90a86136815b00960294055802b093200d45238b630442083c1f68b5f05ea04fc0e88317062a06441c5854106d6338c263426d809600ac4b04265862e131a11ec15d0356152c678809882b7012c0238c308097056c11e80ab009600d459a423d808e308a0adc0470932056c132857b0ade019c01a8c51015608f45c1426582b6151c13280ab014a00d45218221032207445a042658a8e056c0238035029629a4110819103a2314a0adc499008e00ac0ad857b0ade019c4cc899f047b083c1f682f705ea0adc18b837305420b0a0adc4990056151c2d385b102b602ac0528181047a02640d38969035600ec4b5890712de253c2cd824b12d908f6490820f07da090c48f41819282083c1f682431279056e023802b12cd053649980ab12ed052e05280f381462cf2023c0f3008e126c0158135806e25c2058c1ab01621632079c04701df126c60e407b806a2d1a023c49b0056011c050807b124e00dc564407b8936011c05180f3005603bc086404780f60d7c01b804680f700ac1af849b00f6011c49380a7021b0104499407b86be01ec015849b123213bc4bc40f3809603be07982d109e215cc6758477006a0c0c5a8404b8056257a023c49b008e01ec0778377005604341688667062e0bd4178840b026a09b418a835506b218dc02585f0826b04d40ad410d95c6029c079c035169d03be51c80a7006a291203dc49b00f60ddc2f082d1191a0c0c077407b81ba126c53b82d109e215cc24b8ceb08ee0bdc0a682f2808f126c015891912f20b441bb82b50ad2338c01582e70cce0b0418b838f07220bd4178826d08160c541a1835506b20d5c2f886e7030201ec27680f30a22136402384190242052c0ad863681f307cc18e409189c60c72041c30308ed01f62d582f480cf0b442bd856f04c901862ac821a805700ac03e80ab0a56024403e8067060e124417b80ab0002065c01582b901060b44030823d07f211dc2b4856b0a06165407c810d163a01045d0410d814a0ae417080a90156122c086824b04ce14f45da86c704b22c42125c3ed05ea053e18b855a821b0ae41708aaf14ae14dc45283ed0212053c30c40f99746010458f408381560f145cf407d805601f45ce8bb9175a2f44041807d0a09020e168807d057200f404182f708ee15a467182bf09320c5c5eb807187e60bd2030c24b015600ec58f402b81220ae400080f900c202ac05480a500ce065c01583f905c2043429d85810aea01c45a3825d80823072038c48b00e22b2c46081b105aa159c1b2845c821b019c183849105ee029405480ab05a211dc2b4856b0ae2142428785950a920ab412e810d013206c41b488a10082232a1b4c2210002065c05280a90916062c35d84990992128c1f6839506d50436086848b0d4e11b40d881cd110109762a4825d0a710ab629a851e84bb088404c8191036223340e6890080570244030806705ee02ac07c82b900560ab41b4809100c202ac0528067057200ac07c82f7055a14ec2028307093209741f68c39195a2a042458070855b1c4c01d803d063e2d0a033c0a505720bcc178808300ce0f8403a840684bb097417a406181f2024403e806118ce30c46528ca7091601c453f8277035f01045ad4071839a0ae40c5803d0a86020c2ca869a80c301f415c806100e20bdc15681af014216ec03e82f708ee15ac2ca85690a1e0b44389831705ea17a423a82ff89161a9c23681b1039a231a0d7c4770ad6165417f80ad08ee15c42a4856b0b2a15a42878ce305a20b041c683e9035e11d65bd804118a506be24581af08da116c0e684b309862f8a1f4c53919ae062c62a42ff991632242c58c22855b029c05182b900fa018403882f708ee15a4671857105a200040cb871305820c5c1c682f507d20fcc09d85ed051e023404981e1090607bc272848080c301f415c802b055a028c030803d05ee3154125c31f0e250266110818e80c30bcc17880610bd60fa404c8340841b126466d40f9857203e41068475047a020c17f85ff0002065c1fc8499091a092a240c4b709510fe618480a90bd20bd419883f888df06a4216cd23031d092e15c807501060bdc17a83170662038439d828f072a092a1fcc28f06fe0dac1df859884bb0dac1a0849f085a12a2106c0f900fa173a07cc07d0572000405580a3014e2a3c6518c8719a22bfc428822109020bb417a82f3062e0bdc62883b30316073411e85410a8e11bc1988ce30a1215bc26a828f057e16dc15b845109a212dc1678373098a097409984a5005a083403440918572))) (q (ReplayFast.packedGroup 6 0x206c252817b13f90bae05180ab151212cc4d64195808604ca091c0930882124c04382ad19dd046e08d849b02460114613413981260b6c1668cef01120eac2208139032a0a8a099c045168104be1f982f28247048c09982eb023604ba1e6c04118950bae259811b09362802099c49b023600f4613412f89363202091c11b0056126c63b411b823601141af80dd024602bc0568133023616e42b885490ad215342ac849b00022e545ed89e70072257c61285910356163445f818d03c2024c0e48087025e01a2099c11b008a046c091837705f216e42b5857f0ada162424d858305d60f3c1e6857706be037405780ad0b2a15640008b9513ce30ac2c88025117e30a4245846d08d207240e884d512be1344049813300d1160e0158581808a307a2bbc11b093615d60228c2483ff00dc49c411b8ab2126c0ff89fb005631c4610812306ee02bc06e8bab039a31fc2c888d505b6046c5f881ab040a0b3c13e8363806e25d208dc1ff0936048c5d5859111aa30840e68377015e0374000803712ea09f404982cf040a069c014811b03450bae175859d06c515660ff853b893600fc29a4539807a2cea29ac03d184114ae0218b0e8a5300dc482451f806e010449b41ff86be037409180af015a0ddc24d85290966116c0ff8a0313fe17d412fc3f304be147a0ffc52908b60d7c06e8123015e02b41bb849b092e14ac29a831705ea0bc416682c907e620940ff4535807a309428f8c2a8a5700f4614452986be037409180af015a0ddc24d802b183e31d401e89f90a520c5c1998c790a3e130a294c02b05ea0fcc261451f87e614a2261c49718f5048e09184c30146010c288c49b0a1b011459a44c38936048c25bc04514c1115e67582b30b4633c422b414d90fe0b3c0a6827c824712dc09180a30936143410184c28a1b126c265803b09e7010426fc7f502f6279a265cb350966132601e89bc896f048c051849b00562d2419bc041183d0c8625b83e707b60c82091c49b02460cdc174803b097f01043c8817b134d0cde2618a610f2a00f40bd89a88247126c0158597014629ca012c33703e6166c01281230115009619b81f30b36022c01282c8896f0bd425f82f285b70e6c16d82ca896702dc0bd40fb853207cc231833701f60232254c7d502f6273223dc2571889116e000832d07fe0bc4222844f032e0c521f1c45b08f612cc26f84a886230cb41ff82cd089e11fc265417b87c60cbc164817b0599053621f844706160c4205fc1ad033100ae05f84b7029a00ac6408ae5014e14420b2c4c902c912de28684b709e514460218b508a1b02fc0a68c6b0a1a13cc05f84ef008601140a68a7901462cd2286c0bf029a3232279c0bf029a00ac64044f195be029c5a544c98146028454f40bf817e13220adc15b015602a454f44c98992010c0a684ed808a139656480a71669136657180a7169d13260a6802b15be029c263cb4b0407010461040bf840602fc0a684c5808a3072101c0bf029a00ac63240bf817e080a25ec045167902fe05f84b78086053402284bd16690ba60208a66840705340158c21008212da07ac48b040502fe17c814d0726010c07a82d1169e028c53b83770b7216142b482e9017d130e5a580a314e912962528c7c896f00ac0a684a518fa2d2c0518a7509de31fa252c0ab16950d5625280a906a9129656880a5146d123666380ab16ed05362468045094a02ac0a68043166d12960a684a3893630c2246c14d00561234020849b193602ac5ac448d829a00ac61744838936326a1f4c3e9163202a454d43e98156029c55b407b893601ea0a6c14d0082126c0a683e9008a00ac20ccbc901562c5a161c2c30156028c54743e9829a00ac24d83e9083111d623a80ab01522a9a23acb79014e2bfa21ccaf90152331220cc041008a102e20580ab01522a8a205cb71014e2bd20bfc17d02fe02e21f4c14d008a0fa2203ccd101562e021f4c14d00820fa424d802b16ea02ac66243e9829a0fa401b849b0056062c02085410a8e00f467185090ade0e5406e80af00560b442b3847705820afc15a82f7071a0c5c1b9840701560dac49c89c30b56226a203c4f31322287c2208cee872b2dcc0558cc280f70e54052807a880b101405280a115e9101654480a914750fa624d814d0056010402283b7876e02940518b70876f2a240558a4a829b0edc021849b029a0f12033c067015602a455443c598a602ac5a043b7829a00ac6254395872a01ec0548a34872b0484055807a86ab0284534414d829a010c1aa814d00560e3e01a896486ab0e3c24d814d024200ac1aa80af1736311c054803b13da0edc0d5839517c10ede0158acf015e0b440a68121057213d404c85730a820afc28483170ace10e4462439580562e6c15c81a70362068446285db08710e462b381b10a12150404c435580560d521c7c02b18910da61698109076d0d5662380a514cd0b0e52780a516f105360a682c306aa24bc015835780722c5a1aac02b01560c1c24d803912910c1e24d8bc885870534161830705f20d5423b849b0ae22cf42a480a5148608840c881d112610d56183803912790c1e0158b3a858702ac161830709360d0e01c8966860f0884055802b060e126c4c881d11a4a020a183c49b19850b0e05180ab0543126c534414d829a2c3c055814d0303126c5ce414d80560ae40a68b3f1676) (q (ReplayFast.packedGroup 6 0x12cc07d82c501561ebc58289b507fe0fcc08d82f305ea122c56882f7062e05a40e684570b510b1655687a3091a2a92125c49b020603ec1f4411b8236029c0548b7c82372aac0558b028207010c24d8103023603ec24c803b05960f3a08dc0fb0871040e24d810301f601041aa410389360ba408d80fb015e12cc09084990082092c40280ad02062f8a125c0a90f4e123456c410387ee040c393411b85d203ec22d84b30242126408d804104960b14628424b893202bc0d580990a82150c2a685030b2a092c0548c550d6227ba125c0ad15ae092c56c411b8932046c29642e981f6126c0208acf0152311a013c239075e009c33c410384720ebc33c832b02ee009e0d1802702050b1605482c4859702a42598769091a26da162c7b1091a2c1a08dc0a90f4a123455d40fb858a046c16580fb015614aa08dc0fb023600ac1748bc305ff02ac17f42e981f6046c01e8041008a0ba420c80ab096626e217fc04116290bae2d085b307c50b2e16582c501f60bac2548b9a85d703ec5ca80ab00761edc58b8499091a2c82165c0fb00562e62162c2cb008a0b2c16280fb023600f4174cbc909662752165c0fb02362e72162c0fb023600ac5e141338082137c1124123839a1a8a05dc109017503ee07d81230266089602182028267089409980fb09e6048a112c0fb024600ac19b414985ae1122099c03b024503ee09980a5024603ec0a48043008200ec112823d134e12cc5334225989212cc4f84149814a00ac0208a65047a30fa07dc123029200ec07d82250966010c1e64225808227ca07dc1230266052401d80fb0082276c259804317c103ee090822500820b1417482eb01f6010c62682cb05ae06c404c8125824a1a9a165c801118a12641658c4e85d70104162804313d90ba602082c500863122162c4b30ee2126424689f4844b0294112804305d1089605284be83e30b5c2af41d9836202620cfc3ff065a014417a417b848208920bac49914e105260998123008600ac0a480411881052602080a502f600ec09080dd0056067c4f58c3b0ffa2f7c0ba8c4309161264622820f07da0bdc09f82f509220c5c162814905ae0fe4461414992c6076418a81d102921054315417583e60ccc18e82f503e202342128174833f00ac532417b8056010461f41338246010c099414d866a0c9c151413987560cd416641338266046c01d81390082311a09cc11b0966107a099c11b00561762091c11b024604cc09c814d02f61434252417b8056132c5a4414d814a046c0a68407047a29420a6c0a501ba05ec17382f9007e011401c8b3f02ba08f42a889a3122a15bc365814d056505ee01580a502f6067c0ae823d0a96153c3c58a4b0b4616b41ff849914a6092c52a419f805602940bd811b072a12cc21389c682f7292411e8b68827304cc091811b16f22d345bd81ab02ba152c678818d039a2cf2099c11b015604cc13e811b024604cc05180ab008a04e411e8a688273046c09980ab008a3142099c0ab023600ac1e2813302f631ca099c3c5014602ac091811b005604cc175823d0056046c09180ab01460ecc099ca85047a32e2091c11b0056048c0998b25165a2ca43dc849916660e9409c814b965601145914139833e0b32099c11b015604cc607804517c504ce08d80ab0056302c25989e3007a2f8a091c1230272052c09942db8362151c04c42cb874a0b6c0a882cd05620cd41b583830545052e09c8123029600fc17c82ff008a2cfc4dd80fb16860e9416582cd059e0c5c16242ff8056053e0228b388297048c09c811b01ba02b4022814a8273048c08d80ab0272011462941398156048c08d814f027209f60228c22827300fc17c82e70932011405180ab023629a462b8c5113de20140128c55091609f416482cf056615a42b5850f0b2a0bfc23682d903a204e44b3427d8156046c628802518aa122c18b832709220b1416782cb04fa259c0ec830f03a21a5a162c2b30ad2143c28186a70b1e343213ec0a301560374162839b04fa046446382d7021218620a7c0ab023600ac0228c3c8247046c0a7844102462dd45a8849916f61f2c2468b868247053c220812309962d2a091c14f0882046c06e8499092611a405780ad09aa0e544e18b3b074a03ec0e6818b05962ddc2a382cf091615bc159812b05ee0c0c44d812312711356259876d091a2722249c11b007a2cf429c87bb168a12361fb83a5033f0544195819e8883046c0158b6b16922d9c5b28499014a2da45b78a49041e0fb417b82f5088227041998b3916da07340c5848b00d91106015803d1671053e26a84930156046c06e83b3078a05ec0a783cf998a12cc514414f8932028c05583cf039a062c2a085430a1e140c2ca814f143e0094246848b025611b447682f706060b6c4c8827d08820b3c28a81a0829f02ac259845b0efa28b451583f707e6053a1e7c9ef0966311a1e2c4930766046c1e7803d07890f3e055811b007a0f3c61180ab0932311c4028c5518ae0fdc1f9831705e60bdc2ac856f056600cc167896705960e6c19045598b4e16c42ad44d58926028c055811b05d600f453443b38156046c1ca84b30766289a249c0a30156046c0158c7319622a1424c8cbf197232ec1f982f505e60c5c17b8c3d007a07340c58a1708ae150c19985a90b2a156c65e4469876e12cc4e280a513450f3e22d8c4682f7) (ReplayFast.packedGroup 6 0x1c689455783ce0c7a2a7c15106d514e616886a6829308b40a4406982a601a2296c49b13dd14ae24b89768487083c1f682428a4731ec24b8c728a4322a45dd81ad171d14660d481ab11910f0e28c83c3117514660d481ab11f914565d3849b1771144e23b8d2d06f910b624d88c6849f06ac21640cb800208e425781010196093a232c0a908c9143645f8499119d03460a980d0869f0d3c1ae80888a170b4425a837c84e703342a980db84e6036a281c02b000507b60f684ae89f3141c29044f38a1215a422844f183de082403b44ed8936234a22bc49b10e90e7e24d8866863f0c7c22b411f81fa0e7c08f44e58a6609942b241ff808a01040ff44e1874a015a26fc49918bd1256033800288d70dbc1b683d5072e026a1c0c38105c905160a2814104e611aa226c2d5089a16ba00bc4a7002d0b8e171818684671254119828901f90b7616e82d10da50b762e58b68805f00bc014835d05b905e60a08179028513660048002896b0e3437582b484e30c6413844ab860607443bc449385ae06c42fe44858356063a11fc57b0ade0afc11f82b2889f0fbc227837080a30ea402882fc88cb0e9c02b445f874a0ea45774459870e1bba227c3ef001e0dba225c2d10cf6020a1a4c2d7036213d41a4405780ae0dc2222c3ed06dd10f6271848488470a5c14f81fa8507125c24d8b5484f30e1c29f4179850605e2066c10b1a6501ae00280cd04f201aa1edcc3f1882122c62143d393c6124c5f14125836204942e443c3983606c45c943bf88b20b5416b8c6287071bfc0c8433f87b60bca103c20703ed0c8624d8978863b126c5fb430d893622fa16fcc6b05f63202166c49913410af65ce82b189362e52157c9490547126c4a2428f8936257a143c99b04d7126c4bd426987360d02018c0ff020a0f0c018424582d603fa0dac045006e25520d9c1b3036a01da0dfc2d30a2506de67d8198801f003c1434197801e0c720a6c00f029906260078320830b003c16f4183801e0a3a06cc00f01b1054600782b081bf003c15740b7801e344204dc00f054501de007826880af003c166842302a20db419f82bc80a308e424f84ae8063091408f401389c6121a008c3a50dd1003e028800f030606140a080670061003e00780110e8a00dc3dd4011801e00440db8049032e12ac06f80b7037e1eea007c04100761dc4018801100ae065c0db84ab008202dc009800e80af010401a874e802301dc02880108063015c13540118062112c21e8189030606142278445061a06dc008800100d1015e02b883107061f0402087f880af126c4094031806201441794031806206240c281b7013601bc02b409b8312061404d874e832f00140cb438381560fbc1c1400f8092112c227800e876b0ea41b84031809200c21c1c183030a05021a3c1e3016109ae41680450ff106fe02081be8413068c10481a4847706cc0f581a083a70efc1e1836c81cf146429180e682c30e0c1b7407383560b4438983d308ca0afc33383470ae615f4678843309f6063c22f819b033209ac11d83b500a601cc2e184b480e708042ab807303a607940b044658e2611941e944d783ca066206bc50b0ade006415a810706e6035a0a4c63b035a34540a444d5835233fa1d0c3a106e10a1e1c58286855b021c156808a8777141c0d480b500310a1e1dd828689972f6c25fc49b17c512a624d8bda894b30dc0f48bdc8927078c0f38c1681030b4c04040d3814a034a246c03f09ad00b60028093005911f6020803b13e111d6314828a88db010401d89ea88d306ac203445b865e0b3222bcd0d09c20afa229c043159d110618c8672887300d44af4427806a2512212cd2d19bd107e2ba8c7e84c70b440d5826283df08d40f781a48833010c61d4413821203aa205c49919910cde01b890a81430cdc5bf40278142029c01344079a4606321ffc497184501b6036818c80f301e40c743f99a46026213ec27d18f9039600080e487ef01144f340f381e602940558a4287c701045f543dd892e32121e7c49b18410f3624d8bf0878b011401f89da8767126c24b8c2a8757114c2244395975601145ca4355808601045cd433780820c9a196c32d09320cd60228c7c865b0114664432798ae1264611431d851e0a8c1ee82ee8623126452c42eb808a2d0a174c045167d0b2e24c8afc858b104c18a4177814e2b4208dc045007e27ba013c0270e4e046c09e842f02ed097e0208c22849700ec4f74165807a28b2079c0f314d1056e0f2822d09f211f207dc0451739023e0228b0e80cf00ac07d8067011e056c0b280a702d3126c5a44165805603ec033808f02b6126c56e415b82b6029c0548b6682b72a840558af0811f00ac0478067066d023e04780410152019c0158133893630f2047c06701f600ac0208acc80cf03ec033808f02660592047c08f00ce04cc0ad80a716a1056e047806701f62b92047c06701f604cc26c806701f604cc0ad837702d213c4259819f011e125c12580a7137a00f4272424b953e097c574416980ce03ec276813380ce00ec099411b827a009c042872682070ebc14c407b80822b3a033c0fb020601ec24d810301f611d4033810301f6046c2058169014e02a425e4169820603ec08d840b0bce02ac0228ad08237092c08180fb093205a405380a906220ebc09e867902360c5c167848b05d615240c58b3c82d3))))) (q (q (q (ReplayFast.packedGroup 6 0x144a115c1070a4105460548150843f002467b41fd85a6177c1dd85728347016449d419580720114498414f8506068a09ec7270472009c09e8105085e1c02047c22b043e023c1e440f985e62c82047c1fd011e00640a782e9032a138c07c848c832b00640ca82f90e26006418c82ea829f16740a7433d87ae1ad20a5c49f0679023e047814a84cb153467184e30336066411381e109620994243446589322722091cb510246225a219c4331145046608481190c05117624c8b4688972e0c24c8b4e8887228c24c8896886701644a0443185a60eea15fc1ab05a20c6415f80731a6a15ca047c08f07930064022830487732e2424c8b5286272dbc24c8b48860b2d1424c8b34854f0e1c17e426380121252047c08f0457144400c422989362cd2047c019011e12f2093c2d108ee1c4c2b483170a1e1224093421f897a0062036c48b039a01b2047c08f03fb2cdc0228018811f0064047859d03fa138c17481ab043e0be40a784f50e26152c18b82a6843f06ac5b582d1096a2d442a385510b4212120fec1fd05f20ba40d5821f039a173403682d109162db210fcb391686080618c871283fb2e045c28b6b16820c640f281c580e602c20d1cb7f09322d320c3c89700b224ca05ac101034e0c1200cc01909362d2a02bc3af06260f240c3401986722d2c5b88b170032015c5b2836d06e62dcc05a8a4b04422d6415282d1165607f415a8383034e15c40d18561044e086c0e28b3a816b2dc400c8278805f0b4c15a401996b2015c5b28b7107522a8c1cb8b73162e00641c682d106fa144c2b9857919e21494100889b169603ac083821f005e000c0d380b5076d087e0038005149624e41108053032108061a48b7480332d6458b8b7300ae2d9416882271696098c1c68b710f8a0ea4551837d045608a42b9850719e210cc00c889b0346069c04c8a4b076e03c200cc1b1088613f400c85af08ba0ee4100821e87d30dcc698426396b20fa45b9805716ca2cac1c68263162d0fa65958b71169608b41d48aa2831f171c33f818e80af015c5ac43a588ea18ea02bcb71074a019c02b428b851618a405f435f8352066a12cc2d704b10c7e0f4831e86af0f5c0b042ab96360bcc1558b2085e7126458842ab867205244498b1109362c6458e84e1162a2c4c02c892f08960e342188356829305242bf8b1882930d7c588849916420bcc58681ad0b46052454d83e908ca0bf42188b1506e62c5c58982d50cce0aac18c822709622c7a0a4c2791482052458945a3835a0e341d483a515362c54116865c85e72c4424c8b210b460e341d28b1505aa17542b98ceb05e62c4a2d1c3391622126459084e106da10c458a8373162e2c4c339803f063226e458f809183e60242179c2b305ee083c58e82f9162d0b16179813f05890aae0cd82d105551486110807889f3126c50b44eb893221f2252c045116d11ee0228c0888d701146384295845a0f4a10fc4eb043e0a5222ac49915b10f8624c8b0a87a733ec0cd43b186fe0ec2007c36f001e0dc20e9c03f188d04660e98118820b0ebc08243b188d60f841b74325864a12921acc47107a607a41d8417381520e8c0b98030842315242c7409f815200c200ec21106b2017c00e809e84b3122c22a42579452122c513425384a6307c23d8b3884a7095c129825918f5095e5a4825516dd094e12b82531889073e0e7899b03962f4a0e7c1cf0b5a2522209c41309f2112222ac0bf08aa168a0a8c09b02a20e8c1b84235846a14842d381b1180116c6181815e8b5b07440e6896682bf057c15944678c52119a148c3e1052116ae24d88a68b53126c4de45a7835214822d1c1ad08b9063e0d4818e80d7024c0354307860e2eaa21dc339087513f62c7867f0ba912d619c857b0ade12d4160444383620b5422185d4889b0c5c22641ed871a07b2135c26b130511360f08532850f01cc226426b850e09ac4c6897b09fa0b4419c84991342169c1c68d3106e6061437785a28b4f0ce437484310b4724fc02189948b43085c0cd459d86721382135c33904d613844cd4599871a15922c2c27b028514be055818483af0fc40eb44fd89fa332c0228c5889fb323462c80411702113c24d8cd08047008c07e44cf83660682252c33101350dae1bf839706d5045e12681168907150428484488847011401e89fa849b093426741c18846070219cc52f067213f4033803b007a120a19cc4a509360ce40338043008a120e61880ab166d0ce619c84b300ce16140338339096602ac2418c648673019c015859916ae02ac19c849b19311666033802b0b6913f6033852f141602ac27e452f89361292278c1e701e91296033833908f227da1eac03b13ed0ce6033802b18c612cc149c4c518c9079e0f3833913bd079e25281e303ce3012148c3d501350a1614286ae82fb05f414982910a5d07ae0f5823109e1165e11c81048b1f06c40c740d181460342034c00900d10e060528380848b029c122444f8156113a07fc0a701fd082e10581a08b1701040228b728b1301144e6458596b20104617458380822f722bfc49b16210a6e110829a86a30d442434339942207944f4432981120ce41944269869a09a404d4577866601c2257c29f03ed0f261e484ae86530ca404d456d808a241a2b5c49b12e1157e24d8b468ab7011451d42358a4223940d588b4846308d411880768ab3) (q (ReplayFast.packedGroup 6 0xbdc077832f062e017c10b871303c5085e01b898a837303d403883f3025e036402f8c3101de03d4038832f07e604bc06c805f187a0bdc18b81b8842b0fb41b582f081eb0eec039805f16b601cc02f8b3d006e03d45b38b79035609bc2a484fb086e063207ac19f00ce2df45bc80f5034505a6077805f02d201c409783f301b2319c1f98071025e03641978c7305ee0c5c3898c8683cf00dc4bb4169877601cc02f8b4c81eb079412c8b7a81df0eec077807300be05a407a89c500e204bc18b82f7145227bc50581cd03ce285c3898a2683cf064c0cf8067145601641ac887b0352135410b840681eb017c1e8805f00e60aa401e812f05ee01c418b80f5187a06e63898c5081eb314c0c9819f18aa0d6407a8c5082d30ff44fe40ef80be06e409783f300e203640b480ee81b302ac06c41b980e6017c1dd81b883c700dc4cc41b9927600cc4e2417981520ed20b4c03d029300dc48640ef93de031e019896680bf092c0638071025e0fcc18b82f700be03bc0a4857700ca05a45cb8ba7177a0c04559416980ce016409141498936017c07282b08247126c07088a681df017c0638071073e017c0778b97022700f44e840ef8936017c12582b100ce273c5d88ba903c6067c02c8bb3114e09645d7405f8496031c038831700be044c2bb812301de126c6358c6d03ca03d46344123825e0bdc038831700ce038438980590371044e09782f700e20c5c089812309361c4c01e89fe82471c4c24f4113824603ba02fc24b018e01c402f832f08ba01c4197857700ce0164243849b18ee234c63c81cd0619019669980630199017e12580c700be0194089812389360a3a089c06700b209dc089849b007a26c44d4859113fd044e24d803d10e90196077805f018e04bc1f980710496019c243832b02f2018c001405f8496031c0978193037a06ec091805f07b608d40cf8d3303f2079c0328659039a00f4507405f8246029c0de812f05ee0fcc038819302d2067c0c48d33073a07e4247806500be018c10a814301be044c0808227048e05242b4854d0d1a0d7c22b416989da00f450d83c91431048e05381bd025e0bdc038831707e6064c0918519033e0624699839d03f2123c032805f00c608540a180df022604041138247033615442b78149186630d42788c3682930acc15b82cf06e60f2a091c1bd185a230c60f81a90be609dc53240c7818e048c58980c70246092c03380591126052458d4123818e092c0b4855f0452019c02c82b905ba08fc2a3849b024505a619080c7096605a2190c34b018e00f42d4430d83521a8c67e84d6852b00dc4a2424b852a092c186812f00e20c5c24d82f7174e1c4c5d7424b84960a541908071073f0cbc2f7432184960a5406384b316290c36063834b006e343a14ac24b07ce01c409783f3062e11dc19080a301e20c3414a80370ad50a5605180f1062e307446081a90a02050420a8325021e2b2c1c98294821f028c087824501fa0e3411383d2861b0bdc070830d006e0e7a186c2f701c20c32190c24b07ce11dc038831707e615dc097832101de12540538037130a25c4494830183ca0c0224ac317028a058c0b5803712e21254494450182c605ac5658495845a11f61c98384864311dc1f3812f05ee01c418b8713093e00dc190447787ce092c038832f08ee0f9c1258071065e00dc24343e78496031c1f3893500ce12cc49b893108fa245407888630a3e0734135447d86ee24f416881ab04de081427d8437838616321f3c03706950f562a4826e8697031c1144301845a0e4c280429d806e25ca125c49b04950a3e01e89f68497092c01e825f806e2422125c3d713cd031e24d8073018d0456169823e82232e54072c03d139d02b601e8b9880e70a3c12582f1067e097c147824b05e212541a585d1015a002467b80730a420b4c11f80410aa231440ae8ad080e7002467b84370242016408a83010a3603941678317034e08fc2a38041031a01cc62840ad8ba202b41f38520815b048402c80ad053a044416780e5047e069c1ea43e783520b4c11f83d58082151c04c8a6884bf0a3c12582f104be0cfe1f6836a84bf125412f433183ca03d2180c11501810bc618082f105ea0f9c0c1430186620c940c1833e84970c0424a834b0496144429f424b84960614054803b07aa28344d9823d13550f56121847c860312541a5830107a914fe24a824a8603092c12183008a43010446341b7862e07840db449589360a3c29080410012125460e45258076279a290c28f0696148412e806706ee016402085250bc613bc464452580b20ae428c8ac9117e0efc0178003063615a2290c04114c10a3e01a8521006a0a3c1a5804112ce090c4b4428f806a010414745218082258228fc2d30d4608fc2a34511814a0612283c02b030912f62e38d2d005d12c61c683730819127e24d8c2487af00cc4af434b80820f5c1a584b30076122624d89e688db00d4020803b120d0d1e0e6834687b730b401e8a0686970f6c2368193067201640dd8041067201641708c3f1186146461682d706960c8c199847e890f126c60f4485807a27e223bc49b12e50f6e09080350a3e258a1a5c3db0cda123c1a5849088eb27e401e8c1e88bb126c63143d787761764259824b8082092a1e4c1cd01390eee19c81848347068c44e42f388ba2d8a175c38d06e614fa174c38d05f2) (ReplayFast.packedGroup 6 0xe341b980bd028e033416181d709fa2b32061c05f00da0134009806900a6010c04781ab01320114568816b0a82153467183f90b1a089c0f0810509ca30f2029c069009a017c02980c30809014e0298013009a017c06180af188e02a412540c380a601a4026805f0086023c055817680a701a402f804500a6013402f8af5014e0bc2034c01300be037411e80d101ae01a406180ed011e00d4075896481db0fc415d8a6681d7136412540c380d20344026805f188d01a606b80d1002605742a885270af608b4127821d08d2072411e804d00da017c0218039011e01a4374838d01da058c06180eb08b2245a075c15300b209b42ea888080d329a44b3805b00d207d41c480950615035e068801301ba013402f80d7188e029412540d781a2004c11e804d008603ca068c01302ba1544293822d049e0874234823d009a017c01b80450082070c0e6808f076e331437486ef071a0dcc075810701a2116448d40d180b20344442828b14f9004e009805f031a02ac112405381560bc2009c0530026017c03c4053983a004e0b8818d046a0ae4029805f0326049c0ed81ab05a20a4c02c81bb05c20afc1438317008a046400480d703c207940098c828233037408c8a74857f0b440d588d500aa236a149c2d1035625d402a897a83b7076c63f81a905a601546464127846a017c6108c2503560afc614812705f2309a0b8c03702e108d611a84e1031908d611a805f08d508d60c684e1183d080e01c8c2080a7014c02f818d04062b8c11a808f0dd21bbc1c68373081a2b6a11ac20300be010c56f4203831a014c036805f046a06ac1018229811e0fc437486ef071a033c02e420380a6063411a8041035601b402f8203052608a415bc08f07e21ba4377838d00b90a4e10f895e840701b402f8049006a080a11ac05f083d080e04781fd87e21bbc0e9c0cf03a5063602681fc81830e9c374830c80a7014c02f80c1011e06341f88045183e1704564418d80a601140268c228183010c029405792e601644694053809a017c101808f18fa2b7c11a8c70809b0ce4026404f808a0302026c49b00ad005e0d5805f185e231416b804d013a06340278016809b014c02684610565076e4bc805911b1072e4c9805911dd07164b480591191015e0e280450396071402b8c1d0072257c1c984d90b2229820e5c575038b015c02f8c65184231fc01b8975037213642c88a74818300e44b44057839613140e5804500be015c0e58043011e0a4c01c806d1592257c0e288bf0182076a149c5750397015c036805f18422b7c63f8c6503560b440e58975056e071446a821f1a660d0c18d83770ad200ba0e2c16b01261a0c043831703c20712112c225011d072e63281cb0b9a0c0c16f405780be015c1494079808a319202bc35900da017c1bb8057008a2b7c6388c7f0cf2040c0d582cf190608140f281cb051606e202bcc211592307c6128039072601e41d2822700ad0d661ac838f096d0e4e03c88be86b3017c1ac834380be29d2139c0ab0619033e69980cf019906de01b898880bb05ac69980cd03a6017404381b70111074e066841104e506fe01c8962831f08b41fc41718072074a087c4d906850306036835f0352002406b81e1021e2b241c981bf0182063a087c15302e205ac299808702820c5c04a83df021e026a1c7c04509b20d7e01c895e86b3308413ec4d906c507f602f827c83b706a4530837703fa00bc18c856904ca30a20b8c3eb02e20502060c37303b501e602c895e805b03040168107034e01e21a8c037188d0d2e01b8990866301041c742eb8af615bc2e382eb005d0cae1b6838d0b8d035e16981a909aa066410e80d70aa10c8602f830d8086023a14cc29908be040c57a430180be0bc6020808e856f017c0478041056d0b0e445805912490ade02f808f0453010c0e9c05f184106e646a805912e901b60e9805f00da023c0dc80ab0452046e08d8a1e8453074c02f82b7093608a215bc1d30911092e6248a67047a2b3a0e9c05f00da023c0dc824b007a02ac0e9424b80be14ea123c045142906e60dc805f00da023c123824b008a28241618a151442126c15b8a1e8587126c0eb8a1e8497091c4f481b900be01b4047824b093627bc4f882b78dd212c4377424b80be01b4047824b13d6075c4f74247807a017c123803f185d091e01f824684db29a40088a64848f017c036808f048e06e413682210936311c374838d00b223140c781d7187509b6123805f00da023c1258a67188e09660048d128497126c0dc4247807a017c019803f12c908fe24d8c46846b0e9c3744229808a27ea0dcc1b907ee00fc0dcc05f13f6017c29a41698936287a018c03106d9056e27183510879052e1c6827881eb2bec0ae8ccc81df0ea40a582fc80e7126c632406d80be00ec021804113d9017e1dd806d00be01cc077816901ea2f440dc8b1900e204bc1f98577062e01945ea8bd3156e122c0ad41b9808201ca0b4c05f00da01cc01e89d481eb01b402f8bac81df01cc036805f01b300dc4a4407380da017c5ce406d80be01cc077816901ea01c409783f30aee0c5c19782f701b206e4114806500da329c6528331194501b6036871301c223d46698aff19a201640f2822d0586067467e818a80db32e465e8cbb035601b2114c1b901ea0fcc038812f01b2017c13681b901ea0fcc038812f01b2))) (q (ReplayFast.packedGroup 6 0x30aa119c471000603f607e811e84270b4416988ee841709d42c2401d811600740d0417185ba0aca06dc16b0aa6036c0a0415788e205c42ce80c902ae2e642ce80770b3a0bfc0c241cb80be01de0228bc0805300a4126807682e305c40e5811083eb082c109835a839705c424d81ca82e305c425981f5072908be0228baa83eb05c4259849b041105c606481f4823f05ac11c8597045e047a0abc0c902e216740ab4209813a2f220ffc373017507ee24c8bc682af055c5e341f59752126c5e1415789322ea207fc0a90005032e055805907520bf40b5821f013d032619c80cb01fe2e8c0648185047903fe06480cb01fe2e840c28b9b06322e5c17c80e1114a016400940cb81fe14da032c00300ca055a00fc3a90472077c00f80ca83b70dfc17240ff808a032407f81f503f6076c16981d305e107ee0758baa83eb03240fa8563030a14f20fac0c903f6016414a8499030a07d20fdc0c907de061407f81fb093205b445341fb87de22bc0b6c2d302030dc40b6836e803f007c08041d38dd21bbc0b6c38d07d1042e20189ce80cb0fbc032810a81970ea406582fc82af0fbc091c1d306dd03fe0648bb7174e061406240e38742060a032c06502ae038c17783990649036603880850225032607f8b9d0192016406c40ff8562032402c80fe81fb08e439381df01fa082400f823302d607ea07ec23903be007c07e4113825e0fcc0a240b58a120e3405a40c9857a011406481130a0902d611c80b503bd044e020857e81930c1c06485150006044c0048123175a22b40ff8071025e0c5c17b80e0824716ac0b68071025e0c5c17b812282db125c55d85e314b1044e06c80ff806e0a8a064c24f0006032400480ff062e044c0b682d30bbe15cc01e8ceb13aa17944d2416d807a21c207fc07102e1032600182b9001609b4038812f07e60d341a0816d0852050406480fe84db07fc14a4269844e1662132c05f03fd093e01b82af049605c61ba849b02e1092e09783f300c908f60228bcc846b01145e4422b84721592114c49917b107fe24c849b17ad05665d48159175607fc5c6805f02e1089601e8ba483ff2eb4015844f0556109c007c323001e0ec4148415997562e3402f817102b107d601b894c83c3125c5d2415982b22eaa0edc8ab00b200dc4a3415982b22e345d68baf17662e5405583ef174e07940ed88a700b20a520edc6c30515072e09b89d4833b0c941774027804e19e41d7823905c5063624d809c81f711340ce409d8b3a03ec02281cb0b3a30c42ce8c53031a231c17c8c510b3a027424985ad044209dc53441cb85ce0c320e0c3390382072c610805906c5075e0338c1c8397072c03381c10989072e022805903820d7a0e2c4971409070624d818d0b3a326c623806700b216741a541b7893226720cac499093632a20c6c49b0672016401c859d008a259a0bbc497192d05c624b8bb482c3126c24b8c6e82bb01140a9c039129d05460da8be0829b011401c8960828f119c31d4131808a131a037c13100dd049e01c896e823b122c2d8411989322bb2087c033007a24c2083c24d02390416019803d129d040e62780f589323082079c041137903b61f782ba81d712645e740d7807a2e6a068c4991449030e4f0801113a5030655a8011158102f624c89f4815f0a7c0e0406d807200fc2b640698932277202ec42904d1014e0218194809b126455d401781560f640b040138072250a008c05f002e00446248011002e014c0098321009a1ba43778559071a0dcc61984bd1191004e0298011002e004c036804d06420fc437486ef01560e345358039038a06a41fc805d045a2b4a029c011002e013419080ab09c230fa026c011002e01346284011802e013402f80451986004402983010dd21bbc2ac838d06e6327425e88ee80a7013402f8017008a330c0098a8b06021ba4055805307522bda029c22d07f206a401b81ca8023005c02f80451966013466180110b15005e036805f00d202f40608053015e2b3c10f81fd015e017c03480bd00a62b3c10f808f002e0a3401a8868802f003402f80af00d202f40298acf043e005a057c053017a02bc02f8a6680a7030403680c300a6087c0fe80c300a6087c02f81fe80a7030c02980c1035601b402f8041056d030e06080bd015e01a402f8a3b00821164047405381a2017c06080d700a60cf41c08151074e01b40a682c705b2087c06180bd002f005c4b240d1818602f402f8c3a80a7030405e80af00a6034206bc0c3017a01a402f8ace8187017c0348053015e02f406080c301a2087c0db85c107e207fa068c05f09c22a0a061c4e115dd0306026805f017a02bc544805309b20d444c840bd835601b402f80bd0182030c0218228818701a402280af018228dc01c89250012140a060c0c3017a017c06080c3008a02f405782a714c9030e02280bd00a601a42708acc817b02bc029804d008a043c53440af80a601a400980bd01a202bc0d583f9044e0ea41b6810106e608aa057c0c3002602bc02f824a81a3017c02680bd00d2311c061c05f00da013400981ab0132150406880d70186153467183f90b1a089c02081e1011e139422f86e881af153407a826505322bba061caf50186331a068c5410a9a0f1a061c265020632c205ec0450186004c0d580990a8e1474110805300d201b402f80430072023c1f886e90dde) (q (ReplayFast.packedGroup 6 0x177462e404d808a049a00ac499016a013400a8c4e8173120c04c40b5809a0054009849911e600dc4cb84d9151a0e4466740158932002400a8013119e30e416980b909b20aec4b783ef016902e6467800301ba00242ce800b022e29c41108109011a099c18280b905c2183a05cc129043204b407380b8816b00d4182401589320052050c3ef0d8500560098009008200dc00a8cad12062e1c169807587de040200ac009002a13640768940802b000c00480750016028405a82d3002a2a640928a96802b0b4c0e68221031615042a3854319c6142428e856f0b2a05fc68081090bbe02ec22880b9058200541a2841b06f20dec0be84fe816b023421940a196c602361f7801706d60e84192818305dd021601b89a0809b004c004804d0006007c22a404d8012000c00f849916162c244488aed05a6049458340138012032402d808504e60214026805900250136064804d018a08a406480850b36069c17c80450026229426c82d308a20eac188404d82ce0132009c04500250216064805b01d501ce0ab8bc480c7073424581250b6206e2030c2d303a5016e046823c804b126465b4009804a0024259805b198a0274644405b801212cc0128061047206cc02d804515ea018c01b82631321018e0e0804511da31f4544818b0a8214240f88cc280c3326c04e8c66804b00940338060804b0094004806100e6011403184d909360d7a031c061001212cc01281c100e6011402d80631592298445f8591184901ce25983cf096601cc26c82aa80e712cc0e0805b0936235456f8a750b2231fa030c06100e600240c68c1c80e701140304063831a0022030c009096601ca02dc13d075e08aa014c04506c63082012c49b00120094011c1571765002619c80090122008a004c05b0012028402d80090052311c6188c5518a60be41008c508053002402d820d008a07bc6638cc51936073401b89911986122c168812b02be23b417b8093000a00a202dc0230122126c004805b0b02126c004805b008a30a46138c1d05f20804612405b984204c45d58c21190207346388c65006e25d402d8c7f05a2139c1028adf034e077a02dc1ef06e60d841bb8a7518fe016c1a48241044623540f584ce803b096c06f8231081d0026001801d001208340308c731846000c00e8c8b19120734643848b00c6016463380b512ed018e64388d705aa047a030c003003a00241068061187a32ec65e802300c62a1426c821680c707340c580410a862d9c2ca812f05ee11cc65c406180060074004820d0006018426c800700c630c462988c70b5a020c628406380c213640e78003000e136400e8063194a23dc0418cd080c7018c0f182d1010623e408e886a81070f542d74063994e238c1368ca280c301845348c3118a6314411082d10956259c02c88c7022a0b6a030c02300c2003402c81cf01b2018c11080371239018e0c881af0a8e15bc0208b7b16f2020c0d1406180060074011800b00c229fc5488a93110e08cc5474061809201840d7806300822dea031c18b0082151c08a81a280c3088400183f300e204bc03181410286021412881a1034a069c1138061013102d616885b080130584001801d0012126c60f8c79006e015c63b8c75077e0492004c0cd0936035402c8003001209740208a61117e0ddc2f182d3005e2b2469880b50ad1035624d80cd0872048402340cd82c2126c01180cd00b2000c00e80d5166a225c5a98b4716a203861698125169d035602c800307e601c4097824b062e0bdc031814102c602140d2822708fa22340708ada819b03a4066804716690336001800707e601c4097813f062e0bdc18a843f071605540a080cd02c6021408381a1034a03540d38227043a03f42df871306c20e1457140e98006002c00680d9030e00dc59a40d984760fcc08980d902de03a426780df041613420b0c003003a09d2011c02302c2019c1b3406b86e600ba014c23b00d600a20b0c02300ce0582127c03512dd04ee24b8037093625fa046c1f308c60754199808d0276107414241b39846027462340a1987a01146584023849e06cc01184d9052a028213ac0c90bdd093e0d98283076509360218330847b0074001423984122eb20d9c1b3004609dc12781b3004609dc24c824d18ad08360648bc28367008c13b823c81fb04d460e4029836600a2044c49b0815008e07e8327008a03f40118088823f32241498c8681fb0ecc011849b008a0f72011c4b300460a2c143802381fa008c19340fd8766008e011820d05e1036e1d983268047008c19383b300470834011816704ea0cb2011c023041a0cb2044ccc9093231f2011c20d04ea07bc0b5811f0472077c07e85970366008c1d68089067610d41a683f50812036a155c49b06c50a8e0228299806e265a14ac499049d083614a8327041a01040a74177893605da14ac3b3041a0a0e020828285232cfc59a8a4303b222520f1c1e318a108ce1688124841b000c00e8233041a05dc119849b0419007619981f3003a12ea106c20d191508ce146823300b2047c0ab827506ce0bb419382d1052212646448293824a235a148c8fb024a3362119c233051b0a1c145cc73093232fa143c49b0985093e4bb8037184508ce1198275064e079e12781e684eb126c24b8c6f15d232442778a7a84db0b54092424f8932093601b899c847b126c24b897f006e) (ReplayFast.packedGroup 6 0x9c06880af093200bc013801f007a00ec01980df060a00844b740df8a5e090c59f40af804e02bc00f404b87da012c22240af806602bc01e896081a300f401d803f0066023c0108964805f00bc063c02708f2019c02c803d07ad00be00f8027093600bc057c0050a05028e015841700b20b12041c0a301e100be01e80c6804f00bc041802707ed00be013808313f602bc00f8027010621d406880ab07de1b7c4fb802f0ad2338c385837081a3007c0138083015e21d44fe86df13ee17d4038812f062e0bdc07b4083807e009c0578083089e14d2041c0270a6a009c00f80af01a201c4097831705ee11e4389808281ab05dc64540d187fa00f41d940b5816a235a042c3dd18f9020e01e8c24804f020c01380af003e011404280bd008a21cc03089e8810b01142964083810602bc013801f010a21e4504806101a10216055818507de0dbc1b88373071a13ac24c84bd1425020e0428027003e05a424d887b141628a451381cd010502162968027807e009a025c4a1082d009e01e8027015e007c24c804b089e313a025c52f010a30ba013c03d007e009c11f801f015e01c4097831705ee012c38984a2805f0fbc05586c3005d02be06a80af01be1322072cc95092e322206fc04101ab02bc59a8525015f007c15c80af01be023c24d8465138a21bc1f689c70576268c4df81d91a42035206fc0af01be0386178848d13d9037e05780df003e010405e89f1048627a206fc0af008214b206ec4991465036624c8c4e815f00f405740d582e20bdc10740af807602bc00f8b37112a0b4c5a08b3f069212d41c6854704f20a42066c499187102be01d849b0551018e24c8940803f018c23a8063003e02bc1a940c58b1e129c0f840af803e018c24c803d1889018e03180af0b3a27f400f81c4817731bc24b8c66816b125c46f40af807a02bc031859d07fd02be031801f1855018e24c80628143011419b406380c6167400f849b1459018e01e80628123126c2fc40638b3a007c013c49b064d007e00f806301ca0244031802713f10246031801f004e28040e6804d13ee01144fd819f140627fc245812b10ea023602c825e80c70234031801f004e091a046c063004e0ce40c284f880c70ce42ce802700c6126c04e8a1e80c7009c2ce801f033e126c4ea8a2b1416095c5148a27039a04ac43d80590291009e01e801f804e007c0eb404d80ce27da013c01f183e007c5ca89e7184a009c02c83d6804f16746118c1d117e009c56480330b22257c26c8a60805b00d4484401f8672007c5cc859d0301007e00f802d13d600fc61d402d8b3a00b200fc01f009a0614099404d8b3a018c026852c80c71674150404d809a0164019859d0936259a026c19f03ea08842ce80af009a009c0bd849b022e2b446288c5518a60424245860a809b1674216401f803e013424d84d912cd013600f849b006627ba016c49b0365007e00f804d0b3a0614016404d8b3a30ec2978b38805b00ec50a401f8b3a00fc4f5401d89322bca009c02b0026002400f801d005a118c2cd805b1592089c0d38c21009a257c02c84d9117e298460e82d3082611241c6850906da15a43768c26809b004c02d8202805b00740098063005a13644af402d80c6004c00e8c27005a01345308c2912be307402c88bf184a06c42b383650a71018e009801d184e00b40e88c29183a0c0c612848b05a2057a026c009003e2b22016c0131729007602280090026007402d8c6504fa007c02d8adf0b36069c231822714ea00dc4ba805911aa0b4c2098449071a14241b6856900d500760208013019200746408c65190600dc4ba805911aa0b4c0318c7e803b004c0648009003a2d445a98b47006e03840c3401d87de0dc41cb838d006e02344b883ef002e0c944bc82ef05ee144a009c02b0012004c1dd801d011e010c004801307760074047802d09b20932016c00900260eec016809101920074047804d14ce093402c88c507223122026c01f0776114a016c01300120eec178801d8012004c04880c9005a116405080090776024400f86e9071a1bbc1b9804d003a016405c8573016a30d403088ca8173337c16088cd05a630da05ac51719d6339453188c1044202ea050c009077600746178059010b0184462404d959e2b5c56a8acb084a3392016c009002611640098091019200b4004801d00b201141dd86ef06e602140268a7d00c22212042cc9f00c223c2026c221039a062c2a3851d017623841098382805b004c04880c90012007c1dd855b0012007c022802c803b002468983f1001608ec00e814304f61342016c22107761bbc1b98af915d607341c18d2700c20b3c181888f005a24aa00ac24f1689004e01584990026016400a805b009a049c627404d802a004c02c805b0545004e0048013003e0054026859b034e016c0428c4f119e30e409382d309b202e453840858012004c00f8015009a166c0d3805b0546136402288f319422a3416980b8809b016c05a804515b1005624c8014803f007c07f4015802a0164042804d132e00dc627408580260054004805901e2021461c896f14e2317c18180350442074469380a1168902160788059001a02140208037130e10cc49083ef03160dc42a0838d19c60df44cf40b580a22bf200ac499002a011405a831918c102d600a800900a2004c0228ad90072233c4b784d914e2)))) (q (q (ReplayFast.packedGroup 6 0x257405b80d681c30104599406f822601e403783e31665009e01380e0822f044c03c411589362fea037cbeb006e00f4037895c822701145f54111811e0bc420c410f80822f6a037c06f00d103f61798499008230e2079c03712ad03b65cd80891729030606082ca81d700ac22a4059806e01644a940e580822c9a06dc04500f102f60008c20815b00045f740ab808601e61e68c0f015a2fc403c80ab00b20232055c0ab017902b62ce8c09116e2fc424c80ad017900ce245803281af00f403440d580920232069c281095e0982067c01101b502f61788be081772ffc60582d1182501a603489e30936277205ac0410163279c04980bc80d3024c03489e48127007c19c80a9030a024a054c0110099016e02d801e814f022c5ef404b81d6012a052c0a707e21bbc0fe80cf006101ee06581fc8057004402f802b1735018624c849b15fa2bd4030807b0031028e015803901ad0226298802b811200440158b970072250c02c88a5173e028c5d04089802212e404582e7011102860208b24812f126c000408b9732004462240838932000202ec0371245001602e859d097e01742ce849b00fa12cc002406f8272116c197839b0592065c0c1835d069e0bbc045806e80bb000c24c849b01062f7c6058c0d00ba11ea041c4990936025c4588bdd17c62fac0418061061a2f8204bc0970932028402080a501520114056cbfd00c23042054c0ab0a5e0fbc0b68c06814b023c02e8b32814322f402e84a4812f126c60a8c17117209b4609409580822cb2049c3c513c1020e02e8bea800b00f44f14003800a0ce4001407f8932330203ec59d013a303a03cc49b181d008e01c8864800301e4011800100fa00442ce80e5039a067c06a81e5092e02c4648407d80460004008859d017501e600080230022167403c819f191632240f281cd01620bb203cc59d066901c602288f2805300441514023804600040cf822e8003000401480470022148a033c045196d011e5e1849700e100a600084850052000401b8973016e03f2014c46b000301e404b80290002011c00880a10022019c0e680e480cf004403e80d503ca100405a806700b101f600884bb00560bdc02c807f0169011e04b801101760006000807d089e011a03ec423000300a403c80970326020c05b80d3000202a4052809501da024c03e80f30392136c14b829f015903ce00880b701a602a4052809501da01f402083b903ca02c45a74095835203cc02081c3012a2912079c07f0802010417b81e509762d4a076c01101d9034e05b8059002203b40738041038600bc5a740838022020c13c82bb04b2029410f842100b2034c1fd408381060bc2073c1a905a61a8c102854106e6338c19540838156016404180e7035201140e18a75012b02540cc40e78156016406580830d4601142a08a7515be14241b44083808a2352014c0970052020a050c03d0bea17ea023c03d01e500a6014844f008d025e0c9822f05ce056204ac4310a9501e61478079174e004405040838022039a00bc017010500c602c801702d600c41d18399013602541944083810605ac1f281db0136025c194407980f204d405b8248813f0bf41d4817902e6027c0b5870680fb0ccc03e405d842a0172071c041062502de00b83ef01c60dac0ce405d8a5e0fb4107833f027e0bd4184805d0a9e02dc26984cd09ba127413f84ac81c70fbc055836b01c5042e245815e821329d424c8a8c820f126c24c8a9481ff1264622803d143903f60208b48818f338c06382690b8d03ee24c898e81d700f407540f7807a284a051c2d105f21a040a38569044e338c28780a281e306fc61d40539a26014a076c041088503ae020852881670ea4018408b833e0cbc059808b0512081a074c037008a2622073c03701c314ac4bf40df806e263a06bc96f0932257a03ac0ab00e9034606d813b03cd031e671854d01f6177a061c499188902fe1f781d481770114042402f805e02fa057c2f905f609aa048c0af0981022624d8090810b022404240af8b0e1ac2029c24d00a60062056c1f70559028e0d682d503da1752041c0a70245012e041804a8143065405d40918b3a0822046c15d02a101ce064807280cb029c03240838076043a036c0091721004e009801e8013002400f404d809a27340268083003e01b44e54083809a042a036c05f008a030a026c04d010604da026c01f009a00f45c5404d80da017c02640838b3a02b404185070099020e026844f007603e2017c4fb005d01c60e58bc680db00f40f0404b88da26ea016ca8303fe23a2010c21104dd007e0108111004200b400f858913a5007e010802d080600b4010801f0192126c03689d4805b00840168499044900b6010802d0096013601f80d68097007c01080c90056012a017c5710afa142a016c021093604da013c49b036d0086013802f005a01344f3804113ce26f4010825e809b0134016802f004e12644fa80371226008402089c880db0ce4025404d805a00bc013804d004214bc03680a113d9013601780e1003e141c016c02f005a009c026808d13cd00b60178091005a01c4017801f004e020c1f980a280e300bc048802d005e009c00f80710107126c08d4071857201c409783f3027e0d042178339010601640a2402d805e009c05789bd009a016401640af805e126c215403383a216c2017c0c7005e) (q (ReplayFast.packedGroup 6 0x13c0028053077600f401685f680a7013c002802d007a0114510404f800a00040098bf480630094002896912f200b401e890e800b001402780250062014c02d800112a1016e029805b005a00f4488405b80a60b442ab805d005a01a2029c96d00ba253a018c005004a014c018895e80a70014168804f004a00c44be827112ea04041f7810c800b014c02780050026016c0008055000622cc13680c880b70eec02d811700bb0494064405b85a20404020849907de2e2202ac00117f1001602983bb009e004c0648055005e001202acbdb024a30a2029c04f00aa004c168805b00f2014c18f8c4c80b70be401f80b1040200b46144055809e004c02a803f00f20d1c06440558026013c029804f0006032417c82d100aa08041e1405380f2032409280bd005a288a00fc01f00d1013e01280c90026013c0298bf7000a256a029c01100a600bc613405380220004016803d01b9013e62c8c8d005a00f45174025806e00d401282d10072013c08d83a9003a3092012c039006e00d40808019803200941f780f4803300641f68304804b0fc4012404f98920fbc59f403180a20072017c1ab005a12640588c3901223182016c02d00620324008801b003a0bf41b9802f0022010400a8003024612642868c39053629c200ac0110029006e00e805107520bf40658d1302d6159412284f7016608dc00d808701a607dc14f81dc805f004418281e5006e1264179844b005e0482018c031005a014c0208037003a014417e8373009e25640658b2e80a700b400e805105fa0dcc5f2804f893211040294031803a01445ee80e5003a014406581fd022d00b600e805105fa00b45f480311662032c03281b48063007417e802d00a201045f4402d819200441b9802d0442126466e82a5195d00b6064801109320e1c54c402587de313a003c00f000d00760128013003a00942ce80730057016c003401d803a08840158031077600dc022802c806300ac01b801d044212642ce898f02462a1a016c59d1312048c541401d805600dc00e802b004a007c2ce802d04aa094c4c780b700cd00b600e80250056167401681cd00fd00b60c885430a8a15542ae81c70b4a086a00ec02b003a0eec2ce8031039a064402280e90222151c00181230dde147401640318b3a011465a402b8b3a00ac078859d003a000c0918c2d1186299411080c5187d00ae2ce83bb018500962ce8031011e00940158031009e017c2ce804109320c4c09380b701bd013e02f859d03f500c6015802500be00c407e849900be30e401b803d130e02dc5094031804a113c015802500be007401880370082018c00180f90932110c5c381cd01cd00c602f8031002b126400a403180be14c4001805f045a02bc24c88cf14e2052c040402b804a0eec08b40258056036c01580250b3a00c424c801100cd00c62ce802500ee00ae01280298b3a023a012c02b011a00a40158025000622c2015c029004a00ac01884990006233a018c029009e0302014c02501b6001c0648011093200a400180708053126401480c8804b00740128007008a0034018822d011206a41fc819b0aa215ec2b780b9071a09e408e806b14c500c65ee8be905a60c642ef857319d61a045f3402580f200741168025019200440d4819b07f2154401882eb021100c66178083023d007602e803100ea223c00e806115d501d61dd8119003a01741dd849915b22244169807509d100762ce8031003901762ce803100ba2bbc566844f00822a8202ec0a30026017455c8ac700220f8202ec013019a026c001805c813703340018499000e017c04d40a3814603362ce8acd002603ac55e40a380621674051801d95de0eec00e40a388e200c424c8003002603240298011013700dc496405380f20eec0704031808a00c40098abd05ce03b40088454806316740228acc801734cc01880170015001e0128045000d010e0008bec804700045c640078136008c012809b01da001c02980430b3a028c04780a3019a045c3748be505d22f9a066c02b019a08b422a40cd805605d4057c02b044211bc001850c81472b245308bdb184e167460f82f9000622fc279836880a70d7c027c0a302a5008e5ee8c1d00560332003c09b01da010c0118277000e014a011c04304ee0094011804304ee026c012830f0b3a06ec17081bf009e06c416a8669015e053204dc59d003e07cc0098c1f0136030a012c025184203062ce8c3b002601e401580d8804b16740128079000204a4021802500f200040608499023e040c22c82770531047e5db80111941040e000822d0932040c0088a8d006e08844cb846f000623ca081cbcf07e22f2c16881008183009403c80c10001009600f81f30b3a004c638809b004902ae2ce80ad183d023e24c80a68087167402180130221010e0478355008202ac0088043020503b60768b8a8137047c0ad84e308fe10ec04d8397090104ae06e8a00824b06ac16884f50a7215cc2cf837d0ade0e3409282b482532f040088024824f004450e803d011504961b9811c80b30ce402c4031867200c2073c33901cd005e19c801682030ce4080402f867200ba059c3390165048e19c84d880af0ce402b4121867210ca08fc33906ad047619c836c82370ce41b841178932038208ac49701c1044e4ab827714b9038608b811501c1003e19c800e81c32fac60c80e1006e) (ReplayFast.packedGroup 5 0x2f8c5ff8c17182a304c2c988b9000603ca006c0050012017c00a800f17c6305c60a8c130026164c006400f8936001402f8009000e043c0074015800a001c004805f17fe160c0074013800a305c4ab8c15182602ec019400f801e032402685771619003e25482b90017001c022800b0936006c0218007008a002c03c849701c22fd416880a1025e15dc5fb82f700aa0734085400b800a01e45f9800b000a012400781130129003e0028bff0442304c010800d800622e2005c00501e5001e00280070016011c5cc400b800a001c008828c800f00140048bdf1816126c0564005800e0014005844f001e012a005c00b001a004c01f80bc8017004c01d8013007e0074005801902f1004e00580070161002e01e800d002600540058001010600740e68007015202d450989c9004a039c48981bd10f90056003800d0152167400a89eb0106287200ac01f015600f400f80288027001c00680a9025600f4613800d007a001c05484de801b007c0038069000a00fc03c800f0209002e0268007802e001c005859d1732250c0128b96801700ac006801d054e004c002802b001a00740058007002e0052006c017000e0032015c59d002e307c2ce80170026126404540178026001c2ce8001005a004401b80fb006e00ac01681cd00260044000801d000e0014041898701ce01044368017024100b600980010932004c000801d000e001401680ef129900b60098001003a0014016802501de2efa016c01300020074003859d178e017c0fe82f08057004c0158ba100020074003894b000a00d458e80a5045100ae003802b12d600d45a0802d0072312a016c0bf000900ae01b80130002004400382cc8027001c01580070026126400e801f000a03841dd80a505e1004e00f859d00262f7a015c01f17da007c4a880250155001e002800f000a000c091800701de027a003c0070009007e028802b0009006e01e801e80272f74012894e801b3074012895e800b00142ce800d0026006c0248c7718c631e463a8ba90b26015a00dc013001a00142ce829c80270034002859d183d0036006801d000a167424c8013005a006c071402d801a0eec002801d0932004c03d82f0801b0074002800d0972024c01e80138b3a0144053400d800a167407f400580260324017800d000a00b46008c0304da016445a402d801a0014000802d0932004407b402f801a00140178c050002032424c8011195d00be028801d18d90036064800d000a004c5ee8011005e3072006cc33000b16740028031009e316c0098be50192014c0fc89f103d2003400188c8801b00340d482d305c206ec32d4053809e00140168c24809f))) (q (ReplayFast.packedGroup 3 0x3a000c00900020032004c0090016003a004c0050011003e002800d0012008c002800f093601b2007c00f000a003411a800d000a0994000400f812e003600682b1000a2e74006c0050012033c005c0050016305418e800b800a00340058bff0936010a006c0050995002e00284cb0016004c007849b092e2544037800d01b5004e002800f12ae2fcc005800300fa067c45c8c170b26304a007c0d5000a00dc5f18115000a017c265400d800a067c007800900be000c0c481bb088e12440068be717ba2fa45f288b109160b5c0d8866d07820ef433a83610ced0036002819f0012017c06b84b30019003e002800900be) (q (ReplayFast.packedGroup 2 0x6a400880070026126401e8107032a0264516818f0a82010458280c7029d00560068005001600dc020802704ee053a008c00d000a002c00980150022059200ac00100160014009809d09660212001c00b000a002400680030026020c47d40038006002c00280d08027126c000401189320002005c0090022) (ReplayFast.packedGroup 0 0x3c000800d000a002c00480150006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21850 : (runProg 6 (evenMask 217) (s21850,get4 s21850 0) p21850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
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
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h67 h85 h89 h114 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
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
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s21850 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6462 u85 85),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1216 32),(R (R Z7123 u89 89) u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2360 48),(R (R Z7591 u98 98) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z4927⟩,⟨⟨Z335,(R Z6752 u85 85),Z335,Z335⟩,⟨(R u96 Z1600 96),(R Z7256 u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2833,(R (R Z7707 u89 89) u118 118),Z2833,Z2833⟩,Z5417⟩,⟨⟨(R Z562 u67 67),(R Z6874 u118 118),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1941,(R Z7378 u118 118),Z1941,Z1941⟩,Z3335,Z5816⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6994 u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2166,(R (R Z7474 u116 116) u118 118),Z2166,Z2166⟩,Z3668,(R Z6148 u116 116)⟩⟩,⟨⟨⟨Z183,(R (R Z6516 u89 89) u118 118),Z183,Z183⟩,⟨Z1315,(R Z7146 u116 116),Z1315,Z1315⟩,⟨(R u112 Z2428 112),(R (R Z7635 u85 85) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z5053⟩,⟨⟨(R u65 Z434 65),(R Z6788 u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1650 96),Z7298,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u122 (R u114 Z2989 114) 122),(R Z7747 u98 98),(R u122 (R u114 Z2989 114) 122),(R u122 (R u114 Z2989 114) 122)⟩,Z5487⟩,⟨⟨Z618,Z6916,Z618,Z618⟩,⟨Z2004,(R Z7410 u82 82),Z2004,Z2004⟩,Z3422,Z5966⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z7030 u118 118),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u123 Z2227 123),(R (R (R Z7507 u82 82) u85 85) u118 118),(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3800,Z6230⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),(R Z6584 u118 118),(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u96 Z1440 96),(R Z7188 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2478 112),(R (R Z7655 u85 85) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z5198⟩,⟨⟨Z488,(R (R Z6819 u85 85) u98 98),Z488,Z488⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7324,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u57 Z3111 57),(R Z7790 u118 118),(R u57 Z3111 57),(R u57 Z3111 57)⟩,Z5649⟩,⟨⟨(R Z666 u69 69),Z6945,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z2028,(R (R Z7429 u85 85) u118 118),Z2028,Z2028⟩,Z3489,Z6034⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z7073,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u112 Z2279 112),(R Z7531 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3861,(R Z6310 u98 98)⟩⟩,⟨⟨⟨Z288,(R Z6676 u118 118),Z288,Z288⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7227 u85 85) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2748,(R Z7684 u85 85),Z2748,Z2748⟩,Z5342⟩,⟨⟨Z519,(R Z6840 u98 98),Z519,Z519⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z7346 u89 89),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,(R Z3234 u59 59),Z5757⟩,⟨⟨Z723,(R (R Z6972 u85 85) u98 98),Z723,Z723⟩,⟨(R u57 Z2086 57),(R Z7449 u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3561,Z6076⟩,⟨⟨Z1148,Z7099,Z1148,Z1148⟩,⟨Z2332,(R Z7570 u85 85),Z2332,Z2332⟩,Z4789,(R Z6370 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z6472 u85 85) u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1232 96),(R Z7129 u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2375 112),Z7597,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z4981⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z6759 u118 118),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1606 96),Z7265,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2840,(R (R Z7713 u89 89) u118 118),Z2840,Z2840⟩,Z5455⟩,⟨⟨Z567,(R Z6890 u89 89),Z567,Z567⟩,⟨Z1959,(R Z7391 u118 118),Z1959,Z1959⟩,Z3352,Z5864⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7001,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u122 Z2181 122),Z7485,(R u122 Z2181 122),(R u122 Z2181 122)⟩,Z3703,Z6170⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6534 u98 98),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1363,(R Z7153 u118 118),Z1363,Z1363⟩,⟨(R u112 Z2432 112),(R (R Z7639 u85 85) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z5091⟩,⟨⟨(R u65 Z447 65),(R (R Z6796 u82 82) u98 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1654 96),(R Z7302 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),(R Z7753 u98 98),(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩,Z5508⟩,⟨⟨(R u5 Z626 5),(R Z6922 u98 98),(R u5 Z626 5),(R u5 Z626 5)⟩,⟨Z2013,Z7414,Z2013,Z2013⟩,Z3430,(R Z5982 u85 85)⟩,⟨⟨Z992,(R Z7042 u89 89),Z992,Z992⟩,⟨(R u123 Z2231 123),(R (R Z7513 u82 82) u89 89),(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3818,(R Z6248 u85 85)⟩⟩,⟨⟨⟨Z247,(R Z6608 u116 116),Z247,Z247⟩,⟨(R u96 Z1450 96),Z7193,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2482 112),(R (R Z7661 u85 85) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z5248⟩,⟨⟨Z496,(R (R Z6823 u85 85) u116 116),Z496,Z496⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7332 u85 85) u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z3134,Z7802,Z3134,Z3134⟩,Z5716⟩,⟨⟨Z676,(R Z6952 u82 82),Z676,Z676⟩,⟨(R u48 Z2045 48),(R Z7435 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3496,(R Z6046 u82 82)⟩,⟨⟨Z1095,Z7081,Z1095,Z1095⟩,⟨(R u112 Z2287 112),(R Z7539 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3868,(R Z6328 u116 116)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6723,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7231 u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R (R Z7691 u89 89) u98 98) u116 116),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z5373⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6848,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u5 Z1886 5),(R Z7352 u89 89),(R u5 Z1886 5),(R u5 Z1886 5)⟩,(R u48 (R u32 Z3280 32) 48),Z5773⟩,⟨⟨Z748,(R (R Z6976 u85 85) u116 116),Z748,Z748⟩,⟨Z2122,(R Z7455 u116 116),Z2122,Z2122⟩,Z3633,Z6106⟩,⟨⟨Z1167,(R (R Z7108 u85 85) u98 98),Z1167,Z1167⟩,⟨Z2336,(R Z7574 u85 85),Z2336,Z2336⟩,Z4812,(R (R Z6380 u82 82) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6492 u85 85),Z159,Z159⟩,⟨(R u96 Z1244 96),(R Z7133 u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2387 112),Z7611,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z5012⟩,⟨⟨Z377,Z6778,Z377,Z377⟩,⟨(R u32 Z1633 32),(R Z7273 u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R Z2887 u116 116) u118 118),(R (R Z7722 u89 89) u116 116),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩,Z5469⟩,⟨⟨Z600,Z6897,Z600,Z600⟩,⟨(R Z1974 u118 118),(R (R Z7400 u82 82) u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3392,Z5870⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7009,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2200,(R Z7494 u82 82),Z2200,Z2200⟩,Z3758,(R Z6186 u85 85)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6542 u98 98),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u123 Z1395 123),(R Z7162 u116 116),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u112 Z2437 112),(R (R Z7645 u85 85) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z5117⟩,⟨⟨Z471,(R Z6806 u85 85),Z471,Z471⟩,⟨(R u96 Z1658 96),(R (R Z7309 u82 82) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),Z7769,(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩,Z5541⟩,⟨⟨Z648,(R Z6934 u85 85),Z648,Z648⟩,⟨Z2018,Z7419,Z2018,Z2018⟩,Z3451,(R Z5992 u98 98)⟩,⟨⟨Z1005,(R Z7057 u89 89),Z1005,Z1005⟩,⟨Z2237,(R (R (R Z7517 u82 82) u89 89) u118 118),Z2237,Z2237⟩,Z3824,(R Z6270 u116 116)⟩⟩,⟨⟨⟨(R u5 Z256 5),(R Z6630 u116 116),(R u5 Z256 5),(R u5 Z256 5)⟩,⟨Z1466,(R Z7197 u118 118),Z1466,Z1466⟩,⟨(R u112 Z2487 112),(R (R Z7667 u85 85) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z5267⟩,⟨⟨Z506,(R (R Z6829 u89 89) u98 98),Z506,Z506⟩,⟨Z1821,(R Z7336 u85 85),Z1821,Z1821⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7818 u116 116) u118 118),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5728⟩,⟨⟨Z697,(R Z6960 u89 89),Z697,Z697⟩,⟨(R u112 Z2064 112),(R (R Z7439 u89 89) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3505,(R Z6056 u85 85)⟩,⟨⟨Z1114,(R (R Z7085 u82 82) u98 98),Z1114,Z1114⟩,⟨Z2315,(R (R Z7546 u82 82) u116 116),Z2315,Z2315⟩,Z3878,Z6348⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6734 u82 82),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1535 32),(R Z7237 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2787,(R Z7697 u89 89),Z2787,Z2787⟩,Z5386⟩,⟨⟨Z541,(R Z6858 u118 118),Z541,Z541⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z7363,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R u112 (R u96 Z3306 96) 112),Z5792⟩,⟨⟨Z765,(R (R Z6982 u89 89) u98 98),Z765,Z765⟩,⟨(R (R Z2135 u97 97) u121 121),Z7461,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3641,(R Z6122 u85 85)⟩,⟨⟨Z1192,(R (R Z7112 u85 85) u116 116),Z1192,Z1192⟩,⟨Z2340,(R Z7580 u89 89),Z2340,Z2340⟩,Z4861,Z6420⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6504 u89 89),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u57 Z1267 57),(R Z7139 u116 116),(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u48 Z2404 48),Z7617,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z5017⟩,⟨⟨Z392,Z6784,Z392,Z392⟩,⟨(R u96 Z1645 96),Z7289,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z7734 u98 98),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩,Z5479⟩,⟨⟨Z613,(R Z6906 u89 89),Z613,Z613⟩,⟨Z1989,(R Z7404 u82 82),Z1989,Z1989⟩,Z3413,(R Z5934 u118 118)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7016 u116 116),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2219,(R (R Z7503 u82 82) u85 85),Z2219,Z2219⟩,Z3763,Z6202⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),(R (R Z6552 u98 98) u118 118),(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u123 Z1406 123),(R Z7177 u89 89),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u112 Z2474 112),(R (R Z7651 u85 85) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z5164⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6811,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1765,(R Z7316 u82 82),Z1765,Z1765⟩,⟨Z3105,(R Z7776 u116 116),Z3105,Z3105⟩,Z5581⟩,⟨⟨Z656,Z6938,Z656,Z656⟩,⟨Z2023,(R Z7425 u85 85),Z2023,Z2023⟩,Z3460,Z6002⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z7068 u82 82),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u48 Z2261 48),(R (R Z7524 u82 82) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3830,Z6298⟩⟩,⟨⟨⟨Z263,Z6652,Z263,Z263⟩,⟨Z1486,(R Z7214 u82 82),Z1486,Z1486⟩,⟨Z2648,(R (R (R Z7673 u85 85) u116 116) u118 118),Z2648,Z2648⟩,Z5313⟩,⟨⟨Z510,(R (R Z6833 u89 89) u116 116),Z510,Z510⟩,⟨Z1851,(R Z7342 u85 85),Z1851,Z1851⟩,⟨(R Z3184 u58 58),(R Z7826 u118 118),(R Z3184 u58 58),(R Z3184 u58 58)⟩,Z5748⟩,⟨⟨Z715,(R Z6965 u116 116),Z715,Z715⟩,⟨(R u112 Z2071 112),(R Z7445 u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3553,Z6066⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z7094 u82 82),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2328,(R (R Z7560 u82 82) u118 118),Z2328,Z2328⟩,Z4741,(R (R Z6360 u82 82) u89 89)⟩⟩,⟨⟨⟨(R u5 Z303 5),Z6740,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R u96 Z1559 96),(R (R Z7243 u89 89) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2807,(R Z7701 u89 89),Z2807,Z2807⟩,Z5410⟩,⟨⟨Z554,Z6865,Z554,Z554⟩,⟨Z1930,(R Z7372 u118 118),Z1930,Z1930⟩,Z3322,Z5811⟩,⟨⟨Z775,(R (R Z6986 u89 89) u116 116),Z775,Z775⟩,⟨Z2151,(R Z7468 u116 116),Z2151,Z2151⟩,Z3647,(R Z6132 u98 98)⟩,⟨⟨(R Z1197 u85 85),(R Z7119 u89 89),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2344,(R Z7584 u89 89),Z2344,Z2344⟩,Z4872,(R (R Z6454 u85 85) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R Z6464 u85 85),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u32 Z1218 32),(R Z7124 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2361 48),(R (R Z7592 u98 98) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z4942⟩,⟨⟨Z336,(R Z6753 u89 89),Z336,Z336⟩,⟨(R u96 Z1601 96),Z7257,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7708 u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z5423⟩,⟨⟨(R Z563 u67 67),(R Z6877 u118 118),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1943,Z7379,Z1943,Z1943⟩,Z3337,Z5833⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6996 u98 98) u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u122 Z2168 122),(R Z7478 u116 116),(R u122 Z2168 122),(R u122 Z2168 122)⟩,Z3679,Z6156⟩⟩,⟨⟨⟨Z184,(R Z6520 u89 89),Z184,Z184⟩,⟨(R u122 Z1352 122),Z7148,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u112 Z2429 112),(R (R Z7636 u85 85) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z5056⟩,⟨⟨(R u65 Z437 65),Z6792,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1651 96),Z7299,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u122 (R u114 Z2992 114) 122),(R (R Z7748 u98 98) u116 116),(R u122 (R u114 Z2992 114) 122),(R u122 (R u114 Z2992 114) 122)⟩,Z5493⟩,⟨⟨(R u5 Z620 5),Z6919,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨Z2006,(R Z7411 u85 85),Z2006,Z2006⟩,Z3424,Z5970⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z7038,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2228,(R (R Z7508 u82 82) u85 85),Z2228,Z2228⟩,Z3810,Z6234⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z6588,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1444 96),(R Z7190 u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2479 112),(R Z7656 u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z5221⟩,⟨⟨Z489,(R Z6820 u85 85),Z489,Z489⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7325,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z3115,(R Z7797 u116 116),Z3115,Z3115⟩,Z5652⟩,⟨⟨(R Z669 u69 69),(R (R Z6947 u82 82) u85 85),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z2030,(R Z7430 u85 85),Z2030,Z2030⟩,Z3491,Z6038⟩,⟨⟨(R u5 Z1045 5),Z7074,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨(R u112 Z2281 112),(R Z7532 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3862,Z6314⟩⟩,⟨⟨⟨Z291,Z6716,Z291,Z291⟩,⟨(R Z1515 u89 89),(R (R Z7228 u85 85) u98 98),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2749,(R (R Z7688 u89 89) u98 98),Z2749,Z2749⟩,Z5368⟩,⟨⟨Z522,(R Z6841 u98 98),Z522,Z522⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z7347 u89 89) u116 116),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R u123 Z3248 123),Z5759⟩,⟨⟨Z724,(R Z6973 u85 85),Z724,Z724⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7452 u98 98),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3613,(R Z6078 u116 116)⟩,⟨⟨Z1160,Z7100,Z1160,Z1160⟩,⟨Z2333,(R Z7571 u85 85),Z2333,Z2333⟩,Z4802,(R Z6372 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u82 82) u98 98),(R (R Z6476 u85 85) u118 118),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u96 Z1236 96),(R Z7130 u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2376 112),Z7598,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z4987⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z6767 u85 85),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1627 32),(R Z7266 u116 116),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2841,(R Z7714 u89 89),Z2841,Z2841⟩,Z5460⟩,⟨⟨Z588,Z6893,Z588,Z588⟩,⟨(R (R Z1971 u98 98) u118 118),Z7394,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,Z3357,Z5866⟩,⟨⟨Z894,Z7002,Z894,Z894⟩,⟨(R Z2184 u98 98),(R (R Z7489 u82 82) u85 85),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3710,Z6174⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6536 u98 98),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1372,Z7154,Z1372,Z1372⟩,⟨(R u112 Z2434 112),(R (R Z7642 u85 85) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z5098⟩,⟨⟨(R u65 Z450 65),(R Z6798 u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1655 96),Z7303,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),(R (R Z7758 u98 98) u116 116),(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩,Z5511⟩,⟨⟨(R u5 Z627 5),Z6924,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨Z2014,Z7415,Z2014,Z2014⟩,Z3433,(R Z5984 u85 85)⟩,⟨⟨Z993,(R Z7043 u98 98),Z993,Z993⟩,⟨(R u123 Z2232 123),(R (R Z7514 u82 82) u89 89),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3820,(R Z6250 u89 89)⟩⟩,⟨⟨⟨(R u5 Z249 5),(R Z6612 u118 118),(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u96 Z1451 96),Z7194,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2483 112),(R (R Z7662 u85 85) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z5263⟩,⟨⟨Z500,(R (R Z6824 u85 85) u118 118),Z500,Z500⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7333 u85 85) u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z3141,(R (R Z7803 u116 116) u118 118),Z3141,Z3141⟩,Z5720⟩,⟨⟨Z678,(R (R Z6954 u82 82) u118 118),Z678,Z678⟩,⟨(R u48 Z2050 48),(R Z7436 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3498,(R Z6048 u82 82)⟩,⟨⟨Z1101,(R Z7082 u82 82),Z1101,Z1101⟩,⟨Z2292,(R (R Z7540 u82 82) u116 116),Z2292,Z2292⟩,Z3874,(R Z6330 u118 118)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6724,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1530 32),(R (R Z7232 u85 85) u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R (R Z7692 u89 89) u98 98) u118 118),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z5375⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6849,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7354 u98 98),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u48 (R u32 Z3283 32) 48),Z5785⟩,⟨⟨Z761,(R (R Z6977 u85 85) u118 118),Z761,Z761⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7456 u118 118),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3635,Z6108⟩,⟨⟨Z1180,(R Z7109 u85 85),Z1180,Z1180⟩,⟨Z2337,(R Z7577 u85 85),Z2337,Z2337⟩,Z4828,(R (R Z6384 u82 82) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z6494 u89 89) u98 98),Z161,Z161⟩,⟨(R u96 Z1245 96),(R Z7136 u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2388 112),(R Z7612 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z5014⟩,⟨⟨Z380,(R Z6779 u82 82),Z380,Z380⟩,⟨(R u32 Z1640 32),Z7274,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R Z2890 u118 118),(R (R Z7723 u89 89) u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z5472⟩,⟨⟨Z601,Z6900,Z601,Z601⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R Z7401 u82 82) u98 98),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,Z3395,Z5871⟩,⟨⟨Z936,(R Z7010 u116 116),Z936,Z936⟩,⟨Z2204,(R Z7497 u82 82),Z2204,Z2204⟩,Z3759,(R Z6188 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),(R Z6544 u98 98),(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1403,(R Z7166 u118 118),Z1403,Z1403⟩,⟨(R u48 Z2471 48),(R (R (R Z7646 u85 85) u98 98) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z5128⟩,⟨⟨Z472,(R Z6807 u89 89),Z472,Z472⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7310 u82 82) u98 98),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z3052,(R Z7770 u116 116),Z3052,Z3052⟩,Z5547⟩,⟨⟨Z650,(R Z6935 u89 89),Z650,Z650⟩,⟨Z2019,Z7422,Z2019,Z2019⟩,Z3452,Z5996⟩,⟨⟨Z1021,(R Z7058 u98 98),Z1021,Z1021⟩,⟨Z2242,(R (R Z7518 u82 82) u89 89),Z2242,Z2242⟩,Z3825,(R Z6272 u116 116)⟩⟩,⟨⟨⟨(R u5 Z257 5),(R Z6632 u116 116),(R u5 Z257 5),(R u5 Z257 5)⟩,⟨Z1483,Z7198,Z1483,Z1483⟩,⟨Z2645,(R (R Z7668 u85 85) u118 118),Z2645,Z2645⟩,Z5271⟩,⟨⟨Z507,(R Z6830 u89 89),Z507,Z507⟩,⟨Z1822,(R (R Z7337 u85 85) u116 116),Z1822,Z1822⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7819 u116 116),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5731⟩,⟨⟨Z702,(R Z6961 u98 98),Z702,Z702⟩,⟨(R u112 Z2065 112),(R Z7440 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3506,(R Z6058 u89 89)⟩,⟨⟨Z1119,(R Z7087 u82 82),Z1119,Z1119⟩,⟨Z2316,(R (R Z7547 u82 82) u118 118),Z2316,Z2316⟩,Z3880,(R Z6352 u82 82)⟩⟩,⟨⟨⟨Z299,(R Z6736 u85 85),Z299,Z299⟩,⟨(R u96 Z1548 96),(R Z7239 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2795,(R Z7698 u89 89),Z2795,Z2795⟩,Z5389⟩,⟨⟨Z542,Z6862,Z542,Z542⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z7369,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R u112 (R u96 Z3309 96) 112),Z5794⟩,⟨⟨Z768,(R Z6983 u89 89),Z768,Z768⟩,⟨Z2136,(R Z7462 u116 116),Z2136,Z2136⟩,Z3642,(R Z6126 u89 89)⟩,⟨⟨Z1193,(R (R Z7113 u85 85) u118 118),Z1193,Z1193⟩,⟨Z2341,(R Z7581 u89 89),Z2341,Z2341⟩,Z4862,(R Z6428 u116 116)⟩⟩⟩,⟨⟨⟨⟨Z178,(R Z6506 u89 89),Z178,Z178⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z7140 u118 118),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2406 48),(R Z7619 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z5019⟩,⟨⟨Z403,Z6785,Z403,Z403⟩,⟨(R u96 Z1646 96),(R Z7293 u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z7741 u98 98),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩,Z5480⟩,⟨⟨Z614,Z6909,Z614,Z614⟩,⟨Z1993,(R (R Z7405 u82 82) u116 116),Z1993,Z1993⟩,Z3417,Z5954⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7017 u118 118),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u123 Z2223 123),(R (R Z7504 u82 82) u85 85),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3793,Z6206⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),(R Z6556 u98 98),(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u32 Z1420 32),Z7180,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2475 112),(R Z7652 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z5177⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6814,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7319 u82 82),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u57 Z3106 57),(R Z7777 u118 118),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z5613⟩,⟨⟨Z657,Z6939,Z657,Z657⟩,⟨Z2024,(R Z7426 u85 85),Z2024,Z2024⟩,Z3462,(R Z6006 u116 116)⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R Z7070 u85 85),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u112 Z2269 112),(R (R (R Z7525 u82 82) u98 98) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3854,(R Z6302 u85 85)⟩⟩,⟨⟨⟨Z267,(R (R Z6656 u116 116) u118 118),Z267,Z267⟩,⟨Z1502,(R Z7216 u89 89),Z1502,Z1502⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7674 u85 85) u116 116),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z5330⟩,⟨⟨Z511,(R (R Z6834 u89 89) u118 118),Z511,Z511⟩,⟨Z1853,(R (R Z7343 u89 89) u98 98),Z1853,Z1853⟩,⟨(R u122 Z3190 122),Z7829,(R u122 Z3190 122),(R u122 Z3190 122)⟩,Z5750⟩,⟨⟨Z719,(R Z6966 u118 118),Z719,Z719⟩,⟨(R u112 Z2073 112),(R Z7446 u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3555,Z6070⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z7095 u85 85),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2329,(R (R Z7567 u85 85) u89 89),Z2329,Z2329⟩,Z4758,(R (R Z6362 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u5 Z304 5),Z6741,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R u96 Z1561 96),(R Z7247 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7704 u89 89),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z5411⟩,⟨⟨Z557,Z6868,Z557,Z557⟩,⟨Z1931,Z7373,Z1931,Z1931⟩,Z3328,Z5812⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6987 u89 89) u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2154,(R Z7469 u118 118),Z2154,Z2154⟩,Z3649,Z6134⟩,⟨⟨(R Z1198 u85 85),(R Z7120 u89 89),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2345,(R Z7587 u89 89),Z2345,Z2345⟩,Z4874,(R (R Z6456 u85 85) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),(R Z6466 u85 85),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1221 32),(R Z7127 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2363 48),(R Z7593 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z4956⟩,⟨⟨Z346,Z6756,Z346,Z346⟩,⟨(R u96 Z1604 96),Z7258,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7711 u89 89),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z5427⟩,⟨⟨(R Z564 u67 67),Z6886,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1948,Z7382,Z1948,Z1948⟩,Z3339,Z5848⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6997 u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2169,(R Z7479 u118 118),Z2169,Z2169⟩,Z3697,Z6166⟩⟩,⟨⟨⟨Z186,(R Z6530 u89 89),Z186,Z186⟩,⟨(R (R Z1354 u82 82) u89 89),Z7151,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 Z2430 112),(R (R (R Z7637 u85 85) u89 89) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z5063⟩,⟨⟨(R u65 Z441 65),(R (R Z6794 u82 82) u85 85),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1652 96),Z7300,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R Z7749 u98 98) u118 118),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩,Z5502⟩,⟨⟨Z621,(R Z6920 u85 85),Z621,Z621⟩,⟨Z2007,(R Z7412 u89 89),Z2007,Z2007⟩,Z3427,(R Z5974 u82 82)⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z7039 u82 82),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u123 Z2229 123),(R (R Z7511 u82 82) u85 85),(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3813,(R Z6238 u82 82)⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z6602,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u96 Z1445 96),(R Z7191 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2480 112),(R Z7659 u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z5225⟩,⟨⟨Z491,(R Z6821 u85 85),Z491,Z491⟩,⟨Z1796,(R Z7326 u116 116),Z1796,Z1796⟩,⟨(R u57 Z3117 57),(R Z7798 u118 118),(R u57 Z3117 57),(R u57 Z3117 57)⟩,Z5709⟩,⟨⟨(R Z670 u69 69),(R (R Z6948 u82 82) u89 89),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u48 Z2032 48),(R Z7433 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3493,Z6042⟩,⟨⟨(R u5 Z1050 5),Z7075,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R u112 Z2285 112),(R Z7535 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3863,Z6317⟩⟩,⟨⟨⟨Z292,(R Z6719 u85 85),Z292,Z292⟩,⟨(R Z1516 u85 85),(R Z7229 u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2750,(R (R Z7689 u89 89) u98 98),Z2750,Z2750⟩,Z5371⟩,⟨⟨Z531,(R (R Z6842 u98 98) u116 116),Z531,Z531⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z7348 u89 89) u118 118),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,Z3261,Z5760⟩,⟨⟨Z735,(R Z6974 u85 85),Z735,Z735⟩,⟨Z2110,Z7453,Z2110,Z2110⟩,Z3616,(R Z6084 u118 118)⟩,⟨⟨Z1161,Z7106,Z1161,Z1161⟩,⟨Z2334,(R (R Z7572 u85 85) u116 116),Z2334,Z2334⟩,Z4803,(R Z6374 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6480 u85 85),Z141,Z141⟩,⟨(R u96 Z1238 96),(R (R Z7131 u98 98) u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2378 112),Z7604,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z4992⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z6768 u89 89),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1628 32),Z7271,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2847,(R (R (R Z7718 u89 89) u116 116) u118 118),Z2847,Z2847⟩,Z5463⟩,⟨⟨Z591,Z6894,Z591,Z591⟩,⟨(R Z1972 u98 98),(R Z7398 u82 82),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3359,Z5867⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7004 u118 118),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2189,(R (R Z7490 u82 82) u89 89),Z2189,Z2189⟩,Z3739,(R Z6178 u82 82)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6538 u98 98),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1374,Z7157,Z1374,Z1374⟩,⟨(R u112 Z2435 112),(R (R Z7643 u85 85) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z5101⟩,⟨⟨(R Z455 u89 89),(R Z6799 u82 82),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u96 Z1656 96),Z7306,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u123 (R Z3048 u121 121) 123),(R (R Z7762 u98 98) u118 118),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩,Z5534⟩,⟨⟨(R u5 Z632 5),Z6931,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨Z2015,Z7416,Z2015,Z2015⟩,Z3434,(R Z5986 u89 89)⟩,⟨⟨Z999,Z7046,Z999,Z999⟩,⟨(R u123 Z2234 123),(R (R Z7515 u82 82) u89 89),(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3821,(R Z6254 u98 98)⟩⟩,⟨⟨⟨(R u5 Z250 5),Z6616,(R u5 Z250 5),(R u5 Z250 5)⟩,⟨(R u96 Z1456 96),Z7195,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2484 112),(R Z7663 u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z5264⟩,⟨⟨Z502,(R Z6825 u85 85),Z502,Z502⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7334 u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7804 u116 116),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5721⟩,⟨⟨Z693,(R Z6958 u82 82),Z693,Z693⟩,⟨(R u112 Z2058 112),(R Z7437 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3500,Z6050⟩,⟨⟨Z1102,(R (R Z7083 u82 82) u85 85),Z1102,Z1102⟩,⟨Z2295,(R Z7542 u82 82),Z2295,Z2295⟩,Z3875,(R Z6332 u118 118)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6730,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1531 32),(R (R Z7233 u85 85) u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7693 u89 89) u98 98),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z5378⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6856,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1899,(R Z7361 u98 98),Z1899,Z1899⟩,(R u48 (R u32 Z3284 32) 48),Z5787⟩,⟨⟨Z763,(R Z6978 u85 85),Z763,Z763⟩,⟨(R (R Z2133 u97 97) u121 121),Z7457,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3637,Z6110⟩,⟨⟨Z1184,(R Z7110 u85 85),Z1184,Z1184⟩,⟨Z2338,(R (R Z7578 u89 89) u98 98),Z2338,Z2338⟩,Z4839,(R Z6388 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R (R Z6496 u89 89) u98 98),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1250,Z7137,Z1250,Z1250⟩,⟨(R u112 Z2389 112),(R Z7613 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z5015⟩,⟨⟨Z383,(R Z6781 u85 85),Z383,Z383⟩,⟨(R u32 Z1642 32),Z7277,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R Z7726 u89 89) u118 118),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z5473⟩,⟨⟨Z606,Z6902,Z606,Z606⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z7402 u82 82),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,Z3399,Z5872⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z7011 u118 118),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z2217,(R (R (R Z7501 u82 82) u85 85) u89 89),Z2217,Z2217⟩,Z3761,(R Z6190 u89 89)⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),(R (R Z6546 u98 98) u116 116),(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u123 Z1404 123),Z7173,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u112 Z2472 112),(R (R (R Z7647 u85 85) u98 98) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z5148⟩,⟨⟨Z475,(R Z6808 u98 98),Z475,Z475⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7312 u82 82),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7771 u118 118),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩,Z5548⟩,⟨⟨Z651,(R Z6936 u98 98),Z651,Z651⟩,⟨Z2021,(R (R Z7423 u85 85) u89 89),Z2021,Z2021⟩,Z3455,Z5998⟩,⟨⟨Z1023,Z7061,Z1023,Z1023⟩,⟨(R u48 Z2254 48),(R (R Z7521 u82 82) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3827,Z6280⟩⟩,⟨⟨⟨Z261,(R Z6636 u118 118),Z261,Z261⟩,⟨Z1484,Z7201,Z1484,Z1484⟩,⟨Z2646,(R Z7669 u85 85),Z2646,Z2646⟩,Z5272⟩,⟨⟨Z508,(R Z6831 u89 89),Z508,Z508⟩,⟨Z1828,(R (R Z7338 u85 85) u118 118),Z1828,Z1828⟩,⟨Z3158,(R Z7822 u116 116),Z3158,Z3158⟩,Z5743⟩,⟨⟨Z704,Z6963,Z704,Z704⟩,⟨(R u112 Z2067 112),(R Z7443 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3521,(R Z6062 u98 98)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7088 u82 82),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2326,(R Z7548 u82 82),Z2326,Z2326⟩,Z3881,(R (R Z6354 u82 82) u85 85)⟩⟩,⟨⟨⟨Z300,(R Z6737 u89 89),Z300,Z300⟩,⟨(R u96 Z1549 96),(R Z7240 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2796,(R (R Z7699 u89 89) u116 116),Z2796,Z2796⟩,Z5399⟩,⟨⟨Z550,(R Z6863 u116 116),Z550,Z550⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z7370,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R u112 (R u96 Z3310 96) 112),Z5798⟩,⟨⟨Z773,(R Z6984 u89 89),Z773,Z773⟩,⟨Z2141,(R Z7463 u118 118),Z2141,Z2141⟩,Z3644,(R Z6128 u89 89)⟩,⟨⟨(R Z1195 u85 85),(R Z7117 u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2342,(R (R Z7582 u89 89) u116 116),Z2342,Z2342⟩,Z4863,(R (R Z6450 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z179,(R Z6508 u89 89),Z179,Z179⟩,⟨Z1307,Z7144,Z1307,Z1307⟩,⟨(R u48 Z2409 48),(R (R (R Z7633 u85 85) u89 89) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z5025⟩,⟨⟨Z404,Z6786,Z404,Z404⟩,⟨(R u96 Z1647 96),(R Z7295 u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u122 Z2984 122),(R (R Z7742 u98 98) u116 116),(R u122 Z2984 122),(R u122 Z2984 122)⟩,Z5484⟩,⟨⟨Z616,Z6910,Z616,Z616⟩,⟨Z1994,(R (R Z7406 u82 82) u118 118),Z1994,Z1994⟩,Z3418,Z5958⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z7021,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2224,(R (R Z7505 u82 82) u85 85),Z2224,Z2224⟩,Z3794,(R Z6212 u116 116)⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z6572,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u32 Z1431 32),Z7181,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2476 112),(R Z7653 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z5189⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6817,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7320 u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z3108,Z7778,Z3108,Z3108⟩,Z5621⟩,⟨⟨Z663,(R Z6940 u116 116),Z663,Z663⟩,⟨Z2025,(R Z7427 u85 85),Z2025,Z2025⟩,Z3463,(R Z6008 u116 116)⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R Z7071 u89 89),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u112 Z2273 112),(R (R Z7527 u82 82) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3859,(R Z6304 u85 85)⟩⟩,⟨⟨⟨Z284,(R Z6660 u116 116),Z284,Z284⟩,⟨Z1508,Z7220,Z1508,Z1508⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7677 u85 85) u116 116),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z5336⟩,⟨⟨Z512,(R Z6835 u89 89),Z512,Z512⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z7344 u89 89),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u122 Z3191 122),(R Z7839 u116 116),(R u122 Z3191 122),(R u122 Z3191 122)⟩,Z5751⟩,⟨⟨Z720,Z6970,Z720,Z720⟩,⟨(R u112 Z2074 112),(R (R Z7447 u98 98) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3559,Z6072⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z7096 u89 89),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2330,(R (R Z7568 u85 85) u98 98),Z2330,Z2330⟩,Z4767,(R (R Z6364 u82 82) u98 98)⟩⟩,⟨⟨⟨Z308,Z6747,Z308,Z308⟩,⟨(R u32 Z1582 32),(R Z7249 u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7705 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z5413⟩,⟨⟨(R Z559 u67 67),(R Z6870 u116 116),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1934,Z7376,Z1934,Z1934⟩,Z3331,Z5813⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6988 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z2159 u58 58),Z7470,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3651,Z6142⟩,⟨⟨(R Z1200 u85 85),(R Z7121 u89 89),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2351 48),(R Z7589 u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z4875,(R Z6458 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),(R Z6468 u85 85),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1229 96),(R Z7128 u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2364 48),(R Z7596 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z4957⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z6757,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1605 96),Z7264,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7712 u89 89) u116 116),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z5430⟩,⟨⟨Z565,(R Z6889 u85 85),Z565,Z565⟩,⟨Z1954,(R Z7387 u116 116),Z1954,Z1954⟩,Z3351,Z5862⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7000 u98 98),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u122 Z2172 122),(R Z7482 u118 118),(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3699,Z6168⟩⟩,⟨⟨⟨Z187,(R Z6532 u89 89),Z187,Z187⟩,⟨Z1360,(R Z7152 u116 116),Z1360,Z1360⟩,⟨(R u112 Z2431 112),(R (R (R Z7638 u85 85) u89 89) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z5078⟩,⟨⟨(R u65 Z443 65),(R (R Z6795 u82 82) u89 89),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1653 96),(R Z7301 u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u123 Z3044 123),(R Z7750 u98 98),(R u123 Z3044 123),(R u123 Z3044 123)⟩,Z5505⟩,⟨⟨Z622,(R Z6921 u89 89),Z622,Z622⟩,⟨Z2010,(R Z7413 u98 98),Z2010,Z2010⟩,Z3428,Z5980⟩,⟨⟨Z989,(R Z7041 u85 85),Z989,Z989⟩,⟨Z2230,(R (R (R Z7512 u82 82) u89 89) u98 98),Z2230,Z2230⟩,Z3816,(R Z6246 u85 85)⟩⟩,⟨⟨⟨(R u5 Z218 5),Z6604,(R u5 Z218 5),(R u5 Z218 5)⟩,⟨(R u96 Z1446 96),(R Z7192 u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2481 112),(R Z7660 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z5237⟩,⟨⟨Z492,(R Z6822 u85 85),Z492,Z492⟩,⟨(R (R Z1813 u67 67) u97 97),Z7328,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z3121,Z7799,Z3121,Z3121⟩,Z5713⟩,⟨⟨Z671,(R Z6951 u82 82),Z671,Z671⟩,⟨(R u48 Z2044 48),(R (R Z7434 u89 89) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3495,Z6044⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z7076 u116 116),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u112 Z2286 112),(R Z7538 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3866,Z6318⟩⟩,⟨⟨⟨Z293,(R Z6720 u89 89),Z293,Z293⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7230 u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2754,(R (R Z7690 u89 89) u98 98),Z2754,Z2754⟩,Z5372⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6847 u98 98),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1871,(R Z7349 u89 89),Z1871,Z1871⟩,Z3264,Z5770⟩,⟨⟨Z747,(R Z6975 u85 85),Z747,Z747⟩,⟨Z2116,Z7454,Z2116,Z2116⟩,Z3632,Z6102⟩,⟨⟨Z1164,(R (R Z7107 u85 85) u89 89),Z1164,Z1164⟩,⟨Z2335,(R (R Z7573 u85 85) u118 118),Z2335,Z2335⟩,Z4804,(R Z6376 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6490 u85 85),Z158,Z158⟩,⟨(R u96 Z1241 96),(R (R Z7132 u98 98) u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2385 112),Z7605,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z5002⟩,⟨⟨Z353,Z6771,Z353,Z353⟩,⟨(R u32 Z1632 32),(R Z7272 u116 116),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2864,(R (R Z7719 u89 89) u116 116),Z2864,Z2864⟩,Z5464⟩,⟨⟨Z595,(R Z6895 u116 116),Z595,Z595⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z7399 u82 82) u85 85),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,Z3361,Z5869⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7008,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2191,(R (R Z7491 u82 82) u98 98),Z2191,Z2191⟩,Z3756,(R Z6180 u82 82)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6540 u98 98),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1394,(R (R Z7158 u116 116) u118 118),Z1394,Z1394⟩,⟨(R u112 Z2436 112),(R (R Z7644 u85 85) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z5105⟩,⟨⟨Z459,(R Z6805 u82 82),Z459,Z459⟩,⟨(R u96 Z1657 96),(R (R Z7308 u82 82) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),(R Z7765 u98 98),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩,Z5538⟩,⟨⟨Z645,(R Z6932 u82 82),Z645,Z645⟩,⟨Z2016,(R Z7417 u116 116),Z2016,Z2016⟩,Z3437,(R Z5990 u98 98)⟩,⟨⟨Z1004,Z7052,Z1004,Z1004⟩,⟨(R u123 Z2235 123),(R (R (R Z7516 u82 82) u89 89) u116 116),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3823,Z6266⟩⟩,⟨⟨⟨(R u5 Z251 5),Z6628,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u96 Z1458 96),(R Z7196 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2485 112),(R Z7666 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z5266⟩,⟨⟨Z503,(R Z6828 u85 85),Z503,Z503⟩,⟨Z1818,(R Z7335 u85 85),Z1818,Z1818⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7807 u116 116),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5723⟩,⟨⟨Z695,(R Z6959 u85 85),Z695,Z695⟩,⟨(R u112 Z2061 112),(R (R Z7438 u89 89) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3501,(R Z6054 u85 85)⟩,⟨⟨Z1105,(R (R Z7084 u82 82) u89 89),Z1105,Z1105⟩,⟨Z2312,(R Z7545 u82 82),Z2312,Z2312⟩,Z3876,Z6336⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6733,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1534 32),(R Z7234 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7696 u89 89) u98 98),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z5381⟩,⟨⟨Z539,(R Z6857 u116 116),Z539,Z539⟩,⟨(R (R Z1919 u69 69) u97 97),Z7362,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u112 (R u96 Z3300 96) 112),Z5788⟩,⟨⟨Z764,(R Z6981 u85 85),Z764,Z764⟩,⟨(R (R Z2134 u97 97) u121 121),Z7460,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3639,(R Z6114 u82 82)⟩,⟨⟨Z1191,(R Z7111 u85 85),Z1191,Z1191⟩,⟨Z2339,(R Z7579 u89 89),Z2339,Z2339⟩,Z4859,(R Z6410 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6502 u89 89),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u57 Z1258 57),Z7138,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u112 Z2390 112),Z7614,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z5016⟩,⟨⟨Z386,(R Z6782 u89 89),Z386,Z386⟩,⟨(R u96 Z1643 96),(R Z7282 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7729 u89 89),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z5477⟩,⟨⟨Z612,(R Z6905 u85 85),Z612,Z612⟩,⟨Z1977,(R Z7403 u82 82),Z1977,Z1977⟩,Z3412,Z5922⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z7015,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u123 Z2218 123),(R (R (R Z7502 u82 82) u85 85) u98 98),(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3762,(R Z6194 u98 98)⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),(R (R Z6548 u98 98) u116 116),(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u123 Z1405 123),(R Z7176 u85 85),(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u112 Z2473 112),(R (R Z7648 u85 85) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z5150⟩,⟨⟨Z478,Z6810,Z478,Z478⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7313 u82 82),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7775,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩,Z5555⟩,⟨⟨Z654,Z6937,Z654,Z654⟩,⟨Z2022,(R (R Z7424 u85 85) u98 98),Z2022,Z2022⟩,Z3456,Z6000⟩,⟨⟨(R Z1036 u82 82),Z7067,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u48 Z2255 48),(R (R Z7523 u82 82) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3829,(R Z6294 u82 82)⟩⟩,⟨⟨⟨Z262,Z6640,Z262,Z262⟩,⟨Z1485,(R (R Z7203 u82 82) u85 85),Z1485,Z1485⟩,⟨Z2647,(R Z7672 u85 85),Z2647,Z2647⟩,Z5308⟩,⟨⟨Z509,(R Z6832 u89 89),Z509,Z509⟩,⟨Z1834,(R Z7339 u85 85),Z1834,Z1834⟩,⟨(R Z3181 u58 58),(R Z7823 u118 118),(R Z3181 u58 58),(R Z3181 u58 58)⟩,Z5744⟩,⟨⟨Z706,Z6964,Z706,Z706⟩,⟨(R u112 Z2070 112),(R Z7444 u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3531,(R Z6064 u98 98)⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R Z7089 u82 82) u116 116),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2327,(R Z7551 u82 82),Z2327,Z2327⟩,Z3885,(R (R Z6356 u82 82) u85 85)⟩⟩,⟨⟨⟨(R u5 Z302 5),(R Z6738 u98 98),(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u96 Z1556 96),(R (R Z7242 u89 89) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2797,(R (R Z7700 u89 89) u118 118),Z2797,Z2797⟩,Z5404⟩,⟨⟨Z551,(R Z6864 u118 118),Z551,Z551⟩,⟨Z1924,(R Z7371 u116 116),Z1924,Z1924⟩,Z3318,Z5809⟩,⟨⟨Z774,(R Z6985 u89 89),Z774,Z774⟩,⟨Z2145,Z7464,Z2145,Z2145⟩,Z3645,(R Z6130 u98 98)⟩,⟨⟨(R Z1196 u85 85),(R (R Z7118 u89 89) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2343,(R (R Z7583 u89 89) u118 118),Z2343,Z2343⟩,Z4867,(R (R Z6452 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z181,(R (R Z6512 u89 89) u116 116),Z181,Z181⟩,⟨Z1312,Z7145,Z1312,Z1312⟩,⟨(R u48 Z2411 48),(R (R Z7634 u85 85) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z5027⟩,⟨⟨Z405,(R Z6787 u116 116),Z405,Z405⟩,⟨(R u96 Z1649 96),(R Z7296 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u122 (R u114 Z2986 114) 122),(R (R Z7743 u98 98) u118 118),(R u122 (R u114 Z2986 114) 122),(R u122 (R u114 Z2986 114) 122)⟩,Z5486⟩,⟨⟨Z617,(R Z6911 u116 116),Z617,Z617⟩,⟨Z1996,(R Z7407 u82 82),Z1996,Z1996⟩,Z3420,Z5962⟩,⟨⟨Z967,(R Z7026 u116 116),Z967,Z967⟩,⟨(R u123 Z2225 123),(R (R (R Z7506 u82 82) u85 85) u116 116),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3799,(R Z6216 u118 118)⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),(R Z6580 u116 116),(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1432 32),Z7187,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2477 112),(R (R Z7654 u85 85) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z5192⟩,⟨⟨Z486,(R (R Z6818 u85 85) u89 89),Z486,Z486⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7321 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z3109,Z7781,Z3109,Z3109⟩,Z5648⟩,⟨⟨(R Z665 u69 69),(R Z6941 u118 118),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z2027,(R (R Z7428 u85 85) u116 116),Z2027,Z2027⟩,Z3488,Z6030⟩,⟨⟨(R Z1040 u116 116),(R Z7072 u98 98),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u112 Z2275 112),(R (R Z7530 u82 82) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3860,(R Z6308 u89 89)⟩⟩,⟨⟨⟨Z286,(R Z6672 u116 116),Z286,Z286⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7221 u116 116),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7681 u85 85) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z5337⟩,⟨⟨Z518,(R Z6838 u89 89),Z518,Z518⟩,⟨(R Z1866 u98 98),(R Z7345 u89 89),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z3211,Z5752⟩,⟨⟨Z721,(R (R Z6971 u85 85) u89 89),Z721,Z721⟩,⟨Z2083,(R (R Z7448 u98 98) u118 118),Z2083,Z2083⟩,Z3560,Z6074⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z7097 u98 98),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2331,(R Z7569 u85 85),Z2331,Z2331⟩,Z4774,(R Z6368 u82 82)⟩⟩,⟨⟨⟨Z309,Z6749,Z309,Z309⟩,⟨(R u96 Z1599 96),(R Z7250 u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2823,(R (R Z7706 u89 89) u116 116),Z2823,Z2823⟩,Z5414⟩,⟨⟨(R Z560 u67 67),(R Z6873 u116 116),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1936,(R Z7377 u116 116),Z1936,Z1936⟩,Z3333,Z5815⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6991 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u122 Z2165 122),Z7473,(R u122 Z2165 122),(R u122 Z2165 122)⟩,Z3665,(R Z6146 u116 116)⟩,⟨⟨(R u32 Z1210 32),(R (R Z7122 u89 89) u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2359 48),(R Z7590 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z4911,(R Z6460 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21850 ok21850)
