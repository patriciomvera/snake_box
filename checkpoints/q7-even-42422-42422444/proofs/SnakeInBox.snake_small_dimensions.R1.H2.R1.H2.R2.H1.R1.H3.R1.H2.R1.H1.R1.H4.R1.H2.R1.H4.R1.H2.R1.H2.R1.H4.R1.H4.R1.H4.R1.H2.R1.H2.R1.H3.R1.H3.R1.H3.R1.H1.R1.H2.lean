import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s24132 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 8855401018067335692328) (lf 22541666230281) (lf 22541666230281)) (node (lf 32439015923739) (lf 882782497342275596) (lf 32439015923739) (lf 32439015923739)) (lf 14967070935) (lf 3547567)) (node (node (lf 14429905055) (lf 9371909869724328706120) (lf 14429905055) (lf 14429905055)) (node (lf 1548473) (lf 882790196608270362) (lf 1548473) (lf 1548473)) (lf 136905372803273) (lf 3440961)) (node (node (lf 160532187643941) (lf 17247862798) (lf 160532187643941) (lf 160532187643941)) (node (lf 51132458688525) (lf 1044928579286925354) (lf 51132458688525) (lf 51132458688525)) (lf 8255332403) (lf 3342709)) (node (node (lf 3288670225) (lf 16375881844) (lf 3288670225) (lf 3288670225)) (lf 8120901719) (lf 69827377979483) (lf 9371846792941266337816))) (node (node (node (lf 95118293082253) (lf 8855247897879028072492) (lf 95118293082253) (lf 95118293082253)) (node (lf 1126004372998013082) (lf 137448349712396) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 106390194915959185433296928) (lf 3457297)) (node (node (lf 6107144219) (lf 9298276037806919712880) (lf 6107144219) (lf 6107144219)) (node (lf 178126521466949) (lf 11006427172) (lf 178126521466949) (lf 178126521466949)) (lf 7181262891) (lf 3457353)) (node (node (lf 57727112241189) (lf 1157560355171254308) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 127550597431346) (lf 1695823) (lf 1695823)) (lf 139104664576213) (lf 3441021)) (node (node (lf 3959873587) (lf 882782497342062600) (lf 3959873587) (lf 3959873587)) (lf 14564270233) (lf 9298289549712696230074) (lf 7600842270470639566876))) (node (node (node (lf 9346855575561) (lf 9372026947921477763116) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091053) (lf 127550328553486) (lf 16980091053) (lf 16980091053)) (lf 942187) (lf 3473695)) (node (node (lf 10478020867438799962124) (lf 17247551496) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 57729796874311) (lf 137447141163046) (lf 57729796874311) (lf 57729796874311)) (lf 13429788193594314408012) (lf 3391835)) (node (node (lf 1342130966965370923) (lf 141300398063666) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14027448525) (lf 1126007667170312260) (lf 14027448525) (lf 14027448525)) (lf 66528440148023) (lf 6862900443329807499280)) (node (node (lf 16443154597) (lf 7248068616) (lf 16443154597) (lf 16443154597)) (lf 1126021967399051466) (lf 1153060609606975708) (lf 9372026939125384740892))) (node (node (node (lf 14295474329) (lf 9372026953419035902006) (lf 14295474329) (lf 14295474329)) (node (lf 17114325175) (lf 134148204101646) (lf 17114325175) (lf 17114325175)) (lf 1908967) (lf 3162411)) (node (node (lf 14966579355) (lf 17248124940) (lf 14966579355) (lf 14966579355)) (node (lf 1486237360290627659) (lf 1125993373518676010) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1144046262452601006) (lf 3178857)) (node (node (lf 97318390243469) (lf 573473) (lf 97318390243469) (lf 97318390243469)) (node (lf 134704738771141) (lf 137452510462026) (lf 134704738771141) (lf 134704738771141)) (lf 2039929) (lf 9371864802941729341456)) (node (node (lf 8120639541) (lf 884744) (lf 8120639541) (lf 8120639541)) (lf 14832804045) (lf 1056893) (lf 9298140884738121613342)))) (node (node (node (node (lf 1188972293469110281) (lf 9298275998224501112872) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 94905178124558541550665754) (lf 9395650572) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14967038159) (lf 3326217)) (node (node (lf 1261056276323049480) (lf 9372081006510169096264) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 1515697) (lf 111061009776666) (lf 1515697) (lf 1515697)) (lf 9150666052579048063176) (lf 3547567)) (node (node (lf 125906229502117) (lf 84671052955674) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082885) (lf 1107993268392067122) (lf 114912724082885) (lf 114912724082885)) (lf 137455464251635) (lf 3408249)) (node (node (lf 11879702697) (lf 16509837430) (lf 11879702697) (lf 11879702697)) (lf 5973385241) (lf 114248139091603013227069498) (lf 6346391615862070296604))) (node (node (node (lf 112160656195725) (lf 7379535393577343860780) (lf 112160656195725) (lf 112160656195725)) (node (lf 4094074909) (lf 90167201529870) (lf 4094074909) (lf 4094074909)) (lf 2105567) (lf 3473689)) (node (node (lf 50031738740763) (lf 141303619682337) (lf 50031738740763) (lf 50031738740763)) (node (lf 125358017413317) (lf 134151425392676) (lf 125358017413317) (lf 125358017413317)) (lf 16846250187) (lf 3244363)) (node (node (lf 128104984289445) (lf 111061479538726) (lf 128104984289445) (lf 128104984289445)) (node (lf 14966972619) (lf 1126034055449444402) (lf 14966972619) (lf 14966972619)) (lf 136905641074869) (lf 3408255)) (node (node (lf 1482805) (lf 114696) (lf 1482805) (lf 1482805)) (lf 67626206978075) (lf 68727732084829) (lf 8855274910680699322396))) (node (node (node (lf 44531361898505) (lf 8043618184630142189620) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228341791) (lf 13153894414) (lf 4228341791) (lf 4228341791)) (lf 1990885) (lf 3195173)) (node (node (lf 10537361549) (lf 141302814277640) (lf 10537361549) (lf 10537361549)) (node (lf 99135754527527676485861384) (lf 111057922768934) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 17114734827) (lf 3408225)) (node (node (lf 128655344124075) (lf 141302814277682) (lf 128655344124075) (lf 128655344124075)) (node (lf 14027432137) (lf 15570108486) (lf 14027432137) (lf 14027432137)) (lf 140204444672243) (lf 6641602564839673528336)) (node (node (lf 34638307680295) (lf 1107978974740693000) (lf 34638307680295) (lf 34638307680295)) (lf 6241869909) (lf 115457138711704186634616894) (lf 8043564129339985739806))) (node (node (node (lf 14228357272) (lf 9298059835337991585850) (lf 14228357272) (lf 14228357272)) (node (lf 516153) (lf 7231862351899992031258) (lf 516153) (lf 516153)) (lf 66528037642313) (lf 3326251)) (node (node (lf 270367) (lf 88521021014030) (lf 270367) (lf 270367)) (node (lf 120410416455883) (lf 9224254835848416624682) (lf 120410416455883) (lf 120410416455883)) (lf 13577380161132188794928) (lf 3178861)) (node (node (lf 846773498580074636) (lf 127554154201158) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832804037) (lf 137454523727976) (lf 14832804037) (lf 14832804037)) (lf 113643749955258445950943288) (lf 6862891440528599253016)) (node (node (lf 12416639157) (lf 1126027458379579400) (lf 12416639157) (lf 12416639157)) (lf 14832738461) (lf 2105597) (lf 7379472340983537303592)))) (node (node (node (node (lf 24740957921293) (lf 6715425585324827770924) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015911211163) (lf 9395814412) (lf 105015911211163) (lf 105015911211163)) (lf 14966972575) (lf 3326221)) (node (node (lf 1515673) (lf 9372081008709192351820) (lf 1515673) (lf 1515673)) (node (lf 2105521) (lf 135250265948186) (lf 2105521) (lf 2105521)) (lf 9150666052579047833768) (lf 3260741)) (node (node (lf 125356406571173) (lf 10335821850) (lf 125356406571173) (lf 125356406571173)) (node (lf 121509793849485) (lf 13556596786) (lf 121509793849485) (lf 121509793849485)) (lf 68727597867061) (lf 3506553)) (node (node (lf 11879686289) (lf 141302814310504) (lf 11879686289) (lf 11879686289)) (lf 14564384981) (lf 140204713140443) (lf 8043492070646436053020))) (node (node (node (lf 25840603766799) (lf 7896107278036934131756) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107741) (lf 93461844148238) (lf 8389107741) (lf 8389107741)) (lf 2105565) (lf 3391773)) (node (node (lf 120409073901723) (lf 2214707208) (lf 120409073901723) (lf 120409073901723)) (node (lf 179225630408775) (lf 882798990016725030) (lf 179225630408775) (lf 179225630408775)) (lf 62129722712141) (lf 3391829)) (node (node (lf 127555161366692) (lf 17247862822) (lf 127555161366692) (lf 127555161366692)) (node (lf 5436465225) (lf 909834884116725828) (lf 5436465225) (lf 5436465225)) (lf 9298276040563618513076) (lf 3539327)) (node (node (lf 64325524299813) (lf 137447140868104) (lf 64325524299813) (lf 64325524299813)) (lf 104576584825608357357895706) (lf 68727329366077) (lf 9371846795140289593372))) (node (node (node (lf 82209907429036952849055752) (lf 9297996782744185028662) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8523341879) (lf 111057922768910) (lf 8523341879) (lf 8523341879)) (lf 133056612319460) (lf 3326245)) (node (node (lf 1302559) (lf 88520081391628) (lf 1302559) (lf 1302559)) (node (lf 118761216090308) (lf 16375513126) (lf 118761216090308) (lf 118761216090308)) (lf 17114734767) (lf 3514795)) (node (node (lf 59926403964941) (lf 141304022384690) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399313) (lf 16778215494) (lf 14027399313) (lf 14027399313)) (lf 136905775308983) (lf 8043555114444149587984)) (node (node (lf 16577454263) (lf 137447141163016) (lf 16577454263) (lf 16577454263)) (lf 8389369941) (lf 140204578889919) (lf 8855274911780210950174))) (node (node (node (lf 1302681) (lf 9150566947541339553850) (lf 1302681) (lf 1302681)) (node (lf 1056825) (lf 10335076378) (lf 1056825) (lf 1056825)) (lf 1621361844068098088) (lf 3424565)) (node (node (lf 1319071) (lf 17247551502) (lf 1319071) (lf 1319071)) (node (lf 128656686547147) (lf 1125993373518839850) (lf 128656686547147) (lf 128656686547147)) (lf 16175145137) (lf 3441009)) (node (node (lf 11879702699) (lf 1157552661139882058) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 135256305746036) (lf 1761367) (lf 1761367)) (lf 136905775554793) (lf 7600770210677578252312)) (node (node (lf 12416622745) (lf 76969169502220) (lf 12416622745) (lf 12416622745)) (lf 8523604059) (lf 3219847) (lf 9150404808059149271080)))) (node (node (node (node (lf 1206988891270283277) (lf 7600869300864496861228) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 855787295844155546) (lf 127552744914956) (lf 855787295844155546) (lf 855787295844155546)) (lf 1056863) (lf 3293455)) (node (node (lf 2080612379) (lf 9372062998708729348180) (lf 2080612379) (lf 2080612379)) (node (lf 46734412161093) (lf 765702101304426532) (lf 46734412161093) (lf 46734412161093)) (lf 7315742795) (lf 3211591)) (node (node (lf 1384489) (lf 11007172644) (lf 1384489) (lf 1384489)) (node (lf 936861435992506508) (lf 884786) (lf 936861435992506508) (lf 936861435992506508)) (lf 13724936103172250681396) (lf 3244411)) (node (node (lf 3691421747) (lf 141303619682412) (lf 3691421747) (lf 3691421747)) (lf 14564368585) (lf 140204578660539) (lf 6641602571436743295004))) (node (node (node (lf 1215997190170869775) (lf 9298059827641410191404) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12685058221) (lf 1098971775351734286) (lf 12685058221) (lf 12685058221)) (lf 1777825) (lf 3522845)) (node (node (lf 119859250954395) (lf 93469293232136) (lf 119859250954395) (lf 119859250954395)) (node (lf 44535120453701) (lf 1125993373518610470) (lf 44535120453701) (lf 44535120453701)) (lf 68727060930637) (lf 3424599)) (node (node (lf 1400875) (lf 11408850977) (lf 1400875) (lf 1400875)) (node (lf 5436448785) (lf 134153572876356) (lf 5436448785) (lf 5436448785)) (lf 9298276040562678857908) (lf 6862891436130552741904)) (node (node (lf 12416622757) (lf 93461307244552) (lf 12416622757) (lf 12416622757)) (lf 138003676356811) (lf 139105067245789) (lf 8855419025868775440412))) (node (node (node (lf 114361021759633) (lf 9371864823832450269238) (lf 114361021759633) (lf 114361021759633)) (node (lf 12819325103) (lf 16375513102) (lf 12819325103) (lf 12819325103)) (lf 16443547845) (lf 3309863)) (node (node (lf 10551960982613844549658) (lf 882782501436162060) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1044953874766045380) (lf 882798990016790570) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 17114456239) (lf 3228003)) (node (node (lf 97318390292621) (lf 1044942876494856260) (lf 97318390292621) (lf 97318390292621)) (node (lf 64327672045637) (lf 127556905664586) (lf 64327672045637) (lf 64327672045637)) (lf 9372063017957968232630) (lf 7600842263873569800208)) (node (node (lf 3825655833) (lf 13556596744) (lf 3825655833) (lf 3825655833)) (lf 14832853205) (lf 17114783967) (lf 9371864810638310735902))) (node (node (node (lf 1761433) (lf 9298077857433082495048) (lf 1761433) (lf 1761433)) (node (lf 1564857) (lf 84667093368858) (lf 1564857) (lf 1564857)) (lf 128108608430249) (lf 3359035)) (node (node (lf 1351717) (lf 1056782) (lf 1351717) (lf 1351717)) (node (lf 59928820162635) (lf 11409391658) (lf 59928820162635) (lf 59928820162635)) (lf 8255348851) (lf 3539313)) (node (node (lf 3288719377) (lf 1319020) (lf 3288719377) (lf 3288719377)) (lf 135254830153943) (lf 9445854497302812229816) (lf 7600842268271616311320)) (node (node (lf 16711622809) (lf 6272586616372495335436) (lf 16711622809) (lf 16711622809)) (lf 6376054815) (lf 3416479) (lf 7896107275837910876200))))) (node (node (node (node (node (lf 40133852274697) (lf 9150548923247225389096) (lf 40133852274697) (lf 40133852274697)) (node (lf 67623924949035) (lf 9395552268) (lf 67623924949035) (lf 67623924949035)) (lf 14967070927) (lf 3178761)) (node (node (lf 1761463) (lf 9298239987019668127816) (lf 1761463) (lf 1761463)) (node (lf 1548465) (lf 10335338522) (lf 1548465) (lf 1548465)) (lf 136905372803241) (lf 3473729)) (node (node (lf 160532187676709) (lf 141303619682318) (lf 160532187676709) (lf 160532187676709)) (node (lf 59928551710733) (lf 909834881834975282) (lf 59928551710733) (lf 59928551710733)) (lf 16577896691) (lf 3211639)) (node (node (lf 7583703081) (lf 16375619700) (lf 7583703081) (lf 7583703081)) (lf 5973401625) (lf 69827377979451) (lf 9371864807339775852568))) (node (node (node (lf 112711552868493) (lf 9150395803058917769260) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548349) (lf 84664945688590) (lf 1548349) (lf 1548349)) (lf 1827037) (lf 3490065)) (node (node (lf 50031738724379) (lf 9372063014101892137072) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747322053) (lf 111061680865316) (lf 117111747322053) (lf 117111747322053)) (lf 2056427) (lf 3539273)) (node (node (lf 57727112241161) (lf 93469293232166) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 1099005860212703282) (lf 44535523139655) (lf 44535523139655)) (lf 139104933028053) (lf 3506557)) (node (node (lf 7717969971) (lf 9395339272) (lf 7717969971) (lf 7717969971)) (lf 16711884953) (lf 9372076526007534436538) (lf 9371765730346996776988))) (node (node (node (lf 26939175854093) (lf 9372080991117006307372) (lf 26939175854093) (lf 26939175854093)) (node (lf 16980091037) (lf 7248166926) (lf 16980091037) (lf 16980091037)) (lf 23757471850) (lf 3490079)) (node (node (lf 10478164998020239958042) (lf 111061479538696) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 57729259986953) (lf 13153894438) (lf 57729259986953) (lf 57729259986953)) (lf 13429788193594314407980) (lf 3539291)) (node (node (lf 102816082665643) (lf 111061479538738) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448521) (lf 13556596806) (lf 14027448521) (lf 14027448521)) (lf 65428660084791) (lf 7600770206279531741200)) (node (node (lf 1098981675520925860) (lf 93461844148232) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 999920078253801626) (lf 1153060609606779068) (lf 6641602572536254922782))) (node (node (node (lf 14295670937) (lf 9372062982216054931510) (lf 14295670937) (lf 14295670937)) (node (lf 12819226783) (lf 137447141638158) (lf 12819226783) (lf 12819226783)) (lf 16577798375) (lf 3195179)) (node (node (lf 122608365592731) (lf 1157552656979132428) (lf 122608365592731) (lf 122608365592731)) (node (lf 1486246156383649867) (lf 7453367404769078444074) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 1144046262184165550) (lf 3211625)) (node (node (lf 103915460010125) (lf 1318982) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564368581) (lf 15570141288) (lf 14564368581) (lf 14564368581)) (lf 66528440393833) (lf 9372026932528314974224)) (node (node (lf 3825541145) (lf 16375513096) (lf 3825541145) (lf 3825541145)) (lf 16980353237) (lf 1056889) (lf 9371927861033094037534)))) (node (node (node (node (lf 1188989886728896521) (lf 9372062974519473537064) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 103916399583387) (lf 76973062111244) (lf 103916399583387) (lf 103916399583387)) (lf 17114587351) (lf 3178765)) (node (node (lf 1261056277933719577) (lf 9371900864724097204300) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1515681) (lf 127553684439066) (lf 1515681) (lf 1515681)) (lf 9150666052579048063144) (lf 3178821)) (node (node (lf 98967590600869) (lf 909815645750247450) (lf 98967590600869) (lf 98967590600869)) (node (lf 114912724082829) (lf 1126007667169984562) (lf 114912724082829) (lf 114912724082829)) (lf 2007157) (lf 3424633)) (node (node (lf 11879702673) (lf 17248993398) (lf 11879702673) (lf 11879702673)) (lf 8120901705) (lf 114248065300118170422165562) (lf 6420178592157042720796))) (node (node (node (lf 112161729937549) (lf 8043618180232095678508) (lf 112161729937549) (lf 112161729937549)) (node (lf 8389107765) (lf 1098968476816801806) (lf 8389107765) (lf 8389107765)) (lf 1826977) (lf 3490073)) (node (node (lf 6107389979) (lf 137449759055994) (lf 6107389979) (lf 6107389979)) (node (lf 125358554284229) (lf 135250937036836) (lf 125358554284229) (lf 125358554284229)) (lf 16846250155) (lf 3260747)) (node (node (lf 128105521160357) (lf 1318950) (lf 128105521160357) (lf 128105521160357)) (node (lf 122059751022794) (lf 1126035154961088562) (lf 122059751022794) (lf 122059751022794)) (lf 139104664461525) (lf 3441023)) (node (node (lf 33538661834789) (lf 127550328258568) (lf 33538661834789) (lf 33538661834789)) (lf 67626341195803) (lf 68727732084797) (lf 9150422815860589019164))) (node (node (node (lf 44533509398537) (lf 9371864822732938641460) (lf 44533509398537) (lf 44533509398537)) (node (lf 8523341883) (lf 1107993268392067086) (lf 8523341883) (lf 8523341883)) (lf 1925351) (lf 3227941)) (node (node (lf 121506572230797) (lf 17247862792) (lf 121506572230797) (lf 121506572230797)) (node (lf 128107132035269) (lf 1126010965704917030) (lf 128107132035269) (lf 128107132035269)) (lf 16175161551) (lf 3440993)) (node (node (lf 1417261) (lf 17247862834) (lf 1417261) (lf 1417261)) (node (lf 16174948557) (lf 884806) (lf 16174948557) (lf 16174948557)) (lf 136905775538391) (lf 6862963493724590800912)) (node (node (lf 65424633258023) (lf 409608) (lf 65424633258023) (lf 65424633258023)) (lf 6241869901) (lf 14093889002893577273406) (lf 9371765731446508404766))) (node (node (node (lf 116560313417880) (lf 8043708259921224646714) (lf 116560313417880) (lf 116560313417880)) (node (lf 516145) (lf 90170288537626) (lf 516145) (lf 516145)) (lf 66528037642281) (lf 3391789)) (node (node (lf 270365) (lf 17247289358) (lf 270365) (lf 270365)) (node (lf 129207314784459) (lf 909820588183830570) (lf 129207314784459) (lf 129207314784459)) (lf 13577380161131920359472) (lf 3244397)) (node (node (lf 1433647) (lf 141302814277702) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 16375513196) (lf 16443482325) (lf 16443482325)) (lf 113643749955258445950812216) (lf 8043483061248158040088)) (node (node (lf 12416639145) (lf 1108019656671526920) (lf 12416639145) (lf 12416639145)) (lf 1826911) (lf 2105593) (lf 7379508369780556333096)))) (node (node (node (node (lf 42333143965709) (lf 6862999537914772619308) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001528610987) (lf 111060070252556) (lf 138001528610987) (lf 138001528610987)) (lf 17114587295) (lf 3162383)) (node (node (lf 1777817) (lf 9372026966613175435342) (lf 1777817) (lf 1777817)) (node (lf 2105505) (lf 137449289236506) (lf 2105505) (lf 2105505)) (lf 9150666052578913616040) (lf 3293509)) (node (node (lf 161631296618535) (lf 17248239642) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912724033677) (lf 111057922768946) (lf 114912724033677) (lf 114912724033677)) (lf 66528305913909) (lf 3539321)) (node (node (lf 16174686381) (lf 1157559260223012968) (lf 16174686381) (lf 16174686381)) (lf 14564384969) (lf 139105067229403) (lf 9297870667660967264284))) (node (node (node (lf 43432789811215) (lf 8043681230626878980140) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107381) (lf 909820588183601166) (lf 12685107381) (lf 12685107381)) (lf 1810593) (lf 3440925)) (node (node (lf 102265185861787) (lf 90170758299656) (lf 102265185861787) (lf 102265185861787)) (node (lf 179226167279687) (lf 93463186325542) (lf 179226167279687) (lf 179226167279687)) (lf 68726792478797) (lf 3424597)) (node (node (lf 127555698237604) (lf 141303619682342) (lf 127555698237604) (lf 127555698237604)) (node (lf 5436465169) (lf 9224281871739832057924) (lf 5436465169) (lf 5436465169)) (lf 9298276040563618382004) (lf 6420151563962208682000)) (node (node (lf 93091568025198314593337380) (lf 84665750994952) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 138003542139083) (lf 114852675792889672658288700) (lf 9371864809538799108124))) (node (node (node (lf 96767761850508) (lf 8855337975369133785142) (lf 96767761850508) (lf 96767761850508)) (node (lf 4228243487) (lf 1126010965704917006) (lf 4228243487) (lf 4228243487)) (lf 16443580645) (lf 3162407)) (node (node (lf 34636696870927) (lf 725164211797442572) (lf 34636696870927) (lf 34636696870927)) (node (lf 127557309112516) (lf 16509747238) (lf 127557309112516) (lf 127557309112516)) (lf 16174932143) (lf 3539297)) (node (node (lf 59926403915789) (lf 107762944622660) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948497) (lf 137447141638214) (lf 16174948497) (lf 16174948497)) (lf 140204310192311) (lf 8855211853688846254096)) (node (node (lf 135252682408119) (lf 909834881834975240) (lf 135252682408119) (lf 135252682408119)) (lf 6241820701) (lf 17114816735) (lf 9150422816960100646942))) (node (node (node (lf 12282224793) (lf 9298140900131284402234) (lf 12282224793) (lf 12282224793)) (node (lf 1056817) (lf 93468823470106) (lf 1056817) (lf 1056817)) (lf 1621357445551554600) (lf 3506485)) (node (node (lf 1319069) (lf 111061479538702) (lf 1319069) (lf 1319069)) (node (lf 128657491853515) (lf 111062083518506) (lf 128657491853515) (lf 128657491853515)) (lf 1153054011328954544) (lf 3457393)) (node (node (lf 12819226795) (lf 15570575464) (lf 12819226795) (lf 12819226795)) (node (lf 65427317907527) (lf 137455329034356) (lf 65427317907527) (lf 65427317907527)) (lf 136905775554777) (lf 8043492068447412797464)) (node (node (lf 16711622837) (lf 9395355660) (lf 16711622837) (lf 16711622837)) (lf 6376087583) (lf 3252619) (lf 9371765736944066543656)))) (node (node (node (node (lf 1207006483456327693) (lf 7822230229749414133804) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1126004373065261226) (lf 9396125708) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 761945) (lf 3326223)) (node (node (lf 32437673631771) (lf 9150666042126304673878) (lf 32437673631771) (lf 32437673631771)) (node (lf 1459212463857270853) (lf 93469494558756) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 7315742763) (lf 3227975)) (node (node (lf 26940786663461) (lf 11006910500) (lf 26940786663461) (lf 26940786663461)) (node (lf 990906280989769868) (lf 16375513138) (lf 990906280989769868) (lf 990906280989769868)) (lf 13724918087124272185396) (lf 3277179)) (node (node (lf 63225610018867) (lf 141303753916524) (lf 63225610018867) (lf 63225610018867)) (lf 16711885013) (lf 9372081034555501134042) (lf 7379472334386467536924))) (node (node (node (lf 1216014783430656015) (lf 9371864818334892130348) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12685058205) (lf 1125993373518610446) (lf 12685058205) (lf 12685058205)) (lf 2105553) (lf 3359007)) (node (node (lf 119859250970779) (lf 107762944606216) (lf 119859250970779) (lf 119859250970779)) (node (lf 48933166964805) (lf 107756703334438) (lf 48933166964805) (lf 48933166964805)) (lf 68727060930605) (lf 3490135)) (node (node (lf 1342104577880981547) (lf 11409825834) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7583965257) (lf 135253084520516) (lf 7583965257) (lf 7583965257)) (lf 2023543) (lf 7379400270195359711248)) (node (node (lf 16443187381) (lf 3355754504) (lf 16443187381) (lf 16443187381)) (lf 122610245001371) (lf 139105067245757) (lf 9150566931048665137180))) (node (node (node (lf 936845490254913676) (lf 9371900852629469298742) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819325087) (lf 16509747214) (lf 12819325087) (lf 12819325087)) (lf 16443547813) (lf 3326247)) (node (node (lf 86441664369572614550798350) (lf 88520081850380) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663051) (lf 909820588183666730) (lf 1663051) (lf 1663051)) (lf 1144046262452797646) (lf 3260771)) (node (node (lf 103915460059301) (lf 1157552660737228868) (lf 103915460059301) (lf 103915460059301)) (node (lf 1531274456747122756) (lf 13556875338) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 9150697582724241866934) (lf 7379517363785671557136)) (node (node (lf 8120639543) (lf 1044946171204288520) (lf 8120639543) (lf 8120639543)) (lf 14832853197) (lf 9445881521099733975230) (lf 8043708244528061857822))) (node (node (node (lf 14429905049) (lf 9371864833728054919240) (lf 14429905049) (lf 14429905049)) (node (lf 1564849) (lf 10335174682) (lf 1564849) (lf 1564849)) (lf 136905372803301) (lf 3350935)) (node (node (lf 29140078370853) (lf 141302814277646) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551710789) (lf 134151828045866) (lf 59928551710789) (lf 59928551710789)) (lf 7852679219) (lf 3178869)) (node (node (lf 7583703087) (lf 1056876) (lf 7583703087) (lf 7583703087)) (lf 1777753) (lf 9445854497302006923448) (lf 7379517368183718068248)) (node (node (lf 1531963) (lf 84671790792716) (lf 1531963) (lf 1531963)) (lf 8523604047) (lf 3449251) (lf 9150485872852442087464))))) (node (node (node (node (node (lf 40134926016521) (lf 9298239969427482083368) (lf 40134926016521) (lf 40134926016521)) (node (lf 67623924949019) (lf 93467883945996) (lf 67623924949019) (lf 67623924949019)) (lf 17114587355) (lf 3211529)) (node (node (lf 117659959279768) (lf 9372026963314640552008) (lf 117659959279768) (lf 117659959279768)) (node (lf 1548449) (lf 1044919782925189146) (lf 1548449) (lf 1548449)) (lf 132506789159081) (lf 3506497)) (node (node (lf 99517413531813) (lf 88521021112346) (lf 99517413531813) (lf 99517413531813)) (node (lf 59929625468997) (lf 13153894450) (lf 59929625468997) (lf 59929625468997)) (lf 16846332147) (lf 3252619)) (node (node (lf 7583703057) (lf 17248977012) (lf 7583703057) (lf 7583703057)) (lf 5973385289) (lf 68727731871803) (lf 9372026936926361485336))) (node (node (node (lf 112711552966797) (lf 9371756731943835041836) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124061) (lf 10334978062) (lf 4094124061) (lf 4094124061)) (lf 1827033) (lf 3408153)) (node (node (lf 3959676955) (lf 9372081028500401651824) (lf 3959676955) (lf 3959676955)) (node (lf 125908377247941) (lf 127554355527716) (lf 125908377247941) (lf 125908377247941)) (lf 1925323) (lf 3162443)) (node (node (lf 57727112224777) (lf 141298653020198) (lf 57727112224777) (lf 57727112224777)) (node (lf 43435743043599) (lf 137447141638194) (lf 43435743043599) (lf 43435743043599)) (lf 139104933028021) (lf 3359103)) (node (node (lf 7718002739) (lf 3355557896) (lf 7718002739) (lf 7718002739)) (lf 9150562459341049888920) (lf 2072701) (lf 7600896313666168111132))) (node (node (node (lf 44531361898509) (lf 8043618181331607306286) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228341815) (lf 134148203626510) (lf 4228341815) (lf 4228341815)) (lf 1892581) (lf 3522847)) (node (node (lf 85837127663781805736280076) (lf 1318920) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259970569) (lf 573478) (lf 57729259970569) (lf 57729259970569)) (lf 13429734148749316948012) (lf 3318163)) (node (node (lf 128654538801323) (lf 1318962) (lf 128654538801323) (lf 128654538801323)) (node (lf 16174948559) (lf 111057922768966) (lf 16174948559) (lf 16174948559)) (lf 69826975031351) (lf 8043492064049366286352)) (node (node (lf 1499191) (lf 909820588183601160) (lf 1499191) (lf 1499191)) (lf 1126021967399051418) (lf 1153060609204125884) (lf 6862963501421172195358))) (node (node (node (lf 14295670941) (lf 9372080996614564446262) (lf 14295670941) (lf 14295670941)) (node (lf 17114325167) (lf 1126034055449444366) (lf 17114325167) (lf 17114325167)) (lf 2023655) (lf 3244331)) (node (node (lf 999903581619609754) (lf 141296640294924) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1486246157188956235) (lf 107763548586026) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 1144042963649282222) (lf 3309929)) (node (node (lf 846773498580123812) (lf 1056838) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16443449557) (lf 134155988795496) (lf 16443449557) (lf 16443449557)) (lf 66528306077785) (lf 9372062961325334003728)) (node (node (lf 8120639529) (lf 16509747208) (lf 8120639529) (lf 8120639529)) (lf 14832803997) (lf 1056881) (lf 9372026940224896368670)))) (node (node (node (node (lf 1188989886728962057) (lf 9372080988917983051816) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 138001394393259) (lf 1125976880844259340) (lf 138001394393259) (lf 138001394393259)) (lf 14967038111) (lf 3244301)) (node (node (lf 10330573028833030774792) (lf 9372026965513663807564) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105529) (lf 10335649818) (lf 2105529) (lf 2105529)) (lf 8855486620552901755048) (lf 3195205)) (node (node (lf 125355869667493) (lf 10335035418) (lf 125355869667493) (lf 125355869667493)) (node (lf 121509793849541) (lf 573490) (lf 121509793849541) (lf 121509793849541)) (lf 64329148440629) (lf 3449251)) (node (node (lf 16174686383) (lf 16778535034) (lf 16174686383) (lf 16174686383)) (lf 5973286937) (lf 140204713140467) (lf 6862900449926877265948))) (node (node (node (lf 112161730035853) (lf 8855274919476792344620) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094009373) (lf 3355754510) (lf 4094009373) (lf 4094009373)) (lf 1810649) (lf 3522841)) (node (node (lf 120407194837147) (lf 88520081375240) (lf 120407194837147) (lf 120407194837147)) (node (lf 125358554316997) (lf 137449960325156) (lf 125358554316997) (lf 125358554316997)) (lf 15772246187) (lf 3293515)) (node (node (lf 101166882300068) (lf 2105382) (lf 101166882300068) (lf 101166882300068)) (node (lf 1712209) (lf 13153910852) (lf 1712209) (lf 1712209)) (lf 134705544077493) (lf 3473791)) (node (node (lf 64324987412517) (lf 7247872008) (lf 64324987412517) (lf 64324987412517)) (lf 67626072629275) (lf 68727732019293) (lf 9297996768450533867548))) (node (node (node (lf 82209907429036952849072140) (lf 9372026952319524274228) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228309039) (lf 573454) (lf 4228309039) (lf 4228309039)) (lf 1990887) (lf 3260709)) (node (node (lf 12684861581) (lf 141303619682312) (lf 12684861581) (lf 12684861581)) (node (lf 128107668906181) (lf 15570108454) (lf 128107668906181) (lf 128107668906181)) (lf 17114734823) (lf 3473761)) (node (node (lf 24741897609229) (lf 141303619682354) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 16375513158) (lf 14027432081) (lf 14027432081)) (lf 140204444672215) (lf 7379472327789397770256)) (node (node (lf 11437512784544570728498) (lf 7248166920) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 6241869853) (lf 14093889002893308837950) (lf 7600896314765679738910))) (node (node (node (lf 14228553880) (lf 8043735281518988918842) (lf 14228553880) (lf 14228553880)) (node (lf 1056831) (lf 738675008532152346) (lf 1056831) (lf 1056831)) (lf 62129453998121) (lf 3326259)) (node (node (lf 270361) (lf 93469293232142) (lf 270361) (lf 270361)) (node (lf 1053962173398221003) (lf 11409080362) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 111225898279994892218925104) (lf 3285391)) (node (node (lf 34637770743847) (lf 141303619682374) (lf 34637770743847) (lf 34637770743847)) (node (lf 16443416773) (lf 16509747308) (lf 16443416773) (lf 16443416773)) (lf 113643749955258445145505848) (lf 6420178589958019465240)) (node (node (lf 16711622839) (lf 1126035154961088520) (lf 16711622839) (lf 16711622839)) (lf 6376087639) (lf 2105585) (lf 7379517376979811090472)))) (node (node (node (node (lf 42334217707533) (lf 7379508371979579588652) (lf 42334217707533) (lf 42334217707533)) (node (lf 138001528610971) (lf 909804097791148044) (lf 138001528610971) (lf 138001528610971)) (lf 778333) (lf 3211535)) (node (node (lf 14564139161) (lf 9372081009808703979598) (lf 14564139161) (lf 14564139161)) (node (lf 9445588753034933305504) (lf 1125984577426128922) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1925227) (lf 3342661)) (node (node (lf 161631833489447) (lf 1157559254988521498) (lf 161631833489447) (lf 161631833489447)) (node (lf 121509793800333) (lf 1126010965704917042) (lf 121509793800333) (lf 121509793800333)) (lf 68727329169461) (lf 3187075)) (node (node (lf 11879653521) (lf 1157560359734657128) (lf 11879653521) (lf 11879653521)) (lf 16711885015) (lf 139105067163867) (lf 9371657643955939688476))) (node (node (node (lf 43433863553039) (lf 8855337969871575646252) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685107373) (lf 11408850958) (lf 12685107373) (lf 12685107373)) (lf 1777873) (lf 3473693)) (node (node (lf 119857371906203) (lf 10804838408) (lf 119857371906203) (lf 119857371906203)) (node (lf 179226167328839) (lf 11408850982) (lf 179226167328839) (lf 179226167328839)) (lf 68726792478765) (lf 3490133)) (node (node (lf 127555698294953) (lf 93469293461546) (lf 127555698294953) (lf 127555698294953)) (node (lf 5436448841) (lf 127556503011396) (lf 5436448841) (lf 5436448841)) (lf 9150688575524852891828) (lf 7600743184681767469072)) (node (node (lf 11363716799950966136882) (lf 10334978056) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 121510733373595) (lf 114852675792889672121417788) (lf 8043708243428550230044))) (node (node (node (lf 114359947894924) (lf 9150485880549023481910) (lf 114359947894924) (lf 114359947894924)) (node (lf 8523341855) (lf 15570108430) (lf 8523341855) (lf 8523341855)) (lf 15638241477) (lf 3211559)) (node (node (lf 52228882915343) (lf 88520081588236) (lf 52228882915343) (lf 52228882915343)) (node (lf 127557845983428) (lf 16778215462) (lf 127557845983428) (lf 127557845983428)) (lf 17114685647) (lf 3162467)) (node (node (lf 90673421238059478307651596) (lf 141300398080068) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1744981) (lf 1108019656671526982) (lf 1744981) (lf 1744981)) (lf 9372063017957968363734) (lf 9150359758868735950864)) (node (node (lf 3825655861) (lf 13153894408) (lf 3825655861) (lf 3825655861)) (lf 6241755165) (lf 17114816703) (lf 9297996769550045495326))) (node (node (node (lf 14429708441) (lf 9371927876426256826426) (lf 14429708441) (lf 14429708441)) (node (lf 96718788214909369626001440) (lf 765696606296424474) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1621361843598065704) (lf 3359031)) (node (node (lf 1319065) (lf 270350) (lf 1319065) (lf 1319065)) (node (lf 128657491869899) (lf 8560199070791429079082) (lf 128657491869899) (lf 128657491869899)) (lf 1990771) (lf 3482023)) (node (node (lf 104465417232554) (lf 17248878696) (lf 104465417232554) (lf 104465417232554)) (node (lf 1540295950055702615) (lf 137455463252086) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 136905775456473) (lf 9371702677753190219800)) (node (node (lf 12416524441) (lf 76973061816332) (lf 12416524441) (lf 12416524441)) (lf 6376054863) (lf 3318163) (lf 8043618178033072422952)))) (node (node (node (node (lf 1207006484530069517) (lf 7896017206044386557996) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1126004373065261210) (lf 134149814779916) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 761937) (lf 3408145)) (node (node (lf 50029859676187) (lf 9372026971011221946454) (lf 50029859676187) (lf 50029859676187)) (node (lf 178125984563269) (lf 11006263332) (lf 178125984563269) (lf 178125984563269)) (lf 8255266891) (lf 3293511)) (node (node (lf 31338833174565) (lf 17248321572) (lf 31338833174565) (lf 31338833174565)) (node (lf 990904631520952460) (lf 16509747250) (lf 990904631520952460) (lf 990904631520952460)) (lf 13724936101522781667380) (lf 3391869)) (node (node (lf 3959857203) (lf 1157560360539963508) (lf 3959857203) (lf 3959857203)) (lf 14564368537) (lf 9372081034555501134010) (lf 6715398554930970476572))) (node (node (node (lf 1216014783430770703) (lf 8855419034664868462636) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16980091061) (lf 111055640870926) (lf 16980091061) (lf 16980091061)) (lf 1712289) (lf 3408159)) (node (node (lf 1286173) (lf 141300398063624) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 409638) (lf 57729259987013) (lf 57729259987013)) (lf 62129722466349) (lf 3539287)) (node (node (lf 1342130966160048171) (lf 17248370730) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 5436416017) (lf 137452107808836) (lf 5436416017) (lf 5436416017)) (lf 69827109511255) (lf 7600761199080276983824)) (node (node (lf 12685058213) (lf 111055640772616) (lf 12685058213) (lf 12685058213)) (lf 138003676356763) (lf 139105067049149) (lf 9298140883638609985564))) (node (node (node (lf 417819) (lf 9298140897932261146678) (lf 417819) (lf 417819)) (node (lf 17114325179) (lf 16778215438) (lf 17114325179) (lf 17114325179)) (lf 15369543845) (lf 3424553)) (node (node (lf 10551960982613844549646) (lf 141296639983628) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 50033081294923) (lf 11408916522) (lf 50033081294923) (lf 50033081294923)) (lf 1144046262452797614) (lf 3309923)) (node (node (lf 95119232770189) (lf 141300398391364) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287651155116117) (lf 134153975529546) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 9372063017957162926262) (lf 9371765723749927010320)) (node (node (lf 3825639465) (lf 1107996566926999560) (lf 3825639465) (lf 3825639465)) (lf 16980353243) (lf 2105473) (lf 8855419026968287068190))) (node (node (node (lf 1499295) (lf 8855401035659521736776) (lf 1499295) (lf 1499295)) (node (lf 1564833) (lf 107762474844186) (lf 1564833) (lf 1564833)) (lf 136904835899561) (lf 3375425)) (node (node (lf 1315079681447624741) (lf 7248027662) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 42336231399437) (lf 135251339690026) (lf 42336231399437) (lf 42336231399437)) (lf 8255365235) (lf 3277173)) (node (node (lf 3288702993) (lf 2105452) (lf 3288702993) (lf 3288702993)) (lf 5973401685) (lf 9445854496202495295672) (lf 9371765728147973521432)) (node (node (lf 67624059232283) (lf 693631315676971020) (lf 67624059232283) (lf 67624059232283)) (lf 6375989279) (lf 3482023) (lf 9371846801737359360040))))) (node (node (node (node (node (lf 40134926082057) (lf 9372026945722454507560) (lf 40134926082057) (lf 40134926082057)) (node (lf 67623924883483) (lf 882782497342373900) (lf 67623924883483) (lf 67623924883483)) (lf 14967070879) (lf 3293449)) (node (node (lf 1253401) (lf 9372062992111659581512) (lf 1253401) (lf 1253401)) (node (lf 2105533) (lf 84669643669530) (lf 2105533) (lf 2105533)) (lf 136904835670185) (lf 3522881)) (node (node (lf 125905692598437) (lf 88521021374490) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928551661581) (lf 107759387836466) (lf 59928551661581) (lf 59928551661581)) (lf 16846348531) (lf 3375481)) (node (node (lf 11879702701) (lf 16510099574) (lf 11879702701) (lf 11879702701)) (lf 8120901717) (lf 69827243499579) (lf 9372062965723380514840))) (node (node (node (lf 94568470151309) (lf 9371765739143089799212) (lf 94568470151309) (lf 94568470151309)) (node (lf 4094074925) (lf 11006148622) (lf 4094074925) (lf 4094074925)) (lf 1827025) (lf 3424537)) (node (node (lf 6107160603) (lf 9372081032898448162936) (lf 6107160603) (lf 6107160603)) (node (lf 116561924391109) (lf 11006738468) (lf 116561924391109) (lf 116561924391109)) (lf 1925291) (lf 3195211)) (node (node (lf 89464347826477860678565896) (lf 10805100582) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027448523) (lf 1108019656671526962) (lf 14027448523) (lf 14027448523)) (lf 136905641205941) (lf 3383707)) (node (node (lf 11289920815357227335731) (lf 111055640576008) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 1794139) (lf 68727732084845) (lf 8043618171436002656284))) (node (node (node (lf 26939175854089) (lf 9371765743541136310324) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228341807) (lf 135247849472014) (lf 4228341807) (lf 4228341807)) (lf 1925349) (lf 3178789)) (node (node (lf 10478164998020239958028) (lf 127554154201096) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 99135754527527676485877768) (lf 13556596774) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13429788191944845393964) (lf 3375457)) (node (node (lf 128655344107691) (lf 2105394) (lf 128655344107691) (lf 128655344107691)) (node (lf 14027448465) (lf 1126010965704917062) (lf 14027448465) (lf 14027448465)) (lf 13798732086116386258998) (lf 7379454313390888255504)) (node (node (lf 31339772796967) (lf 11408850952) (lf 31339772796967) (lf 31339772796967)) (lf 1810525) (lf 2089087) (lf 8043555122140730982430))) (node (node (node (lf 12080873624) (lf 8043681238323460374586) (lf 12080873624) (lf 12080873624)) (node (lf 9371806279240076607646) (lf 6272631660065350516762) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1908841) (lf 3309867)) (node (node (lf 1318945) (lf 1157559254048997388) (lf 1318945) (lf 1318945)) (node (lf 1486246157188972619) (lf 882798992701292586) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1974385) (lf 3342697)) (node (node (lf 846773498580123788) (lf 2105414) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 134705007206597) (lf 135255500439656) (lf 134705007206597) (lf 134705007206597)) (lf 113643749955258445950943320) (lf 9372080975723843518480)) (node (node (lf 8120639513) (lf 16778215432) (lf 8120639513) (lf 8120639513)) (lf 16980353229) (lf 2105599) (lf 6641602578033813061672)))) (node (node (node (node (lf 1155085) (lf 6641611587432091074604) (lf 1155085) (lf 1155085)) (node (lf 138001394393243) (lf 107761535320076) (lf 138001394393243) (lf 138001394393243)) (lf 17114587343) (lf 3293453)) (node (node (lf 10330573028833030774792) (lf 9372062994310682837068) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1450145) (lf 134150754304026) (lf 1450145) (lf 1450145)) (lf 9150634525732254580904) (lf 3227973)) (node (node (lf 125356406538405) (lf 10805788698) (lf 125356406538405) (lf 125356406538405)) (node (lf 112713566560397) (lf 134148203790386) (lf 112713566560397) (lf 112713566560397)) (lf 68727597867093) (lf 3473785)) (node (node (lf 11879686313) (lf 17249026170) (lf 11879686313) (lf 11879686313)) (lf 8120901657) (lf 140204713140459) (lf 7600770212876601507868))) (node (node (node (lf 918828892453732493) (lf 7527172396562072010796) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8389107757) (lf 311310) (lf 8389107757) (lf 8389107757)) (lf 1810641) (lf 3375389)) (node (node (lf 120409073885339) (lf 141296639508488) (lf 120409073885339) (lf 120409073885339)) (node (lf 47834058006599) (lf 93461844148262) (lf 47834058006599) (lf 47834058006599)) (lf 68727060930667) (lf 3342667)) (node (node (lf 1044936280432255140) (lf 141302814277670) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5436465229) (lf 111063828348996) (lf 5436465229) (lf 5436465229)) (lf 9298276040563618513108) (lf 3506559)) (node (node (lf 64325255864357) (lf 134148203331592) (lf 64325255864357) (lf 64325255864357)) (lf 12765696389844770185242) (lf 68727329366109) (lf 9371783744745506291740))) (node (node (node (lf 82209907429036952849072136) (lf 8043618185729653817398) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228309023) (lf 13556596750) (lf 4228309023) (lf 4228309023)) (lf 1990891) (lf 3309861)) (node (node (lf 8117414157133615939724) (lf 141303753916424) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1044953874766045380) (lf 884774) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 17114734799) (lf 3490145)) (node (node (lf 59926403964965) (lf 141303753916466) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174948553) (lf 16509747270) (lf 16174948553) (lf 16174948553)) (lf 140204444672183) (lf 7895981161854204739600)) (node (node (lf 16577405111) (lf 134148203626504) (lf 16577405111) (lf 16577405111)) (lf 6241820749) (lf 17114816759) (lf 8043618172535514284062))) (node (node (node (lf 14228553884) (lf 8855419042361449857082) (lf 14228553884) (lf 14228553884)) (node (lf 466993) (lf 765696601867206682) (lf 466993) (lf 466993)) (lf 66527500509225) (lf 3391797)) (node (node (lf 270353) (lf 10804936718) (lf 270353) (lf 270353)) (node (lf 119860593524939) (lf 93465736691754) (lf 119860593524939) (lf 119860593524939)) (lf 16175145169) (lf 3408241)) (node (node (lf 25841409253391) (lf 13557309514) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269854716100) (lf 16778215532) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 113643749955257345633878072) (lf 6862900447727854010392)) (node (node (lf 12416622761) (lf 738667307118739468) (lf 12416622761) (lf 12416622761)) (lf 6376087631) (lf 3187075) (lf 8855256902879259574312)))) (node (node (node (node (lf 42334217805837) (lf 7527082324569524437036) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001260044443) (lf 9224281840953506480140) (lf 138001260044443) (lf 138001260044443)) (lf 778329) (lf 3244303)) (node (node (lf 1269787) (lf 9372026969911710318676) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 11006165028) (lf 1613893) (lf 1613893)) (lf 8255283307) (lf 3162439)) (node (node (lf 161631833538599) (lf 11006148641) (lf 161631833538599) (lf 161631833538599)) (node (lf 990906280989769924) (lf 15570108466) (lf 990906280989769924) (lf 990906280989769924)) (lf 13724936103172250681428) (lf 3219847)) (node (node (lf 16174686353) (lf 134151224066156) (lf 16174686353) (lf 16174686353)) (lf 14564384921) (lf 139105067032763) (lf 9371702679952213475356))) (node (node (node (lf 43433863667727) (lf 9150485875051465343020) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091067) (lf 93465736462350) (lf 16980091067) (lf 16980091067)) (lf 2105561) (lf 3490077)) (node (node (lf 981886983952629915) (lf 17247289352) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1646665) (lf 93465736462374) (lf 1646665) (lf 1646665)) (lf 59930564993069) (lf 3539285)) (node (node (lf 1044936280432255140) (lf 909820594022334506) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7583965261) (lf 13154222148) (lf 7583965261) (lf 7583965261)) (lf 9298262528114529304756) (lf 6420169578360718196752)) (node (node (lf 11363716799950966136868) (lf 11006148616) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 138003542139035) (lf 114852675792886373586534460) (lf 8043744272225569259548))) (node (node (node (lf 936845490254913676) (lf 9371846809433940754486) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819325111) (lf 884750) (lf 12819325111) (lf 12819325111)) (lf 15638241445) (lf 3227943)) (node (node (lf 52231030431771) (lf 141296639721484) (lf 52231030431771) (lf 52231030431771)) (node (lf 127557846040777) (lf 137447141638182) (lf 127557846040777) (lf 127557846040777)) (lf 17114685615) (lf 3195235)) (node (node (lf 97318390292645) (lf 17248583748) (lf 97318390292645) (lf 97318390292645)) (node (lf 64327403610181) (lf 1126035154961088582) (lf 64327403610181) (lf 64327403610181)) (lf 9372063017957968363702) (lf 7379481334988652527632)) (node (node (lf 3825655849) (lf 573448) (lf 3825655849) (lf 3825655849)) (lf 8389369885) (lf 140204578693311) (lf 9371783745845017919518))) (node (node (node (lf 1499289) (lf 8855355999663247949896) (lf 1499289) (lf 1499289)) (node (lf 1564861) (lf 882790193923768346) (lf 1564861) (lf 1564861)) (lf 136905372803303) (lf 3522871)) (node (node (lf 1319057) (lf 1318926) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 127554758180906) (lf 1679437) (lf 1679437)) (lf 7986913395) (lf 3506545)) (node (node (lf 3288719401) (lf 884769) (lf 3288719401) (lf 3288719401)) (node (lf 12618104422856315822150) (lf 9224480056511715786868) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 136905641238745) (lf 6641602569237720039448)) (node (node (lf 16711622825) (lf 6051225687487578062860) (lf 16711622825) (lf 16711622825)) (lf 8523604055) (lf 3350935) (lf 7527172394363048755240)))) (node (node (node (node (lf 1207006484530167821) (lf 8043591158634331406380) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1126003273486385306) (lf 135249326424076) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1056857) (lf 3440913)) (node (node (lf 3959660571) (lf 9372026973210245202010) (lf 3959660571) (lf 3959660571)) (node (lf 178126521434181) (lf 107763145932836) (lf 178126521434181) (lf 178126521434181)) (lf 8255266859) (lf 3342663)) (node (node (lf 22542605918217) (lf 1157552658589745188) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989720716) (lf 16778215474) (lf 990906280989720716) (lf 990906280989720716)) (lf 139104933028083) (lf 3416479)) (node (node (lf 7717953587) (lf 1157562559697469558) (lf 7717953587) (lf 7717953587)) (lf 16711885001) (lf 9372081034554964132026) (lf 6862972507520915324956))) (node (node (node (lf 1187857) (lf 9150666019036560490540) (lf 1187857) (lf 1187857)) (node (lf 12684992669) (lf 409614) (lf 12684992669) (lf 12684992669)) (lf 9445732885817342951584) (lf 3440927)) (node (node (lf 33537051025421) (lf 10805100552) (lf 33537051025421) (lf 33537051025421)) (node (lf 40136939708425) (lf 7248166950) (lf 40136939708425) (lf 40136939708425)) (lf 68726792233005) (lf 3359067)) (node (node (lf 1342130966965354539) (lf 93469293772842) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 7583965201) (lf 9224416979728653418564) (lf 7583965201) (lf 7583965201)) (lf 69827109511223) (lf 8043483056850111528976)) (node (node (lf 16443220149) (lf 311304) (lf 16443220149) (lf 16443220149)) (lf 138003407790235) (lf 139104664395965) (lf 9371927859933582409756))) (node (node (node (lf 12147990681) (lf 9150666024534118629430) (lf 12147990681) (lf 12147990681)) (node (lf 12819292335) (lf 1108013059601661966) (lf 12819292335) (lf 12819292335)) (lf 1099005867796758692) (lf 3522857)) (node (node (lf 12819095707) (lf 10805673996) (lf 12819095707) (lf 12819095707)) (node (lf 58829174317131) (lf 93465736527914) (lf 58829174317131) (lf 58829174317131)) (lf 1080992568866095278) (lf 3342691)) (node (node (lf 103915460059277) (lf 111061479538758) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544308438262711230532) (lf 135253487173706) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 9372058511608756486326) (lf 8043618164838932889616)) (node (node (lf 3825639449) (lf 15570108424) (lf 3825639449) (lf 3825639449)) (lf 14832853149) (lf 1056895) (lf 9150566932148176764958))) (node (node (node (lf 1761439) (lf 9150548940839411433544) (lf 1761439) (lf 1761439)) (node (lf 2105535) (lf 8560172040397571784730) (lf 2105535) (lf 2105535)) (lf 128108474212521) (lf 3408193)) (node (node (lf 160531650773029) (lf 10805411854) (lf 160531650773029) (lf 160531650773029)) (node (lf 59929625469003) (lf 137450362978346) (lf 59929625469003) (lf 59929625469003)) (lf 7986896947) (lf 3309941)) (node (node (lf 7583703085) (lf 16375513121) (lf 7583703085) (lf 7583703085)) (lf 5973401673) (lf 2056315) (lf 8043618169236979400728)) (node (node (lf 67624193450011) (lf 90169349013516) (lf 67624193450011) (lf 67624193450011)) (lf 8523603999) (lf 3514795) (lf 9371864816135868874792))))))
set_option maxRecDepth 524288 in
private def p24132 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a443285dd05220a1c377865100c6018442387a3045607842b780d50e1205a42fc80f9186119463e585e70bd6218c2f4865110c91bbe2db87cb0bce17b443085eb10c617a4432882709762664328c51100c6211a2dbc7cb0bce17b443085eb10c631ec42b8469067617a443285dd0a1619442298489089a14c4385882702fe12ec11784ed0dde17e438e85b707ae01943d1470b8ca2114c2f585e90bda31ec244844d0a62124c1468c428043003c2f385ed10c217ac4318c7b10ae11a41c5833b0bba079c2b7870b0bf60354076861f0f4600843ae818500a1035600785e70bda21842f5886318f6215c234838b0bd221942ee8c6d01aa12e43ae802310b1194628587cb06aa179c2f688610bd6218c63d885708d20e2c2f48865087610c44c884bb0972209c42c885b063e003c01180250eba1e8c06a81e503c21fcc42381050ca1216e1b687cb8bce17b443085eb10c631ec42b84690bd2219442d850f0f960aac607845913251f2e2f485e710ca17ac431885b0a1e17b44308c7b10ae11a421d8431051a257442c831f001e323464589990976209c01180250eba1e8c63c87ca991b10c421d85e70bd221942f6886118f6215c4ae8859063e003c2f5886308d20a4414689910976209c01180250eba1e8c3e581e503c21fcc60f8846991717b42f585e908a614bc644c44d0911257625c829912b931ee2f385ed10c217a44328c7b10b212e44be4c8788b20ab2642c43b05260a4402c4c7b92fa10ec21b8c7b05a103562f485e710ca08c41eb85ed10c20cfc0c280ef0bd6218c2ee829301a91f2e2f485e710ca08c41eb85ed10c20cfc0c280ef0bd6218c2ee82930a1e0e1c06ac56f0e121c2c2fc85fb0c62187c36580c5009a108404b80d518761f2a63dc5e70bd2219463d85eb10c6177414b82a310b6143c1c383d11906119c2b787090bf21ac41af4c83887610dc16b4c8180a231fe30f85fb18fb189c0464c7b8bce17b443085e910ca12ec41385eb10c60a3463cc1e503c21fcc621884698e3003c011875d01de31c263bc2b318eb0a7c639cb9b0d2d31c619f805098df18940454c6d84620f5c2b785b70e1231ae38f871c98d32e1409f4c6788760a4c148802300b5319662f82a098c711842454c618bde191c0814c5f8d2a31765e0810298b7226c08a4bd58c9e1a4e36286928ca3247c4ad80fd0ca22f541504c598c0218b262bc3d7018d315614e8c5388861a2c271c7150da91386271844b09c13146251859e989f119426d4ba985fa2ea2626c113179b002c32986038e2a180a32dc65b179a0aca625c29104fe05d2624c5e7081e10fa623c4830af931161e683ed1879310e0c78105025931061c085e303b609342a082750ada30fe60d868098570d246154c3d9832031a608c1350266063c608455d8852179c2ae4c3b84fe10a40724c3988aa0ab260acc15084130de2ef83c90b0e30ce2108c330b9130d62108be918671c943634c318cde06da617c457021d1db601a80330ed930b60c3816698570a8c1684c238686100c6138c23087e0ba41cc82ac89e717b41a784f2985317b42794c2787b20f6c156477985d20caa3b8c77100621de2612c67f04e92e0e2218b830279308e1a1832a98430ba418d4c1f820a04da2aec32b094a13722acc559089a157260ec6010da5306e2fd870a98331084318871f0d91305e1e48c1681832ffc060466b8e3e19aa60bc3ed06fa10841ad8c158d921c7c35846cf8bfe1b3c2104c13884a0caa608c45b02211c963938724981f11541554c0d890e15f2605c0c7036e18cc38686709813141c2284c0789561142602c105180708e40e14c0188ba0c5a5ffc63704ea17fc342492587ce1712491c923124a0a525fec25704312fee1718ba7974e04fa5fcc32516592ed62218bb502252fde01e86170d352f9e1188be697eb129c5f9c46508a12fc601e8bef8cae185e382861697db12b417a4beb8b9e11942af46798e4e19e22e6c5df07f617325f4c5df0b992f9e2f083d704ea031c33f86f58e3e18c2341c5e509d609d437986f50d052f96382871897c7108435f87270d8d2f860ae802697bf1984374c7150dd12f760e08110979311942ad4b8f97920ac234ec6c50d3917ce2f98b8e97b705bc0a04bd98226040444dcba30ca519a62f685eb113517de2fb866897af19a414e8bd58bee1a525e9c4a105ce2e9c0a04b9f973e0ac25e8c5f70cb52f3e32d82b5179b17dc34f46158e2e1852490c119024204344904bc7864a2f1a5e5c5ed0bd6122424582b702320ac40898bc98d3a1b1432c485f8bda17ac236846f10bd226e236846f11352f1e24c8bad975a110a354c7050d512f164898bc380ba251a5e0c5f70ca12efe18782ac977b053c5ddc10317732e8c3304bb788862ed632a87170dad2ece090810097630c0c5ca4baf887610dc168849297471c54323460b8e2a182a5cac49917032e8c17246ad97021aa22fac6ad0bea2e525d6c6dd17572e941734ba985ca2e765ce829c974f199c5d2c6c50d592e8e35684430beb17d436e4ba1856a2e7e5c886a6973b1a945cdc7150d152e6633185f10caa044a5cbc2fb05412e5627b844297271b5c5c8c7170d312e3e332813e971b110c5c1814097171c143324b898be62e1e36c8442970b110c5c1c66517031c1436c4b7f8cc62df638b865496f726145bcc4fb128d) (q (ReplayFast.packedGroup 6 0x17f431046c38c021b0a31dc7270c751c0e0478539018d1bce38b87028cdf05fc162866e8c3b2f5414f45ef88de201a276c45b021d079638e85ef03ca1d8430e81b305220a3409a843b086e0b642f386f109da12e437989910ecb11ac3fe47618bd617a4030805f01a91d7600288c88bdf1c740f2843b086e0b442f7461d8bd2179c2f588a70bda229421d843705a217bc379888883cb079438e85ed0bd617a421d843705220a3430e81c108b614c4087844d026a0b44244461d8366321401485e90bce17b4452843b05260a44143805b02d21d9c4218015097a23920f2c71d0a1606cc2f685eb0bce10ec21b829305220a340f2806900de0704096807900ee0b4402c802119161d74451888712ba22620f2c71d0366079403385ed0bd617a421d843705260a4403c807705a20164010876108a618723b0c43708760b4428585eb0bce0a34608875d110e202c3b2800502fd1d7621b843b05a217b42f381db0eba05fc3798807000a1d8a3aec5ed0bce177444287fd0f62220425c846b070231b20f2c71d0a1606cc0e0852d00c60792379c46902fe256c337c2bf12d513b62f685eb086e10ec16882c90bce221c3c3880b000e05fa0f2c5ed0bd610ec21b8291051a04b40f28baf05b107961468291025a17b42f585e705921bc425c81e5110e1e1c405846d0cdd07961468291025a1bc42f685eb0592179c2ee86f30ffa1ec43c081e508d613b2379c28d052204b42f385dd071611a448f892f1192047c3cb877503ce31b2378c5ed0bd60b242f388a30f0a201c442846f0cdf001c46441b38bda17ac0d9866f0de2114c38e86f3175d17be22985ed0bd617a4645848900ca17ba38ec36d190d1c2e315808a8de70a44146812c8de317ac2f3888f0bd222440d9828d050e070c425851113091bbe350829c8d5b0a84350cbd502010a6e0d985ed0bce22342f48891050e0a440b4883b09760a6c3b088e511960104480466f8bd6179c44785ed111a19bc3ff846b0366247c497811f119119be0d98291051a04da0d9c5e70bd6223c2f488910bda22340d987ff08d619bc41d810d0976115c4c8468b9726110a337c5eb0bce223c2f6888d03661ffc23589750bd619bc08485ed0366318a337c5eb0bce223c2f6888d03661ffc23585e91122212c087851108b6115c4c9461d891217be2268530836706cc2f385eb111e17a444885ef0a22143c425888b020a019401645ef8bce10ec14982910bde01643b045f181d6302a2f7c5e70bd222442f6888d0bde041441d84bb038226622f7c5ed0bce223419f818501de06cc00780f90bd6223c2f488910bba212c11581e10bde1e0c0db866f0ce217e42fd861d0cfe18cc02682750be2315c3d945f18bd617a42f382930192018461d80d50fb2034c48a45ef8bd6179c447838f03c217a4448822b01de03e40db866f0bf231ba0d9c1b30bd6179c44785ed111a11a443d8467190515a6148828d0269124e22d8bdc853710ec149829100b506ce2f585e7111e17a444885ed111a06cc42584930ad2041414d883b0f6612ec4cc80650a1e222a2b4c9750bce115c2f585e9112217b414882870916112c22684630ad204340b3828d04fe074c01085f10bde24c40e5899a8bdf169c49685e90bce072c2f7899e8be317a42f3894b0b4e25442f7c59d042e2f122b4c9750bda115c2f5848b09261ab44a644938bce06cc0e0884a8537179c0d9884b0bd222442f6888d08760a4c14881051076016c2498760836725d422b85eb0bce223c2f48891051a09fc0d4851103662664298894b0a06266c3508930836717ac2f385e9112206a44ba84570bda2234146827f095e06cc298844d09ea140c24481d30042110c15b81a90bd217ac06a83550daa17bc345829b03320db44a041b38bce17b444685e9112212bc2f5888f03c208ac28881a912ea115c07c85dd0dde06cc33786710bf217ec38487210ade15a420d838b0b6621ec27e8443021e11e42f846ef92ea17ac2f3888f0bd2224428885ed111a12bc35685f116f6110a356c28d04fe118c499899d0d43074c0e580208be31b5c2f886990caa17ac2f3888f0bd2224428888a9045625d422b85ed111a10ec14982910916122408c82b700b624cc3b08113022a061462082b312d9197e22186ad05c5194614e85b797aa03fa29cc6310e3e1892299c5fd0de513b61c78c6c892702f40a584bb002200bc47242c989261114248417f918222f415e88c881ab14e422485328043179c2f6886118f6215c19d85eb10c611a42f488650042209c25d85dd02fe13b437885fb0c4e03543be81e701da0e2c04540218bce1f2c2f688610bd6218c63d885708d217a4432843b05260a4414380210a22211c1648859097226442db816900ca016401445b78bda17ac084810509250b262f385eb10c603543be81e701da31ec42b838b0bda218432882c900461d740c28c7f18e10b2632885e70bd6218c2f488650042144442380d50efa079c2f6886118f6215c234838b067610ec2188291050e0c7c0b4829701f2041416487f30d46060c09386010cbd00862f385eb10c603543be81e70b6e17b44308c7b10ae11a41c5833b0bd221942ee843b086226642b784b90e1e21642fe86a10ca20b240108297063d19462f380d50efa31ec42b800318ce1d7206ac7cb0bce17b443085eb10c631ec42b84690716) (ReplayFast.packedGroup 6 0x64402b42d586a6065c02c42d385a610d416a455d86821de2288c34907b610fa275c5e509d5143e11885b488f3108c213831a87270e4c2048343087d089607582250146030a218c0d9075e1b0c32240c781de004c1ea80c685b3079c1c784210c42022a0b6c16d0d050a6e32d8114852716dc14f41e5861e00a20bfc6890d4504de1e9870280c305d4270402b808617a42f385eb114e00ac4448469087610a403088fb12d604dc4b8832b064a2252030c02b00c104de2f385e908760a4414980590ece010c2f588a70056222423488fb119204dc0bf804108ba0aa418788e280c317b42f58783059100ae2f685e90bce10ec21b8429190a1d9c030832106560b5c230855d02d632142f685eb087610dc148828d04fe0b5c1688455091604b40ba81e500560a6c5e588b70082235a14dc8c100822372015c15d061e00aa0f2c8f1179623aa030c5e70bda10ec21b82d703ca312c230806083cb179c2f684e083c31bdc0dbc6d10c450236076808c8367140c229846308a105f623c8450826f010c2f485e7087610dc148828d026e0b5c406875d11110376368863680f7140c228407788b2114202dc05b0f7e1ebc054879480b7016c3eb809d10e9016e051809b0fc5012e497899503962522021c0770096010c02d88e68087037402584310bd217ac21d804301aa0db418f40438bda179c025843100861f0403288970f4617ac45187610f0a079c1c780dd00ee177421d8437063e0a5c22c835f05561ac416b85f908ce1c242b7405b8bce17b421d82910526012c02d876300ee01ea06ec04b0526179c2f681e500ee239c21d829100b61d8c03dc8cd0082240a03bc5e70bda010c3e085e9114a17ac451850f0a221df2022c0eb008901261c380eb03ce011604785390185010e02185f90c6201ec2f385ed00960a1c148804902d2210421d829300220112031c45d0555012602185f90c6217a42f385ed114a0f5c075804b0bd6228c21d82930522016c3b18049112e0374288884d0cde0044420810500ee018c37840778bce17b402185f9009201dc44b40dd8bda179c02185f90092225c31885e70bda10ec14882930096016c3b185e9114a0f5c07584310cde004c14d831f06da2612024c5e70bda10ec14882930096016c3b186b10c6217a445283d701d617ac45184310a1e0e1c337835f00260a5c024407b8bce17b42f488a504620f5c02340778bce17b421d82910526012c02d8763008617e431885e9114a08c41eb80eb00ee0a8c0d980131786031203bc5e70bda10ec14882930096016c3b180430bf218c42f488a504620f5c21880470026012618f829a808f03ac06340438bce17b407585eb114618940218785071e079c04540438096179c2f6843b05260a44021804580b61d8a021c5e70bd617b44518043113a0e04364863d0bd222941eb80eb00961774023826903b6008403987e507f2108406e8049008a22ba023c7090bce17b42f588a3008622741c085dd0cee15ac2a080770041010e2f385ed00862134384867f0bd2229411880eb009617ac45185dd08760a4c148807500f61f9401081db049e09d433b806300b6225c3b18387030205f42b788071082119c3ba40438cfe18f431285e90bce17b4452823101d6012c2f588a30bba10ec149829103c21ec43c281b7082e0e0444e807500f61f94010824f04ea015c3b180470bda179c135804301ba01d43f240478bce17b42f588a3036e0e0444e84170c4a1ec43c281e10cfe18f42f488a5046203ac02585dd00ea01ec3f28021049e09d406e8047115d06de2f385eb0bda228c0f085e9114a14442ee87090ade1b242f884670bce17ac2f688a303c217a44528511035208c41eb80eb017a012c2ee843b086210a41498291051a016c3b1801305360b6444285ef067a04dc21080f9036e19c42fd86330e42030c2d9809707561e1a16cc43b086e0b64151806e8be3119c2f385eb0bda228c0f085e9114a144411883d700960a4414685f101f222bc09b8125100d1ec60f080eb071e022a381c0ed0e051e8e2f485e70bda22941eb83d10f82019444b468184ea023434086278e1a189a3cbc68104e91e1e2bf83c5113d1e0661f8274809732140258291051a1e0409a87838bda17ac148828d08c2122422b812c8f0317b4025843708760b442b4847908520a44146827f0f020cac2ae830f02ea00ac0ae812c8f03179c2f684e10bda179c148827f02ea018625384da8097179c2f6876300961e14076800f100e00040c087810bf6187c03080508f0300042f385eb0bda228c0f3838f01da31f2385c0ed190117fe07687110bfe1c2a3bec89700ca213235ac5ff0d6901862f385ed08760a4414980590ec610dc2148333067a0ce4449888503660cac18782d08097003c2f485e70bda22942f588a30bba10ec149829100e201dc03c80610fca00842ac889d00b21f0407481db049e0e041fc85410ec60f5c1188be7187a012c46746778bd2179c2f688a50bd6228c2878511112e018c42646018c0219da33ac7270ce901862f485e70bda22942f588a300c21d8444b850f0bce17ac2f688a300ee01e40108559113a15044ce462b8da218aa3b2c2bd12ad1d76236875c8cdf08c4063417f8cde05fc4aa82c312b517be2f685e70eca11a42f747658bda179c3b288848eeb0a441468c1e8c43189c38686ca8bfb))) (q (ReplayFast.packedGroup 6 0x8dc2e2483b847a17120f6c1ed0af1191e19286468e1b17cc32546478e1a0ac22a3c5470c8e2a8442087f28a8f20ec31b84430d3a2e1c3548647153e2a8442189b705862a94230854690870ac4420c325144d151e15b84a316fa11541548a9d05ee072c1718117055e05ac2a340e987e603a241dc647152d196e37482d08c8f0b445d1814f0cb6200c32389ca8cb7053c55e8b871716196a417cba3100519fe22183250cfd01de2518076904f02d407980cb087d2036282845308a1202e3088694900f17dc09e480583ce19c2401c11f01fd1bce5bf813c8a8f2e4437985470569200660d872a8fff05bc08b47fd86aa0ab23f9c2fb0cbd1fc6629861a8fdf07ec05947e5835a040a3f1c45508a11f660918bb48faf2e1c0b78b8b02791f2e08f8bb48f830af415947bf82de04f238cc7190b951ece16182b28f630c945d082e28f2b083c3ca47af88ba04423d1c34d00b11e5610a82948f0f0e8c0364785837a04423c1c3030efb010400e45c7829e1de22a3c3210a8e171c2724779824a03fa3bac3a70b411dc630786668edb09042e24767977203fa3b2c16b09ce137a3aecb9d05c51c9e34786d9098d01de28280768e3f08d40b347198d9e1cba38bc45d05591c560a88303098d1c361718705856e1bf617b82a88df7032405c46ed86060b8a375c32505691b2e064806e886313a429986ca82ff0e340bf40e981d210c2371c0eb1879030607580c08dc303ac62246d1849630da16cc0ed05b104de1c4813680930f4c02446c58eda1dc2047c389011d143e2f0850e8d7717ac62346898bd630322b6c5e30ad9159e2f18566818b03ac06240c381d6030a2e4c5df0b91172e2ef85ca8ad7178c2b5405181de0142026c0ef009902260768088811703b404545b38bc216ca274c5e509d118e634486388cf71b4435d46438da2190a336c67b0cd9184633d86108c1319ec304460f8d8a183a303c6c50c0d1ae638686b88d671c3435946c18e3e1b0235fc7270d7d1b7637686fc8db31c14375460d8e0a183236bc7170dc5181638b86048da71c5437d46cd8e2a1b82221c6dd0885108636984208d971b3421046c98d961082363c6c908411a16363842084eb1a1413a40d981d2036206dc0e901b5013e077804e8abb100c2ae456f81ee15ba112c3cd04491b561cc8c2a8d6307bc62146998bd22492343c1ef1809015607b805480a703dc029405981ee016202bc0f700ad033e07980ce8cfb128417245c58bd217122bec5eb0af915ee2f5857a8af317ac2bc40e581e203922edc5e70bb5170e2f485c28b8317a42e042d581ee0b5232ec70d0cb919e619084de8ce309d42108c1d0d0d082613a82090cf219f2332c2750d121a1a323c14f08861b6436a87050e2a1994323865b827e0674081465582420452312c62516ea140458e462589fe13f458f461b85f60a722cfc2b10ab32e443244429805603fa168c6d508850a3663982b284ff31d4158404398e60a72010c92d12ce129c21d85e7009617b426d842906562f14021898f0bce012c2f684a709b60c8426e816b004209fc38b86d70c4a13d4221849712f909fe2f585e70d32195415a8559022d008649685e7009617b425384db09ba05ac190802112ce012c5e5845708aa0b42010c9671316008425385e7009617b426d84dd04fe0a340e9816b06420a444ba865b0e060adc3b286b108ba04ba010c4a70876179c02585ed09b610a41958bc50042010e2f485e7042e1c642cf40218096179c2f684a709b60c844c7804312ea008432d861b05620b0c46740218096179c2f684a709ba050c13f828d03a6136c214816b06420084381855d056e0aa43b24043894e17b421b842906f2012c2f384db09ba114427a827f051a074c0b5832112ea25f424b84430dae1c5c34c86550562044c15b81190086248207ec1ad01f9189602585eb0bce155c2aa81c506e219c230dc94f0a021a6438b86d70886125c31246198cf6186a2f7cbf1022d1246362861885a3012c2f685eb087610dc148828d025a0b44248404380861d742f7455986e207142ac4763824604523b0c15d063d1c6e376871a8ebb15143584719877e2f12025c465009515a608c8bb48097118413f828d03a61c646418569009625d4358854513151c666418569086e10a41bc85ef12e9188e5c28bda8bdf17ac2f786228cdf053c09f466985f62e522f7c5eb0bde19a433746238bde21fc23587f889c7040c015c44309c6191a010c623005617a401086230b0621722fcc7170bf11c0e5c781168de32df434646df98a60a8236dcb890e3117be2f685ee8097010c025462d8bda17ac2f4862c8cff1a7415a45ef900219a443e40438bd6179c02185ef0cfe11b444346c38db6110a358c5ed0bd61ac442f885308d62152358c5ed0bd61fbc3f884690fd91a8e5db81148cff17ac2f385ef101519de0fd8b8c80970a3413f81d300960082338cbcf022d19be23488028cb7072c4a346458dbe110a31bc6d7088518c61b882b48c5b2284402846f11051896498899b0396252a311c5e90042213c2c088508057161c2c2802a8c430bdc5c045fb888a0aa22fcc699056117c62508bfa8bbb0af414e45b788862e4c1584061887610a41958060858f21e441784bb10ed01862f685e7052209fc030408f81d6078c047417f811e0b1c0bf862c8b6b148429584508adf) (q (ReplayFast.packedGroup 6 0x26c3b544b98bc6079c1c784b90ad91eb607b80f101ce03cc07a87cf0ebe21cc3d3877f10e217841eb81e7071e15b438787110a662de443784cf10d60ff419986ce8b0710f414784831851160607880f300b610cc142857f0b86160c2c080f10f9e03cc04c87a68b0703c407985870b061eb22c0c0f101e61604143c2870fa930360c38168981703ac0778018980b129c26f4bfb9202176a5f9c37f07ea10825f8c4ad05e10d9e1ce836e86c30d841b3821e8cdf126c337470d88821c325f3c4b50a392f76179834105e92f3e1ed831a97970b14092877908e62f1636b864897870d5403748438952210a16fc29d05be0ac25dcc4a505e92ebe23187e29757054c07f4ba781ee03cc0144ba18b9e313a5cfc3790109123e15b8119091d2e7646282c312e5226e08f889b10052e5608f8650972715c42984b898b4e13e41484b838cfa12845d348e191c2030a5bdc08b0c4e1e5a456c2310b651fb60a581028ef70004456475b81ee03d43f6877b00021d6a45fc2c5057a22fa4bec34712f92de60c2833f09d50ce619c83cf0d91267e0f581890269267618785fa93370f7c1e2499982c2058c0304995894a0bc24c9c6030015264622e810e931f05740a3498b87ce170a4a0c15d1281261622b84630f8925060a281470f2a25024b6c3e712d925f60c5805692eb12b4132c26504ba05224b8cc510b4614142e2494d88ba12b44a38111021a051c119894c92db1cec2e18237028d25ae256895792ae0bc24b3c4db12bb13944adc18d18510a5614a840900c60e4410f495788ba1c5c17982a90732100c1ec8343043d252617e829c9283057447289411292044245ec8bd0b6525560b581449297051c0a2810d0222251c119894a929308cc4a44951894e05124a7c21701712536256892d028a252e12c8949831201824a3c11103de04324a0c15d11ca07bc088493d8082002a066c1bd01990c760868239021d0c6618e842f063124ce2ab855f072a15f2498c2bf0539247e48f8474841b08340a3492f829224940a2492d895a051a492c18f046a0182417c82f0ca5248615e84730562247e34e86e4923b102410f491588ca244e2e78554921f0bec171454196fa2e441598541022915462a881ec92070e542bd490189462036230880c8d1307dc3444261881609842a985da8f37126c09e473b8482170a00bc73b0026005c3a6473b8f36005439d4197832e015a23fc12308ea233408a417d88fe05f2440c80d0b89033606680668a7314e404548278a0e2fca3cac14504b2051a2f6c02d0052064402c45e7894a0c44178402180422202288c021104d10fe010879487270084288429580420e4a110c0211845087e010843e80c3008414a404b843e09dc110402180c2113c01085ed0bce012c62584dc91f70bdc478c32105e11eb62fc87e0850f02743d6406180c20a1c02584a508a11c3638681028e03147462e87008d431a8414f47c787fe095461947c58a0e301a3c4c7890f8e028c3e248a98956085c0a3483983ce0e3c2b684eb0a661c3a33bc12302250506103814080c30084030465b89fa110a316c4ab115117e6439809b0f7917ae24c865e8bd30bf432f44b998361b22235c693053d10ee064802c886f0bec14e86930932110a148c65b098d0a1e223804b0bda179c26d84dd0042259c190816b08d610dc4be893d09360a44143814b02ca04f422b81070cc625d431685f8886f11ac22389670bce012c2f684db12fa008449e849b09ba05ac190843716f22e0c0a7891d08ba115c4ab88cb12e910de010893d12ce25f42f4843b086e23c44c2846708b2116c1678957123a0af40a7883888d7008449e896712fa17ac21d843705220a1c33b88f1130a119c22c845b02ca0b3c4ab891d11f60af40a784b908d6194233bc97d088e008449e849b0bda179c02584dd02d611242f485a716f2263c33b859c91f7008449e896712fa17b421d843711e22614233845908b60b3c4ab891d057a053c41a48f192ea114c4c248eb861e0bc2450c3251141239e17b88a088d711ac41b48e582ba0432471c7070e4a1722470c62f0c76036246fc36d05552376101814091af17f432048098242044a316c2b70bd617a4316846d08d22022357c4a10d5d233e09080ff1137226c08948cd97a21b9a357c6af05c5232e15e85b69193317c14e48c189f60b423b3c767027d22f663586c6916f314c14f48af9756199a454c21702910ba617483c0914f1c945f448a58942197a451cc5b01fd22865cf82e2913f14cc396461f809e079c1c7861f0c4e023244ec2f70cbd226615e8650912f053421446f38de6044a021c2bd0085225663982b08087010c1584893819e08ec0364891847e059a447c56308e1223615b848c911729f4444c05d160917ce2f9869a90cb05bc4324887890e14d2442c15118d1220e0e58114910308e40c3829490ff168c2ce83dd107521f647088df052921ee489890f052921e62b184748ad3052c2b4810c90ef158c28c48658ad2219243ac34b18512196086814b1705218e07a843301e610e41b7806890c32e1c22186a90d3a191a42fc2c3056121765f183ae90b701745044859944a215e02e8a3e90ab0c94171485380ba29f230dc2c50c3521460f78134909b02f400f456f869a15ba425c1510039201e0a8877c8d5f201c357484786aa2e5a421c5a30b36) (ReplayFast.packedGroup 6 0x1b7c356868d0d2a1a4408d811d16fa2f0436e81030a3a052c2f084b5045e051447e815502d619ac08b81c918491aee0d686d10d751be62b0855a8da3297424b8a568d770c8422484450d86191422186dd17821a7428d8101056a0ac42b0811906e20adc2aa84cf0591199622484470cca0bca350c2bf023e1a82358c15f02f11a26188821e8d030f140004675829e295a338c671093e126c53146719476125c51b46658622210a32ec15902e20512093c4a110c9039e07680e681df03bc093426981de09a2321c4990fe505fe076817e8c3f0fc436844b981da12e22fcc33117e50ce607783388b5b13dc43b45478932151a2d5c4990e290b662f182d8809b061402645a98946209a2c1c499121d09d60fb827484ab0e3c12a40bf88c602fa2c0c3d7115904ce22c88de826304cc14481308aa7128c5d0455182a21e6a2a7c50717d514a628389148a4b1284171450f895a0bca274c3950aa1065e1a98196899b0f9c39d44bb88ba0aa2218c54108e90ea6162829e841b09041f185c282f312ac106404d867e01340f08178871b0e2c234856c830f061c0ba427587361aea135c17b09d509560f3856c845b161c1164253867e05e2116c24b0b9108a62e785a2840b136462841fd88c21f8a0f6c64301b106de5be81a1022d05e60c284e8824f061419f843081cf0e3c40240d7800620a2069c639018502fe2298571091102760908898811f125c5c4400181e203cc05b800104fa0a14145828f10f5016e06e80c28003016c055800080b7000407880f300b602843c6405b814e000607880f303fa1f3c000886f011e0954129805b09a22112047c0f303fa1e9c07887cf087a0a3c000886f185202fc2fc823107ae03d43bf808f10e20e3c0f3812701ee1d7c04e80e701a6016c1ff85cb0e5e1cc43678665066605e443584d31089034e07b875f01e21f3c07384d1099e2114435817907fa0ccc33840bf850a10cc2e189010b89000607a81fd0efe023c438838f03ce049c07987a701ee1d7c07887cf01ce0a142198185067e035c2fc85c30b8a034c0db8229045a02fc424882b0e16000435887f481a703d43bf80f70ebe03c43e780f304aa034c129824f00b6187c422884f040a00044cf87f4836f06145bd40d7830a0e3c0f38231036e035c5bd41b787ae0cfc16c408f824e07f407a877f01e61e9c07b875f01e21f3c04e84390516039c14284330752023c0f181d903be1fd442788490b0607b4437805b067e0ffc0db85c50af21a242fc853b10ce0f5c1c687c6836f03d43bf80f30f4e03c43e780e70a1614a4292886d0bf20f4c1c488bc824f07f407887cf013a03cc142843d08660a3c2f285df0bc222ac437805b0bf2163c61484cd1101023e0fe85a90752153c07a877f01e61e9c07b875f01e21f3c04e84390516039c1428433051e09d46128797036e18ac1358c6b0cba219c2c087f50002023c43685530b8a15f42fc846709020f5c287812710de03e419f84bb00a220ac00781688b0307f42d483a90a9e02742c045a981e21f3c0798255049e016c0f6884e875303cc0fe87a701e21f3c1428433045208c442483a90bf1160607a877f01e61e9c07b875f01e21f3c21c80e704ea30943158c6b04d6219c344855310da0e24045426b8c560e3413545538a16148c2fc83d70b65153e07b875f030206143fa858310dd0eae5fd857884d3078c13443a98a4a1712143c53316f107b621c842b051609f42a7857b17f607b2136c4ab0b4109ae001808c83fb027c0fe4269800206043404205885609f42c781b317f507f607880f3014a1e4204ec42b01e209f407a857f0b02176c04e854f0a9a0212054c6c90d720dd204ec58108660a142bf85c301e203cc0fe809d0152028c2c28792813b15fc215827d0bb614ec07b80f30aa60814134826b013a1ce419f83330f52133c3d2426984d20e3c0f38433050a15fc2e182870bc20eac1d480f701ce03cc21e828f09721b3c2338711185215ac2d5867104da027439c81850f5109b607b80f10e8206143e8420588660a142bf85c3050e09a4215827d0bb614ec13682048aa703c407987d3013a1eaa143c0f101e60a1a136c0f701e609ac04e82530e721e7c19f84d10f5109ae07b80f10e820cfc19987d1099e1f32134c0f101e603d43b4809d0edd0816135826904da0eac1d480f101ce03cc21e828f071e12e436784670e221bdc614856b0b4e13a43e8809d0f5107f62bf842b04fa16042ed853b08660a142e180f7087a0a3c07a8205185216b40fe875f10e61dfc438886f03ce0e3c0c2833f0aa607fe62c808a83fb03dc07880e703fa07fc3b9809b0fbe1f843a285a90fb916b607b80e701e603d43d387bd0f761cfc3b587b903fa07fc2d4c5e103ce0e3c0c2833f0cca154e38986f90ad6169c27442058afe10ac13e85810bb614ec21982850b8603c407984670f5a08140fe81ff0b52154c3dd809b0fbd154e3b9853b01ee039c07985e303ce0e3c2b687070e1e1c4c33a85330cca16b425c87c901360ff41fc873f0f6a1edc0e6817909b2154c3ce47c981ee03c43a28b7902f21f7426887c88b5b03dc07885ad01361d145bc83330fba133c3ed45ad81ee03cc39f8b7906661ee426787b48b53081c21982850afe170c07880f30faa1ef42d485ad132e24fc25381b28fab026c1eb87e08ee703c407980f50ee6)))) (q (q (ReplayFast.packedGroup 6 0x2abe02e8aae8f0f1e1c29a425b8436096c05a4c4b819202d2623c2bd05bd311619382f098870c3c1544c3f82a6040a33ac6750fb913b60e084ec987b2f741f4831e987703243a2411d801e047233ac4ab0ce90bbe1a182ee90931eac42440ef8bca03ba5c9c45317252ffe2298bfe8283127c0a0473b894a1cea61bc0c9016530ce0f881c29863128424d8b44985705c40304c25831e09040b340158ef200540054c238242228a5c9c5031725307e0e587fe983b12ac51d488d97222df4158888d0225305615e87d197e61a7434987d091e312a447847dd89521f72604c463181130461c8855a88d70af42358bf2980f129403dc46500f52ffe28185710a5d12fe24b84be97f7140c5fa4bf7893e125c5774bf38c9e196435d4beb97a21aea33ac6750c592f9e0ca8058911b04644464bdf8a0a301a5eac39b0af52eee1e1800097432a8c24e8aac97132e24579849d15fd2e2624f84a116c11f3e0d487cf0a691a0613e8433050a0874340478189fe2b4a2b5c7810ad51f6e0a5816b119d13460d684d08f0b06a43ed44c38dd2130a1e2c15b0f090bbe217842706920f141774a658a0629925bdc4a9181129962b885348de7070437984928197032c2f64a6382ba124a379c10f02960464379467b8cf619ca2aac5710aa9298627f8aaa94a715c40888535041b08342984a5195fe140456e4941894e2502522c3e7063d28ee4a0815d047528e65488a3789fa2a4a519cafd09fa2bfa516cb1d09ee2c6a515caa108ae2d22511c4fb1542116c5a64997829622a24aecbdf098924760a7813c8023052c008814502d600e248ac6390d6d06fe0df80d4921f2d342298b4891fb09ec0b248f1877e0bca35dc1210d7519d626c83bf0ce9237e120859c917b126c56d48ad97fe031a455c21302912266359835c912b0d744c1897f18292206307864e90f7054409f47f582a21fd243bcb6b08b62a9a439c8731552117459c487388b6116454f487190e22aa422b8b6490e3116c2298aa490df287422d89fe9017202c00f486d966e11645b54631864218c2435ca1908aa283a433c867167211545b2486788a6116459a4859943a114c50c484f861a210a424c449088e22a410b862d077e303412085a08fc71f8c168423f847e051a3d5c45b0892111c1df88a9042e0bcc0ad87aa8db71b6c25f4845832630a2414c3070bb9209e5fb82b0900b2f5449847f5893604fa3f9c3bf0b411fc609a810a8fc72e6c2ee47e189f614045b947df89f62af23eec3bf05e91ef615f87bc8fb7169411747d5962e14045b447d385ee23c415847d1856223ec2ee47cf8ac211d23e6c121088e193c32c86bb81fe1aec40447c98b9e13723e3c447088a259a3dec8951261144e09285128f770afc15847b9858a049432847b7947e140452e47b5896211ca3d6c121024a26fa3d5c6990b411ea62298447088a173c4ae8552897b0af45d18b9b0d9a03fc2ee84bd08e51e9e32988088f4b05640a3404d809a11ca3d1c0c900d11e7e24b82d08f3b10bc1f085ec8f27062c3a2c0270f4600b211dc0f301ee009a11cc23b04721e4c141823b047201640134741824a0404006870f8c0e193a37fc239046624b2337c1f100d1192e37f84990e1d12fe2d3858a845f040c26386d90c95047611784bf0239179e527849905f60b445cd8931135112fe52b8a2706aa28bc52c8a3f097e1b4424d8a350d62070c0f8805d00d2032451244bf85a22e8c2f38741135112d622484450e890476337822f0352289c5178a5714b2293425f849b096a047451a4797886a0c5c2f64793805a0d34013479184ae0182344c30b0d111e3624c82bf0fe11dfe17a8bdd12391dce2e7859a8edf03d407980668ed7062c02c476987ba17023afc14b03f624b23a2c5cf0aad1d063228bc1088e047c40186bb17691cfe15f829e8e2b0f641f082f28e271284173470f894228da37fca51093628ca117ca4d144e08bc37f870f06aa1c5452b87131352181415f811f0c921a3414e84b701fd1cee193830b05e11ce634b82b28e2b110c303871393520afc08f806d010e0032387c35500de0324511805d14591bfe52c8a2f096b296c38a84b514ad145e15f8c76896b1c4c32786ff0e1e1a344d482bf023e200c2a084b50a2d1c5622187138d261c3e14f870b857e26a2380c11f1006044c35dc14b12a91a462b08528845f08bc337835500de032442c466f949e19bc52b4675842e168a289c1010a2611d2338c6f1053d12ce25f84b305421a543488bc10dba2f9c08144b3896e12cc38044bf8d86191436f86dd1782147425f81028cdf126417d86de8ccb199424e849714a11996529849914c508be1178a4c89a3080c2f0422f89a208bc3328a39148a28ac532849f0c8a17dc337814f14c119be24f866b840604fa332ca270ce219145e085e7947e06b40818675146917860a78bbb0cdd1346517822f144e0a5c22f8a59147e111c0d685e105e2179c18586d1088e0bc417b81ad0c8a110c5e08bd10d260404081829d0232052c15b814502d6045c0e288f70cca1764268821f0aea0b22332c449088e111426d847b0aad178636883210892111c222864508862f045e8869d02060ad40a58371028a05ac26c8117038a157a08ec11d045f173c3328a3f077e055602e8a24823b289c14b845f147e296409c8447035a1aec17882f70542) (q (ReplayFast.packedGroup 6 0x23431586270e221b241f68833107a11a41c6837302fd1d362f1856106e20dec21a874d001e1b843a7c0590ea11d3602b874f0e9a1d441e683ed05b220dc00187548ea320cc00187508e9b1d4c41a833f0e991d4e001833b0ea51d3e41880030e9d1d6e1ab83ef18311d660a68102847f082c11f42298a0e128c1144743850207bc067473d8c862a9a39bca93040629ea1d9c73b0766087a000c00118551aee0008c768d3700045e4418d80020632344c0010efd1a1e0008c628d030004629465780021e422f9c0011249165e00089408abb0004344436180020d8221fc001133110f6000892e886700044a5429580020a521c9c00112990b3e000896a851f00044ab402180020082145c001087d0a16000839284430004110427d8002312210fc001043d01860008060847722043be4201892e110a097c4f9097d03de0a9808e81eb052c2f9409985fa19f200cc099003103ce24c86ec81e32f3408a409f894e07f2041c11f020100c604f8bda80032514041896300020b3c49588630ede0804462812f11ee08ec1458001050a218c3b781c30106258c1678201125604bc47b88c501ea03cc03482b7054603dc086827d0d362f940788c7d006103c64c080f101e623c405980b5131a07ec1d384bf12f109f61588321064a26544b740f7851603dc0798285051e09f408c8687004e10cc43e8439822601045e642c78c0e002a11dc28b050a070c4c080f701e60a3c13e84bb04760464343802710fa01042198113085619641638491007110ce0b5816f1276317463e442b80762fbc08942c781e203cc1908325006e25bc08987dd1772195c059898d12f20e9c5f281fb097d08ee17b810d029616a44c6808f12f104be2d4812e84030a2c142876f10c611740e14001887210ac07880f5058e000421580f101e610f405a8201077e0cac2d4843d0f51080607880f3000202d4059842b087a10cc1478681078212b40d98597088a116422d820118521aec2ae84df05e2050c11d831e8abb03dc0798285051e157426c802902d2051235dc28f087a30a422289630f8e1374190816b05621a7c5e8892b1232231430bc11f0225165e256807a80030b3c0008439087a1cf416b8132859f10e421580f101ea0b1a000c439085603c407a8001058f1cdc5cf4001825e258c39e85a9025e10f4147827d088a111c6148743000205d43e44001851e10f4614845b088e11141008439059e03dc07982850f52173c26e832102d60ac434b869b0d3e2e8c30b8bd1000200a41798169125a165c163803b0eb222cc46386bb11691d66020805d11a50006079843d08660a3c18f855d0e8a050c0004743825e10ac21e832b0aa51cf62318453025e2dec5ef8bba83a7074c0424737851609f40e94681825e03c4079828504fa086c059412f88561a02041c8c50a02263427d898109fe261c07880f51256258c0418085038a24042948973173a158423f408389fe261c27d89810a02263404181a312c610e4145843d051e16a4480845b025e0b5c5ce875a8e6b0c0c0a8808e858f03dc07988d111fe005c1634201840222fc4a9413d894204f2399c2c30d8b158c23f45f185ee2e0a100c8bf12b20b0c45d413b8f7e027e5bf87fe8063052c13e81870e6a00c44af892911e605bc2f8890b013e198c09d82011285027e0b780f701e203d404f45f1806223cc39a892902de052c07880f30be21fbc09d45f1806223cc39a892902de257c13e818701ee03c407a8663013f2e445be87ff02260714461808506e20acc00380050e6500c6142828f120a09f40c3842b087a0cac39a80310296027c1d38b8303f617c4474820111dd17c607880f30165027e07880f3016a0004142827d043100c6250814b01ee03cc0188325124e1efc0b78667174a17c439b86c5013e19f2362c285051e24122f8c4a10f7e199c5d2816f064a03c407980330f16027c17282f700262e9c46d409f874e03c407980a1016a241a018c4a1029603c4079873d00621b142f886af03f605bc04f88b88d8b00c407a80f10d8a052c17b8ba7002623543df816f0cc62df43bd403181e203cc3d080310f1d1cf60a580f701e203cc142828f0eb21d0c39e816f11da241617b8ba702cd23b607880f30be207ec04d88b98166241239ac42b087a0cac13e8187051603dc07880f3050a0a3c07a8937124624d4476832519021cd463d8029127e0bdc24c88a10f620b8c1b886a716fa02140e28115000e22e2640c0f1050a0a3c07a86c502ce03dc0798029127e0bdc24c88a1000622e23bdc77b02252eee2158285086609f45dd48af915e04f263fc16f119d31f621580f101e610cc05a80b3042e0f025ddc21917751ab61aa86ac8ee7141c3b94c7b850a0a3c0b3496982de044a45fc8bf118e0afc4b44c7981260d940344c7786c60da410f4c75812a01b2639c1f718e3063c09a492588ae2492637c39d0109249661789250221041608281070a6d2f261c883e3043d227e5e485da876313ac44f85ca85bb0b741d84c6d894e051a448c18f11211e460f4879092bb257409e4c6b8c0e1a4c006829f010e319e1aa806c819f019c03683e5019d318e1ec8405043d2f6608f8bd898bf12ac2d14c2b82e630aa62ec4ad028908fe11f80b284bf139427084611851063612f818d00c1315e01483470bd91dce251877298a70f641c88401043d) (ReplayFast.packedGroup 6 0x90411e81ed102a001c410833b0066090c3cc823704460a0c13b869b103a0e740228776817f0f742c885db017e1702023c81b070a0cec07580da800f00cc0698241047a07b440a82430f3203ac11b8813050609dc00388230716011c41284c9099e20641988c290092207c06dc3ef084201ae31c822480930f742c885db03661702023c241047a001c4118033046e204c141824b01b6087c6148467008e1a6c1ce881d0eee0fdc29e8be910020952023c283048208f403588171852119c01980db043e08dc409824b03da205400388230716034c121879901d6011c40e83f70a7a30d419e85ca808f090411e881b046e204c121879904460e5c3bb80470a7e204404087c30136012400182d50e91011e12582550e0e1c2439286f50b9a08940238819103e003c3b7406b8066036c10f8241047a090c0358241047a07b440a8335006608dc409824b000e208c1c580d304861e6407586850e4a2fa429e853f103a204434d863d01021f0a09bc0eb01460fc435a40db848208dc11e8813049607b440a800710460e2c01980d304861e6407583e707ba205c40f83350b0e0fc438c406b87ee207434d8057872e01aa003c28318520a0c05b803301a6090411e81ed102a11dc24187e700ae209406d84510996128c40c8137000e16fc2bb821e826f0fec1208237047a204c125803304861e6429d85750ae2173410f87690e520f9c40f86c1102e028c2c382dc81b7090411e803300ae209424187e701a607b440a82430f3203ac11b88130a3e001c29d85750a96087c40e83e707c60f741bf88171036207c19a861e800f090411b823d1026092c12187990502088c2bc81f906f60e6c3bb881b000e078c13481370e92003c0cb405788ee0a0c05b827701b6015a069c23d04820a0c13b85e50bbe178c41088251046015c05b80d308ee036e2ba85db0b1a163c22840d3850630a205bc47b1851015e1408277043e16f42df85db0afa1184264854908f61142019c23d048208dc40982430f32106c21283eb084607b440a80eb044600cc3a480d30f86092402b873101b602dc2108331103209f4201882506ee207a05bc23d048208dc40982430f32106c2128423102a177c412827d080a102c40c80b7103a0abc48440db884a0fac1208237047a204c140838507160dfc40d8823103a1e2c200840b0a76207c41285870b91015e11182830c720314007805681a7106c0758413082210344128819103a177c06985f8806708f412082371026090c3cc841b03da205411180c3067a204c3cc842507d6108c075862f0c72036c392862b0f8600cc40c827d0812209440e85df06fe10820f6c243048208f43cc82371026088c0f68539043e106c06188130f32087c20d83eb0c5e1c9431d862b050e1f0a315c3eb080e104c40f882504960dda06dc62f0d7e18ec409879908360fac06d87c3080e104c40f88250b0e0eba29cc23d0482090c3cc82371026088c13b837b073e0e84411877703ce025c29c80c2812f025c3bf441b8136028c3e18407103d0a1e12480d881b7092406d41ed848608f4315408d848208f414281ed103208dc409824904861e6404d8283078e106c1e983cd1036207c201821f073a0e643bb881503ce036431f8627011a000c2e54285848208dc11e88130492090c3cc809b084e10d43bd83d5079a205c40f8285069a0d2c1a088150e92208440c84690066036c14386408ef70cb41208237047a204c12187990136178c075877b0c761a141c5881506921e2440b463d8bc603ac40d83870f1d07b61208237047a204c12482430f32026c14181ed0c7a18bc31d80db0066172e02c874886ef161c2e541ed847a09041bb881d04861e641e981ed0722206a31ec23d048208dc40982430f32026c11180c286ef090411b823d1026092412187990136178c075822305060e0406c863d0c761bd41bb80c50d0a003c199854c86ef08f412082430f3208dc409809b0492036431f86b9070209dc1e983cd1036207c0f684250732205415783770a7614f441285910bb507b6120823d04861e641e6881f078e087c1208237047a204c12482430f32026c2008405103a209429e85cd03da1cba3c7c6850c761dea3c5c5230af11e261208237047a204c12482430f32088c1ea88e08eff026c05187c3103e101c072477b9026092404d80d88d6b0cd436386f5018a003c009854d80ae1d220bfc17f13ee299c0a88a6c825b0a0409641f9874607e42bc40ed81da0e3c36743ab8d020f641a582f107810cfe2a6839508160eaa027c33f009d19ce33986b506b91dbe1a08c2087570eac481412d850608f4120811102591d56119825900c11d4e080829f0352319a102c7dd0c5a0efc10b82048ea305442d5874f8b0a04fa3a6c2f10e9708841794723894a1c86187828e8dc3045c5bf813c8d5f053c357466f8202067c31b461d8c3a040a02dc05b0e4518ae1f1806e8b670f8403743738b66226439042718cde070a0bfc17f02a6053453a417f93fa053c4fc40d7829e2812022c43502fe01143a7837b086a03b41f682710dc21084007863900ae089406b874a84e3021c2f2883f073601aa022c37b01da0dcc1f6862b08421794138882d01460112315c63918b2089404681df10250dce1bd84251056207c0ef8045012e026c0728788809f0614027417f86f603b42f181e70e9a))) (q (q (ReplayFast.packedGroup 6 0x2074412881f0b2213241d540058486090411e8799000e000c410834b102e0d4c3a48013069e205419685e304e6208c028852304ea00143f34003800e090c120823d0f3203ac11b88130bca00cc40f83cd00060d241a088151032011440e806b0bf10116120823d0066207c11b881304861e641128241047a00cc40f800700060d0440c83ef069220541218799079a179421a832d01d608dc409828104ee18bc37a87250d8e0e2c411878b067e14ec11688248007090411b823d1026090c3cc8033103e028c1e68007065a088c40b804507da0fbc1f9881d10321f0c1a383430e9220540098185018a18d42fe807500a2000c3bb4045848208f40228823047a090411b881304861e64003832d0bca00cc40f82850f860f3407582250dea1b1c1c0838f008d0116120823d008a209411b881304861e64019881f079a17940038435065a10bc075828104ee148c19f857d103a089437a86c706fe2054165836e808b090411b823d1026090c3cc8033103e001c21a82810496161c1f8804510461e2c29d85c90e521bd4112404587e2090411b823d1026161c12582430f320f342f28007065a03ac14287c3008a1cbc36780ed0702011e3bb8075103901162e4853d0a7e01ec40e40338bca001c21a842f0486090411e8799046e204c0198823008a15fc2dd8591104a092c024881707aa011c40e836f00ae0fec40c834706861d2401788150552004c23484551431015e1208237047a204c125800704861e6411182850f86015c2e4853f00f70204408405787aa0cb407587290e5e1bd436780c707161d241a8881480930cb41a6834906821d2440a8819030a11a41fd83b0808b001c21785c1000e109c21783c10a56090411e80331046001c0228349102a11a41a68749030a0d0440c8427065a090c3cc80eb046e204c111827700e6209412583fb050a1a0c3e181db03ce01244084045848208f40198007084e10bc1218799102e0f5402285210a56015c03d83c0811301d43e1407b800e10d421383790a56301a039cc070bb5015e120823d104617940038427065a08dc409822304ee20740238825113e176c03d84d509ae206440783f5048e05ec14280e70f8601260398776808f0e042f28007065a090c120823d0f3203ac11b81b310250116003842f0b8100ce003842f0a4617041408007086a1e2c291857d085e16542c98baf06dd001e11e824104861e6411b881305020a0c0038415083a0f4c1e6881b103e00cc412824b008a208c1cd85230f1615f429d8467008e20845f4872d0a6613ac0c187690fce165423e8c08808f02dc2d48768808b090411b823d102600cc412824b04861e6400383cd103e0f4c40d8681103a0f5440b8415078e0a0c046853d0f86101c10f8399073a1ddc023882110ea0114233857f11c60952023c1e7102a207429e881304960e344538706808b21d43b484610b6a0d8425283168067090411e82430f32001c1e6881f07aa205c1e9881b050609dc202868707320e6c1ce881510461ddc019882110ea1324024403384ee090411e82430f320f3440f84050b22176c232853b07a6206c20e8469107205ec40784d70b6a1da2003c243048208f43cc823710260a040f688150066034c0038821017e011410f83e30b7e0f742be881f104611a406e804710310116120823d011220940f68815000e208419d803304861e6411b8223050609dc2168057072a0e8c40e8777008a16442ed85730b81015e120823d06f6022441281ed102a001c410833b0066034c121879901d609dc411846900ae1b3c34287110dee1afc06d85db0a7613ac137856c81b7090c120823d0f3208dc409857f0b22207c05183ae80af090411e81ed000e208406d8089104a090c02b8241047a2054411846904861e64075822306e20fd41fc83a510321f0c26c880f02f63104039881081b7090411e8089104a07b440a800710420cec01982770d360e6c06d839d103a208c2c8877708d2176c29d8839097205ec1fa880f09b22062044c033026e087c120823d03da205400388210676034c121879904460a0c044882308d2065a02bc057103902261bd80eb072a0e8c40e877707ee1b243718627001e0224001854c826f00cc0698241047a07b440a82430f3208dc409822305060f9c1f183dd102e206c40f8385026d065e120823d03da20541c5803301a6090c3cc82371026088c1418197043e0f9c1ee8817026e207a0cbc241047a08dc409824b03da20541c5800710420cec01980d304861e640758223050609dc2168197103a0e5c3bb81e307fe1f0c04088110a7e0954134c7090dea07e604b80c283c7039c3718185001e15320cbc3f70a7a1b3c39787110b92159c2bf850b0b8102fe11e824103da00cc0698007032e0f7410f81e30eee0dec40a88210676090c3cc80eb046e204c111828304ee02fc412824b03f215dc1ca85c1103a15fc1fb871883f320941258467102a208419d80eb1046079c34181850b95078e1bd8241047a2054410833b04861e640758237102609dc1d183971046207405f88250367092c1fb853d18690376120823d03da20540038821067600cc06982430f3208dc40982230506087c1f383e3102e206c1c28137104a1364407826b0dee03741124197848208dc11e824308ce001c14188130f32207c41082250c6a14cc5bc85ca81b7) (ReplayFast.packedGroup 6 0xa0c14481c300dd015e189843a80a70af414685dc802f224c0344015802e0dc4229845b0a160174029886d154e2d8c546805714362d2c15e82b30d2e180c5d18b9b0bba2784092801480eb0e5c034405380ba005c029807900ea0dc422d80b714d626d404e8a82816f017400b805300f201d4285805710de268c1b88a11013b0b1409284bd0e7101e622c8a7d00ae283a029c07508a6116c22c800f00f22a7c0a98a4913aa2cb416981310082049416187470fd206440294079860e01e44db82c501d501e618381530f72275c04e89be80eb114c22d8aa50a16005c02e8a8b00ae21640a98459166a277c03a80d3057e2d2202bc0c900f2015a03ac45308b22cd4285844705ee0bec18380ed16b1013e06082f0802f114c22c850b088e01740278017016e02fc0628b3513be01d406982f7060e03b617880c110b1034e229845b154a116459a8b95159901d615f8074818b013c05f805d002e116c28580c510e6034c06d80eb853a1a345be8605136e289c5508a970086048c073c11301bb00d400540db888e0bdc18382f1018227fa062c04f017e02dc02e801708b203144ea87790c9e2e8c30780db167a0efc47882f714921df450780c918f202d4070855c81b714043cf40d3857a01d2062c04f00ba005c05b80bf08a6116c22c82d3026203144eb89bf057a04840408651018f125c17b88f113cd03162858125058a1de43dc82930ff21924327830506fa1814635835d001a149c35b87fb18b2079c04540c18192315a05fc0b700ba013c00b845308b6116453e8a8b14d601744da8a71058a02045ca84b1179502de02e804f002e114c22d8459088e052c05b8a7d151629ac0a78a73028a26d4541816b14e2049425e87a6816f052c02e804f002e114c22d850b017e2a9405b815310b102fe027814b00ba005c22d850b017e21cc05b886f060e054454d8849155a140424b87e3154102fe0a5805d009e005c0a9814f009e017400b8447016e28144d18849028a0494510816b0a02125c5da8a02816f032421d8c790aba0eec04bc0e10169005e229845b0a16111c222886d154e2d8c54680970296005c064843b004e0bdc5a5874505aa010c0c58678802f052c285886d08a62d8c4f082c508b62a9c22c84471436053457c892d028a005c14e86930f9a2b3a00bc14b05ee0bc4179897d015e0b4c00b409793c20b1409284470ef2194432482f717220bc419082b11695013e229845b00ba013c5538b63151a2d6c04b80a38942127457c8b6f115218b40a5816b119e2b3a04bc04f08a62d8c22d8aa7012e02045674097809e2d6c02e8a8d08a62d8c22d8aa70a1621b40a5809714360bf40a68af9169622a43f1850116dd025e285886d0876278417b8b4b14ae0c943de404f88a6116c22c844700ba02240278a9f166a29f404b814b02a6053c5078ae50192026e0a28793004d025e0408ac2811b2fe452440818242308c04080fe8113126424d849715122d645518af316c218b4454816b0296233c563404f88a6116c02e804f05ee0bec1838a8916b22a8c509843b13b2052c5638779184602065d181a305a1013e02e804f00ea0a7434686950c0a2f04229845b15422a0c5a489d7024a002c3bc803f0296054c508807b8192009a03ac453169201ae16289d680af01a42968066809f114c02782bf057a277a027c45308b60a7434786a900ae013c171405780ba2a245ac8aa30fc614040d2819f16c21784464899715e5013e229832514aa116c3f1819f144e0a7434a8bc1020204944d4404b8606023a024c5cf09461372023c35100b1011610e804b04b20512019c405078100be5bc81e1009d004e22087b0800f08d4030821302cd00161668c0e8007090411e800700261d24001881b06a620842f2827704460a0411b881304861e6400283d3065a03ac0198241047a001c0098749068e20641a8881506a6208412187990006206c1e98427046e204c140822304ee0fec1fa83ef104a207440f8591067e09842ed8823102214ec0ed82690719004e0018007047a09041218799046e204c140822304ee00bc20c8045102a0d241a1834f102e2064410801307f60fd41f78185104a207440f8591067e0984411881103b6025c12280c0808b09dc1118281048608f412082371026001c001802f0f32001440d83d3012e030c3198c1b0d660114410804710320d0440b829906b5011e0038427047a0904140827707f60fd41f783fd104a207440f87c30b220cfc04085db1046204429d81db071901161118243048208f43cc800310360f4c11b800704ee204c04b80c30c661acc140802f000a0d141a58819102e0fec1f78299104a207c1af85910a161da2017c799000a206c1e9832d01d600bc41085e50067108431c81f8805f00fc3cc881b07a60cb41a7834b102a205c017829900261b8c15388d8800b206c1e98435082e0e141c3838906fa20544118777103a0d441a7833f0e922084412824b000a030c04d8088800b18bc31a87250a662fa45bc853b08ce15ea001c0070486090411e879901d608dc4098223000620841a78353069620543a48817000a107c1c5837f1046207429184e904ea20443f382450302075c45640058486090411e8799000e000c410834b102e0f541a2881906a61d241a78815084e0cb40758223018e18d431c85fd000a10842fc83fb07de)) (q (ReplayFast.packedGroup 6 0x85c4c741e383ae0af431b8b91056207861928a5683af126417d87e28367020403c8015088213ec5ae887705f6228452c413785f62282098cb43144610dc5a540db860e04c2044c2bf119102060408079052e005409b808916ca13ec4ef82bf01ba2d8c22182010936117c5b487ab15ed02260f0808903ae115c03c8297002a111c06d89e3136e06cc18f89a311e20c1c0a9808f13cd036e0f0808903ae115c09b808100f20a5c00a8447057e037406d82f7063e1ef40d9832110e21f7427d82011559036e03c8137057e037432781e108ae005422388f105e21f8419084430f7a125c06d84b70fca2dca0f0c457026e01e400a8b6b154e06b44f082bf01ba193c080811f159d022609b8079088e0ed417982f505ee0c8404481db8f7a2782044c3b5088e0bcc1f480b903f60bd4190831105ee115c09b8079002a1ef44f18089136e268c2f08153138e023c42489e683af04dc03c844717ba0efc62280150fc2115c17b834106160d2c0eb8b6f155a28845b98153035a232415f89e683af115c00a8447088a075c24b84df16d62a9c0b581ad159e2f644f041d785a2110c5d180dd057e115c00a8089136e268c61f89e0836703e414b80c9032e0d5438a836f086a024c2f6806705ee06a411c82a103861a541448bc10fda1d1204dc4470202040c08f814b029e026c55a4137810201e400a8a2b01f202bc5a68b4b09f612cc1aa8137032f1b2c064823904e104de508830702a6040c0478ba316a20b44424849b15d904c60a988c8810301e414b801508ce020422f40dd888e031e34e8693056223ec14e40c5877e253a040c08100f2031427d806b018e2b14567818b092e126c56a87ab156901ae15e806a818f0a5c23382d3088e031c4eb8b4b149a048c098811302d605bc0cb8aec818f062c06e89e1018e04da06ec29708ce0b4c223812301ba295c077811302d605bc57c8197828a041c08487ea81df1964329869d0c0e1a4c36682b10566002c006829d053e11d423983f5071e0f3c07740dd8316111c09880dd0225062e22381858c6e1f8c5c887d281bb125c0c0809d00861a3419087dd01b9060617b84b105e20c8449040c581f201e400a89e315a221dc5a68a59058a048c0628131022605bc0698afb0c6e1eac24b8b72826319643298b7d0d261b3431b87b5053903160918015089211140d184ff0fc20a6c23f8b7106e2158448940af954206b45a64081833e06640ce8079002a0202044c9b7035a278a040c29708ce0b4c0d4844708be03e4044818105ee0bcc47882f10ed2030404080c502620b141d483550a2a01bc05788688263275c4f08829134503163468b7d026203140c1c49713c1060604e868d026e2df4098413793ae2784021849706421f744f341318d1a2e443498763158a2b3c10087bb15aa03b619087dc813b177404e408985a219145c38b9b17a22f9404482f70fc60276035829c8113111c17988f105e20e9c060809d018a02242c540c595aa1d8c4f3409d852e119c22f80f916d621bc4148b4c811312fc28a83a913c102065b5830710dd01e6044807901f2115c22e8873166a13ec4ea8b2d15862924091809d08ba2cdc24d849715ca1eac59e407980f221b455381ad166e11545b189e101462d2a03cc089089201e454f887308aa13ec55289b715422a5c51381230102027631b80d31769020624d8497153619d45564079802a01e459c84fb035a2754561811f020219245d18b7d05a2044c24d849702d62b943168b3c80f3115400a8081033206b45b28a59169a278c56887ad058603c46118041029601e450e4081802a111c040814b02a6053c03c8a051406268c4aa8bd8810311540818ba30102219c52a89df159a13ec5ec816b02de0b4457b84970c5a2da2040c1030c9203b40408c230882072c04e80c481db1eb432486d7002a2b1456889bf09f60b0c04e84750ac62b4a062cb4f15a6296c4f28bd90242034a04ec64916fa022400a8449013a02040908809092e031406ec9e70da22d44069c60517220b0c06e82b0818b0efc47885cf109d02765d186490dae2e4456289bf0586049416884730562125c27383210aa62b52044c09d002a01745ae8b2f09f6115422e8aa316b606b404484e316b61174551814b02a601e450940a3824a0b0c08086491722181436b82b3001a002c23984750702079c04582530a6618a204ec0d308ba1154062809d002a2dac4bd897716c62a9c27d81ad14ae028c19282d108862eb45d186d30d3a040415886eb058211bc60b851a81a7027459b40c59696027606980c5013a2e8c24c801511822d32069c0c5013a2e8c24c801501a6230452c40d3818a02743278ba509320c9417182f905fe0b9c3248b911746005402e82d10dd60ac428084fb07da0dfc1d7898312fe2f8a062c015018a034c22b8b39166a13ec5248b2d09320c94221869d056203ae16189d481a72a7c062c0c508ba2a82062c45d08aa12644398aa5144e13ec05fc32508861a7415882c3136d02de19285ea813b005404e81a9035a2ce422a801516ca02dc03782a513c61de40a581530876287205bc499002a032450e815301022b4204ec2db002a040c080814b02a6027422a80f9016e032421d80270e8a0d341418289062e070c2d940b788aa268408f8a00813b03e400a845f00f221ac0908a0280f3032421d8745054a) (ReplayFast.packedGroup 6 0x5d612c817504310b4e5db865485831684202859c80430964010402d8a8a00b2157c3d106e5095612a838f0bfd0a9e4f7815114510a9615682a906861aea0c2c2bd0309094621384a504a10a8e0b78b990f7d0a662dc831a8527180c5d18b9b001a021c3a9428d828e31441f3876c817b182c5cd801f054202f45e1428782a61e0a0ffc14f0279077e0ef835d03fe1ada142c425085a0ba2128c32912cd00b61288be9005a0dd213ec4a905d909d6184821e81b7048406d42738382124c2768c730a6909c6064806684df1114226853484d70c2435d426987c2087a132c3e506dd080627c8200826f126409b426182520432129cb7309fa2dc2125c325113a0ab206cc4351825014602888d701b1022e0ec808a848b08cc32b424388060d0410f423782ae0994030422f83120a2413d84ab087908b61cd8c108447118c2aa417584ee0a0c0ba404988ca01220fcc325056107b624b84f90db506661e2810f0222063c030418d83961d8a0c5c4ff09f62dc20c0c1f5026903be4a3800112a10376161859f0ef10276161877900821c3c005408991521f6c31640558346067c06d4037824200d631b82d116fa2e8c0cc8114805b1ae4395401785fa1d72008c05d002a00b453e846700220aac156801715122a3424c82ad05ee0aac15b8a831142289200bc349061a0c3c00b809305ad0046008805d002a00b453e846706da2a3c4da8a83058600d4154803715120c2462186bb13f6289402a8a71094a010408e81230eae10ac548895b06421764627403780ba26d454182c3005a29f41b68a8f09f600dc512403580ba00b453e82a3136a2a0c161836d151e13ec01a8a25006e2a24252828e806f0274546403580ba00540168a7d14d62a0c01a813305562a3c1aa84fb035a26d41618125020219243268ba30dae1b7416884730a3a12bc051403580ba29ac01a8011006d00d615b805d002a00b453e8467010e024c16b89b506921d0415681ad006900de02e8a6b005a29f453881211012194c5d18101035206b4036803586da2a3a00dc2a905560d0435d401180ba2a0c02e8a2500ba2a3402e803501de02dc544801b002100d602e801509ea13fc5488a7102de2fd4539401b858626d2008c0ef00ba00b453e80150022125c06e8a93061e27ec2d48a91136a29c40e58088802318dc3228b910c2a18441588321006e00d425288eb13f6212c00e801b002229ca077c05d005a29f400a82f705520ab415b836d151e13ec10e809d151212943a640dd855212543a6409d864a12642db402d80ba00b45418a25136a29c409184a5013a1d8c08981a301a618dc34685dd03022a3204ec2bd0cb2194c34e86070d261b3415882b3001a177423a832f07ea03bc18282d880a71924337402d80ba2a2402e8a8d00ba0bec24c802d09ea140427f8a9315222a0c02985dd00860dc434783210d520b9425185cf08ca153c2a983a70b46166c27281cf046e0632016c05d03ae2a0a00ac05d002a00b40f681f908ae088c5478a8b09f62a0c22382bd03ae2a24538818b01ba28944da865902460604089809d01a61a320c5c1d715120af40c54223805a087602e8a8c83f300b402e8a8303da00b400a805d151e29ac53881f906b20d5c0d68911121a08741118225823e26d2111c1ed020219243278b9116fa1a4c08a81cb05660ac414e83f5065e02a210ec2bf136907e6016801500ba2a3c0d684fb03da12cc5464199833204020f6c02d00ba07b40fc84551515078e08f81e283f300b442941ed805a01740f68a7d08ba29aa0f6c05d005a2a3402e8015005a2a3c02e802d09f606b40f68a9103f204944da41f9820219243268ba30dae1b74168888f095e16b20f6ca71088a0484080864917462df436b82d11012045424b816b038a2a4c25a80490ac2139c23841e38396036a0f0c2c50239076e0a6866a832f140427d8b76823b072c36240db98b6040204dc49b11090226020812301e102060a68c6880f30a0c14481c2805b00b40408079002a02245ae8b43035a2d6c4ec82bf01b6284c04d82f702622b1a044c08900f20a5c00a802d01f2119c22f409b81f210ec0a5819706aa1872044c07901120bec17e8b4b005a01e400a8b6b143606b408e4089805a01e400a809b034a067c27d87e1121e2dac2f08afb1152278c0a5808882630afc08f86ee813701e404d8b4b03c2076a08ec0f913c2065c56783550d41026e01680f900f2005424c809b026219a432182d10dbe0fbc192832317462e6c1e4829d057622540d6810302a604744f94131893200b407c8079002a01744b28961015e2d3409880f913ae047c35681968137026c56241319422054c081822f0c9e16c42d7860f0d262e9400f801d172e1bb417280c306661d6a04dc499005a01e400a86690c860b4436f83ef06462e8c5cd83c9053a0aec44a81ad0206054c50180c9137e201404d402d810201e4016887109f604c451581e3154e210432141e388ae2d8c0d9ca55064a190a098caa308ae2d62016c079005a02040358130820f12640358c54805b020403c8015057a06cc0f18aa316b6041c16887e317360bdc183829f14260d5406486cb021200b2083cb5b08ce0a5c24b849b16c22bcc454815d020e0b4c4ec8ac70632284c09183070fed078e2338297088e075c0f184a1093a295c192804305fa117c50d8af916de))))) (q (q (q (ReplayFast.packedGroup 6 0xafc063429389f6296200cc05d003212cc254829307e22c5c60a8b0511d60c845f9869d10be272a1f8c4a909962c1427489ca8527006427584b3052612a456e83f11492295447589a90642295c0a780dc87e305bc27988eb0642146c08f841307e22d8a28dc9df099a2782279cb3518fe053c59b44eb803212a42658b05052712cc56e8a3f02de272c08f82bf0526044a26bc69108e9034e0688084803312cc00c885b09d6017458b8a3f09ae04844e5864900820b0c0698c4c89d7216c42b845500ba135c4e58b190c92193c08f804102a61814307800b0e0a1df226bcb1905ce272a00cc019111110de0a78436803312cc00c84a909ae13a615f80c706b5006642b84d700ba282400c8adc89af01744e544d5823e1eec15f80e686af11941ab44cf82de0c62266c12107e3126c1f844cb861e23ac179845504420aa2264c445133a0c3c3a588ea897f2bf44e384ff08fd12de58c89cb023e0fc2259c05d161912be0a68c7e88d301dc257441782d21912092c19f0346036a026c4a108861a7416886cd1746180c09282c30b8e002c44b81f9009901de2308076868b13fc0e58344849f093c07443ef864a0f1e22c836d02660ab415b88e6871f158c092847486c30c943dd407780ee29c21abcb7d1722173c2518115022607140b5854f0c621392199c3610a5d0cb609082c3065a00341e38475071e05ec20b420980560cca03bc077095d04c625f836d0412262c5ff40778262115403b8a8907de2a4c1ab849d0c6e110c5c88ba51506191c51243ef88aa16a2098ca7d151204c42598a8d05f62a0c1ab84430d2612da1d4c01115150d5e549850114f50cc60a78380826312bc54483a914fa29ac5418a8f151a0bec53d81ad026226d20bbc2fb02ee1a4c5d28b97053a160c33e835706b20cc41f7885c875301dc544845314fa29ac23487c514e50e0617d849907520d541c08c650b4a06a45c9446995062a3417d849908a615c4283814f07520d542e78529172e155c1b8868d038a11a203bca7100ee2a4225fc36d187112f615b81328903127401b407780ee29ac5448a37152629ec24e81cb0901123e24e8443174a12f433e42d382461a8a03bca9105a629ac54489b5151a126403b8a8f09ee123c23d42d385a629f225ec14f0e9e0a4225cc2fb10a90b4e1698a8914722a4c24e82d117362a0c54682fb096f24c44da44b3893a126454a44b1835231aa0d3c6690522161463440fb81f6069a257ca8b002229ea240c2250d450b4e5488a71151212041698a7f14d204845408499096229da169ca89090229ac1698a8b151a12bc53d42d3950a2a1c1698a788963072c27f86a2895f13fc0eb448f839629ea240ca6b120229ec54781ad03c626d2169c1cb09fe12641694177893205da23fc11f08fb072c351447b823e1a8a23bc64505a222dc5e086cd06aa1f3c0804473811e169c17b87fd0a390be622e850303820db417c827288e300ac173446f90f22f14080446997222df4159848f0229117e2ac808287af0c841eb443d89321b0a21bc49b0fad10a61798bdd1489108608a82bd0ce109a61a082688007000c4c5441f840631a220ec84509b9106e13d828304351066119821a86f3080c1bc44178bc606b40d5856a86f314041bc4415890213ca07dc0fb0d450eb61d68a7a88270b0c5c78676881b126c1a2433d937e277c09089b6864f0c9c19e440b97e20884287440188ba23921fec44d04de0ff429743ff869a1daa11ec4cd0b8608f43d743fd847a170a039c97500e50fee1fd8a1b029a2a9a1fdc15101ae27fa1fbc18f0e3d0fce0a5877c87e3053c1514275861a09d2124c4a102de1ffc01885ef0cb209245d287130a4a0f2c07443eb957a0fa602e8a708757043418e83aa87a70c1c1e9421d843a2c6206bc15301ad0f8e57f85a715f50f7e1ef8b6f093e2be21efc49709362bfa1ebc6770eca0f1a1eac80b05390f4e5eb855087a3005455e43cd802a2c5a1e3c12308e50ece4e189a502de26ea1d8cb051672275459d8ac3023a2cd21d7cadd00ba29ca1d5cc2d02ce064c26f402f805e13121d4c2f90f0a2ffa1d2c2fb098d0e8e1c88c6e873714142dd8530872f1c541cc821e871b111c22284dd180a103c2ed438b89fa127432242938526194a1c3c4f9093e0b421c0c499172e0bec393437b893618da1bcc49f0c450dde24f81cb040600c21b9c14f093610a21afc01514150d6e32786590e0100660a68041100605bc324864f0c2a183c00c803883df07bc3aa434f82be31b2011c0230add09061208c0c868b2edc3ff42c5858a24f21a1c0270052052c2f8433f86da01b2019c3df00650cf6194821e86770c3c478416997822faa0a3c289050205a4022c045028d0cce0d6832c865f0b0c09186d708610cb609281008647126c4ae423786ca1e1a016c3f70059077e1c481de8463056c11b405b8462016a18cc49b12390c161dc83b2850b06e463a4243850a090a045c3830115088e2818222832f13fc0cb42f988a62992121c3db04850bb6253865c848f116c37942098ae2140c229852f047a29920eec55b0816155a0bbc14f0c9e199c07f8103027e1e6c0ee8177035a06c4123820885d312b447542e782a6200a153c2a7029a053c4fa42e3868a139216ec5cf126501d61c8807485b31284457425584ee23f20f3c1e704a9016e2c083d700b5) (q (ReplayFast.packedGroup 6 0x126425f4103864a13fc0e58455022e1c0c2f7865917a20adc0688ba5055e2be410b80bb074e1bf41704053849e0aec00c80a508d2014c57680891691014e00f824f00a613fc0bb4053803e014c1278019014a11a4081817788aa2bb42558c09169d040e0e58aed0c5a05ac08b808d97a20abc5a5405380322d0a00fc01f1492040c0468019049e007c527817709fe08ec2508a5514b604841ab8052847713ec27f8a5b14b20cc452b4177894200dc52a80a50afe23e447a819f14b6295c0a78177070229620cfc54714ad046e0a681a5033e1c32081c01f1499026631688a902d6052c4678a54811b007c00c80a508d228d401ec62d115205ac0a5889b1351007e1278019014a15fc01e813b027a007c01e8019049e04ec596824f014a15fc09e8019014a11a40b78b4b099e0cf433381a90d26211c365403d80320294234801f049e00f404c8103042e18b459b816b0df630dc1d380d1165a02345e381a30bdd040e01e8ae481332b8c31688a9029605ac44d89d280a32bcc0448b58807b007c1278019014a11a404c823b0956085c31688a90d621e940a5803d0206200c0cf89d7064a0b6201ec16b001e19243278b910c2a2df412483251136044c08b81f90dd600ec01e811b03920ae41fc805084931a4c61b826300c202445a588470f4508ee5768325047606a4365835504fe0afc4e3423b938e117c3dd41a1851603a606f8c368133006405280c308d1007e04c824f003202942bf801f142603a409ec325049212840b781a303422e32074ca11003f02640b7824f014a15fc0a6823b094204f433186670cc218545be860f0d262e945d1801f165a0c9442a81170e2600f418081c901d108ee1278019027704ec5ad4099803202942348099140a22a40a5862d02d6226c4d140998032029423480c3047622a404482a1166a052c04c89de8543006405284690c5a05ac15089d5023e0104046842a8543006405284691152052c127809913ae0c9415089e309f60b6632189e085432784321838109fe279204cc11f013108ee5728aed064a0bf411541ab89fe2bf2061caf30c5a05ac454814b1136276204cc2fd047603fa00fc14d05fa0264081801f05420a741e481ad0356030c1c2891506b9093e00c80a508d2093c31688a902d6052c44d89ca8157128c28385cf11be02aa127c319014a2c3451f857f064a2c6456e816f099e053c35786630dc20b6417f8615049e00f21acc32504910cf65de81fe8633006458842e38946173c23282e300910b9e6048a5a8453000445580608157173c28384a30452029e2ce83dd0b89029642b84b3003205fc192805d014a2b7425580a7162e02ac0fc81690d3d02ae58b82c31395029e02e84b3003205fc19280a515ba12ac58c8499014e2c1422a81fd09ea2182053c137057e272a052c16f0156185401e80a5014e2f4a055c4a10cc61a9c0558bda855f126432242a7894607f2132c499097102ae0558712844b047c19e417f80ba2c42062c06704ca01b200cc225018a0064513817f02de0a9c55284b514d61f744788321061e2a9c54f849b15420af4465870309fe07141ca8aaa854f006411284a909962a7c55084b514d61f74478832105ee1ef44db4225818a00644ff8a2702de08940bf89b700820abc55582a7154a0b0c0918c4c854f141c00c84a9054e2ebc54f42af818a05bc00c805d183e29ac32c87dd092213ca153c0c500320afc1e98aa6844b0064550417f80322a72062c019153605fc01280c482ff006410280c5896a29aa00cc0c5003205fc51287dd11e20c8417b830f149229343de89a882ff006406282250fba23c41df802506420c3c0bf8b3715ca053c0b7879b0cc6185401e80d1189505fe00c80c5044a05fc25482af05760a9c09d89e085772d2c09dc14f02750abe47882f70fba0c840128aed04571ef44e3422589520894539822b150626d4153c2bf023e031c32c8968844b05fc254822514fa132c1d44225895212bc541417f947e05fc112822b11e20c3c582422b895229f42658a8d099a2a2a112c17f02de15fc53d88f105ee2c6424d814f0632199c330869317461ba4150829d0206131c1c2822b0a2a0aba0bfca7b004a2b72062c0c5040a089415d817f14ae126c4f982a71352047c23881a50ecd05fe0bf80c5040a0aec11284a902de0b9c50d83190cc62df44048c1f143221ac6048a1e85cf031410282bb044a0534275813b13c10aee47882f7146a281457c89c7052f054c11d82e6844b2b7451f81e39632126c25b40c58032031425489fb002a0ea46048a9103962a340a98225114505fe0f1817f0fba23c4102832105ee010c3de89c71396277c4d4816f0fba0c8447882f70f7a0a5c214851b134605344f181ad1192040c63282bb057219243278359172218545be860f056a00f460f8c0b07f22624054417f8032148409c80c502fe2894546813b893604ec0d187d68a43078c00c84a914e612be27489b483c72934290820515da2c3414b8a11095e2d24214851b169e02bc0f189d68a43006454140c5803229ea012c8f1018a0094454451f8936191228dc4a9101913ae0a6811f105e25a2214c3bf095210a43b9440d93261a5a120c1cb0819081631688a90482081225ac05d09d50e5625485a90a9e12d41ca830505e60c4434444f3864200ea162c123058913ae00c8a9c87e3) (ReplayFast.packedGroup 6 0x130c24b853b08ce11745798afb138e0f8c10082d10c0e1b4c39184a5140a0104004814b011e0bdc1474009822204340d481190a32079c004454795ba097c58844c388e60fb423683a90985151600084a701de0524298c15709a7084403044c3892e12fe22e804b90c211745768b4d078a11742cb80ef1422052c025447387520ff457f8b6104bf04ac22e83c50002129c1678393000a0c240ab82310652097a215c45d15c22c544e884ad059e0e4c51d8b8705ee052c506860d0ef90ff624c83ed07df11b422e886116a10fb61b6813309da1c740e0819f890e067c06a43a98752189424d83cb88ba21921d4c45d05f211b41d2c16f093615a43eb4385821a04a461d437f88ba049a1bbc14b02320a8a1acc49b09850d3e24f83a8867f0e1458240cb885e032a199c42506650cf624c83a4855704ac2f942a183820cfa095c12b0541088e27c84728027289c0098aa081530d3c25f401381522a5c155850500322a8c1928011054e2a7c0098aa7067a190a009c50500322a8c00882a7153e0c942e78223154e0dc432182fb00250aae54b8a9d07fa0aac54f853105562a7c1fe8aad06fe12941f642ab87fa2ab41558aa317420fba166c16f03150aae22c8c0715560ddc0e58a9b00ba29ac38e8133136e2a9c24b82d3154a0b341558004869f082c1a740a981520f2c54b801915460c9454f8aa70c860d6454e43cb81522a5c00c8aa30022115415384f5154e02fe24c8860815302a454e8a97155a0de454d40a9817e02a41e58a9c87db0c544db43cb953e2ab425383fd136e0c541bfc497154d0cd621282ab865210aa135c23d04d60aaa128c4650bb2094205fc0a9155a2aa454b8a9d07fa005411e8aa7136e0bdc24b820109a6191434e8607154a2f4415840a9953a02a455183fd064a1cf454f40a9953a02fc29d83fd1236245c5518ba1064a197c33f8443175a0f2c1f6869d03f20cd41bf80a8817f142404f83fd15462e8405f8aa4800b0c2418686bb000a087a29fc509013d134e2308aa9155a2a9c24b808f03da18dc0a583a718ba2fb40b5832109a6223229ec2c3023908a625582288a7321845794533880e0f02298caa3064a1cf2296c57b073514ae2808a208a5314a424f849b168114a6573849715d1149e27d8a1c860b12a418282f305ea0ca42ae452589f62ce2291c3250bd103ce19280f28a430c1c047435d86ba2bcc24d8b5a84e7148424c82728a4322f458941f59632126c56e40b7860602da06bc0d703ea2be228acb370f762782279c4a507be0c52275ca1b0082278226cc4a110c112fe1aa84be89a326bc4d684d113610e3e161838e83b7127c0ed44cb8952132a264c44b0991133e02e89b4899b13fc52d44c793d20afc59f44c390f61dc440344bf8f4630cc36544bd894a132a25ccc570806266a00ec153060e0072040c49f0a02020225bc4fb169912d6365839d04e102e625483bf11e230f405c44b389322c62180c05d1505093e127830115b512be5b384fd16d111b63f08b1f09f22c6a22fcb17160a2c644148a0888a30af415f89da8277136409d4315857e0c5209dc13b0a0a317a0f6c1ed0ebe023a199c4590a0615cc1994205804a0812215cbf117da0eec13a44298fba23c419082f70f79102e34587ba87fb140455641e5870e169c26140c1861e032406081e50bda23ac1a8844705510f5e16183d685630b0c09180e705610f5e1eb82b087f70b0c2db4315818e110a065c31501950fe6068803887cf12741eec49916dd0f4e17d8ace879314044f34323860e05bc0a883d3064611b41514031834a068c01843a98a0200da1c2c50116790e060a6813e8023004400f8aa486bb128424c8af886b313ec3f08ad1003e2aa219ecaab09fe2a72198c78115790c6659d84ff16090c06250849f16290bfe0dc806085cf285c24b8a1485c3125c59842d980ba2a22104c4fb04110aee0878c71022101be157806e8573126424e8b40855f043c4488110854306e4617428d894212745744249893212745924197832e0922040c203010109ce2508ade849f128424e8ae08493092427c84f71655092659384fd165104962818124844b03e4112423d88160aa211dc44507f907d609c83fa83df07d43a141b786120ab20cfc3e70479062e24f88dc831306240f7401f81f2007a09ec49d0ea104ee255828c824b115c529410388b609ca07ec499154d004600f8a9d1542007c07e8a9b144e0c94008862d02d6104c4db40fd803e15fc00a85a91556072c02e8359144d036e02e8468818701741d440a588c2114204cc5a91611015627f8b4e806b015401a4089802a16a2029c637036e2e32028c3a70c1e213405c403d831628b200fc24f003202942348051003e026451a8a4f094229540928036803f014400f803d08aa16a452d403d8032007c028824f014a11a401e84ff0032067c527403d88aa00f451a84ab0c5a26a4173816b09fe1f2a01ec03d0c9501461278019014a15fc0298051027a04ea028c053003e093c00c80a508d2030c00a80510396040a028c01900a20c9406d862d115202240b5814b022e1c0c32982b7044a2e8c09980fd16c9036e57b865501b619640d6869d03f212f457d40c380a6007c1278019014a11a422a80c3020716a4081417789f62bea081cafd0c5a22a40b5814b11362792061c0c30a76040c0b5862d15f2))) (q (ReplayFast.packedGroup 6 0xae0018069095a00ac38e896d061a11641b681b7026601cc0348003013e00ae0018069011a028c0348003005a12b4078802b05ee08f400a80f680570894054813101aa04040158baa826308945b189e109d60b0c1638bf28203286403b8a1a81ef272c58f8b191412125c23840f196a22d2406bc0771695028e034800308aa08f417b800506520cd45f683a7014503564f382971441028e051805d151e2a340f68a928153297452c8a5701ee27ca051cb1b163e07b458c407385ae10941cf80730476035437f81bb095a000420e8c5c813f0014256871d12da11641b68bbf02660ca419a846117da051c20284e509b605c40008415037d001622a800504790236256830f05d20bcc06084b88057125c0154077892e105a034c02d0006129c034807708b22fec312810116c101de0348003094e00b45b081af020101a6034802d000601dc046845906da04cc5fd82b70c4a027c24e824b14aa048431b86d708ea150452d409f96d22c7c5ba81211106196434e81f914b90236046849d00d200b400184a708da19140b48225006a2c5a046c07700d200b45b48b73163e279c0d682090932028a03bc069000600b403b845917f618945a48b5109022c3203bc069005a2d245a68b5113ae2c3424e820880d300b4054836d026604c415b808d16be2c444ec81cb023e03c408a86590c0e0034527808700ba010403480770192284a046c0a906da000c04f813109ea129c016808d08aa035c4f089e7092e092c4d440d7805a1154001814f093a035a046c09f09ea275c5a78b0d023e023444140a9805a02a45b08003013e13d4253810193b22d6c24b80d785a2035c32240a98152000c04f84f508aa129c01681b1093a04020d8c003013e13d422a814f94ba0f74430410190c20b4432289a901af2e8c5e88700815f010420681f88153000c04f84f5005a2d444eb811f161a02bc080805d0c9e193403b860f0dba2d2c58680af169a29342d382870a3a02a4508404d968a125c5a34003800603e400482f88007013457c804d14a200b400180d707be281423889c681af03041d7404d81ae0134111802c81af00b4001804d01ae11b43128459180d035e0a784370a3e2f044018386809b035c0b68003005a0f7c4f082d11746013206bc02d01ae05b623681310c49035e24d814f086e147c5e0880301ae04c40d840d789a22692026c803097a035a001c16d00062e24528864517a20b443668ba30c0624e40168aed15ee2b7432a8121110620240e481c7065a271a001c16d005a0894026845906da04cc38e834905ae0e7c001822396c62c641a78b6e8007053c1b984f50a5e14d40d48002809b11b41118b6313c22d2c0268b5a844711b4112837282db05b4528845517122bb40ffcaf310c228d20f2ca3110c22b6a0b6c02d171205b4098871d05ee18940f28b6d163211fc4f041e58c4a19142fb82d11746053c40189e7091e27620d8c62505a22e8c0a78437100626a20b6cb89005a11b40b641af96c213e45ae416d88aa05b45ad8a5702f721845a5416d8c8a17dc16886d317461154233814f086e200c4d789b11162269c0f2808f044607fc19b817b036206bc0b64387935626c41a789a485f32be4135846d08ba295c1ef886485b3001425d871705961aea128c45d04a10b4e4328a42805b2a9c004c009002609ac01682d30726052c16782f714ba023c52c425184a22642169c26b005a11b452e8a35147e080c02e809b144a03044f942a184061fd2135c3ed030109460f782ba805b00b43328a5d14b2295427c82010d3a293451f81fd935218dc36b8b7d05a606340e281fd14b500b60168a3f08ba04ac1e2805d0a8a2892103c3c50a89012e588804b0e3610f2016c20714ba11b45c48a35149a296452a8a3f06f6169c5c3820317222df436b8be50b1226a43d9876302460b0c016856508e9081e5c4845d08da297451a8a4f14b228fc2d3838704062e1c02e86e9171628942d5813f13e6052c1c241fd88ca048c16187b307ae09ac23a404b95ba2c6c5888a7b040e0eb40974009802600240258251075206040fe82db059e0e4c17b814b0542125c58f8b6916e62dd45a8853d13cd0a8631282a1011e18dc5c8860516fa0b645b282f9031a278a17cc9eb05622d5216ccb0f16462c9c19789ce85431894215863716d22e443028b7d054206344f342a193da0ac45ab41fd830218941d481fd092e060431b8b910c0a2df425f8b4316b20a8419789d885430ac44ee41fd83fa2d82128c0130012012c1d48a3307be18dc5c8860516fa2bdc576825104bf0cbc4e34251856227220c0c49309da0a840c7818080970024009825f00960be423682d908ca094424b86370dae2df45c884a716b22d0c1eb89d885b3119417c846d04be125c1d486370dae2df45c8804b05b2129457b8aed07ae271a16cc4650c6e1b5c5be8b9115ea2bac4e2812305a60b0c3d983d708ea0714135c371089e1be212fc04b04be2d84128c4a708ca11741e282cf07260944184826b04ea0e5c42283a100da06e4000823109b9097e1d48afe80970be423683a903fa117417c8499009507f624c83ee8013004c1f680090a7e0ea41f6825f15e6142425281fc84bf0fb40cb83a908ba126402583fc8013004c1d484c30a8e002422e83c50256097c2a282d883cf0eec10880ba80130ea41f6846d08e6) (q (ReplayFast.packedGroup 6 0x12841a280d5169d02be05b80af08c2128c22b80f116f6115c00180f70202126c52b8c1f00ba1964546869d0fba0c8428a410188ae219418a89a881ef296c1d28b6c81e302dc057845701c70d7443285e714ad035623084a30256115c2e780ab009a008402482e309ca13c4195828b08122ff42a740b7815e000c2308457149202dc5978b7b1676307c5be837b166d02de22b8126815f01cc057805d14e61f74478832105ee08aa057c073146a2bcc192864315f102ae2e78507094621fc0558110804304ac22b825905560624010810c813f000c596407380062b9202fcae5146a099457c400595ca2be43c689c68007000c00f8013013e001200dc4b716190016001801f0026006c0028b0c8037006c002805f08ba01cc0578aed09362d2a00dc00500be006c05b8b4309322d2a05bc63716fa2d3c5a4818d13ad02a606980ae80bf1174002812b00be0f1422e80a88057084c25584610baa05cc26e802b09de0cac211840312e102a602e85451505017e00d800308ba001405b84cb00be2bb4054849b00ba2a1a05bc005016e034e6188aef09322baa05bc45d000a02be57680a990ca293204fc00308ba028c031408d89521c8200dc08d00050016001801f0026117405180630009001e1498a3e800b000c00f8013000a117400d8c1d013e0cec00380e303ca18dc06a8a410b52291c19789a4800f001400d8003003e004c22e8c1d0676027c003864b0c6e2e440fe8a54800f02a41bf80068153117407b8af2813f1174095838500a305840d0843e8037000c00f80130146001400d809f042e22a4034814b015227c45218a3d09322ec41818051088502a6001801f0026117400280a3013e01a400d8b110966218204fc003003e004c051801b147e000c00f80130146006c002845d013e02a43ee805f06422b741d2816f1642104c4e640a98006007c00980a3003602a41bf8adc8153000c00f801308ba09cc4328ada8147141405480f080370014001801f00261174057801b0b5201a40518003003e004c22e8005003616a4316816b015e034c19281010826278405b89a2820328645b18b6516ce03cc24c85f4803702bc04f801b0147028c52a40d396b22d7c5ae853d13b1006e0028003003e004c22e810502de040447883090fba0c341908295065209d400d83a1056e1c0c41381c501a504060808105813e02bc0028003003e004c22e8af7000e1f74194801b056e2bf457d811d138d02be0028003003e004c22e812b040e000c00f8013000a027c02f80af003e004c22e864b094611844f98a4f14ae296c18181cb0cbe1a8c19081190755017e095845d077e0b643ee8409082202ec05a8215055e017c0e940af815e0406001801f0026117407bc35d10c902be001801f0026001e1ae8006800b000c00f801308ba001427a80af00c603c61b68102815f001427a82a7000502a622e80ae800b000c00f801308ba001460e80a9147e038c22e886515b9038e391827281ab000c00f801308ba0e9416940a98152030a057c36d026613b40e088868153000c00284cb003e004c0aa800308ba30741ae83cb0a71018e2d4803c800b02a4001801f0026018c00280ae80c7018c0028add147e2c5c0b789cb1412048c1618438815f0e4c0ab845d078a08a40dc8250814726a40518a5a8153018c5888005162e28fc4e58a0902460b0c05740a38a7a2962031c0050185001e579845d10c10016001801f0026001c03182cb013e001427a803d06da124c276871d05320412002c007000a028c250817f1511028e0028003003e004c05183cb147d028e0028003003e004c1e58154800b001c0028003003e004c1ae845d03fd01be0bb8adc80c7000c00f801300c60da41b184bb0266001c095845d08f20c6c1e1834b00de027c2bc82c90912112c22685a1025a171204fc003003e004c046c45d0b5101be001801f002612ec0318369000e0c6c1a5836308f209a40028175009a086412e84e0809b09dc0de82aa800f000c00f8013000a001c16c83b9084612a4026845d011a04444c8806f0eda0fdc36a8c51081e09f2046c003003e004c002800709520134095845d18120b6421285790772108c0de883b011a09ec2eb816712e2210c0868175089a121426e400789520134095845d18120b642128579077212ec00386990772108c254808d0bae25c44218175089a0ca4272408d843201842d08129021a064c226848a800f09dc0de831d025a0aac2e98c50800b000c00f80130256117425583c5000a013404682cb000e1c5c1b486bb003e004c22e802d00c2175c10984ab0b8a25c41608221089a00aa003c00309560134165845d000d0236001801f002611741e2812b09560134016806104262614002806309760d8c1b4857908f20c6c34c83c306963224136404d8a0a04cc0be84ec805700042724007878a04ac016806104262f3c34c85d518a1001622e83c5095604ac167830d072600140ab82310772001c4b84009809a126424e8b52800700ac135846d005603e4004845d00062d6c5b78a57093a05ea016c15704c1000e01580f90012000c0168b1900e7030c034c2cf061211741e283350a8a09d435d8284805b000c015839302ae11741e280f9001204ac16c8061043a038c0f3402b800601a4256802b005a11641b681330e3a06dc4b6862502da0ccc16b402d88da) (ReplayFast.packedGroup 6 0x1c5c48a05146a148c579401b80062ce4003800300362b645838a0716161cd4581401b8006283c0018ae5166e000c00385290c8a17dc1508b3c800f001c22b845b00be006c00a89ca8037006c01e8003012a00b427d802b16c900b601e8003012a2c5c015c123016d008622b8b16800f017c27a8007004230741e28063092613b40ab867503de08a2010c05f0882008403181c10059008602f844100c607042d480e2800f00840038b0c8043001c02f85a900a9001e02f8441000e307401081c1005600b656e80b9147d00ae015802109da046400384930382307402f8441005a035405c824702d6027c266402d8062124a015c9010043001c02f8003007a0254010802d00562c5a016c0210006017c04a8007007a13ec5b2802b816e0464087810d0372058405582450151008602f8007183a01bc01e84f5088204ac23184a30b9e02ac0fd804d0042012427284f10642018412b85570abe120c1b8810d01ea0ad2003c05f0afe000c0158007005a142c249814b01322c4458b8a09057a110417e85dd17520f5434780a10db22c6402d833c81330c6429d8098805b001c01684ab0056017c001803d012a2c4458b82bd141225243468b9116fa1b5c23280ec800f00ac02f800309fe001c24984ed0382052c08c80a701de02f450c80b7143d02f617e80bd0ca6068c08a40ef96b202dc5af40a78b520c62003c4fb088202542938b5d16ca0bf415e88a1000d00b6015805f09ea00b424984ed038204640c780ef014e03c40b38c2505020e6c5ea853681e302dc58b40ef805a13b408c8493029600ac02f84f5088213fc05380d5094603bc5af8b67143e0af41fb8c250eea2ea2077c44106ae198c0d2813e81ab2bdc05b81aa814f00b4249802b0063017c220800306322b9407b8246805b00ac02f8003007a01bc04a802d16222c5c05b8119021e04340dc814b0152071407b86e0805b110401880068057017c09580d5078a00b40e0802b033100b601e802d014e018206ac90101a9038e0d580b90999035602f803d08c604ac02f84f50b9e02ac0268021009213c4145816717fa04342418556812b14945824005800a2bb202fc05f00062c1406a80e308ae2c5c07787ab012a2c3451f8a0908be1a3430282c5139503be02f80e308ae2c5c58c844501aa12a456e851f06f62f445c886d7161a03b61eb89ca81c7017c0718b0c81cb0fcc21940e38006017c0718c1d078a16a40778b1d02ae08a40958b1708be272c197868c81c7017c51f8add03ea219206ac05f00062c14069cb11161a28fc1928643163102560ae8c5d09561e5435883050002109404a8285037203941c8810b133e0212067c0bd05a102e60878377022102be5798865149d022617d82fd06bd017e04480b91686017c05780cf01e22842067cb4900062cb45a582fd020d02e602f80af000612ac00a8a3b017212ac0804089819e017c0448a63015e034c07140cf811213b408c805f14c614140578003020602e41aa8b2f16b202dc21081cb16bd022602f80f10112033c069c0d303ae035409189e081ab0af405b81d714362db44a486f11105034e0578b63015e06ca067c05f01e203b404480d5015e017c069812313b2030c06788a881a70af425580b701a604060678179021605140dc8000819f055c0ad82290372024408787ab019d03b604480d5015e017c07680f1802a3072076c119057a000c05c80b701a502e61178135017207ba069cb5f01a62d7206ac0af0112017c255800316b2277c1f8865901aa03b4358815d0f2a0bb417f810a81db02e406140d5823208bc44181150226214409a8b67038a05ac1408091072a0352071c003166a038c09189d481c7000c59b84990c6e2df44418357167502260578003166a27541618089076102e610b80b8814f141c25582130ba2029a06ac62d019d034e44188cd10f102de28380ec8153141c23282dc80bf02bc02f850508b6124c27681c1031e02dc05480d3180e08dc07140a980be124c276818f0382116c28280af01aa08dc05480e3860a059c140852c8153017c22d80b7015103562768119092603dc5da40b780be13b40e0849308b614140578003016e035424d835d046e01741828a8d07ee02e206ac00300be14140e080af016e038c276811908b6035457b835d15fa2be444186590d2608dc41483051409035628280d501db0af423285cf01da07142a7855706e2158448f87c081db045414d865306e21b3426b40d5980e035205bc4ed0232124c0a581c101da03c415180b70d46110c0e58a5f057a31ac4f240f782d6027a078c6a30c6e110c0e5835715ee0af463589c881db13b408c84930296000c03982a3016e11f452540b789da046405b409f80920b8c422405f80be02bc044809f169a2d3c5a481e113ad017e057808900be03b424d8b6d16d62d8c29e89e081db2bf457b8afb0a7a271a071cae509362cda02fc0af011203c431b8b7d00be038c07b8c1f00ba29540768a2481ef005407b40e38c6e2bf412f8af680bf02240788003170e1aa402f801501c5017e02f8af281e3000c31b8ae516fa2cec60f8a4881db03b446540d595ea126458040a7814e168a05bc3570c6d02be057812b08ae0f140168228815f02bc28d845701e202a2002c00515e502be2308457016e2dec0578a4d15da2d3c1208b4a816f02bc5268aed1686)))) (q (q (ReplayFast.packedGroup 6 0x2b3a016c42907d500462328461089600440028b2d153e2cd459d8b39003e2cf40358ae501d6001454f8b35024221e40b486e680231184002846500222d345b88b6515520af400f812104a62dcc0358afb00ce2d7424e82d10c6e1b34218401188c2001402f84650022018c0168aab136e14f454e402d8896007c090802d00ce01b45ba806b15f901b615e8879018e1b92016cb5f005a072c588406b869e016a033c2bd08961f42031c00508ca2a845a7812100d6019c2374011800a00440cb806315422d3c5a8838b17822ecc033c1ad1619018e15e80050022019c349829f000a0044031806785b61b94221849d1742279c1c78b7480c70af434e8693188e07e4168863717461b344d48005065e144c555405f800a11942308aa516ce2d2400f84f716d2277c02f8b59071612745e0804d0885017e2308b49000a2a944ef801f16d2112c1f8820116c5016e24f804480ab140456a402f9152052c06e89be803b0c1c017801c808b2c34022805b003e015402d801f03c61eda02ac443170e0b445c58ba300be01344d2805502720ecc4e881411365017e1688ba3141205343eb88031349016e0028a9c80ab03245c38b8b088612440b787d717b6052c0fd8027186e00fc1fc404d823e0afc258808280972cec27e8b3c808b000c582403b857e04da019c8f10fba0efc10b813b0c5900b65af8b5d16b21ccc4ec4021984e0f02003c4a70149000602a8000800b00840018005002a2c12002c0050b2e000c0108007111500ae15c802c800f000c0108007067e2c145248a0f165a001c0018021167a001459b849713aa0f140158443174a03cc59784ad0066052c219402b800e000c0108b3d166e125c276802b023211f459d4033800a12b4003800300422cf459b849700822ce43228443011e182430c8bd10d3a0bdc15882f1166a0c84095804d007500b61708b3280430014016815d0042001c02280050b2e00b6003802d0042001c019804b00ba2c7c24b8b1880972a4c24b8a8c80670084002803301a6110c02e8ba5144a27ec5468a8301e62a22019c4ad088600cc5868315139500ce267805d07e22a0a010c00500b60014003802d0042115c22d8449088e111400180550066000413c81b90122012c0628435084a03642ed87c680670014003802d0042015422b845b0892111c2228003000209e414481b90122012c0368067018a0d541f2843518520c7c1c682f302d602b41d181c5022e1964349829f00d60f32016c625005611b2010c005078a001c001805f00421b440048545025606e40488033021e01b408c8355053e09fc34683250c0a2df407389d88043017c010810f02320014003802d033204ac048806d06aa22dc0358b5913be2d243c68b6280bf00141e28007000612b4219854503720244087806d00ce07ac1f2805f018a0c9c01582f5015a0eec5cf405f87ca12b421a83a30ec202b41794045888e115c022405b82ba10ec03d8c3b032a0ffc0868447028901360b5804c808b006c022405582b6082c636400180020132029c2491626125c58a404d829214c40a2404b839e0244036822d018900ce22882bd093a131a016c211176a1a8c0b581c501be02ec059803304cd00860de81b90a8a0016003800508da07042208a5108b602e43db4005800600145728003160a001c59e8379149100160028add139628fc0038b1f093e05bc43287d9004100160168007000a2d441bc8a4c800b00b40028007009626a452e849f088612941f8404b800e0f7c0b78052805b271c5768005000e13ca015c1c109da124c22d8503024a012a00dc283050206f40b187f0800b0014003801b09262e240a5800300562c445828b1f16320bec0d3402b800a001c00d849300562e2422d80310296070402e86450bee04fc0fd802d0e6d012e15d810303ee0832016c6cb009230dc1b585328057001c5c4801b09da0464249814b00560a8c51f801b000e2e24249814b0056107c025402b800e2e24015801b0926052c0e08003140a00b4572404b800e2e24015801b0926052c0e08003167a00b4510402b8036124c0a5800715e62e24588841f16c1006e003801b0056115c5c480550006110c026869300b600540258b1880b72cf45b78b690c36279a02ac0151621013602681bd0212017a026c6cb04e20e741b783d907c201240b1843a8057018c015805b00aa006c0188007163219a4026804a80c7001402d80550036080c24f8031000e017432281270bee04fc0a58a2500bf012421d83a70c41016e0028055093e02ba02ac005000e2d84003812714b900160018004809b0e9c024c0c904b61bea018c1bd02c60442015c02b00e6000c003828d00062194524402b80062cba00dc00701f2000c0158445088e2e24018801b00920224026835f10de28842d38b87114a2e2c36c83210982139c26f816b03162822026c457000e01345c3844317022e2c36c8693027a25245b182bd169501365b78b6906462972024ca13000e2d845ae8b5b02a21482018c45715ca2bcc57c8af703ae2bb2016c2fd019d00ae015801b000e093c32282d10bee1ba456e8b11163e282417e8b81027a2c62015c02b142200ac5768007171200b45c282a1059a295a016c86514b900ae015801b000e2e24432802d13e6110c34988650e162522016c00717122e1c5c58b6114260a845ad402b8036) (q (ReplayFast.packedGroup 6 0xf6c213830b07810086064801b00520004012802702c601241ed816100420c5c1dd855d00ea024c05f8271186e0914042401b804600f4012800100360f6c1a68021062d008e01e8001004a008c2498021009606f402482eb04860d341ff82d517ce043422284de807b0094000843b015a058c0248059085e109c39d83c0804b032401284350bda0bdc2168021000a024c01f8c790f460334028835500f62f9c0868c010b8a0efc3b9803d002a027c55d4025804a032401f8051087602ec10f83e107b602bc3d1403f812206e41384025819200fa010c0c90042032c012803f877a025a012c0c9004a1aec10f803981261e8a012c31300520d4425d4021818211740188001008a086c13d80c900920084213805903f60e9c0028ac706862ad2000c0c90002018c0348369004a30dc05a82170782109c058806300d20db40128c37042e11b406480b5074e07ec1aa80030002004c5638ad100720bdc03686a50d561b4c38d803f035a147456785a715a900fe55f812f158100e60648025016a0004031806906d230dc10b83c1084e17b2012c06300d2000c06480d100e2038451782710d7606a402b8313029605740148013007e0094316816b00723184309402580c601a41b6807104e2038435d805702ba300c0f9807d00fe0c4c064802902b2011c2fd82a90892111c1a98001004a011444f814309b902c65f08be7080101a63d180710f461b2c0f88c370416084403440638162009400080c90f4609c4031815902be01840dd879d0f2e0dba031c7a3000210ec05d806281630094048804f041601a61768060809f01c461b4025842203a2000c0c9095a009400086fb016a143c5f68bdd04160c3c1888411043e31e423680b703520bb43a280bf029602ca000c025095a0004058892d02921e944c7814b02be098c0308013017a09c40d481bb08da01a2000c3bb076a12b4064823f009e03042ae8c7900ea024c05b808503d200040e140bf80e2037c17f8270817b02440388c37046a02f40ac84d2817b08d447e821a817701ec1a6843a81730d0c16a834709c102de365836704e102ce0348012815f01c405a40ad819200a40c8843a808b1bec61b840707820f64020c0710f45006e020804908ae006a004c009008902ae0048860815300241fd40a780120e02052c009078d028e00488b6806b002401a40a1801217a200bc009002d00de0048036813f002436f409d8012191a04cc0090c89022600482d0810f00245c3406f80121312036c00905c901ae004840a80a7115c0518052800f114c00340698012138a033c3d3158d018e1f0831680bf0024221405b801218da029c4ed03820db4156819f0265012e3658271073a0dbc211842f076a01c4288401d8012054c00e404180620122015c005003e004a00cc06d156500260208019001200ac01983ea8083017c00cc00500120064020808916a1010603480090056125404a835b07e2001400480190096125c0018b3680570024015800500320f7a015c06f0056019c559402b80a600ac02080030a51014e00483df00d201dc214806280832ae424b8ab68057002403b8ab4801301ac004800500b50026004802b0082127424c8ad680832b2c24b8ac8805701a45c48495000a000c5d0802b023e0afc332805308d20d6c34e86070d260d84005800d0e7e010404383550f460b9a029c05d00a501a6034818313cd01a603489bf00ef001400c406980ee0014034407780d6016e00f805b154501ae5678499158d01a64de84991381019e5fb806c80c72abc537405b800a0f9c00f80fc8097000c59e402f86520eec5dc401180962b140088445005e2a5c02d8ab500ce018c5678069145e02fc563406780961194198406380962af423080c280b7012c0178a97157a0fac02584650f020044562844500b62b1c26c8a2e80b7012c2328781002211342258723051e280c56782f70936054404d829103f6080c2d287f315a900be02584650022016c0178ab5088a2b145638a2f09420cc4430402f8096016c563846515a62b140088445005e2b5427e849d10c228ba017c04b157a016c5638461159a2b145178325005e030a02dc04b002213245018461159a2b145178acf02a626fc3d6809c8097000c008c01100c6016c2328005153e007c0258b3d00d62b942258077166d016e008846116690046031846508c2026400f801116d212bc5b3805b15ee019c5ac849d162e072c23d89de80b7127c02d86450396080c2fb866d01f619aa033c46100222d240318099089613a44ef401180c6026400f84650c4a119400880630132007c225806716a201ac06b8aec8113125c5a540678242113422282bd08ee007c044806707bd022615e8121003e112c5c4846b02d20d5434f86950dce0b7c23a808916be1504324409980c60256002801281132ecc09081a908ea1584137406d800a2a6400f8af080c71194230844b15862b145698acd057a01b455a8063158e031c0448ad50cb6125c5674089889a19d41f5406388c22b342328ac5157a1e04031406d88c22b142328ac300da2b1c2508acd157a1e044658073864a28ba036cac508c21194036806f89362b3a036c44b159a0cc40c2405f959e125c56a401180222b0c568805f158e11845668ac508ca2b4c27b806383ae2b3a02fc01115862b444df8ac5089600b456a83f10402) (ReplayFast.packedGroup 5 0xacc0068115010603fc286837d07ea07642a1819b044e0dd433d81b4808b0afc00b80270a2e1a8408f80a30e7e09fc34683f50c0a2df40068617022a0e0c0ec824d0a86066c01dc375039a180435e4027812a005a010c0211536001455a402180962b94007801f14a2271c04c8bc100be003c026801a801f005c55a803b157a0084007805080432b1c55e8a0300ba29c402288f105ee009c4df8a2f00aa008201dcabd008e00ec08d8a02808f2af416d80f9008e036c007802e808f280c5678021808e147a00dcac500362a840108009003e014c508808116a101560d2835880a72c34000830080432bb45868021007a275a028c02f07d1013e35d82750e2d012e0018ab4809319cc0da4047978217dc3ac819d014d01160408ad4806701740194037806e005a020c003002d00f600c8016806700042344017807a2b140198ac7002e28bc19280a4802f2b0c1f58ac5137e0afc0198ac7005e01cc00b403d95a200f456187df158a00cc5638a2f07a202aa01ec03d15a21f7c5628033158e01cc050403f815628ba019c033007b280c01dc00107d500ce567803305ee0c1c5f8850f1586100c1e882a480672af44df8a2f00662a5c56781530efa0fac306820500aa021a019c3eb145e00cc55e84ad00aa00ec01e801501ca26fa01ec60d010d00ee56782f7060e0b3c561403980a60602017c001140500a601782d8804f01dc56740258792272a011c005158d0086550801b800a2b1200cc11f0069000600d801900f6009c05d8001004230dc20d80588037006c0108019017610ec03d800100460f6c10f8407186e106413d80588037006400d84b5004a1e8c1b28079187500960278021003212d4000841904f630ea011c02100021bec11980488043006405d843b00420f6c1de821f00461aec01c4023803210ec01083bf01760f6c18b4021819202d401380210082006405d80e10d75008606480b500821bec10780c9016a006405d843b00360f8401081c306ca087c18b84110fb9008600c82891875006600d800104aa00640108239004d008600d80010046006c01480190002061c06481c300c231e4056819301c2157400080250656087c1ed80210091009621783410042000401240298032009e0388270804b0f0402440198002061c0648c37016a07ec11a821b074e0efc2cc83b7077a00ac5638019096a087c05c8ab4803330dc11a800100360064011c28902c9006600d8c37046a000410d802b145e032405a83bf158e0ef41db857f074e07ec0e1806118f202b40c8821f06860c4c55b8019137200ec55840218946004426f401b80020324012801b004e00a40b180490042))) (q (q (ReplayFast.packedGroup 4 0x1aa422e8005157a080c56a8a2f013a008c3ee8029137e0c840548acc801b000c0068a6100122a5a006c0050661001e00980051586004c003800d000a019c00d8005158e00443de89be80230014039400d800a2b544df802d0035001e0098003000a001c0438b8b157a080c005802f0fea2b3a005c00507d5001e00285011579000e010800b000e2c14001803d13a9000e01080170006001c0108017000a2a7a005c0410041001e010800b1396009c0068011002a0224374805f0c1e006c01b89a3000e007452b4015802e007c295801b000e1eda008c00d1396005c00282db0065003600b89cb004e007c012800d13b2005c01380890dd2017c2538011003600dc06382b713be268c01a80150232123427389e102a60c1c037400d939600042674007864a005c00f80a105fa010c27a846d000e1f52005c0210036005c0028013008a0afc00b811f00161eec03587bd0d2e1a7c1e7860317462f44006808301fe04541c481d90a1a089c0cd80488017005c022800b057e011c14e83cf00b61924041850d023e077c00686070c06196434b8617022a0acc12681d50a86066c1be83f50075002e15f8017008a011c14e811f172218145be82b309aa0034005811506fa0fd447c83390c4e022a023c11f057e1a3434a8693172218145be8bc100be) (ReplayFast.packedGroup 2 0x14005800d00222b442d484a515aa005414782f7011e05445014015802600145674011802600e4003400d8026001c187828f089e11746218bbf07320234264800b000200c417785ed05ae013c0328c2f0252121c095806103a20772005c01b001a001c0098003000a002c0178acf06f6026c5c88003010e)) (q (ReplayFast.packedGroup 1 0x26d404c85f70002076c4d1400b8056001a004c0070012000a003c00f000b004c00280070036002c011845d00722b443ef803e8017000c003801308ba) (ReplayFast.packedGroup 0 0x280070012006400580090006001401289e700ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24132 : (runProg 6 (evenMask 217) (s24132,get4 s24132 0) p24132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h89 h105 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s24132 := ⟨⟨⟨⟨⟨⟨Z158,Z5404,Z158,Z158⟩,⟨Z1483,(R Z6961 u83 83),Z1483,Z1483⟩,(R u112 Z2428 112),Z3339⟩,⟨⟨(R u75 Z557 75),Z5778,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1648 96),(R Z7448 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2671,Z3616⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6152 u71 71) u118 118),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1933,(R Z7673 u118 118),Z1933,Z1933⟩,(R u49 Z2911 49),Z3849⟩,⟨⟨(R u32 Z1218 32),(R (R Z6642 u41 41) u105 105),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2248 48),Z3108,Z5020⟩⟩,⟨⟨⟨Z287,Z5439,Z287,Z287⟩,⟨(R Z1518 u89 89),(R (R Z7021 u41 41) u105 105),(R Z1518 u89 89),(R Z1518 u89 89)⟩,(R u48 Z2471 48),Z3395⟩,⟨⟨(R u9 Z625 9),Z5869,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z7532 u41 41) u99 99) u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u49 Z2700 49),Z3656⟩,⟨⟨Z993,Z6396,Z993,Z993⟩,⟨Z1977,(R (R Z7718 u89 89) u118 118),Z1977,Z1977⟩,Z2978,Z3876⟩,⟨⟨(R u9 Z1266 9),(R Z6721 u68 68),(R u9 Z1266 9),(R u9 Z1266 9)⟩,(R u112 Z2286 112),Z3156,Z5107⟩⟩,⟨⟨⟨Z354,Z5505,Z354,Z354⟩,⟨(R u96 Z1560 96),(R (R Z7122 u71 71) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u49 Z2499 49),Z3464⟩,⟨⟨(R Z692 u10 10),(R (R Z5996 u68 68) u99 99),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1824,(R (R Z7587 u83 83) u89 89),Z1824,Z1824⟩,(R Z2755 u50 50),Z3735⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6496 u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u112 Z2058 112),(R Z7762 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3009,Z4773⟩,⟨⟨(R u74 Z1353 74),(R (R (R Z6813 u68 68) u83 83) u118 118),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R Z2342 u105 105),(R Z3205 u118 118),Z5189⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5704,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1605 96),(R (R Z7164 u71 71) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u119 (R u113 Z2602 113) 119),Z3517⟩,⟨⟨(R u75 Z763 75),(R (R Z6076 u41 41) u105 105),(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7642 u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u119 Z2837 119),Z3793⟩,⟨⟨Z1133,(R (R (R Z6573 u41 41) u99 99) u105 105),Z1133,Z1133⟩,⟨Z2176,(R (R Z7802 u41 41) u105 105),Z2176,Z2176⟩,Z3052,Z4875⟩,⟨⟨(R u32 Z1426 32),(R (R (R (R Z6864 u41 41) u68 68) u105 105) u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2385 112),(R u48 (R u32 Z3280 32) 48),Z5305⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5415,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1489,(R (R (R Z6985 u41 41) u89 89) u105 105),Z1489,Z1489⟩,(R u112 Z2432 112),Z3359⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z5788,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨(R u96 Z1652 96),(R (R Z7461 u41 41) u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2675,Z3620⟩,⟨⟨Z927,(R Z6315 u99 99),Z927,Z927⟩,⟨Z1951,(R Z7695 u89 89),Z1951,Z1951⟩,(R (R Z2942 u89 89) u105 105),Z3859⟩,⟨⟨(R u96 Z1232 96),(R (R Z6647 u41 41) u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2255 48),Z3127,Z5058⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5454,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1531 32),(R (R Z7090 u71 71) u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2475 112),Z3436⟩,⟨⟨Z634,Z5942,Z634,Z634⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7549 u41 41) u105 105),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u113 Z2724 113),Z3665⟩,⟨⟨Z1028,(R Z6418 u83 83),Z1028,Z1028⟩,⟨(R u119 Z2017 119),(R Z7731 u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2988,Z3882⟩,⟨⟨Z1307,(R (R (R (R Z6741 u41 41) u68 68) u71 71) u105 105),Z1307,Z1307⟩,Z2305,Z3164,Z5144⟩⟩,⟨⟨⟨Z360,Z5603,Z360,Z360⟩,⟨(R u32 Z1575 32),(R (R (R Z7130 u41 41) u71 71) u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2508 113),Z3489⟩,⟨⟨(R u74 Z702 74),(R Z6008 u68 68),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1844,(R (R Z7607 u83 83) u118 118),Z1844,Z1844⟩,(R u119 Z2815 119),Z3759⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z6512 u89 89),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u112 Z2067 112),(R (R (R Z7776 u41 41) u99 99) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3026,Z4800⟩,⟨⟨Z1371,(R Z6827 u68 68),Z1371,Z1371⟩,(R u48 Z2349 48),Z3234,Z5230⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5715,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1628 32),Z7401,(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2645,Z3525⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6110 u71 71),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1899,Z7651,Z1899,Z1899⟩,(R Z2864 u55 55),Z3810⟩,⟨⟨(R Z1147 u118 118),(R Z6578 u99 99),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u74 Z2180 74),(R (R Z7822 u41 41) u105 105),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3074,Z4910⟩,⟨⟨(R u96 Z1440 96),(R Z6873 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2389 112),(R u112 (R u96 Z3306 96) 112),Z5317⟩⟩⟩,⟨⟨⟨⟨Z261,Z5431,Z261,Z261⟩,⟨Z1506,(R (R (R Z7002 u41 41) u99 99) u105 105),Z1506,Z1506⟩,(R u112 Z2436 112),Z3380⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5816,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1656 96),(R (R Z7472 u41 41) u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2679,Z3637⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R Z6323 u41 41) u105 105),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1959,(R (R (R Z7705 u41 41) u89 89) u105 105),Z1959,Z1959⟩,Z2959,Z3863⟩,⟨⟨(R u96 Z1241 96),(R Z6656 u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2269 112),Z3134,Z5068⟩⟩,⟨⟨⟨Z308,Z5467,Z308,Z308⟩,⟨(R u32 Z1535 32),(R (R Z7107 u71 71) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2479 112),Z3452⟩,⟨⟨Z660,(R (R Z5957 u68 68) u71 71),Z660,Z660⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7568 u83 83),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2737,Z3708⟩,⟨⟨(R (R Z1038 u68 68) u83 83),(R (R Z6432 u83 83) u118 118),(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨(R u48 Z2035 48),(R Z7743 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2994,Z3886⟩,⟨⟨Z1325,(R (R Z6747 u68 68) u71 71),Z1325,Z1325⟩,Z2319,Z3176,Z5156⟩⟩,⟨⟨⟨Z379,Z5661,Z379,Z379⟩,⟨(R u32 Z1579 32),(R (R Z7147 u71 71) u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3496⟩,⟨⟨Z724,(R Z6030 u71 71),Z724,Z724⟩,⟨(R (R Z1866 u68 68) u99 99),(R (R (R Z7615 u41 41) u83 83) u105 105),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,(R u119 Z2822 119),Z3763⟩,⟨⟨Z1105,(R Z6532 u89 89),Z1105,Z1105⟩,⟨(R u112 Z2074 112),(R (R (R Z7781 u41 41) u99 99) u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3035,Z4808⟩,⟨⟨(R u75 Z1405 75),(R (R Z6838 u68 68) u89 89),(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R u48 Z2360 48),Z3250,Z5264⟩⟩,⟨⟨⟨(R u75 (R u67 Z543 67) 75),Z5744,(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,⟨(R u32 Z1638 32),(R (R (R Z7416 u41 41) u83 83) u105 105),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R (R Z2650 u50 50) u51 51),Z3566⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6136 u71 71) u99 99),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7659 u99 99),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u119 Z2873 119),Z3828⟩,⟨⟨(R u119 Z1178 119),Z6608,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2189,(R (R Z7830 u41 41) u105 105),Z2189,Z2189⟩,Z3080,Z4929⟩,⟨⟨(R u96 Z1451 96),(R (R Z6890 u71 71) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2404 48),Z3320,Z5360⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5435,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1513 u89 89),(R (R Z7016 u41 41) u105 105),(R Z1513 u89 89),(R Z1513 u89 89)⟩,(R u48 Z2459 48),Z3388⟩,⟨⟨(R u9 Z619 9),Z5851,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1723,(R Z7503 u99 99),Z1723,Z1723⟩,(R u49 Z2687 49),Z3644⟩,⟨⟨Z989,(R (R Z6374 u41 41) u105 105),Z989,Z989⟩,⟨(R Z1973 u118 118),(R (R (R (R Z7713 u41 41) u89 89) u105 105) u118 118),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R Z2968 u50 50),Z3869⟩,⟨⟨(R u9 Z1257 9),(R Z6680 u118 118),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u112 Z2279 112),Z3147,Z5089⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5471,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1556 96),(R Z7115 u71 71),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2483 112),Z3458⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z5982 u68 68),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1819,(R Z7577 u83 83),Z1819,Z1819⟩,Z2748,Z3719⟩,⟨⟨Z1042,(R (R Z6465 u41 41) u105 105),Z1042,Z1042⟩,⟨(R u48 Z2045 48),(R (R Z7751 u41 41) u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2998,Z4757⟩,⟨⟨(R u74 Z1347 74),(R (R Z6806 u68 68) u83 83),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2335,Z3190,Z5183⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5679,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1600 96),(R (R (R Z7155 u41 41) u71 71) u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2556 113),Z3505⟩,⟨⟨(R Z747 u11 11),Z6063,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R Z1870 u68 68),(R Z7633 u89 89),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u119 Z2833 119),Z3769⟩,⟨⟨Z1124,Z6546,Z1124,Z1124⟩,⟨Z2153,(R (R Z7797 u41 41) u105 105),Z2153,Z2153⟩,Z3048,Z4818⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z6856 u41 41) u68 68) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2375 112),(R u119 Z3254 119),Z5284⟩⟩,⟨⟨⟨(R u75 (R u67 Z547 67) 75),Z5759,(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,⟨(R u96 Z1644 96),(R (R Z7435 u89 89) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2664,Z3589⟩,⟨⟨Z883,(R (R (R Z6143 u41 41) u71 71) u105 105),Z883,Z883⟩,⟨Z1927,(R (R (R Z7668 u41 41) u105 105) u118 118),Z1927,Z1927⟩,(R u49 Z2898 49),Z3832⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z6634 u41 41) u105 105) u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R (R Z2236 u99 99) u105 105),Z3101,Z4971⟩,⟨⟨(R u96 Z1458 96),Z6934,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2408 48),Z3331,Z5376⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5405,Z159,Z159⟩,⟨Z1484,(R (R (R Z6964 u41 41) u83 83) u105 105),Z1484,Z1484⟩,(R u112 Z2429 112),Z3351⟩,⟨⟨(R u75 (R u67 Z558 67) 75),Z5784,(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,⟨(R u96 Z1649 96),(R (R (R Z7454 u41 41) u99 99) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2672,Z3617⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6160 u71 71),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1934,(R Z7689 u89 89),Z1934,Z1934⟩,(R u113 Z2921 113),Z3852⟩,⟨⟨(R u32 Z1219 32),(R (R Z6643 u41 41) u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2249 48),Z3109,Z5028⟩⟩,⟨⟨⟨Z289,Z5440,Z289,Z289⟩,⟨Z1519,(R (R Z7069 u71 71) u83 83),Z1519,Z1519⟩,(R u112 Z2472 112),Z3397⟩,⟨⟨Z628,Z5870,Z628,Z628⟩,⟨Z1749,(R (R Z7539 u41 41) u105 105),Z1749,Z1749⟩,(R u119 (R u113 Z2718 113) 119),Z3660⟩,⟨⟨Z999,(R Z6402 u83 83),Z999,Z999⟩,⟨Z1978,(R Z7720 u89 89),Z1978,Z1978⟩,Z2984,Z3878⟩,⟨⟨(R u9 Z1270 9),(R (R (R Z6724 u41 41) u68 68) u105 105),(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u112 Z2287 112),Z3157,Z5137⟩⟩,⟨⟨⟨Z356,Z5508,Z356,Z356⟩,⟨(R u96 Z1561 96),(R (R (R Z7123 u71 71) u89 89) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3465⟩,⟨⟨(R Z694 u10 10),(R Z5998 u68 68),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1828,(R (R (R Z7590 u41 41) u83 83) u105 105),Z1828,Z1828⟩,(R Z2756 u50 50),Z3741⟩,⟨⟨Z1070,(R Z6502 u89 89),Z1070,Z1070⟩,⟨(R u112 Z2061 112),(R (R (R Z7769 u41 41) u99 99) u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3015,Z4776⟩,⟨⟨(R Z1355 u89 89),(R (R Z6818 u68 68) u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R Z2343 u105 105),(R Z3208 u118 118),Z5209⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5706,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1606 96),(R (R Z7166 u71 71) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2603 113),Z3519⟩,⟨⟨Z766,Z6080,Z766,Z766⟩,⟨(R (R Z1894 u5 5) u33 33),Z7644,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u119 Z2838 119),Z3794⟩,⟨⟨Z1138,(R (R (R Z6574 u41 41) u99 99) u105 105),Z1138,Z1138⟩,⟨(R u74 Z2177 74),(R (R (R Z7818 u41 41) u105 105) u118 118),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3054,Z4900⟩,⟨⟨(R u32 Z1430 32),(R (R (R Z6866 u41 41) u68 68) u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2386 112),(R u48 (R u32 Z3283 32) 48),Z5306⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5416,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1500,(R (R Z6987 u89 89) u118 118),Z1500,Z1500⟩,(R u112 Z2433 112),Z3372⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5801,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1653 96),(R (R Z7468 u41 41) u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2676,Z3632⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6318,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1954,(R Z7696 u89 89),Z1954,Z1954⟩,Z2946,Z3860⟩,⟨⟨(R u96 Z1235 96),(R (R Z6648 u41 41) u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2259 48),Z3130,Z5059⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5459,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1532 32),(R Z7092 u71 71),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2476 112),Z3437⟩,⟨⟨(R u9 Z637 9),Z5951,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z7550 u41 41) u105 105),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u113 Z2725 113),Z3666⟩,⟨⟨Z1030,(R (R (R Z6422 u41 41) u83 83) u105 105),Z1030,Z1030⟩,⟨(R (R Z2025 u71 71) u99 99),(R Z7732 u89 89),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,Z2989,Z3883⟩,⟨⟨Z1312,(R (R Z6742 u68 68) u71 71),Z1312,Z1312⟩,Z2311,Z3165,Z5145⟩⟩,⟨⟨⟨Z372,Z5624,Z372,Z372⟩,⟨(R u32 Z1576 32),(R Z7135 u71 71),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2511 113),Z3491⟩,⟨⟨Z706,(R (R Z6012 u68 68) u118 118),Z706,Z706⟩,⟨Z1856,(R Z7611 u83 83),Z1856,Z1856⟩,(R u119 Z2816 119),Z3760⟩,⟨⟨Z1095,(R (R Z6516 u89 89) u118 118),Z1095,Z1095⟩,⟨(R u112 Z2070 112),(R (R (R (R Z7777 u41 41) u99 99) u105 105) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3028,Z4802⟩,⟨⟨Z1375,(R (R (R (R Z6832 u41 41) u68 68) u89 89) u105 105),Z1375,Z1375⟩,(R u48 Z2350 48),(R Z3235 u55 55),Z5257⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z5727,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1629 32),(R (R Z7404 u41 41) u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2646,Z3528⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6120 u71 71) u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1905,(R Z7652 u99 99),Z1905,Z1905⟩,(R Z2865 u55 55),Z3813⟩,⟨⟨Z1148,(R Z6580 u99 99),Z1148,Z1148⟩,⟨(R u74 Z2181 74),(R (R (R Z7824 u41 41) u105 105) u118 118),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3075,Z4916⟩,⟨⟨(R u96 Z1444 96),(R Z6881 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2401,(R u112 (R u96 Z3309 96) 112),Z5342⟩⟩⟩,⟨⟨⟨⟨Z262,Z5432,Z262,Z262⟩,⟨Z1507,(R (R Z7009 u41 41) u105 105),Z1507,Z1507⟩,(R u112 Z2437 112),Z3382⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5834,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1657 96),(R (R Z7473 u41 41) u105 105),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2680,Z3639⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6324 u41 41) u105 105),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1963,(R (R Z7707 u89 89) u118 118),Z1963,Z1963⟩,Z2962,Z3864⟩,⟨⟨(R u96 Z1242 96),Z6664,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2273 112),Z3137,Z5071⟩⟩,⟨⟨⟨Z309,Z5468,Z309,Z309⟩,⟨(R u96 Z1546 96),(R Z7110 u71 71),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2480 112),Z3454⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z5974 u68 68),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7569 u83 83) u99 99),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2742,Z3710⟩,⟨⟨(R (R Z1039 u68 68) u83 83),(R Z6440 u83 83),(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨(R u48 Z2039 48),Z7747,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2995,Z4737⟩,⟨⟨Z1329,(R (R Z6782 u68 68) u89 89),Z1329,Z1329⟩,Z2329,Z3181,Z5164⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5668,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u32 Z1580 32),(R Z7151 u71 71),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u113 Z2550 113),Z3498⟩,⟨⟨Z738,Z6042,Z738,Z738⟩,⟨(R (R Z1867 u68 68) u99 99),(R (R (R Z7616 u41 41) u83 83) u105 105),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,(R u119 Z2823 119),Z3764⟩,⟨⟨Z1114,(R Z6534 u99 99),Z1114,Z1114⟩,⟨(R u112 Z2076 112),(R (R Z7790 u99 99) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3044,Z4809⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z6840 u68 68),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u48 Z2361 48),(R u119 Z3251 119),Z5265⟩⟩,⟨⟨⟨(R u75 Z544 75),Z5745,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1640 32),(R (R Z7427 u41 41) u105 105),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R (R Z2651 u50 50) u51 51),Z3569⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6138 u71 71),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7660 u41 41) u105 105),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R Z2892 u118 118),Z3829⟩,⟨⟨(R u119 Z1189 119),(R (R Z6630 u41 41) u105 105),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2206,(R (R Z7831 u41 41) u105 105),Z2206,Z2206⟩,Z3081,Z4932⟩,⟨⟨(R u96 Z1452 96),(R (R (R Z6894 u41 41) u71 71) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2405 48),Z3322,Z5362⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5436,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1514 u89 89),(R (R (R Z7017 u41 41) u105 105) u118 118),(R Z1514 u89 89),(R Z1514 u89 89)⟩,(R u48 Z2461 48),Z3390⟩,⟨⟨Z621,Z5857,Z621,Z621⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7505 u41 41) u105 105),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u49 Z2688 49),Z3645⟩,⟨⟨Z990,(R (R Z6375 u41 41) u105 105),Z990,Z990⟩,⟨(R Z1974 u118 118),(R (R (R Z7715 u41 41) u89 89) u105 105),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z2970 u50 50),Z3870⟩,⟨⟨Z1258,(R Z6684 u118 118),Z1258,Z1258⟩,(R u112 Z2280 112),Z3152,Z5092⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5480,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1557 96),(R Z7117 u71 71),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2484 112),Z3460⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z5990 u68 68),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1820,(R (R Z7578 u83 83) u89 89),Z1820,Z1820⟩,Z2749,Z3722⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R Z6466 u41 41) u105 105),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u48 Z2047 48),(R (R Z7752 u41 41) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2999,Z4758⟩,⟨⟨(R u74 Z1349 74),(R (R (R Z6807 u68 68) u83 83) u89 89),(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2336,Z3191,Z5184⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5692,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1601 96),(R (R (R Z7156 u41 41) u71 71) u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2557 113),Z3506⟩,⟨⟨Z748,(R Z6066 u99 99),Z748,Z748⟩,⟨Z1871,(R Z7635 u89 89),Z1871,Z1871⟩,(R u119 Z2834 119),Z3771⟩,⟨⟨Z1126,Z6548,Z1126,Z1126⟩,⟨(R (R Z2158 u10 10) u41 41),(R (R (R Z7798 u41 41) u105 105) u118 118),(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,Z3049,Z4839⟩,⟨⟨(R u32 Z1420 32),(R Z6857 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2376 112),Z3260,Z5287⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5760,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1645 96),(R (R (R Z7437 u41 41) u89 89) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2665,Z3613⟩,⟨⟨Z894,(R Z6148 u71 71),Z894,Z894⟩,⟨Z1930,(R (R Z7670 u41 41) u105 105),Z1930,Z1930⟩,(R u49 Z2902 49),Z3842⟩,⟨⟨(R u32 Z1210 32),(R (R (R Z6635 u41 41) u105 105) u118 118),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2242,Z3103,Z4992⟩,⟨⟨Z1466,(R (R Z6939 u41 41) u105 105),Z1466,Z1466⟩,(R u48 Z2409 48),Z3333,Z5379⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5413,Z160,Z160⟩,⟨Z1485,(R (R Z6975 u41 41) u105 105),Z1485,Z1485⟩,(R u112 Z2430 112),Z3352⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5785,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1650 96),(R Z7455 u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2673,Z3618⟩,⟨⟨Z920,(R Z6298 u83 83),Z920,Z920⟩,⟨Z1941,(R (R (R Z7690 u41 41) u89 89) u105 105),Z1941,Z1941⟩,(R u113 Z2924 113),Z3854⟩,⟨⟨(R u32 Z1221 32),(R (R Z6644 u41 41) u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2253 48),Z3115,Z5053⟩⟩,⟨⟨⟨Z293,Z5442,Z293,Z293⟩,⟨(R u32 Z1522 32),(R (R (R Z7075 u41 41) u71 71) u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2473 112),Z3433⟩,⟨⟨(R u9 Z630 9),Z5871,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1755,(R (R Z7546 u41 41) u105 105),Z1755,Z1755⟩,(R u119 (R u113 Z2719 113) 119),Z3661⟩,⟨⟨Z1005,(R Z6404 u83 83),Z1005,Z1005⟩,⟨Z1990,(R (R Z7726 u89 89) u118 118),Z1990,Z1990⟩,Z2985,Z3880⟩,⟨⟨(R u9 Z1273 9),(R (R (R Z6737 u68 68) u71 71) u89 89),(R u9 Z1273 9),(R u9 Z1273 9)⟩,Z2292,Z3158,Z5140⟩⟩,⟨⟨⟨Z357,Z5537,Z357,Z357⟩,⟨(R u32 Z1573 32),(R (R Z7125 u71 71) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2506 113),Z3467⟩,⟨⟨Z695,(R (R (R Z6002 u41 41) u68 68) u105 105),Z695,Z695⟩,⟨Z1834,(R (R (R (R Z7598 u41 41) u83 83) u99 99) u105 105),Z1834,Z1834⟩,(R Z2757 u50 50),Z3756⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R (R Z6506 u41 41) u89 89) u105 105),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u112 Z2064 112),(R (R Z7771 u99 99) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3018,Z4779⟩,⟨⟨Z1360,(R Z6821 u68 68),Z1360,Z1360⟩,(R Z2344 u105 105),(R Z3210 u118 118),Z5211⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5707,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1607 96),(R Z7171 u71 71),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u119 (R u113 Z2612 113) 119),Z3521⟩,⟨⟨(R Z774 u71 71),(R Z6084 u118 118),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7645 u41 41) u105 105),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u119 Z2839 119),Z3799⟩,⟨⟨(R Z1143 u118 118),(R (R (R Z6575 u41 41) u99 99) u105 105),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u74 Z2178 74),(R (R Z7820 u41 41) u105 105),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3066,Z4902⟩,⟨⟨(R u32 Z1431 32),(R (R (R Z6867 u41 41) u68 68) u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2387 112),(R u48 (R u32 Z3284 32) 48),Z5309⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5417,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1501,(R Z6991 u89 89),Z1501,Z1501⟩,(R u112 Z2434 112),Z3375⟩,⟨⟨(R Z590 u11 11),Z5813,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1654 96),(R (R (R Z7469 u41 41) u105 105) u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2677,Z3633⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z6321 u41 41) u105 105),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1955,(R (R (R (R Z7698 u41 41) u89 89) u99 99) u105 105),Z1955,Z1955⟩,Z2956,Z3861⟩,⟨⟨(R u96 Z1236 96),(R (R Z6650 u41 41) u105 105),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2260 48),Z3132,Z5062⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5460,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1533 32),(R (R (R Z7096 u71 71) u83 83) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2477 112),Z3439⟩,⟨⟨Z648,(R Z5954 u68 68),Z648,Z648⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7551 u41 41) u105 105),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u113 Z2726 113),Z3668⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R (R (R Z6424 u41 41) u83 83) u105 105),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨Z2030,(R (R (R Z7734 u41 41) u99 99) u105 105),Z2030,Z2030⟩,Z2992,Z3884⟩,⟨⟨Z1316,(R (R (R Z6743 u68 68) u71 71) u118 118),Z1316,Z1316⟩,Z2315,Z3166,Z5146⟩⟩,⟨⟨⟨Z377,Z5649,Z377,Z377⟩,⟨(R u32 Z1577 32),(R (R (R (R Z7138 u41 41) u71 71) u99 99) u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u113 Z2512 113),Z3493⟩,⟨⟨(R u74 Z714 74),(R Z6020 u68 68),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1858,(R (R (R Z7612 u41 41) u83 83) u105 105),Z1858,Z1858⟩,(R u119 Z2818 119),Z3761⟩,⟨⟨Z1101,(R Z6524 u89 89),Z1101,Z1101⟩,⟨(R u112 Z2071 112),(R (R (R Z7779 u41 41) u99 99) u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3031,Z4803⟩,⟨⟨(R Z1383 u11 11),(R (R (R Z6834 u68 68) u89 89) u118 118),(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R u48 Z2352 48),(R Z3236 u55 55),Z5260⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5733,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1631 32),(R Z7406 u118 118),(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z2647,Z3561⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6122 u71 71),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1918 u97 97),(R (R (R Z7653 u41 41) u99 99) u105 105),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2866,Z3823⟩,⟨⟨Z1159,(R Z6592 u99 99),Z1159,Z1159⟩,⟨(R u74 Z2182 74),(R (R (R Z7825 u41 41) u105 105) u118 118),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3077,Z4923⟩,⟨⟨(R u96 Z1446 96),(R Z6883 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2402 48),(R u112 (R u96 Z3310 96) 112),Z5353⟩⟩⟩,⟨⟨⟨⟨Z263,Z5433,Z263,Z263⟩,⟨Z1508,(R Z7011 u118 118),Z1508,Z1508⟩,(R u48 Z2456 48),Z3384⟩,⟨⟨(R u74 Z607 74),Z5837,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1658 96),(R Z7482 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2681,Z3641⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6340,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1968,(R Z7711 u89 89),Z1968,Z1968⟩,Z2965,Z3866⟩,⟨⟨(R u96 Z1244 96),Z6668,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2274 112),Z3139,Z5072⟩⟩,⟨⟨⟨Z310,Z5469,Z310,Z310⟩,⟨(R u96 Z1547 96),(R (R (R Z7111 u41 41) u71 71) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2481 112),Z3455⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z5978 u68 68) u83 83),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z7571 u41 41) u83 83) u105 105),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2743,Z3713⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R Z6458 u99 99),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R u48 Z2041 48),(R (R Z7748 u41 41) u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2996,Z4743⟩,⟨⟨(R Z1330 u10 10),(R (R (R Z6786 u41 41) u68 68) u105 105),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2330,Z3182,Z5167⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z5669,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u32 Z1582 32),(R (R (R Z7152 u41 41) u71 71) u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2551 113),Z3500⟩,⟨⟨Z739,(R Z6050 u83 83),Z739,Z739⟩,⟨(R (R Z1868 u68 68) u99 99),(R (R (R Z7617 u41 41) u83 83) u105 105),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,(R u119 Z2827 119),Z3765⟩,⟨⟨Z1119,(R Z6536 u99 99),Z1119,Z1119⟩,⟨Z2136,(R Z7794 u99 99),Z2136,Z2136⟩,Z3046,Z4810⟩,⟨⟨(R u32 Z1414 32),(R (R (R Z6841 u41 41) u68 68) u105 105),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2363 48),(R u119 Z3252 119),Z5266⟩⟩,⟨⟨⟨(R u75 Z545 75),Z5746,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1642 32),(R Z7429 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2652 u50 50) u51 51),Z3572⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z6141 u41 41) u71 71) u105 105),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1923 u69 69) u97 97),Z7661,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2893,Z3830⟩,⟨⟨(R (R Z1195 u71 71) u83 83),(R (R Z6632 u41 41) u105 105),(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨(R (R Z2212 u11 11) u41 41),(R (R Z7832 u41 41) u105 105),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,Z3086,Z4951⟩,⟨⟨(R u96 Z1456 96),(R (R Z6896 u71 71) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2406 48),Z3326,Z5368⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5437,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1515 u89 89),(R (R Z7019 u41 41) u105 105),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u48 Z2462 48),Z3393⟩,⟨⟨Z622,Z5859,Z622,Z622⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z7515 u41 41) u89 89) u105 105),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u49 Z2698 49),Z3649⟩,⟨⟨Z991,(R (R Z6376 u41 41) u105 105),Z991,Z991⟩,⟨(R Z1975 u118 118),(R (R (R Z7716 u41 41) u89 89) u105 105),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R Z2971 u50 50),Z3874⟩,⟨⟨(R u9 Z1260 9),Z6704,(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R u112 Z2281 112),Z3153,Z5103⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5499,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1558 96),(R (R Z7120 u71 71) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2485 112),Z3462⟩,⟨⟨Z671,(R Z5992 u68 68),Z671,Z671⟩,⟨Z1821,(R (R (R (R Z7581 u41 41) u83 83) u89 89) u105 105),Z1821,Z1821⟩,Z2750,Z3724⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z6468 u41 41) u105 105),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u48 Z2048 48),(R (R Z7753 u41 41) u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3005,Z4760⟩,⟨⟨(R u74 Z1350 74),(R (R Z6810 u68 68) u83 83),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2337,Z3194,Z5185⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z5700,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1602 96),(R (R (R Z7157 u41 41) u71 71) u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2558 113),Z3510⟩,⟨⟨(R Z749 u11 11),(R Z6068 u99 99),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1873,(R (R (R Z7636 u41 41) u89 89) u105 105),Z1873,Z1873⟩,(R u119 Z2835 119),Z3773⟩,⟨⟨Z1127,(R Z6552 u118 118),Z1127,Z1127⟩,⟨(R (R Z2159 u10 10) u41 41),(R (R Z7800 u41 41) u105 105),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3050,Z4848⟩,⟨⟨(R u32 Z1424 32),(R Z6861 u68 68),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2377 112),Z3264,Z5303⟩⟩,⟨⟨⟨(R u75 (R u67 Z555 67) 75),Z5775,(R u75 (R u67 Z555 67) 75),(R u75 (R u67 Z555 67) 75)⟩,⟨(R u96 Z1646 96),(R (R Z7446 u41 41) u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2669,Z3614⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6149 u71 71) u118 118),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1931,(R (R Z7671 u41 41) u105 105),Z1931,Z1931⟩,(R u49 Z2904 49),Z3847⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z6636 u41 41) u105 105) u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2243 48),Z3104,Z5001⟩,⟨⟨Z1476,(R Z6941 u118 118),Z1476,Z1476⟩,(R u48 Z2410 48),Z3335,Z5381⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5414,Z161,Z161⟩,⟨Z1486,(R Z6982 u89 89),Z1486,Z1486⟩,(R u112 Z2431 112),Z3357⟩,⟨⟨Z565,Z5787,Z565,Z565⟩,⟨(R u96 Z1651 96),(R (R Z7456 u99 99) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2674,Z3619⟩,⟨⟨Z922,(R Z6314 u99 99),Z922,Z922⟩,⟨Z1943,(R (R Z7692 u89 89) u118 118),Z1943,Z1943⟩,(R u113 Z2930 113),Z3858⟩,⟨⟨(R u96 Z1229 96),(R (R Z6646 u41 41) u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2254 48),Z3121,Z5055⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5453,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1530 32),(R (R (R Z7088 u41 41) u71 71) u105 105),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2474 112),Z3434⟩,⟨⟨(R u9 Z631 9),Z5872,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z7547 u41 41) u105 105) u118 118),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u119 (R u113 Z2720 113) 119),Z3663⟩,⟨⟨Z1015,(R (R Z6414 u83 83) u99 99),Z1015,Z1015⟩,⟨(R u119 Z2006 119),(R Z7730 u89 89),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2987,Z3881⟩,⟨⟨(R Z1276 u17 17),(R (R Z6740 u68 68) u71 71),(R Z1276 u17 17),(R Z1276 u17 17)⟩,Z2295,Z3163,Z5143⟩⟩,⟨⟨⟨Z359,Z5597,Z359,Z359⟩,⟨(R u32 Z1574 32),(R (R Z7126 u71 71) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2507 113),Z3488⟩,⟨⟨(R Z697 u10 10),(R Z6006 u68 68),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1843,(R (R (R Z7605 u41 41) u83 83) u105 105),Z1843,Z1843⟩,(R Z2759 u50 50),Z3758⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R (R (R Z6508 u41 41) u89 89) u105 105),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u112 Z2065 112),(R Z7775 u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3025 u51 51),Z4789⟩,⟨⟨Z1362,(R (R (R Z6822 u41 41) u68 68) u105 105),Z1362,Z1362⟩,Z2348,Z3211,Z5217⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5712,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1624,Z7399,Z1624,Z1624⟩,Z2628,Z3524⟩,⟨⟨Z777,Z6092,Z777,Z777⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7647 u118 118),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2840,Z3800⟩,⟨⟨(R Z1145 u118 118),(R (R (R Z6576 u41 41) u99 99) u105 105),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2179,(R (R Z7821 u41 41) u105 105),Z2179,Z2179⟩,Z3073,Z4903⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z6868 u41 41) u68 68) u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2388 112),(R u112 (R u96 Z3300 96) 112),Z5314⟩⟩⟩,⟨⟨⟨⟨Z247,Z5418,Z247,Z247⟩,⟨Z1502,(R (R Z6994 u41 41) u105 105),Z1502,Z1502⟩,(R u112 Z2435 112),Z3378⟩,⟨⟨(R Z591 u10 10),Z5815,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1655 96),(R (R Z7471 u41 41) u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2678,Z3635⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z6322 u41 41) u105 105),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1957,(R (R Z7702 u89 89) u99 99),Z1957,Z1957⟩,Z2958,Z3862⟩,⟨⟨(R u96 Z1238 96),(R (R Z6652 u41 41) u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2261 48),Z3133,Z5065⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5464,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1534 32),(R (R (R (R Z7100 u41 41) u71 71) u83 83) u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2478 112),Z3451⟩,⟨⟨Z654,(R Z5956 u68 68),Z654,Z654⟩,⟨Z1770,(R (R Z7567 u83 83) u89 89),Z1770,Z1770⟩,Z2736,Z3670⟩,⟨⟨(R Z1037 u83 83),(R Z6428 u83 83),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u48 Z2032 48),(R (R Z7741 u41 41) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2993,Z3885⟩,⟨⟨Z1322,(R (R Z6745 u68 68) u71 71),Z1322,Z1322⟩,(R Z2318 u41 41),Z3175,Z5147⟩⟩,⟨⟨⟨Z378,Z5658,Z378,Z378⟩,⟨(R u32 Z1578 32),(R (R (R Z7145 u41 41) u71 71) u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2515 113),Z3495⟩,⟨⟨Z721,(R Z6024 u68 68),Z721,Z721⟩,⟨(R Z1865 u99 99),(R (R (R (R Z7613 u41 41) u83 83) u105 105) u118 118),(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R u119 Z2821 119),Z3762⟩,⟨⟨Z1102,(R Z6528 u89 89),Z1102,Z1102⟩,⟨(R u112 Z2073 112),(R (R (R Z7780 u41 41) u99 99) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3032,Z4807⟩,⟨⟨(R u75 Z1396 75),(R (R Z6836 u68 68) u89 89),(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R u48 Z2359 48),(R u119 Z3248 119),Z5263⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5743,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1636 32),(R Z7411 u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2648,Z3564⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6126 u71 71) u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7655 u99 99) u118 118),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u119 Z2872 119),Z3827⟩,⟨⟨Z1160,(R (R Z6602 u41 41) u105 105),Z1160,Z1160⟩,⟨(R Z2183 u105 105),(R (R (R Z7826 u41 41) u105 105) u118 118),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3078,Z4926⟩,⟨⟨(R u96 Z1450 96),(R Z6887 u71 71),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2403 48),Z3318,Z5359⟩⟩⟩,⟨⟨⟨⟨Z267,Z5434,Z267,Z267⟩,⟨Z1512,Z7015,Z1512,Z1512⟩,(R u48 Z2457 48),Z3385⟩,⟨⟨Z618,Z5849,Z618,Z618⟩,⟨Z1712,(R (R (R Z7494 u41 41) u83 83) u105 105),Z1712,Z1712⟩,(R u49 Z2686 49),Z3642⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6373 u41 41) u105 105),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1971 u118 118),(R (R (R Z7712 u41 41) u89 89) u105 105),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R Z2967 u50 50),Z3868⟩,⟨⟨(R u96 Z1247 96),(R Z6678 u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2275 112),Z3141,Z5087⟩⟩,⟨⟨⟨Z320,Z5470,Z320,Z320⟩,⟨(R u96 Z1549 96),(R (R Z7113 u71 71) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2482 112),Z3456⟩,⟨⟨(R Z667 u73 73),(R (R Z5980 u68 68) u83 83),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1818,(R (R Z7573 u83 83) u118 118),Z1818,Z1818⟩,Z2744,Z3715⟩,⟨⟨(R Z1041 u68 68),Z6462,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u48 Z2044 48),(R (R (R Z7749 u41 41) u105 105) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2997,Z4754⟩,⟨⟨(R Z1333 u10 10),(R (R (R Z6799 u41 41) u68 68) u105 105),(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2331,Z3184,Z5178⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5671,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1599 96),(R (R (R (R Z7153 u41 41) u71 71) u105 105) u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2552 113),Z3501⟩,⟨⟨Z740,(R Z6052 u83 83),Z740,Z740⟩,⟨(R (R Z1869 u68 68) u99 99),(R (R Z7626 u83 83) u118 118),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,(R u119 Z2828 119),Z3767⟩,⟨⟨Z1122,(R (R Z6544 u41 41) u105 105),Z1122,Z1122⟩,⟨Z2150,(R Z7796 u99 99),Z2150,Z2150⟩,Z3047,Z4816⟩,⟨⟨(R u32 Z1418 32),(R (R (R (R Z6849 u41 41) u68 68) u99 99) u105 105),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2364 48),Z3253,Z5267⟩⟩,⟨⟨⟨(R u75 (R u67 Z546 67) 75),Z5757,(R u75 (R u67 Z546 67) 75),(R u75 (R u67 Z546 67) 75)⟩,⟨(R u96 Z1643 96),(R Z7434 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2659,Z3579⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z6142 u41 41) u71 71) u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1924,(R (R Z7667 u41 41) u105 105),Z1924,Z1924⟩,(R u49 Z2895 49),Z3831⟩,⟨⟨(R u32 Z1206 32),(R (R (R Z6633 u41 41) u105 105) u118 118),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2214 u11 11),Z7852,(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3092,Z4953⟩,⟨⟨(R u96 Z1457 96),Z6932,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2407 48),Z3328,Z5373⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5438,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1517 u89 89),(R (R Z7020 u41 41) u105 105),(R Z1517 u89 89),(R Z1517 u89 89)⟩,(R u48 Z2466 48),Z3394⟩,⟨⟨(R u9 Z624 9),Z5865,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7524 u41 41) u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u49 Z2699 49),Z3651⟩,⟨⟨Z992,Z6380,Z992,Z992⟩,⟨(R Z1976 u118 118),(R (R (R Z7717 u41 41) u89 89) u105 105),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2973,Z3875⟩,⟨⟨(R u9 Z1264 9),Z6712,(R u9 Z1264 9),(R u9 Z1264 9)⟩,(R u112 Z2285 112),Z3155,Z5104⟩⟩,⟨⟨⟨Z353,Z5503,Z353,Z353⟩,⟨(R u96 Z1559 96),(R (R (R (R Z7121 u41 41) u71 71) u89 89) u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2487 112),Z3463⟩,⟨⟨Z679,(R (R Z5994 u68 68) u99 99),Z679,Z679⟩,⟨Z1822,(R (R (R Z7583 u83 83) u89 89) u118 118),Z1822,Z1822⟩,Z2754,Z3733⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6474 u118 118),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u48 Z2050 48),Z7758,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3006,Z4763⟩,⟨⟨(R u74 Z1352 74),(R (R (R (R Z6811 u41 41) u68 68) u83 83) u105 105),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2341,Z3203,Z5186⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5702,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1603 96),(R Z7161 u71 71),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2574 u118 118),Z3515⟩,⟨⟨(R u75 Z762 75),(R (R Z6074 u41 41) u105 105),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1874,(R (R Z7638 u89 89) u118 118),Z1874,Z1874⟩,(R u119 Z2836 119),Z3774⟩,⟨⟨Z1129,(R Z6570 u99 99),Z1129,Z1129⟩,⟨(R Z2162 u10 10),(R (R Z7801 u41 41) u105 105),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3051,Z4854⟩,⟨⟨(R u32 Z1425 32),(R (R (R Z6863 u41 41) u68 68) u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2378 112),(R u48 (R u32 Z3274 32) 48),Z5304⟩⟩,⟨⟨⟨(R u75 (R u67 Z556 67) 75),Z5776,(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,⟨(R u96 Z1647 96),Z7447,(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2670,Z3615⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6150 u71 71) u118 118),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1932,(R (R Z7672 u41 41) u105 105),Z1932,Z1932⟩,(R u49 Z2908 49),Z3848⟩,⟨⟨(R u32 Z1216 32),(R (R Z6641 u41 41) u105 105),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2247 48),Z3105,Z5007⟩,⟨⟨Z1482,(R (R Z6952 u41 41) u105 105),Z1482,Z1482⟩,(R u48 Z2411 48),Z3337,Z5389⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24132 ok24132)
