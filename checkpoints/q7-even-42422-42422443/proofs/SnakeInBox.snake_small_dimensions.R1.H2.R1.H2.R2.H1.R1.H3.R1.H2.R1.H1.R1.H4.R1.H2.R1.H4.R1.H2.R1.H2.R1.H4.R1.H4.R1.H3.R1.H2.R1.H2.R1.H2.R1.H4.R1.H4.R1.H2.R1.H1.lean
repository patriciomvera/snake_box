import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s32982 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 8560262125584258891826) (lf 90117)) (node (lf 6509830173) (lf 1116978477548273692) (lf 6509830173) (lf 6509830173)) (node (lf 7047159817) (lf 936853735786283028) (lf 7047159817) (lf 7047159817)) (node (lf 1908841) (lf 8560235080896750436360) (lf 1908841) (lf 1908841))) (node (node (lf 756683911430455428) (lf 878304192388087836) (lf 945870284111102032) (lf 756683911430455428)) (node (lf 57728185999369) (lf 864786790262095916) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618231379) (lf 107764958773298) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 1044942875085570060) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 1008913531129298998) (lf 1204243) (lf 1204243)) (node (lf 16308920467) (lf 8265006138411358617658) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 936859779543466058) (lf 1761367) (lf 1761367)) (node (lf 2105535) (lf 9002857866071852417044) (lf 2105535) (lf 2105535))) (node (node (lf 118757994430600) (lf 783705503087034384) (lf 118757994430600) (lf 118757994430600)) (node (lf 33539064438813) (lf 107764958429192) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839366271999406669852) (lf 6936642379230459625480) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3162411) (lf 7748524313849688014884) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3309941) (lf 1044943972181000248) (lf 1335435)) (node (lf 352291) (lf 8265069172313467502620) (lf 352291) (lf 352291)) (node (lf 14027415749) (lf 860280998322323492) (lf 14027415749) (lf 14027415749)) (node (lf 7449731119) (lf 9002677717688710758412) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 878307491728326696) (lf 7748569368537659473990) (lf 1155085)) (node (lf 102816082649227) (lf 927847081589604396) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410819158163) (lf 118760074313784) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528305946681) (lf 9002983962463372509196) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161240211) (lf 1008913531800387648) (lf 14161240211) (lf 14161240211)) (node (lf 134153036513444) (lf 8265123235300205346880) (lf 134153036513444) (lf 134153036513444)) (node (lf 8191327264458147414166) (lf 990906273606893648) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8658034753) (lf 7674755343157132083220) (lf 8658034753) (lf 8658034753))) (node (node (lf 15944730714125) (lf 7895990169053459496976) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581247) (lf 1098953083654496264) (lf 1581247) (lf 1581247)) (node (lf 1827035) (lf 7674584199774221926408) (lf 1827035) (lf 1827035)) (node (lf 3277113) (lf 936839987327336486) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 1098999263142838328) (lf 10000375941)) (node (lf 88859811120685952419553314) (lf 783718697226567720) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 990906280788394124) (lf 1099000915631702052) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7852679219) (lf 6936741460621285212172) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 113260637044780) (lf 9002956974950468698186) (lf 1171471)) (node (lf 1433647) (lf 1008923970718318636) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 111063828521034) (lf 51132995624981) (lf 51132995624981)) (node (lf 1121531563521933528) (lf 9002749779680795328532) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1286293) (lf 1008922877850550356) (lf 1286293) (lf 1286293)) (node (lf 1107989974220062870) (lf 8043744303011894837332) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384981) (lf 990910671653404760) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 9003001981259928535060) (lf 3350935) (lf 3350935))) (node (node (lf 121508719730837) (lf 9150449830861283524624) (lf 121508719730837) (lf 121508719730837)) (node (lf 1614019) (lf 891817738975625228) (lf 1614019) (lf 1614019)) (node (lf 9445746397715736690848) (lf 936823494652919816) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162443) (lf 107763548487722) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 864780748316999696) (lf 8560262131081817030716) (lf 11208302727)) (node (lf 1384489) (lf 8264925063722461151272) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 1004418176765280294) (lf 1712209) (lf 1712209)) (node (lf 68727597867109) (lf 990868890009927692) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140957193) (lf 878307492130979886) (lf 9003056058540317540434) (lf 1140957193)) (node (lf 4362461225) (lf 9150449847353957941294) (lf 4362461225) (lf 4362461225)) (node (lf 121510599237829) (lf 127556503724136) (lf 121510599237829) (lf 121510599237829)) (node (lf 14020102025499227422780) (lf 107762072092692) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14429642899) (lf 136352529088632) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 1117012562677792858) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 6272523563778688778248) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3359007) (lf 936838887815708708) (lf 3359007) (lf 3359007))) (node (node (lf 1319055) (lf 9150566924451595370512) (lf 1319055) (lf 1319055)) (node (lf 118211393151111) (lf 1099000914021089292) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047258149) (lf 7674737322161552801800) (lf 7047258149) (lf 7047258149)) (node (lf 3359063) (lf 8560226092389193351210) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286739) (lf 3539297) (lf 1044938474622779448) (lf 286739)) (node (lf 1319069) (lf 7084387479601361141788) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 1004418175557320724) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 6051198665889813790732) (lf 16712016103) (lf 16712016103))) (node (node (lf 5033287691) (lf 963877533110681628) (lf 1098992671441977424) (lf 5033287691)) (node (lf 128104447385737) (lf 1008901980485435436) (lf 128104447385737) (lf 128104447385737)) (node (lf 63227623530515) (lf 1004418177570586674) (lf 63227623530515) (lf 63227623530515)) (node (lf 16712130743) (lf 7748542315054057996300) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 927848738104918074) (lf 5570207763) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 8265096210403906191418) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 47834326425623) (lf 1004421477716131914) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056383) (lf 945863683820109844) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 927820693310373904) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311917) (lf 1004411577682149384) (lf 68723839311917) (lf 68723839311917)) (node (lf 121510733455517) (lf 7674512142180183867400) (lf 121510733455517) (lf 121510733455517)) (node (lf 3359023) (lf 7674755351953225105444) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 990902974870536248) (lf 7158066364012550996100)) (node (lf 1400995) (lf 8265096193911231774748) (lf 1400995) (lf 1400995)) (node (lf 13624713357) (lf 107764958658596) (lf 13624713357) (lf 13624713357)) (node (lf 16040911055) (lf 882795696313630732) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652990688889487364) (lf 981891932425502760) (lf 9002947965552190685254) (lf 9887652990688889487364)) (node (lf 837765199679471754) (lf 1008911876090232876) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605092909203) (lf 107764958855228) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643491687329514818043960) (lf 6125057704176870785044) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1243008891726479364) (lf 954876383787122766) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 134153036398740) (lf 8265096221399022469198) (lf 134153036398740) (lf 134153036398740)) (node (lf 1777753) (lf 1098992666072973375) (lf 1777753) (lf 1777753)) (node (lf 17249018049) (lf 8560199058696801173524) (lf 17249018049) (lf 17249018049))) (node (node (lf 51131384569877) (lf 783705508321542160) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 860278797688422412) (lf 1581121) (lf 1581121)) (node (lf 53332555800657) (lf 8560027915313891016712) (lf 53332555800657) (lf 53332555800657)) (node (lf 3506491) (lf 936856485773312038) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 945863686504464444) (lf 13221666949)) (node (lf 96218610196615) (lf 927833887449907240) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028197556295) (lf 105014500982822) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 7969759128750899150860) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 117658683621420) (lf 9003056054142271029322) (lf 5301985295)) (node (lf 91277957943849737030778894) (lf 119855089664044) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327403610133) (lf 122609506746448) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615707) (lf 7969741118750436147220) (lf 8389615707) (lf 8389615707))) (node (node (lf 1745045) (lf 1008923975214694486) (lf 1745045) (lf 1745045)) (node (lf 66524279136297) (lf 9150566961834990714964) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272277) (lf 1098997064119550015) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 8560036937906308562980) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939724) (lf 8043708236831480463376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14295801989) (lf 936853735249412108) (lf 14295801989) (lf 14295801989)) (node (lf 876647) (lf 882808890184925192) (lf 876647) (lf 876647)) (node (lf 3342667) (lf 8117414162626811232298) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208417415) (lf 963877532305375248) (lf 936857587298205766) (lf 11208417415)) (node (lf 3825541159) (lf 7600923341861002149928) (lf 3825541159) (lf 3825541159)) (node (lf 6510223377) (lf 1044926379995160614) (lf 6510223377) (lf 6510223377)) (node (lf 13724918087124272316500) (lf 7453331359479384997900) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5435957257) (lf 981880387217866798) (lf 5435957257) (lf 5435957257)) (node (lf 3020234769) (lf 8265123225404600696878) (lf 3020234769) (lf 3020234769)) (node (lf 119311307415701) (lf 134153572876383) (lf 119311307415701) (lf 119311307415701)) (node (lf 1056887) (lf 972858889278521364) (lf 1056887) (lf 1056887))) (node (node (lf 10134659209) (lf 7822122127965194256400) (lf 10134659209) (lf 10134659209)) (node (lf 102816351084699) (lf 12818571320) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 882782501905465352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522847) (lf 7305757420083579682852) (lf 3522847) (lf 3522847))) (node (node (lf 1269903) (lf 756690502258327580) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 1004400583371014164) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274535) (lf 8560181037701221892104) (lf 7047274535) (lf 7047274535)) (node (lf 3490135) (lf 107764085358642) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 114362363281464) (lf 1204357)) (node (lf 1319057) (lf 7600923335263932383260) (lf 1319057) (lf 1319057)) (node (lf 12175256455500754599946) (lf 1004423673115541524) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960523) (lf 882786900220477452) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476770955) (lf 107212853706780) (lf 1098993770953605202) (lf 11476770955)) (node (lf 127554691580040) (lf 927841584031383596) (lf 127554691580040) (lf 127554691580040)) (node (lf 102157552558725185994768402) (lf 13154902072) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 8117504218126684389388) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 1008913531397734458) (lf 5570453523) (lf 5570453523)) (node (lf 12013838485) (lf 1116994970491748410) (lf 12013838485) (lf 12013838485)) (node (lf 103367511432038939215052822) (lf 1044957722653294666) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1958111) (lf 1098986071150985236) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 1008885487811002384) (lf 14698127515) (lf 14698127515)) (node (lf 106115557187741) (lf 1004418174752014344) (lf 106115557187741) (lf 106115557187741)) (node (lf 14832803997) (lf 6125057697579801018376) (lf 14832803997) (lf 14832803997)) (node (lf 3162419) (lf 7969930278730879074340) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 1044949469739221048) (lf 2483101701)) (node (lf 10773348923201055662114) (lf 8265105201110486532124) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 14027366541) (lf 1004411579561197604) (lf 14027366541) (lf 14027366541)) (node (lf 1958097) (lf 7748371178268217606156) (lf 1958097) (lf 1958097))) (node (node (lf 86321394720907) (lf 95668450738220) (lf 9003002008747719229510) (lf 86321394720907)) (node (lf 33538124898341) (lf 1008919572671741996) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929188018558074372242) (lf 936853738470637628) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775456473) (lf 882795696850501652) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10182981046450943836164) (lf 1008919579315667022) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772698647) (lf 9150548944137946316878) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769431) (lf 1004421478253002834) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 8117504222524730900500) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 7896026197850478526480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 1004400582834143244) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106390194929471084095471648) (lf 6567806576947399835656) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3408193) (lf 7969930279830390702118) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 878287698908119056) (lf 1098986073835339836) (lf 2617319431)) (node (lf 100617059360903) (lf 1008898681950535720) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 107764958674982) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 882803392895139852) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 123158389325868) (lf 8117540284307098763344) (lf 13892722831)) (node (lf 855780147877691534) (lf 7084369475098456277038) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771155) (lf 118760409858111) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846315707) (lf 882798995385434132) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 1008926174237950042) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1117009264142909524) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1044957723861254236) (lf 1794139) (lf 1794139)) (node (lf 3457297) (lf 7305676355290286866468) (lf 3457297) (lf 3457297))) (node (node (lf 270359) (lf 7896161305839299887120) (lf 270359) (lf 270359)) (node (lf 6912860231) (lf 1004418175020449804) (lf 6912860231) (lf 6912860231)) (node (lf 1990887) (lf 891820487486259208) (lf 1990887) (lf 1990887)) (node (lf 3490127) (lf 936856486041747498) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 1008913528579162128) (lf 1044943978355294278) (lf 1122313)) (node (lf 3825541157) (lf 8265006128515753967656) (lf 3825541157) (lf 3825541157)) (node (lf 14027448465) (lf 107764958707754) (lf 14027448465) (lf 14027448465)) (node (lf 16712114419) (lf 8117414146134136815628) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520417976457) (lf 1116999921649516590) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466419) (lf 8043735279319965663286) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 1004418178912763974) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007711) (lf 882808890990231572) (lf 1007711) (lf 1007711))) (node (node (lf 14563942549) (lf 756683905188560912) (lf 14563942549) (lf 14563942549)) (node (lf 9224227824150620029098) (lf 120959097626716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555816989) (lf 7748263089678137262088) (lf 53332555816989) (lf 53332555816989)) (node (lf 3260709) (lf 8560136017098110894116) (lf 3260709) (lf 3260709))) (node (node (lf 1564823) (lf 783712100156801052) (lf 1564823) (lf 1564823)) (node (lf 7047094343) (lf 107762072412180) (lf 7047094343) (lf 7047094343)) (node (lf 15638257863) (lf 8117477194329896861704) (lf 15638257863) (lf 15638257863)) (node (lf 3490139) (lf 936856486578618418) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 127556503011384) (lf 1204359)) (node (lf 15100813457) (lf 9150449837458353291292) (lf 15100813457) (lf 15100813457)) (node (lf 14698537163) (lf 1098959680724262932) (lf 14698537163) (lf 14698537163)) (node (lf 13355992209000575352874) (lf 7748299120674179547148) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 11476885643) (lf 878297596123529256) (lf 1044956072983199836) (lf 11476885643)) (node (lf 25841543503883) (lf 864793387331960876) (lf 25841543503883) (lf 25841543503883)) (node (lf 120410953392339) (lf 122608834625592) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440393785) (lf 8560235083095773691916) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14161191059) (lf 954870336271843392) (lf 14161191059) (lf 14161191059)) (node (lf 16443220133) (lf 954868682440998976) (lf 16443220133) (lf 16443220133)) (node (lf 119311441649815) (lf 1004418179583852624) (lf 119311441649815) (lf 119311441649815)) (node (lf 8658067577) (lf 7969885233938512265236) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 6862972500923845558288) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 990866691188293640) (lf 532543) (lf 532543)) (node (lf 778331) (lf 6936714436824497684488) (lf 778331) (lf 778331)) (node (lf 3326259) (lf 8560262117887677497380) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 1098993765584617528) (lf 9463472261)) (node (lf 11342749829) (lf 981870488995971100) (lf 11342749829) (lf 11342749829)) (node (lf 1810629) (lf 1004418176631062564) (lf 1810629) (lf 1810629)) (node (lf 2105553) (lf 9002749775282748817420) (lf 2105553) (lf 2105553))) (node (node (lf 9731940485) (lf 102265520603180) (lf 8560226109981379395658) (lf 9731940485)) (node (lf 3020201997) (lf 1008922871206674476) (lf 3020201997) (lf 3020201997)) (node (lf 51133264076883) (lf 108864806051910) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303956185305) (lf 7748371182666264117268) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14295408787) (lf 963886881576763476) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 981897976786665550) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901717) (lf 1044957723190165586) (lf 8120901717) (lf 8120901717)) (node (lf 3285391) (lf 9002956945263654748180) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 7822284257551779889168) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 1004406080392364044) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191888) (lf 7748398197666958622728) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3547567) (lf 8117540261217354580006) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 783715955024183312) (lf 7748569363040101335100) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 7084333443002902364200) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8191291231262545068174) (lf 909832139229970470) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 891789696731381772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 13087244332) (lf 9003002014245277368400) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 7822284274044454305838) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785941) (lf 120959433146431) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329235005) (lf 882803393432010772) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237127) (lf 1117015863829921888) (lf 1237127) (lf 1237127)) (node (lf 67624059232299) (lf 9150593984532266614870) (lf 67624059232299) (lf 67624059232299)) (node (lf 104576584825608357357961242) (lf 1099005860212703327) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375389) (lf 9002776810074652622884) (lf 3375389) (lf 3375389))) (node (node (lf 778267) (lf 954842294161932304) (lf 778267) (lf 778267)) (node (lf 56630687948871) (lf 1004423672578670604) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990819) (lf 972885280779075592) (lf 1990819) (lf 1990819)) (node (lf 3227987) (lf 1098986072627380266) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11342520455) (lf 107212853051420) (lf 972888583340490826) (lf 11342520455)) (node (lf 57727112224777) (lf 8265105207707556298792) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101206673) (lf 1004423674591936554) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 909834886264209420) (lf 2023543) (lf 2023543))) (node (node (lf 936828446616682632) (lf 878307492667850806) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12282388627) (lf 8265105215404137693238) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1044943978019749958) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105595) (lf 7748479269057321205780) (lf 2105595) (lf 2105595))) (node (node (lf 972865490509791368) (lf 8043537100045640073232) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1548349) (lf 860277697908342792) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 9002641686692668473352) (lf 68725987057749) (lf 68725987057749)) (node (lf 3211559) (lf 990899681167638564) (lf 3211559) (lf 3211559))) (node (node (lf 8191210140627507527822) (lf 954848888547016732) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047012361) (lf 909808493555867668) (lf 7047012361) (lf 7047012361)) (node (lf 16577781959) (lf 8117504215927661133832) (lf 16577781959) (lf 16577781959)) (node (lf 3293533) (lf 7969930286427460468786) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 107764756480056) (lf 155653)) (node (lf 4362346513) (lf 85770228826140) (lf 4362346513) (lf 4362346513)) (node (lf 1477229061658427400) (lf 936830092729516052) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 8121032805) (lf 8560262102494514708488) (lf 8121032805) (lf 8121032805))) (node (node (lf 1138699) (lf 878307490923020316) (lf 972891881875374160) (lf 1138699)) (node (lf 92919941079177) (lf 927837185984806956) (lf 92919941079177) (lf 92919941079177)) (node (lf 63227757764691) (lf 107764085678130) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130803) (lf 1098986070614114316) (lf 16712130803) (lf 16712130803))) (node (node (lf 1543675923) (lf 1116999922186387510) (lf 1543675923) (lf 1543675923)) (node (lf 133603213631667) (lf 9150449853951027707962) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587207) (lf 945866978798223434) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056439) (lf 891820488291565588) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 819734300642869264) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 107761267105800) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305051) (lf 882786899952041992) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 7969885242734605287460) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3342709) (lf 1098987168514752568) (lf 1597579)) (node (lf 417827) (lf 9150512887853136592924) (lf 417827) (lf 417827)) (node (lf 1712331) (lf 1004400584444756004) (lf 1712331) (lf 1712331)) (node (lf 1958119) (lf 6272631652368769122316) (lf 1958119) (lf 1958119))) (node (node (lf 15944059559941) (lf 927848736896958504) (lf 7969930297422576746566) (lf 15944059559941)) (node (lf 102266259726498) (lf 954868679756480556) (lf 102266259726498) (lf 102266259726498)) (node (lf 133604958691475) (lf 122610042732600) (lf 133604958691475) (lf 133604958691475)) (node (lf 66527500640313) (lf 8560280119092047478796) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161436819) (lf 1116999922857476160) (lf 14161436819) (lf 14161436819)) (node (lf 134153036513428) (lf 1008911877969543232) (lf 134153036513428) (lf 134153036513428)) (node (lf 9076798002144061571222) (lf 1004423677142073424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8657838145) (lf 7748542319452104507412) (lf 8657838145) (lf 8657838145))) (node (node (lf 18143888187405) (lf 8043564121643404345360) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 1004384090159480844) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 7748371176069194350600) (lf 1827031) (lf 1827031)) (node (lf 3326265) (lf 1044926379994841126) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 891820490975920188) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 819747494782402600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 860280998456541222) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 882798994848563212) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140973575) (lf 113262784528428) (lf 9002983996548232970314) (lf 1140973575)) (node (lf 3154468903) (lf 1117010363385823276) (lf 3154468903) (lf 3154468903)) (node (lf 64327135158293) (lf 122609104093258) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315186392) (lf 882796796362145812) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14295474325) (lf 1117009268907638868) (lf 14295474325) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 8265105231896812109908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 1004423677678944344) (lf 136904298930391) (lf 136904298930391)) (node (lf 3457287) (lf 9003056024455457079316) (lf 3457287) (lf 3457287))) (node (node (lf 6936696433977169445004) (lf 864770301614358544) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 1004411577950584844) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 972852292208754696) (lf 843877) (lf 843877)) (node (lf 3244363) (lf 972870983906426922) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355786375) (lf 878307490117713936) (lf 9002983988851651575868) (lf 13355786375)) (node (lf 2751782949) (lf 9150368779262130241576) (lf 2751782949) (lf 2751782949)) (node (lf 6510223439) (lf 1004421475300212774) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867093) (lf 1098955282677432332) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361882121) (lf 927848737299611694) (lf 8560280160873489334360) (lf 44531361882121)) (node (lf 3154452497) (lf 864786794288775214) (lf 3154452497) (lf 3154452497)) (node (lf 134705007239381) (lf 127556503011423) (lf 134705007239381) (lf 134705007239381)) (node (lf 14020088513050675216444) (lf 891794094777892884) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12282159239) (lf 702640709660016656) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648923) (lf 1117015861212676192) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191345281055680184474) (lf 6567671468958578475016) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440927) (lf 972867685371543588) (lf 3440927) (lf 3440927))) (node (node (lf 1564833) (lf 981863891926204432) (lf 1564833) (lf 1564833)) (node (lf 127007486173319) (lf 1004392886789505044) (lf 127007486173319) (lf 127007486173319)) (node (lf 7852564517) (lf 7748524298456525225992) (lf 7852564517) (lf 7852564517)) (node (lf 3408215) (lf 9002947950159027896362) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 1098981670956531768) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 8264979100320919928860) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 972858889748545556) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257833) (lf 6272559594774731063308) (lf 15638257833) (lf 15638257833))) (node (node (lf 5033517067) (lf 981891931620196380) (lf 972892981387001938) (lf 5033517067)) (node (lf 92919873962120) (lf 1116988373152940076) (lf 92919873962120) (lf 92919873962120)) (node (lf 63228026216531) (lf 1004423675128807474) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880279) (lf 8117477196528920117260) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570224147) (lf 954870335869190202) (lf 5570224147) (lf 5570224147)) (node (lf 12685041829) (lf 8265105217603160948794) (lf 12685041829) (lf 12685041829)) (node (lf 103367511432038939215151174) (lf 990902975072010314) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023663) (lf 972885281584381972) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 954842291477250064) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 909801897895477256) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832853149) (lf 7748299118475156291592) (lf 14832853149) (lf 14832853149)) (node (lf 3457327) (lf 7969903257133114802212) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3424633) (lf 945870276460675128) (lf 1089541)) (node (lf 1466531) (lf 9150539909450900865052) (lf 1466531) (lf 1466531)) (node (lf 1810635) (lf 107763146154020) (lf 1810635) (lf 1810635)) (node (lf 16040911023) (lf 7305649320498383061004) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997286160605194) (lf 1008913530189774888) (lf 8560235114981610897478) (lf 9887652997286160605194)) (node (lf 3020251173) (lf 1116998268757737516) (lf 3020251173) (lf 3020251173)) (node (lf 133605361344659) (lf 107764756766780) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445145505848) (lf 6272631656766815633428) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182981046450943836164) (lf 963883583041880142) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 9150539936938691559502) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1098992666073096272) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105569) (lf 9002920916466635718676) (lf 2105569) (lf 2105569))) (node (node (lf 51131384569869) (lf 7084369458605781860368) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362575929) (lf 1004393985764278284) (lf 4362575929) (lf 4362575929)) (node (lf 106390194929471084095537232) (lf 9002749773083725561864) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3522875) (lf 945863685028069414) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 972885284268736572) (lf 13221798021)) (node (lf 127005338443943) (lf 954855485616783400) (lf 127005338443943) (lf 127005338443943)) (node (lf 43435743043599) (lf 122606687027238) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 8117333081340843999244) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 117660831105068) (lf 8117513262709334491216) (lf 9731956875)) (node (lf 96218744414351) (lf 1117015860944044076) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045589) (lf 115461875818578) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 8560036929110215540756) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 1008923977362178134) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023593) (lf 981901275321548884) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885013) (lf 1098997064119607384) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 765702100364902436) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 8265069165716397735952) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 116561454579844) (lf 936825694683004940) (lf 116561454579844) (lf 116561454579844)) (node (lf 942183) (lf 7305757404690416893960) (lf 942183) (lf 942183)) (node (lf 3359055) (lf 8560136020396645777450) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 981891930814890000) (lf 945864786552963142) (lf 13355901063)) (node (lf 2751782921) (lf 7822284270745919422504) (lf 2751782921) (lf 2751782921)) (node (lf 1513262256791076880) (lf 1098983323579875366) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13724936101522781798484) (lf 7674692288364302270476) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 82209907356971112272592904) (lf 981891932828155950) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4362444817) (lf 864791192335286326) (lf 4362444817) (lf 4362444817)) (node (lf 134704738771093) (lf 134155385471092) (lf 134704738771093) (lf 134704738771093)) (node (lf 1056879) (lf 990873288056438804) (lf 1056879) (lf 1056879))) (node (node (lf 14563860629) (lf 8043483056850111528976) (lf 14563860629) (lf 14563860629)) (node (lf 138001260109995) (lf 13154902111) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 7305541231908302716936) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 7674692301558441803812) (lf 3178789) (lf 3178789))) (node (node (lf 1564827) (lf 6420223628153316507676) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 122605479067668) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 9002902895471056437256) (lf 6912794663) (lf 6912794663)) (node (lf 3539287) (lf 936846584397103154) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 115461874925624) (lf 1335429)) (node (lf 1581217) (lf 7822284264148849655836) (lf 1581217) (lf 1581217)) (node (lf 12175328513094792527882) (lf 1044916484390510612) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255266891) (lf 7305577262904345001996) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624254603) (lf 92369915838504) (lf 990910678431400024) (lf 13624254603)) (node (lf 127554691563656) (lf 954863182198259756) (lf 127554691563656) (lf 127554691563656)) (node (lf 102158438002440724053245970) (lf 13154115640) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 8560226075896518934540) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 1116999922454822970) (lf 10134659219) (lf 10134659219)) (node (lf 16443138213) (lf 7896134310629814681664) (lf 16443138213) (lf 16443138213)) (node (lf 119311441748167) (lf 1098989367538212938) (lf 119311441748167) (lf 119311441748167)) (node (lf 1958079) (lf 7453376399873705295892) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 1116971880478507024) (lf 12550627475) (lf 12550627475)) (node (lf 12685107357) (lf 972852292678778888) (lf 12685107357) (lf 12685107357)) (node (lf 1008927827197329564) (lf 6272631650169745866760) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195187) (lf 8117504231320823922724) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1098992666072973368) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 963856090486456348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1810641) (lf 1004413778584485924) (lf 1810641) (lf 1810641)) (node (lf 16040927441) (lf 7969732107153134878732) (lf 16040927441) (lf 16040927441))) (node (node (lf 9731940491) (lf 107214061027372) (lf 9003056051943247773766) (lf 9731940491)) (node (lf 24741897609229) (lf 1117005965339246636) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206032956583854226) (lf 1004417078730031164) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303956283625) (lf 7305649324896429572116) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1243039678521843716) (lf 1117005968225271886) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 93696104730989123407855654) (lf 963883578277150798) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901719) (lf 990907373118521426) (lf 8120901719) (lf 8120901719)) (node (lf 3187075) (lf 8560226080294565445652) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 8264961079325340647440) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624304800) (lf 122604942196748) (lf 106115624304800) (lf 106115624304800)) (node (lf 106390194929471083827036192) (lf 6936741458422261956616) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3440961) (lf 8117504232420335550502) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 878294295977984016) (lf 7674737350748855124028) (lf 4764803079)) (node (lf 127005875364007) (lf 1116985074618040360) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 107763280371750) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 7969795157547918180364) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 136350381572140) (lf 8560262142076933308496) (lf 11745222795)) (node (lf 1071961176664260774) (lf 9150404811357684154414) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530389) (lf 118760410701912) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846119099) (lf 7969759133148945661972) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838659603) (lf 1008926176385433690) (lf 5838659603) (lf 5838659603)) (node (lf 33539064487979) (lf 8265123247394833252438) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 1098999263142838335) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178773) (lf 7674611236765148987428) (lf 3178773) (lf 3178773))) (node (node (lf 778273) (lf 8043735258429244735504) (lf 778273) (lf 778273)) (node (lf 5302181895) (lf 972854491702034444) (lf 5302181895) (lf 5302181895)) (node (lf 1892547) (lf 909834885995773960) (lf 1892547) (lf 1892547)) (node (lf 3211601) (lf 972885283060777002) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2751602697) (lf 1116999919636250640) (lf 1098987173883838534) (lf 2751602697)) (node (lf 2751766537) (lf 9150449844055423057960) (lf 2751766537) (lf 2751766537)) (node (lf 15101206735) (lf 122608701227050) (lf 15101206735) (lf 15101206735)) (node (lf 16443662549) (lf 8560136003903971360780) (lf 16443662549) (lf 16443662549))) (node (node (lf 114908697043081) (lf 95668451377198) (lf 114908697043081) (lf 114908697043081)) (node (lf 11289920813158002606098) (lf 8265096208204882935862) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470204565) (lf 972886377539240006) (lf 134704470204565) (lf 134704470204565)) (node (lf 974959) (lf 7305757411287486660628) (lf 974959) (lf 974959))) (node (node (lf 14563844233) (lf 6420223621556246741008) (lf 14563844233) (lf 14563844233)) (node (lf 9224227824150620029082) (lf 630578720997998600) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 7969624018563054534664) (lf 68725718605909) (lf 68725718605909)) (node (lf 3309861) (lf 891820489365307428) (lf 3309861) (lf 3309861))) (node (node (lf 1826967) (lf 819740897712635932) (lf 1826967) (lf 1826967)) (node (lf 5436399625) (lf 122608701046804) (lf 5436399625) (lf 5436399625)) (node (lf 15638257831) (lf 9002920909869565952008) (lf 15638257831) (lf 15638257831)) (node (lf 3178845) (lf 972885283597647922) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 134153572876344) (lf 1335431)) (node (lf 15101075617) (lf 864776898684125212) (lf 15101075617) (lf 15101075617)) (node (lf 13893197963) (lf 1099000914557960212) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 7969660049559096819724) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 878301994170105896) (lf 1098999268511744092) (lf 13624369291)) (node (lf 90067113590792198824411146) (lf 981886979388424236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 133605092925651) (lf 114355585286200) (lf 133605092925651) (lf 133605092925651)) (node (lf 70926621122617) (lf 9002956940865608237068) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12013723795) (lf 963877535526600768) (lf 12013723795) (lf 12013723795)) (node (lf 16443220117) (lf 8043744292016778559552) (lf 16443220117) (lf 16443220117)) (node (lf 135804116164807) (lf 1004421478118785104) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658067553) (lf 8117459186528457113620) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 7084333429808762830864) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 1004423672310235144) (lf 516155) (lf 516155)) (node (lf 778327) (lf 882795696045195272) (lf 778327) (lf 778327)) (node (lf 3359031) (lf 8560280132286187012132) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 990910671452045368) (lf 10000343173)) (node (lf 92370051022980) (lf 9150593952646429409308) (lf 92370051022980) (lf 92370051022980)) (node (lf 14832672909) (lf 972882533879054372) (lf 14832672909) (lf 14832672909)) (node (lf 140753462165712) (lf 6936723446222775697420) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 10537279629) (lf 107214866432044) (lf 9002947967751213940810) (lf 10537279629)) (node (lf 4094009357) (lf 1117009263874179116) (lf 4094009357) (lf 4094009357)) (node (lf 64327403610195) (lf 108864805265478) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445854497302812360920) (lf 7969732111551181389844) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537312403) (lf 981901277938794580) (lf 10537312403) (lf 10537312403)) (node (lf 855784546461073558) (lf 9150593980134220103758) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120967257) (lf 1098993770618060882) (lf 8120967257) (lf 8120967257)) (node (lf 3293443) (lf 8117540251321749930004) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638221) (lf 7896071233846752313360) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 107764958461964) (lf 581699) (lf 581699)) (node (lf 8302034753247350751392) (lf 8117333079141820743688) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162439) (lf 9002983976757023670310) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79187223900077411688054791) (lf 878297594512916496) (lf 8117504244514963456060) (lf 79187223900077411688054791)) (node (lf 8486285992611741450374) (lf 7600842277067709333544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297806) (lf 1004413778718703654) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 936825693676175372) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 878301994572759086) (lf 9003056057440805912656) (lf 13892968591)) (node (lf 3154485289) (lf 7896071250339426730030) (lf 3154485289) (lf 3154485289)) (node (lf 134704470319301) (lf 120959433957468) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020102025499227619420) (lf 8560090972305744085012) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1499287) (lf 1117015865977405536) (lf 1499287) (lf 1499287)) (node (lf 94905178124558541550665770) (lf 1008923972597448790) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357895706) (lf 1099005867393450088) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391773) (lf 846766893926121508) (lf 3391773) (lf 3391773))) (node (node (lf 86441664369572614215221262) (lf 8043744265628499492880) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 1044940126306500620) (lf 47834057990151) (lf 47834057990151)) (node (lf 1597603) (lf 990899679288590344) (lf 1597603) (lf 1597603)) (node (lf 3277139) (lf 7674737340853250474026) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9731907717) (lf 783715955829489692) (lf 990902981850005578) (lf 9731907717)) (node (lf 3825541129) (lf 8265123222106065813544) (lf 3825541129) (lf 3825541129)) (node (lf 1712273) (lf 1044940128319766570) (lf 1712273) (lf 1712273)) (node (lf 8121147507) (lf 936856484028481548) (lf 8121147507) (lf 8121147507))) (node (node (lf 936836693155233932) (lf 954870335600754742) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16308953267) (lf 8265123229802647207990) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 1044957722384859206) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2105591) (lf 7969840197942238478356) (lf 2105591) (lf 2105591))) (node (node (lf 118757994446996) (lf 8264898028930557345808) (lf 118757994446996) (lf 118757994446996)) (node (lf 35738222026797) (lf 1004392885984198664) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767837) (lf 6051198663690790535176) (lf 53332555767837) (lf 53332555767837)) (node (lf 3260711) (lf 1044942876696182820) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 963856087935975452) (lf 1318945) (lf 1318945)) (node (lf 7047159889) (lf 909808494965243924) (lf 7047159889) (lf 7047159889)) (node (lf 16577781927) (lf 8560226073697495678984) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 8117504239017405317170) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 972880879511109688) (lf 155655)) (node (lf 6509830161) (lf 7084333436405832597532) (lf 6509830161) (lf 6509830161)) (node (lf 12101532535098593296392) (lf 1004417076045676564) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 8121032745) (lf 9003001974662858768392) (lf 8121032745) (lf 8121032745))) (node (node (lf 2885787659) (lf 927848736091652124) (lf 990906280384888912) (lf 2885787659)) (node (lf 128104447402149) (lf 954858784151683116) (lf 128104447402149) (lf 128104447402149)) (node (lf 47834460741651) (lf 122608701292594) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130791) (lf 7674737324360576057356) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 107214598537270) (lf 1812111379) (lf 1812111379)) (node (lf 133602945163411) (lf 864793391358541882) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426915254355) (lf 1004418179181199434) (lf 65426915254355) (lf 65426915254355)) (node (lf 2056431) (lf 909834886801080340) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 837748699420786704) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 122608700948488) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890977949) (lf 7305577260705321746440) (lf 123709890977949) (lf 123709890977949)) (node (lf 3309867) (lf 8117459195324550135844) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3252619) (lf 936859778536783928) (lf 1335443)) (node (lf 1351843) (lf 7896161312436369653788) (lf 1351843) (lf 1351843)) (node (lf 14832722117) (lf 122606552809508) (lf 14832722117) (lf 14832722117)) (node (lf 1958095) (lf 738667308461096972) (lf 1958095) (lf 1958095))) (node (node (lf 24740957921293) (lf 954870334661230632) (lf 8117504250012521594950) (lf 24740957921293)) (node (lf 95668988559498) (lf 963875879145439276) (lf 95668988559498) (lf 95668988559498)) (node (lf 133605361377491) (lf 127550328922168) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950943320) (lf 9003001976861882023948) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 7748434236364146507923) (lf 105564056027200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152365310100) (lf 1116998269026631744) (lf 134152365310100) (lf 134152365310100)) (node (lf 9076798002144061472918) (lf 1044949475577888848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105593) (lf 7969903248337021779988) (lf 2105593) (lf 2105593))) (node (node (lf 33537050976269) (lf 8264925050528321617936) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 860277698176778252) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 7969732104954111623176) (lf 1827023) (lf 1827023)) (node (lf 3359035) (lf 882808892198191142) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 909834889485434940) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 837761893560320040) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523139655) (lf 860285396503117862) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 7305676342096147333132) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 116559171977260) (lf 8560280153176907939914) (lf 3154255887)) (node (lf 3154436111) (lf 117656066375724) (lf 3154436111) (lf 3154436111)) (node (lf 64327672078421) (lf 114362364190800) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153058410180968664) (lf 7453232284685629177876) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1220741) (lf 116561319788628) (lf 1220741) (lf 1220741)) (node (lf 35737953558569) (lf 9150548947436481200212) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272279) (lf 1044953867785855064) (lf 15101272279) (lf 15101272279)) (node (lf 3211529) (lf 747687701855387684) (lf 3211529) (lf 3211529))) (node (node (lf 8117288054694580748428) (lf 7822347307946563190800) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 909804096918732812) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 990866690986672136) (lf 876645) (lf 876645)) (node (lf 3260747) (lf 882808892466626602) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208351879) (lf 927848735286345744) (lf 8560280145480326545468) (lf 11208351879)) (node (lf 31338833174565) (lf 783718702461075496) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436465169) (lf 1004423674323501094) (lf 5436465169) (lf 5436465169)) (node (lf 66528306045013) (lf 882808890453360652) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2214731789) (lf 954870335063883822) (lf 9003056064037875679324) (lf 2214731789)) (node (lf 4362461201) (lf 8265069182209072152622) (lf 4362461201) (lf 4362461201)) (node (lf 121510599237781) (lf 127558315704424) (lf 121510599237781) (lf 121510599237781)) (node (lf 14020102025498824769596) (lf 909808493555810324) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14429642887) (lf 6420169578360718196752) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 122606687084582) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 630578718380752904) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3473695) (lf 1044925280483213348) (lf 3473695) (lf 3473695))) (node (node (lf 1826977) (lf 9150593946049359642640) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442498) (lf 860278798225293332) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892455) (lf 7969885227341442498568) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 8560262121186212380714) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3260771) (lf 108864805060664) (lf 1106053)) (node (lf 12953329821) (lf 9150422815860589019164) (lf 12953329821) (lf 12953329821)) (node (lf 58829979607051) (lf 1004421474092253204) (lf 58829979607051) (lf 58829979607051)) (node (lf 16712016041) (lf 666609714423037964) (lf 16712016041) (lf 16712016041))) (node (node (lf 9597722763) (lf 1008913529384468508) (lf 990907379896516690) (lf 9597722763)) (node (lf 127554691580068) (lf 95665833492524) (lf 127554691580068) (lf 127554691580068)) (node (lf 50033618214931) (lf 1044932977064927282) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 9002920912068589207564) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422773267) (lf 963877535123947578) (lf 3422773267) (lf 3422773267)) (node (lf 12685041813) (lf 8265123232001670463546) (lf 12685041813) (lf 12685041813)) (node (lf 103366625961301253300994070) (lf 1004423676739420234) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023647) (lf 990899680093896724) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 963849490866208784) (lf 10537361547) (lf 10537361547)) (node (lf 68723570745373) (lf 1004413776705437704) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101305045) (lf 8117233999950018412552) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 8560199067492894195748) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3449251) (lf 972891874627551288) (lf 872488965)) (node (lf 1351717) (lf 954848891231698972) (lf 1351717) (lf 1351717)) (node (lf 1663117) (lf 122608701177892) (lf 1663117) (lf 1663117)) (node (lf 16040714415) (lf 7453223273088327909388) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652997285959254020) (lf 1116999921246863400) (lf 9002956972751445442630) (lf 9887652997285959254020)) (node (lf 4094009387) (lf 105561438289964) (lf 4094009387) (lf 4094009387)) (node (lf 8929206034056162730178) (lf 122608701374524) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643749955257345633878072) (lf 738671706507608084) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1243039678521843730) (lf 981897981551394894) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 31339772796967) (lf 8043744299713359953998) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401685) (lf 1099000918584492112) (lf 5973401685) (lf 5973401685)) (node (lf 2105537) (lf 7748569341049868779540) (lf 2105537) (lf 2105537))) (node (node (lf 85837127537679366701088780) (lf 7600878292670588829712) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4362543137) (lf 860280996711710732) (lf 4362543137) (lf 4362543137)) (node (lf 106389051217826615441096736) (lf 747672308692598792) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3350935) (lf 972885282792341542) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 990899682778251324) (lf 7231862348606289805445)) (node (lf 100616656707719) (lf 963862685005742120) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929432590) (lf 860290894061338662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 8560054939110678544396) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 119859854393388) (lf 8560235120479169036368) (lf 9731956871)) (node (lf 131403384971431) (lf 123153624596524) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510599237843) (lf 115461875032146) (lf 121510599237843) (lf 121510599237843)) (node (lf 8255135803) (lf 9002758786880050085908) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525670533) (lf 1117010368419266646) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405189058262908968) (lf 9150593983432754987092) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 16711950553) (lf 1099000919121363032) (lf 16711950553) (lf 16711950553)) (node (lf 3293453) (lf 6936741473815424745508) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615890572) (lf 9150512881256066826256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 1004417075508805644) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 7674692286165279014920) (lf 942187) (lf 942187)) (node (lf 3440975) (lf 9002857878166480322602) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13356032135) (lf 1008895936393117712) (lf 972886384317235270) (lf 13356032135)) (node (lf 7046766631) (lf 7896071247040891846696) (lf 7046766631) (lf 7046766631)) (node (lf 15101206735) (lf 1099000915765919782) (lf 15101206735) (lf 15101206735)) (node (lf 13724936103172250566740) (lf 7748479264659274694668) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 79724190736521) (lf 1008901984982138926) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362412049) (lf 7896134305132256542774) (lf 4362412049) (lf 4362412049)) (node (lf 134705007206597) (lf 1004413780866187334) (lf 134705007206597) (lf 134705007206597)) (node (lf 1056863) (lf 1044916484390191124) (lf 1056863) (lf 1056863))) (node (node (lf 14563860617) (lf 8264843985735028801552) (lf 14563860617) (lf 14563860617)) (node (lf 138001260044443) (lf 122608834625599) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555817045) (lf 7453115184498247565320) (lf 53332555817045) (lf 53332555817045)) (node (lf 3195173) (lf 7969840206738331500580) (lf 3195173) (lf 3195173))) (node (node (lf 1826971) (lf 7084306414808068325404) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 1004406080929234964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 7674755336560062316552) (lf 16040927463) (lf 16040927463)) (node (lf 3359067) (lf 882808893003497522) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 118760409858104) (lf 1597573)) (node (lf 1843361) (lf 8043645193033766928412) (lf 1843361) (lf 1843361)) (node (lf 12175328519691862294538) (lf 1044957719029415956) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255266859) (lf 7453151215494289850380) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476787339) (lf 107213658357800) (lf 1044953873959944280) (lf 11476787339)) (node (lf 1400875) (lf 1008906378532012076) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 14966882360) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 9002947933666353479692) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10403094675) (lf 107214866972730) (lf 10403094675) (lf 10403094675)) (node (lf 16443138197) (lf 8265069192104676802624) (lf 16443138197) (lf 16443138197)) (node (lf 135804250415315) (lf 1099000918181838922) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445859000902036996286) (lf 7674737328758622568468) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 79173159059472) (lf 14698111123) (lf 14698111123)) (node (lf 12953559197) (lf 1004421473286946824) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 6567779555349635563528) (lf 1826911) (lf 1826911)) (node (lf 3277107) (lf 8560226089090658467876) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 990907372917112888) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 8265123215508996046876) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832771213) (lf 936853736860024868) (lf 14832771213) (lf 14832771213)) (node (lf 2105577) (lf 8117306059743079727116) (lf 2105577) (lf 2105577))) (node (node (lf 10537246859) (lf 100066497314860) (lf 7748569370736682729546) (lf 10537246859)) (node (lf 33538124898317) (lf 113258019799084) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929206034056095482002) (lf 1004418178241675324) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283609) (lf 7453223277486374420500) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537312403) (lf 1117005970372755534) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 8265123242996786741326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 1004423677276291154) (lf 6510288981) (lf 6510288981)) (node (lf 3219847) (lf 9002947938064399990804) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186389) (lf 7084387473004291375120) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231151776) (lf 860290892316508172) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123709890961617) (lf 882798994580127752) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506497) (lf 8560226090190170095654) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764852231) (lf 89619861700624) (lf 8560181066288524214332) (lf 4764852231)) (node (lf 127005338427527) (lf 92367298592808) (lf 127005338427527) (lf 127005338427527)) (node (lf 131405532684431) (lf 122608701194278) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 846753699786588172) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 136352529055788) (lf 9002983999846767853648) (lf 13892706443)) (node (lf 1071961176664260750) (lf 7084387489496965791790) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785989) (lf 118760409915480) (lf 121510330785989) (lf 121510330785989)) (node (lf 138004951417018) (lf 8560054943508725055508) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 5838921751) (lf 1117012567442522202) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487963) (lf 9150566962934502342742) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626072694859) (lf 1098999263142862940) (lf 67626072694859) (lf 67626072694859)) (node (lf 3277077) (lf 7969759141945038684196) (lf 3277077) (lf 3277077))) (node (node (lf 221207) (lf 8265096187314162008080) (lf 221207) (lf 221207)) (node (lf 6912925767) (lf 1004421473555382284) (lf 6912925767) (lf 6912925767)) (node (lf 1892515) (lf 936856483760046088) (lf 1892515) (lf 1892515)) (node (lf 3162451) (lf 990899681570291754) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740061023700435124228) (lf 107212048400400) (lf 936859786321461322) (lf 9740061023700435124228)) (node (lf 7046766629) (lf 864783495753891880) (lf 7046766629) (lf 7046766629)) (node (lf 14027448465) (lf 1004411579963850794) (lf 14027448465) (lf 14027448465)) (node (lf 16712114389) (lf 9002857861673805905932) (lf 16712114389) (lf 16712114389))) (node (node (lf 114909770817673) (lf 107214061666350) (lf 114909770817673) (lf 114909770817673)) (node (lf 11289920815357025861650) (lf 954863184882860086) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002018649834406084) (lf 1004421477447696454) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974943) (lf 7453331363877431509012) (lf 974943) (lf 974943))) (node (node (lf 14563942537) (lf 7084306408210998558736) (lf 14563942537) (lf 14563942537)) (node (lf 9224227824150619963546) (lf 666607518017028104) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 8117197971152999383048) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326245) (lf 936856485639094308) (lf 3326245) (lf 3326245))) (node (node (lf 1564815) (lf 837755296490553372) (lf 1564815) (lf 1564815)) (node (lf 7047159879) (lf 891794096455729172) (lf 7047159879) (lf 7047159879)) (node (lf 16040911047) (lf 7748569334452799012872) (lf 16040911047) (lf 16040911047)) (node (lf 3244381) (lf 990899682107162674) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 909835981346619448) (lf 1597575)) (node (lf 303139) (lf 7896134290838605381660) (lf 303139) (lf 303139)) (node (lf 14698504331) (lf 860278799299035172) (lf 14698504331) (lf 14698504331)) (node (lf 7449960527) (lf 8117234002149041668108) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624500363) (lf 878304193193394216) (lf 1099005865581510760) (lf 13624500363)) (node (lf 90068884478223274941366282) (lf 1116994970222805036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118211795902611) (lf 122609505796152) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306077785) (lf 8117540246923703418892) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161207443) (lf 981891934036115520) (lf 14161207443) (lf 14161207443)) (node (lf 16443023509) (lf 8265105220901695832128) (lf 16443023509) (lf 16443023509)) (node (lf 118211661586583) (lf 990906273405468735) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658067521) (lf 8560181044298291658772) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 7600842263873569800208) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 1044940126038065160) (lf 516151) (lf 516151)) (node (lf 778319) (lf 7305649318299359805448) (lf 778319) (lf 778319)) (node (lf 3424567) (lf 882798996593393702) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 1044953867785797688) (lf 11074084997)) (node (lf 1368103) (lf 1008892086760243228) (lf 1368103) (lf 1368103)) (node (lf 1613965) (lf 1004423674189283364) (lf 1613965) (lf 1613965)) (node (lf 1990771) (lf 882796795825274892) (lf 1990771) (lf 1990771))) (node (node (lf 10537246853) (lf 105564055535660) (lf 8117513259410799607882) (lf 10537246853)) (node (lf 33538124849165) (lf 116556554731564) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933972369429) (lf 122608835657798) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315284712) (lf 8117306064141126238228) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 117108525670547) (lf 981901280086278228) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220161190) (lf 1008919574550937678) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509781) (lf 1098993765584724050) (lf 123709622509781) (lf 123709622509781)) (node (lf 3318163) (lf 9002983966861419020308) (lf 3318163) (lf 3318163))) (node (node (lf 103914386137229) (lf 8043645186436697161744) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 107761535541260) (lf 614467) (lf 614467)) (node (lf 9445746397716005191840) (lf 107761266786312) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424585) (lf 882803394908405802) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597689991) (lf 878301992559493136) (lf 8560226102284798001212) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 7822203205952626606120) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125265038) (lf 936853736994242598) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867123) (lf 945832893065134092) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7600842263877932630150) (lf 878304193596047406) (lf 8560280157574954451026) (lf 7600842263877932630150)) (node (lf 4362461229) (lf 8043645202929371578414) (lf 4362461229) (lf 4362461229)) (node (lf 117112149942421) (lf 120959433171036) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020102025499227619388) (lf 9002812830075578630164) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1761431) (lf 123156242071648) (lf 1761431) (lf 1761431)) (node (lf 94905178124558541550665754) (lf 9150593986731289870426) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 5460866824533992112136) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490077) (lf 107763145834532) (lf 3490077) (lf 3490077))) (node (node (lf 1319067) (lf 8265105194513416765456) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 1044957718492545036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 133056343589026) (lf 1044942874817134600) (lf 133056343589026) (lf 133056343589026)) (node (lf 3293523) (lf 7969930282029413957674) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11342520453) (lf 878297595318222876) (lf 1044946177378549834) (lf 11342520453)) (node (lf 7046897705) (lf 819750793317302316) (lf 7046897705) (lf 7046897705)) (node (lf 15101206673) (lf 1044928579018416170) (lf 15101206673) (lf 15101206673)) (node (lf 8121147479) (lf 972885281047511052) (lf 8121147479) (lf 8121147479))) (node (node (lf 936836693155233928) (lf 963877534855512118) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12550824083) (lf 9150566945342316298294) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 1098987168514957382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105583) (lf 8117414150532183326740) (lf 2105583) (lf 2105583))) (node (node (lf 118757323341960) (lf 9150341744470226436112) (lf 118757323341960) (lf 118757323341960)) (node (lf 35738222026781) (lf 860278797419986952) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 6272559592575707807752) (lf 68725987057693) (lf 68725987057693)) (node (lf 3309863) (lf 7453376408669798318116) (lf 3309863) (lf 3309863))) (node (node (lf 2214830097) (lf 981870486713892892) (lf 2214830097) (lf 2214830097)) (node (lf 5973352457) (lf 1004413777510744084) (lf 5973352457) (lf 5973352457)) (node (lf 15503777959) (lf 9002947931467330224136) (lf 15503777959) (lf 15503777959)) (node (lf 3375457) (lf 8560226096787239862322) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 990895278289027128) (lf 155659)) (node (lf 6510092321) (lf 8264961085922410414108) (lf 6510092321) (lf 6510092321)) (node (lf 1477237858288402440) (lf 945837291984273428) (lf 1477237858288402440) (lf 1477237858288402440)) (node (lf 13282196222757368004648) (lf 9003056017858387312648) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5033271307) (lf 954870333855924252) (lf 1044949475913433168) (lf 5033271307)) (node (lf 128104447402121) (lf 963865983540641836) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033483997203) (lf 1004411580500721714) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712130775) (lf 7969885229540465754124) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 878307492936286266) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 8265069188806141919290) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426781003847) (lf 972888576562495562) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056415) (lf 936856484565352468) (lf 2056415) (lf 2056415))) (node (node (lf 6107144219) (lf 864770297587662864) (lf 6107144219) (lf 6107144219)) (node (lf 35738221912093) (lf 891787499385962504) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832853205) (lf 7453151213295266594824) (lf 14832853205) (lf 14832853205)) (node (lf 3391789) (lf 8560181053094384680996) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3375481) (lf 972888576092618808) (lf 1597587)) (node (lf 1368227) (lf 8043735265026314502172) (lf 1368227) (lf 1368227)) (node (lf 1663173) (lf 860290893927120932) (lf 1663173) (lf 1663173)) (node (lf 1958063) (lf 6936714439023520940044) (lf 1958063) (lf 1958063))) (node (node (lf 9887580933094851559428) (lf 963877533915988008) (lf 8560226107782356140102) (lf 9887580933094851559428)) (node (lf 102266058326154) (lf 981890277923356716) (lf 102266058326154) (lf 102266058326154)) (node (lf 120410953375891) (lf 134155384815672) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950812216) (lf 9003056020057410568204) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1220629) (lf 107215269625920) (lf 1220629) (lf 1220629)) (node (lf 1098981675118133396) (lf 7896161339924160348238) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9076798001593970114710) (lf 1044957723055947856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018081) (lf 8117477200926966628372) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237020685) (lf 9150368766067990708240) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 1004392886252634124) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 8117306057544056471560) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 8560136018197622521894) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 936856487249707068) (lf 11074183301)) (node (lf 100617059377319) (lf 864783491727196200) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028331806795) (lf 1004400584578973734) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577896691) (lf 7674611223571009454092) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 116561319460908) (lf 9003002010946742485066) (lf 5301739535)) (node (lf 7449468967) (lf 1008926169741606956) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076821) (lf 114362363404368) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056315) (lf 7674593213570546450452) (lf 2056315) (lf 2056315))) (node (node (lf 14295408773) (lf 981902379597906006) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 8265123246295321624660) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885015) (lf 1044957723592818776) (lf 16711885015) (lf 16711885015)) (node (lf 3293449) (lf 7674593222366639472676) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939732) (lf 7896134284241535614992) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 1004413776973873164) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 1044909887320424456) (lf 942181) (lf 942181)) (node (lf 3293515) (lf 7969840210036866383914) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355835527) (lf 954870333050617872) (lf 9003056046445689634876) (lf 13355835527)) (node (lf 57727112241189) (lf 7084369471799921393704) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412305) (lf 1044940128051331110) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936103172250681428) (lf 7305757406889440149516) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5435957261) (lf 963877534318641198) (lf 5435957261) (lf 5435957261)) (node (lf 4362444841) (lf 8265105211006091182126) (lf 4362444841) (lf 4362444841)) (node (lf 134704738771141) (lf 134153573490804) (lf 134704738771141) (lf 134704738771141)) (node (lf 1056891) (lf 936830091722686484) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 7084252365015470014480) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 105015306608690) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029609626) (lf 6936606350433440595976) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490079) (lf 882808892063973412) (lf 3490079) (lf 3490079))) (node (node (lf 1269911) (lf 1116971880747565072) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 1004393986301149204) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274567) (lf 8117459179931387346952) (lf 7047274567) (lf 7047274567)) (node (lf 3473751) (lf 9002983978956046925866) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 111063828348984) (lf 1138821)) (node (lf 15100813469) (lf 837755300919853084) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519692063694914) (lf 990873288258060308) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136355080093864) (lf 6936642381429482881036) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 10403029131) (lf 1116999920441557020) (lf 1044950575425060946) (lf 10403029131)) (node (lf 1044928033423917192) (lf 864791188308672556) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102158438020456222141603906) (lf 1099000916571226162) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 7969930265536739541004) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570256915) (lf 981891933633462330) (lf 5570256915) (lf 5570256915)) (node (lf 16443220147) (lf 1008908579434659898) (lf 16443220147) (lf 16443220147)) (node (lf 103367511432038939215151126) (lf 1044946177043005514) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023615) (lf 1044942875622440980) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 981863889644126224) (lf 12550643867) (lf 12550643867)) (node (lf 12953559227) (lf 936823495659749384) (lf 12953559227) (lf 12953559227)) (node (lf 15101304989) (lf 9002677715489687502856) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 7748569349845961801764) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 990906273405468728) (lf 1409359877)) (node (lf 10773096719422698307588) (lf 8043744272225569259548) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1712325) (lf 891817740586237988) (lf 1712325) (lf 1712325)) (node (lf 1958121) (lf 7674584201973245181964) (lf 1958121) (lf 1958121))) (node (node (lf 9887652997286160605188) (lf 107213659013160) (lf 8560262136579375169606) (lf 9887652997286160605188)) (node (lf 3020251149) (lf 954876376337989676) (lf 3020251149) (lf 3020251149)) (node (lf 8043744303020015894674) (lf 1004411581171810364) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775554793) (lf 6936714443421567451156) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1243039678052057092) (lf 1008919577168183374) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 31339772796951) (lf 8265105228598277226574) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510288983) (lf 972892974609006674) (lf 6510288983) (lf 6510288983)) (node (lf 17248821441) (lf 7969930269934786052116) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663781805736280084) (lf 7822239221555506102288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8657575993) (lf 765688908842614796) (lf 8657575993) (lf 8657575993)) (node (lf 106390194929471084095537184) (lf 8560036922513145774088) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3375425) (lf 990899681301856294) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3539327) (lf 1044942878306795580) (lf 1105927)) (node (lf 127005875314855) (lf 981877083783659560) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405666967751) (lf 1004406082137194534) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880275) (lf 9002776796880513089548) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 123156241842220) (lf 9002956978249003581520) (lf 11745239183)) (node (lf 131403384971407) (lf 136347764326444) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307530437) (lf 122609640964178) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846315739) (lf 765693304271880212) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295474325) (lf 117660831416406) (lf 14295474325) (lf 14295474325)) (node (lf 1405189058732695592) (lf 1008922873085821012) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1117015867454570708) (lf 1044956066809110620) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3408145) (lf 882798996459175972) (lf 3408145) (lf 3408145))) (node (node (lf 270363) (lf 927820696397660176) (lf 270363) (lf 270363)) (node (lf 5839118407) (lf 945832893937762316) (lf 5839118407) (lf 5839118407)) (node (lf 106994141370981130044981282) (lf 8560136001704948105224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457359) (lf 891820489767960618) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 1008885487811190800) (lf 990900782826750022) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 8043645199630836695080) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712335) (lf 860290894329774122) (lf 1712335) (lf 1712335)) (node (lf 136905641320661) (lf 7969840193544191967244) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 114908697059465) (lf 1008913530592428078) (lf 114908697059465) (lf 114908697059465)) (node (lf 1369129474180087848) (lf 8265069186607118663734) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 121510330671253) (lf 1004417079401119814) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007727) (lf 1098959680723943444) (lf 1007727) (lf 1007727))) (node (node (lf 10805747849) (lf 702640715028725776) (lf 10805747849) (lf 10805747849)) (node (lf 7010609527555859234970) (lf 118760074371160) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057755) (lf 7674476113383164837896) (lf 68725987057755) (lf 68725987057755)) (node (lf 3227941) (lf 8117414159328276348964) (lf 3227941) (lf 3227941))) (node (node (lf 1237135) (lf 756690507627036700) (lf 1237135) (lf 1237135)) (node (lf 5973352519) (lf 107764958527508) (lf 5973352519) (lf 5973352519)) (node (lf 16577798375) (lf 7748542312855034740744) (lf 16577798375) (lf 16577798375)) (node (lf 3391835) (lf 8560136024794692288562) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3457387) (lf 120959433146424) (lf 1138823)) (node (lf 12953329809) (lf 8265006121918684200988) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385788735498) (lf 1098983322371915796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 7674512144379207122956) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 783718705078321192) (lf 1098997069488488536) (lf 13624270987)) (node (lf 32438747504683) (lf 1116992771199516716) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222074355730) (lf 108864469516344) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 8117513225325939146764) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 927848738507571264) (lf 12013707411) (lf 12013707411)) (node (lf 12684927125) (lf 927847084676726848) (lf 12684927125) (lf 12684927125)) (node (lf 135804250415303) (lf 945870277333106768) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105473) (lf 7748524305053594992660) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 6715398548333900709904) (lf 12550627467) (lf 12550627467)) (node (lf 105565801365660) (lf 990866690986729480) (lf 105565801365660) (lf 105565801365660)) (node (lf 794719) (lf 738665109437841416) (lf 794719) (lf 794719)) (node (lf 3309875) (lf 8560235096289913225252) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 1044950569250865208) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 9150566931048665137180) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1712269) (lf 1004417077119418404) (lf 1712269) (lf 1712269)) (node (lf 1908945) (lf 8560027917512914272268) (lf 1908945) (lf 1908945))) (node (node (lf 86321394720901) (lf 107214597963820) (lf 8117504252211544850506) (lf 86321394720901)) (node (lf 4094009381) (lf 963886874261880876) (lf 4094009381) (lf 4094009381)) (node (lf 1744981) (lf 990895278490615868) (lf 1744981) (lf 1744981)) (node (lf 136905641238745) (lf 7674584206371291693076) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1220755) (lf 113262784905294) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407757334) (lf 9150566958536455831630) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769429) (lf 1044950569250971730) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260675) (lf 8560235087493820203028) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186381) (lf 7600923328666862616592) (lf 103914386186381) (lf 103914386186381)) (node (lf 140750441922720) (lf 846753702135431180) (lf 140750441922720) (lf 140750441922720)) (node (lf 123709890961569) (lf 7453250292487068925960) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522881) (lf 7969939287029645459494) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764917767) (lf 107212047745040) (lf 7674755365147364638780) (lf 4764917767)) (node (lf 6715398561535624495238) (lf 6862972514117985091624) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297862) (lf 1004411579695415334) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16309182643) (lf 107761535221772) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 10939760684) (lf 8560280156475442823248) (lf 11745222791)) (node (lf 1071961176664227982) (lf 7600923345159537033262) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206611) (lf 122610043617368) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727732084829) (lf 9002776801278559600660) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1237139) (lf 119859854671962) (lf 1237139) (lf 1237139)) (node (lf 67624059232307) (lf 981902374833176662) (lf 67624059232307) (lf 67624059232307)) (node (lf 50033349713947) (lf 1099000919389798492) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293461) (lf 8560054952304818077732) (lf 3293461) (lf 3293461))) (node (node (lf 221199) (lf 9150539902853831098384) (lf 221199) (lf 221199)) (node (lf 5839052807) (lf 990868890211549196) (lf 5839052807) (lf 5839052807)) (node (lf 1990851) (lf 945863683014803464) (lf 1990851) (lf 1990851)) (node (lf 3195219) (lf 1044942877098836010) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9731907719) (lf 878294296783290396) (lf 945866985576218698) (lf 9731907719)) (node (lf 57728185999397) (lf 8265069178910537269288) (lf 57728185999397) (lf 57728185999397)) (node (lf 1843409) (lf 936853737262678058) (lf 1843409) (lf 1843409)) (node (lf 136355885498580) (lf 891820487754694668) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 720655664502898824) (lf 878304194132918326) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12550856883) (lf 8043744286519220420662) (lf 12550856883) (lf 12550856883)) (node (lf 8117540287063797563540) (lf 1004423676470984774) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 115457138689183988937637950) (lf 7674692292762348781588) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 87970997764232) (lf 7600815242275805528080) (lf 87970997764232) (lf 87970997764232)) (node (lf 9224227823600260169882) (lf 1004384089891045384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605853) (lf 8559919828922833928200) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162407) (lf 972885282658123812) (lf 3162407) (lf 3162407))) (node (node (lf 1826959) (lf 864776894657429532) (lf 1826959) (lf 1826959)) (node (lf 5973270537) (lf 1004411578487455764) (lf 5973270537) (lf 5973270537)) (node (lf 16040911015) (lf 7969930263337716285448) (lf 16040911015) (lf 16040911015)) (node (lf 3277149) (lf 7748569357542543196210) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 936857579513495608) (lf 1204363)) (node (lf 319523) (lf 8043708243428550230044) (lf 319523) (lf 319523)) (node (lf 981897982089117834) (lf 1004393987374891044) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449927759) (lf 8559955859918876213260) (lf 7449927759) (lf 7449927759))) (node (node (lf 7453250302387237781643) (lf 864783498371137576) (lf 7748542346939895201862) (lf 7453250302387237781643)) (node (lf 90068884532266470469812234) (lf 102262903357484) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361361107) (lf 122609640030264) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306077753) (lf 8560262104693537964044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013756563) (lf 1008911880586788928) (lf 12013756563) (lf 12013756563)) (node (lf 103366039732372) (lf 963875881695756352) (lf 103366039732372) (lf 103366039732372)) (node (lf 9076798002144061571270) (lf 990906280049344592) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8658034785) (lf 9002902902068126203924) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 7822203192758487072784) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 1044909887320743944) (lf 516143) (lf 516143)) (node (lf 1843423) (lf 7453223270889304653832) (lf 1843423) (lf 1843423)) (node (lf 3522871) (lf 107763280052262) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 1098997064119550008) (lf 13221568645)) (node (lf 30239724216359) (lf 1116978477817331740) (lf 30239724216359) (lf 30239724216359)) (node (lf 1810573) (lf 1098968476817285156) (lf 1810573) (lf 1810573)) (node (lf 7852679251) (lf 765688906225369100) (lf 7852679251) (lf 7852679251))) (node (node (lf 702640716170477700) (lf 107215269134380) (lf 8560235117180634153034) (lf 702640716170477700)) (node (lf 11068316684945203691532) (lf 981902372551442476) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 64327672045651) (lf 111063829307466) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315284696) (lf 8560027921910960783380) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537312389) (lf 1008922875703066708) (lf 10537312389) (lf 10537312389)) (node (lf 1107989974220161174) (lf 1117005965608026190) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762043093) (lf 1099000918718709842) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326211) (lf 8560280123490093989908) (lf 3326211) (lf 3326211))) (node (node (lf 121506572181645) (lf 8265006115321614434320) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 122608700981260) (lf 680003) (lf 680003)) (node (lf 9445746397716005126304) (lf 891787497708126216) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3457353) (lf 846770192461004842) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134560903) (lf 878304191582781456) (lf 8117540273311982485564) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 7895990182247599030312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 1004417077253636134) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306159701) (lf 972854491232010252) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1187857) (lf 864786796906020910) (lf 9003002015344788996178) (lf 1187857)) (node (lf 3154485265) (lf 8265006131814288850990) (lf 3154485265) (lf 3154485265)) (node (lf 134704470319253) (lf 122610312052828) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792889672658288700) (lf 846758097833099284) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159251) (lf 123158389555296) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 1008926171620704346) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855819) (lf 6051162634893771505672) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522845) (lf 891802890870915108) (lf 3522845) (lf 3522845))) (node (node (lf 1319063) (lf 8265123208911926280208) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 1098955282677751820) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852597349) (lf 1098986070345678856) (lf 7852597349) (lf 7852597349)) (node (lf 3342675) (lf 8117504234619358806058) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11342585993) (lf 878301993364799516) (lf 1098989372907094090) (lf 11342585993)) (node (lf 7046766601) (lf 837765192095219756) (lf 7046766601) (lf 7046766601)) (node (lf 1728595) (lf 122607492333618) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 990899679557025804) (lf 8121147447) (lf 8121147447))) (node (node (lf 936836693155217544) (lf 981891933365026870) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16308986035) (lf 7600923351756606799930) (lf 16308986035) (lf 16308986035)) (node (lf 9003002018649834291348) (lf 1099000917913403462) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105567) (lf 8560136008302017871892) (lf 2105567) (lf 2105567))) (node (node (lf 118757994446984) (lf 756683910557270032) (lf 118757994446984) (lf 118757994446984)) (node (lf 68723839311931) (lf 1004393985495842824) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 666607515399782408) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326247) (lf 7674737337554715590692) (lf 3326247) (lf 3326247))) (node (node (lf 4362346525) (lf 1008892084880769052) (lf 4362346525) (lf 4362346525)) (node (lf 7047094281) (lf 936830091722743828) (lf 7047094281) (lf 7047094281)) (node (lf 9076870068535266164902) (lf 8117513223126915891208) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408225) (lf 8117540267814424346674) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p32982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bda405c8430ded186640b86188b9f20342e747699016173a3b3c8110b9d1d9640785ce83b71d9c0ed47638eca076a3b0c76903b51d0e3b181da8e7f1d840ed405b8e86016a005c73f00151cee39d800a8e6f1cdc00547318e62002a1aec39b06b90d7e1cd835e8ab316642ac450b8b36142a287c59b0a1d14362cd850c8a23166c288444d8b3a1132208c3bd082110561de8414881f0ef42074495877e12522d7c5970b5d16ae2cb85aa8b5b165c2d651bf840e46fa8e4c283237146de14291b687970f041e543b784360eda8c1c227230545762d1915ca30f0f1c8c351598c2e45628a5c21722950b6606b82d8a287195c8a151338b4244ca888c3a722210b4e1d382d288bf169422f42a584520a92151c229054515862d08560883f0f1420f44598b4a116222bc5a508ad11762d2845c867b0e9419e4341874a0d021a1c3a5068512b61e384ac86ef0e8c1bb437187460dc21b7c3a306dd0976113825c84b3089c12c425f844e097a153c229054d12d61e384b4895f0f1c2574257844e095a1f5c3c307d5149e2d185268a4b168c29245238b46148a19dc3a506750cfe1d2833e861308ac18442a984520aa21f6c3c307d90fa61e183e887cb0f0c1f243e787860f9a259c3c70965147e2d1851e8a43168c29043b387420eca2dec59f0b7943de31290f68ad316842b445658b4215922b1c5a10ac5159e2d085668b77167c2dd45b98b3e16e22dfc59f0b7d46461e191c8a3030f1c8c0516d845245b22edc5db2321446e2d1911aa24b0e9489251d58c4e18ea8e9c0fd00ca096a3abc7fb0eae04ba8c9c15d232605e23f4c8070fd11e76416879ca3a3084407e51cf84260ed28e6d1531041472e2fd85f30d79472603685fd07d9471e06b80d30051471600a823aa387174c00e825aa3830e94344815b067d46fe2cb87230b5d46f68de84bb09923c228ded08b09863c2a258c3c709613eae7d584c31d8546ee1d380cf222146e601e823aa36f08942f9823b001a09728dac1ff06fa46ce0c281aea363130c846508f8986423a8d7c199019607e28d5c71f0b36469c24087ed0fde211441d87fd0fc646ac8a651ad830a166c8d384810fda1fbc422883b0eb21f8c0d791ab83a2143a8d4c71f0a6e15ec8ca8201101206bc3afc7b90ebd469e0c486cd090215628d2c21102ed16ce2cb85b2879700fc1e551a38b46167c2a751a18be6183a8cfc6230bb946761d2815b0675466e2cb871f229a46663529197900220ae416882aa32b165c100857b0b5d2c0e7889097097a4242258c657096128661e383c109f528365818a19141a0dec50051938b4643e48c1868f0a4912c609184b096072c0c555837d153946462e9801d04b90dce1d18372a31f07740f38176a31b07940f98176a31745f48c4c20903ce071a8c3c119096546168bf918380c209728c0c5a10b4612b28bfc5fb0bee1c52179c22305e545f6104817696070e041c38b02a2f70f1c08c84b0a2f30f1c25847478ff61d1a8bbc21102fd45d60ad8340a2e70f0c2f883e8a2e341cc83f8445211145be11385f304b10dd61d18374a2db027415342d7874e0b5a8b5c3a1041a0eca14dc221010a0a6a8b4c2d322cf18ac2ee5165a12a0fe483643b78e5e0eda8b1c225067e097a8b0c0e701d235928afc7030df21b0a8aec15d0a45456e1d186490c9a0dda8acc22101160a7a8abc1dd03ce05fa8aac109006e130c88e9115025d454e3fd8756a2a3012c11d514f8ba21b5287cc5fd21f10b66384870504aa0b628a6c5370b5d452e06780faa2931c741d85147842e0ed28a2c0ff0ea51e461e185a50b460fb20c0c08b053903fe419879081f303fc0f080f882fb05f40ef8180a287048c25a4335873a0cd28a0c02921fa0c1419f513f808608ea3c4c8450f1144f63ff875b90761d6a89dc15d02fd08ee112823a84b7089c12d50f9844e43e289cc3a10e520eda89bc3a1076d44d60c3855a88b7169406d845aa2671b3c24f8564a2631ed4402c807100944be0208113005107362d083a30da61c520e5c1cb03ba0732896c5e104691d163b688350e891b1607980808d831b1437d86c0a25708240bd5129817e06cc0dc81f8a24f06ec07880bea24b1a4c0b3833ea24705bc0b481f8a24318d43178714a23f130c0848130a23b178c11b511b8d26059c29151198402076c2d78761108a1ff288bc131222b1dc43aac8190ea91f063e088330e91444e0f081df05ae1c2c1a051118c4e0b5a887c091017d17062cf85c0a21b1ac435c87149dbb0c641858edc8227045408981f8a2171e44419881c88b718b422d42d5874e0b52884c5a50c5a117a883c15b02ed1dfe2d2845a8e831d043bf4815903a1eee41987c08e671ccc3dd478190661e023edc15d03f11e8e3a087a28e731ce43ed47358e6a20523cac7390f2944163e188250fb11de63bc88350f251f1e41a877885a30e9c168473d8e7a1f1a3c1c779106a1e0a881c4e922011dde4198776a2030f041e547519006206c3a850ff82c2059401450fd82c6057c01450fb82b2055c01443b587420ed287cc06d04b943de2d0846f0832116a87ac7a5108a20da879d0150972404a878c227003a174c12f50ef87f6413a119c21d046543b611385d10606097a875c06500d207e2874d0e921d600b40188e08a1d743a46bd80351ab943a60178033006e357a873c2070761) (ReplayFast.packedGroup 6 0x1d4c09747e783ce15a23e7c0bb04160722375c0c70fce1f843e787fd089a1bac96552d984260eca96bc19b0da61592944c71b25114b5606580cd0051083e393820ea5a706340c592d180f601dc01452cf830a1b2c1ae5277843649da966c71b0ade16c2107c20f0b794b2e10284690b654b263408155066d48c61c68297246147ee2be838523f54b1e963827f04e63d92963cdc704ea365a962d0fd00520be419f52c389a2149a897c091045244ba960c5770aea2d3a89ec201030e15c489e85aea57f06a40d58e1aa57b1cb495752bba5722b242b88a02a57315bc2be89fca56f026415352b582ce149a959c6c923e5048633e86a6823b048408e81f8a563126428f52af842e44da956c6fd226d4aae1ca916aa553063c1c981c2a54f0e8c0c781f8a54b063c1ba52a38a924402950c6d10bb94a3e0a18178a42b164490a928f00514a7e31680db08b949fe0aa927ea53b0244152529b854a025404880faa53327942328b3a939b11a423189cca52f035c12882d6827304e40a38028a52b00e405f52938932148a941c62d25054a4636486e0a4d749ac0d748038f9e200a947c18b027a0712946c1670a494a2e0ae8524a51316bc8b486dea3e71c6c8f95287a38e0b5a93ed27d09321c0c2b25285878e0f142b1528381b60b5a940c18f038d44b62c881e702b2055c8f39215225949fe3408334a4fb12642b18523083a43fa93dc45b22da46b2939c41d0332159a8a6d14d02fe05f40a390faa29b01e403e90fb229a00a290cc41924e51f3690c87cca4f306540fc52778e5e16fa93ac5410a4949ce37c86fd24e3159c937c1e90efd49b68fc81b0a4d71d743d451fb830a1b2c8fd81b0a4d301048875267808202fa932c39b0f4a1cfc1ae815105e20cfa931c1e90acd498612382d305a21c2c0f78340a4bf454c3c2525d8932446a92dc5fd00da0faa8d6c0db2359439e873828aa45b083c91652418746490292cc03b00be00a292bd1690b5d49560f480fca4a7056c0bd525189e64402873c0fd05260334305825f0bba1a34873524f8fca2002926c7ef0ffd492e105807b0052062c09a81c2a493057429351478e5a451a917c185245d491e0c5818d005149160c981f8a45f0e1491752438d161c52920c6d106e648fe3288714a47b1cd43b6523b8f6a20142d952398e621dac11b523783fa48d48bac38522e948d62be871b0b6148ce3828374a4630614917c6cb06bd48b639585bea457189c067863b244203f2914c2b91c8d1f6e2d187daa44f1cac8aa52258e5a18ea3dfc7bf1005488e09f8135005148861439110a43f0a5c1af521da1ee106406c80d50ac6486e2508028a4331f9428852178a8a44ea0ebc0c103ae478a90ac0bd029a0712909c2a705a1484603f82112406483e0f78176a41b08542de520b81921132904c6d30ad1481e2979205879e1a040aa8510a2eb1b2c2be871b22e9480e03f9201842203da8ffc15b067d0c1e3688306a3fb033407e430783260c1c1bb51fb8dc247e63af8840a3ef018412d51f58c4a034407d842d0efd47ce8ba85b0a3e317cc12d5155841e45528f7c62501a218ec8cd845ca3db06442b351eb898642028f4c1870aee156e364855aa3cf08240a181c4a3cb066c3698566a3c70d7c14a82d4a3c3033c16a513da27a06c28efc0cf235d477689885b08f0f086423c85be8e9f1e1c3a751db879e10128ecc05f0101475e0c386c9090215628d7c62705a946b631682d4a35715242de51a78be6460a8cdc5f10c1d464e3648558a30b07bc0bf51758dc245a640f87fe876f0e841db51558b1e16fa8a6c13902f54526106913680bf017402f81f88e771cec3b25141842644da0edc1db101d44d6312845ca25b02d4014482d8d9220b2894d10f017e034c16851278c4e0b4a88ec7ab101144662ba91aca227010489450e7874a450276ec59722312c0e1139192909f19f48d5484d8a6e466a425c3a522e921261d39168908f089c8c24845a37a2c0a421c71f229920ee2d091ae907316648d3483587324522419c21d22a9060630b8180905b166489a482583c6444a40dc0372239201e10e912c8ff700e489346c580721b123f8c3171db908be10e822e853f088414f429d84420a7220bc3bd082d16c62cb85b0866f0e7419b4245843e0912120c21f0481090e10f824288270ef42094333873a0cca1adc39b06b50b261cf82c8846b087411a4231843a08c211bc21d046d0bd611182f48f730e6487343b187320ec2249c3bf09250f761dd83dc891f0efc2474497877e125a248c3bf0921156e2cc855a8ec31ee43b047b78f721eda3d5c7b90f551e7e3dc879e83b7201c0ed475d900e1d723e8c8070fa11eb640387f080171eb400547758f5a1dd23ccc7ad0f311cee3fd873a8ff31fec3fc474d8ff61d323eec7fb0fb9186640d861880b7206c02d47cf90361f3a3dfc81b0f7d1e2e40d878a8fcb20b43f247bd905a1ef240fc83b10711fbe41d87ee8f4f20ec3d3478790761e1a405c84510151cfe422873e8fdb21143f647e1908a1f823e5c8450f951e9642287a48f3721143cd48199032207a3fbc8190fed1e8640c87a08feb20943fa47c3904a1f0a3c7c8250f1d1d2e412874a8fa720d43e9478d906a1e323b4c8330ed11cc641987308fab20cc3ea46f790961bda40bc84f0ded204642386f6901f213437b480d9092)) (q (ReplayFast.packedGroup 6 0x32a462ecc9117932df41d383a1055a2f223b7d32116fa08b43b793470bc62eec6658ce7061e0c543268c6b192232a45f78c7104ca00dc62e82b125ca1dcc8a9812f096e12f466986b70ced31760808cbe983b098c5be476f8ede33845dd8b7d04c60e941d383a118d631c415582c3178329045408a7d0c1a2f045454bc985860eac540478f8d3e19a23b7cbbb16fa099c3b78807046200dc5f78c6b061a4d0a3b7cbbb0ed61dbc3b687770f1e1cd45be85e904ce31ac638860716fa17a413382ab05860bbc1208bc1868e32425cec0870aa610525bed35326922f245be931d173a0aac5d64b9d85724d225becb9d16fa30749a78bc126922e742f0823717922f043b9874d16fa2e7460e8cb917762e0462e80a9015a039c662843319b6069c5f7817307ea334a5e4cb9d16fa30745e48cb8985f09d41194bc196fa2e749a48035183a2f0465c8bbb179310dc1f88cc497832df45ce9349006a307421e842f17820fc45e44bdb896e041c0974b9d973a4d24617803517b52e7667c8b7d173a4bd41308c2f269208bc63d8bdb97b610f46704c7b985e4c7463d8085269200d467c87730e9a02a40738d25085e338267ccc2f26920aac9ab4b9d985e33846178d0f16fa307467c8b9d08624d52687cc2f173a4d346178bdb26b62e749a8935d18f6185c687842719c14d769ad934900620e8c1d382a9010609cc5f2c0e117ca08ca9add349185e0acc9abd31d18f54d366178b7d183a33e49a4822d269a4d1a9aac3f31a494d466178bdb26922e740188237185e2df460e8cf90ed61eec670842f084e34946878445010e104a9a5c0e101514d269a5935516fa4d249a89353170200b45dd5353985e1c4c3809352a6a310f45be9349185e30749a8534b985e2df49ab935b087a4d2c670535b887a30a29a8d35119c14d5e9ab8c2f0e261c0498e935318e14d5e6178b7d183a4d549a4935719c233e45ce8bdb085e109c07082af010a34946878c67088a185c9acc7490f76104a9abcc2f0e261c049a9934b16f94d5661787130e0230a49a9c42f0c754d465c0934f87f232e29a6c3f3085e3492881c64b22f134ee2739100985f0e945be83a722de0a1c0f881e3185e05da61dc4770b7d30be1d28b7d074e45bc1438c3b17024d3461785e3074a2df41d3916f04c200c411a8c2f18761dcc3a6803116fa307465c8d3b07e6331421b8bbb01c231740544c3b874a2df41d3916f0be6097c006910303e2078c143817e985f2df41d283a70be6097c006916f050e0a1460e8c2f16f230a488183f718754d361d28b7d074e45bc0f881e3050e17cc12f800d269a440c0bf534d96fa0e941d3916f050a30a46488ce71a760c54640831b19520eac1d183a1263a2a641a98c709a770aac98e8c70997f04241d183a526420c243268d3a98bb02140438c7118ba32fa9a5cc1d19724d241fc8b80a6930a0c97a534799c21784614534594820b94523534398e20ac4654533f903219a2997d23d0c0d319e04280a898bb0e8c1d3809d0551316630b841298a30ae41194c45820e4c5260ec3a5074e2ea62fe806d04bd2df66288b7d183a2ea401a932e97534cfc62e8c51087a109c5d48c59010e319c62287730e9a4d0607380a8988b2ea46338c44a67f10bc628533d810e4cc299dc5132673018c1f553378116185c20a5335810e02b2999c4b7025d4cc63b9874d01594cbe21e8ba8a65b10f40e2532b8c9619da993c037025d4c861d183a5189b048c32b8308989301248814c4596fa307411782711891310e1178be58e9602a25bec3a307422df40218c6b18864c9c11d828926564c845f28311062e31146268353055a2a62995d32716fa010c11d8289189207c40f183ab189a4ca618b8176a64f2df43898701264b10dc31d532393820b7c5705321824e4c660f881e302ed31ae1d183a726312df65be8ba918cf4c741578c4296fb2ea45be831717ca00cc18c8c6b06163114624932726464c9463385df26414c969928b7ca6434c843ab5323863231ac18b8c4903e2078c1d283a115562a3c34f834918ce4c8c523532796fa0c64380870f0d7a4c9618b81f103c631448a89323851205da990c4b718a24c7e025910096fb2ea41d181e303d60e84626931f16fa0c745f281c3034a27d44fb837f14052df65d48c4d263e31240f181eb07422df45f281c3034a0eac4fb4b7d98d63124380870f008e2df463386bd0d3e4c825becba9263e31240fa81e3074208ec1448b7d01ee0eac0708986a6430e8c1d0814114194c7e15a8c43263b0e8c1d382a28eaf19040838757068e4c723cbc641020e4c7c3abc2f30eae1e5a98fc349263b04bc8e68668a63711ec07d474b8e961dba98cc09105514c5e01b9315825e445440353138212178c988c037261f04bc88a8234a5f307c40f192f8a61b05cc145530b8a2645ea984c5130be20faa983c6450222124a982c4e707954c0e11b8669260320643b852ff89e64bf60249100a5f7190433452f9a2020f2c0248176a5ef05240bd52f5874a0e9c0308256a5e711cc96e513588ea44d2978c39b0d96202a976c5d107d24bb2977c229044e0b4a4e3d2ef08d2118c4e352ef93ba119459752ed8952149a975c72d228148fe32a923ea5d31b2c37052e7860204943258324a5cb00dc11752e38e561e1a970c67d0a661a9296fc21908fa4b7639585c0a5b7) (ReplayFast.packedGroup 6 0x168c2d285e90bce2f9c8c88bf68d7716a42178c0507e22fdc4ed83ff16ed173e2d185a1099e305215ec2bd17da173c5c68b9515fa4dfc2d486ff0e1a1aec6a6937f26d6154c20083f51722276c678536b8b3e168c2d08b5d0a5e2d526a6c59f0b421694698855316ba2cdc231842f1a352e565f682bd0b9e2e349bf85a926d6353434e85a9172a276c67a842f26df0fc468d4d4d8b3e168c2d08d4d1a7e154c29d853316a54dae34b859f0b4613a42a74b8d8b522e3457e8d08971b10041fa8b8d13b633b257ec4e91819173e5f682bd15fa173a62dc5a30b4a17a42f38c5b232233b257ec5a9198633ac57e869f192900262a983bd173a1f1439e87390eca002424a4ce58b4616942f485e7169331548c88cbc95fb33ac6728ccf097e154c37f870d0d7a2bf239bc3bd157e044439b4afd8b4205245a445cf97da0af42d486ff0e1a1aec6618ceb19ae131434e938118aa173c62a81f30b461c342d08b4912aa13d48a18c8506862bf41968c948b9f17a410f869d098a177c1de8553199e4dac9a8936f0c7a173a9c0ccd70b4616948c883f51979318e2d185a518c6464467a537d8b461694636919119fd4dbe2cf85a508162cec2b8814314454d462d185a126dd356e2b7866c97db2fb466f85a909d2350c20083f51a4f2e6c4ed8cf6981b1bfc3868d2697db4bf466f4beb8b4616942f485e7144f31948c88cf6857b16a415e8beb25fa337c6618a27181a356c25c8cd726fa05cc5f68b85005a4df4043935101594df618e9377857230b29a8c7490e9a1eec3b98b9d0b8a0c746168c5104ee32526add181199d30368c08c0c944f330c8c08a27181b154c6674a278b4202840f281ed1ab630345134d5b8b3e16845a3819f0afa2d2a606c31b03912fb62cf85a10af62b1a5f5cbf317d30f2c8c642bd814216a40f281ed057a30445fe81c51ab6021c25b8beb0faa30345f1803526a21dcc3a680ad03562fcc5f684db061e302455f8be8981b2fac3ea84b703e607941898be9157e3024268817a97d719d42d0876b26a22f8c18c8bed17d606ac5f984db09ce302460685530d4628da9a8c5e1006a08da6adc2bd1ab5473613b88069ab7356c15d8bec9ab70c6415c8be2957f154c99042bd89e60af418e8c2c857b13ac26f84f3057a337c2cf85a30b42335c6678cc30aa62b1c2978abe857b0af418d8cac9aa31a94415880c9a8f18fc8e6911e943f154c50f83cf145d34e62d085a5088a154c50f47378e721cda688d1970d5533ee02a87308e871f943a14ce589a64daa3c8c0630f213056257801122012f7626d918093b7168c2d293668b5316a45ee843d19c916a62d48ce513b607cc2d181e50b4a305426d84e709e634e46a381790a064d9c67d4c15a6ee35449be8d11230234e46ad92fd1829356e05081e503da168409381a7038a154c2608a268b5316a49bb8d509a4f1af48d145a99a4e00cc2d48c149a4f356c9a885a999ca4df468889db00924dfc69c855322021bfc2cf870d0b4213a46a386bb0b5214cc5ae45a98b5210bc693537f89ba4daa9a8cc150996339460a937d1a2207cc0f2935102f6463469c937b899e0f2a5a5c59f0b4228b45a58571169d14262d085a50a0f027420f444b8a12141c225844903b54de600b80bea6e7168c2d09368a39b47343354a33867e0d0417d8a25849e17724edd3770b3e168c2d08d51144a2d4c4ed8a310aee2d6a4edc9db03da28ca512c9db03da2894519d1e70176271c9bd4a259aa24dcc2d185a11465276e2cf85a30b4228949bb8d5113b62d4c9bc936b1a72154c688937d884e33929bcd18d079633924edcd510b4616842d2856d0af62cb451793790176276c233937b886e349a9bcc5a31aa215b42d0857b145e07940f681c5027e44046725377887233929bac1410b2528969bb85a10b462d042cf8b4303ca07b46a88571144a4dd49bc8d110aa634e49b5843703894de621193758b46167c5a185a526ea2c9a9bbc5a30b4a2c9c2cf8b4308664dd62318d2694672d5c2b88a32a6e7168c2d0856f0afa28ba4e3c59f0b4a168c4e3537188f618ea5cac1f30b3e168c0f28b950a6614ec29c8b43029205e25cacd47172a0ffc68d842f19ad4dbe08c84b4a6db168c2d081010212041c5e88bb10cae12d29b5c5a30b424daa8c0c64b23014dae08c84aea6d30f1c8a14bc3978646445d5536780c60f9a9b2c71b0dc94d8e2b78a26a6c31b4c0cd8374a44f11dc913535f844e0894146535d8b2e15e43318843232e1a9a9adc4db07954d5e39286c2a28b041c320812f228a0bd29aac351054d4d4e02c8242a6a3021c08481a70aa604c43a987bb0faa10543b1c5cd0929016e02d8762a69f029c20884670b0148f691e8232a69b021c054533f832215a22e7d33f0b9d4d1e2a88496a56b1a4c95a4cc5806a00c46b44bef8b8e08da120cc290ede2df46408bbb17de31ac01b810718e24d1c66282c304814d262f18641046a0bcc07f876a998b2df41328c90848333143b582350b8e170c1798779048133163bb80ff19894d1e3b78c8116fa0cb46484cdb99b631c29a1c1f103c605ea990c1110c8a1252692c32d0699343e3db883099f30bd43cc876696f309ac5bc4cdb85862df2669c38b153d332e2a98494998b09042e582f298f70e5c18f476f8ede31ec6144cbf8e621d4a65cc777048531ee98e8c710616))) (q (q (ReplayFast.packedGroup 6 0xa0601b9117046909e65bf805b05022d2461685e1056209e401b8b65199e042498742b18c021aec0b982b096ff139c3008b7f25fa1aea5bfc4e7024e2fa25a4c601057a049c5bf842900b64724158428188520a045a491c904fe2e125a4c31d16fd0a061408b49024e2dfc13a8c2c9693180415a8b4917652dfe2738be8850309dc1408c2d260a2dea5bbcba7034e30f25b6c71f22792d261308275227e309257ec283010110a62148c548ec7154c3b18b9c885310bc02d83f118bd0cbe1fa805a85630fe45c24279896e0ac48c0827900b6333c2608cdf07e22e42158c2b1045a09e409385a30b4233ac2618ccf078e450c19242b184f230b462a91c9185d09e609384b717d1016e13c832f1692012c88082b10bbe4df45a4860104f20cbc15e812700b62db2158cafd16920f045bb937d085212dc3008279065e0af4158805b16fe00bc0979153104219a434f8c1e96ef09e41978b4915fa016c30082bd024e2db60f981e509ce05e257ec279065e4c7c5a4432f8b4616945bb427984f20cbc02d8b7f0c0210045b6427980b62dfc01882790bc2180425b840118c62d2427486bb05624c3a197c05b16fe09e43008bc30d760cbc57e840118c52bf611686ff03ca13ac60f9137052629ac18d83ab15f92f0e0938bc3096e2fa45a44bc380b62dfc13c82b100624c525a4c5a30b4a2d22197c5a30b4a0cbc8c88cbd0c020ad45e186bb096e01048804b6d981a318a197c6010d760ad45e18041065e31525b2c4d123010ac60848107056232b432b8b6c95fb168c2d28afc96234454993405b93b6016c677842f1979016e4ed805b07f632f49828c62887708dc094c77322a604a2158c5a30b42040408484b5195906f60de926680b7016c2e9937d0852276c15844298b46168431f8641195a450c5b642b1856230c410e8c5700c24df42ef805b0baa174c2e8843b0c0210a45b282b50d762f0c01d9351162232b467683bf0ed2185c63a80910052040408b8c4f16d92d961588c3126fa177c0938037183e1a7c13b8235064a1dc49b98819018632b2214c5df0ed610a401b823504ee307a3c8c6050cd110a640e85df0c021aec01d8cbd183e1a7c334832f896e4402158d1c918ad016e3c88c5700b630c414191511979016e02d8b6d183e09dc2f0821d26e632b41df8791087618045b28c75197a2f9c5e1842919da185c19786bb062a4df431f8769061a1dac65782b104612f9e3c88cbd00b62db460f82770bc24dcc656860117ce00d411a87730ee2454c40c870718c64c141e5937d096e1a7c5f64b6580b62db43c88c5700c2089c3008b65056a1aec5e1803b022e024401483c119792d963c88cbd065f016c5b69373195a307c01b82770bc208d43b991530e0e318c3c8832f260a18fc9be4707821212f4097432f878209dc2f08037046a1dc440c9373195a315c11385dd0c9a4df434f80c3898619a202dc79118ae01840388b650e2207dc0f985950e1a088c1788c1f067e097412f8261050630c416a85e10a1233b41de8c4726fa1c1c0838037046a1dac3b980ff22a61d345f58cad0c8a0bcc17a8c4f065e2f0c15c80870e6202b405481850346030c02d4c4f8122312e07f935505e91c1e1788601056a1aec5e1831b01221c1c0f68373054d311e62b82830e221bfc300865b064a0c8409382b5178602440de929501e618ea5f5d33323012e3616a825e96db168c2d28c4696cb168c2d28b6d23222d925c4d30104692bf66579191189d10ee2f385e90c022bf46318b89056a2f0c6438cad171a12e45f5843b19c92e362f485e7190e32b460f860117120af45c682770d760ad45e180410b86172c672842918b649449be8c4b103a208c3ea8775046a000c24a855308762faa643c60117121aec9bf8ce4988f321c8c88c46971307cc0f28afd024e05ea57ecafd185e2e22656c5a30b4a31848c88cf0971332b45c48601062a1aea656c601195a1aec0a48c0c995b2bf4617c12723192bf65c493730bce276c678817315fa32b461781090bd2307c09791531042312c9be930519c9312e2e185cb0f1d30be6178037171930be2f485e713b6315c141915119c92e262f485e70bca07cc386833f18962bf46178c5719ae00dc0178b8d17120a0c8c14c2f8bca30ba66bcc4b15fa07cc386833f0bce17a42f2918d13b6315c643918304c20a0c5c68c45195b12dc1e58ce4989717a42f385e50c02049c15a8bc302e62dfc61783ff189633925bfc5a30b4a2e248c88b7e989710c46774c2f8b4616941f24c1f8b46169464c919118952f0e2d185a517852e362d185a51719305621e8c2c979b346c1f88cf4962316842d28093083d0af6588843f05792c961fa8cd696230af415a8439177d0af615a82bd16222e8c21b8c0496230c7460a83170b521c1c37f81e503da1c345e68437062232cc6968c9d06e60ed435e86d90d3e2c44567837b16492f365df842f179930565ec84371a450af623087110dfe18ea15ac2bd0a122f9c2138bf318e6109c2118cc9084e108c21580a103ca07b46168cdf062e32b40e482b50356039c05081f703ca03ec4b14bed8c7e19a25f3c0350b520af42d085a505722e543b9874d0846109c20f8083268233225cac0350bc20ae46174b918866332215ec2bd0dfe1c44219863a971b17a42f38b77983e464461842bd857a1aee35d8bf295fb) (ReplayFast.packedGroup 6 0x297652e82db05ba29aaa1bc2e11509500ea018a50a86b264c1728a8aa68b4d144c853ffa7fe0b7c56f54338a9a4d5aa18c5330f9950be1e687bf02ba151c292542d88c62b5aa15c463154150a623d91d2a84f49d4552542583220712a11c37f0d96198c36f540f8b4e503c23182e1154150862318a68a83f4a74a0ec2a5012a480aa0dc0dd03f150661008966a4eb057493a54178e3e4e7aa0ac4631311504e04a82a494cb504c53282dd05b629d2532cae305ce2992a09ca8d14aa0b8455654118ad2079c293540f9506118c544540d81921f360aa87cca8171b240c386df23f347e40d74a5d95b20b9c52e5409871248ea530ca6105b65022530cadf05ce298292bd25725d1502616e8a708f9b0f3c34087cc94c7298c17382db15c1298e53182dd14e5501e23f92b4a80b294c55582e11515500e54482e115510a060848280a80342741f890729f2b50047ca4fb588c629227cacf9504c63ed28e9d1f723a5500613a826d1e8d4ffe4df93fd85ba26929fdcaa127f30b9454153f7951a4fd61728aaca68b2aa41728a8892eb0d8415149738cfe4bc2171c2e312e625d417382db133525d64c382e1130125ce171897112e60b744ba42e3a68a0ba417682e315014d169a282eb05be29629f9c2f722494d9692b9364a7e305542874f599eb20abc71c53ef903e4d9274ace930d3e3a529f6d3ed1c4a0aac71f53ed85720abc7a553eb855e38a29f4c71b0af216ba9f3c5830b711f363e6844ca7cb0adc15d8e32a7c715f41c59130a7c316342dc53df97ce10fc3c353dd848e0a329edcf7505563f428eec72323ba1ee28b2d1651bb14f661fc8f72a7af14ec9eac46324754f4e1b481f8a7a3047c0fc478385864d4c3c18180a79f059c1a053cd9ac239141fc8e4c997332e43b551ab8b1a46aa9e5c6fd22814f26234871f040a14ec2d987518ea203aa9a9c5eb26a54f1e27e854ea14f0fdc853478d8f1a1db411953c583fe4f0e1c58834a7831fbc3d853bf85ee29129dec59123cd319e01a874b18cd02ae01a80ab0e971d2c119526d830e49b494853bb97d228029dcc2f124fd46a60c291a8a74715249d1536ba75e01b49b553b786c20c929dac06904b94ece9d98dc704da36b29d9c27f04d63e8a928c27b04d23642755c2c31d553e667c892511f3106de04781b6a7630fe471553af80da096a9cec0d327394eb61d88d0f0d554eae33f8f86a42707a490982d0a75301ac28c83eaa6f300349bc41b7836e02fa121c783048548ee103923aa74f0c3c19f53a58a8a4a2a3dfd3a514911e6e3df85b2866f209c418879b0f6e0cdc0e883b0a4270d9404c9212a74b0f3c52653a38b1a086a9d0c207271d4e7e100938ea73b0244168539b879e14429ccc2070a7648ea9cbc1ef01ed44c68df91310f7148ee391923b0f714e5600f80bea727047425a539182920ca29c7c53b1a2334442d9538d848e212a057c67f0d5502ae057800101554e2e0319172a713084407d5387a32e16ca9c2c18f06e54e0e06782d0a703291c52a837f148932fe65f8130a6fb07740f480f6a6df018c1f4536b8c5a32ba227c44f195d4d7653a838d13d94d56098800701594d460838278a683202c41386a6a667026415253158316049239bc2230e6d1e3e2ef878e9f0f1c647c352b38ade4aca375c4650dd5311601b8c44a25b077c896530f88f647d2427c531109d211e97a8846a61700dc11a4b7f89822dfa980c54b25ed4b062b892c0a5db084c0bb51d78aea475a421c597108542ae14390aaa59f1cb489b424d82c6093291ac385259d485e269930a9a9b080491a4221842a485a0c0c2210301206e10e881a8f731c8c3dc4c2f807a3532236c46d185d4b1e09382bca26b034489a528f9fc20b0c7da528d83ba07a407d527987e23dca928c3fb07e23e0a916c8c108c6233a44fc89f05ba0b84449489f913e0b6c45e51e3802600548cf432f89860cba8a1d2c704e209f46d451178d264a32855c6b7234117b62f685ef0e2934961328d249f0f14dc9ae4e018b0a48b26f1c091011a0b526b9c5b1100611326a6c2890475351e0c8856493bf277c23484651669277e4ef8463139134c6104928e9a371c2c3828659233d342668483ff07e2378a684d0ab07e63802672c6cf19c933d603583e699df37641f9906c99db079c0ef81c499cb0644252858b0ac9335e00c816125d9332e2c8858b096532be2fa83e8995b019c0fc424d849a0d02644c27b258d321e2328b1498eb31d407480e71ae531d66fb80e11d1d316e63a8c8707f2316a643cc751baa0fc46ee4c759ba2316c1ff906898c73e541f98f8698b7316c8434c5f820e0a0262dc3ff07e641c2627c5a501a207e250fc531143d311e2cb859b16b130be2c18419183f48642df81dd03c2159c382877e8437086c39785bc981b193433b4beb81220a9a41dc21110764b442d0927897d31ca48a04be7843211f407d4bd58cea1b025e6c209242201fc05b80b121f605da5e1c18303d2478a5c8c201035d2c9610284672599287e38f8120865f00dc6a342798c820bca02dc05b03ca07b43008279164a2f745c8832f17aa34c415a81270872071430082b51a86069c2d185a10b4a4dbc2108a1f1a112e4602d83f504f22c9402d83cd08622f325bfc10919952c9613c8b2500b52d963ea8492969304240838c888563168c2d0864b0969)) (q (ReplayFast.packedGroup 6 0x4fec468541f88d25052a07c6230c4a1c2c356815d0a82514c292919f2803006c1f453fba2865194a524a87954a26341728a86a353188c31293cb035a189c3859403037e3ed4a0093fb235247dc42554018c4606b4313870b0d5a1504a298a9f117a467a7dad40f1f694fee31391190c46189430d88c5153e5194a4c51a982b6189c9e581ad05c608440a48176a2332a9452682e1150d235e06484630f99233e0ad91ff02ee0c4414948b9829205f2198c07f288106fe29d94390d5a512a0d6c627035a08540df88d311aa0cc4a1a940508fa01fc8e881ef02ee04dc0a292d4837f06b431381bf0a524b7c1db8539150906fe31181ad042a189c38283311172233c97192df08fa01fca0f854501f247440f481ef019a032c0bb8127026e06fc0a2858311ae097c1458225062e4b541ba88bf118e21e445b88bb1196233433f837d2231235e311870b232e50fc8ff92c52892235c17882f7117e21e445d81ff28d1233e19881ad0c461894313861b0e162a149d28d0f11a252941a388cf0cc64fda687c70b232e50fc8a188bf233d2f3623b85c0919f233c468caa1130e119446248cf8e42529433f86a7105e1fa446793fb05ca515c54348cf9312515c4c648c595022a84552940d151d22e60d682150c46189431386fd05c650dc30792df08fa151494d83e50f1201ec0b983cb047622e445a8677181a175c2ec831f244e4f7c1cb830725a922e63318a64916b5004844478981f210f462d4331876e06b69e5833115962aec29a8627280a50d4311944d11aa234c0d68d0f140106b65558723040e01fc10888d511a61c2c2bd91950ffe1d6ca1f81ac86634f2c4628539279623143138331119e23449a28aa928061e2468789fe8f131c2c311944b287e2a541a3867f106a2b32198d3cb118a189c1988789068e0eac8d48141117222dc45a94a5179a52628d4c2070e3e189c38591a90bae1764a1f89f3294a52642bd9195042201fc3ff875b035b06b4148828b0c6608e48e881ef25aa525609b8176a353188c313870b2286523454f821100fe056c8cb91ff02ee467c17b812710f246a445d47898c4e4f2c4628331040e1e240a088b9292a175c2ec94a9179a529433f8f8727ed52a63138207293219fc7c38a64a92b05049e586230c4e450c54f807f28f951eea3d817c9173050410486230c4e1c2c0ad943f02ee450c03f8a9e8f13189c19882070e3e1e24a4a88b8a93329f41708a42a683089c112828a953f2a7c2ee889f11612a7e45982e1112922e631188d7140615ec898837906fa524454f47898e16056c8cb943f067e52648cf82f7101221e445c87b706fa1ee2198c71f0b2e188c312861b0e1622f445f8aa10bba50fc547867f26820d24523833113ee525c0a08bcd1532261ca4987fd25e22ab2198c70b117a188c45f85dd287e2a3c540862515420324556867f0e3e186c2cb8a81073e46543fe880b0f1220043f2857b0e0a198ca3786c915322a9c17f819b06ee0a54152809d059215a4198847f094a143c55253418e1622f431188bf0bba50fc2cb861b2952525c5568663268152a638588bd0c4622fc2ee943f13ee0804a4a8aaca94f129432c54a594fa528e1728982a927081423385b2918b189c55c9437150a14ec55186232892231c462870b287e2a4c1a38d0f29262af2687c141179920d60ff838b106a343ca3054a18cc651ba9a0c71915022a64547839f0d9619fc9a051438c46189c8a194a105ca22c2a50c6230c4e450c8cf949f85ca22caa1bd43714952a165518a8505ca262a9fbd3f71329524638282ff292122e645c88bb233d14361e7850ca93b077c291549ba27e08ec01e80f8a933188ca24919f232a21e20b1c33f067a058c12d533386e24ccc1b95497831e0e4ca405495a9263e1c33f8a8f27c627caa1bd4371545524e55193e313f15246a408371032e0a92a47c1ef01f9523645b88b5233d522e0f780faa9130f1c1e285611199235e46b88d90bb9521e23d80f8a86b50d45555485a7c62652a41c2e513e15206382837306ea08ac17f82a50046467aa3fc25f051551f60be917d28f705742a741ad84221c4c38287110dfa45fc12f806502b2480c0fc81770142060c09381aca8f3082c06880bb28ef11c407d5475893e10642b05473831e0e4c17b8372a8e316440e55197844e08ac19e46a9a32e1aa2a37d2f10d960e1441b86dea8db166c8eb86c90fde2042a35d2d503f151a62bf9235070a06149354eeb9dd23bac2da8ee6a8cf18a42ee5465840e5192337c66f0a961afaa32c723068e14c42d9927f10011ab62a086aca8c70bfc1b954618e32198c353545fa8a61772a2ec42f1dc1516e24f8d46a8b316343c353a5a74a4dbc110545782aa4e6a93fc82b24fe196c09042fb848e0bec19e54438dfa1c2ca215455917a22fc2ee41658a46147c0b283e8a8a70f1c1e1851ea8a308aca27c3c70cae1772a26c8d311aa1772460c8c111861772a25c8cf11a21772a24c8c5118e1772a23c2fb067d02be1a380aea88b160c2b054438ce21af293fc68102aa1c1438587e50f3a49faa20c15b22ed50fe17d91fea87b0c0c1b9543ba8722b2c2978ac2a87314ec2998ac0a70708a41139382a4ff143c93f847f05e21962374c5310b6620043ce882b259209b405746ad89364572354c6ad0dd21aa28a1c85710aa1772644cc892285) (ReplayFast.packedGroup 6 0x489c5328663116a19dc326915b18f511e6464847911a310fc971447988f203e2464c1ad028e1bf431386230c1e4abc53188c9047600f489f863101f1233e23d91d09193188c3138625028e186c3858a610a76233c49283e5119223448fb86311f2a3ed452c8a6902da235c1a08a6692cb02640fc4925828e189431388cf0c460844492847b01fa1e2406683e8924b503c3138211028e0f2c318929b27b5233e530942105b60b22464ca6d05b62b6a462d17f04bd210e87d949500510d6e1858376835b1bf48a081470e16189c31181ad06b6269c4219197118a0b7446448c58c461c2c8cb8627028e2314464d1431181231638591970c46051c16f8863118350fc2ee48439086189c37e91410c46189430d88c107320bac16e88c50e42265c8a1899d10b2268433f85dd0b3a14cc0aa945724fe1fac3f0880d0f3e209c19a812105e2196c68d89a90d9251844d1849f133d230631386250c3623044cd8ad115ae2b6c23280c72861230610a86250dfa186c1cf82df136e26ac4dd80c90cfe14cc3e684610b8216fc4e18549244e160c38c89b912ce51b44de48438c46189438593a486b706b410a87130e0a1c44385807f06b64484467435b8e0a1c4c388870b035a11f403f86270c46085407e80cd04be448414842c9a85a2b7a126c463122d06b631186270dfa45040a3870b049a269c0d69143059250fc8cb85dc8593051c37e91410c4e09344d3835b0c4e525c0a386fd228206b44d282c90c4e051c46488c515c6281456c892523510b263139497028e1bf48a091430c46189438582c91086231446f85dd0d5a23044b948438292189ca4b81470dfa45048a186230c4a1c2c42182290bba1ab4460897305d626a44b289a10a624f8a4b9c71f13362b5c5688a0515b62b74063839d0661210e3139497028e1c1487f8a8306ee065c8c7929500fa01e49f6822500510d6e318861b028e1bf48a08627049a269c0d689a5108625cc1ad48438e3e165c46488c513362b8c5688ad515b2081433f92f10af21ff442148c991920bac1038a9e9193266c5718ad111922b624b9c2090282051c37e91410c4e450c38f85970c4a186c2c891ab06f225cc462899b15ae237c5718ad115aa44b433f92f102f61ff4294949292e7051c31391430e3e165c31186250e0a186c8f182eb040e0ec44d48997133225cc3d751e393362b5c46f8ae308ce1774817945b0ade2b728d5c2090282462c0e3807d00f2062c0c68029044a08ac18f514391c20bac42d4a838c46051c11582ff061617748f18a828593188c31386fd2282051c38294912902065c1528371059208ac46288e10bb90d6e0a386270dfa45041ad89a6953f26a44cb93ab133d0d6e37e9141072e189c151835b059208141d6899a934b269417593fe86b71bf48a083970c4e0a8c0a3871f05920d6c462c2eb0f170d1c4cb435b93362b8c5028ad5014a47ea164c14705920ab415d8e3f087a3f02164cfbf055e395421e9002835b188c31381470e160b7c16e886327fe270c43085dd287e26ac0d68a9f12cd06b633f8625136e032438f85970c46218443185dd073e189c382861b118a525c4da82970d961bdc408878b0f4e0b241ad835f065a073c0c493ab137a06b44dc4a9f828e0b7c16e8625136e032438f862310c2218c2ee89c3073e189c3858925153e26d48d49143137146a62be871f0cc614dc8ca87ff103e1b928a1c71f0d5a23044dd89bd066314c40aa8a8a849b188c312870b042201fc8a191ff0662233c126815b28a245cc0bb85270292153a8a1c6230c4e1894385847b00fe08448e881ef019a45dc0bb825f028a052409b8291051645cc112854f0a4e0f1c96a511983ba495287fc027004a0c1c8cf4fb59f220ae41558e8f253a3f7276eced51dae1a7c7674d0f8c4a1c4c388870b233e43fc66b946a95c3161c2b049258c460de41c0838d124e249458294910bb92b0e0ef948a953f15f41c6923121ea4ba24d3ca9f134e0bac5704a9f85be0b744e048c183362302545c571030e3b72543c3c725ae255a541c023017e4fb2464c205275523161c18305136923062c391329007010c887430587260c12337c30b05250c1617f9384835b1624a2d41478e16051c31181ad0c1a50cc3378147035a1834a218147035a183438586fd0d86151c2948be90c461894313861b1182200c18288c911ae084403f88cf291919bea21944a860b188c8a19454835b188c0a386270dfa1c2c5f48305035a19bca1b41ad8c4e051c5f4862505c6188c18288d328063ed4108861b0e1614d454181ad118a05742a3928b26de05fa0d6c61b0e16291c5208a49285e081c39181ac9507084431186fd0e16056c8e083410c9a474c31986bc91a7153496f48c5a2322314a4c82e1040e1c8c3408a830b66493ca2b48c9919623248cf4803916622c48cf4305953e51520dfc463079e06b640185b2828f189c30d870b035a06fc54588d311aa18948cf8ab30d5a2b0c9e59435280a051c54b830525be2b2c29788d6860b14a42a488d71595051e03f8211233e1c2c0ad88cf23fe05dc3198305028e4b548e841bf835a1bf40df8215235506fe0d6940f235206fc317807f150d2316550846311892a1e311862507ca23463188788837f188c31281ad281e1c2c0df93cb0c4e4d14a0f8d0f11a1200e401920a91a3189c54386250c36)))) (q (q (q (ReplayFast.packedGroup 6 0x1dd431f85df17be00dc3c847d38b3a16643e944d989b2461a67ec32d04f130fe2cc859b0c7e123a60ccc1919991e463c888069833165c0b985470a8215145f88c9309861a7c5a64bdf82e62fc25d0c08d01261dfa3ebc27726151f4e043841088d733a461f8c1929822e841ff83f307fa356467e8d4b0be2344c006804507d62f7c28980e31a7a11ac24884c108723552235c59d0b2e1f5c3e9846aa98330fc60c803f1a2552fe0d38580892316642cd81090921344e2ce85990b2e10f48808bdf0872109c25b8d551a26069c04385810fe710443dd87f2987f33a402494c11a2653343a494cb1ab231246a594bf07de10f48808ba119fa2f7c26e94c5010e0a2461f82b901ce00d405454cd8b3a16643dd8411010e10f45ef54cb99d201241fd910109d2352aa64c1190051531e2a28b2ca98b17c499c860f29871a1c8ae54c1884e33a2a5fc3fd19d231246a542f38c8a0bcaa40c5472901477610391dc95fb00f40308afca97b0e943448714a977189ca0854b580da52d2a5cc2150b7552de30485dc9eb33d6415c82ab1c9d43ae875825e9f9f3f3c7eb83f91b694f666cd93d91ef552d62fe83e8a9671a3c29254b186ce0a9aa57c627295b44443c6c78d05a54c0e2f19302a4d70614935922ea957005c069825d222152a6329864f0e29529634587150ca6149a177c2b905dd1e3606982a688f345cc2f8847900da4442177c78d05dd52862f9825ca1eb43d41af549988ee18eaa4bc6490c8e1c52a4ac1fd071a02940d854758d9e51d2a48c6c90ae61b6a0a5c13b0296471a651c373024a1b4c36884ac9943328c65081f8a26f1a1434185dc8e5f1ca48a4421984321cbc89b538d8d124e32a47c4730c4a5236395863aa91707140508240a9031a1c292547b8bf21c52a38d1010881269692d82d70c5a2692a35c7270a9a16f209fc13f026a0e9c8e381f9031a488a84ed2ef0052471c03082d6a11f42748478f0e9f47098c1388fa28037004c00d8080a8d319dc19254658282072aa2fd0c921ca154c8704129806e04a411a545b8bae17649738028a8031754a0054598a5a250a9cdc67d0a664e6aa2ac5d108f15126040805d00c61172a23c3eb00ce1dfaa20c063010150fe0fe838d014a49b202dc05b0b5150e610a854d286f1c9c2e054118c1a1d16392863a8267038415c874500e904b6099800302592bfe1e194109423284457f8385162d50ce2bd856d142950c66339018865f178c197484f8ada213aa17c68d288d0bee34682faa41718849054cd78d16335aa16c68d287d0c1636883048d5b1a2c35653cf8d264f3a9d7c5fd275d112e2ce844a99f3088c67c527da50a49f2925c07724954876942921ca6d70fbc83845f78bee4daaa15c14909fd50867d682651eed50462fa85dca81f41a41fa9086a19b018c657425b80c2096a6fac1a70262001c0534d099a12433485083f91be95016a158aa884b317dc12c5403948e294c1a38a429507144c0924a0b94162a0a52bca5720954fee103820113d94f7e523923b14a131660458c58897b12f426390dea79743ec8d247458e8a08ba9d6c34b06922a3a12dc5f704b54e9680d84c32025375e6c18ddf0986375a335c63f0cd5296e16e8a5a989f268488c80fd189e11e29d0d2490a9d4e7e6da8fd107fe3f5a9cbcdc9209e0ffc823538f859a0a929c2d0fb02fd3a8632b8ea0988702141598c42a4ff07fc5335257844a08e40145255a8f605da633d01107e24032199c67f066528ce8cb8a32944b465c0b393cf288e2892587c2b318cd282e587837f0716282a587cb0f06fa28f28fcc6cb030a47e4370511d9a9a4474917524f8d5a1504a2f51fb8e3e14c49c38a1ea3c7198c29b8579251146a672d80e11b81456e02c8244a287053c0e5491f829e51c2436c86d123e0b9447650ff90e223bc1728920a15f40c434e9032a14740b47f3d0d50d3e434a7edc2070b653ed6149828d00f2097a3a8c7510b61344638f867d0a623442750c1230965380e0a0917c9bef0e2c533c67f068e299a68dc2051a35379639093a09a371c7c234938e9a1f1c7c231939e99df0e2c53349cf88c6273a643cc87137d31ee26e865896031c14385941095bf15f492b479b85060d02202c79b08092b7601b8f0a953f1c841d84a83942e2c041c28b2287db17d41f64a6d81a21162533c7212759297e066806e935726ac52f83ff07e2379252fce0307e642ba52bd04f080237224ddccef210526ae6fb90d307f2428a4d4c2190b8126962fa83e49347077c9cb49a183be523a4cdc99b1342256a4cdc53b13352686297894c933714cc4a548c58e261c1438886fd118925ce01c8080924b023c04681f8835b189c0d648c99d420abc7f3478992f6118c4bb4787887216fa23cc06707d106b60d684790dfa450417144798c4e06b43c4807b047601dc0a3847905ba0b9c1d482110dfa298c312872114b632bc318929b0f0e03b421e93db08c64f7c5304787a536189452d859d112e22648cf81470dfa186c94680fb01964b54687830714be295c33e83cf1192118c5309459244e1e1c5328a5d13d615aca5048c99fb60abc7424789842206b423d80fd019a188c312860f195e1e2223cc62708f21bf4464892501da4f7a492c1ad08f201ec11d8077119208440a386250c4611f496f8caf0c1e4a3494d854902e60f2c1db8a6314ba) (ReplayFast.packedGroup 6 0x165c59a846112661dfc2cd8b530fb2146c1ef8951078e1e4423585950bba126c3298b4712b22b845ae87250c1a1c54a5e8a7b074e2df457d823f15d12b862cc85970b362d4c24d8c07168d25665ef842519c524ce2cc859716e11f662cb85990b3a2cd42cd8b53078e1ae423087d908ba1c2c94547d98b2e16644a8859b16a61ae40f794b30fb2149235cc59d0b32166c2cb84610d7224cc4ac8b53166a302c23086b9126616742cc859712b22cd42cd8b5315c211ac4ae83e1181e1dfc0f481e101aa2cac25b8c191826440402284390389304e6098ccc983316642cb895112a6488a5e9c4b71a6e130c5e94b718b3a189459a4b2b8b32165c51a84b716be164c2bf8c8292bb115c22c870b03de149a4accb2b12661ae42cd859712b230641e38c1f16b625745b84c1f8b36165c23084570a262d6a60cc959165624cc35c859708c22e6458083c3181e257459f4c1389862fc25ccc59b0b2e2d6a4accb2b15c212dc49986b908c22e644ac854f0c4a1dfc22b81e901b215a41f587030df217c435e49598d722e64230846b12662b8459586630b2e2c041e18c0f12b22cfa607c625165525662a38958973311843c886b912662b8459584b71732302e2898bf4973311845cc8bf58c4a115a5ccc5970b36153c25891c115f2496c5cc85f1191a32941968c6897330fac03390f696eb115c22c870524c52d3e2b085630e0a49ba595c59d0b2e24cc2cd8b2f08d62b8459e86630a8e2cea585c19b24112b86499859b0b2e2c2c57089330b2e15045a74ae1926616642cb8b2b181624cc595859d0b2e306423086b912662cac2cb8ae10efe115c0f483c30a262cfc2b18b098b0e24fa570c6b916561c14584849915c12c26382870b0d7224cc59586f10dda165c49f894128ce12942b0933f0ad219642b58a2903360bc45849235070a1e9441b86e096e31294a334b2b9266166c2cb8b0b9686166c2cb893308c21ae42ce8b2f08b62b9c2cc8b530f22288c3bf845701aa03641f585f10b0e479458582a918fa0a5c5604a238b36165c4a4859d165e16645a9894b0e0a519c24f8ae092672cac2a2846b1266160c2cc859b16aa16345a0866316ad24ce2a28b990d72118460f854508d616742cd8a230b3a166c4998b308f8716742cc87c2967f115c3bf851307be07a4367856896032c0422b46cf8d9e177259cc6250efd1ae62ce859b0d722fd420c8b391662165c597846b1666198c5114b398b36165c2ce8b2f16571184a1c4a238a922c9a499c66316651ae65fa84190b3a118462986b90a7a150c5958b3f126615fc7008a229267314c2ce8bf508321ae42a189330a7a2cac609842b08d616545b88c0f1a661cac59c46b99826314c5fa8419085611ac2ce85950b2e24bc59d853f0d722ca45ba8b711672320e6998c0f898633746248c0e96730f1459c4b758b3a165c5fa841918a62cec29f8b2918261ae449783c508d6165425f84cb16ea2dac6668b398abe129459c4c5397ea165c2ce84190a8a11ac59e8597083216743318c198a822ca25fac42b173215145fa4c138f22109c6714bf58b32165c2158b9917ea302e2a08b4697eb165c2cc846b17ea2d74603c66316bd2fee068845c97eb10ac2a38b9896eb0f2c6248b75180e0fcc2898bf497bf353c2658bd399c64bf46094b998b32166c2cb846116a61cac5c5c2150b7d2dce38584510a4d2ce62f685dc966f17bc3ecc68b0bb91f0e59b866316711e463e1846b0b32166c2cb846116e61f6421f842d19ba0fc41ff8cbb17060f0c01c806317a61e44666851317324cec9b385d50bea1dfc04680290a9212845a9479187fe2e0c1f88cbb17be1e445c54bd3896e12fc5cc8ccc978b010c05f47d996e61f0c23587d917a612dc5de8cc10fa61f243ba83ff17060fc465d8c1917892f4e23087c30fb211045b9846b177a33043e987c50e7230fc1ff8ccd170613345cc8bcf87e232ea5cccc531717306461547d988d61f0c5b98b8b177a0fc465d87d90feb0ffc5c147d9885633742cc85971732333461f87df0fb21dd43fa85810356069c6558bf1062e2f165ca8c2a973316642cd85970a264d9c20c8b410a922d4a5c5c42b19ba132c25f8bf1199a0fc41ff8cbb1706485c2e8933a96e71f0c1fd8cd48f8711ac2cc859707f610f421c84270f862f4c6a08d070fa61f1439c87f707fe2e4c1e584b70b0230fc0d38d2f09ba302a3e1c7c3096e0f2c2358b7309960ffc5e24b7387fe2e623e1c46b08c21f0c1e58b8b07fe2dca5c5c3cb179e1f4c1ff8b8a979f0f2c3e287f707fe2e641e585990b2e16040d38bc5a5fa2dd23e1c5990b2e13a426787c30fb230fc5e78d331a06301c3e98baf834e1f143fb85808f8716742cc859b0b2e1f0c5fd8bc50822320c0418baf054a0a9c22d91e5166a14f45964bfb8fea1f0c2cc85970fa6342ca5f8bfa99271f744104c838b3a16640458617082d314e99d85130ba217f4258917b22f2314c6418bf10202099c01b9349065a324a60cc5df08c2324c34f827d1a263064303881301fe1f5469e8ccd2676144c2e885fd096245e46298c83020233f269ec5990b3618fc261849717e204441888c829833018c2f283eb26763062689cc930c02344c666863f187e1f5440e878e9a27166c2cb933b0a2617d4a468b4297bf12dc31f8c3f0faa20743c78c928f2330fc3ea881d0fbe)) (q (ReplayFast.packedGroup 6 0x19c2308b4f16ea134426d85f1047d150e012859b0b2e006c5a185990b0e2d4a012c0250b1a150c00d85990b3611b45a045438a8a11b4012854308c217042c681df01be019c2ca86250d7224ec33b4543804a019c230854309c624ca2a1c01b0b3211842a289a908da274a012c4611715006e2cd80250036150c2cc846d16ad00962a1846d00491bc61a38834804b019c25b80250d2e19dc60685430036165423091550de208542e085290fea1894a4b47f58dea16642cd83a1074a2df45b38b1b15ee0cb441a46f18b32166c2368a2e8ddb19243258d468a87006c2cd85970b322d4c0128697096e019c33b86490c9610642b481e921ed0ec60fa845c83b3066c3698372804b00942cd801b0b2e150c5188c4716b615fc1d881d90716473c58e41d98036009462385970b36150c518806716b615fc4a586711292519c2cc8b530cb61bc40ec81d30dda118436f883f0eba10640d8877f01a2039c4ee43b18b36165c0338b5b0cb61bc40ec81d30dda0de418786df238220fc4208af90eba1edc0d883b1163a2b04a4a92bd13b90ec605081d30dda166c2cb83b101ce0d144ee8a7901a2480a2a1c0250b2e006c2cd8c4708c205043978b1d0a860e4c560927b05ba2b9a2a1c2090b32165c2cd8b530322162c0e3402588da006c2cc859b08c22b8200dc4b700ce1654230802503c207bc0fa80d100361fd45b485c10a861894a4b867696d3019c2cc85950b2e11844a9895116ba1894a4b893b0d6e17741ef8b73084e115a49dc6870a4612cc00891010c4a118411f87e70c1a51223fac025096e07d42ca80670c4a525c34b867688ab1fd4671401b804a07d42ca806708aa525c06884b708c2106422b83c307be24ec2a38687165608fc00d87e6927712dc292c67700cd115601281ef096e019c385862908aa149429383c70c9624ec35b8b2b16e524ee385802503de115429380670c9612dc33b40259276009222cc5d90ced00962308b6b16d200943bf84590a8a16642cb895115fd00961e28b6908c22dac25b8b6f0966144c012946708b92dce5e78ce296df2dac2a28b690b2e16644a8846102ba2dcc22e83df14452da65b58b6f00ce192c32685990b2a165c2a2815d16e6525c1d28b7d16ce2bec1968b6896df118459c4b6b80ce24ec5b7870b16d62dc6325915c96d71c2ca298b6b28cd2dbe49d80670b2a11843bf845d0d720f7c5118b6b8b32165c230893312a12cae88080130bb9288e1e285dc92771184312893a8d73525c325864703e2148a11fccd507f6338a033c4610d7208fc03393e70e56019a228c5d10baa0f7c228446b832a00a2033c23f0d7216742cd859700ce2cbc497893108d621b634787918f2217723ecc7d907de0ff45c347d999e60fcc5c9446b8d72165c2ce806708d6166c9458b2e8f2312943ec446b8b2e1674033892f0b362cbc35c879108d621b43ecc68b02c91e4611f86b90f221a3c2f88d450fb20ff45cf83cb007e161c94981e724f921b62cb859d00ce24c449785dc88d70fa4006936f047e1ae424c91010fcd1146a33845d03de52cc2ee406788a208fc03384a509320f1c35c846108d6135488084190026519c22b44d599aa0fbc65d446b847e106403383df08a208fc2528499078e118423591010026519c367877f03d210e42b3446b88c2116c03383e107be114428d823f094e0f1c3ec84d508d618943bf80d101aa2dac2ca85970036183c975807d10da00a226ac7d908c2116c03383df08a2146c11f83c70d7216542cb8b6f0c4a1dfc0f080d1259e21b4367912080371c94306871500361b3a033c23f0d72106451180670fb217c499c87e680cf08fc20c8a230d721e4423084d51a8a17c40334a2388c22fd226ac23f0832114423083ef07fa288c5ba8b8709aa0f2a511c23f0832166c2cb894908a21e442308b2b00cf0fac00680672202288c3bf4b2b878e18a42f883e30efe2e7c06a83cb007e486a228c23f083211423f3ccd508d70ff45c144518b36165c228823f0d7211ac2308b990fce15a40f4877f0e161bf45118b430cc61afc62347e788c208fc5a7859b0b2e11444a4894b0f2211ac38286cf08ae17c45e985871685114611f86b908c21094595870b0e0a11443f385229657118411f8b2b03de24ea595c4610d72109411f85230e061f0c49dc4190efd1f0e0f484530ad11096290851f03de1c2c22e423f88d61ae411f87c30b32165c5af893b0b362d4c4a8859d166a254c230814909f213ec595803f084a25745b8877f03c2034406a914d28812dc62cc85970b362d4c385915c96571ae4235823f0f8616642cb8b5f1276052435c823f09f613e421287c30b32165c11f86b90b362d4c2ce8b3508c22cac291870b0efe07840bc4b2b8b2e1f0c2cc859b02ba2d4a49dc5990b2e166c5a98b470cc6530c5ae47c38b32166c23087c312762b86a1c8b549277166c2cc87c316ae118435c846b0cc629ec5a047c3847e1ae4235846112762b843e18ae9842a4bca570d4370d0e527249dc93b0d72118411f852303be4b7249dc6b9047e118437d85c103be14841e185b90d1e1a2c2c685991276177253dc58d29711f663c88ce2847f08fc35c84610fb224ce10a85c08fb31cac11fc3c708d616742cc859b0b2e2d4c59a89510fb20f7c499823f03ea17742cc85950b2e2b84a5489598e4a2d7211fc59d0b32) (ReplayFast.packedGroup 6 0xc8237ac60d26ad1bb61d2815f27a21ae6344833e8d6b0be419d464da48e070a323c647263a317463846478c8e32a498e8c7103e2078c32682ab265230a2326c3a719524c7466d8b7d0c8e2e041358a41047a07c40f193290515191e98e8cdb18e22df41d283a70742191c6178c2904c60aac5e046478c9a32a498e8cdb18e22df41d283a70d6a0abc53e86b919220c2c32346b98c9a2df411e828c8d6b2df411e828d0ede32046708b7d0e020e9438783a70632324435e8ce7065a1a7c569464d96fa3384136931d19b631c41d3864d177644fc61482ab148119365be8ce104da4c7466d8c71074e0abc5204647865a3202315c6b70c1d1706310940c8b77011c11d40e38b82038c61e862b0b52142467b83f30b7518ae2e083f107fe349a2e0cd23085e337a2ddcc2f173514262d185a505b1038e66f843d19be16940718b9b0c5614242e0938b19ee109c2dd8bd91a1a07dc0f28461088a039c07d85a51311142666f8509084e3432284c0e31736337c4ed8cf70a12178c6ab842f260a348c1f78d428a132f640718b9b19be00d431582330ee61d343238509096e0f2a323c08713b633dc6088c4926fe350c69a85030152037c4e385bb885e348a284c5bb2621038e5ec86471aae178c3268d0d04e6337c2848c7908422c3c0718d228c9b191c6ab85e317b209cc04380350c562f92323cbd9006a18ac10e80e10c9a33dc1dd86b51a1a021c66f80a90c8e1d2439885bb25fe304235ac42719bd19361398647006a18ac2d185a5232231943268d0d0a1231e416182428c9b337c04383bd0786038432380350c5608745ee8d3501521d2439885bb0222304415a8c8b09e617c43268b2a8c8f168c2d2805100a6289a315c2b917b210f466f45c38bc62e2433545bb8212041c2dd45c184ea16a22ddcc8b26e634d22dcc71b26c9165608484c30a8718fc24a4243810a150c2e285c304860a722a1c2330a4a1dac2e487810539149665c823289b708540bd44d9a75e036ca5a44d58afa080494444998ae620e2235c7ef0fc508fe1d3862b0e29019e8cf863a804b0c6c0bd401b8b3616642ce801b004a08fca638025047e15140334455861e4492033c461004a160c22a823f0036019ca1c92770b3616745898b270a521bd45988215244e16fc5998a1d0df60e2c378857f15da32dc0ad93a688ab08fc2a4802485b317c41f2423f804a019c230823f08aa160c2dd85b903ba1c9c16c864b09b619da22ac067047e009400d859d0b32166c2308b2d08aa13b410a85c1286e1bec5b8867688ab1184a5c802485b3159437c85b8808b066423540258b36165c2ce801b165e011411f854105b2166c2cb859d00362cbc022823f0a2e14a4a5a80251442019c37a8b2908aa1adc59d884b25d62bbc58a86f11679115600d82d9008a11549b785d100ce19dc00d80450b2e167411f859b0a8e2cba022c461093244041e5804501f2006c24c9101008a16742cb8b29004a28844e58439167a2ac42bf80a517ad12662cb801b0b3a24c4497859b165e166459a806709ce13b41e4879124fa1a3c0f3929285b316742cb801b126224bc2cd8b2f0b322cd416c823f0fb20f2c43692b085b3165c00d859d0b362cbc03382d90a82151c33b42d98b2e16742cd8b2f0b322cd4324864b0c8e149c0f3856509c619c49d0423f80361f9c11f938b09a9009600d859d0b32165c59a858b004907260ae820902f100960128067003616742cc8597166a072458382d90726072a16cc6d303220c6c18a83728393165c2ce801b00ce166459a819105b20c6c0e487cf041a272c58a8b3d06fe039c5db42d9841207120e9c31906260dca012c067003616742cc8597166a1bb40c88931125e166c59780b5017a1774558842d23da158c8f28499094e0a9c33b80290e5e0b6458a82dd15c9006e230801b03a6009403392190b0e1096392867683a710940e944518a92118453d41d383a6165c2cc801b08a225442cd8b530df64a2c1ef924e88a3165c2cc859b16a615040e9c1d30d2e009429244258e56006a0e9c025003611840e9801b0b32165c4ac41d383a61bec2a2815d042a52e40bd84d922b9074e2cc859b0b2e2d4c3938b54804b006c395802500ce192c00d86fb0b32166c2cb8b5322ba165c01285990036019c2cd8b530dea074c35a872d16422d7c5ae85290a822d1ca168afb0de20d1c51a9461060a20c458687b706fe2a7a012c0670c96006c37e86f908c2106422b87c30efd006e0338461003600942a184250c92192c2ca895d08a21f0c59c445180ce16642cb84508b2b019c2128025003616642cb841908a319cc5a344258b2a150c012801b00ce165c23084250d721144271893f28ce106459f445188c2150c21286b90b2a009400d85971612114235cc3c7078a0f0c580445188a21772212c5950a86009400d80670b32165c2308953168e254426b84e3084a0f7c2ee459580ce150c3fa83df004a165c2cc859512a2006c5a386730d711fd62cc801b0b2e00942ca8b4700ce19cc01285430b2a166400d8597168e25444a9806708c2519c22e81ef0bba1a3c96194b28d73254c2ee45958a86009400d80670b2e118420c8b4f16ea0f1c325849907be24fc57f86cf24e1150e2a1801b004a165c2cd8b431292252c2cc8b530b2a51d42ee45958b32165c2cd8b53083216642cb859b16a6))) (q (q (ReplayFast.packedGroup 6 0x207c60f88831832248ca0888a1117d307e102871b0b621ffc3ad83c5078e0e34a4a943f1656060c48e86c70ad130662c58591123a2464331949098270f1c29d852f12463046518891a9143218c17488a0981f218c60689270b06247491388830ad611dc45f943f0e3250e44914c0da44e11dc01183c1002a0f1405f84409817052427b4c07a56624722c2c58517812f762c58bc08c5b18b45ee4be7920e1b24585891c97cb24745e0888297bf0f3c903852f0dd52f761e183c501b6117a43fc3c1202d216e43f82ed05c2216a43fc85305ca22622d6cbc3173e16b45e9887f17ba2f7c2a78bce97bf2f7c5e78be50282462a5f2c01d002a2f94306808102e602ec0e54be58782426c5f281730d812f961e083c7211a130c7864bdf87820f0c0a081cb179e1adc837909907e210dc8424bdd878e28c42eb867707860f1c95a8027041205040e3818f06120c8a5ecc3c714612f4e1e385350a7214b44ad8a3112952f3e1e0909290ff2f0443f89530ae6257a43fcbc10af215b44ab45ad97862e7c4468bcf178622345cf8bd310a211a4102853507860f141e385ad0ffa2f648688d1d216e432c852887f17ea22125eccbc3111a2e7c5e98851040a14d423485ad0ffa0f041e183c5078e424c846906f20f6336443f846f110921fe446859707860f141e383cf0892222495a854710fe223c9d0871f0cfe1c0c40585610aaa222a5e9c88d078644d44428463179e11ec5e94bd78e064e825e9c3c121092f3e2bc889097871cac10a8c3a978306449424bbb87f241ba5dbcbb710ae0b7442d4bb785d6527a5cfc887172751948b5891917262e6e17588c6973311bc22b4b938176219a5c3c0db22112dc61ba86f922912d561048141038d2d3e17b86b8968323ec95a893891833bd477e85531df1058e344833d2396058a0c5c18b027704ec0e342c980c6276c16483a7163a2d5c5c388c10e4a1c545aa8b4123760784040803b169d2cfe9fd92b28f6325c45238a5113d2295410187b091830b245c38b1d16e22d5c97780630786230406791bb167e43e2460c2c9170e2c745ab83c302ba23040f081752222148c2fe90f9224a195c97785dc97134f947b64b878bf229749b790f925052e061bf86cb1785230658e82c917024a0c5ab90f907be4bbc1e188c097030b2403183e9296a1744a578063010200f401d82c916ae057458e8b7102f6150433b8b79a76e0ca2587cb0f12f52dce10492a696ab43e452e8b1d16e22d5c9778b5496e3449c26cc4d905a92d5626c90f902ce2d54153836b067d2dbe4fb82ed12c52dae104942496d311bca5a4b6786fe478a5adcccb03892d5e92d928326cd2d5603183c3001e2cfca204b5382ba05ea5a7c15d0a8e05ea59fc3a7042201ec59f87da96834a0c65782d6967f02649624b3d86721ae2164c2c9165f4bac1714b13a95212ca535d19b0c7529762fc86932671296623d9224859311ec10891f5163a2cbc31d872b244a29741088b13275e29ac52c8b3d05920b6ca024b3da3723e5252cca7114b229cc534853b08c63ec4161929b1fb929ae03183e90ba24d9c58e863b0e5648942a083cb084a2cf45388a7314ea29ac534866308c6422259ed1b915c929765978a5d163a2cee23e948c94bb29745978b1d26e12cce1bf92e8966314ec302840495db15048ae4a5d84222c4c5988a5d2802298e068947694bb4ebc5898b2f16621bec1d4807b04220f0c31c80fb1586034406592d526ce335c59991b914ca2cec8ae81730a822b9433b83cb15da29743e185790756298a59dc4a7093a107c2c99470966708449d78b13165e2cc431c80fb0786018c0658ac3251a488c92581c506f215ac1d491b914ca1644531c3a915ca05ec5768a5d0a52081c2dc866314c52cc689f80ed0e021bec03d821113b6018c1e1842d14f250049b383e902ba1f6c2e889250052044c08e811f22ba1504a344b2f9626466a596c26314952cae2be820123e52ca62fc868726712c4e23d8b12964f17342474b218c4235ca52eca5d14952c4e3928b1d0c764e2c0688a7904222c4a58ec62521992c6e108930e962b1fd40bd4b13885a03ea3d8c57d27860e2c9f787b094c7298c5294b0f85d629c2586c92528352bb65308a50876b2bb41da4b098b261cba583c2cb248a0a9a4e0c38712dd25f64e0897d05ce264a19cc33927a52c06325842495ff3db415c8e6e95f7163427b4af99bc64a5257bc209027e05ea577cf11098a3c32573c3190d812b96572827d15cd2b965778ae51e912bbe1348ae695db078416b4ae795ca3d141368f6495cb09d47d14a238c96288a570c6fb0e1618ea569c2a70546025416b4ac1887e071a53dc43f1cf90fb631283ec94f3034431284750efd28c60ae86870a8e148a225c39f0896482a517c0b31585289e2a494b8943b056c9da49c784ba45bc03282d493530a1c8d391c10c1d26268a9812c92cb1a2442549598aee49b24a8c62507c211724a4d3430c8e052497c493f8b46490a49dc5d10c1d24be06788d1841602ec98d486da47e0c2241ac0cf11a22f9a418c38525d106560ca84a10ac50d8e1b183088feb00eca6447ef96f22df23f3c1e706e51ca639491ce86631c7c19847e38da2518a12cc25922de18ea3ecc2a9012a25923e1d3a51dc10bce08882f28f231784118476fa09e411c1f890428e5f107c220445988b2) (ReplayFast.packedGroup 6 0x218c2e985e3202a1e541188277284226a484a4795878e0f04845864505e2218c2e9876b0ee203fc40c82f30f1e0cb484a89a91f591dee10e881a8ecf0f041dc83c320da0f1483c83c721163ddc7f9877b212e1d9c3ca8f0a903700d404392388f2b0f0418683528ecf18fc2f1821d006e206c084876b0eea1f54249849507aa0f5c3b3840d881a1cc23bdc3c1061e0d4e45f90148003218c00e83c1002a0f141e38bcf122e0204130907921163ddc2a98353078e0f0484583c320da005400e88630102098425f84c1212e3c2c87983151fe600042f09095050e3eb4490832d0ef61e541794001878e0f04845801d002a218c04084bf212e130478583151fe6044487983c520f2154c130891b00020f1c1e0908b078a41e42a983c320da1914118876b0f761f5424b83cf0821246e00e801510c60f1c1e0908b078641b4040826104661dac3bb87d512423eb41438c790bce0c547f986450222246c491c3d7092d246e07f821d078e0f0484583c520f20ee432281110ed20bd4398861706a2021c48d492180b217ac122832d062a3fca48ec3c11815245e1e089171eed0d4e48c84f509ee0c5418d8ff320964c8432281110fbe1e643ba82f5045e0d441a9803512373f4c5f58e7c92330f141e3893d250a2f042b0894503ba1be42de8c3a922f2f3c43185d300fe241c48b860f181e0f0c89a83c120da09c43f3491790c601fc48380df0782245c48c8c7907e2178413b908301e639f4055857f115d2466431807f120e0f041e3909504ee302c452491787820f0c83649078782405247ccbe90189238696c80c4917f0f04406904a848700d41214883862e05f2431c3c1078626ec31b9164904b0de41d587290189203696c83ab01891f9e45383cf11451f4617b833d06761c0c3f346f58d121bd2393c72724191a0638186f90d7d16b62f5915a8a0b0f041e391bd212d11460ad8247233a20940bb83110515093648292b5129d0316062892682c711bc3d340c588a2248438d80c511062f6445088e1073e2e441268163178224742b785ad12321a045f289230a7e246c3e886db107e20143d685b10b56073c28285588fa316b448c8163018a220c1e083c70cb630f2340c71b0b2e0f041e3880f1016201441b85ab0db614a432d84f48b5b114449080c51106058c5e0891d0ade09345c8871b0b2e2f6445088e1073e16b4407880b100a1eb441b85b10b561b6c0e784bb0ab116b625b8451124203144418163178224742b7824d0e362f6433c87d10b561ffc40f86e106f216b20b1cb9108a2248438d8597018a220c5ec88a111c20e7c1e3856b0b16164448e8919101a306436d89230cb6218c3fe87ed1016304433c872511421a0424c88f9120e0bdc35e860d02c5218e2b58bd908a2248438d880d0db603144418591123209341e083c70b6216ac10284bb10c611ec840480d818a220c2c889190ad609345c8845112421c6c2cb8bd9114223841cf883f106e201440585ab0cf21f46294852b28a6246a126c4511242118412687a787860f145fa446d80fe03e2228c0c5244e220a062cbd9114223841cf8a8b12462f9438c8b9117322484062845110221e9c91888be88a316642ce891d08da245a062cb991242031448d844b82ba320a062c0c503a22f9c54589230e322e4445088e1073e2f645f283c7078a241c585891d0b3220343f2939a818b2f9c5ec83c7078a241c585891d0aee061c54589230e322f9445088e1073e2e442cc880f0f5a15642ad87d1102e2e6449080c50ec2304c48d946d0896114448c4c1382a2320a5f3cb991242301c48b4bd9878a0f1c3658be697332e4454589230e322f9445088e1073e0f141e38597040215f460985af0ffa201440792f117cd2e4645088e107860f1430d86211732245a545c0c518ba248438d8b9117b22474609853f12362284470839f1516055447c854b0d12212c37a91c2818b228447083c3078a03140648863122e32362388a6c97b32e442c3928503ba079c9804b9198ba24842be82010e36228400e83c10ba60f141e38919191a2c2c4838185070a1b2c5ec891b0a5616bc94487fd0ffe1e943ad923517220bc409384c32382404c12f88f9065a3eaa646c91918ba24841e3891d182215f4100871b0a56475c92685ae98bb11dca1c4c0787860f14312847308ad22864508c8d257a249c4418c07071a22fa603cc8d11424af44418835124208048ef8295124e0f141e38c5d223a241c5858c0698bb228495e8835124218b41264c47988e31744484c8d925e228697588a099170f0c1e385970b361674498892b0a8a307a641c3c3078e1514290452787860f1c4a791410df6149a44ec89d161622a2640c901256a252a63ec679101531e61e0909490a315ec2b68851178221aa638c205256514fe29f8c0e98d30f041e3814f09ed31961ca83b298bb257c2b8895698a745d46a64c47988e15dc2be8952988f22342b7888a987730ec2bf857d128130ee44385791119228631388a0983f05742904c0f8d0e514a5f2c3c3078e19fc33e88f9256a246a450c8630c5a245c607892108ce228410283c1117e249c38d8be50ffe207c60f8883178224742b7929106f230ec8424c3d829e13f261dc883086e450c2d64c1f8afa307a5f2cd4d259a2f92450c62d122e218c607892108ce08142b58433117e249c38d85b10ffe)) (q (ReplayFast.packedGroup 6 0x18141e083c308a2316c23085c110e201cc6f483cf0909170605683c5042229e488389311202176c2e091bb11dd11464558605003a00541e183c5010229e449883cf20420d2c95e80c483f70544446895b029202b42eb85d30e8207ec97580c503fe299c480910700fe1b720fdc741015a07ec108821302ea0314533890108a243fa3a0c60125d603142eb83c10ba60f0ca2582eb10e201fc23d8c5a87ab15041ea46dd90e20baca25415192be256c38c814907820f1c104858912a61664364859118d213f42e485410cb624444a581890dba181445592eb018a0dfc24292eb018a244433a80ad02a21a9c1a38901220e01fc438835d05ca23ba1aec247295d054633a8733015a20bc41387e90f4a202c9cd945706ba18840a8890105e223bc123833a8dbb257c38c89530b321b2410485c9122219d439980ad1aa21a94414881f02c624c431088ef11420dfc36e45898b122f02393d2ab018919d61e183c70cfa19fc64045c987264a02295c59b0b32251a25ec3c3078a3232241c2f706450bce1c291b2849b1c7c05683c3078e1a9c50f821b8cfe0932107c3c3078e236c95a88e6815b120c294821b015a0bcc29485c904361c9c4a0852d041d086e10d8741041d0bce2d382f31335121e2b882010e36502a179c20f0a56169c29480ad05e5083e2e4852907820f1c1078c0b1271086e1e385290b922472107c20f1112172429485d7078a0f1c25b85351296086c10a85bd018a51ac38b86f903fe25342b0894f0cee251c1c5857f0cc612f4a05420f8a5219d43ab85c9041e121c29685290b92083c3ab82f28ceb1d5c3a086748eaf17242948c688ceb19d4913894a8e8314cca2c4675927214dc4a645c98b9214bc33a85c907820f0c3a084330f4e24c41e7875707f641c23abc3c1078641a23a0c5011336183445585d70ba62fa4a25873f85ce0312399c399073e228447746af92a62c2c48846758b921634296853318ba250a2e4c4830cea252c2e489390a7231744a646758b9214d449c45c98b9214a405645e782920c7a2e4c58d1335155e2c8889089e308240e1849383ce05ea056c3c1078e19d40564489871a512a243cbd3127112160b18930890714a41ea440d921a2c2c4a343dd83fe061c0d743d587860f1c60f42f38a5e250211bc3d50d2e175c17982370b2219da11bc23707860f747c183c51f160f5434b82f30ad6196c17885d70cee13c4219858d063e3e443d38379088a24dc4988885040216e21eec2f300020f0421f82b91cf90f5e15582b91c910f4e0f6871485e7241c11b800107823ddc17983d706360adc82542f387820f1483c9093078e422c2a983d3078641b41ea801d0ba62afc48c87df09ee1d043cc892105e63eb419583471142097a1ebc3c1078e0f5c5e784c121150f561ea890687af0f0478543d5846e0004431802307820f0c1e3906d21163ddc088864507a60f54195832d1f5a176c14390950556179c2f08fd30c0e312c40943d587820f4c11b8f77078e422c1e1906d05e2218c17987930f8e1cd42d68fad07aa0a1c84a85e70bc2181a1eac8ad2382226a1e9c3c1046e09c47bb43d18d120cf21a9c8a111c908de43191c50506098461783c107860f1c836908b212a40547d685e700b208dc1898ff3065a0bcc3bc8244846f218c1e09015185e425484b86c10d3e08dc18b88be846f141450c89428003218c1e08001046e0a2484a901506a6425c360869f11a90d4e000831907820d4a17ac0330ead08de8e28000815b052427d4089868a236a02ad2eb0189002e0448cfa800300042b583b907820f0c1e283c719aa3344836907921163ddc17a84b7081a049c00585570902121c1e88e7d006a021c1e9877b046e405402b80550ee61d3405680a903fa1cfc3ac81af06f220321e9c8630bae0f042e985e10bc6425484b83150cee3fcc4d48c0f0d5e40547d6833d065a23f21e8c43f0001002e00083c11eee0f1c84583c520f20f0c83683d5087e39f401a800b0b8a17242e682370ed61ccc3ea8497000a0f4c1ee400b87823ddc00082f5081a10fc73e8035092608741e3908b078a41e41e1906d0772002c08884891fe60c5484b85e3046e1dac3dd876907a2105a1eac001081a124c1e08f7705ea12dc10e83c721160f1483c83c320da218c2eb83b90ba60f541e783d7090a120c3b384170f921cf43d187650bc2178c84a9097062a26a433b8ff3202a3eb434b8d248ecf0f041e29079077217143bd8a7a881b00041e08f77043a0f1c84583c520f20f0c83683b915ba3c2c0848493081a002c2e285cd046e1dac3ea89230e6110362eb82f5096e14141e08677181e0f1c845848111950f4e22284332105002e10e840d07a60f3c00587310fbe1dac3b3440d843a105c20687c90f8a0f5c3ba87390ecf2fbc24b449387820f1483c808714f5103600587c9082d0bd61e08795212e1d9c1788f770002218c2eb85d3081a178484a82f509e226a433b8fad0d5e405419e832d11f50bd61e383c12116044410e8add1e164b6c1e383c12116044432283c520f20f0c8368023077203fc3ea82f509260d441eb873101160a9c7e9440d878e0f048458767022219147bb821d078a41e41e1906d0772206c56e82370ed61f54990849307aa0f5c206876890370f043ca90970002175c27890150636412c41286768f2b0f043b382f11eee) (q (ReplayFast.packedGroup 6 0x40c14e82f382c624da14ec183020605444a281d7043619ec2c18957053a23d4450883508a10a762ce839b0c42203c3d688390433112c4a741d78ad615ec33d895e8207067c0a881030ad619ec61d41038eae0544081820103fe07f44a080c50432219a081c16319161d5c0a88929091a0e140c187190d9606141cd875911ca228417a861b0c3a0a743d5810303ae1d8214ec1830e3221044184103870a06143af87ab03620bcc91780850066040c157829d24be04ba17ac3850e321b2c0c2839b102e51bc3af87b70f5619840d882f3278a0bd491a47598d960e6c3108811103e20c23abc1510bae19dc0c183c1070a198c828819f06a201541d48396891b060c0a883c3078e123239dc62110161ff423185aa8b1312049f8448d8cfa19fc5a04183891a256c05683c5078e060c585891312c21c6c2c4858b111e08041c28ade8b1312344ad818312c205444a18579078e0f1405683c30ac22f5c5e7418382c624d4246895b02a2250c0568023078225542b6818312c21c6c36485891142031439d872f253a23543ab883f100a4654a49888f017621ca3abc48d12b61c6c3708379071a0e0c4478913031e2dc239dc163126a162445088f10c420e7c4aa89610d9212344ad871b030605444a1856d015a2f3c2cb83c3078e11842d593a118fa1ff22c4c961091a256c0a8894312aa15b405685b911a914362228588830712344ad8151128625542b68163126a02b42eb867712c2164c364873b10e6060c592894d10021ff424087e50fda15640ea850c8e7725840a8848d12b6250c2b680ad11aa16e40628395228d16e638d83890b7246fa357c3c1078e42020c1c3c3078e4ad448186c9091a256c0a889430ada058c49a8873164a1ff43f686af0ab2060c0c4891302820e4c104843f03851abe0b18935091a256c59287fd073a1b2438d814102c624d4246895b0b2e05444a180ad07820f0c1e283c70a0a1abc261907f20e61124405867927411abe0a88943015a14140b18935091a256c2cb83c107860f141e38589274219e440584491e09123633d858312aa112c246894c8cf74b8c606458987820f0c781448d82a2250c603893507820f0c1e38481079e41aa1eac3d9091a1cea1a4c6050692346a1aec7d5103a19aa10dc3c3078e19f410d41fb878a0f1c40592f10d921aba0a8c3c1078e05240a8854915f505460a881fb06ba01542c4862d07aa19ec2c4862d07aa0bac39f887310ca4f5c1a3885d0e83091c8ce82f7295d1cfe03f80cf119d19ee31685d70046174ca2688c327ae0d1c45b8247233a0bdc153926087ab081c38d83d5029202b41bc838b07120dfc43c80011196230c45d820908c617242d984e310020c8c3f282f7240e22da2c4c1490b11170600e85d3042201fc883947e8b13081c38d83d5015a0f142c488cb116606fc4618a79176d16261e1838905ba2edc478821100fe44d488388e311b60d1c9eb435d82a20d741038201018a4aac448435d8b122244104835d18ca03121aec589112208244b083d5129e19f40a8871f03f60524056835d0aae37942d985c1068e200443a89050f7a441c03891db05ca24dc31688f48aaf118423187a7126d0d762c4889107aa253c4b0815107820f0c2ab865b06ba319c23091fa86bb08244b081fb029217041a38875120a056c0bd84e305ca17241ae88f48aaf16240a483c1078e155c27e458987aa253c4b08151015a0f041e1867b0b12319c23092eb018a48ec1c388d88cf707ec0a485c108a201522e0c961042201fc883890509130d1c02a445190ea0bac46c41fb83f625841ea894f0cfa054438f88af029202b43028489112208042c4834b1142031447a821308a212f449b81bf8c4206fa2c4c2010cfa0f0c1e28d0f1a36344449b887508c229b2244c8af11b24aac39f4451915e181400e801510ea020468d9107069224120fdc15107aa052438d81fb0412162422888a7115a22a433e86c90ade170424488948b8302b41e183c50b821ff42d5846108c629b445145c18f9612f445187e708c6482c497889889131c6c2cb80ad003a00541e183c50102214c88392cb11361ff41ce8bdf1016228c30d82eb08be03140f792ec88a316241ea814908a225344aa856f015a175c2e992ab018a46fc40087bd091244c41c4944c89130824056801d002a0f0c1a28903220e01c40409135126a09f411b44518ba61814307845106961c9a228c19f029212dc95580c5040e0f041e183c7286240dc7768461021204b46f28d110ea619ec5b241fb82a207ec43b888f07aa222402a8605040e0d2c688846108c61e9c44241fb83f60de41c588e0846f118c8ed41fb82920f540a881fb046e02b42be871b040216bc3fe87a5100220ac8e284890b8222a422889548b8302b42be871b040216bc2dcc7ff103e4a42244c3c1078e161c27e4451815a251c33e86050d560d2c1928329018a0bc41c79235121d08de056857d0e3608042d7880110560f141e3865b09c64a2436386c90ac2251c4aa88a90c0a4b820fdc57d040202b41e083c709f6196c2dc4151829202b41e085d3078e256c4af8151111a07ec431800109f60e3411b845100fe22ac307860520020c3c8304451815a08dc000888d0046005443880bf014a39bc1878e5283f7054444683d51296257c0a485d70ba6114424481fa88a3256c2e9860f1156) (ReplayFast.packedGroup 6 0x231a0e8c3c7078a2c2c49e856f015a119c43388c70b7203141c891468363112c0a88219128a1184913888703621e9c49441b182a2006c49c83c7078a040c4858b0b127a1b240c18719091a02b41e7846510ce20d4472839f0c42203c405875d0fd21ebc28881d100aa05441e383c50206242c585893d030e15dc0c1838b278a0f740d8834b024e028490888a4843308641af858b04320d640c183c107860f1c1cd866312ae111c1ca906a888f198c23083c3078a0f1c2618481129e25740a0850d126d0e6e2eb81510cee0f0410c835f078a11841e1917120e6174c2c78163126222d41f984690c1e377c03f886486bf08641ac84610bae054433b83c107860f141e38bc1088e0e6c84d91712122154c1af439b831e060c33183930f9e489c43a846912bd08661ac84610bae054433b818307820f0c1e283c704320e6c22384510cc622445438575211a41bc2408445129e257449b445187820f1c84d90910aa6222c2bf8a86888f175c0a886770206060c1e08915121e198c2b9909a8737175c0a886770206060c1e083c3078a0f1c5858b75122a2424331917084330d642eb81510cee060c1e083c3078e0864848906b0cc60e5622282f2843311842eb81510cee040c1e083c3078a0f1c10c9171072a164c585816312110e561e085d702a219dc10c83c508c20f0c8b8858308960e54240835e872b0f041e28461078645c40b1892a843305440818183078a0f1c33189151616255c2c9848104310d662eb81510cee040c0c183c1078a0f1c83b907f0cc612fc261891505ea3c1458589570902253c0a0844b0b250bd61e083c520f50a7638f85aa852f0f041e29074841f02b41e290bb218e16d4861420da13642242da9096839f19fc1a386a6835f0f0c1e3890d256a23da0c2cb3322d246fa081c103244e06ba081c18525d603141bf818302a2040c44386630bae19dc1a88397078241420d7c1af0206060c0c2888d02a2221c3318c3b0e321b2c10688790706478c36f81cf21e908360818183030a22340a8888706ae228443e829710f106be0c28151041a2f040d7894112a615cc14e41af841a2f040c2810303060544056820f173e24f42b781af11f60bd41ca80c4841f060c0c285d702a219dc1e086630af2426a106c56b0306061438c86cb07360544056858b035e0834246894111f6165c17a8163114224a439d88e4841b15ac2c5820f030606141e183c7053a083433c9248841b0d5c450858b0ad60d6410688eb0c420d7e0b1892c86b3165c33187190d960e6c40588370db508360c48357018a08342b586cb02c619ec39686630e3202b48f186df040a20fc40287ad0b56156c22392af10c90d5e365820716cd0bd61bf834722610a760c281830cc6175c0a8867707820f0c33a89530b32062414e855b02c624c417a844920e50bd638c86cb0736202c41b94230e4d0a7633187190d961fb441b94230dbe03141bc92d8841f06bc0c28183015a083c14e894b0cea254c480858908d6126214ec185030606bc10786630d96175c0a8867707820bd41c191e3040e03141ca9050841f14ac0c181850e321b2c1cd8151015a12344a0893d127223ec0b181891252083c3da880f0c422394450837f053906be0c181850e321b2c1cd8151015a0f0c1e392b50a5606bc2468941127a24e40c481631252083c3d487b5101e188447288a106fe1ee41a5835f114a0a54930420f900a1fa43d685af0b56156c0e884450a2106be1e183c7256a14ac0c181850e321b2c2eb81510cee0e6c1e28663035e252c33a8953093212043d690c1215a203c2248484835f06140c1866307860f1c95a832b0e321b2c0d7894703120bd41c191e30dbe081c41b88a10f4a487c10742f582a202b40ebc54f000106be29581850306213c0d78383119906be427867d0cc61c6436591e30dbe0814103883710d6228497884bd11d6188449641858206060c0a883c3078e25144488185256a253c913895f109e2f744ab4185820622441ab82f5020622440c28183043605444a2839b0b2e1c7c1ac89570ada06bc3fe880b08a224dc31681d688a3188447a88a106f6236217ac10311222f7417a435982062f7444842f58206224417a8357a44e257a17ac9570b3224140818891030a060c10d8151128a0e6c38f856d035e1ff4404880b03ae1edc450829d868e1ee20ebc2f511e906be38f80ad0aae16aa0c2c3c5078e1b1c366933f12ad040e2eb81510cee0d440c180ad004e008c1e283c7030a040c4a281d7053a257c38f82010b5e1ff43ff88090eb61edc22886c70d9a255c2b481e70c36228406282a90cc20c241ab81af024e141429385010a9d0d5e1e0835906ae3ef2330c1030c3603140c1829d12be0804056871f02a225140eb85af0ffa20243db84510d8e0f141e386cd12ae15a40ee86610cf70de41d946618206060c0a8894503ae0a744af8201015a1c7c2d787ff0eb60f0c1e392b5030a175c33b81af024e153c282461b8306040c14e895f040202b438f8151128a075c2d787fd10121edc22886c7078a0f1c36689570ad2079c0ee87ff0eb60f0c1be87b9236a0d1c093890502f64ad42a744518f4a1c7c2cb821b030a0e6c40582f511ea22841be87b9068e0d7c1a58905052a498445742f58c420bca14ec18302060bd414e872100a90bd61e283c70d8e1b34a228956853b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc45141d1a37622641e191351146188408180ad078e28c446988a711ae22aa0b1c01d02a6174c12e8103015a0f0c1e3807110c628c42a681d11136229c4558163226a46ec45188990c42235a0b1c85317be058c45141d182a600742e9825d04d600041e08f9e835f0f143168a7910b5054e0818001015a00740118015238225940ad815310c61bd404091c30422477c06782a706d232820a9c10312ca054c8e1862d0a9615340ad805507860f1c000801d078200540d781d50102033c5a781d10f861adc23d943083a323440e841d5835e040c4b281532386189c2a5854d0e4a1a240ad8055074a463c8be918d0e2a18b408180010bae0f041e183c7169e07443e186b728621b54219928483a3000405681d0835f040c4b28153238618b48e083c3078e4ad40b98311035d07464a08929110e242c1be93d48363056c70141af80020f041e1900d1b7a3d7413987e682a7040c8e0868902a20c5408191c10d1201549c68151062617045db40c7820602b400e801511a6054a044c20902822d5421a81c28003040c47c81b1015a0054044801d0002020443181af0c5a322c1d783ad020620941e283c705da228c518854d0a96119406387e7114e22ac45286eb17be16cc44d87fd0d121f2c22686f30dde144428581d50902499444e41b181120004429818385ce215a000c1af0206000423b94ba800306bc04481030bae174ca5d846108661b740d7862d01120ebc1d68103104a02b42d988010fca060c0d8853f00020bac4328869271a481c42e4001820602b42a5800083632e6c4334183815a06c4175887510a2060a0d8c0ad0b661ffc40f88d90af24acc37086c7291106be0448bb683070614959829c81130ebc1d68103015a0f1c0c184bd035e28c44698089114e228c45581bf113102260c181af2386040c4b282e1011106be41a81030306174c8dd85db143a477c10880cf074e0f141e381af08c203ec468843f17d62c2c59e8c4701c506be08181830ba646ec2ed91c1143a477c10880cf074e209423d80fb17d62cf41b08cb28307040c03f82110e7e060c148829321e2470418891068307183408141538102153443141518e4a183435e410382a605444af847702a20f1c1e28103122a2c2c4ab81d10306253c240821903620f0c1e790a0830705440a9844b12bd05460e8810303f605442bf835f035e07ec0a881d10afe489c4454151835e07ec0e881830cc606c42eb81510cee075c2258296835f060c2eb81510cee06c40e8866303f615cc0d7847721b106be0c182190b3a1c6436480ad0bae054433b81b103a2198c0fd8573049a524441b81d7041e1124405867f0cfa10cc86a81af089623f20fdc1d10306198c38c8153043216740d885d702a219dc08183c3078a0f1c48887330cea2c2c4a9857329220d6441b81fb08920bd421990ba86bf0f141e38b0b0b0a220214ec3c5078e21ac585885e852f086408183cf078a0f1c206424d9a92354c2da8d2883af02b41e083c320da42c42da90a8835f07440c186630362175c0a88677078206bc5e185b5211106be1e183c7256a05442a74153835e22841e183c7052e4ad40568183036207441268579053a1ffc40f81530e3e169c0a886e50712075a1acd0b1086642a20d7c1830e3e0744126857902a6175c0a886770b4e0a5c02a832b0432040c01183c5078e06bc58582f706b2164c0c78393054a0dba1acc3c1213506be10380ad035e06fc46e42f385ee47fa14bc0ad030606c40e8824d0af20a74400882b02060a5c47b867f0912518214bc0ad030606c40e8824d0af20a74400882b05e619fc14b946085e70f1c1e28b0b015a060c0d881d1049a15e414e87ff103e054c38f949111fd09360a98183015a06c40e883c7078a040c48a8b0b12ae15b414e8801105609342d383c3052e241495a8358852f0d1c062821b871e4b620a9c1830e3e08642ce81d10362040c05683c107860f141e386630cca197c48a821b1616255c2b6829d100220143f282f3052e102c0a98905073a0d7c2aa90690892203a1afc1b10d5d054e1e383c5122a2c2c4ab80ad07720f0c95a82f7129e1204850850f1fee0f640a98cf885e7060c0e88663078e0f1408189151616255c2b681510b4e175c33b83c1078611ec43a8359256a2414179869f10fe4dd43e143598432054405683c10786253c2a783cf20d90bce10d84891a3508660e881830432198c179421982c608640e881b10206060c05683c5078e24dc48489310e322c2c2bc829d125a1ffc40f949086a7120428781d5232508660b1847703a206c42eb81510cee040c0c183c5078e24dc48486631616433c4968481089624aa0e8c15103a2058c49441d1836205440e8847707820f0c83483cf089624e20e8c151078a040c48581b1078207444438393172608642199074843305444a081d1110e02b40c181b1128a0f1c1e2810312162c2c49e856f053a166438c87fd0d92123410c880b07262e4c22483c1078610cc83441d182a20f1c1e2810312162c2c49e85990306251438c80ad036225042b7829d0ffa1b24246821910161fb40cf882d0b26074210cc399073e0d4a0e8c151078e0f14081890b161624f42b783c10786112483741b18206060c0a880ad07820f141e384610432242c4a28b0b0e3224f40d8894102c624a40e888870b261104050913d071a) (ReplayFast.packedGroup 6 0x1ea41dd84b7043a463499390ab0ea61d5462a87770ee20164132935325ca1cc4160829901060a9463947afa64e0c3c5a44759804a12dc993812d02121d623d5cc2f23191ea62848cbc8f4f07cc01281e525ed1e8e01a93028f2b001c2a147678c7e19043b38c388f0b009425b936d26211d9e9b98c228ec31c4437f9324818f2ddc5f14025804a1d842cf85a1018e1d9c2b6857314791d9e2d0859f018e28e42bc8a348ec32d2c012859f0b421d849b18a288ec3167c2d0857d0aee2d1a2e7c7bb266d12be9b48c9e804b173c3b081f303ca00940a087610b9e0c3c8c08319033e1d9c2d486bb00b612bc3c285e104ce04a23c2c1f30e1a0cfc2cf85a1184630e461284c1065a2bd4578856f15e5173e0a081f303ca173c0bb83cb17e5173e3d187850b9e15ac0f681e5028207140cf81f30dfe167c2d1870d0b42153c34b812d02ee1af461783cb064a1e549b4863f199d1e8e0a081f303ca05dc1e58cea8b9f05043d184cb098234fc2e78cea8f47306c25f8c090b9e2fca3ccc53316851e568a988210cd2178c60a44af8b46168408084af16911e160f2814103e605ea3bcc2eb05be2b623b3c6b723451d962bc856d15911d862b581ed16a91d7e4e9857913c51d7600b80808eb306a465a4757a6e632123a8c53723291afe33886be85f74f7412382fb0472057c29f86a686a720fc3d6883d0fca0d4a39fc37f226119c633884ba8e7750443068733a8861432393c3a10e5a52a2377c1bb221d0d66010835905be0b94377435986b22152379c14f28e11b362bb86cc86b34bac1ac46efa5d622f2375c1eb03c6522a035c06b19591b9e28881c48dcb082c05d85910dc7197c0e246df813a0a9236ed1a122211b3e104918f038502de06c8028816308240f381c3016202dc25e44838726120a366c18723264f049e246b588b652d2359c10909290cde39080af068e19fc19b46af8be6089c3599497097517d62fa947a8003000457b46a780024a1a33dc0010fe919d600086ce8ccb000459b404580020112326c0010c99019e00080668cc3000484e465f8002491a322c001226d052e000814a827f000409f462d800252da30dc0012709179e00093ca8bbb000451945db800228922ebc00124ad174e00088428b8300048d545b58002519a2d5c0011075163e00092d08b130004969458580024b522bac0012589156e00092228273000409c4557800248522a6c001225d14fe00091668a5700049504527800244b2288c00124b1143e00090e68a1b00048cf450b80022122282c00121f912f600090fa8053000401444bb8002177225cc4b9055648a225ccf53055e38ba24bc6530aba12d2246c58d144d12266318da887a308ac11383d0890b11042b084cf28e112062b2872e87a71c1431d43af83d60f4a0c2c71d0309080610083ae82071314081446d8e3a2cca1a4c67f069111ae3918fda88b330743f7445181b225421b1c11f06c511362f087d682bf057c35a444b812252c200dc01b1805112600d8cc6888f006c5c7440d80363482205c01b19350fde00d8bca87bb006c68043d98036345a1e3c01b1a550f1600082c10042471a1e1c0331be90f061c291f8877308143a843af8e362b7a1cdc58724390e5601a8c42837f14bc0df4391a4f23dd2057c721015d0da6017914481a303443bf435980420b7416f886086130d64184860d26bd0d661ac835f913e00821acc729061308ac11285e708b10bd60ae9480849b14dc9f44021804208661138229224d008601088b125d6237c17582e710b2225c23d846c80430284010824d25d6237c479871d043221ec1cb81ff004e25644744021849a22c4010822504520a5c14ece27055e3d3214bc2ab05723902010c021049b22c497588df071223ca010c02110f6086645892eb11be02ec1758858804322c411280210452004c0cf80bf087e4b8c47988ed0afa3dbc1558fc8841f08ac113919c8337052419240278336009a0fdc6e50dce1b8a0ebc5f3050e460a0eac51324b5074694e836e835f18c431c94968307297442541818d0a17fa0b1c03f0101044608889ba82a7000436894b6822304446e883ef1ba904461fb83fd20d1040e25d908c81bf131425c9090818f15d42bf857b16bd03163128744815b39ac82d81a71ded015610081ff03fa26fa013c22b04521b4c1bb4023800207bc06a80d9162a05fa00ecdc907f2413a00ac47b2821000600a81530002175c013802307820f0c1e283c7201a403c809801d058218b402a855116160c241538fe91f82044432280ad118606041e787850fba125a02ac01d002a0154056c8a10002040c05694bb08c20bac23d847710e2502443a4055803a0f04081801500020f1c80983c5201e2334a5d85530866405a00ec023054a00041e083c3201a031480c8055003a0fe40b98dbc803b0f0400a80011f82054c00e85d304be3e7c06280c705860154081854b11c9031e00083c11f823e7c1e387c3051a0b0c18c88b3055a400a062c1030c1a005202ac0ad0002241a00ac01502a6031c062818300a903160818725003a174c12e80ad07860f1c89a91bb255e031417088db11c6037c47782070e46118c2d988010fca28c490388e681bf234c081401582c6005400e80df010200041e08dbc818f00740a985d304ba226c0e8885302060f1c51880c717d2229c45580c517be)) (q (ReplayFast.packedGroup 6 0x197a393c137028a0f1238ac211019e0792388cbfb28911c36150819724660b5237fc59d073a14cc0aa8743240907ee331857f03f517de2a0925c8b5701a403281e48b3f139c98f44d98bee13649d745899e1a3c2425f8f1086731894237877f08b6504a0cec673097503d62f981d70c6a14ac25d868d03d903be07a80ef02b647040f285ab0b3e0ce42c4809903391bb604c81e489ab1b2c1c284d48dcf178c01b92fb0f2e208c3ba930a804b0094393406b804a01aa357c0250d5d17d601285f48d77009437341af804a06ba335c025160d17b60128b0c8b5b009458945a9804a2dca000c02500010ce601283388b4b009488645a3804a1f622d0c02510d908fe012823e8b3f0094376454d804a529209fc025027d144601289248a130094a5444af804a525a218c02521d510a601291d886bb0094a5e432f804a448a15ec0250bd90ad6012923e856300949534299804a153208ec0250239099e012851084cb0094920405f804a017a111c025222507e6012917e83ef009442341f3804a4482089c025022507b6012871483cb00940fc40a9804a52a49c94007800e000c05441a19c760a0c6b3410586c20bdc5c640e3820a068409840a785461b7c8f2405380c20a1c8f8402f87164772012c02501c610e402981ed198633240178bbf014e276c65e84450e2207dc37f859f03ca169407d863b01ce272c6179377283d07b6012842b01c504ae2978b44818f1904196935122161e3a053c0a7004a038c2cf85a126ea463202dc7e30975014e012843301c500be012843f01c50096017812b005e031c02d85a900a6099c2f08025096e4c2c98887730202454c15887af0eb1031e01785a900a6009425b856b018e07b413b81f3024e31143ab84fc83e700bc095c12b0d7507b664a80c7818e276c15a802f02561aec01285a900a6178425b8277089a1dcc8a9812d034e10f43c2412b82920092063c025014f05248c64053805e07cc0f28053258e05dc01780c700b616a402992c7057a04ac0d381ed192a09bc01284b7025a1d4c3bb89db062632f40538c8483db07cc0f282228257031c0178053258e07cc0f28223005e1d845df40c7805e014c15e92c70b52009425b856b018e325427e8ceb26e63214320878f103a03fc13240c7805e1c3437f86bd0b52009425b859f0b42276c063835d025607b414c85df0d3e19b42bb857d16b907b6095835d018e276c0f68299865e2f820f6c025005e0af42d484b70bbe1a7c096866d0ea61b6407f829882570d7406389db004a00bc38686ff0d7a0af496385a9096e15ac2cf81e503da168405081a7038a10bc09585df0d3e28dc6ad8a3a825733fc0958d2c86bb276c15acc99025610bc64e412b805e0fc42d440c793b600bc15e85a91042454c1ae82b51932031c5d9843107e23272063c025096e168c2d081a7006604ac0638109095e31fa1aec82122a600bc15e8025096e168c2d0835d17c2069c019812b018e042464793691a7d0d764ed832f99fe00bc2d4843107e234b215ac82122a6207407f8025005e0af425b812d034e06a414cc43d005e0af42d48bb906162ec4132d351065a4724214405380a600bc2d48025096e2dec6128c2d04ca310421e8767174e0ad40d3878f13122082132c02503e607942798223a60a05ea063cbdb0049029e19685ac80a70094017805302921aea029c1e503e601c40938176805f00940f981e50f4e00bc27481770f4e009401784cf00a6031c61c808385124542029c0250f4e00bc11184cf09d2139c28484b70106326467f8bf719e2315c01b805304ca170a041c083006e00943d3802f0446133c27484e70ad6167c0f281ed0b4a10f4213842f018e071464f8d3f18c22f446828d190bc609940d38087088a08d4510877308d21d340534083804a1e9c01784cf09d2020c6044223850e152c8d040c780a600bc21380c70532014c0638223005e10bc6178c368447154c01781e5087a10bc0fb859f0b42169407d89de8107014c063802f0f4e00942748082818f00bc2178427087a1e9c01284e909ce142425b80c717ee306c5d18c0517fa178c2228553010e19ac40a8410818f15ac0f687a7004a00bc27481e5087a0714217842709ce142406381a7065e33fc68a8d391a59031e01284b717c22f1c31f85e306ba2dfa029c02f087a014c3d38025005e13a4284856b03ca07b40e28223053210bc6178c31018e34e461b4299985e30ca111c427005d014e3d38025005e13a427384b70ad607940f68299038a088c2f1805317c2042401b81a7084e04c468a812f0ea50a6621e802e84471e9c012802f09d2139c25b854b0446329c60d81092622098413291a118d9088e2b581ed0f4e009401784e903ca071425b80530212088c9888bb304c209948d08baa80a71e9c012802f09d214242cf85a10b4a2fdc213842f17fa30142a9844500a634e2111c2b9106504be3dd87d50ec500be0128149005d020e6178be280a715f459a402f83e61c34012856b053213f49b9833f0f520eec25b85a10b4a2fcc6758c850446041c0178755170a014c8a2812f06a21d4c3988083083e330c043808b177e2fac6394755820e32543d481d718aa17ac02c832d04f21e4c3e3826904890a6614c802f805e2fcc01b8c2f185900be5f9802f17090a6614c87ab18590a665f987a7004a13446678109192a) (ReplayFast.packedGroup 6 0x2441549295031e074401c87c7061201e425e82090ed11e5696c80150fd6309c3e387d90f2a0a9404a809905461f840d689a70f9a1f5c7b847eb8fb24a7400a87d905724b643e38795176a0a9404a809905461f840d689a70f9a39cc35187cf0f5d1fa67348e67088a39aa3f3ca5b14d11f7634f8e748fb300543ec8f4d002a0abc713843d1ecd1f6600a829785560a5c21e8fc48deb1834392915f0dea1e9e0fc825e802b0aec15682b7002a388c21e8f4e85b7197c56040158f2a0eac1528017012a026415187d9228e1e9c16d860d051a1f7400a47a78dbe1f6453c914705460a9404c8095056e0aec94e8795035a1e9c3e6828d1c6e52d471583f108f638ba3d3c3ab05b729941c688d1140a0b6c3d347d9854a026404a931d0f8e1f643f0c3090c1a0a4c3e787df8c8a4d5a3eec3090e0a1434a1e88c48fb31f1c96c82a3054a026404a931d253a0aec3ca83ab056e06b499187cd052638dc3ebc6a317121f3e0ba816d03c91f36184860b0c6a099425d47cb9c6e1a7c71c47c7a5b20b8a3cac795056e0ab415d8f4b253a38923d7d3e515fd1eae32f81e48f4f27b416e89ea8f4711eca4d47959eb60aac15c8fbf253a39523bec675083d1dee1ac873d017d1da61d182fd0e971444014473d897a44aa384cb1125c911964c38983068e264a162c46505891bde02285648cbb4a2ca1d4007800e049c1b187af25d60d6421c843d185e19741e546d783d607d498e809e8cbb17ac31786350c060c9419482ff056a0e5c0f581e3038918660f181f501f5180e33985eb8c1612ea2b0c6750ac1171632e8c4c8a8709c4972452582ae0492281c03322a61d349aa44f3a8a20c92277d331045d123e2e7876a88cb507c2328ab0858b50544c842878e12159a087c5e3261502ae03085f3050e180a003c03f07964e2c00380ab085e043c16284e909e640fc1f79022858b3b8c7778d3b07de3ba2087cee709e640ca055c00706c60a2413083cb096e4e2c0558427021e10bc773901f1ec213a427784dd0bc640b4817902b0a0618fc2a9848f0fbe10f43ba8e5b046300d4628410f885e4092055c00727160f2c055810f032b109c772410f89d2043c1f784272039043e21390268157001c1b1828927160f2c0558f5f1d5a13a41f78f6281570d8c13085e301ca001c0558c49021710f470640ab86c609842f180e5000e4e2c21e8e5907de397a003c3cb0292001a004c2b90215001e2178363051209841e580ab09ce133c003842700123ce475c8f230bc6039421e8e1881cb0ae43a54009a7160f2c1b1826105120a1c05584e1099e001c3d7842706b200fc0048ebd1d663aa475a84450aa610f43178e0901ce021c4e4873d032a158c8f2877d0d4e06641548eab26a500269c583cb096e0d8c1308289050e02ac27384e1000e109c00d843d0c5e002415c82b70556383c70593b715a5002610e83bf01ca00247898f2b1d8a2fe470a85e30c7e01642f580e7006a1e8c11883950a4a170c34d86990ed60b1c36b86f70c321da2004c55300123c7c710844502171d2c2e287a68013178c3a582311c261dac222800881cb3d0470e8f270bc61d2a004c7bb0faa1e54208400781560d8c143828904c24e2c78a8ec71d6e0eec02c85eb000e109c79040078796133c79684e71e6a18fc2f184e11e622ffc00d84b7087a385c01a82b90ef600249818525000e043c08586110c261a6c34c82c501ca076a055c363051209841e584b70156150c3d58eb71e5e3cb428184391e6210f42138e171e4200d415c85530f7208cc3b587bb0faa2c9c5ce47b98aa617142e38b9d220a123a3d5c54306c60a24130843d084e1eac3e382b90f711f1e3e587c70b8a1ee43a5c0e7006a1d2c3d447cb87de3c923e3c4450f4e1ee61f78e1a8f4f039c04393590f51150e0558363051209849c583cb1e2a3c5c75985431e3e13b478d843d084e384c78980e7006a0ae43d487490e9a1eec3b987a71739150e1e583630f5e4e2c78a860d1e3202ac32d86a109f227342c6929881571ebc1ac836305124d6c192860b289d001e01a84b709ce13842678f351e623cb42f185c3015608cc2bb876b0ee61f543a680070a851ed611583248f5f01fc1b147ab87de3aea39ec4450e7a10441f785531d76133c75c47a9806a4d323d3c5c504651e7e04d8097065d1e5e42587938d1a12ea3c4c2e705b62b5a1b1c36300ee1d9e1b1805d00c21d9a3c2cf6104c63e823b3d111165d1d8e13482711e8d1d864b2860f0bde212a3acc14906451d5e23489ce8e2319d42b3436d86da0aa2372d11105c51aae33a80a882630e8c0a981ec825f04240d38033025e1d4c098465da3ca4da220ec41d0ac50d8e0b1803f06c634ec1e58149087a11ec1088ac302f519060cb861f832600a230eca0b0a7628321b1c16308f60f2c01f86030baa052437285ef0be61744108884b257a187421e80fb03ea30bc192832906c60e5c0f282fd0b09187623d8a2f0979180e307816308f60844238843d01f511c61e5821103de4c02210c625007e1c44210847108be036404043558f1211942348a76866b172c32e8606805b00b49a54121a81e420a086c67d0e421f3437f9205068e055430f861d0fd61f843cf87b7104e0cd454f81210d56190408683550c0633e23aac1e1241d1d0e1d2815b03c904fe1d3815d041204fc3ed817700fa))) (q (q (ReplayFast.packedGroup 6 0x18ec37c8297254a1fa22edc43703164a7421e82ad00fe4e7a20fcba924b60aa634985da853b0f9c28982a705fa0492123c2471b9e20146e64247848e41541f9905c848f20143f5418b8612005409d823903164a0c16b82d30d4e07a40f081ef012a035c569866b05fa0dcc38185ff07ce06863938a8302f5062e00a823905060924184818b0fea46ba0c5c0150492092c141823d03160c2409d82cb083e12ec8b68811048e4c7c2178439067212dc0ce863b296a1bec37c829d03420aa41919451102a201482a83f31b9d205682d90571dee04bc82c480587e20ffc6e542a9862231ea0d0c1a11ce60ffc735429d802a062c98f891f085e201496c8283053a0aa2408c7250ce2187632286bc848f0c2400a824b059612ec124866b083e45b41238283031604ec1d3861d002a0a0c19c94b50039187600f916d0a0a18e40d785a10646050496c82bb013211dc30e8e7d101b05ac0b881e4900b0a0c0c594868feb078406985d2803b007482147eb87f2414a3eece951cb514163bf8504831708e4184813b0fd646ec16b86a703161f723f5cde30472092c124866b0bae478416a80bf0317078421f818a8fd31f843f3469da016402434e90048fcf26d41c189c28fc30bac16f8ad507062b8a3eec04322511ebe3d78e6a8f9b023c05f41e783ce3f1a3e3cdb3055e359a3d7c0e701c237320a5c30903d207840a581c28d6b0bac17480a513d9107e386841f0bad0a5e14b82eb05be2b8c1c68a04853b0c2400a873b035a18ec96c8283055a0aec1d58297053a35840748e46853b0924125872b0df20c2439d92d9059619ac386809d013249ec5058a0d1422119c74a819d16020a742b494330b263a42335c4790bad0aa615d8e5b22c20a5e15482968b531f7473941d183a20ab415d8e3e88f30a9c20fc19301550ed611e8b7d056a12ea0f3c2af1cdd074672a82af1f7d04ee0d694430a7d02ae184805a80cb006433040158156005403291bb027610dc0e8413ba73a0b6c09d805d05a1074600a8065250602ac21e81d103ce189c31a9127237644441da8beb03d207843e68f75087e16fc1aac35505ce0ba46438463136d079e055843d03a219aa032c0ab086e01920e3c1e903c2071a032c0ab002a019403086271bc60b6c8ef80f103cd0b6e01c8309017e08242ad82da80cb02ac00a85a90be618d420f8635002a189c1d385f3061212ec25782b5015610fc6f186b508f202f40f08065031600a235ac0ab002a189c6f19267064d095625d8255005119ae7ba8d9b07fe3dea2d4c0ab087a0054216845b0a0b52d462d41b983720b9c174829688f3189c18491af09762fac0c78264883f0c2420f84ba853b0a741c483871459107e31391df223209945f542b783c2062a154c38913810a7658c838d142501a6048806924cd0a5e4b3838d1385079e3138de3007219841d3830917d619ac0c985050236075c1b986f90c7506e69ae8387071227ba055c1e70c6e079c0dc82bb03a200547178e290156357c1f982971c5502ae00380ab2505079e0f381d103720aec3f541e783a206e415d8e37002a38bc1f883ff07f638a47158d5f17120f2c2a08b568373079c31b81d103ce00540dc9283053a0aa46cc429d800e3d9a0f3c1e703a23dc400a81b925063dac3f083f107f63d9c7b48b890796018c2a083e68373074414e8015074e0c2416681b90fea366431b82a983a200547b583f31ece3da414bc42708b611e20dcc1d11ee21f1c0dc41e783a21f1a0dcc1d11ed61f841f883fb1ece3da45c483cb0a82496a034c091044606e4034829883a30adc00a82970c4e07445f582a90c6a18dc0f391bb22224a0c21e81e903c21f3421f85bf1f4a098c1aa904683cf18dc31a809117d6189c1d38309059617cc07a84bb095e0ad413281e72232088c19342a983a210dc00a86270c761be414b81d117d60aa488881e906e6078404891bb087a0adc21f9397061200e494a87e70d4d0ece10487da85530054313863b0df20a5c0e882b7087a4e5c165809117d60e9c184803900c200a40c98373023619ac07885a9017d074600a8627052e0ae415b830903a246eca579111250638ec15081e903c2098c1d982a90c6a18dc3e68265097617bc2f881cd083e1fa44bb82eb14d10aa615482b7057239cc00a86270c7639ac39582b70572074400a9283295e46ec7328439084e39c48f28e6907fe0fec4ef8d670f5e154c1e584cf1cd9074600a81d1056e0ae431b8e6b0c4e0e9c18487f51ace0fcc7328e67084e1ad23fac6350be612ec15a89a883a3074423d82b7057239cc14b8e6b07e239947338427067252d20e8c1d105530adc15c82a883a30adc15c8e73002a189c31d8e6b0e56074400a82b7057209d43fa824b061212ec73283cb029219cc19447f59cd6074473582c9253e0d5209dc09117d64a540c7843f222200e40f0813b07891fbe21b93968fcf045c0e34297856e0a5a14ec29d055a0aec71147898f121f9a3f5c42f1c511f867b583ff1b311f664db82dd13391f5e23783e48ed318bc1528ad301321f320e8c3ff1acd00563ec929d0fb21da4152809503a2005410880fb0f8f10bc7b347698fb24a743b447958c5e1f323b4c2b9002a07443ec82a5012a084407d82a9885e39920e8c7d90f8e0744149828b0be60c24152801701320a8c25d90ed0da20dca0e8c7d90f2a) (ReplayFast.packedGroup 6 0x292086c9d9137227544029408814b14a414a8021002a0de456987ef0726205425d85ff0df6145431d854f08c212dc25080a501d60bac40d8a1718e22852075c96b12da25bc4b3856f0b71029602a80a5033a03ac20189dd1366272c437810c880711ac9cc8801068e1ef44d889ad079e100a15fcf0f1dc21a7c78840eb93ca279c95989e0814b029415f874f01d506764e189bd256626fa09fc6ff0dde189c1608021002a014409f807900fa1d7c146824b059606740cd8105277a0e5a14bc297104a0ae4408ce7707ea3a0209fc2c100420a341258811074e005402886ef051a0b2c197824b00fa440437f875f00f2189c16080210fde12ec41482a1013a0e5c19c8209027e0714a5a854f0866048414b882d87f64daa414c4bd28b520967b983f51ef51bfe03f86efa5d61bba0c3c9691372275c4d789d3138a27440ff81870dfd206e5918aeb16322c5c2a08bdf163d205e9de9254900b20144dc47e181c239ea377c627052600543f782c100420c5c148824b097605f418c80510fea189c1d386ef0c7210bc21985090fc24f1a377c2c100420c5c3aa8291049612ec124817d063208e418580510fea189c31d91d10df61be4377865903aa4a7c40a85d705420e5c09f93bd0a9d205666b84a30a9d20164eb8347135d1fd616080210c8a0c640a8475f97d60e4c887456d8ebe15b42b789d88fdf1caca4c47eb8a1213f209dc2c100420a0c09d82d28fcf19d4a5347e18596092418583170582008409f815d072e049415085d68ddf0b040108de30dde174a3e8c50902491cde39b8ed5055e387a3e3ce11055e3b423c9ce57055e3f023b4cb4d16a215f451547379dba1a7c1578e208db3132c84944c99da60abc70d44c78992131c84d466b9f860abc72f46499c1a0abc76746038bea0fa22edcf0f1b060fe478145c18d3e42a41fc8dfc8b53370481883f9203d13663e1908f0d3e426a23cc6910f250d961608021074e0a841b284bd03c90f5e33a80450acd0aee15d82db85560ae472142bb8722079a156cf9905723a7c74383f11d1d0a5e73e82b91eed091e8d694b527b20aac7e741e79eae0abc71b406787ae38cc1578f5480a30d9495b402b86ca079200ac01500ce454489f823b001e00ac028414ba08e37241f990428057019c00a802b0476011c8dc81b90c6a18bc11d8047061246848db85f30d120ed41ae8131064619d432486d480570054033823b001e44fc8a8802b00a30a943f382ad0576390a015d2d90c4e0e9c00a80670476011c015800f001a46e489f91510296295c00e93971cca18e40f3928305a62b4c1f483e7084617d4289836b209210cc0288dc883cf136487c925b27e60a9a0a5c01500ce08ec02391b9029606e63aa91108297005403387a30c4e0054033823b008e46e489f91510372052c0e5843308561412028cfa5208a3bc48268fed00a2021c260873683a30e9c25e8714831707840f7872702ed019e00a8067050a0c240c5862f0c6a182c123876903a21b643f3931f0bd6180c15a875883a3074400a806725b20a14317860b048e0c240f3424784720c2489391110d4e025423c41d1802a019c0c58c2f0c6e03e20c5c01500ce10f40c58637050a18bc30581d10c6a08e418485eb087e091c00b85c1017d091e00a8067185e08e42e080bf0f9a2e841f481110c8e0ad4257832302d605c42f640fd83c607d407e41e78bd60a5c182866a83a308e4184939d224e11e4353418b802a019c6178637061202cc0c580cd23a1062e11c82110ba5022604a80dc80cf0b6c03385db011210bc3f34089848e0b6c03385db0fc202240e8818b06121f9c96c873b134e1a7c35181e7260a16a41578fcc8db32ed41578c6e8bb70b6c044806703a2062c18482ad057639342ed92d90fd6391c39d83fb134e390c724869f260a393a2edc47b05b60ab403382bb1c9a005404481d10612391c1fd8e431c924c7c21c930509d2247c7258e4f1c1606a436c869f0e7628fa033c01501120a0c16d818b06124c7436f82a5002e026404a82a301561f4412392d9065e176c3e38067085e1f3c3ef89a70d3a0c4c23b84330fde39cc7d3900920ca3bfc7f79061034e0cb429d8a068fdf400c351904a80cf062c96c86230fc60054044828306121cec033877f134e1bec37c85ff03a60f9c3ed81750d3b1a743f790670d4241823f7c69f0d46418a3e3c2db03160a9404c8089048e4c7404a832f0bb64b6414b45db8412070a123c07f01130b6c0c580890bb60a9404c82468bb700543e387e107fe10043f381e7263e10bc21c842709d2133c25b88151cd5091e044818b054602ac123842f0bb60072123c18b054602ac04485db048d022616d818b055a0aec3f782a5013202223f7cd611c9a0ffc72387eb885e390a044c7eb03164b6416d801504721b7c152809505461f8c14b891f22020224184850d0a0a0a423f5c2db26fa03e40c5842f0fd600743f382a30bb602aa3f5c2db01f210bc15682bb1c860b6c0c5941c8fcf39941578fc48fc339cc1578fca8bb717f414842db8bb61f843f3843705b51fa682783f520850b6e21e876f00c62c7416d863b011e02345d0870107ce1f6c0ba904f208e0fec82547e7887a176c3f747e1886e01fc21e93970bb710dc2ed466b8fc21f9c16e837b1331176e2ed82ad03160c2421e929d25b23f0439d83ab035a)) (q (ReplayFast.packedGroup 6 0xa9404a87df035a031c156877f07a5031e05282170c7210bc0f6829714ba17d47da40a7839a106c052801506322b9c0d680a7244a18ec4d3872b05b6091c36f8339214611a423187d8814f005410b830b039a2b9c18b83190506029421780a7076e4aac1c782a3119219ac26482db08661b6427f8769018d029e10b842f0c72118400a830b039a2b9c0d6831706320a0c4a4841b014a269c03c919d05b60b9c152801f0fde10cc23782472856029c30185ad021a307c15d42db9192100c33541cd8836085c0528015039a136428a94110c761c041c89225134e085c14e930505b5145610b80a5002a1c4c58e83910275136610b81cd002a029421782b9072204ec23783d3a96a0a320e6c41b06b2085c00a8283007a0c6418b830b039a07dc39d81ad0c76489437d83d3220210e49bd84270cb212ec2ff806302ea15043719367072e0ce417543d3814a106c0e6821706b21cec0d6863b0e0200541c8841b042e005401e8319039a0d6439d81ad244a02944d3863b0e56091c185817500f21bec0fb831705d60e5c32f86e3277a10ac2c5854f09b2144c32c84bb07be0c343ee83d320211366052824708ae50c445a830d1d2a1a7c1578fe087a70abc7f0869f1fc507369758217007a10bc00a831708360d6405284d900f205d421986e3072e0e8c0e68391a82601443e741cd802a106c10b80a505060c2c4d38319039a1e4c1e983910d3e132c84c44d9802a0c6420d83590c8a0542250cf9905563f4a15cd31d0571121614693570e1e1bd215cc1e7055630a20f3cc2105722eb209dc1e702760a741f8842f097111ae1758396883f313427e441b80fe085a201c69f1fca0abc74f40c79f72438c0638ffe87a73f641578e8287230e4474082af1fad0e463e38391055e3ef40638f9c872339440638e3c827704ec15582b91c890bee1c88f7a85d70c2c1bb81970326175a16fc19303ca046c1bb42dd8d3e4a3a15dc2eb05be2b5c5688bdf15b50676123801506f2067416e878b2731067600a837903390436086856d09b1085e15d80a5042e2cba16dcf5903ce1a7c9f6429d85b60a72173c36705450aee15d872d042e0d6400a829105260c6430e81ad244a10dc17d41e783ce0aac15c8e4c85770a4415d82e705f710bc3188639047a2df410b8359014a005423794b508060a94151801706ce07e40f6847904bd0b9e052821705260d6439d89a7035a18ec39582470a761bec0fb8239002a0c6414882fb0cde0aec1738c5b13564c7c2138439090a12dc22b918f277a0e5c1a8830d0b5217046fd8f331ffa0da486d430d8eae11a44ef84630ade16e44db42e986ee0e5a173c23d16fa01b42fe8ba90aea458c89281ef23220b3e20d877e85770a44052843d086e107c62d4247a7fe0bac9fe4217a90e02ec10b948681ef078c0fa80f6842f091c10b9139035a2962123c0a5253a005423d89a1223207dc1cb8377061a46920fbc6f907a5073639b8648822701ac1f540eb8cfe1bc2052d2eb0226449c1668113048e477c8938afd014a189c032808100720b240b182bb0c72118414b8529002a0b3c00891af01a607840f482c100420e9c1bc918303ee17ec36387ef08660b9c35d8b2b072e073407582eb05d227b2123c113235a449ca5a80a5048e454489f84039f9e0abc28242478226449c8d694b5048e10f420182b9055e079c09d83f91b25115623c81ec85cf2c3c17382e9137d0d8633886bc80cb005c03242cf859e0b9c17489c283a3189c1608021074e1c9432281ec822702941608021074e00540898317047646e4006800f2962189c0e8863903da11e40dc81f904b907460898015014a46e418b81b90226029431391b922a20742167ca7505d625fa089d2eb002a014405282c100420e9c1bc811308aa0b242359111019e034c16794b1054e1fbc1c9836108c210cc211842f0c72159c14b81ed0a52191457284a112fe25ec59f897886c30054235911101a60a9c1b082cf014a033c3f780d708aa0b2408982c1004218ec37d87250bfe12ec3938163052e0c943258673274111ae05284550592044c00a8051074e0b2c235842f0f9e0a5a235c45500c20b2c05282c90226005402883a727121f3c0b1829688ab11ac22a842f022611bca5a93d90572141673b8e8107f235a222ac46b08aa10e400a8051014a044c313863b0df2109c2b387250df61fbc166850502924ef40be839709ce4eda282d0f922020034008814504ba05f42e884b327410b36160802104a60b32250c2eb0d6a29cc5388a6f16da27b222ac45508d7062c8884455814a189c0e8c2cb03a10b36a1684ba83a3316c28290f924b64fcc8b64113802a0144160802101222fac1c98627022600e40e88af8822710dc21e842d08b6044c00a8beb06c202941928c5b037243e422a9190822700545f5839306c2024402880a5058200841d39267019e4444166863b0df611ac3fd811304cd11ae4d0833f21f2316a14ed3eb1e9d04ee71582af1ea1029614e8627014a46bc069807d0cc2449c125813b03de07a416080210e4e4b9c25d4403a79a0aac0f393b11abd0bee18b8292853b02940c591ae845b049401440a5a5d60292032c00d00c904fe49f868f0975029600a82c100421bbc09f82830c4e00f4353801f222207bc0f080c10032484c8dd92830fea08b4038831706160bec092817b053a) (q (ReplayFast.packedGroup 6 0x109c2b0830d08ae1dfc0f481e1022607140e6410d86b20e4415282a3002e029c346947e80ab029431a862f00ce031c0798509056a10e429480b905c618344d3860b012618dc1ac8015185e0a14025931f231e1d548ce92a30a82109c9de91330efe091c0c3810d061a0152063c0a501720b8c049862f0c6a0d6400a80c701e60ad425783250c6a18dc617918f0eaa067410a85bf03ca055c0ac842b013e175a0cec6350c5e0ad40c3cc2f231e18343178635057607c2064c35b072d031e0338529014a02e4171860b0c1a024c31786350c6e0d6400a839100a20a94151941312ea0b9c36f84bb002e0d44053877f127e12bc284868d22e62c2c12f828b072611042b580c70a9203240c38eeb20361f0c7f583691b81061e05280b905c6183431b819d041a47ac78340c9817205e40ce9161030e2714064899e833b02e43bc880482f3375c1f990731e06130c83540c78172091c186819c80cf029405c82e30c161834049862f0c6a18dc1ac801509b2085c0bc80671266031a0bcc2a50976003c257850902f1085e00a80a509b2024c14e80a501720b8c305862f0c6a18dc1ac8015054a25d417384bb002e24fc25783eb022230bc19241f1821a0ba20e6c10d127d03ce05c82e301e602920bcd101087213e2049c0a50c6a005404981cd0bde17cc0bc41cd802a02e4052809303e20734307417982f208fa0f8c0150172029404982170c1618bc6f181bd074e18d40f1c359097606ee15a84af064903ce1ac85ea81274bac04940258742009425784fc8127024c05080b9014a0054171843d01e62df411e81bb062e4c320ddc1f103c60904617817681e702e4171929d0126029400a81bb01e606f40b5851081e7005405280b9253a0b8c0dd860b01260d640798c2f007201e40b681b70a22516c25d40f38172029431b8635002a10fc94e82e3037616fc21e860b0c1a024c3178359231e441c3aa833d051649543ed8319093a03ca0ddc60b0c5e18d41ac81dd0376043425d8397056a0dda0bcc44b224d024e97580a50c5e02e400a809305c6378c0de81cd02f10a5e15a87d082f305e436e4093814a18bc05c80150ace0294305860d0c6e02e400a843f297218bc1ac929d048e031c14b81bd00820c5c0494297814a183431b80b9002a10fca5c80c7048e4a74305862f06b2148426c800f0127005c0498ba1052e0f5c1864217850a010c3af9126839b189c1d38de3037a15b40e68525042e46ba2b6c6270acf378c0de852086ab02e41aa417983c207bc06b897302f1149606b89730ea914863bd803902f9145615394af0be652aa287c4cf263d07361d381cd05a513666178882867b463c883833c83730a1418b81b889931c7c8cc92ca8943162c5b54105864a04141cb449d8a821a54242c4af0fd50aee104918f102d06760d681ed0172269c00a830b233a1a5428482e900ab02e412386df054a15a400b83eb08be0aec0ce820700aa259a063c0b9018d082e395821517990436305870301fb029c1cb40f381e613f207ac33d051502e605c80a5002a03f41d380cf270646ec3138637229603e407d80f504160e5a07ec0b9014a18dc07c80fd06c6526c56180150422043414e4431893a148220dc4bb060e161205cd2bd01710d7e0988396817303f41af80b9016611ec20d81370b1e16148e8441b81fa02cc05d80b90f460d7c05080a5002a084425e841b02f603b42c7836304821f3c0c9839688530ad4192441b817202cc2f340a9815213f2201c52b06ed0cf62f9843081fb01fc07e9486857f05142e940fd814a084400a86370c6a48ac108807f134203f428891d126821d5418b80410a1d0ab6257850909f50a5e7ee82ab1f21085e2258091271e16920e6c44b0b4904ee17b839681e71aac0f640f18be252ca053c3a30a5607b2052c015014a085c053813b007203c417181b70742084c21440f18276085c053843f01e603c4164913525c607349569224839b029c10b91b9027610f4052929d0f12298423193da8277029c052813b165d00ae01585a28277073410880a7042e46e416480a5002a0a5c09d842f158604320e6c211014e085c8dc82c9014a00540b6813b021b0a94028931d01960792053c41b042e029c00a843f087a029494e810d039a06b415692eb134e10dca5c82470a76128403c803906b20a345d494b524b6446c5d0867b0ef50ab600a80a5042e106c053810d039a06b401c842d087e06dc18c831725d6269c3bd843703ee52e45d08567048e14ec18690a2839b2b9c0e6410d8836085c0538039085a00540db8359014a04340d682ad086e18ec37d870100f205b40ba828d0bda144422b857517510ab600a80a5042e106c053810d035a00e4216843d253a06dc050807105060c6418b92eb0616269c3f78437048e07dc31d83770df61c041cb833d033e06ec05a805f0bae055c29287cf0bda030422184572792144c2a784b7057e0ab409687530f763f5c62c907c855b3b547768ecb055a3b6a15fc2bf025a1d4c3dd84030d3e3f6462c907e88073f0462c900e85b7404434f9088855b0cb41618996821b0d6421b873a818f269c29d8246814f4bac08681ad018e029a086c10d014e14a410b80a5039b0a340308484821b4bac00a80a70a522b9c0d680c7883602944d3853b0fde091a053c1cd1292106c1ac80a5002a029c03386df05ce) (ReplayFast.packedGroup 6 0x2ee0ad83a5002a4af40108a47040e224c108872512ca470405d8475149252d417a8a4d037e29048ef80cf04a21c5407792010532463a05dc0ed0176189c12983b4816311ec03bc021002a4af4523807714860d1c529811504b246ec58d81cd148101de23d807700ff01fc9a0821123a2032c06682bf0ea901de010801500ee294423e8021002a29540ce8a5300ee294496f85491496198c2a2872b016247bc3df82d9192e408c0a382b880ef00540108a55033a294c95e8a470162180429d8207027e344491d8077149a0dfc52193f3148902c6058807f26be0a4423d821123a2268407680cb02c902c623d8021002a224c58d8a4903ee067452992bd148e084452a84970e021cac528853b27ae4f8c1bc837f13d229140a080b1254a063c95487152539067623d80150042067430688d314a2084458d8a490372118c17a87bf203d073600a92bd0042183452388d314a2081c3918211149206e40df82f5149906e68b9938b23f90676010801508f6045209fc015257a0084523846327c62924a3c89e8822b1c9431d873326be224a07dc13f03d903b611e8b7d00c244642d540bb847a2df48e991f103ee07e203bc2070a764eac9f18a67149627a41bc83ee804f0e14100402184c2009c05d80210be628740764021804e098405d8077257a008400a80f70ec20dea07bc0b31b2e09ac7a240ed88f608f45be821122320732010c21104c2008405d860901da189c31991d281db009c13080210176182450e917701da477c067819d240103b605d86090042098410894288177009c13080771911008601382610042116489f80f6804311ec0104077a27e01da059c26304e609c46d64021802a2fa401080b30c12084401380f91342313c28891a514be0afa03bc9a30476011c8d24053a8760e0c381813e804f01ec03b821104c2009c05d80532942477c067810d0e8502ee130802725ea089c03d80770176056c07680fb23be033c38a8099061a0a9a07dc47b0176009c113826100aa056c108807700f64bd407d87432712047c3a540fb84c247dc3488227019615d2076c261004e084403b807b25ea02ec0ad817b044e015408b858500521d0c288847b251902ee130802704b62cec108807701f602ec95e801504ba0dec07685fb02da0e0c22540bb84c2009c12d92f500f60e343048053143a02ea07dd30f296903b613092f500f601dc12b80bba3be043438a40278166009c95e8c2f002a03b41bd80ba81db09843b080b2817709840dc8f5d04c63e7a059c47b0861009e00a814708f6009a010c02105c222f2013c38d185e009c21e80b316fa098c61440b384224c3c1c68027016602ec0768c2f0c122fa4469872500f6084400a80fb245a136432284bd0b1e0ad41af81e5022a0c7a07dc7630f09009e1c691bb042203ec06582a50e4a182410880fb08e2032c531928d158618646178be900f6009c0b986b70f6a091a013c21102f604dc0a08585004e0c221c6c72526e106460c8838c89b348b425d44b99b8609cc7b14497802a051c31d42598e4a089c12c91df0c4e475414e851488630984218444b84c2468481e827f04ea370c8e48f628863526c5724421870a2a621b4c3690a6a14e4565441b86fa334a1f7c0bb123d0f5e390871d159d0e461f88dea871b0ebc0c786d48713130c8244387828a04dc01443838a5219721c0c3f31ee50dee9d68aab068a2a5a186c3a306190d6e1ad8a46841b197c106437796fa07e21b4cabb0a762ae21adca5114aa4f8c4f44355a5721d9455e433d87f23682186c6410f9d0ba60228562850f07ac143412f898204ba173c199032e1b5215dc2f3072d059e3498167232e50bc25d42b9895e19da090c121105a41b41f89094855f1534a5984ba85571a3c2ff416182c210c212dc62704b50a763228130848f191425d858f03da19543298124804f032ca1c8211072e106c9808027161108fe80882179b7a0ffc80c420d8c820e5a0f8c5d10ced079e1ff8d9c83c70fc41f98da8839b1c548e941b98372001a079cf7707de3dca063c0c701e628241c18a1a8373466c210419d8d621c94114813117d5061e24b84fa82cb084415f91a4821b026415382a50326189c33040f386f60e2450740c7870e0e341c08b04817352cc12f40a583160b5200ad2eb0029024e0b281ef0efd019e23c833e80ab11e48ff4015802a031c18b80550126029431a86370172019c8d691af097207841aa87870539019e31b806729620d9c007809d072e070437940b9818e015405c8727235d02e60528055018e02e439392208173015400a80c7062e0a2c1248015018e015405c8359028204dc0a2802905420e5a063c055014a18bc31a80b906b2005407980c7235e449c0f780d70be64684a5083b50d7103ce00a80a500aa03cc30583a70c5e18d405c81e281e730bc0dc40c7874e18bc31a806729620d9c00794ad047617cc8d086af076a0c92033c3a70c6a074415e860e80ab024c05c801505c6015418b80490572019a024c04902924402033c015062e029430580930c5e18d431b80b906b20a74028941305ce1b7c25d880d065e1dfc49f83e50221015604980a500aa4c7403381e705560abc5d24067985e4c6202ac0a50c6a18dc06384391716024c02a80a50c6e005405c86350c5e0b8c3058067018e03cc08684b90a1210e42948359048e))))) (q (q (q (ReplayFast.packedGroup 6 0x14840574315852203dc29493b3002a0d6a163c0a905224bac570823f109602ba132cce5097506de38f93870e3e1a920bcc15d0a99044662686d31d41032e5548acb068e2a52057c01504a902a631b80a90a2a08849758021015e05041888317233a00540d6817908ca04441d589f70c6a0be45568265070a032c54c4179804213ec801898712c60e2c4ca40af82fa463c3aa9319015e0ecc0a5c20900420d64913844f0a9d02be30082210a2a182c05480af0eaa444498c918f02fa4bac0a58319061646740d68635004200542328359072e06dc22e84bb0a120b1c2a4850b02f21f846eb42c7802a0b1473d80e11ba906de01083590806029c36f851702fd052e30082210a2a182c05480af231e4bac01083590f2e00542328111075627dc556838501562a62088c7af01ce03a46b340af8eaa44440be852925d6008420584fb022208240d892a90d9e0de400a8981130e264c4c18985132a0e7c390867f015e0cdc3658827058e202a088c4fb02fa14a48c792eb004204441bc830b233a00544c3899312c649fc4c1411189f6008400a898712c6400c1be80ab130902a611080430a2a182c975802106b218bc31a842d02220c5c18c830b036e1d7c21f8755263202a2088c2210086008431a862f0682145430583150282499c11192690f9a10fc1bd808d17160054162814b02223f445e4880c8a4b2a041a38a7c8683088402185150c164bac01083590c5e18d42168341231e1d5498c831506320c2c3af843f0153100c5c58711072e08241d980a924a90d060108141044610fc5c5801506810c5631a862f26320c5417c451584424bac01085bb0a29148623c884a84430a2c97580210a4204dc0a2822105c5148614592eb004214563aa86e48a172a4c55d8347154513fe25e917c8973025437644ad895e2de224bc01127290e061c08d9a8057504c0154487817a02d425e444f8286149c0bb43e982d6144493343c188ea1af206cc0d907d50dee5e2937917420fa21a0c2c520210996569826503d2065c88882a4863713ec4b84315856a12bc19142d98aee2d72157c4e509c60ca20b2c72b08ee4f82078c0f1097619940b242718a1212b2110c62705dd07668d0876082ff511c16c40f780420d6407b81d90fbd03de07b872b002a07641db822122ae05f4138821502fe1d0c57485bd19ea10e42dd8c89148e294c5218347089d07660ec80f684ab0deca0141d98c6e06e2095d4b5068103de0be812701ee04ac97582550d82196c18d801514a2291c391820714aa05044f4838b0afa121c1e08a4f062a07645224255804203dc00a8a5314a2125c4f4825506f222e452582af0ffe207c0fd8a54892f05040be4255802a03dc52992eb148e2944449827102fa049c8ab89e90292292c2bd82af0ffe1d6c0a28137236a29143f182e30dca0afc12a431b86361b02111c6250042499c2378ba08257088c01083590255088e11192eb04e200848d782e2844705f413880f70042088c30786370bde17c49458015092d088e1148041012231ac25e8222892f29445298a4d12e214c463a427183c2461207bc17d01ee125c07b817d0b7602cc113812a822717c408940f782fa16ec07b801502920da207bc4b904e209ec25c40b381ee02cc92844fba2c246a21a0d3cf07ca33d42fc834089b3420c6ec83ff2129131e2f989c6892f1b0418e8c8888fb19b42e3866688eb1a1423a447b8d0e4d5a138c2711b4911d6341829886e30dc41b982a10c3d11c6877904a88c7189c0108359053211e412985fe88b3069c281445588aa39fc0d48e1088ab06ac0d28f0c827f119c5504045808a15a208dc11b027d061e14c86230bfd01ee03d85890996061a227c44f2029090e1618242889f40641fa900c88970e9422a4431a0b63a440d28f30883f0eec117441d9d3a069479d43efa35a45b45c3413b865204ec19243bb806a00dc708439d80c6113a1cdc49b09750e6629f82d6872b157c2ae8440871b0b2409043779fba0e54747435f8042051c91282e280d34c7403443358bbe0cd2098c72502610d4e2b9835280470784011400b8776002a11bc52f046d0cc610c84ba84870acc121431f86121932018c27300610c36135839a85f309ac2f540e38066038a0e7c721039d0bbe97786a685c3086428540cb8da2032a0ccc19908390afe069870c855f1c7c3a84299897609ae010835884c708f41bb425d8e3e2cc212dc193194504ce01a82ee806300c40994259873a0cc212bc38524d509468cb8574848f13449954147802a051a108caa314960bb44c542018402131c5774201a126425c2658f0a83f34d849b441cd9cfe039c84241bf9eee098c7d641b98e5624ca0cec00f0eb9061e260909082cb1424291413f823e0792095c6090e4a191435f41158f322d32077c7250d7903b609b817a819f0574945870f055d033617e836e81970bfc1b840bb883e0c9a058c5090ac101fe7978f91188a3fe203dd09b2362162203bc5350a7604aa033c18709fd008623d807f0042005452a8015257a0084523839911261c7403d8a5108fa4b7c41a872b11a615242a280770a5229048f78a53149629340ad8a49092e198c2cd867d0c4218046a880670d964efa03dc47b002a008495e8a470e3a02c405d8a5302b60e94449821100ce0be417b8a4506ae292c0a4817700f6163c2c285112711) (ReplayFast.packedGroup 6 0x48c32b8513099e45e21b8c02128810d4e0308305807202020b8c171060904d60108135092d0c1601083e885df14942b042d1a22a04b2155c09b0f9d0a8601082e2850f03ec2d24271826a4c5210cc035267a08ca0e8c03b02f5068614980f68197072c20e8164814752bc051803d009602a2051c62705a20a8411d9283014a0e9c17782d7032616ec0f781a1062e0e4c09280a3053212ac28484a30e5618e498f8b0881470bbc16885bb03260b5c0f7823b03420c5c0928367071e0e4c18c8219050e078406082a12506029430587ef0522028c31d82ab019607443978b09099a03b20e8c4a726cd032e9bd80ec814701c43f7847f03a20d4410c83a708c210cc21784230c72479407d8271096e00540b282590196179c95d83b901460c12065cacd1552032c2b14305a1363fd48a28f0c83430bbc0c982d703de078400c821906e202ac3ca87030bfe068417042b78492092c27784ba814b010c89f86271bc600845e2843f056e0a0c1258299060a2fac05242b7a95a0bbc16b8393056d0bc655a83cf158905960a889f905e227fc0b28c5d140105960a889f905e227fc395853908ee06e45c58a030a8a15ac2c1866313f627f433e86c906a614ba0a8c475140205440b283a888eb008423a85c102a218345ea4475a7760ccc9d189fe866717ac19941518042258c294854913fe11a40a843a993fe17b4199c53b02a10bc62d385ed0a6a0546010896302a227c497582e513ed05460a892eb13ed05462fd802112c60814501856910121edc3ff881f100220ac3ce83a9074e27cc501802112c608140a385c102a228041a3867f039e3e1c54f865b13f20de41bf8759272227d417882fd04720ccc11e82ee82a300841d485c114061c6c2d384750c1a1c94501814703da054436186c70cb6152c2fa86da8bf74bac4fb802112c60bb44f48741290517d62bd89f88bdb27fc2f5c4690042258a2f3c71f0e362b3a1bbc3771f21020601080808bbb051c18a82e28aab198c35493e8822b183403b8529041501de03b811485970a1414480a8846700d41194069859601a220bc6130aaa1acc88284168bb3005416245d38022006404045c794fa528c54740dd80ba03722e0c0150b8115b60f4856c893b0f7c24e45c196de27a220ec5c1257e10722e0cefb1cde069c82f43918b820ffc1c845c1a1660fcc70343b39bfa436c1fc90a8873f0e7c1d945bd87f23a122ddc01f05fa0a9a2dccac70aee2b32210c421155909162f482448b6b129c8a740ed82ae03b22d6c53901d516ae21980de8b4b17d41f5425b85fa096a1b6c09906da0eba2d0c4b1064903d607a82928af716842bd857914051686566857f13fd0d569608355158d163e1a38aa08ae715cc8b2458b8a822d4a2c4cdb522b2374a2c2d36726de1a3c5764575a5ae0a9a218d2bb086115ce00a943a8ae3042498b456d83de049405b45698e3616ca2b3caa7155a47a44fb45638d9a2b1a12cc25912c5158600a94348abf1c941f643d186b200a41e880be8a9b0b5c06b854c830b26544c38991030a26122aec015150915361b894ac84b3260c4c78991131a09644c943ed87da18ea09fc13f155114fe4c28991130e26541ab8992896b2a344f88a7f004e2a221cac39509690d961b2831480ab015429042ab8df60aaa297c7190db508b632f822c8a5b08f45be86390c6214b42d044d98cfe081c7c3435b89b20d6a02ac22b00a914b6127822a81df1914077451583c207bc393817a89f742946fc83f921ad0f4632f812486c30f441b0449d851e493a23cc4791fcd0e061c08f74873308641cc4229845212ea1eac6fb09390efe1df83d4876b1764414429d8e4a0a72012c72d00490d863448360845708ac1da40f381e63dd2264c53b099113be17f837088632b34563857713fd0b6616c8a3b147e15bc51b414d806a13ba09ec14d027a00a216cc2d90afa15c45b040ad815a10c226cc0e901ce35d2147c6fb051d130e85190af08f31a8435190da889f0814a0c42db85b6421a205c15b050f11e42ee41f583ea1c4c3bf40b18ba20a1c058439f873e132c25f8f2c850301840b141a98bc2069c14040ad835202b21e0cec91f7620cc7db43b3873e432c2618f30873f3cd486784c121b10e163f4904a86fb002479542cf805202dc1674307864e2ea2170c9a501ae036c1f342d185c20c1c168437b89ae4caa0d4c1a90356385a168c3c505a10b6616c8b6286b73a440708df88683496c88d8ba8864f46b4a5a82e128aa0b4218ac3c505a9040e26c8103062a10046ea43158206421a05bc0d5016d06d62da81b485571bf42ff407780ee14e42968b58836b0f7c155410387fa0fec6ee40df8206037c0da80df212d0b1e0ae852303f31bec0fc4103a126040c84d41f98e061c2c07d40bb864e13f40fc80ba851f1c0c385870f01f5045603b8114836b12fc845414b836a463a054c2c700420a3c05492eb072e380c0f7834081530a3c05482c700420d6439987290522052a147c0a9058e1c941e0802101520b1c1ad8137028a0c541ac8733063a0a3c17782e286b71d540548315058e00841a0c2910dc90cde01083590e661d1218ac38f0e510b1e054860d00420d6407b86b10c5e4bac098814ba95a0b8a054c0a9028205f405493190412463c3aa87db029502be00b82a681530b1c23b80a905224bac0108359062a)) (q (ReplayFast.packedGroup 6 0x1834305862f0c6e00841ac8541097a044c0bf80bd02621d54142806e814f182c317863505f2029c0a78151087a109c0e580fd23ce001c0a540a783361834305862f0c6e18d402f802106b2153c0df820902ba099433280bd014e003400c807908a20a9c88083150e5e51f40d9819102e203d207ec62f0c6e18d402f802106b22fd40fa877f02fe144c1f084af03d2078409e932d09f902f601083590c1612ec317863501fa028421e82cb017a499c12081ba817b10f401083590976156c3758509056a02f207ec0fd00420d6430584bb0c5e18d409c81bf0412156c0e281eb0375054616586eb090904e607e802106b204f430584bb0c5e18d410491e70dc607ac1e4848481fb00841ac860b0976017c0a881bd01fa134c25184cf00520b2c026c07d009903f601083590c1612ec306862f0c6a017c8a0813901fa1c3c346865107aa0f24014820d024903f631a91410c1618bc010835901f906f60a8802106b2182c0cd860d0c5e18d402f854f2282199407e415180420d6430584bb03361834317863500be054433a81bd0a9e19940e6c4a5075e15920dec63500420d64317860b0cea112c25d805f093e44cc2ba86f703d207ac1e491af090a1e9c165930c82a306f4305819b0c6a00841ac84bb0c5e18dc02f81cd1892133c1e48427002a054405682c503ea1dfc15a856c839b00841ac84bb0e5e04e42a0848507d60ec20dec02106b2182c0cd805f0c1a18bc31a854f0cca029c0de41bfa63e0b2a0dec6350336017c8a085290c6e008400a816506aa06141ad83cb0399066e31b8635171505c6892822b279d04c602f8c49263218bc31a817102620c920b8c62f0c6a062a089c05f189218bc31a8c2f260a001c21382f9064a07d415a40cf8c5e18d401083590226033c3048054819f033c0ec8112819f044c0678d1f0c5e18d402f941125d605c48ce818b856a0be20b8cd1f050a4214624813b0263139c15c41138226182c3179411019e40bc00a8d1f0c6a017c010914108ca04c40cd81bd03ae46dc0c5835b066246bc0b884ac837b028c169930d095a08a20cdc01508ca347c17782e5151e066c7d9832d05863fec7ef82b5045104c601080150c5e504431a914108ca182c09882a305de3f7c1618fb30337075c12f937906b504c631794ad03ae062c1ad8beb235d044e81780150c5e017c010835925d6095417186b10262066a067c113019e40bc00a862f00424bac12a82e3018a066e05794ac8227347c31a80cf205e0054317802106b2504430592ab0976142425782b502820e7c192850b0512149c70140cf819e00841ac85f30a4102e695d85b8808306440a0817106220c5c18e8759263e05049338113042a077c04680410f9a064419780f70622200c18e819b050a1b0405c8223232215ca05cd379092e449405c8147062902e65d480b883370504933808d00821f340c8832f0151044e089814124ce023402087cd03220cbc89d820b1006125c0a3831501ee4de405486f5059615ca089c14124ce01043e6808d0e860644197913b01ee200c1938ba902260a420c8c7130e024c9402f8b7d047a05cc0c7cc49015105ee5be823d2619045639591d481e705f414486c0818b0824062814102f64aa40108359090d037e010835904ce186a062c20900420d640a080c5022902f605e83d0818b063c06f802106b2189407980c4831f0e4c0a081ef0a96151c0c78209038602f40c8825b078906461048141031e070c05a802101ba1d5208ac2b1090e4aa206fc1410412037c21a92a881e71ac409840df84121722061c021165d024e31f80c280bf18dc0dc805e80d310e4165405f80be01a41658c2f11724c7a034c19100be252431b86350c5e00841ac82f90a1201a40fc80930a3d01a631786351292017c17c84af056a0644305863702fe2fd403484390336008408a801500ef0b148414069832218dc02f860b0c5e05fc5fa863512920be425782b50a1203cc3068261004201a403b81bd01be13d400a898b15262ae455b8bdf155d06f621e8007002a31d4162837680ef066c03b406980be0be431781910c6a00841ac860b0c6e252425782b500d214ac1538beb001e06f2034c05f05f218bc0c886350c6e252425782b500d2003c04881bd833651c2034c19100be18bc31a894905f212bc15a802106b20a940df832500d206f4020854c837f18dc02f860b0c5e05fc5fa863512920be425782b50a1200842208007051609240df92fd064906fe1ac813909f1064602f89490c5e18d401083590c1612ec28484af084e183431b842b01be13d40c882c700ed064600a898b157211a484140f380be182c067c6350c5e00841ac805480cf07840f7817a80bf0ea44a486370c6a18bc0108359057a1c0c1dc80f70ba606e40798191055a0a64316805f0be617c40678067072a005432d84f707061d84975859104aa06fc3d840f38042252415e86350c5e0d64079862d095e1a02079c637004203dc2e983b912920af438183a90c6a18bc1ac91a1127629ac15c80cf22f201dc07980150322211459683c0832300840ce85d306b200ec0b7826725d619841b685dc80bf067401c929501020644104805e80ef06e403b43b9985e03da15ec63500420d640f982bd0c8a183a057d4a1015e131a1d4c0210ece03da078c0150ac214ec9a240938be205fc04980f0871f) (ReplayFast.packedGroup 6 0x8ce119867a8227044c426413f827e261a0ffd25b052107f60b281ff03fa261a0b8c42b1671037e0b880de846705c43cf422f82e20aaa115c171097108a60b88286844705c415e421182e20ae2107c171058d05e60b88178823705c408d405382e2014a105c171090907e60b8880c83eb05c43e741f382e21bd2035c17100d506be0b881ae83db05c42d141eb82e214420f3c1710a1107960b887da83c705c4197411d82e204720efc17103d907660b881e483af100485340d581aa16a20dec78d0731030e4b281bd049e094c06141bda3822594392802106b250b4286822a818f031c0de41cd8506028a0e0c2ed004226520dfc14109e106f60b2841b084106ee91e860683371cb407a419982e208243d5402f8afa00ba0c8c03f06e1055e0ab8ae5007a098411d415782ae06446d782692765064613e93b282af09ec9d940fb89c6017a07ccef108723bc40c881711de210f470781571dfe06646c080fb002a0c2423080f90122110c2138ef500ea021c01687490f76104446084bb0c9e194c0f9409188c202420ccc43d1c1e10bc2138363000e020c77b8ef504c2110c0048eae82af3bc42178ef702ae0fec77d41579de2055c07d8199084e018c01f83cb087a072c77e8309260a4dec2a5802505d23b7c34f82d8833336041ff8191885e3bda0abcef3085e055a07dcef1085e03ec04a8d8081f73bc42138ef5085e3bdc21e8e0f07fe0ff41f98eff1df63bcc07d9101263e0034757917304e60636221800881f714f431780fa81e705c4079417780f205da0c5c07900fa19020c2c7711032024a0bfc1a7025905ee2f082b3046505c60b886470e261c0421780f482e30e9c1d082a082d701e403e802882bf0e2482840ad815a00540b2415787e23bda0a8c51505ad052e02f87de828b083c205413d87460b7a09cc0210dc904c60ab8270819b064c0664113840e008422740fd87b60efa07dc5f102fd03d600b863a81e712e415240eb87220eca074c48901d2078c0f340e9867a3dfa06ac0d520420fcc6e340d587e20ffc6df40d18a2e0b82015d31d0055033e14880f6817b2f5488040bb802a084205ccf750bc2421a058c3870651025624683ca80eb116c31480d108ae17c41af80750efe0f7c2fc83e30bfa17542af83ed244a07dc3958095052200549a280f10ac203540f781e103d20304038879b007a4fdc2eb80ed070e153c18680b108d60bac2ab80a12792263c2b78184816307a40608375016216440e340b1802a4d142b08333096a096401382e5153102562f8835f0bfa0a3203ac6290dbe504c3bf4055a50617f494f404f864a2de46264025804a01546c7827b1ddd009601280b11c41009602a8d8f004a013c7a140258142008401286371e6a0054073897080ab02540588e211e2210bc02a8f4300ea3b042f08f3501ca109c79540b1887a3c4204ac0551e8601d413a8ec080eb46e497580791dde008457e8ecd00aa3d0c60b80750162175c05c82c31dae026404a87cf1e7a1a8c079856081733bbc766801515020eac78087f106160cb48ce8a7c81633bbc0108afd1d9a005400f815f054a3b5c1618a8114fa0eac19687f11e0101d6010806995fa028a02acf110c6e3cd401080070ece110c13082891d8210f4213837d1c41013e02783ff1e69013e2178f10809b35bc2de8e9280630a341318fb4802f009421f8016804b005c034805f004a05ec317863503160be4306862f0c6a005c02f802509ca0ae4034832100420d6402f86350c5e182c3068017004a10ac27282b9038200c42a780550b2500c600b802500be0704317863500d210e4305863704c200841ac85b7009a0d44295844b01f605fc986816b02e604dc0a280310e4e0d92018c02b0f4e013c00a8381198a08bc3b587730f021d1c2c4803100ea03a473d40558d161f9a026c3b7072d009600b80690872013417c8017085618bc31b863500420d64012877f03ea07a40f78297016d009600b806900be10e4294860d0c6e0084012858d244e01541d083a7074a0e8c1208015072e0594058855d0ac2039c4ca898301d6261a058cc01034a32c2012c2f9002e01a402f84390c1a182c31786370c6a09840108025009e01545be931d048200541628c35048631da02ac6350c5e005c03481bb05f100961ac80250052335c2a784e3085207ac1da4025a2e610ac012854f0dae05e2012c5870b22176400a84cd09c615ac294860102ca00941bc82ae804b00945678acd132a2b242f3820516da038420282f10d162bb2012c359004a2b1c0138a9b0c820bfc5bc8402804b1b245958acb13221c640fe86e112b220f407087bd080d005e31786370c6a00841ac819b004a003c00b801f05f20b3c02a843d2202109c05880bb002a0b140b280b9019d02ee0c691e6814f0054048c1cb058a01be056816480ab017c012801700420d6431b801f001e18bc167917305f2066c306860b0c6a0b2c32385090332024418a805500de1c0c9d0930d090902462838091088101be0cd82cb0c8e1834305862f0c6a017c0108359089603ec0f9854f261a0f5202ac05504bd0096053819b0c1a182c31786370c6a017c010835905f200942a7815d0cca02f4006937908a244042208b090efa0732012c2f9014e01bc16581490ce618bc31a8025090a13f41d283a3263a126c1cb80ba80df109c1e4805f1892))) (q (q (ReplayFast.packedGroup 6 0x198c00a8971040602bc07d853706ae093452288010ffe20ac40f81cf14860bcc33c87031f0e51cc1d581fb02c902be23b802c805f02bc1a580d70002005401781610272136407d4139802a489c2d68164805f00b400a818f015e0d2c17680d7000200542d382070a7e3e1c013c67905e50006013802f00020d2c0574001802a009c05d813902b600bc0a4813b01f60eb4058814705c64a5c1eb802d08c209ac52a814302ca08248be8001060a067429492a90b6629143fe87a51702155a0a1c01512e20b8c0168461246e29149f982f7233a0a2c17084628277152426d402f8272009c05d802d08c200540178a5314aa04ec0cb81648277005452a813b149a25c4101802d08c2489c0a180fb0a6247ec142865b090504ee0ad80150a8217dc88d91170276293a017c13902b6009c05d8015015e035c176802f131a15042fb911b222e263c09dc47f05921b346988164805f0bb40168461002a04ec07d8207005e14c48fd81652476196c0a78162827719f400a922702ca07f4302853319dd04e600a802707ae00b4230825502c204e409d80af01ae0bb44c6815501f6489c0b281fd0c0a14cc6fb4155840e1ba209dc139004e058400a825507ae02ec016846112e2294c52a8a4d0406055409d8165244e050c07d853123f616cc91d865b10020de43ce93b9064504ee0168461002a00bc9e280fb0f6611cc3f2939b149104e600a8255004e02ec01684610276059409c819714a904e601680150272063a0b0c01514860bb44c1413b828608242c541398a821ab4016846105c6051c00a80d7005e05940a1820903922c0c16480650272307c0b086c503d22d6a013c0bb002a2aac5568719004e00544c39227155208140a18a47005a118417180730c0a09741a4853b079a2a3c2d988010f7a20ac09d8aa525c208dc32d8aa109060fba09dc69324e9009e00a802d004e02ce23b8aa8804f00544c38a4700e600b4230801502ca2ab40fe8aab130e291c05d860504ba0d2429d83cd151e06f40ad80b10292009c54c82f705e602cc19d867915fa132432d813a8167005452382e304d602cc12984ba837b505c6888679284d065e017818f88ee03ea0b1c37906fe0c8c17b898481af00540e08aac815f00544be82ed1555015629b8554805b0b8c057805502c60054162872b005902be057816305c600543078115058a0a1c22d84270532085c058d42d04a900b60a3863b015e058c171826b002a24ec8d08223037a04e4941912706ce0afc0f080d7058a16fc0168439015246e405840af85c609ac0a380af0e89058e0c781470e8a2b84171801502c60954166884a82c7051c0cb82c900ca058ca184197a06200546e0823f04fe10f418d418f84d6051c01082e3031e02be14e94ad018602ba0c7c02105c6051c00a860f044646842f78139224e52b40f7836b0686095402f818f06c640420c7c18f0ea902ce13080a922a202ca02dc0c7032e016a06ccb3917ea01d406c428b802e46820eec1dd09250a2625f8bec850f118400a82c905c64a7c1624285a7024f7a13dc0170d8109c602e845e84d30c64065420b80420d6423782ce82f3082c0bc854e84cf35b40738dec84bf00dc12f426599262dfa131cb8b0a9d097e087877322a61dac3ea85c30b2a15dc88f425b8e5603d212cc23b1c0504a617d81291e0d076e084823c838f462c8c481c70475006e00d81da8487006c40741b7955206dc555423182e60a4a0e2c209038a33b40f4823b231d03ee4c882ed14a1023e9838ff4811b005c315403b82121304988401b803600ea040c08d011e07d201dc03b0891006e21e801a807710dc00d402d81f6017c31a862f0d6e084200dc02d084e00b4131801b085e0f7200dc24325fe00ec217801a807710bc00a803b0796097a01dc243096e13b412d840c805b00b46718637089100b613d8263005a00ec3e282588077337439c87f701023354200803b1705020612184eb09a22fc41348ccc807712dc66e8449048616642cd859707ea32ec031842319821f4c12d85810f922fc40d5877509be00ec6558ccd01020c643dc8261046230aa016c44904c609945c1842319820054016426584ce09ec66e826302e62fc401981a70892108c660801504c909a6260849084b309642244267889233542008b8307ea32ec1ce8601048618e41088b290d8509963e987c12669098e5de842f07ed096e043859d0b321fcc138425988461f4c660424384ca11241218263050a09645de826717e210cc66e87d30f8a1ce412d8ccd097e30fa12dc44904d232ec12d844907f218dc671428584c6099c132825904860a1422485990b2e2ef45f88cd519ba13143e987c90f8a1dd43fb8581035632ac18b8c2b0c6e2e54671428584ca09ee219844884c709941318cc084d3485c28985d10fad099e13282631982090c12c8265089209a45de8267089109c62cc8597297d09a6265843319b9099e2cc859708661f4c5d78cdc84cb098c12c8243085e0fdc1ee826508721032132c5990b2e1f4c3e287390fee099400d84cb297d099697e84dd096e30fc1ec42638846109c224425f888e00b604387d30f8200b212dc1731705096621b843d0891090e1e3842f19d108be04b822e84831a7c99791cc847b00dc21d423b80420d6403e8079033101ae03583e683a30574104819903a244ea0d6c1ad01e9) (ReplayFast.packedGroup 6 0x4e13d802125b204d41888012826b4b640108321185e04d4010835903160dba09ac0c70d3a1582099cd5d1ae235e401d8d5e8253109c19c91ac822b1b7ca098b388033133c2898018817f1744127813480df072c03740998282082409c86cf00fa0c7a04bcf151e660fe46c4406b841207940358b3903b210ac2168cec81131114208406582ea08ac0b5405d8882025c0f081e908a601ac289848080734f3c42586fb0d12098a015c0150a1500a60908c5b2862000403e802100564a7c312845d00ba05cc5fa822f081200e4014852915c2523c3a2863b002a042c2b08717083210ac0e281fd086216bc3fe87ed0ace0d1c12885c680570004130803900420d640908c5b00560b04313811500ca05cc00a9431058a01a405f80b905f60a3403e813304960eac3b7820d03ea034c1da8298810b0d640b6817500fa01e40f68641011207d2015c00104c200a4010812118b600540b98147010a096c0cf82c502da05d403e8079047602fc18f80dd005608bc17d80b9043241d2042cc5b02420084014809902e604a400a800104c200e40a182c5017e05940fe810b034a069c7e8876f010a0e5c1a8802b05f6107c3b58781027e0a6c9fa89948133504c152809903e9050e000814704b504fe8f98c530c2a0a7a05fc0291cf502d6548858f156500e60008be90e5a06b2014cc5b024200840b98081007202fc0cf83590082050c09f8001051a018401481010169050e090802118b6020401c80bf244e00542168bf5058904fe13083531f2900ae62d812102ea05b4a1891c900420c6445a8069061600ac19b92eb0676044c16e856082533c1c78183f11e1d039e3c892e51e1d02d605c8128814b4c1405940a1a206168200cc3e507ce174400c40759c6a3a9470e8e9704ee0312021c239220234ec2768268800b00144098606808310dc0a3814300860084050922503ee18ec3a280a50e2e1cac94e8041092e4de405f87cd019210fc09d837524e6031c00a856102160594218906520b6401c09f86a3227a039a020d13f00420d640218041014a02d421f842d090e13fc02d81c704b20c2c06e856d17ea01d499d413f8216119c00a93f9027d050e00b913e82771894105413982b205da09ac5d50369049e00a8542804f0c5c0134117844e0ada089c01505dd04463218416821700549a240fd871a040a077c4e90795037e0c0854707cd030e01083591672030c22f8639045102de24580fc80b702d439e8209036604d406f4031902239f2009c001028e02cc01880f5085e004a018c0010166005c1468061028e003c1848639029204dc118816902de026ca5a92fd0241004e0008017051a01840b98149028e000407a8013002e0a340f9855d04220c8408b852d05ee00c408885aa80271c9c0098001028e0c2416a82d704920e1c059809903c5004e0008017028e00540938309063a028c125824901de1c9c16a8295029205041c3816503fa0afc04c81f900b61a745678abb153a15fc12b400f8026003c0068386813702dc014809b0efd03fe03a83ea80670eec71480331d61026e04d81d881f700844c340e78042263a06bc591079502b60e580ac818b0614087400581fe1ddc196826f04f2001412240c380c609c2023c03d008e05f205dc369287605242c540b3802e0a4a02ac055085e4052058c05f0519015680a8055205a039c21e8e5e80ab4054010805f002a00040a3922501ea07dc3958991084e01544ca8165087240ec8f6856f131d02be25893cf189902367308e5d1cc6097c71240739be611146f54019803245e202ad485130d00fe00b860e8077178c01d402f84ea17840dd40079dc2001c2178ee6804f0c6401240079dc2042c01380071afd009e0178ead004e3bb4770801722a100be0138eed1dc209cc01785e3004a109c7728009088a3b8c2f8808d00bd00be1398ee101ca0652013c461004d00b600b8000800f00b4770800704c20d8a016ceed005a3b8c1f8945d1dcd00b616482611dc2001e217843d084e3b9c7068ee5005a020c003818d1d5900b60108359005a35fc01f8eed1dce00542139101028e0fc43f78ee3058a127406c402d9dda009e1ff8ee680034bac0108027000209ac0a54027804e02ec2a58000804f00b400a8027031e14d4013802d000200540178a550af21c8c10384610b661ffc40f8723002a11b452280c502ca0e2c9488a4f084610cc8f2402f804e1c8c103802d08c216cc40487b70002005406b82ed0af200bc0618982805f0d149e2873f02ca03144c24027800200b42308015155a291c4c380af15521c6c10285790b6220043f2879d0a6a01cc0138a8f005e180413e826d02ae4b2487c82f5154900be2308015080a0f3417a846f154a48145504027802a261c52380730a6a081438d802d08c215e42d887fd0fda1c94135814706ba1b1c01386010c12054c202867515320f34553849903121564a038aa4804f1c94171815704a60d82000c02d002a00bc0598015005e2aac0008aad0cc6261c52382050a6e15e402a816509aa2a64013825504fa0bcc33c8112804f4eac7c38027151d015600a802f155a000410480151556261c10285370b4e198c52384b7005a118417181470282015412a80b104fa4a5c0d89253036e0b2433c93a1060a174c25084b280ab00544c38205148e181402a402f800200540178a5314aa)) (q (ReplayFast.packedGroup 6 0xd2007c00b005a000414980110052003c0308227028e17f492d936f059e0464518400b805a421c8088f751e0e11343b887a10ee6454c01b801100020a4c030801b044e09840a3800b03c2084c0ba90830d461c1c1fa834f069a420483483ab065617f45d4936f208e116c5118104801700b400082931eea3c1c00d801104c2051c00a825b0c762b84a08800b004a420401480bb03aa420a01ac0bb21050096419810921121c2425b84248017421c8088f751e0e11343b991530ed61f5401b863d004a420441981090e0e42243849083096e15ec0b6854f210a14049a3800a804b192c32b8324803700b40088001028e00540cf92ab282205041048f07004a3dd405c801b03b608f484081070cae3fc2012c0212022000400a8283008237548838e7b01c2119200dc001005a050410481391e0e051ca0880212556067c008822704c200541498f75017201f407381db047a197c3b990810202454c0b5812d096e19dc8bc82db03ca034c2b040118002005c0108fa900223f44161814705a6404400cc001028e489457094111096044a008c001051a08e4148814700422b4c051821b03ee504408681d305b61582006c14722a2066c8a8931f001a15040b6817509c205240108079012a0054041843d03ee109c0e680f3038a036423580910021003698f8149004202540a380152392020c02580bd02a2019c97580f100aa07dc21380c3058a003498f81490042051c8e49151002a020c0258011017a05440788561087a010c23c4011a2a201e40a48021002a020c025822509c24dec0b6801100de0c2c106812500ca07dc235401181024a52006d1510096089498f80d7029e01e429381c5038e08240f5805b06164dec116400b8b26135c2718522801305040e240038872109c2178009000203bc1e5937b096e003400b8003010e004401a80190bc6009400382350ed61eec00d8f371e663cfc2a98411088a002c78e401b8bc608d43b687350ee2206400d40258012004400c80ef26f60f2c25b800d0002005c0018439021e1dcc3b8876d22a6206439a931302fe178c86e903500371e3c34f85cb0c0d0066077937b079612dc006842f0002005c0018439004a006486c812f219d0066077937b079612dc00684270002005c001801108720064a2f85e101c900660778025006a021c00083cb002e12dc9bd84390032437c81c90e1034e11343b587730f761d343fc934e803303bc012808700020f2c00b84b7087200648729041089a1dac3dd87d5082a1734359401981de04bc0124011801a03bc9bd83cb096e000400b8003085e109c00083cb002e4dec07780111d6e3afc00583f11d650046217842700020f2c00b937b087200447cd8f9307e2002c7c24011825e4dec217842700020f2c00b8f971f1e0fc40058f80800710e421e80031c6e389470487cb1c6a38e471885df012618fc1324003887a000c0128e9b0ae23a9a001c439087a178c0088e1f000e387470c869f0c7e154c144881d10461f543ba84950006201a008c5e3087210f404680111d461a7c03a4011821e1db439a8771103210f401d8e990d3e1e3c19a847c801b4dec0778439084e10f40068e8d1d1638b4744803b1c2900361e584b726f603bc0008439084e10bc00680170022006400d8f131e420fc4794401b8bc6043c3b88819003642f481490c50d3e024a00dc03b026a427c1f890b48033009486390c903524302008cf891efa0fc47c6400d87964dec213842f0017018c2c2854101fd002621c8427087a10bc01c8c4921d20034004800b0bc608d43b98011003236dc159801a803343a42f182350ee61d343b587bb003200fc1598dbb034e132c0978c5f1b720e3c6d840199b1a35f462c861708862e7400c8d8a807f08643d4835b034e00fa00dcdf11b0e132c22c40119892002400894b504410046213842f08b62de4151400b8872109c7028025002237ca004c00d0072109c2178009001a312401c8439084e10bc005801b1be2132c6c3401b8bc6006c26580e51bf1006e2f1803e801710f462490e9001a178c11a876b0f7600e421c8427085e013c02c8087001636346c58d891b0a154c044400b810e0ef42f182350ee6454c3b587bb043a038c0398dc5172e379c6fc8dff088a042488f80c50222104c398800b03461a6434d861100ae006a039c1a7002a140a02ccdf11b0e00ec6f7404f887a3124874800d0bc608d43b9874d22a600e421c8427085e013c6f88d8704ce0f0a027c5e3009e03946f0404f810e11fc87485e3046a1dc440c877322a61dac3dd804f1b8a2e5c6c68df901c6111420984110b9a184430985590cd21eb434c869b0485013e2f18011007f03946c44011810e069c00a814c801b10f462490e9007210e42138d9f1af636ac6d38087034e04bc2658da3099e00446d49101001a4c246ce803f0be613ca01fcd9f077a364410f8059197e041c6ca8ea123ca02ba008c4cf085e180407491010a26004405040099bfa01cc0048df28073312421e84391aea04cc2679101087a35e46af85e31aca43a411a877110321dac3dd84391aea04cc2678d5d0996109c6b6842f1ade0034008813f1aee4c246b5844518b235840a18697007e17cc01c804e8287178c37386691ac617347508551081d04fe2f182350ee220643c7863d22f20fc42898d6a826b4324794803b217d) (q (ReplayFast.packedGroup 6 0x18dc00080150c7218c40108359084611dc21b92eb0296014c01880092126059421881ab23ca0e5c1c24005803200142178437004205cc019863700020a34219842304c218e4318801308ee001c2f2824b0036005400f8f7920f641bc7ea90991cfe405c10e801d0c2e022c0bd85e1005e11543b582410d2e41343dd87d521360844123933718b20c3c25b908d016e023a00fc01500463c1400f8e78804700540118e291cae38447218009024e10c43b585510b9d008e00a8023003e3ac2011c261003a067c0d384311da23c3c2a8848f02f5001e31c86310c6e004c010835908ee0a640d7861d02f1001601080190866108c0008261085e004c03491c90036001483d801520de3f543c18fae800b008400c8069003610cc211843702e600042178005002a001c72b801f834e00760048164800b4724130842f0c6e004c0048005239200540b281a71c7a39dc72187831cf1006e0428000800b00540b28e11035603e4013830b1e1e1a7c2ef8ec31db217a400240198026000400b8019052601042178505002a10cc00481650036069c0d585db062e007200dcddb1776426200cc001002e004c62d84390026000400b801f1356316c21e804d084e035413084fb004603ac00d84cb034e007c4d58c5b003203a4096850f22a63424410863f025e1e3c85c40238b3e02ca00fc1d71bc20fd46fd401b8016025a00cc1a709960b44087400f801e004e00d94b50026000400b82908027006ca5a801300420d649c58063000205cc866936f26ce144c00f83cb0046010403482390fde037c97581f10032026401584330856164c01d80448033006c9b7801f002652d49c590cd00c6008401180df03e24bac03483cb26ce144c0b98019086600ae03d855c80330084009801b004601a49c58001296a018c975823906b208340fa80dd045e03049b7801f219a037c3f78041079604ac1e6863b28e21c5c2b585d90042404400a80190216119405a82051641008e00d800127160f4a00fc01b26de004c9b385130bf22bb200dc01300460004237801b0bfa4ea492d802106b20aa45d4830701b649ec00f8064803711bc000801700360a3200fc19303e9000e000826100e2000a00dc6250026008c00080170042018c1ac803d001a523c3a281f702ea05b404d801b0a2604742a784cd0026010402e401b8036008c941803d0026000400b802100c605b4312835902ea026c00f82a5030607dc3a2948f001a066c0b9856d02622ce409e8171085a11ac06380ad20060054085846908c9006e011803d00260004010806302da18941ac81750136060c00681730236114c08f81230c4a005c3a2831315c2066c18582fd0082070c0639003003600ac57680d88047008c00b8291004600d492d806d0bfa005c312802106b200dc23781f704720a6416782a906022ea401c927a806f00d4011801324b6145c0ea85fd002e11bc14c81f702ce2ea4183830b24f601440e98658806b02cc011c01300464ebc0548c49084e11bc3aa8b388047004c06882e1250614641ef90f9067e11bc93d83030531004e000801324b600da009c0130256017c0108359017e446ca2791248027008c00985fd24b652d45d4830701b611bc59c927b013a11bc02f8ae103ee4574010835905325144254837302d6455a009c02325b2017c010828d052200f40518041163a00dc23d815d00262b4ca09810d01e6078c055821507be00d4219801501e2032a01ac02103ee074c0214013806e017c1488b1d051a010401080a300460d64147820f006a18e40ef81e706b212ec10781bf084600fc0b582e7013e019c18e8012807f03342da403580be0a3401b802106b2083c23d802300820a4403180a325b206e40068035007e0dec021c0150ac20b14261403f86b2110411980a6806f017c148806300420a34051802307ce00dc08a8034806f017c0218290806b017c02081bf007a4b64006813b01da033409b81e1018e2ce421584710159008e01180f7032200fc02f80fc804700fc02f8035006e496c0118ae122b900de0588035807e00d458e819b00c6017c01083172392028c01d8ae100ce077401b9367022a01ac2354035807e017c1498291020652d40108359263e04a401a403f80be00fc023804303fd011e01f80f7008711bc9b3403f807e010c5b48037806e4572021c68f0d160a6201fc2c901ed00de01b805f00420a3421783170632028c9758433040250ac2ae403780be033c02f803f001a00da01fc00100be146c01f83df0c464d5c010819b0162028c12d801501e201da01fc05f0a3a00fc07b91b9006d00fe02f802106b202c418b81f7019e4bac03c804703ba019c051936f03320454064402380420d642fe806d296a1894237819b00462ce40e88a23016608cc082403b8e0a1be407a4039822e4cca01bc28d000100d62fe83410736496a012c32525d6008421c803700be00e4217842726b60f2c57094b9096e019c8ae9357167219cc9b381870502098401285d901e200d201cc05f034100de0528000806b01fc8694003a60a000a012c0170532092c051828c8037057c07c400b8092002a008c5c509f1003e00080170051002e0a3802d0e8a0004008800b0506375400d802d2022051c00a8021244a2b840208e7b01c203ec23283ab0576411a005c00f001600b40008293028e005412d817302de) (ReplayFast.packedGroup 2 0x2d000211840098029028e00b400084610026109c5fa80210fde1762000c00108de004c0008bf5084e003a000c019002600140038001002e00a40068002800f001400c801300be048421c800d0796109c21e800b004a2b840568001061e05149458010800b0014219842f0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32982 : (runProg 6 (evenMask 217) (s32982,get4 s32982 0) p32982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h34 h36 h76 h88 h90 h92 h100 h102 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u120 (R u118 (R u102 Z2782 102) 118) 120)
  have u114 := (R u120 (R u118 (R u102 Z2791 102) 118) 120)
  have u126 := (R u120 (R u118 (R u102 Z2793 102) 118) 120)
  have u86 := (R u120 (R u118 (R u102 Z2795 102) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32982 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,Z7624,(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R Z5086 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1838 36),Z6142,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2647,Z6871,Z2647,Z2647⟩⟩,⟨⟨(R Z190 u100 100),Z4144,(R Z7748 u34 34),(R Z190 u100 100)⟩,⟨Z990,(R Z5316 u86 86),Z990,Z990⟩,⟨Z2084,(R Z6410 u34 34),Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R Z6998 u34 34),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,Z4456,Z406,Z406⟩,⟨(R u90 Z1271 90),Z5659,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2189,Z6603,Z2189,Z2189⟩,⟨(R u127 Z3252 127),Z7127,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R Z4784 u86 86),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1508,(R Z5990 u34 34),Z1508,Z1508⟩,⟨(R Z2370 u38 38),Z6737,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3517,Z7259,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3848,(R Z7657 u92 92),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5168,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1951 102),Z6174,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2826 63),Z6900,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,Z4212,Z7776,Z247⟩,⟨Z1063,(R Z5365 u86 86),Z1063,Z1063⟩,⟨Z2116,(R Z6474 u92 92),Z2116,Z2116⟩,⟨Z3087,Z7030,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z450 65),Z4540,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5743,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2237,Z6639,Z2237,Z2237⟩,⟨(R u63 Z3271 63),Z7145,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z676,Z4807,Z676,Z676⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6027,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6757,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3585,(R Z7336 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R Z7684 u92 92),(R u65 Z66 65)⟩,⟨Z939,(R Z5193 u86 86),Z939,Z939⟩,⟨(R u102 Z1972 102),Z6232,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2921 49),Z6935,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,(R Z4282 u86 86),Z7807,Z300⟩,⟨Z1129,(R Z5404 u86 86),Z1129,Z1129⟩,⟨Z2143,(R Z6539 u34 34),Z2143,Z2143⟩,⟨(R Z3121 u92 92),Z7052,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4660,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R Z1392 u92 92),Z5838,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u76 Z2272 76),Z6675,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3328,Z7169,Z3328,Z3328⟩⟩,⟨⟨Z716,Z4857,Z716,Z716⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6066,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2505,(R Z6822 u92 92),Z2505,Z2505⟩,⟨Z3661,(R (R Z7424 u34 34) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,Z7724,(R u65 Z117 65)⟩,⟨Z970,Z5218,Z970,Z970⟩,⟨Z2030,Z6272,Z2030,Z2030⟩,⟨Z2976,(R Z6978 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u24 Z365 24),Z4328,Z7841,(R u24 Z365 24)⟩,⟨(R u24 Z1187 24),Z5462,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2173,(R Z6558 u34 34),Z2173,Z2173⟩,⟨(R Z3201 u54 54),(R (R Z7108 u34 34) u92 92),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4732 u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,(R Z5868 u126 126),Z1478,Z1478⟩,⟨Z2342,Z6716,Z2342,Z2342⟩,⟨Z3460,(R Z7231 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z744 79),Z4896,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1809,Z6100,Z1809,Z1809⟩,⟨(R u49 Z2545 49),Z6849,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3716,Z7471,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3764,(R Z7640 u92 92),(R u1 Z15 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z5127,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨(R u120 Z2678 120),Z6884,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4168,(R Z7753 u34 34),(R u1 Z207 1)⟩,⟨Z1012,(R Z5323 u86 86),Z1012,Z1012⟩,⟨Z2093,Z6428,Z2093,Z2093⟩,⟨(R u127 Z3051 127),Z7010,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4484,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1287,Z5689,Z1287,Z1287⟩,⟨Z2204,Z6612,Z2204,Z2204⟩,⟨(R u127 Z3256 127),(R Z7131 u34 34),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4791 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1515,Z5996,Z1515,Z1515⟩,⟨Z2381,Z6741,Z2381,Z2381⟩,⟨Z3536,Z7265,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R Z7663 u92 92),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5174,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1957 102),(R Z6194 u34 34),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2849 127),(R Z6907 u34 34),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4236,Z7781,(R Z270 u38 38)⟩,⟨(R Z1075 u117 117),(R Z5369 u86 86),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2125,(R Z6494 u34 34),Z2125,Z2125⟩,⟨Z3095,Z7037,Z3095,Z3095⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4624,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5819,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2242,Z6649,Z2242,Z2242⟩,⟨(R u127 Z3297 127),Z7149,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z690,(R Z4812 u126 126),Z690,Z690⟩,⟨Z1606,Z6038,Z1606,Z1606⟩,⟨Z2465,Z6761,Z2465,Z2465⟩,⟨Z3595,(R Z7355 u34 34),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R Z7691 u34 34),(R u65 Z70 65)⟩,⟨Z949,(R Z5200 u86 86),Z949,Z949⟩,⟨Z1989,(R Z6246 u92 92),Z1989,Z1989⟩,⟨(R u113 Z2943 113),Z6941,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4290 u86 86),Z7816,(R u15 Z320 15)⟩,⟨Z1155,(R (R Z5411 u86 86) u126 126),Z1155,Z1155⟩,⟨Z2152,(R Z6544 u34 34),Z2152,Z2152⟩,⟨(R u63 Z3127 63),Z7063,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4678,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1403,Z5845,Z1403,Z1403⟩,⟨(R u76 Z2281 76),Z6685,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3372,Z7185,Z3372,Z3372⟩⟩,⟨⟨Z721,Z4878,Z721,Z721⟩,⟨(R u102 Z1756 102),Z6074,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2514 49),(R Z6829 u34 34),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3670,Z7440,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R Z7734 u34 34),(R u65 Z128 65)⟩,⟨(R u24 Z975 24),Z5260,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u36 Z2048 36),Z6283,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2989 u26 26),Z6984,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u24 Z372 24),Z4350,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1194 24),Z5499,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2177,(R Z6567 u34 34),Z2177,Z2177⟩,⟨(R u63 Z3233 63),(R Z7113 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4761,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1490,(R Z5907 u92 92),Z1490,Z1490⟩,⟨Z2347,(R Z6721 u34 34),Z2347,Z2347⟩,⟨Z3467,Z7239,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z748 79),(R Z5057 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),Z6120,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2598 49),Z6853,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3722,(R (R Z7568 u34 34) u92 92),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R (R Z7645 u34 34) u92 92),(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z5140,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1893 u38 38),Z6156,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2712 49),(R Z6891 u34 34),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4188 u126 126),(R Z7758 u34 34),(R u65 Z226 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5344 u86 86),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2105,(R (R Z6454 u34 34) u92 92),Z2105,Z2105⟩,⟨(R u127 Z3062 127),Z7018,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4500,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1322 90),(R Z5707 u126 126),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2214,Z6620,Z2214,Z2214⟩,⟨(R u127 Z3260 127),(R Z7136 u34 34),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4795 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1529,Z6008,Z1529,Z1529⟩,⟨(R u102 Z2392 102),Z6748,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3553,Z7273,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R Z7670 u92 92),(R u1 Z38 1)⟩,⟨(R Z886 u26 26),Z5179,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1963 102),Z6200,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u120 (R u118 Z2888 118) 120),Z6911,(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨Z275,(R Z4254 u86 86),Z7793,Z275⟩,⟨Z1081,(R Z5393 u86 86),Z1081,Z1081⟩,⟨Z2133,Z6506,Z2133,Z2133⟩,⟨Z3105,(R Z7043 u34 34),Z3105,Z3105⟩⟩,⟨⟨(R Z484 u26 26),Z4636,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1349,Z5826,Z1349,Z1349⟩,⟨Z2248,Z6656,Z2248,Z2248⟩,⟨Z3317,Z7154,Z3317,Z3317⟩⟩,⟨⟨Z695,Z4832,Z695,Z695⟩,⟨Z1629,Z6052,Z1629,Z1629⟩,⟨Z2478,Z6780,Z2478,Z2478⟩,⟨Z3615,Z7378,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3980,(R Z7696 u34 34),(R u1 Z91 1)⟩,⟨Z960,(R Z5204 u86 86),Z960,Z960⟩,⟨Z2015,(R Z6254 u34 34),Z2015,Z2015⟩,⟨(R u113 Z2953 113),(R Z6961 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4300 u86 86),Z7823,(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),Z5432,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2165,(R Z6549 u34 34),Z2165,Z2165⟩,⟨(R u127 Z3163 127),(R Z7072 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,Z4694,Z512,Z512⟩,⟨Z1447,(R Z5852 u126 126),Z1447,Z1447⟩,⟨Z2295,Z6692,Z2295,Z2295⟩,⟨Z3395,Z7193,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z727 15),Z4883,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1771 36),Z6080,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2531 113),(R Z6839 u34 34),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3686,(R Z7446 u34 34),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,Z4036,(R Z7738 u34 34),Z141⟩,⟨(R u24 Z981 24),Z5264,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z2060 102),(R Z6310 u34 34),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u90 Z2995 90),Z6988,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z390,Z4364,Z390,Z390⟩,⟨Z1235,Z5633,Z1235,Z1235⟩,⟨Z2181,Z6580,Z2181,Z2181⟩,⟨(R u63 Z3239 63),(R Z7118 u34 34),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4768 u86 86),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1495,Z5939,Z1495,Z1495⟩,⟨Z2352,Z6725,Z2352,Z2352⟩,⟨Z3493,Z7245,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z752 79),(R Z5073 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1824 36),(R Z6131 u34 34),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2623 113),Z6859,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3739,(R Z7590 u34 34),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R (R Z7649 u34 34) u92 92),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),Z5146,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1899 102),Z6167,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2724 u54 54),Z6895,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u65 Z237 65),Z4196,(R Z7763 u34 34),(R u65 Z237 65)⟩,⟨Z1026,(R Z5352 u86 86),Z1026,Z1026⟩,⟨Z2110,(R Z6460 u92 92),Z2110,Z2110⟩,⟨Z3075,Z7024,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z441 65),Z4528,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1332 90),(R Z5737 u126 126),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2224,Z6632,Z2224,Z2224⟩,⟨(R u63 Z3265 63),Z7140,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4801,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6015,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6753,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3561,Z7284,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R Z7677 u92 92),(R u65 Z62 65)⟩,⟨(R u90 Z904 90),(R Z5186 u126 126),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6212,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u120 (R u118 Z2899 118) 120),Z6916,(R u120 (R u118 Z2899 118) 120),(R u120 (R u118 Z2899 118) 120)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4266 u86 86),Z7800,(R u102 Z286 102)⟩,⟨(R u24 Z1088 24),(R Z5399 u86 86),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2137,(R Z6534 u34 34),Z2137,Z2137⟩,⟨Z3114,Z7047,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z489 76),Z4652,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1381,(R Z5831 u126 126),Z1381,Z1381⟩,⟨(R u36 Z2256 36),Z6664,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3324,Z7162,Z3324,Z3324⟩⟩,⟨⟨Z708,Z4852,Z708,Z708⟩,⟨Z1659,Z6060,Z1659,Z1659⟩,⟨Z2501,Z6787,Z2501,Z2501⟩,⟨Z3620,Z7388,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3990,Z7712,(R u1 Z104 1)⟩,⟨Z965,Z5211,Z965,Z965⟩,⟨Z2025,Z6262,Z2025,Z2025⟩,⟨Z2961,(R Z6973 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4312 u86 86) u126 126),Z7829,(R u79 Z344 79)⟩,⟨Z1181,Z5457,Z1181,Z1181⟩,⟨Z2169,(R Z6553 u34 34),Z2169,Z2169⟩,⟨Z3196,(R Z7097 u34 34),Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4714,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1456,Z5858,Z1456,Z1456⟩,⟨Z2318,Z6707,Z2318,Z2318⟩,⟨Z3451,Z7201,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z734 15),(R Z4888 u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1782,Z6088,Z1782,Z1782⟩,⟨(R u113 Z2538 113),(R Z6843 u34 34),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3701,(R Z7452 u34 34),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4128 u86 86),(R Z7743 u34 34),(R u76 Z175 76)⟩,⟨Z986,Z5299,Z986,Z986⟩,⟨(R u102 Z2071 102),Z6336,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3018,(R Z6993 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R Z402 u88 88),Z4428,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1264 90),Z5639,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2185,Z6590,Z2185,Z2185⟩,⟨(R u127 Z3248 127),Z7122,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z613 76),Z4779,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1500,Z5962,Z1500,Z1500⟩,⟨Z2360,Z6730,Z2360,Z2360⟩,⟨Z3500,(R Z7253 u34 34),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z757 79),(R Z5081 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1828 36),Z6137,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2634 113),Z6865,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3747,Z7613,Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R (R Z7633 u34 34) u92 92),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R (R Z5087 u86 86) u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 (R Z1840 u34 34) 36),Z6143,(R u36 (R Z1840 u34 34) 36),(R u36 (R Z1840 u34 34) 36)⟩,⟨(R u36 Z2661 36),Z6875,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z194,Z4148,(R Z7749 u34 34),Z194⟩,⟨Z999,(R Z5319 u86 86),Z999,Z999⟩,⟨Z2086,(R Z6411 u34 34),Z2086,Z2086⟩,⟨(R u127 Z3045 127),(R Z7000 u34 34),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4464,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1274,Z5661,Z1274,Z1274⟩,⟨Z2191,Z6607,Z2191,Z2191⟩,⟨(R u127 Z3253 127),(R Z7128 u34 34),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,(R Z4786 u86 86),Z618,Z618⟩,⟨Z1509,(R Z5991 u34 34),Z1509,Z1509⟩,⟨(R u102 Z2376 102),(R Z6738 u34 34),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3519,Z7260,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3849,(R Z7659 u92 92),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5170,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u118 (R u102 Z1953 102) 118),Z6184,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6902,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z258,Z4224,Z7777,Z258⟩,⟨(R (R Z1071 u86 86) u117 117),(R Z5366 u86 86),(R (R Z1071 u86 86) u117 117),(R (R Z1071 u86 86) u117 117)⟩,⟨Z2119,(R Z6476 u92 92),Z2119,Z2119⟩,⟨Z3091,Z7031,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z452 65),Z4548,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5749 u126 126),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2238,Z6640,Z2238,Z2238⟩,⟨(R u63 Z3274 63),Z7146,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z682,Z4808,Z682,Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6032,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6758,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3587,(R Z7340 u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R Z7688 u34 34),(R u65 Z67 65)⟩,⟨Z940,(R Z5195 u86 86),Z940,Z940⟩,⟨Z1977,Z6234,Z1977,Z1977⟩,⟨(R u49 Z2929 49),(R Z6936 u34 34),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4284 u86 86),Z7811,(R u15 Z305 15)⟩,⟨(R u24 Z1130 24),(R Z5406 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2146,(R Z6540 u34 34),Z2146,Z2146⟩,⟨(R Z3122 u92 92),(R Z7058 u34 34),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u76 Z498 76),Z4668,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1393,Z5839,Z1393,Z1393⟩,⟨Z2274,Z6676,Z2274,Z2274⟩,⟨Z3345,Z7171,Z3345,Z3345⟩⟩,⟨⟨Z718,(R Z4858 u126 126),Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6068,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2509 49),(R Z6824 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3665,(R Z7429 u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,Z7726,(R u65 Z118 65)⟩,⟨(R u24 Z971 24),Z5220,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u36 Z2035 36),Z6276,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2977,(R Z6981 u92 92),Z2977,Z2977⟩⟩,⟨⟨Z366,Z4340,Z7843,Z366⟩,⟨(R u24 Z1188 24),(R Z5463 u126 126),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2174,(R Z6559 u34 34),Z2174,Z2174⟩,⟨(R Z3202 u54 54),(R Z7109 u92 92),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4752 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1479,(R Z5871 u126 126),Z1479,Z1479⟩,⟨Z2343,Z6718,Z2343,Z2343⟩,⟨Z3463,(R Z7233 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z745 79),(R Z4897 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1810,Z6104,Z1810,Z1810⟩,⟨(R u49 Z2550 49),Z6850,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3718,Z7473,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R Z7642 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),Z5134,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,Z6151,Z1885,Z1885⟩,⟨(R u120 Z2680 120),Z6886,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u1 Z213 1),Z4172,(R Z7754 u34 34),(R u1 Z213 1)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z5325 u86 86),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2095,Z6436,Z2095,Z2095⟩,⟨(R u127 Z3056 127),Z7012,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4488,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1319 90),Z5694,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2210,Z6615,Z2210,Z2210⟩,⟨(R u127 Z3257 127),(R Z7132 u34 34),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4792 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,Z5999,Z1516,Z1516⟩,⟨(R u102 Z2383 102),Z6742,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3540,Z7267,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R Z7667 u92 92),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z5176,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z6195 u34 34),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u127 Z2850 127),Z6908,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4240,Z7784,(R Z271 u38 38)⟩,⟨(R u24 Z1077 24),(R Z5371 u86 86),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2128,(R Z6495 u34 34),Z2128,Z2128⟩,⟨Z3096,Z7038,Z3096,Z3096⟩⟩,⟨⟨(R Z481 u12 12),Z4628,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1341,Z5821,Z1341,Z1341⟩,⟨Z2243,Z6651,Z2243,Z2243⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7151,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z691,Z4827,Z691,Z691⟩,⟨(R u24 Z1617 24),Z6040,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2475,Z6763,Z2475,Z2475⟩,⟨Z3596,(R Z7356 u34 34),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R Z7692 u34 34),(R u65 Z71 65)⟩,⟨Z950,(R Z5201 u86 86),Z950,Z950⟩,⟨Z1990,(R Z6248 u92 92),Z1990,Z1990⟩,⟨(R u113 Z2946 113),Z6942,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4292 u86 86),Z7819,(R u79 Z328 79)⟩,⟨Z1167,(R Z5413 u86 86),Z1167,Z1167⟩,⟨Z2155,(R Z6546 u34 34),Z2155,Z2155⟩,⟨(R u63 Z3128 63),Z7065,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4680,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1412,(R Z5846 u126 126),Z1412,Z1412⟩,⟨(R u76 Z2284 76),Z6687,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3375,(R Z7190 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z722,Z4879,Z722,Z722⟩,⟨(R (R Z1762 u100 100) u114 114),Z6075,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u49 Z2515 49),Z6830,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3680,Z7441,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4032,(R Z7735 u34 34),(R u65 Z129 65)⟩,⟨(R u24 Z976 24),Z5261,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6290,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R Z2990 u26 26),Z6985,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z375,Z4352,Z375,Z375⟩,⟨(R u24 Z1196 24),(R Z5607 u126 126),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2178,(R Z6568 u34 34),Z2178,Z2178⟩,⟨(R u63 Z3234 63),(R Z7114 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z595 76),Z4763,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1491,(R Z5915 u34 34),Z1491,Z1491⟩,⟨Z2348,Z6722,Z2348,Z2348⟩,⟨Z3488,Z7241,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z749 79),Z5058,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R Z6124 u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2610 49),Z6855,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3724,(R Z7571 u92 92),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R (R Z7646 u34 34) u92 92),(R u65 Z22 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z5141,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1894 u38 38),Z6159,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2717 49),Z6892,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4190 u86 86),(R Z7759 u34 34),(R u65 Z227 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5345 u86 86),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2107,(R (R Z6455 u34 34) u92 92),Z2107,Z2107⟩,⟨(R u127 Z3063 127),Z7019,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4508,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1323 90),Z5726,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2217,Z6627,Z2217,Z2217⟩,⟨(R u127 Z3261 127),Z7137,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4797 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1532 90),Z6011,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2397 u126 126),Z6749,(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3555,Z7274,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7672 u92 92),(R u1 Z40 1)⟩,⟨Z887,(R Z5182 u126 126),Z887,Z887⟩,⟨(R u118 (R u102 Z1964 102) 118),Z6204,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u120 Z2891 120),Z6912,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4256 u86 86),Z7795,(R u102 Z277 102)⟩,⟨Z1082,(R Z5395 u86 86),Z1082,Z1082⟩,⟨Z2134,Z6508,Z2134,Z2134⟩,⟨Z3108,Z7044,Z3108,Z3108⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4642,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1363,(R Z5827 u126 126),Z1363,Z1363⟩,⟨(R u36 Z2250 36),Z6659,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3318,Z7155,Z3318,Z3318⟩⟩,⟨⟨Z702,Z4834,Z702,Z702⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z6056 u92 92),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2479,Z6782,Z2479,Z2479⟩,⟨Z3616,Z7379,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3984,Z7698,(R u1 Z92 1)⟩,⟨Z961,(R Z5206 u86 86),Z961,Z961⟩,⟨Z2016,(R Z6255 u34 34),Z2016,Z2016⟩,⟨(R u113 Z2955 113),Z6966,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4306 u86 86),Z7824,(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),Z5441,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2166,(R Z6550 u34 34),Z2166,Z2166⟩,⟨(R u127 Z3166 127),Z7077,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4696,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1452,Z5853,Z1452,Z1452⟩,⟨Z2300,Z6697,Z2300,Z2300⟩,⟨Z3412,Z7195,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z730 15),Z4884,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1772 36),Z6083,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2532 113),(R Z6840 u34 34),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3690,(R Z7448 u34 34),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4044,(R Z7740 u34 34),(R u36 Z160 36)⟩,⟨(R u24 Z982 24),Z5266,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u120 Z2064 120),(R Z6312 u34 34),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u90 Z3001 90),Z6989,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z392,(R Z4366 u126 126),Z392,Z392⟩,⟨(R Z1259 u26 26),Z5634,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2182,Z6583,Z2182,Z2182⟩,⟨(R u63 Z3241 63),Z7119,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z606 76),Z4769,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1496,Z5955,Z1496,Z1496⟩,⟨Z2354,Z6726,Z2354,Z2354⟩,⟨Z3495,(R Z7248 u34 34),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z753 79),(R Z5075 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1825 36),(R Z6132 u34 34),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2624 113),Z6862,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3742,(R Z7592 u34 34),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R (R Z7651 u34 34) u92 92),(R u65 Z26 65)⟩,⟨(R u79 Z794 79),(R Z5147 u126 126),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1901 102),Z6168,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2806,Z6896,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z4204,(R Z7765 u34 34),(R u65 Z238 65)⟩,⟨Z1044,(R Z5358 u86 86),Z1044,Z1044⟩,⟨Z2112,(R Z6467 u92 92),Z2112,Z2112⟩,⟨Z3084,Z7026,Z3084,Z3084⟩⟩,⟨⟨(R u65 Z446 65),Z4532,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1333 90),Z5738,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2229,Z6636,Z2229,Z2229⟩,⟨(R u63 Z3267 63),Z7141,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4802,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6016,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6754 u34 34),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3572,Z7287,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R Z7678 u92 92),(R u65 Z63 65)⟩,⟨(R (R Z913 u86 86) u114 114),Z5188,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u102 Z1968 102),Z6214,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u120 (R Z2910 u88 88) 120),Z6921,(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4268 u86 86),Z7802,(R u102 Z288 102)⟩,⟨(R u24 Z1090 24),(R Z5401 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2139,(R Z6535 u34 34),Z2139,Z2139⟩,⟨Z3118,Z7048,Z3118,Z3118⟩⟩,⟨⟨(R u90 Z491 90),Z4654,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1388 u92 92),Z5833,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z2259 36),Z6670,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3325,Z7163,Z3325,Z3325⟩⟩,⟨⟨Z711,Z4853,Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6062 u34 34),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2502,Z6789,Z2502,Z2502⟩,⟨Z3642,Z7391,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z113,Z3992,Z7714,Z113⟩,⟨Z966,Z5214,Z966,Z966⟩,⟨Z2027,Z6264,Z2027,Z2027⟩,⟨Z2965,(R Z6975 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),Z4320,Z7831,(R u79 Z346 79)⟩,⟨(R u24 Z1183 24),Z5458,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2170,(R Z6554 u34 34),Z2170,Z2170⟩,⟨(R Z3198 u54 54),Z7104,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4716,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1469,(R Z5859 u126 126),Z1469,Z1469⟩,⟨Z2319,Z6708,Z2319,Z2319⟩,⟨Z3452,(R Z7227 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z741 15),Z4889,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1783,Z6090,Z1783,Z1783⟩,⟨(R u113 Z2539 113),(R Z6844 u34 34),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3703,Z7454,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4130,(R Z7744 u34 34),(R u76 Z178 76)⟩,⟨(R u24 Z987 24),Z5303,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6338,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R u63 Z3019 63),(R Z6994 u34 34),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z403 u88 88),Z4444,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1265 90),Z5643,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2186,Z6592,Z2186,Z2186⟩,⟨(R u127 Z3249 127),Z7123,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4780,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1502,Z5964,Z1502,Z1502⟩,⟨Z2361,Z6731,Z2361,Z2361⟩,⟨Z3503,(R Z7254 u34 34),Z3503,Z3503⟩⟩,⟨⟨Z758,(R Z5082 u86 86),Z758,Z758⟩,⟨(R u36 Z1835 36),Z6139,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2635 113),Z6866,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3756,Z7614,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R Z7638 u92 92),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z5091,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1843 36),Z6144,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u36 Z2667 36),Z6880,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u1 Z200 1),Z4160,(R Z7750 u34 34),(R u1 Z200 1)⟩,⟨Z1000,(R Z5320 u86 86),Z1000,Z1000⟩,⟨Z2087,(R Z6412 u34 34),Z2087,Z2087⟩,⟨(R u127 Z3049 127),Z7002,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4468 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1277,(R Z5662 u126 126),Z1277,Z1277⟩,⟨Z2192,Z6608,Z2192,Z2192⟩,⟨(R u127 Z3254 127),(R Z7129 u34 34),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4787 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R Z5992 u34 34),Z1510,Z1510⟩,⟨Z2378,Z6739,Z2378,Z2378⟩,⟨Z3524,Z7261,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R Z7660 u92 92),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5172,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1955 102),(R Z6188 u92 92),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6905 u92 92),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z261,Z4228,Z7778,Z261⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z5367 u86 86),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z2121,(R Z6483 u92 92),Z2121,Z2121⟩,⟨Z3092,Z7033,Z3092,Z3092⟩⟩,⟨⟨Z455,(R Z4550 u126 126),Z455,Z455⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5752 u126 126),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2240,Z6642,Z2240,Z2240⟩,⟨(R u127 (R u120 Z3295 120) 127),Z7147,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨Z688,Z4809,Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6034,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6759,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3589,(R Z7343 u34 34),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R Z7689 u34 34),(R u65 Z68 65)⟩,⟨Z941,(R Z5196 u86 86),Z941,Z941⟩,⟨Z1978,Z6242,Z1978,Z1978⟩,⟨(R u49 Z2932 49),Z6937,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4286 u86 86),Z7812,(R u15 Z308 15)⟩,⟨(R u24 Z1135 24),(R (R Z5407 u86 86) u126 126),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2148,(R Z6542 u34 34),Z2148,Z2148⟩,⟨(R Z3123 u92 92),Z7060,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4672 u126 126),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1399,Z5841,Z1399,Z1399⟩,⟨(R u76 Z2275 76),Z6679,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3352,(R Z7176 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z719,Z4876,Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6071,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6825 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3666,(R Z7434 u34 34),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,Z7727,(R u65 Z126 65)⟩,⟨Z972,(R Z5221 u126 126),Z972,Z972⟩,⟨(R u36 Z2037 36),Z6280,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2979,(R Z6982 u34 34),Z2979,Z2979⟩⟩,⟨⟨(R u24 Z367 24),Z4344,Z7850,(R u24 Z367 24)⟩,⟨(R u24 Z1190 24),Z5484,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2175,(R Z6560 u34 34),Z2175,Z2175⟩,⟨(R Z3203 u54 54),(R Z7110 u92 92),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z556 79),Z4753,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,Z5890,Z1481,Z1481⟩,⟨Z2344,(R Z6719 u92 92),Z2344,Z2344⟩,⟨Z3464,(R Z7235 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z746 79),Z4899,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),Z6106,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2594,Z6851,Z2594,Z2594⟩,⟨Z3719,Z7480,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R (R Z7643 u34 34) u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),Z5136,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1891,Z6152,Z1891,Z1891⟩,⟨(R u120 Z2691 120),(R Z6889 u92 92),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4176,(R Z7755 u34 34),(R u65 Z221 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z5326 u86 86) u126 126),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2096,Z6439,Z2096,Z2096⟩,⟨(R u127 Z3057 127),Z7015,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4492,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1320 90),Z5698,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2211,Z6616,Z2211,Z2211⟩,⟨(R u127 Z3258 127),(R Z7133 u34 34),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4793 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1520,Z6000,Z1520,Z1520⟩,⟨(R u102 Z2385 102),Z6744,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3546,Z7269,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7668 u92 92),(R u1 Z36 1)⟩,⟨Z864,(R Z5177 u126 126),Z864,Z864⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z6196 u34 34),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u127 Z2852 127),Z6909,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4248,Z7786,(R Z272 u38 38)⟩,⟨(R u24 Z1078 24),(R (R Z5372 u86 86) u126 126),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2130,(R Z6496 u34 34),Z2130,Z2130⟩,⟨Z3097,(R Z7041 u92 92),Z3097,Z3097⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4632,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1343,Z5823,Z1343,Z1343⟩,⟨(R u36 Z2244 36),Z6652,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 (R u120 Z3299 120) 127),Z7152,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨Z693,Z4830,Z693,Z693⟩,⟨(R u24 Z1623 24),Z6042,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2476,(R Z6767 u92 92),Z2476,Z2476⟩,⟨Z3613,(R Z7357 u34 34),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z87,Z3885,(R Z7693 u34 34),Z87⟩,⟨Z951,(R Z5202 u86 86),Z951,Z951⟩,⟨Z2002,Z6250,Z2002,Z2002⟩,⟨(R u113 Z2947 113),Z6943,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4296 u86 86),Z7820,(R u79 Z331 79)⟩,⟨Z1168,(R (R Z5414 u86 86) u126 126),Z1168,Z1168⟩,⟨Z2163,(R Z6547 u34 34),Z2163,Z2163⟩,⟨(R u63 Z3140 63),Z7067,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z503,Z4688,Z503,Z503⟩,⟨(R (R Z1418 u12 12) u26 26),Z5848,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u76 Z2287 76),Z6688,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3378,Z7191,Z3378,Z3378⟩⟩,⟨⟨Z723,Z4881,Z723,Z723⟩,⟨Z1765,Z6076,Z1765,Z1765⟩,⟨(R u49 Z2518 49),Z6832,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3683,Z7443,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R Z7736 u34 34),(R u65 Z130 65)⟩,⟨(R u24 Z977 24),Z5262,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z2058 102),Z6292,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2991 u26 26),Z6986,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z380,Z4354,Z380,Z380⟩,⟨(R u24 Z1199 24),Z5626,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2179,Z6572,Z2179,Z2179⟩,⟨(R u63 Z3235 63),(R Z7115 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z600 76),Z4764,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1493,Z5918,Z1493,Z1493⟩,⟨Z2349,Z6723,Z2349,Z2349⟩,⟨Z3489,Z7243,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z750 79),Z5062,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,Z6128,Z1817,Z1817⟩,⟨(R u113 Z2621 113),Z6856,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3733,(R Z7578 u34 34),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R (R Z7647 u34 34) u92 92),(R u65 Z23 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z5143,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1896 u38 38),Z6160,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2718 49),Z6893,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4192 u86 86),(R Z7760 u34 34),(R u65 Z232 65)⟩,⟨Z1023,(R Z5348 u86 86),Z1023,Z1023⟩,⟨Z2108,(R (R Z6456 u34 34) u92 92),Z2108,Z2108⟩,⟨Z3068,Z7021,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z437 65),(R Z4512 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1324 90),Z5728,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2218,Z6628,Z2218,Z2218⟩,⟨(R u127 Z3263 127),Z7138,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4798 u86 86) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1538 90),Z6012,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2401,Z6751,Z2401,Z2401⟩,⟨Z3559,Z7275,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z7674 u92 92),(R u1 Z41 1)⟩,⟨(R Z888 u26 26),Z5183,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1965 102),Z6206,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u120 (R u118 Z2896 118) 120),Z6913,(R u120 (R u118 Z2896 118) 120),(R u120 (R u118 Z2896 118) 120)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4262 u86 86),Z7797,(R u102 Z282 102)⟩,⟨Z1084,(R (R Z5396 u86 86) u126 126),Z1084,Z1084⟩,⟨Z2135,Z6512,Z2135,Z2135⟩,⟨Z3109,Z7045,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z486 76),Z4644,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1364,Z5828,Z1364,Z1364⟩,⟨(R u36 Z2253 36),Z6660,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3320,Z7157,Z3320,Z3320⟩⟩,⟨⟨Z703,Z4838,Z703,Z703⟩,⟨(R Z1656 u88 88),Z6058,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2491,(R Z6783 u34 34),Z2491,Z2491⟩,⟨Z3618,Z7380,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3986 u86 86),Z7702,(R u1 Z101 1)⟩,⟨Z962,(R (R Z5207 u86 86) u126 126),Z962,Z962⟩,⟨Z2022,(R Z6256 u34 34),Z2022,Z2022⟩,⟨(R u113 Z2956 113),(R Z6971 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4308 u86 86),Z7826,(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),Z5443,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2167,(R Z6551 u34 34),Z2167,Z2167⟩,⟨(R (R Z3175 u117 117) u126 126),Z7079,(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨(R u15 Z531 15),Z4704,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1453,Z5855,Z1453,Z1453⟩,⟨Z2312,Z6699,Z2312,Z2312⟩,⟨Z3417,Z7197,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z731 15),Z4885,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1773 36),Z6084,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2533 113),(R Z6841 u34 34),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3697,(R Z7449 u34 34),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4048 u126 126),(R Z7741 u34 34),(R Z162 u12 12)⟩,⟨(R u24 Z983 24),(R Z5267 u126 126),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u120 Z2066 120),Z6316,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u90 Z3007 90),Z6991,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z397,(R Z4368 u126 126),Z397,Z397⟩,⟨(R Z1260 u26 26),(R Z5637 u126 126),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2183,Z6584,Z2183,Z2183⟩,⟨(R u63 Z3242 63),Z7120,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4773,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1497,Z5959,Z1497,Z1497⟩,⟨Z2355,Z6727,Z2355,Z2355⟩,⟨Z3496,(R Z7250 u34 34),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z754 79),(R Z5076 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1826 36),Z6135,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2632 113),Z6863,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3745,(R Z7593 u34 34),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,(R Z7652 u92 92),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5166,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1906 102),Z6170,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2820 63),Z6897,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4208,(R Z7767 u34 34),(R u65 Z239 65)⟩,⟨Z1046,(R Z5361 u86 86),Z1046,Z1046⟩,⟨Z2113,(R Z6468 u92 92),Z2113,Z2113⟩,⟨Z3085,Z7027,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z447 65),Z4536,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1334 90),Z5739,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2230,Z6637,Z2230,Z2230⟩,⟨(R u63 Z3268 63),Z7142,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,Z4805,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6018,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6755,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3575,(R Z7297 u34 34),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R Z7679 u92 92),(R u65 Z64 65)⟩,⟨Z917,(R Z5189 u126 126),Z917,Z917⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6220,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨Z2912,(R Z6922 u34 34),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z291 102),(R Z4270 u86 86),Z7804,(R u102 Z291 102)⟩,⟨Z1093,(R (R Z5402 u86 86) u126 126),Z1093,Z1093⟩,⟨Z2140,(R Z6536 u34 34),Z2140,Z2140⟩,⟨(R Z3119 u92 92),Z7049,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z492,Z4656,Z492,Z492⟩,⟨(R Z1389 u92 92),(R Z5834 u126 126),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2269,Z6671,Z2269,Z2269⟩,⟨Z3326,Z7166,Z3326,Z3326⟩⟩,⟨⟨Z714,Z4854,Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6063 u34 34),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2503,(R (R Z6819 u34 34) u92 92),Z2503,Z2503⟩,⟨Z3654,(R Z7413 u34 34),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4000,Z7715,(R u65 Z115 65)⟩,⟨Z967,Z5215,Z967,Z967⟩,⟨Z2028,Z6266,Z2028,Z2028⟩,⟨Z2966,(R Z6976 u92 92),Z2966,Z2966⟩⟩,⟨⟨Z349,Z4324,Z7837,Z349⟩,⟨(R u24 Z1184 24),Z5459,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2171,(R Z6555 u34 34),Z2171,Z2171⟩,⟨(R Z3199 u54 54),Z7106,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4718 u126 126),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1470,Z5864,Z1470,Z1470⟩,⟨Z2327,Z6713,Z2327,Z2327⟩,⟨Z3456,(R (R Z7228 u34 34) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z742 79),Z4890,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,Z6092,Z1791,Z1791⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),(R Z6845 u34 34),(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,⟨Z3704,Z7469,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4132,(R Z7745 u34 34),(R u76 Z181 76)⟩,⟨(R u24 Z988 24),(R Z5314 u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u120 Z2076 120),Z6339,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u63 Z3024 63),(R Z6996 u34 34),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4448,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1267 90),Z5645,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2187,Z6599,Z2187,Z2187⟩,⟨(R u127 Z3250 127),Z7124,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4782,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1503,Z5966,Z1503,Z1503⟩,⟨Z2364,Z6733,Z2364,Z2364⟩,⟨Z3505,Z7257,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z760 15),(R Z5083 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1836 36),Z6140,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2636 113),Z6868,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3758,Z7615,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R Z7639 u92 92),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z5123,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 (R Z1844 u34 34) 36),Z6147,(R u36 (R Z1844 u34 34) 36),(R u36 (R Z1844 u34 34) 36)⟩,⟨(R Z2669 u56 56),Z6882,(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u1 Z201 1),Z4164,(R Z7751 u34 34),(R u1 Z201 1)⟩,⟨Z1006,(R Z5321 u86 86),Z1006,Z1006⟩,⟨Z2090,Z6416,Z2090,Z2090⟩,⟨(R u127 Z3050 127),Z7004,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4472,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,Z5683,Z1280,Z1280⟩,⟨Z2203,Z6611,Z2203,Z2203⟩,⟨(R u127 Z3255 127),(R Z7130 u34 34),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4788 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1514,Z5995,Z1514,Z1514⟩,⟨(R u102 Z2379 102),Z6740,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3528,Z7262,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7662 u92 92),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5173,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z6190,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6906,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4232,Z7779,(R Z269 u38 38)⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z5368 u86 86),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨Z2122,(R Z6492 u92 92),Z2122,Z2122⟩,⟨Z3094,Z7035,Z3094,Z3094⟩⟩,⟨⟨Z459,(R Z4552 u126 126),Z459,Z459⟩,⟨(R u90 Z1339 90),Z5817,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2241,Z6644,Z2241,Z2241⟩,⟨(R u127 Z3296 127),Z7148,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z689,Z4811,Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6036,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2454,Z6760,Z2454,Z2454⟩,⟨Z3591,Z7350,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R Z7690 u34 34),(R u65 Z69 65)⟩,⟨Z948,(R Z5197 u86 86),Z948,Z948⟩,⟨Z1980,Z6244,Z1980,Z1980⟩,⟨(R u113 Z2940 113),Z6939,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4288 u86 86),Z7814,(R u15 Z309 15)⟩,⟨(R u24 Z1136 24),(R Z5408 u86 86),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2149,(R Z6543 u34 34),Z2149,Z2149⟩,⟨Z3124,Z7061,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z500 76),Z4676,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1401,Z5843,Z1401,Z1401⟩,⟨(R u76 Z2278 76),Z6680,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3357,Z7181,Z3357,Z3357⟩⟩,⟨⟨Z720,Z4877,Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6072,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6826 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3668,Z7439,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,Z7731,(R u65 Z127 65)⟩,⟨Z974,Z5236,Z974,Z974⟩,⟨Z2039,Z6282,Z2039,Z2039⟩,⟨(R Z2988 u26 26),Z6983,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u24 Z369 24),Z4348,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1193 24),Z5495,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2176,(R Z6566 u34 34),Z2176,Z2176⟩,⟨(R u63 Z3232 63),(R Z7111 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4757,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,Z5903,Z1482,Z1482⟩,⟨Z2345,Z6720,Z2345,Z2345⟩,⟨Z3465,(R Z7238 u34 34),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z747 79),(R Z4903 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),Z6108,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2597 49),Z6852,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3721,Z7482,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R (R Z7644 u34 34) u92 92),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R Z5137 u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1892 u38 38),Z6155,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2697 u100 100) u114 114),Z6890,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨(R u65 Z225 65),Z4184,(R Z7756 u34 34),(R u65 Z225 65)⟩,⟨(R Z1020 u92 92),(R Z5341 u86 86),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2104,Z6448,Z2104,Z2104⟩,⟨(R u127 Z3061 127),Z7017,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4496,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1321 90),(R Z5704 u126 126),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2212,Z6618,Z2212,Z2212⟩,⟨(R u127 Z3259 127),(R Z7134 u34 34),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4794 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1527 90),Z6003,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u102 Z2389 102),Z6747,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3547,Z7272,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R Z7669 u92 92),(R u1 Z37 1)⟩,⟨(R Z885 u26 26),Z5178,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u118 (R u102 Z1962 102) 118),Z6198,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u120 (R u118 Z2886 118) 120),Z6910,(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4252 u126 126),Z7788,(R Z273 u38 38)⟩,⟨(R u24 Z1079 24),(R Z5390 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2131,Z6500,Z2131,Z2131⟩,⟨Z3099,Z7042,Z3099,Z3099⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4634,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1344,Z5824,Z1344,Z1344⟩,⟨(R u36 Z2247 36),Z6655,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3300 127),Z7153,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z694,Z4831,Z694,Z694⟩,⟨(R u24 Z1624 24),Z6043,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2477,Z6776,Z2477,Z2477⟩,⟨Z3614,(R Z7358 u34 34),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3886,(R Z7694 u34 34),Z88⟩,⟨Z952,(R Z5203 u86 86),Z952,Z952⟩,⟨Z2009,Z6252,Z2009,Z2009⟩,⟨(R u113 Z2952 113),Z6945,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4298 u86 86),Z7822,(R u79 Z334 79)⟩,⟨Z1171,(R (R Z5417 u86 86) u126 126),Z1171,Z1171⟩,⟨Z2164,(R Z6548 u34 34),Z2164,Z2164⟩,⟨(R u127 Z3162 127),(R Z7070 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4692 u126 126),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5849 u126 126),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R Z2289 u100 100),Z6691,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3393,(R Z7192 u34 34),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z726 15),(R Z4882 u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1770 36),Z6079,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2524 49),Z6836,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3684,(R Z7444 u34 34),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,Z4035,(R Z7737 u34 34),Z139⟩,⟨Z979,Z5263,Z979,Z979⟩,⟨(R u120 (R u102 Z2059 102) 120),Z6306,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨Z2994,Z6987,Z2994,Z2994⟩⟩,⟨⟨Z386,Z4356,Z386,Z386⟩,⟨(R (R u24 Z1204 24) u56 56),Z5628,(R (R u24 Z1204 24) u56 56),(R (R u24 Z1204 24) u56 56)⟩,⟨Z2180,Z6576,Z2180,Z2180⟩,⟨(R u63 Z3238 63),(R Z7117 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4767 u126 126),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1494,Z5935,Z1494,Z1494⟩,⟨Z2351,Z6724,Z2351,Z2351⟩,⟨Z3491,Z7244,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z751 79),(R Z5072 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1823 36),(R Z6130 u34 34),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2622 113),Z6857,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3735,Z7585,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3806,(R (R Z7648 u34 34) u92 92),(R u65 Z24 65)⟩,⟨(R u79 Z792 79),Z5144,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1897,Z6166,Z1897,Z1897⟩,⟨(R u49 Z2719 49),Z6894,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4194,(R Z7762 u34 34),(R u65 Z233 65)⟩,⟨Z1025,(R Z5350 u86 86),Z1025,Z1025⟩,⟨Z2109,(R Z6458 u92 92),Z2109,Z2109⟩,⟨Z3071,Z7023,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z440 65),Z4524,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1331 90),(R Z5731 u126 126),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2223,Z6631,Z2223,Z2223⟩,⟨Z3264,Z7139,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),Z4800,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1550 u86 86) u126 126),Z6013,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6752 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3560,Z7280,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R Z7675 u92 92),(R u1 Z43 1)⟩,⟨(R Z889 u26 26),Z5185,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u118 (R u102 Z1966 102) 118),Z6208,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u120 (R u118 Z2897 118) 120),Z6914,(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩⟩,⟨⟨Z284,(R Z4264 u86 86),Z7799,Z284⟩,⟨(R u24 Z1087 24),(R Z5397 u86 86),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2136,Z6519,Z2136,Z2136⟩,⟨Z3111,Z7046,Z3111,Z3111⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4648 u126 126),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1366,Z5830,Z1366,Z1366⟩,⟨Z2254,Z6663,Z2254,Z2254⟩,⟨Z3323,Z7160,Z3323,Z3323⟩⟩,⟨⟨Z705,Z4851,Z705,Z705⟩,⟨(R (R Z1657 u88 88) u92 92),Z6059,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2493,Z6785,Z2493,Z2493⟩,⟨Z3619,Z7383,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3988 u86 86),Z7705,(R u1 Z103 1)⟩,⟨Z964,Z5210,Z964,Z964⟩,⟨Z2024,Z6260,Z2024,Z2024⟩,⟨(R u113 Z2958 113),(R (R Z6972 u34 34) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4310 u86 86) u126 126),Z7827,(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),Z5456,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2168,(R Z6552 u34 34),Z2168,Z2168⟩,⟨Z3183,Z7081,Z3183,Z3183⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4708 u126 126),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1454,(R Z5856 u126 126),Z1454,Z1454⟩,⟨Z2313,Z6700,Z2313,Z2313⟩,⟨Z3418,Z7199,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z732 15),Z4887,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1774 36),Z6087,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2537 113),(R Z6842 u34 34),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3699,(R Z7450 u34 34),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4124,(R Z7742 u34 34),(R u76 Z172 76)⟩,⟨Z985,Z5288,Z985,Z985⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6322,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R (R Z3012 u114 114) u126 126),(R Z6992 u34 34),(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩⟩,⟨⟨(R Z400 u88 88),Z4424,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1262 90),Z5638,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2184,Z6588,Z2184,Z2184⟩,⟨(R u63 Z3247 63),Z7121,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4776,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1499,Z5960,Z1499,Z1499⟩,⟨Z2358,Z6728,Z2358,Z2358⟩,⟨Z3498,(R Z7252 u34 34),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z755 79),(R Z5077 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1827 36),Z6136,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2633 113),Z6864,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3746,Z7612,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R Z7653 u92 92),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5167,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1923 u117 117),Z6172,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 Z2823 63),Z6898,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z244,Z4210,Z7770,Z244⟩,⟨Z1048,(R (R Z5362 u86 86) u126 126),Z1048,Z1048⟩,⟨Z2115,(R Z6472 u92 92),Z2115,Z2115⟩,⟨Z3086,Z7028,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z449 65),Z4538,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z5742 u126 126),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2236,Z6638,Z2236,Z2236⟩,⟨(R u63 Z3270 63),Z7144,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,Z4806,Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6019,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6756,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3579,(R (R Z7333 u34 34) u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R Z7681 u92 92),(R u65 Z65 65)⟩,⟨Z922,(R Z5192 u126 126),Z922,Z922⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6231,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u49 Z2920 49),(R Z6934 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4272 u86 86),Z7805,(R Z294 u86 86)⟩,⟨(R Z1101 u54 54),(R Z5403 u86 86),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2142,(R Z6538 u34 34),Z2142,Z2142⟩,⟨(R Z3120 u92 92),Z7050,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u76 Z496 76),Z4658,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1390 u92 92),(R Z5837 u126 126),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2271,Z6672,Z2271,Z2271⟩,⟨Z3327,Z7167,Z3327,Z3327⟩⟩,⟨⟨Z715,Z4855,Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6064 u34 34),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2504,(R Z6820 u92 92),Z2504,Z2504⟩,⟨Z3656,(R Z7423 u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4004,Z7723,(R u65 Z116 65)⟩,⟨Z969,Z5216,Z969,Z969⟩,⟨Z2029,Z6268,Z2029,Z2029⟩,⟨Z2968,(R Z6977 u92 92),Z2968,Z2968⟩⟩,⟨⟨Z353,Z4326,Z7839,Z353⟩,⟨(R u24 Z1185 24),Z5460,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2172,(R Z6556 u34 34),Z2172,Z2172⟩,⟨Z3200,(R Z7107 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z550 79),(R Z4720 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R Z5865 u126 126),Z1471,Z1471⟩,⟨Z2338,Z6714,Z2338,Z2338⟩,⟨Z3458,(R Z7229 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z743 79),Z4894,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,Z6099,Z1808,Z1808⟩,⟨(R u49 Z2543 49),(R Z6847 u34 34),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3706,Z7470,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4140,(R Z7747 u34 34),(R u76 Z184 76)⟩,⟨(R u24 Z989 24),(R Z5315 u86 86),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2083,(R Z6404 u92 92),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R Z6997 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4452,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1268 90),Z5655,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2188,Z6600,Z2188,Z2188⟩,⟨(R u127 Z3251 127),Z7125,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4783 u126 126),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1504,Z5968,Z1504,Z1504⟩,⟨Z2367,(R Z6736 u92 92),Z2367,Z2367⟩,⟨Z3506,Z7258,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z761 15),(R Z5084 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1837 36),Z6141,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2645,Z6870,Z2645,Z2645⟩,⟨Z3759,Z7623,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32982 ok32982)
