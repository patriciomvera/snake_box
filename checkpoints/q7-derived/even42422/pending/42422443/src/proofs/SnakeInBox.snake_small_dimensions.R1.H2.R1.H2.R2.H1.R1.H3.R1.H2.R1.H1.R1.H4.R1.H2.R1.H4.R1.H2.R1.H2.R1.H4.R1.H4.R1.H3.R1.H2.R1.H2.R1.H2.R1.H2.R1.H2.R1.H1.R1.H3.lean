import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s26922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 972885277826285636) (lf 57349)) (node (lf 56628540153895) (lf 1135020368882270286) (lf 56628540153895) (lf 56628540153895)) (node (lf 8191291231262545068174) (lf 9150566940944269787182) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1117024664621465828) (lf 1044942872669577284) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 756683911430455428) (lf 3539297) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971431) (lf 136349106503696) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 123159932829786) (lf 64327672045589) (lf 64327672045589)) (node (lf 1990771) (lf 1044909887320260616) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046450943836164) (lf 1080953530431176720) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581225) (lf 8855193845887406506012) (lf 1581225) (lf 1581225)) (node (lf 1117015867454570648) (lf 1004421473286946824) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 9445854497302812360920) (lf 747678904554389524) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85837127537679366701088780) (lf 1116988376039227438) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 7600923341861002149928) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 122608163455012) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 1062952873400696868) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597575) (lf 3293509) (lf 1098993765584699474) (lf 1597575)) (node (lf 2751782921) (lf 1080987068958376032) (lf 2751782921) (lf 2751782921)) (node (lf 14027448465) (lf 8855446061760190873654) (lf 14027448465) (lf 14027448465)) (node (lf 15906726059) (lf 1004417079669555274) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154255887) (lf 3178869) (lf 3154255887) (lf 3154255887)) (node (lf 7583686673) (lf 6420223625954293252120) (lf 7583686673) (lf 7583686673)) (node (lf 1098995421161226388) (lf 8265123242996786741326) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867123) (lf 108856349065228) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268893331) (lf 1135014318682636312) (lf 10268893331) (lf 10268893331)) (node (lf 103916399583387) (lf 7822284264148849655836) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126021967331868826) (lf 122608700391436) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846250203) (lf 7748479269057321205780) (lf 16846250203) (lf 16846250203))) (node (node (lf 188431) (lf 12483584058) (lf 188431) (lf 188431)) (node (lf 12027664488512300269574) (lf 8265069178910537269288) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315726437) (lf 129749620613156) (lf 7315726437) (lf 7315726437)) (node (lf 9482761497348356702400) (lf 972892974139195428) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630814725) (lf 3260753) (lf 4630814725) (lf 4630814725)) (node (lf 129205167055019) (lf 6715371526736136437776) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020455122562727954) (lf 8265069192104676802624) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584211023) (lf 1099000918584492112) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361882121) (lf 3506557) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920813158002606098) (lf 9150368770466037219352) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798002144061571270) (lf 9298167937122211463254) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547861) (lf 936842186350477324) (lf 16443547861) (lf 16443547861))) (node (node (lf 84122774184073) (lf 1080953531236483100) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389140541) (lf 8265096193911231774748) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 129757338238988) (lf 794719) (lf 794719)) (node (lf 141304224719085) (lf 1098959680724238356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1318945) (lf 1008911880586788928) (lf 1318945) (lf 1318945)) (node (lf 12175328519691862294538) (lf 7084369475098456277038) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1099008067021611204) (lf 1004421475568648234) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178773) (lf 936839988132839462) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3227993) (lf 11208351879) (lf 11208351879)) (node (lf 499749) (lf 9297942718657935556624) (lf 499749) (lf 499749)) (node (lf 64327403610195) (lf 117661569302606) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129722695761) (lf 129749620613212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570256915) (lf 878297594512916496) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 9150539907251877609496) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498068) (lf 666607518017028104) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528440393833) (lf 1062952873400696844) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550643867) (lf 1135014319756378152) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 8855220874082240544808) (lf 516143) (lf 516143)) (node (lf 106389051217826615441096736) (lf 1004418175557320724) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105591) (lf 1044928579017981988) (lf 2105591) (lf 2105591))) (node (node (lf 12953329817) (lf 15033720928) (lf 12953329817) (lf 12953329817)) (node (lf 15839396036) (lf 9150449847353957941294) (lf 15839396036) (lf 15839396036)) (node (lf 9076870068535266164902) (lf 1004413780195098684) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 8707836073776157229098) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155655) (lf 3522875) (lf 9003074065242245660740) (lf 155655)) (node (lf 100617059377319) (lf 1080980471888609364) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712209) (lf 9298167915131978907694) (lf 1712209) (lf 1712209)) (node (lf 1117024664621465768) (lf 1099000917779185732) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1138699) (lf 3342691) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 8265096187314162008080) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307530389) (lf 131956428636256) (lf 119311307530389) (lf 119311307530389)) (node (lf 8255332403) (lf 8707628889501600137224) (lf 8255332403) (lf 8255332403))) (node (node (lf 117108525703317) (lf 783715955561054232) (lf 117108525703317) (lf 117108525703317)) (node (lf 2039977) (lf 6862972507520915324956) (lf 2039977) (lf 2039977)) (node (lf 67626206978131) (lf 1062924286098661384) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615707) (lf 972858889278357524) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736230924) (lf 878304194132918326) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459221260487139394) (lf 8265006128515753967656) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1876131) (lf 122608834625572) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 1044942872669356068) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 1117024662070427760) (lf 7046766629) (lf 7046766629)) (node (lf 15101206673) (lf 8265006138411358617658) (lf 15101206673) (lf 15101206673)) (node (lf 15772246187) (lf 1004421477716131914) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 3342709) (lf 5301985295) (lf 5301985295)) (node (lf 532497) (lf 8264898033328603856920) (lf 532497) (lf 532497)) (node (lf 65426915254343) (lf 9150548947436481200212) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724918087124272316500) (lf 118753161674764) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429642899) (lf 878297595318222876) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 116558702215196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057755) (lf 122609103093772) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 882786896999645204) (lf 2072701) (lf 2072701))) (node (node (lf 1319063) (lf 981891933633462330) (lf 1319063) (lf 1319063)) (node (lf 1035945575865442498) (lf 8043735271623384268840) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852630117) (lf 1004400584578973734) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 1062968266563715108) (lf 3227907) (lf 3227907)))) (node (node (node (lf 107762072748165) (lf 3195219) (lf 107762072748165) (lf 107762072748165)) (node (lf 1053944578863022218) (lf 7600815242275805528080) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361361107) (lf 8265096213702441074752) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194347) (lf 122609640112210) (lf 16175194347) (lf 16175194347))) (node (node (lf 114909770817673) (lf 3408255) (lf 114909770817673) (lf 114909770817673)) (node (lf 16308986035) (lf 8855301930079440338968) (lf 16308986035) (lf 16308986035)) (node (lf 9076798001593970114710) (lf 9150666047623862812768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 846774590507466764) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280490633) (lf 878297596123529256) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115557187741) (lf 8265123215508996046876) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843423) (lf 122605478903828) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131196) (lf 882796790993436708) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509830173) (lf 1116998271643877440) (lf 6509830173) (lf 6509830173)) (node (lf 14698504331) (lf 8855256906177794457646) (lf 14698504331) (lf 14698504331)) (node (lf 7047274567) (lf 1004410480989077554) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 1098969576328888358) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (node (lf 892989) (lf 8855256889685120040976) (lf 892989) (lf 892989)) (node (lf 51132995624981) (lf 136353267253326) (lf 51132995624981) (lf 51132995624981)) (node (lf 111225898279995991999184976) (lf 1062977062656868447) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161191059) (lf 837748700024881168) (lf 14161191059) (lf 14161191059)) (node (lf 12282388647) (lf 9150566928849641881624) (lf 12282388647) (lf 12282388647)) (node (lf 136903762043093) (lf 1004393985495842824) (lf 136903762043093) (lf 136903762043093)) (node (lf 13872528070710259515480) (lf 972886377069330444) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14698111115) (lf 864786796906020910) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 8264961092519480180776) (lf 1564847) (lf 1564847)) (node (lf 123709622460577) (lf 122605479362580) (lf 123709622460577) (lf 123709622460577)) (node (lf 2056439) (lf 936846584397053988) (lf 2056439) (lf 2056439))) (node (node (lf 15101075617) (lf 16644333688) (lf 15101075617) (lf 15101075617)) (node (lf 61028197556295) (lf 123156980039726) (lf 61028197556295) (lf 61028197556295)) (node (lf 13282196226605860044900) (lf 1062972120223285308) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 1098976173398655026) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 9002956974950468698186) (lf 1106053)) (node (lf 6715398561535624495238) (lf 1008923977362178134) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192721) (lf 105565330604086) (lf 62128917192721) (lf 62128917192721)) (node (lf 7315742763) (lf 945864779774967878) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3309929) (lf 5033517067) (lf 5033517067)) (node (lf 532527) (lf 6198808653873847435288) (lf 532527) (lf 532527)) (node (lf 134704738771141) (lf 138554572243056) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662547) (lf 972858889278226444) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295474325) (lf 13087473688) (lf 14295474325) (lf 14295474325)) (node (lf 16711688345) (lf 8855220867485170778140) (lf 16711688345) (lf 16711688345)) (node (lf 67626072694859) (lf 12818087948) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255266875) (lf 7674593213570546450452) (lf 8255266875) (lf 8255266875))) (node (node (lf 103364831715482) (lf 954870335600754742) (lf 103364831715482) (lf 103364831715482)) (node (lf 11953940565910645915652) (lf 113260972589096) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892515) (lf 115455096930340) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 1062958370958917668) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 15637749927) (lf 7084234350616960499728) (lf 15637749927) (lf 15637749927)) (node (lf 1728595) (lf 117660629778496) (lf 1728595) (lf 1728595)) (node (lf 139104396091627) (lf 1062960569982378058) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892722831) (lf 3449251) (lf 13892722831) (lf 13892722831)) (node (lf 7583834153) (lf 6715398552731947221016) (lf 7583834153) (lf 7583834153)) (node (lf 103367511432038939215151174) (lf 8855446078252865290324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576213) (lf 134148203511820) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1253401) (lf 878307490923020316) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 131951865233436) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 118753631862796) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 7969930269934786052116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269911) (lf 1116999922454822970) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 8855401018067335692328) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564517) (lf 1004417077253636134) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 1062977062656868388) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 2617319431) (lf 2617319431)) (node (lf 352269) (lf 9297915697060171284496) (lf 352269) (lf 352269)) (node (lf 8929206034056162730178) (lf 8855401031261475225664) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040943823) (lf 1099000918718709842) (lf 16040943823) (lf 16040943823))) (node (node (lf 114359947894926) (lf 107214061027363) (lf 114359947894926) (lf 114359947894926)) (node (lf 1466517) (lf 119856968712216) (lf 1466517) (lf 1466517)) (node (lf 48934106603545) (lf 14965792804) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130775) (lf 882808885621522444) (lf 16712130775) (lf 16712130775))) (node (node (lf 7969714099905612644488) (lf 878307491728326696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953559197) (lf 9298239962830412316700) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1004406080929234964) (lf 1843297) (lf 1843297)) (node (lf 1153060609204256956) (lf 1062940778772611108) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 4362346513) (lf 1135014321366990912) (lf 4362346513) (lf 4362346513)) (node (lf 15906513099) (lf 102266258800686) (lf 15906513099) (lf 15906513099)) (node (lf 16577798375) (lf 1004418177570586674) (lf 16577798375) (lf 16577798375)) (node (lf 3522841) (lf 7969840210036866383914) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740061028098951421956) (lf 3293533) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 7315169293) (lf 8265006115321614434320) (lf 7315169293) (lf 7315169293)) (node (lf 51133264076869) (lf 123159530176596) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419347153) (lf 74769206706184) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7748434236364146507923) (lf 10939924496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581239) (lf 6420223628153316507676) (lf 1581239) (lf 1581239)) (node (lf 136903762043033) (lf 1004410478170505224) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456473) (lf 1044950569250865164) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129237069845) (lf 927848737299611694) (lf 51129237069845) (lf 51129237069845)) (node (lf 17248559293) (lf 7084387486198430908456) (lf 17248559293) (lf 17248559293)) (node (lf 1153045214564843680) (lf 1099000914557960212) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2023647) (lf 882808885621522468) (lf 2023647) (lf 2023647))) (node (node (lf 417827) (lf 954876383787122766) (lf 417827) (lf 417827)) (node (lf 100949364644899552838074382) (lf 8265069182209072152622) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13282196226605860044840) (lf 1004413780731969604) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3506479) (lf 909830484996472892) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 972891874896052304) (lf 1597573)) (node (lf 1384489) (lf 1008926176385433690) (lf 1384489) (lf 1384489)) (node (lf 12396716473473078771728) (lf 8855301946572114755638) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 109412288176133265261412394) (lf 122608834805830) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1946296333) (lf 3285391) (lf 1946296333) (lf 1946296333)) (node (lf 3154452497) (lf 8043483061248158040088) (lf 3154452497) (lf 3154452497)) (node (lf 1098997070630109380) (lf 8265105228598277226574) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846315699) (lf 93461307228172) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838675991) (lf 963877532842246168) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 7084387479601361141788) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357895706) (lf 93464864047116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 765693306687799316) (lf 16980599003) (lf 16980599003))) (node (node (lf 270359) (lf 1116999922186387510) (lf 270359) (lf 270359)) (node (lf 1026937276495052932) (lf 123156577386536) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990851) (lf 6376095780) (lf 1990851) (lf 1990851)) (node (lf 17249018049) (lf 114355383959588) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 6420169578360718196752) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 136352327729216) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980517101) (lf 1004418179583852624) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 7822203197156533583896) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 8265123247394833252438) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028053) (lf 1062940778772611084) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330320810210796666888) (lf 954870333855924252) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4094124061) (lf 8043708243428550230044) (lf 4094124061) (lf 4094124061)) (node (lf 68725718556701) (lf 127550328922124) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 9002956945263654748180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826967) (lf 954870336271843392) (lf 1826967) (lf 1826967)) (node (lf 58829174300683) (lf 9298167911833444024360) (lf 58829174300683) (lf 58829174300683)) (node (lf 15638241477) (lf 1062972118746890278) (lf 15638241477) (lf 15638241477)) (node (lf 3260681) (lf 8560172046994641551398) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 7315218469) (lf 7822203192758487072784) (lf 7315218469) (lf 7315218469)) (node (lf 8929206034056095482002) (lf 8855446067257749012544) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040714415) (lf 1062968266563772504) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 878287698908119056) (lf 3422724115) (lf 3422724115)) (node (lf 2007229) (lf 138548666662936) (lf 2007229) (lf 2007229)) (node (lf 66526963769429) (lf 122609103093823) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 945859281344233484) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 1008913530189774888) (lf 6107144219) (lf 6107144219)) (node (lf 1135012671898730652) (lf 95668786282536) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 70925010313297) (lf 909808494965243924) (lf 70925010313297) (lf 70925010313297)) (node (lf 1007711) (lf 891806189405683748) (lf 1007711) (lf 1007711))) (node (node (lf 10805813393) (lf 14362632278) (lf 10805813393) (lf 10805813393)) (node (lf 13960298692) (lf 7822284274044454305838) (lf 13960298692) (lf 13960298692)) (node (lf 16040911015) (lf 1099000916571226162) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 8707755008982864412714) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92918464454789) (lf 3440993) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154436111) (lf 117657408552976) (lf 3154436111) (lf 3154436111)) (node (lf 48933972254741) (lf 123159664394326) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587536) (lf 666607514057605128) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46731190542357) (lf 963877532305375248) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953510057) (lf 92369446043676) (lf 12953510057) (lf 12953510057)) (node (lf 1117015867454570708) (lf 1004413776705437704) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16712114393) (lf 1098997064119549964) (lf 16712114393) (lf 16712114393))) (node (node (lf 33537050976269) (lf 1008901984982138926) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 8264979106917989695528) (lf 581699) (lf 581699)) (node (lf 942183) (lf 122607492284452) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 945859281344233508) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10773348921001831055364) (lf 1008919579315667022) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113813078204559) (lf 8043744282121173909550) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905372803301) (lf 972885278027612228) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326259) (lf 9003074060844199149628) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 8560262135479863541828) (lf 90117)) (node (lf 56628540203047) (lf 963886881576763476) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125297806) (lf 9298140893534214635566) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9150666052579048063144) (lf 1062957271447494724) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 756688309476966532) (lf 3162467) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403384938639) (lf 138548129792016) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 131956025983066) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 1062924286098178056) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312403) (lf 1080971122617221136) (lf 10537312403) (lf 10537312403)) (node (lf 1581209) (lf 9150341751067296202780) (lf 1581209) (lf 1581209)) (node (lf 1117015867454554264) (lf 74773166784520) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 2056315) (lf 846758097832935444) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 1116999921649516590) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 7822284270745919422504) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 107758515421220) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 1098981670956531748) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1204363) (lf 3342661) (lf 1044953867785830488) (lf 1204363)) (node (lf 7046766631) (lf 1117015865977405536) (lf 7046766631) (lf 7046766631)) (node (lf 123709085573265) (lf 105565599039546) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040943819) (lf 945866978798223434) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3195253) (lf 5301739535) (lf 5301739535)) (node (lf 532521) (lf 6862945483724127797272) (lf 532521) (lf 532521)) (node (lf 1098997070629994644) (lf 9150593980134220103758) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 68727597867109) (lf 111055640756236) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893319) (lf 756694358065217564) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393259) (lf 8043645193033766928412) (lf 138001394393259) (lf 138001394393259)) (node (lf 1126021967331803290) (lf 108858027065356) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846250171) (lf 846758099980615700) (lf 16846250171) (lf 16846250171))) (node (node (lf 778263) (lf 13087752250) (lf 778263) (lf 778263)) (node (lf 12027736546106338197510) (lf 8855364989270316662824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852597349) (lf 129757338239012) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 1062964968028782628) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3293521) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 6862945479326081286160) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410953392339) (lf 9298086860234290741312) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584210991) (lf 972892974609006674) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (node (lf 11289920815357025861650) (lf 9297942723055982067736) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191327264458147414166) (lf 8855446081551400173658) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298276040563618513108) (lf 972870983906312204) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10268893321) (lf 1116999920441557020) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311901) (lf 9150539909450900865052) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 134148203995148) (lf 778331) (lf 778331)) (node (lf 141304224653501) (lf 765703198936973348) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214830105) (lf 1008913531800387648) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 100067235512366) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892455) (lf 1062972119015325738) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 8560226090190170095654) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3277145) (lf 13355835527) (lf 13355835527)) (node (lf 303117) (lf 6863008529720864587792) (lf 303117) (lf 303117)) (node (lf 48933972369429) (lf 119860592590926) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584194665) (lf 129757338239068) (lf 7584194665) (lf 7584194665))) (node (node (lf 5570453523) (lf 878301992559493136) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 9298113859841822457880) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691792317210438565912) (lf 1004384089891045384) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 70926621122665) (lf 1098981670956531724) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698127515) (lf 819750800632234030) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 9150368779262130241576) (lf 1581247) (lf 1581247)) (node (lf 106390194929471084095537184) (lf 972858889748545556) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 1062942977795899428) (lf 2105583) (lf 2105583))) (node (node (lf 15100813465) (lf 15033983072) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 9298023799943902789678) (lf 1695823) (lf 1695823)) (node (lf 1908841) (lf 1004418178241675324) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 1062942977796309034) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 9002956972751445442630) (lf 155659)) (node (lf 96218610196615) (lf 1117009268907638868) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192783) (lf 9298239972726016966702) (lf 62128917192783) (lf 62128917192783)) (node (lf 1117024664621449384) (lf 909835982755938374) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 2885787659) (lf 3178857) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664227982) (lf 8855391997673941401616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 136354475212896) (lf 134704470319301) (lf 134704470319301)) (node (lf 7718199347) (lf 7969876220142187741192) (lf 7718199347) (lf 7718199347))) (node (node (lf 14295441557) (lf 878297595049787416) (lf 14295441557) (lf 14295441557)) (node (lf 2039961) (lf 7084333436405832597532) (lf 2039961) (lf 2039961)) (node (lf 51133398278171) (lf 1099000913752653832) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615675) (lf 81370034765844) (lf 8389615675) (lf 8389615675))) (node (node (lf 846764701413228692) (lf 12215148598) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459212463387459588) (lf 8855301938875533361192) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925351) (lf 111057050353700) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 1062957271447273508) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 1135043458626453624) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948497) (lf 9298023806540972556346) (lf 16174948497) (lf 16174948497)) (node (lf 1941613) (lf 111057050501194) (lf 1941613) (lf 1941613))) (node (node (lf 9731956875) (lf 3252619) (lf 9731956875) (lf 9731956875)) (node (lf 925761) (lf 8855193843688383250456) (lf 925761) (lf 925761)) (node (lf 48934106488855) (lf 8265123246295321624660) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781798484) (lf 6174310412) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429642887) (lf 878301993364799516) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 117658213859356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555816989) (lf 122609505796108) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084829) (lf 9002893894868871446548) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1319055) (lf 1008913531397734458) (lf 1319055) (lf 1319055)) (node (lf 963883583311200390) (lf 8855392010868080934952) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315693637) (lf 1004410480183771174) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 1098997064119549988) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3227987) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 8264898028930557345808) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410819158163) (lf 8855392024062220468288) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194343) (lf 1044950569250971730) (lf 16175194343) (lf 16175194343))) (node (node (lf 87970662170760) (lf 3441023) (lf 87970662170760) (lf 87970662170760)) (node (lf 133603213631667) (lf 113259898847256) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777753) (lf 9298240000213807661152) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 972875381952888844) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877013) (lf 837761900606865448) (lf 14563877013) (lf 14563877013)) (node (lf 139101174472891) (lf 9298140883638609985564) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827035) (lf 1004393986301149204) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975676) (lf 936839987327189028) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2214797329) (lf 1135012667535654947) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 9150404811357684154414) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047274535) (lf 1004411580500721714) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 8707908129171172032550) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541666230281) (lf 3195229) (lf 22541666230281) (lf 22541666230281)) (node (lf 892941) (lf 7600896307069098344464) (lf 892941) (lf 892941)) (node (lf 64327135158341) (lf 138552290541646) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107241) (lf 1099008059235991647) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 878304191582781456) (lf 14161207443) (lf 14161207443)) (node (lf 12282290327) (lf 9298140881439586730008) (lf 12282290327) (lf 12282290327)) (node (lf 119311441764505) (lf 1004400582565707784) (lf 119311441764505) (lf 119311441764505)) (node (lf 13872496543863466164312) (lf 1062958370958917644) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14698373275) (lf 878307492130979886) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 8855256902879259574312) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909264) (lf 1044916484390510612) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2056431) (lf 972875381952888868) (lf 2056431) (lf 2056431))) (node (node (lf 8265006124671490523280) (lf 16644595832) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 43435743043599) (lf 131953073193006) (lf 43435743043599) (lf 43435743043599)) (node (lf 108807751488355205487820840) (lf 891820484734795844) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326245) (lf 882808887232200764) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1098989367538188362) (lf 1138821)) (node (lf 8486285992611741450374) (lf 1080981569252753494) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513271053890756686) (lf 7822284278442500816950) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7449960523) (lf 1004418178912763974) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 3506539) (lf 11476787339) (lf 11476787339)) (node (lf 385041) (lf 6420169582758764707864) (lf 385041) (lf 385041)) (node (lf 119311307415701) (lf 138555109113976) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 1044916484389896204) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822122132367603810436) (lf 927848735823216664) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711491737) (lf 9150368772665060474908) (lf 16711491737) (lf 16711491737)) (node (lf 67626072694811) (lf 14965571596) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255135803) (lf 8560036929110215540756) (lf 8255135803) (lf 8255135803))) (node (node (lf 103364630364308) (lf 963877534855512118) (lf 103364630364308) (lf 103364630364308)) (node (lf 15369674949) (lf 116559507521576) (lf 15369674949) (lf 15369674949)) (node (lf 1990891) (lf 122609640030244) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 972888576092618788) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 83572547584016) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618231379) (lf 119859653066816) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177963) (lf 1062972121162809418) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745222795) (lf 3506553) (lf 11745222795) (lf 11745222795)) (node (lf 7583637521) (lf 6862972505321892069400) (lf 7583637521) (lf 7583637521)) (node (lf 103367511432038939215151126) (lf 9150593983432754987092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549875) (lf 846767993437601804) (lf 16980549875) (lf 16980549875))) (node (node (lf 13745439023113) (lf 10940022812) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575931) (lf 136349911810076) (lf 4362575931) (lf 4362575931)) (node (lf 68725987057749) (lf 122610042732556) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329235005) (lf 8707800032884510294036) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269903) (lf 12886237248) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 9298140890235679752232) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 1004418176765280294) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 1099005860212703268) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 892971) (lf 6715398548333900709904) (lf 892971) (lf 892971)) (node (lf 8043744303020015894674) (lf 9298122889031309770816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943791) (lf 118753631895640) (lf 16040943791) (lf 16040943791))) (node (node (lf 936836693155233928) (lf 1597475) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 2007219) (lf 123155503644696) (lf 2007219) (lf 2007219)) (node (lf 66526963769431) (lf 122606687084582) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 891816085010481164) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 11275624488) (lf 1269787) (lf 1269787)) (node (lf 16980123837) (lf 6715398561528040243240) (lf 16980123837) (lf 16980123837)) (node (lf 53332555800657) (lf 882786897200971796) (lf 53332555800657) (lf 53332555800657)) (node (lf 1056887) (lf 1098969576328445988) (lf 1056887) (lf 1056887))) (node (node (lf 6509830161) (lf 13826023502) (lf 6509830161) (lf 6509830161)) (node (lf 15906463941) (lf 8264979110216524578862) (lf 15906463941) (lf 15906463941)) (node (lf 15638257863) (lf 1004421476105519154) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 846770194608521258) (lf 3391773) (lf 3391773)))) (node (node (node (lf 84122371432583) (lf 3318163) (lf 84122371432583) (lf 84122371432583)) (node (lf 7315365901) (lf 8855301925681393827856) (lf 7315365901) (lf 7315365901)) (node (lf 64327672078421) (lf 131955623329876) (lf 64327672078421) (lf 64327672078421)) (node (lf 141303419314385) (lf 846751500762972168) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220629) (lf 13087408144) (lf 1220629) (lf 1220629)) (node (lf 1499305) (lf 6715371533333206204444) (lf 1499305) (lf 1499305)) (node (lf 136904298930389) (lf 891787499385962504) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130793) (lf 118753430536204) (lf 16712130793) (lf 16712130793))) (node (node (lf 51129237069837) (lf 954870335063883822) (lf 51129237069837) (lf 51129237069837)) (node (lf 1153027620231151776) (lf 102265856147496) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9445746397715736690848) (lf 122606686879780) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1958111) (lf 891816085010481188) (lf 1958111) (lf 1958111))) (node (node (lf 1368227) (lf 963883583041880142) (lf 1368227) (lf 1368227)) (node (lf 114912858300615) (lf 8265096203806836424750) (lf 114912858300615) (lf 114912858300615)) (node (lf 13282196226605860028456) (lf 1004417079266902084) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326257) (lf 7969930291925018607676) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 9002983999846767853648) (lf 1138823)) (node (lf 2751782949) (lf 1117012567442522202) (lf 2751782949) (lf 2751782949)) (node (lf 1513271053890756624) (lf 9298023804341949300790) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16040960235) (lf 1062958370959122502) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887580933094851559428) (lf 3441009) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583686697) (lf 8264843990133075312664) (lf 7583686697) (lf 7583686697)) (node (lf 972894631594852500) (lf 8855401038958056620110) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16309182643) (lf 97859890610188) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 981891931351760920) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 102265050841116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 122606955347980) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 9002776801278559600660) (lf 16980598971) (lf 16980598971))) (node (node (lf 270351) (lf 1135014320695902262) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 131952670539816) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 14966030372) (lf 1990819) (lf 1990819)) (node (lf 17248952545) (lf 1044949469739221028) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 4630618117) (lf 4630618117)) (node (lf 3959808043) (lf 85771570872336) (lf 3959808043) (lf 3959808043)) (node (lf 50033618214931) (lf 138551351017536) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980484325) (lf 972891875097378896) (lf 16980484325) (lf 16980484325))) (node (node (lf 9346855575561) (lf 3375485) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439284424723) (lf 7895990173451506008088) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311441748119) (lf 9150566962934502342742) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980582645) (lf 846770192460890124) (lf 16980582645) (lf 16980582645))) (node (node (lf 84628054144109948558278664) (lf 963877533110681628) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8389107771) (lf 8265069172313467502620) (lf 8389107771) (lf 8389107771)) (node (lf 12839492374438441861204) (lf 127558314950668) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672121417788) (lf 972858889547218964) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564815) (lf 963875879145463872) (lf 1564815) (lf 1564815)) (node (lf 12175328519692063694914) (lf 9150666016837537234984) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443613413) (lf 1099000915765919782) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 7674737338654227218470) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 4093992973) (lf 8264925050528321617936) (lf 4093992973) (lf 4093992973)) (node (lf 1744981) (lf 9150593972437638709312) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 1062972122102333528) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570207763) (lf 756683904920084496) (lf 5570207763) (lf 5570207763)) (node (lf 2007189) (lf 8265069170114444247064) (lf 2007189) (lf 2007189)) (node (lf 53332287332377) (lf 122609640030271) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781943) (lf 972880879511109644) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 1080956280485314600) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 7600842277067709333544) (lf 532543) (lf 532543)) (node (lf 53332555735073) (lf 1004413777510744084) (lf 53332555735073) (lf 53332555735073)) (node (lf 974943) (lf 936842186350477348) (lf 974943) (lf 974943))) (node (node (lf 12953329821) (lf 14362894422) (lf 12953329821) (lf 12953329821)) (node (lf 129756332376260) (lf 8043645202929371578414) (lf 129756332376260) (lf 129756332376260)) (node (lf 16577781959) (lf 882808887433527356) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 8707800044979138199594) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92919001391241) (lf 3473761) (lf 92919001391241) (lf 92919001391241)) (node (lf 7449468967) (lf 119856431841296) (lf 7449468967) (lf 7449468967)) (node (lf 64327403610133) (lf 131955757547606) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731837136) (lf 747672307484622856) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182728842672787832836) (lf 981891930814890000) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953510041) (lf 7822176177757792567324) (lf 12953510041) (lf 12953510041)) (node (lf 1008925627905638552) (lf 1004417075240370184) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141303956185305) (lf 1062977062656868364) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 51129237020685) (lf 1008901980485607470) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 8855274917277769089064) (lf 614467) (lf 614467)) (node (lf 942187) (lf 103358321360932) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 972880879511109668) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 1080977171206242382) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 8265105211006091182126) (lf 131405532717199) (lf 131405532717199)) (node (lf 132506789388457) (lf 1004421477313478724) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359031) (lf 7969903274725300846660) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 9002983993249698086980) (lf 286725)) (node (lf 88859811084653856798556166) (lf 981901280086278228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125265038) (lf 8855446057362144362542) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080992019110461608) (lf 1062972120760156228) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 756688309946753158) (lf 3260771) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 855780147877691534) (lf 7896134284241535614992) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530437) (lf 136354072559706) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852679219) (lf 8560036922513145774088) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108525670547) (lf 1116999919636250640) (lf 117108525670547) (lf 117108525670547)) (node (lf 2040001) (lf 9297915703657241051164) (lf 2040001) (lf 2040001)) (node (lf 1794139) (lf 122604674056200) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 882786895388770324) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280076) (lf 1135002774548742190) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 7896071247040891846696) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 122608700391460) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 945863679390810148) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597579) (lf 3162439) (lf 1098997064119582808) (lf 1597579)) (node (lf 57727112241161) (lf 1135030264486920288) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595473) (lf 7600923351756606799930) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040943787) (lf 1004418179181199434) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723147) (lf 3277173) (lf 5301723147) (lf 5301723147)) (node (lf 335889) (lf 7084306412609045069848) (lf 335889) (lf 335889)) (node (lf 1761367) (lf 8043744303011894837332) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 114354578292748) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282175639) (lf 878294296783290396) (lf 12282175639) (lf 12282175639)) (node (lf 138001260044443) (lf 8265006121918684200988) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956382669815962) (lf 122608834625548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 7748515297854340235284) (lf 16846119099) (lf 16846119099))) (node (node (lf 86441664369572614215221262) (lf 927848738104918074) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 9150512894450206359592) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258181) (lf 134148203995172) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 118753430536228) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 13221568645) (lf 13221568645)) (node (lf 1053944579064422562) (lf 7084306408210998558736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605092925651) (lf 7896161332227578953792) (lf 133605092925651) (lf 133605092925651)) (node (lf 7449960527) (lf 1004421478253002834) (lf 7449960527) (lf 7449960527))) (node (node (lf 5435957257) (lf 3359103) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 105563317338136) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 9150593986731289870426) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 1044928579017981964) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 1135014318951071772) (lf 88520954912905) (lf 88520954912905)) (node (lf 8389107741) (lf 9298113862040845713436) (lf 8389107741) (lf 8389107741)) (node (lf 778327) (lf 134155384815628) (lf 778327) (lf 778327)) (node (lf 139104664527037) (lf 801731996492808228) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2214830097) (lf 1080969474624847936) (lf 2214830097) (lf 2214830097)) (node (lf 14698537163) (lf 7822239238048180518958) (lf 14698537163) (lf 14698537163)) (node (lf 7449944167) (lf 1099000916034355242) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 972868785151868966) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 892965) (lf 7084369458605781860368) (lf 892965) (lf 892965)) (node (lf 51132995625029) (lf 123159127523406) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584194641) (lf 134148203970623) (lf 7584194641) (lf 7584194641))) (node (node (lf 10134659219) (lf 837748699420712976) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 9298122867041077215256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900403601495457816) (lf 74773166325768) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 66528306077785) (lf 1044942872669356044) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698111123) (lf 878301994572759086) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 9297942731852075089960) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095471648) (lf 1004421474092253204) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105567) (lf 846774590507466788) (lf 2105567) (lf 2105567))) (node (node (lf 12953329809) (lf 16107462768) (lf 12953329809) (lf 12953329809)) (node (lf 44535523139655) (lf 113261375242286) (lf 44535523139655) (lf 44535523139655)) (node (lf 66527500754985) (lf 1004421476776607804) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195173) (lf 1098971775352143914) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 9002983994349209714758) (lf 286739)) (node (lf 127005338443943) (lf 1135023667417153620) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412305) (lf 9298276001523035996206) (lf 53331750412305) (lf 53331750412305)) (node (lf 1925227) (lf 1004413780866187334) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3211625) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 9298113855443775946768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 138553498501216) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 7969930263337716285448) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 878304192119652376) (lf 10537312389) (lf 10537312389)) (node (lf 12953395353) (lf 95667980976156) (lf 12953395353) (lf 12953395353)) (node (lf 67626206978123) (lf 81370235961356) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332411) (lf 1044916484390027284) (lf 8255332411) (lf 8255332411))) (node (node (lf 87971467575444) (lf 13087719478) (lf 87971467575444) (lf 87971467575444)) (node (lf 1459221259480481796) (lf 9150449844055423057960) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990887) (lf 122609103093796) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 1098986069003108388) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 7046766601) (lf 6198790635077291409424) (lf 7046766601) (lf 7046766601)) (node (lf 132506252353681) (lf 113262583201856) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389533805) (lf 122609103241290) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956871) (lf 3375481) (lf 9731956871) (lf 9731956871)) (node (lf 925713) (lf 9150341748868272947224) (lf 925713) (lf 925713)) (node (lf 65426781003847) (lf 9150566961834990714964) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936103172250566740) (lf 127550328438796) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429905047) (lf 878304192388087836) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 119857237147676) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605909) (lf 115455096930316) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889558109) (lf 7969885233938512265236) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1564833) (lf 1080966176089964602) (lf 1564833) (lf 1564833)) (node (lf 1035941177349128326) (lf 9150539916047970631720) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693605) (lf 1004411579695415334) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 129749620588580) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3277139) (lf 1006706695) (lf 1006706695)) (node (lf 352293) (lf 8855193839290336739344) (lf 352293) (lf 352293)) (node (lf 133605361377491) (lf 9298113881832055013440) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194319) (lf 1062964968028889170) (lf 16175194319) (lf 16175194319))) (node (node (lf 936836693155233928) (lf 3506559) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8929061901273685835922) (lf 116558433779736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348821) (lf 122604673818632) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130803) (lf 1044932977064558604) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805780617) (lf 878304193193394216) (lf 10805780617) (lf 10805780617)) (node (lf 12685107357) (lf 8855446047466539712540) (lf 12685107357) (lf 12685107357)) (node (lf 1827031) (lf 1004400583371014164) (lf 1827031) (lf 1827031)) (node (lf 1153060609606910140) (lf 972868784883023908) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 4362346521) (lf 1135012670153392192) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 9297978763947629002798) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 6912794663) (lf 1004413779524010034) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 9003056034351061729318) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740061023700435124228) (lf 3244381) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4093943821) (lf 105562780467216) (lf 4093943821) (lf 4093943821)) (node (lf 46734814781461) (lf 117661971955796) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347177) (lf 1099008066416705644) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161240211) (lf 864780748316999696) (lf 14161240211) (lf 14161240211)) (node (lf 16577388711) (lf 9150593950447406153752) (lf 16577388711) (lf 16577388711)) (node (lf 136904298930391) (lf 1004406080123928584) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872528070710259417176) (lf 972891874627551244) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 8043618171440365453450) (lf 11678277678) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601568) (lf 9150404808059149271080) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1013431976446263456) (lf 1062930883168428052) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2056415) (lf 1044932977064558628) (lf 2056415) (lf 2056415))) (node (node (lf 303139) (lf 16912769148) (lf 303139) (lf 303139)) (node (lf 61028197523471) (lf 136351119769646) (lf 61028197523471) (lf 61028197523471)) (node (lf 13282160193960349040680) (lf 1004411581708681284) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162407) (lf 7969885255928744820796) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 7969939310119389642832) (lf 1204357)) (node (lf 8486322021408760414342) (lf 1117010368419266646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1513262256791076880) (lf 8043645207327418089526) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8255266891) (lf 1004421477447696454) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476885643) (lf 3195245) (lf 11476885643) (lf 11476885643)) (node (lf 925743) (lf 7084252369413516525592) (lf 925743) (lf 925743)) (node (lf 134704738771093) (lf 8043735292514105196622) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 1062930883167813644) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 954870333587488792) (lf 1237015) (lf 1237015)) (node (lf 1116998272919339160) (lf 9297942725255005323292) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 104575551798932480008470554) (lf 122606686879756) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599027) (lf 7674611227969055965204) (lf 16980599027) (lf 16980599027))) (node (node (lf 103364831715476) (lf 981891933365026870) (lf 103364831715476) (lf 103364831715476)) (node (lf 14295801989) (lf 117659019165736) (lf 14295801989) (lf 14295801989)) (node (lf 1925315) (lf 118753631862820) (lf 1925315) (lf 1925315)) (node (lf 17249018097) (lf 945870276460675108) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (node (lf 15637749897) (lf 8855121781696298680336) (lf 15637749897) (lf 15637749897)) (node (lf 63228026200147) (lf 123158187999296) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104396091621) (lf 1098989367538212938) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222791) (lf 3539321) (lf 11745222791) (lf 11745222791)) (node (lf 7583834129) (lf 7084333434206809341976) (lf 7583834129) (lf 7583834129)) (node (lf 103367511432038939215052822) (lf 9298167936022699835476) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662549) (lf 936839987327189004) (lf 16443662549) (lf 16443662549))) (node (node (lf 18143619751945) (lf 13087506460) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738222026781) (lf 138548935098396) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767837) (lf 6376095756) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 7969939277134040809492) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826971) (lf 13087801408) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 8855446054063609479208) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906709733) (lf 1004421475300212774) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 1099008059235991588) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 4764917767) (lf 4764917767)) (node (lf 4093992997) (lf 7084333429808762830864) (lf 4093992997) (lf 4093992997)) (node (lf 8929188018558074372242) (lf 8265123235300205346880) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911055) (lf 122610042765400) (lf 16040911055) (lf 16040911055))) (node (node (lf 114359947894920) (lf 878285499884830736) (lf 114359947894920) (lf 114359947894920)) (node (lf 16443138197) (lf 131951596797976) (lf 16443138197) (lf 16443138197)) (node (lf 53332287348761) (lf 122608700391487) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880279) (lf 909830483788398604) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378259) (lf 13087604776) (lf 1946378259) (lf 1946378259)) (node (lf 139101174472861) (lf 6862972514117985091624) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313305) (lf 1004410478975811604) (lf 70925010313305) (lf 70925010313305)) (node (lf 1056863) (lf 846770192460890148) (lf 1056863) (lf 1056863))) (node (node (lf 6510092321) (lf 14228414548) (lf 6510092321) (lf 6510092321)) (node (lf 15906513093) (lf 9150422825756193669166) (lf 15906513093) (lf 15906513093)) (node (lf 15638257831) (lf 122607492628530) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 8707709972986590625834) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92918464454791) (lf 3375457) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 113259361976336) (lf 1433647) (lf 1433647)) (node (lf 51133264076821) (lf 136353669906516) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445818464107210014928) (lf 972852292208394248) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 15944596496403) (lf 927831143100301328) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499289) (lf 6862945485923151052828) (lf 1499289) (lf 1499289)) (node (lf 123709622493337) (lf 1004411577682149384) (lf 123709622493337) (lf 123709622493337)) (node (lf 136905641238745) (lf 1044953867785797644) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51129505521685) (lf 963877534318641198) (lf 51129505521685) (lf 51129505521685)) (node (lf 1597507) (lf 7822257249148155150376) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 105014769303588) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 909830483788398628) (lf 1958079) (lf 1958079))) (node (node (lf 1400995) (lf 981897981551394894) (lf 1400995) (lf 1400995)) (node (lf 131405666967751) (lf 9150539919346505515054) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905372803303) (lf 945863680263340100) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162419) (lf 945859282015502396) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 972892974407680082) (lf 1204359)) (node (lf 22542605918217) (lf 1135026965952036954) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206735) (lf 123157516910646) (lf 15101206735) (lf 15101206735)) (node (lf 16846266603) (lf 1062972120894373958) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 4362461201) (lf 9150287705672744402968) (lf 4362461201) (lf 4362461201)) (node (lf 1098997070630109332) (lf 9150548944137946316878) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9224480056519836713138) (lf 103358119837708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659603) (lf 1008913529116033048) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 105563585773596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331868874) (lf 105015977410572) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846315739) (lf 7305757411287486660628) (lf 16846315739) (lf 16846315739))) (node (node (lf 778273) (lf 864793393975787578) (lf 778273) (lf 778273)) (node (lf 47834057990151) (lf 136350717116456) (lf 47834057990151) (lf 47834057990151)) (node (lf 8929278100447367282850) (lf 127550328922148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 1062963868517138468) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 2483200005) (lf 2483200005)) (node (lf 7181131819) (lf 7822122127965194256400) (lf 7181131819) (lf 7181131819)) (node (lf 102158438020456222141603906) (lf 7822347334334842257472) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135039063399416036) (lf 1004421478118785104) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 18143082815497) (lf 3391869) (lf 18143082815497) (lf 18143082815497)) (node (lf 63225878470707) (lf 8264925054926368129048) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415255) (lf 9298140915524447191126) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114389) (lf 882798990016725004) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330573015638421454868) (lf 981891931620196380) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 68723570860061) (lf 9150512887853136592924) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839366271999406669852) (lf 129749620350988) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792886373586534460) (lf 8560262109091584475156) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826959) (lf 981890282822516800) (lf 1826959) (lf 1826959)) (node (lf 12175256455500754599946) (lf 9298239969427482083368) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676933) (lf 1004410480452206634) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 7748569350945473429542) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3178841) (lf 11208302727) (lf 11208302727)) (node (lf 7315365931) (lf 8855220860888101011472) (lf 7315365931) (lf 7315365931)) (node (lf 51133264076883) (lf 9298167925027583557696) (lf 51133264076883) (lf 51133264076883)) (node (lf 1974385) (lf 1099000919121363032) (lf 1974385) (lf 1974385))) (node (node (lf 5570224147) (lf 756694357259911184) (lf 5570224147) (lf 5570224147)) (node (lf 16443220117) (lf 9150512885654113337368) (lf 16443220117) (lf 16443220117)) (node (lf 66526426865689) (lf 122610042732607) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577650871) (lf 103360267517964) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 1080971124227833896) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 7822203205952626606120) (lf 516155) (lf 516155)) (node (lf 70925010313249) (lf 1004417076045676564) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138689183988937637950) (lf 972870983906312228) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15100813469) (lf 14631067738) (lf 15100813469) (lf 15100813469)) (node (lf 15839396042) (lf 8265006131814288850990) (lf 15839396042) (lf 15839396042)) (node (lf 16577781927) (lf 1004410481660166204) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 9002956957358282653738) (lf 3440927) (lf 3440927)))) (node (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 91277957943849737030778894) (lf 123154966773776) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045637) (lf 136353804124246) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011731804368) (lf 765686706262540296) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 83418980732527781374738436) (lf 1008895936393117712) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711688375) (lf 7895963154052764991516) (lf 16711688375) (lf 16711688375)) (node (lf 9150593986187843240088) (lf 1004418174752014344) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17249018089) (lf 1099005860212703244) (lf 17249018089) (lf 17249018089))) (node (node (lf 51131384569877) (lf 1008913530592428078) (lf 51131384569877) (lf 51131384569877)) (node (lf 680003) (lf 9150422822457658785832) (lf 680003) (lf 680003)) (node (lf 876579) (lf 105015977410596) (lf 876579) (lf 876579)) (node (lf 8658067577) (lf 103360267517988) (lf 8658067577) (lf 8658067577))) (node (node (lf 30239724216359) (lf 1080977173353726030) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532684431) (lf 9150548926545760272430) (lf 131405532684431) (lf 131405532684431)) (node (lf 136904835899561) (lf 107758515617860) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424567) (lf 7969939303522319876164) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 1098986069003305028) (lf 90119)) (node (lf 88859811120682653817520134) (lf 1008922877850550356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 9150593962542034059310) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117020816129425576) (lf 1098986069003329604) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 756688309946753156) (lf 3309923) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1071961176664260774) (lf 8043735258429244735504) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771155) (lf 138553095848026) (lf 134704738771155) (lf 134704738771155)) (node (lf 8255332435) (lf 8707610875103090622472) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537345173) (lf 878287699444989976) (lf 10537345173) (lf 10537345173)) (node (lf 1384601) (lf 6715398554930970476572) (lf 1384601) (lf 1384601)) (node (lf 51133398278219) (lf 1044909887320743944) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 936830091722522644) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663780156267462668) (lf 1135014320159031342) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 8043645199630836695080) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 108858027065380) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 972885277557686308) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 1117024659922944112) (lf 2751766537) (lf 2751766537)) (node (lf 16175079633) (lf 7822284280641524072506) (lf 16175079633) (lf 16175079633)) (node (lf 16846250155) (lf 972888576562495562) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723143) (lf 3309941) (lf 5301723143) (lf 5301723143)) (node (lf 925737) (lf 92369177608216) (lf 925737) (lf 925737)) (node (lf 48934106587207) (lf 8265105231896812109908) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676557187077582389332) (lf 115454224138252) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429659287) (lf 783715955829489692) (lf 14429659287) (lf 14429659287)) (node (lf 7010609527555859234970) (lf 113260167282716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555817045) (lf 111057050353676) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298289549712696230074) (lf 7969876226739257507860) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319067) (lf 963877535123947578) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 9298086847040151207976) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258149) (lf 134155384815652) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 1044953867785797668) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 92368640737296) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 118211795902611) (lf 8043735284817523802176) (lf 118211795902611) (lf 118211795902611)) (node (lf 7449731119) (lf 115455097012306) (lf 7449731119) (lf 7449731119))) (node (node (lf 114908697059465) (lf 3383707) (lf 114908697059465) (lf 114908697059465)) (node (lf 12550824083) (lf 8265006119719660945432) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 9298167939321234718810) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 1062942977795899404) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876937) (lf 783718705078321192) (lf 10268876937) (lf 10268876937)) (node (lf 12953559227) (lf 9298122869240100470812) (lf 12953559227) (lf 12953559227)) (node (lf 778319) (lf 81370236092436) (lf 778319) (lf 778319)) (node (lf 1153060609606975724) (lf 846767993437601828) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 4362346525) (lf 1080971125838446656) (lf 4362346525) (lf 4362346525)) (node (lf 15772278987) (lf 8264961095818015064110) (lf 15772278987) (lf 15772278987)) (node (lf 7986815079) (lf 1004406082942500914) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 8560262118987189125158) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 13356032135) (lf 13356032135)) (node (lf 499725) (lf 100065222246416) (lf 499725) (lf 499725)) (node (lf 64327672045651) (lf 131955220676686) (lf 64327672045651) (lf 64327672045651)) (node (lf 7584161873) (lf 134155384815708) (lf 7584161873) (lf 7584161873))) (node (node (lf 10403094675) (lf 837759150552727568) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503480342) (lf 8265123213309972791320) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709622509781) (lf 122604673597448) (lf 123709622509781) (lf 123709622509781)) (node (lf 113643749955258445950943320) (lf 1062957271447273484) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550627467) (lf 878304193596047406) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 100066832859176) (lf 1564855) (lf 1564855)) (node (lf 106390194929471083827036192) (lf 81370236551188) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105535) (lf 882803388063301668) (lf 2105535) (lf 2105535))) (node (node (lf 15100813457) (lf 16107724912) (lf 15100813457) (lf 15100813457)) (node (lf 61028331806791) (lf 116559910174766) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528037642281) (lf 122608163717180) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 8707908131370195288106) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 1098987168514932806) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 981902379597906006) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434513) (lf 7084387493895012302902) (lf 62127843434513) (lf 62127843434513)) (node (lf 7315742795) (lf 1004417079401119814) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033287691) (lf 3260777) (lf 5033287691) (lf 5033287691)) (node (lf 385065) (lf 8855446040869469945872) (lf 385065) (lf 385065)) (node (lf 134704470319253) (lf 136355548954736) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846332147) (lf 81366276538380) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525670533) (lf 10200834072) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688361) (lf 8264925057125391384604) (lf 16711688361) (lf 16711688361)) (node (lf 51133398212635) (lf 122605478772748) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255266907) (lf 1062930883167944724) (lf 8255266907) (lf 8255266907))) (node (node (lf 846764701413228692) (lf 927848737836482614) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11953940565910645915652) (lf 9298023796645367906344) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892547) (lf 122609505796132) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 936857579513495588) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 11342766217) (lf 6420151563962208682000) (lf 11342766217) (lf 11342766217)) (node (lf 1080987069898670224) (lf 116561118134336) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13429788193594314408036) (lf 1044946171204460618) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745239183) (lf 3424633) (lf 11745239183) (lf 11745239183)) (node (lf 4362412049) (lf 9297915701458217795608) (lf 4362412049) (lf 4362412049)) (node (lf 47834326425623) (lf 9298140914424935563348) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028083) (lf 129749620129804) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7896026202252887867526) (lf 864780749122306076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 123155772080156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294557) (lf 122609640030220) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 7969903248337021779988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826977) (lf 1080971125435793466) (lf 1826977) (lf 1826977)) (node (lf 1035945575395639430) (lf 9298113868637915480104) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 1004413778718703654) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 134148203970596) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3293523) (lf 1543577607) (lf 1543577607)) (node (lf 499755) (lf 9150341744470226436112) (lf 499755) (lf 499755)) (node (lf 120410953375891) (lf 8265105220901695832128) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194287) (lf 1062972121699680338) (lf 16175194287) (lf 16175194287))) (node (node (lf 114358941237384) (lf 3539327) (lf 114358941237384) (lf 114358941237384)) (node (lf 1548467) (lf 117657945423896) (lf 1548467) (lf 1548467)) (node (lf 66526426882133) (lf 122605479125012) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 1062947375842476044) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563877001) (lf 864783498371137576) (lf 14563877001) (lf 14563877001)) (node (lf 16980091067) (lf 9298167905236374257692) (lf 16980091067) (lf 16980091067)) (node (lf 1827023) (lf 846758098034458644) (lf 1827023) (lf 1827023)) (node (lf 1139548161054703804) (lf 1044926379994693668) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6509830169) (lf 1135012667535679552) (lf 6509830169) (lf 6509830169)) (node (lf 14027415749) (lf 7084387489496965791790) (lf 14027415749) (lf 14027415749)) (node (lf 16040927463) (lf 1004417078058942514) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 7674692304856976687146) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740061028098481635332) (lf 3277149) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315365925) (lf 7822284257551779889168) (lf 7315365925) (lf 7315365925)) (node (lf 64327135158293) (lf 119860995244116) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507057856721) (lf 666607512983797768) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161436819) (lf 878307490117713936) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 9298167903037351002136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 882780300131205128) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872528070710125199448) (lf 1062963868517138444) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 1286173) (lf 13087653934) (lf 1286173) (lf 1286173)) (node (lf 12953559201) (lf 9297978760649094119464) (lf 12953559201) (lf 12953559201)) (node (lf 1153045214564909216) (lf 1062972117538930708) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2023663) (lf 1062947375842476068) (lf 2023663) (lf 2023663))) (node (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465358) (lf 138550143057966) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13282196222757368004648) (lf 909834883244310596) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359023) (lf 7969903270327254335548) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 9002956978249003581520) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1135024766928781398) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271052884099088) (lf 8265006136212335362102) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7181262891) (lf 108858027245638) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3260781) (lf 13624500363) (lf 13624500363)) (node (lf 4362461225) (lf 85772107743256) (lf 4362461225) (lf 4362461225)) (node (lf 134704470204565) (lf 8043744299713359953998) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315731) (lf 91262015537164) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691192343) (lf 963859940656201752) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 7084369465202851627036) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 105014769303564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 7969759133148945661972) (lf 16980599019) (lf 16980599019))) (node (node (lf 270363) (lf 1008913531129298998) (lf 270363) (lf 270363)) (node (lf 125908377182341) (lf 119858042454056) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 122610042732580) (lf 1925283) (lf 1925283)) (node (lf 17249018081) (lf 972891874627551268) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 1409392645) (lf 1409392645)) (node (lf 127554691580040) (lf 6198808649475800924176) (lf 127554691580040) (lf 127554691580040)) (node (lf 50033483997203) (lf 131954281152576) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175177957) (lf 1099000918181838922) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892968591) (lf 3187075) (lf 13892968591) (lf 13892968591)) (node (lf 11216124835161132302352) (lf 95667712540696) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 119311441748167) (lf 9298276022413756923988) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028069) (lf 1044926379994693644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 48929945329673) (lf 927848736091652124) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311931) (lf 7896134290838605381660) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 14966030348) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 945837291782946836) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237135) (lf 954868685058244672) (lf 1237135) (lf 1237135)) (node (lf 50033081278475) (lf 9150593959243499175976) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443580645) (lf 122606687322150) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 8560136018197622521894) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 2885984269) (lf 95667175669776) (lf 2885984269) (lf 2885984269)) (node (lf 8929206032956583854226) (lf 9298140903429819285568) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040911023) (lf 1044953867785855064) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 734172510832263184) (lf 1204243) (lf 1204243)) (node (lf 1548437) (lf 136349643374616) (lf 1548437) (lf 1548437)) (node (lf 66526426882073) (lf 122608834625599) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577880247) (lf 936852081955274764) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 981891932425502760) (lf 3959660571) (lf 3959660571)) (node (lf 16980091037) (lf 7084333443002902364200) (lf 16980091037) (lf 16980091037)) (node (lf 53332555800609) (lf 1004411578487455764) (lf 53332555800609) (lf 53332555800609)) (node (lf 1007735) (lf 882798990016725028) (lf 1007735) (lf 1007735))) (node (node (lf 10805813401) (lf 14228676692) (lf 10805813401) (lf 10805813401)) (node (lf 129756332376260) (lf 105564793733166) (lf 129756332376260) (lf 129756332376260)) (node (lf 16040911047) (lf 1062972119552196658) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 9002893906963499352106) (lf 3522845) (lf 3522845)))) (node (node (node (lf 84122371432581) (lf 3408225) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154468903) (lf 116557896908816) (lf 3154468903) (lf 3154468903)) (node (lf 64327403610181) (lf 119861129461846) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011731837160) (lf 1062924286097981448) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 15944596496389) (lf 954870333050617872) (lf 15944596496389) (lf 15944596496389)) (node (lf 2039991) (lf 7084306414808068325404) (lf 2039991) (lf 2039991)) (node (lf 136904298930329) (lf 909801897895477256) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712114409) (lf 1062968266563715084) (lf 16712114409) (lf 16712114409))) (node (node (lf 51129505521677) (lf 981891932828155950) (lf 51129505521677) (lf 51129505521677)) (node (lf 565315) (lf 8043618178033072422952) (lf 565315) (lf 565315)) (node (lf 876647) (lf 122606955348004) (lf 876647) (lf 876647)) (node (lf 1827007) (lf 936852081955274788) (lf 1827007) (lf 1827007))) (node (node (lf 1466531) (lf 1008919577168183374) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 9298113871936450363438) (lf 131405532717255) (lf 131405532717255)) (node (lf 132506789404841) (lf 1004418178778546244) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309875) (lf 8707908141265799938108) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 9002984000946279481426) (lf 1335431)) (node (lf 57727112241189) (lf 1080987066810892384) (lf 57727112241189) (lf 57727112241189)) (node (lf 16174948559) (lf 131953610063926) (lf 16174948559) (lf 16174948559)) (node (lf 15906726091) (lf 1099000917913403462) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973575) (lf 3482023) (lf 1140973575) (lf 1140973575)) (node (lf 7583834159) (lf 9297861658262689251352) (lf 7583834159) (lf 7583834159)) (node (lf 9002984002601856041108) (lf 9298122896727891165262) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 107756703219724) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 1116999920173121560) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 7600923335263932383260) (lf 103916399648939) (lf 103916399648939)) (node (lf 999919527894007962) (lf 107758515421196) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846315707) (lf 7453331363877431509012) (lf 16846315707) (lf 16846315707))) (node (node (lf 221207) (lf 878307492936286266) (lf 221207) (lf 221207)) (node (lf 12027736550504854511682) (lf 138549740404776) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1876069) (lf 127558314950692) (lf 1876069) (lf 1876069)) (node (lf 17248821441) (lf 1098992666072973348) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649227) (lf 6420223621556246741008) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 7896134310629814681664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1957999) (lf 122609505894480) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 3416479) (lf 1140957193) (lf 1140957193)) (node (lf 11289920815357227327522) (lf 8855220865286147522584) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 135804116164807) (lf 9150593984532266614870) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549845) (lf 891806189405683724) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330573015638421454856) (lf 1008913529384468508) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4362575901) (lf 8043735265026314502172) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 129749620613132) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 9002983966861419020308) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191210140627507527822) (lf 981891934036115520) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328513094792527882) (lf 9298275998224501112872) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443547845) (lf 1004411579963850794) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 7969930279830390702118) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3211609) (lf 13355786375) (lf 13355786375)) (node (lf 7315218445) (lf 9150368766067990708240) (lf 7315218445) (lf 7315218445)) (node (lf 48933972369477) (lf 116562057658446) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584211049) (lf 127550328922204) (lf 7584211049) (lf 7584211049))) (node (node (lf 3422773267) (lf 756683906732064784) (lf 3422773267) (lf 3422773267)) (node (lf 134153036513428) (lf 8043735262827291246616) (lf 134153036513428) (lf 134153036513428)) (node (lf 66526963769369) (lf 74773166129160) (lf 66526963769369) (lf 66526963769369)) (node (lf 2039929) (lf 1044938474622779404) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 1134999476013858856) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 8264925063722461151272) (lf 516151) (lf 516151)) (node (lf 106390194929471084095537232) (lf 945837291984273428) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105595) (lf 93464662720548) (lf 2105595) (lf 2105595))) (node (node (lf 10805780625) (lf 14631329882) (lf 10805780625) (lf 10805780625)) (node (lf 15839346884) (lf 8855301942174068244526) (lf 15839346884) (lf 15839346884)) (node (lf 15503777959) (lf 1004411581171810364) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 972870984175124522) (lf 3490079) (lf 3490079)))) (node (node (node (lf 684626317392527492) (lf 3514795) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 96218744414351) (lf 131951059927056) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 138552827412566) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153054011597586640) (lf 846751500763168776) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10182981044251920580612) (lf 1008913528579162128) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711606425) (lf 8264898035527627112476) (lf 16711606425) (lf 16711606425)) (node (lf 1117012018962530456) (lf 972852292678778888) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 16712016089) (lf 1099008059235991564) (lf 16712016089) (lf 16712016089))) (node (node (lf 51131384569869) (lf 1080971124630487086) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 105564391079976) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 103360468844580) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 1044938474622779428) (lf 8658067553) (lf 8658067553))) (node (node (lf 30239321546759) (lf 1117005970372755534) (lf 30239321546759) (lf 30239321546759)) (node (lf 8781650092566125297862) (lf 8265123225404600696878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905372803241) (lf 122608700588100) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506487) (lf 9002956971651933814852) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p26922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd7418d431d86ba0c7228bc5430a2d12c62a284b08967151425944b58a8a12d21f8c54707e10ef61bd83bc87830dec1e043bb86f60eea220c37d0881158e2a085628abf15042af45618a82158273cc4791cf143a60ea90e8a1b30d9486c439986fe0e62862c1f3218942a62a690a8a19b07d486650bf86ca42fa865c385219542062ef9080a20b079484c50878d36421a826c3772099440e0ee856ea0ab017c82a506786f2419a83ac54b20e93a0e1b48e82a06b16e481a428786d20a1a146c3690519101e2a78406848707d4121424783ea091a122c1f5048914762a5851c879b0e0c1e644018a9e10021ffc54f07fd10162a7840485df0d9c177432f86ca0cba194c36506510c9e1b28326842b07cc10a421783e6085a124c1f5049111661c2845888a70e14229421183e608421d7c381075d13262a684c8898f153426344c58a9a13121a4c36506910b360fb82cc849707d412543b187020ec21d6c38107590ea61c083a887570e041d54457870a115a260c54d0981130e2a684c28a4b152c29245218a96148228fc54b0a3d148e2a585228adb15242b6456b8a9215aa2b8c5490ae143b61c090ec88a30e1422850b783ea42da1aac1db06a9411e2a6904685d707cc1755101827a43fe43c87cd91621f3287ec03f071d43ee3ff885990fe21623fec8b10ff93d7e7af82c0a1f3193c33b50f783be034a87ac6a9071e208445350f381b24342878c1db06e507860f08372a1df1f1c45350ed80ce177c1d850eb816a02cc015438f86ee0e3a874c5410f16158a873c2a5054e29ca872d0e508c211ec23b8f24a1cb4394237846b1e4d439679a84831ff911561c28454a1c70da40578e82a1c31e142a290db0866219443388c7117e21d442a909f033212ca86fc5b50c0d43763c284d90a6a434c0e4888103061f5e40b87d6a1b7056c38984330a2d436638d83288acf15042b34399808a0e62811c54d0a9213e2801c5d50c0d3cf68018f3d08fe408a86bc64b0c92167286ac879115f22c445750d38a82072429a8562a00b17543014fff81aa2062795cf2b200a118c7ff4f419e82401c2369020a1a30ddc01f80ff214a0e3a22ac69b08a9433e6b88e5108da382222ac0ef08a943361c186290b390cae1b2832aa19703a422b50c9a1864312863c54d0a9213f2862c05d042911462a5854d08a1430e2ee85d90ef10b060f882c0a1830e140748454a17f1c6c19550718f1e41c285ec38508a942ee44887bb90e61eea85cc3810ba60eb2196c365065942de3148097049142d60ec80d085170da414550b38b4a17ba858c287215f195c329859c87170ddc1c550ad89ae135464550ab8b4a0e3a854c12709890e462d58390904321cc41047c790e61f1a853c37702f6413483590a590461f2640587c8a147162c2c68726a063177c81850a18b6a175438a509f89b2158a84ec79f085215c284dc79f03d20dca84cc0af01a10d561aa90978f260dca3c0c78106d942560f28372a1270ddc2d5838ca12303543e0508f8e2a1e343bc508d8702153c2a683b0a0f7079c83d45738f3e15ca845c6f30dfa1de23fac13708f603fa06ac8b70fe9033e06a81ab019d422614d82b114a915ce2a481e90ae5402684485b10b5a4022844cf8b0b523e32843c0ef08b10b961af82e4a10b1edc40d5083806a0e32840c2e920611fbe46387eea0ff21dc3e9c8bf0fa541f626f86fa8e2b1c5c38a859ca0f702bc069421383e6084a818c1f3206141e638c874ca0ef056428c44038a9e02dc20150758e3a11242905073902621f643f887ca0e319243bc456f8a9215ba837c54b06ca1c943bc506d815e06560f280ca8327064c0d38194a0d7120c06c8100a0d3169c0fc50678b9a015c1d2506580da1f943dbc8b90f6d418e327867aa0c3014c82fc13100dd41760f687e303f1416e317857b0d5541660f6822b03f1415e42988c70f9541562c385810759414e39784810d55414605c807ea09f198c2f647ad8f5a2294355482d905a22dc40c4145828a05040df504d8b5e00fc2418390a09719b43358778a09311bc06d8100a08f1b7409684c4a08b07240d285630fb2231c43a5043820241063f387c591321f123edc1a510ce22fc3ed503f82321b1c81ec13f0dda40de3e7887f11653a0e327828a8df70d7c08b86c905ce1bc637687fb118e22b2043c08704ca098c73b40879ce209ac7414085810e0044042467f8a9215ca33cc6f10df61de2175c5d504620bac032821481cf19e43b1867e81cb039c07281be9ebf1fd445b88a08fdb40dc3f644038cb2100a144c36905111d4612e8f5e8e9f1d3c3af8750a077153c2014825916e20b23d2c7a5104940e600280010b96081281bc8b7111521363d6884c911b17241d147a78f4e223241ac5ef0af21a9a142c36905091ec63d88834a06b124c094412b916e1fb2094c37f0731048e094812b00550486091812100550dce1b18372a06719ec2da867ca063019c10a43498692076c1b9502f9006231c45d502d80ea01e4015502b84ca098c1268ec6a0533ea41358ea89f6b3ed41358eb0920707cc2c682cb042d1d9e3b3875f02c20caa477c903138e23bc150896a920740a44bf829d120540a614f82b511c13cde3b2875f02d6148273cc45f08e23cda737d0291cde00bc0198e8e9cdf40a473c80391cdd40a60188037007a39c2813c1d506d9) (q (ReplayFast.packedGroup 6 0x45b68568c789e6f441483691cb0f321e740578763051601743cf87650ebe1d840f291c500d210248e1836308423cdc075837106060bc48e88083218a40c400980430b02162c2c682490c7a46bc22c812f22d946be8f18ef70a06110c8d751e38996131c08a81b106560b4c8f191e5239b473456b51e5a38e473a8f1c4cb0945461e3849186a3c31b1c8ea88b310fa21642b3819909653cde882842120da472c05791c306063cda814d02909a632142948c92a0532cac29b8c7e9def40a413282631ded477e09684c89e6f47143b1828b00ba020c00991d10f3a0bc486285810b1618f479b50ff839e43fa54fc529153d3cde12483df1e6e0f328eec7090ac9476e0e7813e9ff33ed413282611ff147668eb8c7d09be2b3a8ebc4d309aa2b5a8eac6c70dd1474e08b91c681db0d440c940eb81da03ac0df51d1808a020a0c5c1110315473e26d8c74a39b136456651cb83ca02bc83691c506e60d1c18182f123960a2c02e90c50b1609240098082a39702bc14086532393004c00d8082a38f1e140e784df21fd471614482850cae0c0417890c4a3870d4c84b51c18462181a8dfc161069a062a8dec36502c206fa819c75f0e3e1c8c819859ca37704240a8410f821e041401551b98f1218b438485290e7545ee123865122f546de32c80b70809464608f9190a30346041c651b58c42091a8d9c247012603428d8ca81081a31a2305c16902d6090c19646098c12160430551af879a0f7a8d6c443098942762a084d5023242742b351ab8fb21f3409c51a980a2081a8c9c6592325469e14281b705dd46963138248a3471c2439d410582ba04140c6519d8a66073c8ce51a1825a131a8cfc127098d467626d919b8ac6428439c5199872a01222b2c77f0ac9465e875828aa32b0e141c1851ea32702dc14551918d960b928c7c403216e43820b4c3c902d2148a8c6c3c5231920e63ee8838a31b1d7c3b18523231706cc81d51898f3e15c28c3c1590a2d46160d98522a307177c03383aea1c302dc87051818bde45fe3d3881aa2cf0d948b3517da142158a8bdc6292075448e38c9122a25f09547524243848e090c314912ea2f302743d9517790ae21e28bac86710ed45ce3c89126a2e3153409381df037d45be3ce9094a2db05ac0df431d82ae0c728b5c15d02be00aa18ec33d0639425e0f29096a2d31b543bc51678e3e0cac34ac6950ef145960ed91638f3a0dca8b0c5ef0f4e1f928afc81322bb21f42b3515b8ed60cb28acc157063b1c2c18e51578c4209128aac79b224d454e3ce867ca2a32294407514f84760c728a6c88710ae12d28a5c62b07bd43fe2b390ff027d043e087818ca29301a48a3c1fb046d45163c8910c8ca70a1414586530491450e2d99141808244fe1c4913d83f21fac411513b884e418a89cc1e30add442e1b6910b027d44de3928524a26b047c25a513380f644c60ef80caa25f05ac291512d8fae230a895c1e70162034a894c2711d81429e02e82128acb429c2b2512783ba15c2892c1630a4514663848518a2470f14291512183ae04240c6511f8162034288ec16b0e4a148a88dc0af0511446683f8184a22f02bc8735115a0e61592889c5b70c0d44460ab8184a21f1c64291510d83ce10a42b8510b8f9e204a884d0890101439e3278288a1c3196414450db8baa4312864c5b90ba6181a858c4290cfd42ae426881ea14f1cec850c8a510ed427e4428874a13b1ecc43a508980b2016c0df47af8f5e1f7a301c5b50c05420e0d28888a0ef193420250718b5e43d2835c8990afd2236384888ca0d314dc2b150538c9e0a1a822c541208920d62d18834a07f1b1c870502786d242c2795c1f32191233e26b903e919b439479547f580621fd2465c785213d23262d49052918f0a8c87348c58a86436a45fc03521551c5e38b9070917b0acc84448b98a92427245bc1f321411e061ad878087230ddc1c848b186ee420a455c03f214d227e3ce867a911b150c83b487f86f22232439c1ed20d121a601f906a87870dec1e145658a8215921cfc379073d0e961bc83a485cf0d7c173420783de081a102c1ef04090efe1bd83be84fb0d8413e41f983da07e2161c1f105850afe0f882be902f0d6c813436d86b60db21c6c37707190e261bb8388887f0df421f43a186f20e821d1c379074510f61be843c8a2b150c28a45198a8614621f7c54707dd1f7640b87dc902b205c40a4809902e2022400c81710011f4640b87d0834b21fc0d247d590fe1f5241bc87f106d202e43f88688f9f21fc3e7400f9016003a3f9c80b0fe51fae40587ea8f7f202c3df47bd90161ef23fcc80b0ff11ebe43987ae90e321cc438484390e6210a427c873109d227644f889c90af22c442b48a5917e22f2433c8bf10cd201645f8804910b231c44247b3918e1eca432c8c710c9214e46388529007231c40147fb918e1fea44cc899114921be44c886e90c72264431486d915621b241fc8ab107d20c6455883090bf22e442f483d917220f2441c8b711051e8e45b87a2908f22dc423475d919e1d72449c8c90eb92226466875c910f232c3ae4885918a1d7230cc8930c3115fe442857e9107220c2bf47e1911215fa3efc8870afd06963ef81a48fbb1f840d247d98fba06923d9c7d90349003e3d9800e8f5f1ebc00747ab8f56003a3d4c7a9001d1e8e3d1800ea20f0f341f983e08637) (ReplayFast.packedGroup 6 0x32a46c04adfa50638947168df10b4a00ec232838f1032211c8a58adf24c6377256fce2d250638942328e3315be2d1230cc3ef106e18625a2c54918e12b7e71681af036a14a42958adf168a2ea616e819095bf1d146f0826d1b192a1e2df92028627141c0de8549035e152c2a78c9519560c4c2a983e5081a38549578a86862715242a58cab0a9a329469d854f1c7a129c26984d51c1e32b456f90ed1b3e36c467d8313044a2ea2657d283035e06d42a58d691ab606346b08507195e4b0c59f4caf9ab635a49418d610a0e15242a5817f1aa24b146558537195e1d146b782711a914b169418d61258711748118d649b8f371c1318d489bc7141c9314ddd85aa37326e3c48f092e116c69d8dc71b0a366c6c98d8d0b4a00ec1c785071032211c93182d51af1371e247849708b634ec654c0390b4e09b416e8ddd1bce378c6f08507071e2064423926305aa371a373c6e7115e221a60ecc1d0a92153465484d5196530762a4854d09be3072824c0570b9a0e8a54ec683153a4122960c50716594afe2a5854f07ca141c59c47ab909a1eaa95ed0d50dd94aee244927ea5731a1435552b78232073c26a877f2202158a95ac6df0a01000e307884b109a20c440f83c100060e42959c0d721a14ac63e480fca55f367c06652ad8e5e32ba955c45308a24aa600a858502514a9e2459282a54b1244811c6f92045367e2a6854f24f134ee6cf8d3aa5471eb440f52a1891a49fa6cfc2631b3d4a7e06d80fc996b15242a58b45195e14ac65a529d8a96153c94dc0970c520f3294cc675153d499601f926520994a5e25784ad07d60fa48414ae78a92153427d4adf8a92152c57384cd15bd2b6e2a4854f15b5029e05280a70f454a5644c86a695bb22bc3764adb95b6134c56e50efa2a21cda577c54d0a964a12575c54d0a96153c1d483ab0b16006c1e64ae1843a47a254ed0ef0d551d363a682d90e8d062e0d781b50a962ba42958527153a2b841ab818a95c715242a58a99035e06d4294852715c604440c64a9995322bbc573853715d52bbe295853115dd49969328822a527032c21752918a9a31b2947c6390ced217e42f881aa51b10ac33e528b8a92153463c516d8dbe15242a684df22d94a2602e8082a50f03a422c527f8a9a152c943527ba4f649fc69d52838d22114293fd28324fd4a1e0748452a50b0e1484352838452344a940c2e1058149fe2d2838d10461fac0fc8d12a4fb34948768d14a4f70104689527980be0eaa39ec77f0e7945563c89102a23314a459f50bf884e4552465c5410a661a9446590d50dd142461a790be953f44645934a9995322a7c54d42c381b21a1407f9091058549de2d2842f0cba0e2493ad17f0bd9413e116904ea43b168c90e527380ae0812427c84f0fed49c621f8009074949be37284e0a4db1c6428e526b8a0649ac3ca8778a4d7140c36884faa4d3172402983a2a4cf0ba410a51a98b9646a291cd2390afd49963e480fea3bf1b748ef47af8ff21ba2100c5b10d0a07e416080d50fc507fe0f781ff04021eba931c0e30d161102930d2291111497e410925d8b6601041c647f9902a22d23f0c2c30ff21f8290fc6850582487c3fb525b8d5243bc08052598d021aa292bc08d0a0e0f0292ac5c900a617b4036840f0745494e2e492518cce17b2927c08d077d49362e485eca47f017491f524b85420ad455a524996fe0a745ac5247a27a0e32922c7eb03f1490e01a838f210a01b2920c7ad105148fe021814900fd48f608c91d5247740dc09e523991321aa2919c041246607e291bc05300dd48d634880e9091e42f2919c7e50f4e482a918c859111148be0198872a45b2284464515da2ba1ffa913c5a3244d45862d3916110e548ae2d881f8a453151c05481a4a427036490952278d0a487256bc1370dca2b5a912c5df00ce085a911c5c9073d488625b83af80be0eba90fc821071d4876372847b0d51486e410838ca06b011c81a521986ca0da48ab52178856034290ac17b0201484e07f904110e548462e480530749483e01e920d81fe41040fc520b8b9242ca860c4b72181482634580e3087d481e44c87e6a40b125c901c0470251480634286a8a1f743ec25a51ff8b720e628fec36706d201741085077884a41da8dfc4d7237d47ee1ae870b110947e63fd880ca3ef47dc8fc8c65081e29f28fcc411081629d28fbca7f18ce103464451f583ea07cc14346998f2a17fc33b46958d321a528f9c70b0e7547c63cd81e7085a15c28f7c1e7085a1e6c33f51ed835640ea8f5c1d9032147a6028803500de42141c551e782d61c94290519b8efe466a056c0ab015a00aa8f2c7972205478e3c885708637055c385831aa31307a48c451d18f2e15ba8e5c6cb023e0b9a1a4c28b0ca61d8c1a45159868a08ec8ac51c58a6e06128dfc1190d8e12ca402c805112520064008880a233102c5984ff98392056429591190ac51bee18086fa9fef045c36482e69e6f09ac1328eac99933ec41318efa8df73cdc83691cb0f321e74057876305161e7c3af87610ef607948e291c306e21bea60ec4d709ba329a37dc2f1218a162c2c090310606182402e81fb0106004c02182490c7a46fc8e88cc915a6322c5cc8c89183a179c37d4cc98996131c0d8832b05a63fe466486e5191a2cbc7fb8c8899932edc1538cc89fef0d143168ff6a3a3140477b91af95a6))) (q (q (ReplayFast.packedGroup 6 0x22c71440bb8a9215342a58c85191631f463a91d70a560424599408b89262a1a004c43502fe34ec25492bb0aae0ddc2d2803b0012022c7128e3708ca1a0c1c788190176220c0f68d8c817715342a785cb0b9236bc8768e0c811700ec69d85a506ee4aec2a6853f0a9e02340708cdb1ca202ec23e88bf01162064411881b0f4a04ac41287bd0f7e1e9c1e083bf017a143411680dd1c2643b46d985cb00a246a410291e90bde17b43648643022e1b8c28740dd8b92014c1f480dd0749038601d846524ae20b41c740bb9a76169495d85490a9a394467e847d0292367c1c78e1310361e9c2808e190dbe36cc111920a801310d40bf84a90aae00ec69d85a5257615dc0048e251ca20234309861508fa0e3c40f88990176038467e419b8f9604fa070d2bb1ca215ec3d540bba57602fc05d40dd8bde01bc37086e3246246fa05dc47d011600ec2d2838f10461efc05e881b0f4e336c29f809b02e6364c11587b124861b84371804f2105022e2d2804d0176490c1158d92801315ec21a817f0952155c01d8d3b0b4a14fc232838f1032208c42387bf0e5a336471b8adb19f2022c220800b00120374070819b0c8a0fc405e83ef0176490c1158d8c87df20e41f740bd807605dc05e809a87e310241ec419b8a96153c631408b99b200ec2d28465071e206c3d3881902561e942bb854d0a7e153c387850b011649a470690ed1b5e014411291a9040a47a42f792430bda1b2432181170dc602ec05e908281171c3c66c803b0b4a11941c78819104615f41bb84cb0a7e066c945843b07e2029c045861887e315342a7843b1752003c706805121da36ba0cdc6450a161c3c01d85a508ca0e3c40f889910461efc40c88470f4a15ec29486a70dc21b8c442888910ea20dc0cd83f10ab612bc654419b8336029444785668ab720dc0d2855b07dd2b6e0bf872d1c6e10d425485571a7615ec56d46198c8a0f7c1ec862b081218623e8c7d10eb932a62bd857724e12ea621d839d0f45223e01d852b111d2b6e01d85a508ca0e3c40f88990f55223e206809a8e5b10d40bf84a90aae00ec69d85a508ca0e3c40c88471bc61cb41688dd88e5b15ec0bf84350952155c232803b1a7616941c7881f11321cb435447b18b4a08ac2f7472d82961cb23d5c6a902921cb62a4854d2569155e2a4854d1be2155c36f8ade801b141c1bd925710661ec442687df001a1102395c54d0a9e172c2e486ad9b5643b46f645579c124aec6fb84670d0634ec2d18cd5099614fc6c281ed0aae15dc35488a30f4e08a42f7455788ce141c34185a306f6495c41987b1113221343ef86a7087a11042e285c70b921cac396811d229915561bd8de301c61eaa254c43502fe34ec3b287710e021ab46f88e091bf61b942aa84a91b56155c6fd85490a9a152c65d8cc509aa051c57445578b9607bc37284730b460dec2838df724fe32bc56d8681247112a67048dfb0dca33542a6854f21da12a46f6450f8a1e143484144a98a92153429f854b0a9e12a22aacd3b1c1237ec372847319aa1dc43b287010a92153429f854b0a9e33c4017888f1b5643b46f684a998d2322c6428c7d07d60fa42ab85550a1e143425584a92105223e6fd8e090dca168c2e5822500a217bc448888f0f7622640378c1d17521262356c77102fe1d9438084351a76169401d8d51071e206441187a50fd632a435686e51bba365c10f88729bbb34ec6ea8db51c523864680926907ca38f41168ca380a617242d285490a9e49dc05c92428d5b328c3564dd58a9a153c6da90ed1c2932a669d8ca90b96172459e4ca99a76397401d85a51aa20e3c40c88251c6e32a441187bd0f4a0ddc3b887650e0215342a586ad1baa32bc2c68ddd070a421c6ec81f1110637846dd8da722da3864685822b246d386602181471bcf08bc9444de18a92152c833904909a60ed46404ddd8a9a153c1d48e1e9bab39742a4854d0a9612647288dc78a0e32ac2698ca49aa311f42388e5c994700ec2d285490a9615e42e585c9167a328c23e8499071e32b4659881f0a524a52651c03b24fe116c87a4b3d8a9a153c6dd90ed1c3d1ab601d85a506ee15342a586ad1c6e3974238838f103220946548d51070a421c93f8dd903e2220c6428adb8a9215342a783b51946327429584d5167a042456d4d518a9612647288507195932be2a6854b250d32a62a6854b0af61a0492b92871ca11ab601d85a50a92152c23e838f103e22646548499195a32cc29486ac995311f42d28ba98a9a152c074925908b12b7e0a58500950f052c57344378b7a04a221ac2631b350eae2a6854f0b9617246db90ed1c3105fe69d8dc7250632bc5438adf06f602340bf8e491bfe169401d83df175232a422f8e551aa234141c68819103620943d38dd5078210d421b88830f4617241d58e189bab16ec2bb860d1b3608ac2f6826d0cba18f43a28de69953371c69d8caf150e2b7c0bf8dff007616949418e49011a0e3c40c88471952498c6ea4ca997524a0c724837b19524a426eac2d51ba932a621d87a30756386425380531caa354468243ab809615342a783aa975307b46cd417f82fe2ea42328ca89aa315242a6814909f532a61318d8497534a0c59f417f95be4a0c0bf8507167d2d16310863c967f098c6c9417f8a9606bc0da817f17522cfa0bfc5490a9632ac1ef928302de05fc29b8cb50e8a) (ReplayFast.packedGroup 6 0x116c243850f242604dc6ea469b8a9a152c1c2908701761a6c395845b0906114c22892a90d591cae2e287b1045648bc3f38899244e375401986850b4e15242a686a924261b7c09885008d5b15342a786ac8d37178c1734619890e4a0a2e3c68b058210fc8e586cb21f512a606d80d909521f4434d80ba8757116c23d8463075517166cf8d8904c61862254c54d0a96035c06d84590fa10b9e004861881c3120c1c740bb8a9a153c416408b8b92172c2e185e301763754173872b0f5636b408e87b101c2022c287411d829e01146f340e18b92172c2548b3d01763754173872b0bca171c2e285750af2153429f854b0062047482c87e30fd21f9c42387c711321b8c07087d08dc7036c237843f01fe110435486ab02321b8c384914c89530b9c39585c90b9602ec9528dd485cf17242e584a905ce116c241846d07572cf494187d085cf12a42e485cb017637542e385750af215342a783ab167a1be43e190ed1b3e1ec417382d31b511f0e254803f0aea17242e580bb1baa0eac59e86f9071e206406a85c70af2170c6d687c30c2a1ec417382d31b950b9e01f838f1032211c06a8dd50a92153406c90d1058204c409982e709fa1ffc24388590fa212d421f47c385c20ba46e580d905810eae254803f075604722f2c54d0a9e335c8768cd2875715d42bc83aa895317242e580bb1baa15d42bc85e30a1e047495d855d00821f4459e846b075743d41c785e52279062e90381f8817702ec2e485cb09522cf437284cb0ee2178c3b28701106e0eac287811d03160c1c0858147175a08ac3d843ab817617242e584a9167a1b9426587710bc61d9438085c301e61f0c0c5c54b15d2152457683ab03162b8a3e1c1b9035e054418382f51b3e43146d640bb8b92172c2e180bb026e1f0c3d88d9f1b5a08bc02e92668177172c2e487710996178c3b284a90e0220dc60e8b3d0dca143c05d83aa8f8717242e584a9167a1b9441b85750af21aa445080d50b8604dc3d88d9f1b5a372c30a80d9250112a641b85c90b9615d42bc85c30a9a152c42d87d1070a421c247928309161a44254872b08b200fc06b801d071e43448468819026e36b467a8dcb01aa223a3dbc7b70f8529ee01e80fe90b720dc2e485cb0aea15e42e182db05a60b6408e84a9007a036c42d80ff0f821f1406a87e703f208ac3d88d9f1b5a372c447d2810c29216e09b87b11b3e377c136861890730b6c24d48378b92172c41c8837167920e623983aa906f116c2e485cb25061f4422e83aa905b372c8768da88fa315342a78db321da384a3d8c54d0a9e33d48768ce88f5715342a783a88e5b08ac91746198a9a153c93e4615845e4312309c12b0f6915f610f822b19d104762a6854f0239157637c855c8af70b6c287455d82961572189c5070625157624a90c68ab70104923448f891e49fa2abd27b1a41143e0048d0e8a1b169c11492508a17346c94e8d28896338cc2838e4e8877038c34587e08013002494e826304a235da1f5c25f1aed0efe8bf90b2876b09c412b8dc2840f0f94824417f8b960144112820482ef1884124411d8b96172408dcd7321da362206fc5490a9a02f60a78500801334ec2a681af036a14fc2a7817f001235a46ad8ccf031a35c41bd808d0b460efc6aa803b08fa0e3c40c8823103604ac41287bd0f7e1e9c21d84cb09520ed41e0857d0c26185406f8d5721da367c6a58ce300a202f411287a3216601bc103811b0dc21b8c3e8813c81bf35c46b48d5508fa168c01d838f1032209404681af036a063426583b507821854309857d0af60ef41bd854d0a960fac08e8c7708fa168c01d838f10320e7406f87a2823b35c46b48d5508fa152c21884a118dd037e08e847d0b4600ec1c7881f10de2264667854d0a7e152c6b08385210e353406f81770d8e1aa20bbc4b310b6215c3ee888702ee157429e43b5895211f42d1803b071e207c44c88190f4a0dec667854d0a7e152c283850d1ac20e148438d4d03e21a1490086e10dc6220c30983b51112216428584b1096601541d1450b8a9215342a78c990a562cda254c54d0a9e172c2e48d4b21da355a21dcd711ad2355423e8d3b0eca15243b8854b1aca1c0425186e5087632b21dfcd711a761d942a48771077e359438086e507df10d41f7443b996614ac5a14435966614ac64543ef8a9632121dfc5a302123584283868308ce0efc21a8d570b920fba21ac54d0a9e0ea42e183ef801a0f543078d6e877f06f40d7854b1aba0c4c6ab8d9f07de338a189c54b0a9e0f9463141098a9a152c070c4852555037600a8128801305fc21a800901ba038404592a10eca1dc42a58701021202ec189850708ba32b2189c76d0eca15242a58e5108e632b465985290aa632dc71c83d50e8d02ee22d80ba8213152c72285071909038621a817f001203749508d3b01c2042418985a30dca3914341850708b634ec0de81af0a96153c63183bf1baa38542e58d9f001a34043078e5b07aa38f41f7c0cd018229ea1dfc5c907ca003471e860f07aa396a189c5490a9639747288507190215342a584d318ed04262a4854d0a96042472e8e5108ba371a084cd3b0eda1d942a586e51c8a119c283831307aa1d1c9568e5a81c31b7c08440dd9a7638dc07080dd0dca38a4084c14b0926431a070c7650a9215343b887010926052c27d40dd9c6e4a8471284670176)) (q (ReplayFast.packedGroup 6 0x3762a4854b19022cb429b8c86801b02ec0d781b50bc604cc18992a7001a34cc722800901e606342f180091caa05ec2a580dd079e4b0471440dd8bc638f495f85931c51003618992a70772392418985bf240a178c05d84a70a1e036c2f1850f01ba022c05d813306260ee40068d3708c601740228d9b0aba00dc13880ff1cc61f041e983d50f4a38b471f83e5073d118e0dc854d035e05446828137159d0ee605d83130bc6118c22e84a70a9215340d781b509562cac0c680f3092e00241dc8ca70a0e154c69483cf1a5512ae25385490a9a152c63b852b18f1118e18992a708c50ee62a6854b094e117465243138bc615ec1698313077203742d290d101ae0e74228c0db01b237421cec54d0a961a4422c4313801a0e7402e83b901ba04cc05d85a5007e0e3c40d87a70a9a152c189869108b20054254813122da020c10c920a86270ee406e81330b4a00fc1c788230fd611441898d968953365c1318d3288a30ee406e80bb0b4a00fc1c7881b0f4e12a426b84a708a2482a254c0dd0a92153463c84a90a9a137c35e8c7c895315242a68514873b0ee406e81330b4a00fc1c7881b0f4e208c3f587bd0f92206407985490a9a0e7425584fd0952126c28acc6d09aa31c227ec4fd1a0241646cb44fd8a961a442a6845901ae04dc080817d05b233b2255c39d0266395409b8d0489531e9401f80dd0b4a04cc05d8d01045a328c92a8e3c873b03cc09981af0372054405d83b901ba169401f838f10461ef43e488190a9215342a5854f159e2b345688acb15a6243c25484fd073a036c72286bd23ad0e761ce837901fa029c3d181c902b20edc2558d01045a48da255c53f0956129c66d87db0a2913f62a5854d0d224acc22c44a981e615342a5852b093603f434880d708b10ee609981b90a9215340d7854b1bf60ee407980dd095233c40a88137159e2b345688ad323ae1ae456c85291bfd12a61dc854d0a9613f46fb869108b2361406b801501ba169c01e84a9001a01742aec131045e020a27ec3b901b6361401e85a7017604cc6fd84a701ba153463686bd18fa45b4254c229241904ce2f1857b254a04cc6c285a70c3237dc25480dd01b6348427e8513807a410c0fc44fd82f637fa254c133254a08a46c2413385b204ca0bccd1302f6366a099c4a90bc6157428780db01ba04cc01f85a5071e208c3e482291a2605e46c04133826601042d285e30aba143c06e913e826704cc689417982f20402099c0bb011616942f18009006e03741c7881b0f4e17bc2f687830dbe208c3de8819108e1e9425480db09961a7c29f8cd101be339c0299269246e0e949218641026604d425691d5014622b445a87dd110a144c343844089531864231cb3f1a5d11461148d928773178c2bd4313845207e2173c7851ff100362f184fd1b6e03740068dab08c616941c788230f9212a490a8d14801b0b9c6d980dd077236d40458451092236ec6db85a30d060c4c68a83cf07aa36bc6dc860f00190c4e1738db31b6e03cc05d81af036a178c6d883131b5e34540c6817b0b271dcc3b285490a9e0f4c94c8b2e88a30ee46da85490a9a2b9c18584f885cf03741dc8db5021236ac2d28463021236ac2a6854b070a421c6d484a90a9211442438dbb0d0a0b9c8684451821236ac2a6854909f24a0c22886df1b761a0487a43b98bc60ee427ec0091a2912a62a6854b01b603646d992851b51118e0208d728773132c06e80f30eca15242a681af036a1dc42a585e31b6e34540c6817b16522cac5978b2d09a614a421a8b350d721c021d5c0d90d0a3d7c91340dd88b60ee494183ab007a169c06e80bb0a92153425485931bee33c4231822b20b213f46fd459388b64a0c01e85a70a92153423c846d1c8a33f4115905909fb1be43f484fd0f764182254c45b07724a0c2c9847908da12a4722459388b60ee494180dd1bee118c6fd84a98a92153437c814f09f90ee61d5803d01ba116c05d808b0a9a152c2a784a91b5638242378df7070a421c22984511b92035c011858d0d02164c1e68df1077233c430a82e104520802254c3ab007a169c06e845b01e602ec2a4854d0a96120c23c90cf1b7639741c2908708a611446ec80d7003a163434084a905820b8410a821924661b7c27c43b98b4e07b41bc805320b21f8c3d287a311060ee493444a9a4361fda1d5c0dd075636142418da687570eac22d92831b250eae06e846d1b09037606e845b0b0a11442df84a881bb037422d83ab204612a62548e6708de3922254c48108d2394206ec45b0a9a152c06e84528757116c1d592830952399c23d8e548953120423a8e5c87570eac23a84691c890eae72484631ca902ee05d811a85cf04c495a90f4823715342a7811a817717143d885e30b4e08ac34d87d101762cf41d582e70d0600cc254846f03f248343f38131026e22646ea86a90dbe431a1d5c5c50f6200cc2d3905908b61a6c3e880bb167a1a0c1be85c50f6200cc11585a70bca022c29f85e30fc61fa43f387e5108e1f1c41088990f4e22fc2f685ef0d5a197c37286e11baa124c371850e8177178c2bd80bb08b60eac8118dd4817712a434d87d10b8a1ec4019822b0b4e1cac26582d30176484c0fc81330fc6035442385c68e5717143d8822b095200cc2d38dd5026e483234dc5c50f6200cc115854d0a96178c1c2908701761a6c59e9283091e) (ReplayFast.packedGroup 6 0x29043c18eb905c60c74402c70b10093e460ab870b1ebd3abe7468351118d3a36130826504c63b826f3c4f50ac1377615382ad146d336e740806719b5356e61c82ab191d33463c385ee8fdb293c1568bba80cb019410a45fda0ee3aba03ac7ed0bfa01d411a8d5a8fdb17f403a823521091eae82680d91ffe03fa03ad039060201d2063c5830b0244146f380d080eb17f481c822f1bba2eb43f680750432167c06390c68bdf073488540c790f6334c2fe8bad207208bc6ee8e8d19a23e4402b8219052a1eac095888b05561fb406380c90b9601ec034859f0eea1dcc72481bf022a102456285ef238e10a461a4e8d8bfa40e41178ddd175a1fb403a82190b3e3a34863c5cb186e21ec2f682910cb2222c3e8812b1f22413e02b87aaa07f416481f4f8ba09e3e2a84ec04500fd40e684e9038a167016c264504f84d63a7a7c8cea104d63e4281cc5fd1ad2231a6eecf5104d63a5a6b4c303010931ee82782ad052a0a9c51f48c79ad2231c44ec2ab055a29122fec5830b021fb42fe865b0162108444e4b83860221ea44ec0d303ca21ee859866985560a545eb45fd99a61fb45c180cf213a08c42fe83010812392405783310eea19a461b887b0852322243dcc8f1bba40e42698ad522e231ea334ce490b6e178c1558c3908520aac0578775186a19a426f84d3158a45c461846698f060aac204876b0ec618fc7d38c35163a07242b3887b113a19a4316874718753fe67fc82ab052a0a9c5ab509da13a430685d8b9b051e2faa85dc295054e2d6284ec6fb210b4214843c2ab19ab0a9c5bf4b838fda334c5c18cd5046e160c2c080cf07ea427485d865b0162421c77b50bba13a160411b80cf07ea3354057828104a6421e3b7872b226606a40f38ad5098e421c644509d8996033c2048cd5066210a46448ddd213942ce5f58291186d421e26a8c7a99ab3a342c1858119aa421c11b50b182d60cba5c1cb830fda334c85890849ff33fe45c5829116c13a0603382129cf739ec1118e80a10b2e6c1518c3680e342140384b838fda334c5c190b186de1caa5c1ce8d05b2170421482ab054e3e9c5c48af707262eb45c186630a6a3eb27d4cc8f09be3222129cfa904a63d723f6c7ed211a29fc154909d860230da846d0430fdb0aac15682a70fd9421e1408bad0cc63abe7b182511d5d41f61568a468fdb29b41808a4682ff172c0bf87ed0bd941de13582531d31399e3c381cd1ccd41ce1298f5a8ff30db43fc86eca0c301446a85059855a0aac53650558d92232a724c1b31c920a12827d04f149a0a3c52e504f85260a945b0504397360a9453f503f94fe0aa461b503989be323a819cae92399408e352870916853fe6151828f17bd35a66b488c71499184e01886129f9f108c6ff4fa783b21caa7afc6c9022e420a7a6cfa704463d327a5c2eb037d3cde02e805b05dd3cae3c281cf09be159a746cf2b0cca3a32795cfb10cce3e726eec1d51bb90fd61fa806707593a363318f9a9a2b004c68a4e679fee47e41b64e63885237fe0f385830b0241ec6ff489b8f06226a72ac1e72161392619080950ca538ce0e68e329c7f44042b34e3389be3772395c72b1c5b06dc0654dff81a6379e058865a9bc343a483988169bbb1e2c8af88169bb342ec0364dd580a635426e3c713213d371695e85668e57160c2c087751a1e032c39580af0cb5370e36486ec95bb1b2456e4d51806a35426dbc16b0a4936a602f90b89ad30aa41528b8a9ab70c143044d5180da42144584d4ba1aa159a694c1610655226e36486690dda22bc44d4d21815e0a1268dc87b113a19a268ac01b00fd343e0d381b30195184e028817f0c2601b2682c05f075933e62e58ced8bda222c448812b104240e41c64cdb8cb21f4266cc03b19af49d41c64cd58842196a669ccd304d2099c7574cd39d3a09ac7c04cd187ea4152662c5830b023312667cb8f068a2bda664c1d90195331614082130036091a65fc2231e9510ee1be843a8aab07c42aa4cbb8b4a460265bc4f323a132ce26b923c995b134c8f04ca98ed640ca653c1cf2139118e2938462994b00ec1c648cb8efa232a2d0c5a1209d328e29491dc983b00f49094bad9e6e33225d4c1c923892d0e3bf919c8c171c943054b3f89a640fa59ed1fd1e552a1e1498a868d5b07243564b378b4a43f2599c03b071d2bb61b0922895d3137c8e74ae78f0a41f218dc33d0635122624490c09173079445c48178f16205a2e3c41d0b8d2b8e058907695b70c041ac4acf834e06cc0684a9d84c209347e74a87851e2372237c5a511610b0623782c0923316bc1c749178dba4682487c5cf0ba21de2465c4d911950b9636482e4917f110c447c1630a41216e0ee856c906f075c8dd482d8ede1dac34e90d68fff06c40d4818c8c47188c1e647db846a02123e8c5d707591f0e3e180c5018639d23e1ce8d017e3bb23d8c0d90a251eae2e582048f1b0b44167818e8e57153c05881be8e2b073409e46e383e60e042ef87148d5b14ac2b1469b922e24642ce431389a60c4a343c86d109518662a08545197d1796328859c8b8f0f142e2d18d0ae2069c0d585230b271dac81d456183d21e7c2b7455d8f1a1c0228ac1e7085a034227ec421016212ae0f280d088c7133446291750ac10ee60e48182873f06f40d7921686271e148ea42c1807a2a72099ce37253a371207fc6850581)))) (q (q (ReplayFast.packedGroup 6 0x2dcc0528fa900ea193c5bc85fb1dd62e3e21580e696f32de4148828f171d2de65f182a316c92dce7d491c3014a2dcc1478301173d2dce03a864f1f5202945b942539fc2094a5b9d1c317dd02967d4807523e202925b4c70902b21ce4896818296cf0464363926095ff2f843528bd8955304642f740a59f8601d481c80a492f72aa41478abc814b01d4052864f156e0a3c55342bd857a0a3c87642bd97ba0a8c5af40a5814a0aee7e18075207201d411ec64f219d07fe1a08780814b3f0c03a8e851f5201d48b78fc30c9a18fc5b380a5051e40e409cc36117422edc2a3877d1d720bc41a38aff16d23e445bc40a5a2de1934327859f0c7e301c5f8897b0efa151c75c82f106020d1c5878bc716be2f4c0e1815706be045c364870b23f6221c444875d0f961ff40d288091fee0b94052831d04420af415d823d027203dc0ff4b679f862f0c1478fa900ea40e48b7864d06c21dfc5c88b9d1d720bc41a380a909be2be45b3907716e52f0e7d4807522de3f0c327863f0c6e039c2fd81cf0efe15045ac8bed09be0bc41a38bc317a20d7c86350f1a1e20a8c1478ab4a1e32a841488aa4a1db0a445c44b8d971a0a8c1478be0971b2d8c1488b8ca19f433c15190d5851e2f5a867cb5905222dfa7f0c24d04ca3f8281cc5fb20713a162fc90388fc308a410d8e848e0f1c1c10187e09f3712142644cbf997e3e6a7e1cfa9085601d27cdcf9b04363f0a863c6c9217b1c2c30988869f2302a40e18f90a16b055c7af4cbf845232fa83bc5372057055c08b90449e9f08b411082271e9d17f681585fc9f5301d43278fa920ee29b41488a56a0ff073c46586a50eae2d0a83eca2f052228c283bcfa900ea193c154829317ad41ae91d86e8a0c30c7c122505d8d9247ea7d4c3011f51416626f90578f0a159a81cc63701cd3f9e7f38a55a0720a8c1478a54a0733f9c51f829114893f9e15292489f5301d43278fa91f9d3f6621391889f9f295c1478a469f5301d432782931f4f0a945ac4efb884e07a48f14eeb8c6e01d275cc35122c91cf60e1877d0a6e137c8be873c9d5f2afc1478aaa9d1b0a9c14a8aa09d13047c2594613822e1f34457813f045a370a0e0c6131c7d031e83f856280eb01d418080c70382410a743c2511d3d07060e080c71cef0a9c83e40c7818e01d2610c1170f06474c8ed86670f9e22cc6e141c1860201d20c4c2ad150101d684281c1031201d481f807b15a901d61848e77055206243b180751f52443453f40759cee062403a82a914fd01d63b1910d00ea07040c48e7718423a1a665c26104ce3aa2610c0af00d216ec1798c8f1842307c08b91d319a2102419f90b5166130863b587631842045c668833106821d2c6654e879cee0a440c48bea9cef062461b4e63a0ae04fa66ac537068637820c4c2ab19aa40fc0c4903f0556398c3348c349cc70aac61a81c1061201ec1558ac50f120aac0349077219e43fa72ac11721fd0b1616290909bff045c1724d3d83920ce488841658a4614740b290bc83830704842478b8f16445440b42838f0a346a0e0c309207e21ec03a81c11a7a398c1414ddd8d8e12d2141c5b5046e0a0c10481fb1f4e44cc56a8c8f183e32245988ff7067e1fec40688169a7b30dc0e0c1c120b1346e0e78c5a83830c2443d80750b6a08dc141913300ea16d443d82370412196414182ab1a3634f40e082ab187107062da823703f610a40e0472ba0d61aaa0e0c4090e560704562878318b630d269ec87b00ea16d411b82090556304268dc1fb1bfe43dc06981c1187230d46168c11158a1e0c2058c5b9fee137c8ae489b95aa0b8e1558ac480eb0b8c18082e300ea226c1838ad491370aac1838ac487eb01041c740759d12226c32c827507ea01d4131824d04ca0b8c10c859f0b02316c11a822f1a0a3ae47578efa98b7196405c82190b3e316c11b81fb04160a0474387d11fce00cc7ec80531bb2493262dc0b90432167c2dc82311d7239dc8308ee691372e0c17143f585c60c24171830107e90396072812e87eb346c155829500ea098c132826105c60864744859f0b02226c1fa823710f619646828eb91dc23bac16b8ddd1a7a04ac01e905c87eb0aac14a8075049a099474480b905c608642cf858103f608bc7e78e8d05023a1c1fa80332071226e44d84cb0ec6395461a489b846a431c2f1863f05e6398c62d889b182d431e2048dff1869346e171830900ea0b8c68d8301039e1e24155866920ee159c43d88790f9a431c11b806923b6433e08b82f31821431e140902a9a3701d413282e30bc60c040e782ab0c7e19a468d907789be30e281ccfd9207207e27e7c5830b02196c7e78bdc8cd30aac20586690cb230b268dc7891a36159a827c5030886140281cc05320c93ffe09f90370dd13abe775904f0256222c9264e8985c60c0481f4e879d120a047434e8d846e0a047ed86671fcd37762e692728de31bc48e542e385c64214063c1e5018e10842c185810df6196a662c1c706861e020cbc1e7085203420c4c7632219061e0c3819703110b8e03a82e3043609948158263198a3ae269ece930cc63a525d1c19f03051fb61a890f085c73a347578c7b0cb2231c31f830505e20d1c1a982cf05c62e8c5808bbd17762dac5bd824d0a8e1df418e835f0d922012171c63f1bba0994126902b04c60ab43f68d3f1a7a33147678a511486) (q (ReplayFast.packedGroup 6 0x1c3683e829305522ad2351c34522b240bc8f945fb82ba0aec35185fa8d5b3ae458942e589ba0b922fdc3010bf51a8e0ae81811fb22a7a309cfa714ad060609c91c30c260a4c14788050d4604e4309815d06aa0a4c1478181060228da0c0c2f109be1e140e785410c9a1ca4149828f00ea18fc0c090390602292446d88df1482290c11d81570407045c10146a3827205748e18a9e8d1315046e386ac84071b241b080a915da1fc4459888904fa370c374870d0e22080c2d1872a8273184c147863f0d121a8c32688e522de0c0409c8bb891cb0a4c14788058602292a351c6890c260a3c171830117691a263098293051e0d84171815d00ea1d8c31f8541039e1e1426f86890fda1a8c81c880522de0bc418082cf15e62c14491892515ea1b2482a90d70e16221c57d8bc3023e2bf2402c7630fda28ea351c7ed06022c02344c4df0f0a073c309828f06c20b8c0ae80750ec618fc34481e506e60bc418082d9059e0cc41a381810d461934402896112be2e9c5b78baf21ae20b40548117089226145d948058f0a0a3c29b856310ea21dc40188a522b20b9c5ba894b129a2ddc86b844910591a8e3c2854106c22ef45b58b7b0d9220148ac4689953e01d481c864d05260a3c31f82f10d120c04528468989be1e140e7854106c214dc2b1887910ea1ff4457880322b223944748a6314d61b246ff80a9110a1ba434486a302a9261e0b59074930b14ac0ac904492c71dd43b98247015606fc06581150ea701a409f42e78a6e1e14173826b2345184e0ae861306aa470c1808753147231ec0c08fe114b20a945ae4947870a0e0c28e89768c270b8c0ae80750c7e298430989471d7240e41788301160e2c545878af116120d7c364877d0a82073c26f90bc928f1d8c0f2837306a22c42309c76314c207941b982e302ba01d431f8ad50c9a0bc481c830105b20b3c309897912fa30245f88bc717a6435c416877d0a8e0d7c36481890e1610c45f988871786215c8df8bfa8c27070c3c284df0302251c5e68987130a2fdc5b290d7105a184c22488790d5a300a4a3c4df0f0a070c31f85370ac621e443a885710ca2d4c5ad8b55128e184c4b14b5b8f0a15044b3905d12c92d5686b882d178610c422491bf230e2fe25a9cb5d0c262f1256ac1c3180a302c3c284df0a6e158c178830110f22f243098b6094c30b8c0ae876314c22b5475c83010ea52b563f68b1094c30bc403a863f03862a7c326903914c2296c6048bf1178e2f4c3be870b0a8e028c1af90b494c30c0453040c78a6e031c5d44a6189be1e140e18ad5147e298487a8a5295ab0a945b28b5b16a62d5429b80a306be40aa54fc30118f528e652d82a516bd1d4e51c82a515e106063c281808e93189412242e38cba05747d4887a8303137c0e785351a5203e48698b7304ce21dc0cf87d3030105763b1815d221a1d220aec2e302ba193c6444669a4761bb2171c2ab18b605743b18749221a30d20c4c77d0311070613282631d2906260e184dd01f21a94880415d82ba193c56a818902ba0b8a0c4c6fb0c9e057456a815d055a28ca0aec64f02ba323c0ae82ab18721bec0c4815d8e9219a462d90430ea6086473b81c10c9e2d8c26f8659183e30dc4f38117019e01a46688341067e32440ae8a9e8383193c13a80b90381410e3a98219081219a43a480b90c9e09d473b81c18382307a73bc2f30ea7316c32790848cd3316c33482ab054e1d2405c82751cee1d4c6084e7798b60bcc8434c5b8df61d26327903f0602193c82183011ced07060e7905910f222bc26f8785022e316c0e091d28d671acc3a44c15869a30523a9c1cf20b221e445784df0f121d4a0aec35702b934a65b9819f21b930561648d28981f1dac3b78c13182a303c22482c90d39437607c90dca22b07d40f981f7234d3efe7cb821b1f7d44462e786049747007c1d64707869e0ca6324876b05920ca2172c0f9039a0d0c29c87811022204c3e687d517450556364811706c21df40e187fb0f6622147fb82e502aa1c1a885c7d10991440608b86c920d5057e35f874a82bb47ac0af815d205a343a87dc1d9085618e487d83e1159e125c0c650ff885618e407383e123fe033a7f0c6bf21f50ca67f0832902ce091a87ec6b121f71dac3b18fc6a1ef10ac08250f58a6e184c43c8562820b033c0688acf020a063402180aca1db06dc06850c78856033a83bc445098940e63b183471fc2069c1b94fe18c921dac195832d03ee0b24123802521ad3f1e31c87468cb7165432d4fc388420342465c1cf11953ea618090ba9f23186c31e4f4d8ed61d8c3a54eeb8386158c43c88770f9a1f4c5d1cba302793a1643388929a37173c30045e58caa17925f1c503208d2f86164832a97a31df435286e8823f22bc08f869f23a92f0e3b5876f088a1ad434e4bb7870a0e042604753822e308468d81c18382370a08fc6cb023e1dac3b788570ffa1d4a165c2cb06552dce26d81cf01f244048694b6383ea07cc69046ef8dde3d3257fc123098d1bbe11486ee8ea712cc8c8843105721a72377c21b1f8d1bae37787530dd5293e57f8be285772d8c1488a4e80eb01d415d4b63949e0a4c5364a5f8c6e2e3a527cbd70552295a03ac30300e917ee2fd82a5051e297a2fdcb630526293a052c4090abd01d67d48075014a18d45b985fb171d2e86049824696e701d45b9823c814b) (ReplayFast.packedGroup 6 0x1d261508bdc8e572b2451a829d157d1c4652d829f14e10556098903302aa137463847078cce2b9a359c18918750f6e21583da8d5b02c47e1442383ce02c421180d08d4708bc1774689808200f4793465b944e272414f89808c971e1c1b6462581621002311c7870ff1184e0ea81c9039e2a522fdc52b0a6a31ba2ebc91705cd14162eb83a8865306a471642e7a3b246ba171cbb715fd0b2656381c316490af62d28d5084fb27ac4f184d313b509e62698c308487163c32d415d8eea1dac3b9876302b908f603183ac833f0c0c7f341878c260a4c7e741398c4a091a08fc139030e047c1819084830f04e408f8303047906065cc828f17d10576861821682730c1c08fc15d0272047c0c08e8d1d5d047e2fd91f102ba04e40c0897b033e17ec08f878521e245bc75c834723860bc40c38ac315262ae455881c920a9047e2fd813902ba06040cf90f122de0d1c8e182f1059e43c475c80750f0a061c484890b21ae2f0c08f84d31575067e560828f1559047e2a080750c7e1e140c3890912162b0c55d8ab31562435c363835d0e16047c4434187851e2a4455186a3155d0606180813902ba05a655b8291158904e62fd815d0ec60b8c0c3828f027205a47fc8bbb221a06020b4c1390602057443d413982d204e40c382911d7230e20b4c1390c9a061c2fd815d02d20a3c5c68b03174a45bc8e1834703860bc45df8b7d16da45640ab811715da201a0b4c139030e0a441808c3882ab2ba4645413982723f840aa8139030e0a440b4819f0a0608e631c8ef682d305a409c4203953a3ddc1278f5a82d345142fd415582723bec0c041398bf610ac09c413b888a140209cc5fb030e0a4409c813b02aa2c7408881d9159e06320aac5fb1172060209dc5fb0d66061c1488c3b0272061c148828f0bf6057403a813b03ce192421691b323de0d843b1912709961df4326876b0c7e2c8458f8af7125e24c4352854721ae0bcc58b86c90dd222b444291fb0e122c640aa8b22827704ec19d8267049e0cc40c38291033e04e432485fb02ba01d40b481d9085646cc2818ec282d324bc4988b190652435a09dc1390c9a061c14885fb00ea10ac09d816903b2034406780ab0732188c1ec416996422c948118b228277061c148819f02ba1dac0b48243027608ec2818ec304c63d720cfc4df09ba312209dc505052201d43b582790276435c0aa8c22827317ec8f8813882ab0b24858413b870a0e0c4df8db7133d04e603a815d030e0a4409c819f0c9a04ec0aa8c411382270c15e90d70152151c62e81c306c2080c614915902ae201c17981a5022e305a101c5470efa070c1b0863f130e0b2462a8bc302b21c245b38c4e82ab01d40ae81870522067c326815513a227345bc8c4321ae02a44e589cf09be1e142a0845b03860d8431f8239185608ec0ab82f30406306a11cc9870592315c5e189850232314a0aac4df0f0a15040e18291051e01d43b586a30a6e158c43c887510ee2294173823904f2055486b427983ea07dc4de90b11339055622d86b502aa303c1798b71130e2e1a0aac681115e1ff431f86c91b8637fc7fb811f0dd2168c0f882b904f205545e189ba84730e141c1851d137d067e324864b06620ce41a289d1139a30ac194859c827717ec21581390386061c148815d00ea04ec62e89c1138631243be85390d4a435c07c8b6918aa06246598c17189e11345f1413b83861924326829100ea1dac31f876f0f0a137c09d8c3d136e26e462680a921ae1a8c29b8c270ac621e443a88770f9a1fbc45282e70592311c0b5832f0472258c13e80cf035207ec03482ef23b6045c609413b89be1e140e180f921a6437443c819f0f9a1a2409d4187830e05741718bea8d1301a40674187830e1a248e185fa8d131c1c2fd818702ba01d460686ad0856260c4c090d722de0cc43b5876f0e222fd48c48c070efe1ad416786890d3a112460046899306260486b863f20720bc41678bd517962f0c1ae8bfd09aa1b2c34447118e2247c4603471181f214e43bf84db1dd51c1e2fd81870d6747c40c0418782ba2fb40c385fb02ba01d435990ff21f643f4493892921ad1ace0c386390bf610ac07385e3228a05745f481c30c721dac3b1878509be1acc19f836d102222bc3a3869f0dd51ace31c80750ed61d8c4b4896b21ae43f45ec870706621aca383c07512d625a486b90dd02ae1c1c5e7418782ba061c5f6470d835243b20c3c5fb23e20574386818717dd1c360ae8be8830f061c2fd815d00ea1dac26f870d0e560d046f08529128e25b486b876b1bc214a44a3859b0e222c32395c96912d62c2c388c1d921ed1c360c3815d00ea1c341a0907f17cd1c363b5896912d6293c5ec8b0b21ae0c6c60a8bce86371c2c19d8b42830f17ec0ae818723e2070c5ee8c090f0e07fc4088813101a215c40582e517e601d4401897912fa435c3268bf10a8e18fc3868bd323f60c6c36382b917862fea386c97912fa435c35a82c9130e2d542988bfe830f05745f784df0f0a070c0b78075068a14dc2b1887711021f4c452881505ce07fc5ed896912d6435c0c3898706b21d245e78fd31a7a097c8f9418783861e1426f85370ac6220440a81ff10ee1f4c1a28a4f17b21cf407c826b030d17ee0ae85fb0e1a1c44149828f060228b2351c53722b21a8c403826b0faa34f2388c15d0bf628bc1528aa10602))) (q (q (ReplayFast.packedGroup 6 0x366254ac5430a8a12dc42f83c518ed217e2a3854518c11a1e2a2854108ee1b941c4885f09c1138e2a3854315e5000655c80010d0e16d42718a94857f1a1415f4a958b3e22c46848ce50082424a271c81f10de138c6848d0308fa2afa271c8190f4a16142cf85470a8a00d455d84e308ee11f42418e531c8e359c2448ac11c2d138e2cf84e28d0f167c6838e5f08fa138e0628b128003000455c43a18a8631ba000c6870b3e151c2a280010096017c27183891032207c3d2886f07422afc70b44e38002017c02586870a8e151423e84e310321e941d08b0f1b0d138e92e8d9880031a1c000859f152a010c03f813102922c441c484e3103d2c4623b8b0b88fa394a271c86f10c615142a084e3157e394a54ac6870a8e150454a8d47209a206c41e8b0a957f150c2a08b10952b1a1c332878a8d0f2a543434abb88d62c62343cb151b39000605c85850a8e15142a08b1b08ee120c2358687157e105441d883d0f4a206c84980010742361c6a38d9109123652343c0b90b3e151c2a0868715760e3258dc0b90b3e2c4a58cc38f21562c5e2a185450d0610f2343c0410d0e2c562da8da09627151c2a08415103a0e22343c03b1a7114ee2a185450d06119c29d8687087914ee2a185410e5e119c29d4b0f8082150c2a08b0f0722207c4378e1716231cbc29d4b0f88fa385a42ec84710b92c2e33284129613151c2a1860f07752c0e03687bd10892c06413883f15ff031420a4afd8a8e15149114afb808a08d40404af790362bd641e8ae895e702341de4af18d0e14f2573c17b0a792ae655c8e3515ce20ec2a38541082a030c6a14aed8cc2104a574c66708252b9e2a38543104a0ef40468d4295ab03a40154ad38a82151c6324ac78352130a561c79b0ad52ae655c8e6b1586350a20cc0c308312b0e1388da49583014c1d04ab995720f4c7034abf8a8e150492e8abb903a105255ccda5152b151c2a0925d0f16206c41e82ad08291e2e2a3854115290f0630783c08da707543c5436786ce1b4c3bc4ab1884a02bc741806780ce2ac255ad1ed0ad92ace0f1856c8bf317e42fa859c9563177c1d646d98db2131a557c385088e43aa556c32323492a6e3278e8315360a1a2c1c58b0b06181a555cf4b1d052a8e1438289016a0852550c01b0166085474146938d2e1a4c3bc4a9d8daa1de434b84c8953702cc1244a95a4ba2074209423da172174c11e80671d052a4e2ea884f05fa085240ec83f10392a46213867c8d1b1a3c3468778951f053c1178084909f08c48014099838a0d1404c8184887f1a1407180ff109e10fa086c7090a5a1cd2081c103021a43aa538c79520c50ee61a183b88d9f16d430046cd8d9e1b342ce4a6b86160c1c3044a638232135c6ee45678f12074c2088566949b109488f4a458da2131a51fca3f16c2293414e8b8a820f42fc083819306a229140cb8a6294d3187c1e64a65921e1802531c307118d29160ee81b3020e063221bc3dd086e0f6251fca45056a0a7c51f4a4596ae0a845224505a3060a2c32c850489ef1e5c27b856e94c347d401590eb00ba0a2a52dc1f3051929661c1837f07bd03ee01e81f9208203ea529c38306fe16542c3863d07ad29462c88ba28d6b128c24d86b508b1293e2c0858b0c79292e17a82149487017c0404a418c3a18f251cc00d1a7528de58f8c25067a310a160c5b1058128d62938b3e928f18ac4a3432d8e360cb2518c6d520ed28be2ef8e80945b151c94b498780be42ca4bdc98712f6322c2668c7c8bb3176466d49498cd62522513c5e712a33224641852b16611d364a8874c938f005400e808292630974498497b930e13644bd49bb8b9e16e4302498798e231d42698c6c84e726ec4e38eef04ae3e7212ec98704e609741378e98930f261c74e82591d75261e138898693a3005c00f8082939f017c3e849cb828606fa4e4c8cd21ca11e422f8f388ab716cc2ad4213a132084a080c17b0202002c04d49c793763f6a4e1c4d518a126fe55584d5176126ee8398259225126e61368ec6933f0b4c177498784be09cc7aa49859db63dec12b8fd08fc33d3c3f08e7a93030ba416f42138bb2084a4b5c21f22c1257e01a9070929708744a5495d8d061aaa4a8c63912be470c842427984f230e24a4c5cf0b6a181214dc94912a2271c14d896a92a30ac414b897e929325744a4829f12a125ee2678c7892f3140c27c8127099125a65ce8b9909a62e524b1cb9d1732137c553495f8612047a4a5c051006641940fc4071916200d403849478b564022484c947163a0ce461142c992120b223a6c76b0ec61d324a3c33f06662c6a196c34f0659184e7cd85008593184c16449319dc23f5412b8f808773056429583b8857b014c15e49278a5627720aad03302aa2b4a492c15520662b1a491c4df1869242e1e284009213184c0e681c715350b8e26582e291d31e142698d4b0625239635284d90a66466a46fc40d1859236e03f8236901b1df426f90688eeb03cc09e46238d92188c2f1811719a2452473347498eea1d22171c2e305cd201e3b5876302bd20160ea85668fdf229439a47758fde0ad43ba47f98f0a1b1c2698dc48fdf1fbc60c47f18d92188a3a4ca650e9229a23f7c2a117811f565e38cd517991dd614e8bc88e930a7c52947118e221dd415a87488e231c44547477598b20a74602472b8e56492c518829f145d) (ReplayFast.packedGroup 6 0x47a1c6c53f23c610540d5841909c60e3481d44e38a8e13862a18c6288c3118463444898e3a1c842ce43bd80c6132c27384ef09da31d42a3840918be2b341de8069018a44ac53b44538b62119c399895c874315142a383a1078a31841d083c50a8e114c24484ed18d112262a3854107420f14632445387420f1403180011572151c2448e5f08a6105462f445380c6116c22184531c9512261d083c515a60e841e2854709ce317c204853f00021b7c20c8ab90a8e11863528c6a8833478c3c88719035a3f1c53243a18996150c56084190826139c27783a115a210240318ab90a860ec46429173165a03e43ad819d03461d5433443a189ce0e82229c063157214ec58b8e69109a0f4c40f8e011a7216bc599443d8a86320220ccac10a8615042768c80882b397c23e84811c02480c6b544138a86150464043bd8eb606740d1875520790ec66378c870d4a32121c6c64d1a3503a62a385430a8232842738c948183174436a859c8123198421e40638182024403186611572151c2a080e9071a116c2428e47162e185c424438d812203a40318001071903a60318661157200042a3854101d22ba4209884110de2afc22d84810252011c6a340e980022ae4074845b09020e6443640e99572168c03186610e5e2afc4378871112e229c82d40919572018c0488dfd1572018c048853b1bea03a406086610a8e150457984130b1a211491087eb19de1cb46c140e99572018c04886610a8e15041d880e91bd50ec603186610002151c2a083b10732104c41d87a515fa33cc5748d868763030403186611572151c2a0845b090a2c6441d841281d32bf41d8882681832ae403186610a8e15142a080c101d214ec72186e508e6104c58a84e0876320fc20940e99ca6391c230885c81832ae403180910cc2168c00085470a8203043728413108220f44218863112a224454a85e908b611cc2bb862f0e6203a41c6c3991a062ba46cc40e9952a11ec6a982d71bb5030669880c11572018c0488df90cc200042a3854101d233fc1cc845b1ca62afc435883d083103a655c8063077a21044378e5316222afa060cab900c602446fc8001008e123409440918b462bb441e881b1575018e048840907b203040488ab90b46151c2a0806301d22bdc1c440e98122347c1318d8280c70e346fe84671bea12046a980e91a3e116c2a385450a821024061841510761e9457e8deb096e1224229858d078a48845428c9903ce033403183b0871b168c2a3854108fa120c69a8d6700760e3440c881b0f4a20f457e8831082a385c0a4804300be4142060c09115720304271853d961637e2271c5a30d0e0f0e2398dfc8183024455c85a3018237e469880c3162503060488ab90b461a1c54a8d1f07862182048c0011572150c2a0882901820f4c0488d311ca6389c2718833105e2134437883d077a33fc1cc845b0a7a2c5c0bd8e43091a358a048c0011572024422d8ae71076209457884e31a6a12044254af188b638ac24092031ab12b9e000809108b60e6455c88310902212c1de886c9097480c68648319a6a0ef4681409180022ae4204809107322b9c58b8849109620f44188af1077a138c67b4af18a8e150457f8cde95cf0e642a385450a822b9c6968cdf1642348c5808afc95cf0e642a28ae709c6388c67b83bd10761e949088b211c152b9e1cc8833105e21bc41e83bd1a060e642a185410a7a05ec436d20319c10ef62a3854115e902462a1854109261214048884b162e34b47238e231abe138c0bd883310de14f2048c5470a8615142a0883110da349c1de8091011234648da81770806447465084e7192d21b643688310a8615042718e2b15ce3562060c8291572150c2a08e59163e34fc73080c1092612146b68e4d02f62bc458b40c19a7e2c7c4148e5900022ae42a385450a820e6468480c1082a20ec3d2884724222c5c70d8e4d164312dc63643bb8776368258fc00108b62ae40948e61008e12046b64829957220a458f84731cc120a655c85470a820f4c590845b10512c860008ab90a8e150458f84731a6a38ac271882f107a105406083991a052c7e55c85470a8220a64148a949637151c2a28541193a32643cb856a96331e944238afd162e384258ac83f10c121767298e47152a217458b4b1188e612046b14b0f8c3e167257ac0c10829185e41e8412878720fc2a385410cce1062048c5470a86024430b83c295d319842a38541082621143f5872c887b151c2a08b09082620f4417400180022ba421e47018f2a1b443804ae98b7a16e420480e70cce151c2a1854118ce32242e38c82952b15142a0926e887b00042dc8d9d1a7216f41388e688003000421e8e010b6a380c1328d82887b000455c8dfd0a8e15142a0843d1bf21b9423984e11053218441f8ae8887b37f42a385430a8a15044148df50d06119c21e8af5109120a66fe8b0f162a20a457e8a951bd520a668f85430a8220a4437853d02f62c446a94b159b0637bc1ddc5470a86150433384131076210c4128891077615dc2864b0f8b0a37f46c184811aa612246f585c9161d2c462c284891bd617246c18b0f95fa1e94445850c95e7151c2a086610a76104c6fa883b10821e944378afd157e37ac24084731aa612246fc400195722bcc0004aed8a8e15045764af38b3e151c2a08af715752b062a1854518ed2aee92e838908fa)) (q (ReplayFast.packedGroup 6 0x18fc442456d8c7219ea2b5c1d320ad14f631c878f21f1049627a8ab280cb0494032453b8662098466943bf877e11ba292c1bf01920534042414580ba010c8539289010202bc0a244ed84120a2a271c54d22d113861788214898316342c28606897f076490b44898886479a23dc0af032d11d60218ad488bf0d7c08b87dc889b113424084751f5511367d7847b1f4910f638f8be08833293c30144138e7e1de2072c0e5037d10161ec8a6907c10ff62c885890c010fee7f68ff307ca3fba1fcc1f514b50fde1b4879b0c9e1de21e5c7950cf50f1e37a9112878b03448fb43a7874e366a1ddc54d0a9e0b921d8c3e5094e31821d3c2631a6d062e2d8818b12b90e363b987650cee0f5433e43438d0611020d1c79d0ced067651780b700cd059629b81c92335024629688c4808f219c42a40018a8e000402384e0800302440b283b109da10241a18001033a45cc1d386c30b7e16ec1f0419d812205941d884ef0686011c2a381a3071a0674593438d808e151c62f41a3808e151c565419d812205941d884ed0002011c34f875b0a8e06740d18755071a31a21d8c04710bd0d0e0b28091008e151c2a284e718c10b962e983a882cb011c2a3854318c610240488573008e151c1d88343078a069c0f1856b07761e5c0b2844318be31ac6168c6905ca2b2a1e2c4090ada02421a1c409008e151c048885b164d05962048091076215cc02380010d3e1d642a3819d0eaa151461f8c9f068615ac58d879b02ca326a1ddc5210ebe15aa1c6c0f909ba41aa048cad3008f024402384092319059633290ef0c9502462a185411902150c2a28c77008e1e6c2a18c83008e1e441c686df02ca000404884e70d8616ec2db86650cce39a2048c1650002150c1dd85bf0b76199404886c118dd0eee20480470a8627743b08bb702ca1d8c55a856d078e06ac1dd859c871b0e3420943a183ce15b21c6c0470f2e150c6424165808e150c0b2838d0f2e3214023838d0f2200041d081650f3e132c2a18c330a86321c3ad87550d3e1ba445a8815033a0d0432543a182ca0e8456043c38e72454432543a1808e0e3400086910ec21024317438d882605960008691008e1d8c3af8409078a0ffc1fc903a82531b042ce40478a82011c094843c808f059409480470a8210241e28419088631c20b2c4e302531024094856b09ce011c2a185c718dd04a62e38ac0808f04a41c686df008e0004204816507410e9e3478691111d0e8622d85450a82150c65c83c508321a4436185bf07b1059602380010812150c2a0854519721c6422d83c502ca1a4420c438d808e04a430c8001081215142a0854319721a7c3ac819d0eaa1aec1828cc1189e0e341d088c3102a1e021d0c7370c560f141ee438d8a8a15041a08cc08253171c56080478a86102402381ab02520e34209867f09da32121c6c1290a86150464080470356102433f84cb09de1b7c1c68129808e06ec29f800107861a340d9845b0a8210241e285c722460ffc1c083a70252116c00084090d8616ec2db8675000216dc2dd85bf0a82322c64483a11c0639a46d085e70ab50e8600085b70b7e19841d08e0082531b443bc872102520f5c2dd89e10b390f0e02383fd08120fec2304047878610242e283c3008e0f2c25b83f70a750f2e204890a8787011c1e18412825316fc09480170b390f0e27684ef09960e362a18ad10a863214000869f0eb606740d1875508120e321ddc655074e10121c6d06b01f2449c5964047808e10242b584128123116c7018e5908f2117c6b690cb1c99018e1c185bb161d011e20485c5008e0f1404840478002102403186910ede2edc3288655008e1672048c0010b7e16dc1c683a11bde024470043a187422c247178d8b0cc21e2a1d0c825103220bc41e8aed24ba36721c6c0010b6e16ec71883bb1cd1018e3b784c1098a0fdc29240478a82171c4f0400188120e341e5856b000210241c683a1079612fc3b0853d09122ae42a383c318bd0006204838d07420f2c25f87610a7a122403180011572151c0948011008e15b40d484c72172113462f453d8c2e46b225fc5470a8a3184244c3cb0b8e0e82226ce5708f635aa1e1c53d08ee0f0a1e5c5470a8231941d0838d00022ae429f85410812164c1c284e3088611344f08c710bca19a425f83a7091216741e5840320762fa40dd80b10ef229f434382a119111a1e29f85410e2e1e5464686a5191519a62f283ff080a0f2c0db86d90b39164e1d083c5081210641d04525836206dc2c985248b8b0f1481d43f983660fe429244c1898613040db876f08090e8620985450a8631dc2e2838d08120e84317c4c50c2f06a42b645c588120e343b0856a87631e442b543a188260e3400084090b8a0ec42b5856d0ec21d8c0d483850a8e150c2a28c7718c6277422284c720760e9c1d043b188260e3455c8543081215ac3cb8791076117161c68409035615b21d0c3c70b390e361c685430a820e84640440187fe10043b78415836e13221d0c41507421024230838d0b8a15142a084b718f1171620a83a10a77102420c44e38a8a150463c446187fe10043b591848833147428f876b231510562a38541071a31921dec16b226d0e361c68ac1074210242e2885f071b2ae427683bd0812000403183a109ce0e3420c841509c6151c23044e3a0760ffc0d583a70ae21e6c300441989da) (ReplayFast.packedGroup 6 0x409c54d90e3010a02040a38131029e1bbc01680450b8a179c23c82c3044608a42d28f01071e207c43184e50dca3d4c16990f31e890b0e13180e19e1a03841338f7e81c30c5c18f8f6d05b20b0c7d940638162108c094873106d2367c02f8d0521be0f8c8c980b721c240c431082e1075e04b4158824908260c7c1908323037e051429283f7029a021404180b9005a011416c80e10756018c7b68f890f563eca031cd9f01620da40948731084634141f1919320620b848708621075e02dc8fa82b10492104c18f832306420514096852507ee06fc0a680850172017c041802d008a0b6407082630546018a1d5cd9f01620da40948731084634141f1919320620b848708621075e02dc158824908260c7c1918321028a04b429283f7037e053404280b900be020c016804505b2038486f8f0d04c63a4a070c65d04520dc41d585a301c23c1c3c08f0487573e7c3308f8c81c319740708f691ece1d6482640e1894a03641d580ff0fee20840708f87096e49ac7c2845b087d03862d180e086e33a6c7478e9f1d6203642d28483243d018e3108249206204b41d782e11a0a02dc86f84a50e6219741b48d9f00be0c7c1908323037e0514292877907ee0dc40a68e932076020c766804505b23b9477e8483087e3bc425b80630c5e3bd2356c4b7094249aa209c0b11a0a4384310919320620ebc21180b702521cc48fa82b1049204b41c08e190d5a131420989808d5b34148c990810e6247d41c08a8f15622b3c654832a8ccb107c03345d9866e2392227c41f01cd108e8c1919324f10fce18580848563367c1c0801323921a445214129816204a46d4919321b60bdc304412980be02c41588085015e11dc81882f721020ebc033842321c217642ef85050106010c8e48d9f07020fcc0bb86ad025a021437d80af13a2271c8e483690a4a0b14094903b0f42140c22784c487e7017c05882b1010a02bc1f98476856302c4158866523250ac605882b100be019c23b80af060622745cd46ad88422b3a348c12d0dba053c8234477a3261f4414542b1856211dc356808500be0fce0418045104e0f82158c2b1070202c423b81f3033a177c8c19031025a0ebc1f984c50826019c356808500be108c04180450086128c348881d08ed113e3bc851b089d1a460aa86f518e50ac61c080b108ee07cc0ce85df230640c409683af07e6131420986ad010a017c041804500860bdc25182b100ce108c0aa86f50f1630ba209c69110510fce23b80670d5a021421180b10bb2177c0ce81f306d2367c1c0881d0a06104c1f988290d1a1ac427e87a087e7021402f84230a06020c02291c9016243841ef83f30c521b045679075220d1b0636090cc905316ec38b48278842019a209c05f0d5a020c022804308ee019c0428423103a140c2099182903b0bdc818412984820da484887a10ef22ab438f812905bd1e2e21091048f0332943acc81d082d1b761b481df00ee06fc075809514c11ab623b866585ea40c223bc0b106d2367c02f91930fa20a2c0d981ab015e442404280450dde053c2f386ad085e11dc65b8de70e3915867bf82231e8d11de8c986ad085e158436e84770cc91b7615882b314d91ab665f8ab323ed02c6058861f833e0212227c69308ad02c605890ce882712dc25040b18c3e047c3c0836303ca02c420985db0d5902c630f80b1023e1e040d1844e816302c48e48781145e1d642e243af8bb61b741d7441383ca367c3c584130b021ab23c5c1e50b161ab63568d048827104c3c5863c88271e4c20990968eb3098c128826b0eb219523c5c42b22a51bbe0a786ee889f42ec5cd40b181620c0c7fc40b188561cc43c09153016243545bf40b186d602c47fc87810e624a3221bc4eb215102c61b580b10c3e28bc38e40b183be02c45268a5081631e045c7876100ee077c02f83810ce2034405880ab015a49e41d6858b0f16113c22383cd086d1e0630f86090ba636a486f84250f011e2e0a790a88f0302c406881df239245ec2fe461f860a187a2b2c5370392159230fc61f1ff11d6e2ed86d1075d1d668da8f4304463d8230fc42b0c3d17163ac821b0b891d6675b82291d2d187e30f86510f2a1cc437f867c8c3f187c328c3051ff1187e1c087950e6219f433d85d31b520ebc05883b30c3e19443aac1df01a11cc632689ce8ca31e544e8870d01a217e432881ad0d2e138a30dc61b0c3a1de238ec71d1ff11c8626f811723b517962f283728e3b231c08f84b28b0b193c2c24717a15e1674310828880c7128c031849a8e033cc40618e908deb3cf4114844d889a3c2236ac61b0c42446a35bc2a305562ed2347caad06e21de2343cac91386316233ac6af0d6e1672334c1e701a119965458bab055e312a330c4170b4a207465246558caa088c1148f508cab3ec410d8fca8ca31b4426244798dde179c23bc47908ee194432a82291e020b6c7a946558ca23c4c16d8fcc8ca3088c10d8f0d05b63eca317cacd1892249462584d50e02311230cc28b1d06185e03a8f908ae718842b945e78bce3d241118f888bcf08a410d8fb88b8b088c75645bf917a17142df45e583560a2a2e2c299052e29ca2dfca5d055e2f7a2c9c5a519f116163c7867c80c71a44031457382ee0914049828a8a23135c08c8e6314c512ce057828a876702c4326842520750e6e1d986cb226a12cc1cd8511080e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4265866087ef0e1426583f681f3132c2cc85870b2a163c3c084790d36284407c91e5096e285426e8a0281f3132c1bf838501f2117641c849881f311e449d85950b1e161c2cc869b00520dfc00c83851406044c07c8e791e521174792447989961e2423c84d08f13244426b89ea8f031e044ed46618cc2275a267c9eb099e275a3c0c4d51221136626d84d8828b051448a47678e6a1d6e385870913511d661ad8361038a25f23a8c6410c861bd64fc832512f9134648884d113ad1bbe0a28a068dbb028c47b44d989b2247a348c2b505421a42368c303066e26d2330c37f070a1af433046c1860626d2348c1c512e911a6192897287e7190c4fe42db87020e141f9425585b609b412a8ec285b73aa412d8f5c858709341318ec2834f069c1bf838505b6126c4eb41a785b60dfc1c281a7058611a423f8ffc834f0dfc1c183851e4e126c7978f351e76141c23281a68cc3042c24f43fb82c20c9a07dc0db01f50fde1bf83fa834f0e0c1c28a0506e246540b1851d141a069c3af856f07ed0fee085849a84a7198434885e307f627ac129830706020bcc4f78911136a26340e683410fe11a4633083fb13d60c1c18082f3122226d44c6825313de0d048a38e6684a70dfc12983851ffa0e0c7fd837113be141c800466186120fee1bf82531d1625541138f8684a7094c0e2896f136a0a3c180895484a7094c1c0838305520aac14888f313ce25bc1d9842b015e274c1fd84bf067e24d2129c2530a4a198410c83810d2216cc13182a91cea375477446918d223e92356c2a911e5094e1298935062e00942ca867302c6277c3488263049a0924761469187060e147c985071f4119ce7d282631de5094e0b7831706d600942ca824906b20aac129863913cd19861518954855f0abc14c81c512dd19563cb91388c5f3cfc236901e8c4b477c50a45e79336477c50b435f86be0d844b245db86e200941bf8404882b1054203459f89962722158c41f07020e0c158453b824e14ea210c4210c4911de2098477128907160e286fb1369159617889b485db0bb410a44ef87020e142a085450a8e27e448989f309de0fca29dc381070a13bc261452587060e144d183bd13bd13de4cb91df1421076e47191df11f1071647989b503b60712278c4f114461e2451444f18f061e1451044e583a6328a25bc37f070a044424d434983963d7a0edc3010042163c2708025069206cc0ed85950fda0d443c687630ece092414341c5838a26d223bc477144911e61bf83850d7a1262227c92b23be24ea0e2c935089e0e0c1bf83d90812296418081c5054a258431585870b2a0e0c1c2863d1fb20d144ac8ca30aca255c381851c88ef14ac50e444f86a6296431c838306fe0f64192909b085d10fe50c89ab067a2da2209c4130a6214dc50c4413927e14a449e43f787ee14e429b8a0687ef24e4299893e87e7049c26143e18da22eda1d7c11109410eb635f849883c7078c27b43ab867a47ca1b8c383070a49b2192c65907020e0c05b840685eb0dfc1c2901d200211ac81242bf857e1d447d642c386fe0e1480e900108da3cea15fc25504de3f8a158c64d07fd058e0b19194828b137c26a814514161b4450141d787020e1408b81190259051626584d5176e280a096c99123be280a094c1db06a2063a06ac1cf101a20046ff40b199962612031cd9f01620da4094873103ae018c3ca8779064a438c1f9406380be0e046cf80b102521cc48fa812d015e108c0eb83ab21c640c43488083008a00b41b485df1562019c567814500c647c44b1903b0c520b848c7832501aa1294840832b05b20ac477b8fb5096e49ac22d82bf04d63a9c21f8e9a857f3dbc21f8fa285630e0486f82b114be167434e84b71e123e1c7d58f6b11563e92158c3711d5904b605881d7010a0534096420199963dea0ebc5db075e34148189192825b018c6cf80b106d204a439883ab00be0204009812c81ab018c05881290e620eac1b48d9f00be03548c9847721c60eb40d580b30bb604b6096819d948e0aa45bf412d8d1e458a06ac0b102521cc41d584231b3e017c1c0819d206204b406a802d14861a44041412d825240c40588423025a1cc42ef819d23ea0e042cf85a70b66181c1318bad1dca1c5c08e8a3107310356094873101620da46cf9031075e0c943bc83f7084606741d582b105c2018c02f8e192102098c0eb81770ce20c5c17a81f9010a020c4b187e3159e011406a832b05b21ab477c82bf1d95075e13282630a7607047708ecf01b2080416c8efe81c3075c8de406382521cc405883691b3e038481883af064a1de43ca82c3219204a439880e1058602c41b48d9f20620ebc19287790ce6018c1f043258e620eac3138324858704a4070806700c6113a070c0630162464c6d485c504d61952031c0b102521cc41d583691b3e018c161862101c21d6c3ca821b0ef20c948c985731b520c8c1308fb6864b1cc41d5842323ea0da46cf838106490eae829819d05110386094873101620da46cf80630eb61e543bc861b084647d41c080e1064b06742ef9031025a0ac41248ca9064a1492070c2c302521cc405880630846017c8c990e30ae636a40428081026213c40168043008a171423c80e0858704a439880b100c61e542f1867d15620fca031c0b108461294094873123ea017c1c080630b02162c2c685d30bbe) (q (ReplayFast.packedGroup 6 0x72c0c986c70a8a000c394845b01f20dd412987cb0f9e214c45991bf14c610e4029806b0172076c1ad87870dd21bb411685a30b92065435588a1114e228c3dd87a700da4934002864111061c3c444406b90a646fc21c8a6301f21b1c394845b00d61e1c37486ed045a168c35588a30f4e0264926406b81ee1fec35f81190a8a12941b88029004200941bf8385038a26d41b1879306a601ac007c54903d212843a582f10e360d7c0b6800f01ca056c8bc425380061afc08c819301f20dfc1c2825301ee1dd4250406b91fe01ac180895884a703e400186bf02320dfc1c281db0e2a03cc25041db8006470c4da41cb80061afc25285510a020dfc1c28498836301fc12941a782a6056c4969091058a0ae46ff892a83430c044da41958b46490443f419380060dfc1c286bf075d04f61bf83830c720f5a07bc1c303962362001c37f070a000c08580f709ea126a07bc9ef13c604f44f5800301ee075436040f7800603dc4ed816300061dfc08580f906fe0e144ef85290ac621e4457831303071a7c250413d926a000c09e89e282c30e041928ae3053504f607c8cd50d8103de27582da81eb0e041c286c70d9213da076c5450a86283a047c429018d000e001808f13c503561c083830841031e1bf838307b1027e05180a10de9026615a88f2811f161c2ca837f0706296431e842707b1003e1b581c512ce0bc41808989129a07f47fb4003922227bc09e8003001e03b44da808f143603e429b877f0392158c43c88af0ffa1f3417889951fee1c846e182250602255a047c0f90a6e1dfc0e4856310ee1f4c1bf838107060e141de84a1232a1474079815303621da40c184c9067a4adc4d3400f81f2003c66a89b4801f056407c85370efe07242b188770fa6003c1988347013214dc3bf80f90392158c43b88a50e121cec3158159018e21d4401837f070646e412f831d11d60f6c4d7400f86d607140b080f701ea14dc38480f90efe07242b1887510ca056428b888d10f2215c2a0845b06ea064c0ca82f106be069c04e81a1011e0284051809f11a225944b8800f01aa0e6c4289208834f072407c85370efe158c440854108be26320cac36b038a03e429b877f0392158c43c87cd110215040d388e1032a117c1788964834f03e429b877f0392158c43c87cd110215041c0838506c2069c822845f022a04640ed90950ec21324178899283ff0e041c2898f23be27ca0edc381070a076a0d3c0f911e606560d0809d0ea606520c9c36b038a260c1b08193015202844ff84fd1209064e07c81c90ac622042a08381070a411422f81190c4a26620b0c0f90a6e1dfc0e4856310f21f340c9877f0a6e03e40e4856310ee1f4c1dc8564827b000c1bf8385027a0ebc483413d80060dfc1c2813d075e250a09ec1cf13de1dfc00185510a8203e41bf838107060e1409e87cb0f9a214c43c8f2b0ac61024250811102c2104c1de91950a3a118449681b10ed224dc8fd84c907ce298c49d413d80060dfc1c08385027a477c1d7855101f224ec08c91db00d21404129413d839e0dfc1c284a101f203cc088813d022e24aa0c9c13d028b045c4c6400386fe0e0c34f8003124228ac0a283f11e55051643c88af0f0a03e41c083850dd20c4c36485e681db03e466a4003828a03b422d800282cb0e041c2896523be25d20b0c381070a1b1c364844e80071a7c001877f0aa2150407c838107060e1429b8413120e250c1de91950a3a073c4968153036206cc3b487030ed60d7420384c9126e24ec08c86c7025224a40e287af03fd04a6323926080071dfc07c80250b2a0e0c1c28129038a26d41238003068a0afc0d389070c560ef40e7893d0ac61c24134400386fe0e0c1c281650e061c2c38487050a3a26a450d893d12360d1c39e80f51fd63fc47fa8003088104a607c81d521d2220440a81fe81db051434f80f30efe03e41bf838302c604a42948a1b1236073c076834103fe38cc408880f081222bc45283d70dd218ac3ab8736825303cc07c812921d203b607689b48253058c3bf88771102229440a8193039e07fc4da8351025205843b3862d0eb61ce419d9165135d064e0b1891b0e121ce419d8341121a26d40b08128828b0514088819302c61dfc34f827d0a52286c48d81cf01f20e041c28cb322020b7650791df132909f601285951e460d341248f0b049a3c62134c7ef10ed064e1988192828b051424a82d904d1059607c81652336073c48342698efe15441c08383070a09a478f8f1d1a9e3c8479185370826241c8ca851d039e054c0d881b30ed21c0c3b584c9080e24ec516893684d31dfc34f855101f209f423b8345120e24f40e787090ac621dc45282690e6909f63bf80f907020e0c1c283bd232a14740d8876909920b7419e8907128609f449d42dd8efe03e44d8890d134e09f63638119039e41aa0d3c345067624b20a2c1a701f30dfc1c284cb01f20b6c13e82dd08ba051216ec27d099603e416d83e109b109f62658381070a03e426181a9176e1d842b782db07c20dfc48e8a2309ba1bbc24c827d0d7e289216ac355136909f61c2837f099603e416d8381098606a45db87610ade24741f08a2309ba1bbc24c849b05aa03cc34f83830ed214740d887290efa12dc23b893f05ba070c195843e81f309f426580f907ee19544f143f781f20fdc26789da84fb154413e89db099a) (ReplayFast.packedGroup 6 0xe144f7808f0d4a405a050c409018d02761c08383070a1294200853b03fe280449b81891225026636488ca81231a944f7408f93b610cc292406b8f0a157a014c3832025003e00189d7013200a4048808f07020e1409491df217e041c2cc8595062e058c393854913d6028c3be870b06ba1a9400781c5136a0d8c3cf9189083a01ac12187790d8a027445688850a86277a007c70b066e003c0e881cd11a9003e352877d01f20db41e188110a5a22bc0078bd08123028449a4029812202844f580a3127e000c49c80d5038a009418b8595049626d435285990b0e0264361802906fe00641c280a51fba3f5c2368f1b0606044a052c0a113d6028c49f8003127203540e2823b125102464f1800313ae058c4f580a30efa1c2c2cc858700060264361831701f200a4012859506fe0e0c352853301aa02440e282cd04963fa47f283190e7223041ec887d014901ae03583f312e1035638581d50bb102464f580a30efa1c2c1ae800301f20e041c291df01da024407b8a07140a280c0ad80d513e203d440988890c8e25cc0e28337102d03d643e88591016158c2af851903320f9425a40d581f20c9406a82b112e623dc50485670c86427a048c381070a477c07689eb01461df438585990b0e000c04c86c306ba0e0c352813d142203d450c80910866202c808900b11120fa43a889f90562288209ec0a313d61a941c0838523be0b843be870b027a283c0ad833b11ca1ce40ea88bb038a200c8a78164827b03b405189eb146a04f43688a350d8e1a943be870b11ca1ce40e981d5117623ec0e291fb01aa25dc32389f4827b028c4f586a50636246a094c107011e0562051c09913dd028604c89ef0006028429c89d68143028c00180a1122a04a40e386c08253028409484ef0146000c4f880f713d61df409e8973038a051432081570006028c50481c513d61df407c88810ac6281c8f882a911ed055e19e81570fae20240c28251063905163be870b06ba1d7440a8cc4827b1c2c1ae837f0706191c44988a522960eaa094c0a300060c9406a82b112e623dc1508a088143028c07b833d13d61df4385815706ba000c0e181d7027a25cc09489f1028a035405088f6828b03e41c08383070a4114503841d0b8e10041ff80ed0c7e420a094c547025104f600181d7038603e419281c513e237846628547140e204c0d2847b0db9028e4f585990b0e000c04c86c30d4a05bc07c802906fe00641c282f51e82052c089409986e2000c4eb8099018e277c09e89eb06ba1c4c8a28145084e056c29780a30e26150c1ae89e713b61e0c32086c71d0a23120a2c099028a0564083893482b3000c07c8021003213fc0d84145818e02641ae89df0e2604f4213815b0147150c4f58381070a477c29d891113ce23cc4c687830c82028c1a4413f883a274a09ec9d3018e107404c40f793d6000c1c0838501ed04561bf838307b5026608a8098825b000c4eb41158c72296204cc9e709e2000c04c8a05143204544fa832501aa25dc15088fa822b15041ae80f907020e142058115127a07240ab90d311020aac0e289b512ee0c0c054891b194e117c16e411585560b5204cc09913c5027e2198e88813313c44f5800301f2026447980d5013e190432189f112e228d429381c503fe43a443c865f15b9027e001809f13ad03de36386c90259027e278809911e6027c20587130a860d744f580f907020e1451a85270abe21d444286c9131a477c4ed409f81aa1c4c2a1835d13d6000c07c89f1146a149c0ff86c9110a21d42af84090bb502660ad87130a860d744f5800301f2074c208856710ea02643638463013d026604c89ea813f2214320864308d227c204cc5430d2203e42b3888110ea074c1c08385013203dc44286c5099204543ee80a10146027a07bc6410c86027e0ff832502c9026607c856710ea1b24442864312de0ad40e2406b8c82191c4bf400f87020e1436386c905b900163628978800727ac007800513c601ac001891108123cac43c88af07020e148ef878501f20dfc4c68117013203cc36481830dd1000e04f813d0005027e1c0838500d6000c1c1809f0802176a04fc381070a01ac8ef800513c61e140018409013e26d43c980f7085e04fc43c88af013a1a7c0a283530e9505161c08383070a1da43b58414827f03e4795856b11a903de0ed809f881201ac00289e307020e148ef878501f20dfc4028879115e027434f84a101e624440ea8381070a477c3c280f9028a38fa04ec0f90dd21b244c64099839e38fa035c00500060dfc1c285010759001600280030f22276c1c0838509ce2b1c2b74005800a003e001837f070a1afc08584a0800b2444001800506e2277a002c0030d7e04640c986c70a8a03e41c083830396001403580f7001e0d6c3c38cd1027e144419887cb0f9a1fec04c8791100e1d2c381871b110e027c3d9809d07da101c4d28335126d027e0ac81a6801f03dc08c80f9033626d41a9879306c6071407b86bf02321514252837100520084012837f070a1fec0078099927e1d6447f8159013e1eca035c0050006076c08c86c70a8a1ca422d80f90f0e073409f8fff0a22233c3e587cd0f9e168c2e48853237e10e44ae88a1114622643d3806b0b920d6c1b58375249a08640b088d311061c3c443864513a501ae3c3835b0d8e15141ba865f11121c3c469857e800b))) (q (q (ReplayFast.packedGroup 6 0x22da094c003211d048600181208247000c0914127800640b2015c00300550456001859c821b04347da411384c60994773410d84c6099477f410793d2278426989d882031fdc421841681f3193c2764001800238ea07ac00304ea009c8754037806e040204fc7851a51011e3c28cac802f070c406400f81ea005c204800f021a2b3c8f54017804e0a5400781f703ea03e486c8047002e425c04f404783ea044c8978ec0802f10ac007c017022a041c07c800f0f1e011c4de863920f1011e083800f008e270407c81f50c721d3c15f86bf024d011e85f810c802f041c00b833311d9005e0fb81f501f243644738047022a2672007c10d01f20d54094800f025a04f4183801f03e6005c46d413d929e007c0f980170fc2053c03e412d804e0a7c0968026801f04a408680f9004e09d40f991550e22003c11b830706120bcc034872b0cb61d2426f8c21138a04b614e89008253009c13a83fd0612003a08ac29d004d043608a824f049a043208ac1f703ea03e486c8129025a04544ce412d83ee07d407c90d9004e04f414988e6825303e4094909703ea04b419c8f5501f2009c148829504ca271431c8fd4827b425c07c412d8252009c0968295128104b6013916f052224ba094c1f501f2009c12e812911ae0a844a0812d0c7207d44dc8f62825b03e40fa8639126104a619c80f4822b0a4401340f981ea27b408381f703ea0d041a280f907f624ba086c02703e607d47aa82771e8d041e0838301008e45bc013828f12b5041e14a8026808f0c04543802792da07cc0fa8d2112da011c0138107021a10ba083c10712da04540f981f516c6414c46e890106020aac47641278a4e26da08ac115020e25b40f981f523ea414c14287630356049c4a783730b12165c0fa83530c7a17f2093c115060226ca08ac96d056a04344f2411383ea096c1368f5a821b07cc0fa9052820f25b40f981f520a625b40238b63021a044c0838901081a27ea089c5890b2208640f98605197d04364b68b63004e287c15988fc820f009c4b68047021a041c47e410d804e25b40238411081e27da083c40b11e903e64e6833b1339027e4e283331359011e05b865907f1009e4b681f303ea2d8c8fa919320a60a14023809f003e1dac89281b70ec6166c01381f3002e440c0868457020e045403f84ff0dfe03e204fd1f503ea1d8c04f9126808f25b48fa81f503e60a140d58763008e15c404fc3d10bf9011e4b68b6311e225b48fa876303ea07cc14281ab16c6414c3b581b30ade132c291876f222a044c0fb832f024e24cc4c586cb13ba27544d0809f0a5e011c462412792da2d8c8fa81f3232607d482982850356044c3b581b3003e06dc2cd80270a46115c08a82ad142504563b7910a82271d8c2b7810d803e16240f9801709e613d468d807f01f31f8411b895281ef08d430240f583ea0354076ce9d04a23d5206ac24d04c63aea063c1dd031902962ea82332189028e2748a448143323459785311901027610f8c1c81234394466859f0c5d023e022808080d7000c38f87230bf100a649389e0804314bc29c8535198d006629b873a801f16fc51f4003801e0064184800280330064014895513ce23cc010858f042a438c047806b1369023e182800280d70a5c4b7402985ee000a012c2330c0900661578954800b1dfc2b140038006001400789e70c720452007c2a7055606844aa40038052001400180f9003213e411c800f0d5a0712007c02501f200142ca800f048e09544c2834b11dd0066002837f0706031c00c863907bd00661c083850032049c264876f00520e0c2178407036601ac007c00f134501ae014842f064a00140128595048e0cb200cc029000603e401080190a0606c2014c029228a0012014c8f3018e109c15689e6800b27bc03589eb013a151c3be87090b32161c00186c3025a1a942968e65000a043445d808f00520fa444286c901222632002c005025a14b4035408f8702403a002c00513c604b44f586a5012200842c7808f038a085c2cc858700061b0c014860f025a16642c380030d86003c1bf8381070a401c80790211e823f242d582d103de173421d8fe8811f024409689eb0d4a16642c380030d860dfc1b5808f0a760c5410c90070ab63eba047c12d13d61a940474091825a27ac3528381070a477c047c12d0b32161c00186c3001e0e140479020800b27bc002870900d7003c292400593d603e44f780a1025a14cc035878501220e041c2800523be21dc45285510b32161c00186c30e721cd427c80d4800b03e44f580a1025a27bc299806b10f222bc007800501462622002c0f913d6028409689ef0a6601ac43c88af01460e141c183bd01f227ac050812d13de14cc0358877114a02443c289950e121ce40028341038900162cc858700061b0c04889eb0f0a27bc09680f9014214cc0358877114a0434384873901aa21f42a8809d0a8e0e041c2835f12ca191c0028888812327ac048812c813b04b44f58091013a278c09680a1001e27ac07c878513de14cc052806b10ee22940868524814b003c29280f913d60284096853300d621dc4528879115e1e1404e85990b0e000c36187090e720354052812c81ab03e41378faa814b27ac00180f907020e144bc86c517a1028e3648bd0813b04fc09689eb0146027485f8a52814704b405085990b0e000c361800f13d6) (ReplayFast.packedGroup 6 0x7457d40fb8012002c09983bb07aa387c6c48dad1c1e03ec70a855304360eec69280390b6207e43f3889903264a84709845305ae377a0c9cd250a9206bc0da8d57031a05ec59740fb8b620eec0108d250a92153424986ff090a086c2808d571c2604c40bd80fa826704cc6c48dad1c3e16c46f6802108b60fd441187eb0082086c915413387760022005c0090a9a153c099800b05ca387a005c13303de064c3b2876d0e8e0024010845b0b6207a412183bb1aae387495084930e5e384c70a868303ee1a9c4508825108e094c70685070782002c1a14253a53a36fc12f8d24848715342a782e51bd907a609980090a9a153c0f4872f05ca38720f4c1ef0b62008422d83f5103e22641c381330012072c0f484a1049612620f4c54d0a9e2bbc1728dca839716c495c413383de064c004802108b607a412181330b62072c1258d5509420fd457782530d0a35320e5c3790042075434082550b9a36e46d58041039509562d881ed0042116c12983f51c0a1aac45088830c1e18446f8929d1b79094e2d892a2826700240c981ef03d20de40f6802108b636ec6b88e6d1c1217344a383f51032092c0ea86810265092e2a4854d0495090e00481930a92153412982431ae1094e00481930a9215343978d6f0487090c125c6ff15bd090e0c981ef03d20de40f6802108b607543408243128e1cbc6dd8e090b9a0fd440c81339106183c3088132848739b439982d71bd107a63b2876d0e8e00842a4854d03d235bc95084931c9e396c253824b047107a601087650eda1d1c2a58243092612146b8872f03d1090e3b2876d0e8e15242a682431ae2397495082391ca2129c125c24b0a5231e2125c54d0a9631da121c54b0e5e08e46b292a103d307a46434239804215242a681b50a9608e465e8cc10a5604245a3912115c908e60108549036a152c6468c8709aa14ac56c91211669089664981f78a9a07dc2698c7e83ef152464641ef83261d943b68747001200842a6854b1b4e35cc6d18d490b5207dc0f7872f044a08e46c6824306f61f7c41083bb1b12092c6c292a10926364c0ee8d97094e32f2125c02108b60e2211cc24b1b45064e0c98d731b4608e46c6824ba53a35dc12f8d128473369c11d81ef1b46090c11c423b8d061a1411d8d92848715342a785c30b9a0ea46c4423986f608946d385a9110648b2112c60f0c22363494e8d768327064c2d685b11cd9064e0c982651cd9064e07980090042116c2a4854d044a10c406d8683093a1bfc280813114f61f0442381e90325089611282651b71089601e80f30012008422d85490a9a152c11c84a30942089437f8501043208742608131029e116467880d724c908e610d8021007a116c0fc87e71132090c3978e4f0472121406c86851cb6483c8b686a88487008422d86ab0d0a099411c418f831e2cd211cc54d0a96375c9428e4e844b008422d84a115de45040fc8e091c0a37243f3872f0d0a1eb20fbc6810d0632bc6c94009804208940fb82391b0a344c00480f31156128411dcaef1af108e6131855683ef0e3469d81af036a07dc004817b01e6063413181bd0a9206bc2a7823907aa0f146c742398eda1d943a38da30cc61cbc5a841f78eda1d9411c83d50e8e07dc6a04239837a15240d7854f078a34aa112cda704c63512069c1bd0a9206bc2a780d323ee33ea0fbc72f0cc63242084c4d518fd008608481f7004215242a686bb09f107de11281f70951089608486bb004107fe69d8a39032307ec2be822519cd04263b2876d004204243a340218322008411c8cb4804315242a5802103fe149c2968b4e83ff152c2a48021169614cc5a44109832215242a581ff021208ec12180210a6a18e466142438a962cb211dc5270a5a14bc5a78639169904260ff85490a9604242978535190104260ff81090322152411d840b165d08ee2a4854b0a9e2cec2938b388213092c11d927f0486120408442439ae2390423f82428497119c2328e4104870f54704423b9ca238e423e83d51bed07fe3b68765032208e465a874b0c7215240ff835319620aac6244239832215242a5823922322d0211cc5490a9614dc2988caa83ff152c2fd81911651042608481fe842f00f44b541099ae2119c23e8d61021235520ffc4731ac906460da81af032206320fbc5490a9a25ea0face5d1b2e374c24085b1007a0364342925a83230b5c0c841f39ba2129c6e54191835e06d40c8415f8eda1d940af41e983d207cc94e83b507d6368a0f9c4b104e207720f4cd411a2634bc12c85070a1507766c685071b25076e71485071c89075e358811483ab128c657849883a7168c2d38da6839b073431141d18c6618dc08a407d8026006c04a807d029a272a0e5c5af08fa1cbc951839083931b941c4881f103622643d38834838b009c14988f083871e3c2b641b189ae2aa20d3c16b0e4a479c22a832a82c307640b0818c8343025c3148246833707ec86185d5147106661b590cf055202bc523419580a603146ec92528327036c22040058e1214a44428875000900962ea8024830b17cc2ba85f08007000c38b4183800620a20b6c0030ce90596001919682c7000c23a40c1800603020b0c00322d5056e00186cc8207000c0814159800617e2082c0030209055e001882c815b000c056410f8006043a0a2c003215d04fe0018ca8827b000c86b412d8006)) (q (ReplayFast.packedGroup 6 0x24010845b1b2e01046c280151a7616941c488190f4a002c6c9848f1a9200fc02b86df044632ea02bcd9f1b12008422d85a5071220643d2800b1b260e7406b848f1a92419c2a490ad21a1005600680291b2e010400485490a9a1bdc17381070029010600680291b3e362400492a70063364c25385490a9a152c63b8c7903ba154c1e78d8e805300346b980090042116c0dc85490a9a06bc2a58ce700a200a46cb80411b0a125c9538d4902a2364c06d8031026e0b9c35c86f7153207fc0b7806f0f6e03f2020c00d0052365c6738d730012008422d81b90a9215340d78035071620643d280411a761bdc1dd82e71b12054400592351b250106010845b011606441df916d23d100a60068009004215242a684910df214040988d851ae6339c010845b033e47a2006c0090042116c0068d3b0776010402b8029092a124424381931aaa36ac6f68cf11bee04c401e80db043a48dc3dc87c514f500a602b80290082003469d83bb00121bdc01081b90a9215340d7854b1bf638546808497254e35940a8809d03de076c5688c85026a31dc3fc8c80813b4a741e98dc11cb6097c6994057805201040068d3b0776002437b869f0ee606f42a4854d0a7e152c11a81f71b6a37ec66e8e15254e3914145821b172a2e745cb8b59095a142413d86e70f0a2e62014c041001a34ec1dd80090dee15242a684cb05ce041c0538235002a25a49538029013a15242a6854b094e31dc63c85070aa6015a053c4cb004206e42a4854d035e152c0a88837246a125c6fb8ded094e31dc63c852b16550106004800d1a761bdc2db802108b606e42a4854d035e0e1c2d983890082206441187a50f7a04cc05384cb05ce041c098801502a2123c0698053246e2b8410c8db30c0e129c2e183a4802b00842a6854b0a9e08d40a385830c121ad400a8023003a02041e683db02c2090a053c00d1a76029c0fb80de814f0e1c0068d3b014e04c40c980f6814f04cc004800d1a761bdc05380df81be36d2053c02108b616cc1c488230f7a010434f8495090e029c6748227246d029e010845b0b660e2441187c910321e94020837703da152429f854b20ce41245708ccd19c633f407d80db095e05bc0b88175014e1f6445786eb04a504ce0068d3b0776002437b802108b636b40998e1503ee064c67a813115c104ce010845b0b660e2441187c9070e15242a684cb05ce04c4099814715c233d2099c02108b615342a586b51aae035c53d40fb99c64a7c67e40f79b6a37ec06fc5b30042116c099409d843636ca02bc057079e086c6d740579c424a741e982728053086c6d6400d8012037c07b82d3254e0084248803d01e6003422d85490a9a152c2288029013a374c6e8805703e6372c63b8c7920ce14ac958882a80af06e40d7854b1b3e2bac0a88dcd0a0e2b42014d2a7004212441c98395001a022c34f80291b3e2bac02b85a7011615242a6854b0a9e34040ed8217026a252c6408c6318ee1034474402988a200f42d3800d043e022c2f181ed0042116c3b987710bc203ec7228dd3005221cc289837d0d16007c3f1816f1106037430681d681f7022c02bd16d042d00a622881b9036a03cc078803d0b4e087c0f6802108b615242a58e451c2a21cc289837d00ae1f8c01487a3011200aa06fc0f701e60024006802108b6095407d849b15de09646fd916d01bd096610f802108b6450a12ac009001a087c010845b228615242a680090df21404098802101ee003422d82d301bd03de00480210bc6143c24a800d043e03dc36f85490a9a12a41738969028e08da07bc5e301ee0032129c435190903ee045821681ef34ec04582170af5037e6c2809d1b91034e6808ce919fa002e25390668013002400580fb01be034c2da8021049607542c680f6848718e406ec5490a96028406e852b0a522cd207bc1bd035e0e7c07b80ca833f067c673821b19d1067e11082271ae5034e0cf80df01f60024010845b0a92153c21791f703f2034c7208df31b1e36c410e85af2281067e00580090cde037c07d802108b6092c0fc819f19f639046f98d8f0b5e089c8a041f9846a051c042419f8042044412184a881bf03ec005800900421dcc0de81af0946037c0fb81f9253a0a34066819e83f303ec004800b0042128c06f83d8833f064c183819e83ef053c0c940df8dfe06f42a481af0a9e037c33792928267086c8a040fb80160f541e9802101f6116c09992a1092607bc6c78e391a5636c47108039011a015c2aa82d11b9d07be2a4854d03de0f947148e250aa6129c63c41ef8a92152c2a78c6518c6154c0ed41798a92153c6c68d9707ca154c632413380160f541e980fb035e06d42a7818d026635246c78d8d02f207ba099c1b5001606bc0c683d507a603ec2a781331ae2390471b81f71a8904ce00581af037a0f5409980cd01f600243b985b103f2064c183830305163f9a0fcc021035e06f41ea80cd036a063424e8aef03f234041218cfa83f306d401081af031a0f541e9845b03f2090c6958d5d1b62373c0bd821d0f61090e2a4854b0a9e47dc2a98639014107e60da81af031a153c71e8d651a6638a40fbc17b03df0f9459341938a92153437f85008267002c0048133032507a6010849d15de3594699817b03e9064e1ea81bd035e03443ed4133846a0f5401081bd0a9a06bc2a5814f06161274260845901a2) (ReplayFast.packedGroup 6 0xe8424684970172017422d81571f2e406c80c90151f7e00e4394873301c100e60c580391dd9055e8ff817109260e846d4814b00b604fc039801f0042123424b80b900b201740bc82e70de61bf418282d11ff236a40a5805b027e0b9c00f81710b72055c33d806b0c722424070417b8296016402e805b02e236a48ff808502163c1c0bc80851e2247fc10d817b1fce379c0a7813f12d23cc20bdc3111fcd05e674189bb051505865ca8b9909aa2a9a070c0e11b52052c02d813f00ba05c40bc81611f7e2e640b8814b00ba3efc5cf8af90a6e40620b0c14b00e601740b88da905ce058463f8c79165614dc3698305186105868ff817b09aa2a5c0b08aa682f747fc5cc8b2f02c305ec7c784a71f2a12340b08f0682f7086c7dd84a71f7a12347888fc102f63ad20bcc08502f229e45418a3b14fa14dc2698a8106221b4c53640e1829605c407091fe82f33efc52340e1803e0084042805b00b2038402e801b0606194c7f3417591be29b20b8c171010a05d421783030296017402c8e831fcd05d621381e30c1101ae1b2806b006105c60a5801f008a017400e842b13760594328860882c33e640bd8ea482a30f2428f414b811e01140a591ff0d7a04a4041810b0916182421580830b22077c0a182d301a22b3c07880ac829701140418a6b011e0114041814f23de04a42e88da9233e0c0c2ea90e3085617d48ff8591021605842e7858b03be052c06881b301562e84056849d01de112c16f83cd06620d641ee832f0c561c0c0a8817116f2059c05041719f4a3f7c12b8ef282cf14dc2948b2c82bf3f1410d8fa482a325a40a8902916f21dfc39d88c3102a205c13c4151986a0a5c5f4402b813a00aa0a5c42b0385051e0dd80d082530114041830b025104fe36c8a45025104d62bc86a10bd504ce0fe86f08263077c0578028825b08fc0b3915b0511000e2de8002825316e4303411d8ce21c3208dc5a50b92482c15385e88223120c43490a5123104262a98edd04c63df2083c64d083e40ec2018ba0820b1754052866d027e045436b803081fb137c3c28dc3206e1c8207dc64f0f3a0d8c0f280af01f6036494640fba22e45bc327879d06c60c8404a80eb02ee092487c86f30b0501f62da812d14810026004807c81ef002430d40e180120382075c0090d1d039600480e481bf002433c40dd80122a7206dc00914c903660048aaa81af002434940d380121a32066c00906cd02f6004890e8177002493540a780121a5204ec00901d5022e004916681130024844406f8012430a02bc0091679011e004908a80830024094403d8012412a018c0090ef100a600481be80430764082400d87ca014c5818416801300241d3400b8c6619ea004c009001600240108729008d002e39481af036a063406e400980160024010876d0eca1dc401882d905ae128c1c980290e8e18e4006855d06121754302400d80620b5c005802105b2128c3b2876d00521d1c1ab863907260b3c00485490a9a152c4278d3b001a0b9c1838969144e0fba006c00d1a76074c287800b0042116c2a4854b1ba634cc0f480d902f6289c2894029804200c416b800b05b2128c1c98395059e0034004845b005200f4020884f044a34ec72e8dd30396036445388a90f8e1fac53d872d10e604c4680821925110106005803105ae00a42a4854d06160104646810915b1010636f800b05b20b3c0fa816f01b900c601081af036a057c020803101e605f40c740318042057c00580310051011e08880dc806300840888030808300840af800b04723792018c15f01b900a611c8d64801b00340188d85001600240fd8da7023601046d1872f005101061e983d502f2363a014c00d00623614004800b1b2e00a46a48021093a2bbc6bc80d91b4e08ec1ca876d0eca1d1c6d1822511920c2c18488a725121f1c3fa8ce680630034005802108b60e1c25181d50d02369c2d78389103e2264355873305ae3602006c00903f61ddc3b68765001900a60058d97001207ec08d92a1006100562a98a7c801b066c51c85b70dee4702005c009004215242a6854b00160034117811d00ba053c70c8501138e128422c858d05ee0852006c009001a002c010801509261214287876d037a1d942a481af036a153c0c680dd0e8e0f5431c80cd23ee390471c8d2b02f61db43b2854b01ba1ca43a38b2d05820f4c0ee40158012003469d800b004200542d280411a16011c079802909422bbc67540478012003469d81fb01760054020802108b616941c4881b0f4e15242a6850f0296339c28086df0452482a020c00d1a76022c004800b0a921534023850f0296140436f8040808f34ec010845b0b4a0e2441187eb01e6128457780470e5a35e2023c4311a7600240fd80bb0042116c2d2838910321e949349211006a014c40d87a706f2022c2a5854f03e203643d180890052011c71b8a690b4239b2023c1fb0176022c2a4854b076e0f946408047008308b41df40298042116c1c4881f1132208c3e4868510d21aac0b7872901b900560068d3b001207ec05d8cf100a6361469d822b0066022c2a4854d10e645843f486df0f76417c280400d8012002c010854d0a961bfc0c982310baa092c80184c10b72128422c801d1495002e0fd87770eda1d940cd8a3904620f1a004c5490a9a0024014800b0df202f2005c00d1ae600a46cf8d890b9a)))) (q (q (ReplayFast.packedGroup 6 0x4c0be919301623b5c02cc059085d05f606a826304c2004c1b4828102fa3b7c0a7c5b500fa17540a7417d84c609840abc01302ae3b441ea83d31dae100c333806701e6319a0acc63d0dc604543c984e282af08a42ad41438e82034a094c0470c05035613080d4824b17240bd40b1a3ee016684d903e802702c466981570026458c0d5836322de050c32e8059016219ac3378129034246d4092903b0036056485c817d04ce3a947388e97018a0884523417d9d3a39fc7bb8f751e8e3dcc061802f04420032094c05902ae19bc009836322de050c8b2909b0162080c31c8129049e39f40628a3b068a2a0a094ce7f1efa031451d8a7d0a6e2a0a009c0b119a6055c02c80b101da46d4310812517420564009801b02523f9a0abc0590162055c2da887b01da2a7c84b8b4482af02c4669414f808e1802095c06d0f6a1ef40958823040a15d4458414380b208d40588fe718f6458c66980ed035600248da40598162016466940a39eea0f947b94059814602c40b380b101da46d404981430196079402c80ce828702c407691b5012a024c90c814f019200a40a191c9060201640a7c0b101da055c8da8093095603440ec814f02fa0cfc1488b0c82fb2c7431c83451875055e05880ed236a0254049921902ae03241ea80291ee2050c8e48219045e3d1c2e58b831d3a00ec32e817b8b4a335a0abc0b101da188412291b5012612ac068866903b2053c05886391efa182c0a5c14b0141053e05880ed236a024c255887a81db03b412782671d3105361f28ea281470aec0588167029a028c204814f04ce39c41168156829f02c40b382bb21363a7473f822d017e053c53e830f05f20c3411b8a8114ce28cc0fd828281470534058816702f6093c1338ea51ce2199c11680c514fe053c051823682f702c40b382bb1eee3a7473f80c30cce08b453f814f22a60c3c08f417187aa3a7a0a6c0b102e2093c1338e991a2205320b8c0b11afa3a741288f55029b46d404980951a2a05340a1802882cf3dfc1338eac827b01442e5822d006a169409e40a39d5a3a647528e71236a188400d8095048a028c33e875f06560ba416882d3244a39bc7588ea10b4606520aec5a519b102c6130826504c63b840ae80b10b6a059c0f2916f212e0dcc52786fd0c01059e0ae80b104c203548da81250026006c049812902b221ea094c1291ff219bc067415d84c60994130815d1dc1057e18082ba82bb02c415d826304c203540928eb304362a7c0a781598cd646d43108573012a01ca058c26304ca098468e80d51dc246d4009801b012602540ac80b103ca032c01481430602020a058c15904c2098c05882651dc20f547688edf045221ec32e842502ba433c0a382370b92019c769415d84c209941318ee110f619741ea8ed10452433c1178eb30b96051e2d381470bd9056613082631dbe08a415d81578602053e523829316b1051e92f88908163098c132826101aa3b8476f8ed7034246d411480130036024c0a3814f213612ac187811f22a602c20a7c26104c609947708edf045203548da80130036024c0a381a11daa3b5c15d80b9019e034411781d91d66172c43d83b30a1a053c445878f0f4a19f410387311da5053e2e5826101aa09941318ee10c4209140d08ed50cce143444588910f4a208442182071da6341493c858124ba106c768839909123b740a5c16717de0a4461d41479dae433c2558081027f39cc0628a46827b05fc2f682931bb104ce1ea8f7082533fe4041866f0ea904962ea800f236a18842da801b012a091408a89030e3e0caa079ced51da60f9476b40b1a07647da051c00f0ed601d409e82cb02b901ce00785f70b6a19b4045811480b310ac43d40398e7e02f200fc1ad028d007602284850a0213244c3870d00fd002e11a814b00d601640bc800b1fce08d46b4400b9b5208d40a5805b014601cc09285b900d608d40a5805b00e601640b880d103ca02c40d6819723fe007c0bc801b1b52028c00e800b007102c637b8607062a17444cf400b8b7204fc079849d0016181c17383150ba20bbc16780b080171bcc37e81290c0a002c08a84490d2e0f3401e83dc825316342fa80bd08b2146c38c8a4107b9049637f860923e21402035c05d0baa08cc0944039846a01ac042814f00d600e48ff8171010a04946d4814b00b6028c02c805d02f2055c09981f90e0104ce53e85e3010a291c53c8a5714aa0c4417d815f1502299c2ac86c90265055e8ff817100d602140928da90296016c051803900b201740bc815702b229e453e8a5509a60c448d84159881a2fa414c8b9882af29d45c8829917c904fe12381570b05038618290ce80d7052c0b880731b52016c051805900ba05e42dc80d1032e079409f86ff0b7205c40a5801b00b201740bc80391b52016c0518073032e03440f2813f02ae47fc0d6801f004203847fc806b129217f2035c795001605642dc815b0bea19ec035804101ae0f4c484835901aa3dd47bc83b11ee5002e324800a82af46d412381390b160f2c30240e1a3fe052c02c817101a20794567801f0042038416b82d1130a0c9c484413f8036181c2c1850105ce174412380e105a23cdc18a40e19e123a4412b8f16814747fc2dc80a3027e181c24285d1099100e60a5805900ba05e400d817102f600e4783824d04ca3c548da8f328073052c8ff81710926) (q (ReplayFast.packedGroup 6 0x193c336803f004a3a0a01fc00f0baa045434080d301ae3ac4753846b12be1b7c427403d8066001c1338ea5001a334c076862100260da400780350c9e19b4052828b00e615ca01ac00f0012464c058402f806a00cc0038267002609d40178e9700a20884095402f8066334c00680ed00260da4140814e801b00cc669800704ce00bc0068170806f179406a400d802600cc00382671d5a00bc01b8e71001a464c74b80590cba04f2006c03301da004c140827f000e099c75685a5001e334c01780371ce208b4310846f10361e9c0068ea1007a1974926400d84ce3aac1b491830bbe019c20f903f001a0564758863b0e662a0c1568c90801b0da40064037805e00cc00382671d5a334c009827507aa3a7c2d2803723263a5c2e280590b96197467640378066334c01780ed002609fc14080ef007a197400382671d5a0f5474f85a51d4219c4020924d112220842e4803702f6080401f923f1d1d010610c808b03c2021201ec10100b100de1c484711d5500be019800704ce3ab47528667002600bc73880c514fe193c2c2915315060d04536402f8066001c1338ead1d4a199c66980ed0c42004c007802f236e02c4327867d22a61e6c3b08795011600dc7418a9b0bc206cc21e81d0806f017401b8e9f045e023a01bcea10b9205ec016803f00fe3a3c0a4814102163aa4263897a805f00cc00382671d5a3a94333801304ea018c02f821901de3a5c2c98307213a3a7a006c5bb0306050c31e4007801a00cc00380132326334c017866f00b100be0068013000e464c0198cd301da18847bb80b10c9e3a0c336802580e62a6a006c033000e3d1c7bf85cb0ac2004c8c98e9d19a603b400680f30265003674e91931e8e15847bf85cb001e3ddc33380c301620574523864f0b0a19f48a98e830f363dc411b8a8314da06cc0d58093016a29f42de8399021e28ec0848cd4801316d43108040800f00cc07680130502334c1b480070baa0024337807d046204a2004c033001a39fc66980ed0c42001c2da800f0baa0454009828106d200240339183231e030438f803d02b240fa004c0331eee3a7401780bf19a603b431085b5001e175408a80131ee646dc029802500da1ed43de87a5104a208c00485770aea32947b883d31eea028c92740099ee60e941d184a50012028a012c0331ee6014c1bc8e9d005e02fc66980ed0c4216d400785d5022a004c140836904320a9c1758025014e035c06e8f651ef200240f880e31eea028c0468417107e1ea2012c5b50dfa19b4802400d8066334c00385b5001a19bc012400d800e08cc031803319a603b4007801305020da47bb91b7014a02c2004c09714d242dc0b59075034d001e01980131d3a334c0048e7f000e3dc41ea802f017e3dfc1168f770cce0f4c2018f75001a00da003ce7f017e3dfc11681fb1af635fc13a85a5000e3ddc15e8f73148e019c0388209083e1074533903f14fa0c3c1418a80800f169401780bf045a199c65280711aa2208c40d8007009e01343df87f30f4e20f404d82b7030a106c0e384df0c9637844098173034900260198e9d19a6004c0048f7107aa3ddc06183d3080629d403380a2801300cc7bf80ed00260a0413f8e9d19a600247bb80ff01de3dcc2e480f302030f4420340f3807603ca07fc21905460a941538a6d14fe02143ce81e08013169413f83690cce030c652882310361f243df87a7107a105c1f18009249a00de0338f7280130f8c061805d001e086403180a3001229a485b816b0e4a3df429081631e0611fc01b403384c2099413180331dc103ce0bd865d00b103be117806280e717940d9807301ab022c0cc8b7e81170a8c1528a6c810330bc1548a768067004c0a2864f01aa18841318261001e00cc8718a9b1d06464c759823f036606ac10d9163010216d4336866f00e6022c08a85d10ba641bc53480f314920aa45c04081828a00cc040826104c63acc76f85cb043619741ea81471da1020613082631dbe00cc0a280131d0606cc06a86211536193c33e8ed70ec21d7c19585a704c2098c0198eb30436004c0a2865d04ea18dc2c98ed107a63b5475985cb1d0602d4871864f0cba09d400785ed02fe222c73987a5008a081c0b28ed301de108c1cc843700fd00ce009814501aa00cc04040a58b6a18842ea866f014a08cc082860704920bfc8e4403384c2098c336864f06d216d4310800f0baa04540698ee30b62035c76c80a71d9219bc07f855b1da20f4c76e84031daa119c0058de31ce62144019924481ff098c130866d0b6a188400785d5022a035c76c80a71d92038c0698ee30cde3b5c32e8219054a089c73980a5020a018c17090b701e6040407f4081828a02042158081019e08bc13082631dbe169c76b82290102033c0318ed324a6224441080d5002609fc06881df24ba4a240228ed0810309841318edf0452062c13082631dbe08a406a801304fe07ec0a2864f0cba19f476b91530f2a020407c81251ce603145368a8114ce399c1838a32824b098413181450cba08a411780819dae04fc02e80630102023c769802d024a3b42020c0410c790516009817d015e0354310800f028a16d40abc63d00821d34145404186d20a042ea8040828b004c0be80af001e0514130826302ae3b7a0c5c3d50ab63b420a2c619051618ec08f81450d5e3d32020c60102b601020bec26104c6) (ReplayFast.packedGroup 6 0x10e039850109124a6c1ef4041809a000a015c307061201b403e803d0c9e000c0038d1502ee0d3400e8369011607ac044807f0086011416c84a3000e000c179801d06d234540bb834d007a193c04581eb0112010416c919300fe01140218aad0a0200ac3388031010312e4250402b8116132c034867d0ef6001c198802b05522b1461a8c1102ea395203ec3070612001c001806d1a2a05dc1a682f300f901ce28181551ded01b601e8003015e03e402090e2805f28f45378a8919aa2a3200ac13b0175000e11b803d000e0b5c184830705b2005400180e721f21d843cd802f00da2eb401f8087021a2b5c77b8501090a1ffc33284c880db001c11b827f05ae0b3c18082d9002a00bc6648003060e0c2410484a308b605bc10c80070662132c01f8e6f010e04340278111228600ac05f8e9a805f00f400190f90f36001c00a8357060e0c24180823704fe082401784bf0079000e003801506ae0b64183830906020b3c16b823704fe0824106803d0c9e09d40138331003a332403680c700e6000c1ea867d0ec21d7c34e8485088a0b9c3e1802a80e70054003834d05ae007411b827f06020c2418382d906ae188403680c71992128c315803d0c9e0da428080730ce21284221844509721c9c01840738a02132c11b8209007a193c00383310cfa463c3af802b117e0aa461a8c3b186605d4272406d999208dc10480c7005d01ae0488080805f0554003833100560aa45628c2f182230d461c8099187500ae5198a6d150207345334015800e0b64183830906020b3c11b827f04160824106803d04ea009c1b4806b005643e43b0875f0f361e3c0f58adb048208fc1908029005e01b408a85c1072e005417385011ded01b634e809d088a04ba017d0f90f1e01f2015c06b000e0b64183830906020b5c11b827f0412083401e864f04ea009c1b4802f000601cc01581eb0f3619f406b8569093900ae1068275004e09fc001800700da082c1ea800705b20b3c01e864f04ea009c1b485850cfa2b6c3b08395047e00ac34e40738c7201f2017c007003a01ac16c830706120b5c11b827f0416082401e864f06d201cc046879b0cfa128c2b484e7005d023616c830706120c0416b81eb094600741b480290a0212ec250407380d60c1c1848301007a193c039808b8f362a4203ec07d05522b1458e8c2f18221acc61c407d946628ec5408a7714ce06245414073800e0cc403882a9158a2c746178c35013e30e2038ca3314762a0453b809f14f901b639f832315b501ae863803c80bf035c2504059889a3cf434485a710e61f943d3924d201a3cb424184812001014e36d86d70229014613a802706d208fc1908121005100f6180803d207d013e0898f8a807b0c2401e404d841a082430a403d823e12cc104803d0083083430a403d8df608dc10481fb015e032c89981e7007900fe0e08e8f04d63c3a01ec00706620c2401b889b1ab6004e0098c1f1cce30da009c2ab0026304201dc573050d00de61a82ab1911008e1b4827f003a05dc0148023025d00d67b082511d5900ce1618ea904a23d72017c02909fe0394097809d0941009625e8500802b09d401383690492048c00a401d864202540bb4015864200a2009c7070505003e3a68f90801b1774176400981160672003c007001a10ac00684090026001c057803319a603b43108369004a07ec0048e9d001e41b41948d0f019604c40ec81e7210a007410482ab158a304461a8283061230e2007c013000e1bec0198cd3000e004c0768621015e00941179084801300cc66980ed0c4200341ea800f0026001c05780250012059c05c8267002a39fc1168f71057a3dcc00380130066334c0768621015e00344138025801e186414587630ed6047c32b816d0e950056019826719a603b4003800d00ba0f547b8822f210a425c70c8b45149e3c0c2dd92671efa3e0c4558f64801b001c01980ed19a6004c1b4800f019e003400a864f014a438a00ac03319a600342da8007002602bc0768621001e055a006c007002602bc06881d9159e033c2558033001e059c0068e9d1d4a199c484801d025a193c2c2867d21c61d7c3ca832b058e049c00a401d96620cfc61b400d804a004c327867d0f2a1d7c3b0800721c6161401982671eee059c05780d103be076456780cf095619a405c8cd301da18840068f710b7a0e641e981071efa148c03380a10aa60074100400d8cce1694652881b0f4e20f420b83e300ce3dcc006821924a50096019816704ce3ddc3338007002602bc06881d9159e033c25586690172334c0768621004a3dc42de863d07a6443c4a88f7c804b199c13380330b4a00ec6529085103608643d3883d02f6494c20b85c31ee60f8c6824015802a333c19f8341160900560198007019e018c7508ea51d3a004c8db80af01a2077c0ec8acf095603b4151831505d20cac85b814d146d00362d28ca5103620f418a841705d2028c19590b6800f00cc66980ed0026003c00680070cde00248c98058800f00340198cd3005e19b4009864f000e099c75280251d3e002c73880c50b6a03b43108369001e005401a81150bee175401b8178806b034c05382de802b3a9481a8ea915860054755402f8066001c1338013001a3a94669803501d9002e005806b23250096019800704ce3a94669800d0b6a03b4310801306d200f473880c5005e))) (q (q (ReplayFast.packedGroup 6 0x7ec009400f8056138a002d0c7046a0002001c305023d000600780010006187c000800321822e3c00280030002003618190ce800b00040078063000647248da90c1000a47bc019800d002200b402280410042258c00d8211009d008601a85a5000600040078063219e00f436f82fd02360844448804f10422a9c5cc84db071d0036019800f0002018c9448083009e016c4b18a4502c100160008003001e018c8e491b52182433c0f290bb007a00d42e48005002200b40228041001a454c109804f02f50036000800f000647248da8035000a011402085a5005a018c86090bb007a17240348409085a00342808503094a116c1c7881910361e943d383a5023617b402a828f17d2471c55b400d8002000c07040058002000c0078063239246d486090cf03ca0d8c57190bb007a00d42e489d1138e01a49448083015a013c02580890a2a03445ac8b91154e054c5cc83d506c202a42a381cf00821694926888b11221e9441083a5094a046427d91ab08b62cda000c00302be0034184811f00021e3c9474001801a2e3c006802123de0c24007807b00da1e74013802100da1d840068007004a2b6c08e86710f3a1dec31591ef0612003c03d8003000200cc0d0862120c20ecc3518003006606840078069000e0cc488e8005052219cc54c85ef022e1f54583402780060174013829117d2137c5f64027924630e2012c00d004247bc184800f00f201ec00181d9149a01b43b08671023a034405591b5004a131c2628a51015a111c0aa8032804b000c0ec80d1015646d4006802123de0c24007807b00990086184811f001e003400380210f1e19dc3a2873f004a4864030402580f619f4216867707aa00c416b8056804300345c784cb0612047c007807b001a000c003862b004e068402991b5003a48643109157076602ac83085150a06140422d8021004a1dec3b0879d023a1a8c24480e90296000c007807b061200341d98007066200141488de1157a301c0e68bc6800b0b2400780690006001c198800500b9009633e80310192009401440218a2a07640108029004a00c2013c309023e0034003806715b64a343af8671159e009a033c309001e01ec006806d0043076452687610ebe1e6c338811d0a06140406888bf015629a40108a5100cd01b60068309023e4a32002cc3918762f5c6088c33185a30d458e80fd0e7a1b841b086470009019e281861307b10186030824d04a23442030cd7504c6345a02ec00302d1014e3138052807b00f412682631d7d015e28080810a05013e01a85c50452088c1288f42801f000c007804f030d0106020824d04c63af2029c3230489013e180804e806b00d412682631d89013e00182bb001f431c0074049835a06ec0654027859e0cba007c00d00064302006c30110f6000e001800f001a014c88b80850606009a021c78f009e1cfc02b400d801a001c1a98027801e000c021911700110036029864f001e445c00180090f3a0da482990e700c2003401881a322a643847ec83d107aa001c05981b300ce09d40138347060a0c0c17882d7042a012485182e30a3e413c01940538006423437d8042809f193c13a802706d218c43c786350e7e014c0184015800e013c3c9873f06d20a1c14480610029013e52786171545003e027806d0622047c00781a300060172036c003009e01b437d808480db013c836800f000601b43cc90f9211901b608f81a32119017684686fb009f000c021800f009e039a02cc64f04ea009c1b4879502b600c2011c6b71711006e26585d6802b01bc10a400f800e003c1a9834702ee02cc30c801b0006017400a841f000e003c1a9834702ee02cc30c80670f3a0c0c140808b0cba0f5400d83510df60074001836906620c141b782d705b20bc40068023042a00c485181510886413c0aa8071054a016202ec00706a6293c2704015800e003c1a9834702ee02cc30c82810df6454c001908c801f18840018275004e0da40038015069e1d0c31c873f0c7605dc463800f003615cc018806f00a6085200ac0150c32000c03e401580060054027c06d0011005613f8003002a1d5400440158006013c042805d0502013c13f8007097e0d6418f801480ff11341318ef91d22120477940158e1a19f43ca875f0ec21dec001806300d2022c0018275004e0da400382d9062a083c0e8869d08620054263807f158a30e461a8c3b163a30c400b9177237d01fe003833105462e7455381b11729016602c8b9280bb013c02e828104fe000c1b48007149e231c862819701a207641ac832305ee1e84006803080fb02bc004404f809e000c004800300db10ac842404f8006033c004404380064212020ce871ead00f675082511eb1000e180803d000617f201ec03d0c7209d4013803d0006439c003804106b2040c021404d85ce00ca021c1ab03660632020c03d0006439c0d9804121f21d7c19782cf000d0106003803d0006414c10690e7036609d401382cf065e1c7c0e8402b8c3a1c7c08a4003807a14f4001803d0c9e00ac18682f9034618840218a9b02ee08340208d14808700ac1a3800680831854871402b860e00f401590f90f36193c34c806d0006197410c8275004e001c68a8bad00e6116c02091931d0639240d580b505ae0b64087807f007e043456d802d008a168c027838f103e206c44c87a700863bdc0e481352439) (ReplayFast.packedGroup 5 0x3c40d581650cfe0d3c1a682e70f860e5403f802e8037000c00d8008804719ac2da8621004a0c8c01d802305ee400a012c3690cda16d402c80bd21bd006e0028001003600861189052803700042fb85ff000a0da4006866b0cda19bc2da8003038a188408a800f0042006c28184ff0ae206a406e40218002000c0e2800d000a17dc2da8621022a19b41b4866b01ae034c010806a801f0da4335866d0cde16d411e80b7231e003c282401f8ae2140200cc1b705d60a2a006c00d0032000c8464019803e009400c8369001a0004003864f0bea17f417e8aa1155a011a012c00d000218242fe801f0032003400080070b060d1c178802384922a6c2ea8aa0803f00340018008803300340018186801b00341808011800640fa006c001046a0034008879b22750046180800d000217fc0018007003208c474183071c920b5c2818501036e07148cc80f5155e004200cc307000e021c77b8019026e0b5c01f401b81a6017a00cc003158a0aa4519400d8602001615d80038002001c0028003001a16d400b80191ff20da400d40198b6a0d8c3cc86f301ee006431e401b8daa18f43a180198e7e02f430240178b6a106480287430e3a0d8c014400d803202bc0008017001a001400180270516175486282ff001a001400b8001003202bc00180270516175486282fd06d217f4031800723922ab406680df0f2e008c77b4019800217f40068003000a001c7fc805306c600c200bc01720da000c0029084802f01240068003000a00040038ff903ca032c37980ab0bfa04e4075400d800600140124003800a0004003800306d202bc5b190e30c9e00342da866f0daa441406780d1020a010c0ec8358801b000c006842b14e10036000800321c6175488b80af06d20014003800d03be44c4032858300ee04c4028809504910036000800321c617548f89117015e0da4002800701f6160c30385b900e6431c18a80632392006c57182491dee0c8428091df01b2110c0648404800700140018eb9219d000e001800501c1000e002800d0002000c3378005003e19b431590df017a18e438190cf002e22e40c04017800e0cc400c828f156e2fb4586801717dd00665538af9173a2e7c00bc0170f0a428400c402980521062011c91700460a8c1538686804700b40114031804e011a016c02d055626fa016caa509aa2e12015c73f129200c2014c0390c0500963048000800710ac0128003113d009e03a9110804b433c002c301060e0012010c0d301ae127a009c5b50d9e293c3a1873f01b5004616782d701e10016000823506120014008842920f621ea008c11f000a001c1988d5b006e226c43d84b30412)) (q (ReplayFast.packedGroup 3 0x231c3cc8c7b06d216d40e28621168a056c0154009800200140068009000e0d8c187801280130044002c00b000a0004004800d0b6a000c0c390e720a602d4549400b86020012004c00d000200140038363001200741b780d901260d1c0bb4009801a001c002834722ad001600382d70012001400680010b6a001c005802320a60c2c801400b860e00260018009000a000401080010bee17fc0028369001a19ac336866f0b6a000c0e28621022a003c005823100323a0c06e81ab003d002e0038001000607140068005003617dc2da8621022a003c33683690cd6035c06980a7003a17fc005866f0462006401d8e8301ba) (ReplayFast.packedGroup 1 0xe0004001800d000a002463d88c7002e002c17e89490029002e0048003000a001c000800d002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26922 : (runProg 6 (evenMask 217) (s26922,get4 s26922 0) p26922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h70 h82 h88 h90 h92 h100 h102 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R Z7759 u110 110),(R u1 Z3 1)⟩,⟨Z926,Z4648,Z926,Z926⟩,⟨Z2025,Z5501,Z2025,Z2025⟩,⟨(R Z2694 u100 100),Z6559,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z190 u100 100),Z3764,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1168,(R (R Z4866 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2155,(R (R Z5779 u36 36) u100 100),Z2155,Z2155⟩,⟨Z2912,(R Z6761 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R Z484 u26 26),Z4038,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5070,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R Z2293 u100 100),Z6012,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3118,(R Z7037 u82 82),Z3118,Z3118⟩⟩,⟨⟨Z693,Z4362,Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5260,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6192 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R Z7246 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R Z7839 u110 110),(R u65 Z27 65)⟩,⟨(R u24 Z976 24),Z4712,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z2060 102),Z5647,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2733 113),Z6604,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3842,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1192 24),Z4922,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2187 u110 110),Z5828,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2966,(R (R Z6908 u70 70) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z539 79),Z4120,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1481,Z5141,Z1481,Z1481⟩,⟨(R Z2344 u110 110),(R Z6064 u70 70),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3164 127),Z7122,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4474 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),Z5288,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2542 49),(R Z6227 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3316,(R Z7278 u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1064,Z4771,Z1064,Z1064⟩,⟨Z2108,Z5728,Z2108,Z2108⟩,⟨(R u63 Z2814 63),Z6652,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z366,Z3878,Z366,Z366⟩,⟨(R Z1259 u26 26),Z4964,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2236,Z5859,Z2236,Z2236⟩,⟨(R u90 Z3011 90),(R Z6939 u70 70),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z593,Z4178,Z593,Z593⟩,⟨(R u22 Z1515 22),Z5174,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6096 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3214,(R Z7169 u110 110),Z3214,Z3214⟩⟩,⟨⟨Z758,Z4538,Z758,Z758⟩,⟨(R Z1896 u38 38),Z5432,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2593 u82 82),Z6332,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3412,(R Z7379 u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3727,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4812,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2139,(R (R Z5762 u36 36) u100 100),Z2139,Z2139⟩,⟨Z2871,(R Z6695 u110 110),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z424 1),Z3992,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1341,Z5040,Z1341,Z1341⟩,⟨(R Z2263 u36 36),Z5959,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3073,(R Z6990 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z647 79),Z4252,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5219,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2476,Z6148,Z2476,Z2476⟩,⟨(R u127 Z3249 127),(R Z7199 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z4574 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),Z5462,(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨Z2645,Z6504,Z2645,Z2645⟩,⟨Z3467,Z7481,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3596,Z7768,(R u1 Z9 1)⟩,⟨Z948,Z4664,Z948,Z948⟩,⟨Z2030,Z5505,Z2030,Z2030⟩,⟨(R Z2698 u100 100),Z6568,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z194,Z3774,Z194,Z194⟩,⟨(R Z1179 u88 88),Z4885,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2166,(R (R Z5783 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u49 Z2930 49),Z6791,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z498,Z4062,Z498,Z498⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5090,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2301,Z6023,Z2301,Z2301⟩,⟨(R u63 Z3127 63),(R Z7048 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z697,Z4424,Z697,Z697⟩,⟨(R (R Z1733 u36 36) u38 38),Z5264,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2529 113),(R Z6200 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R Z7254 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z983 24),Z4724,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u102 Z2071 102),Z5659,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2745 113),Z6612,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3849,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 (R u22 Z1196 22) 24),Z4933,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2197,Z5841,Z2197,Z2197⟩,⟨(R Z2989 u26 26),(R (R Z6912 u70 70) u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),Z4132,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1495,(R (R Z5150 u36 36) u100 100),Z1495,Z1495⟩,⟨Z2351,(R Z6072 u70 70),Z2351,Z2351⟩,⟨Z3177,(R Z7133 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z743 79),Z4496,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1812 u100 100),Z5293,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2546 49),Z6244,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,(R Z7285 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3699,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1074 u86 86),Z4776,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2115,Z5734,Z2115,Z2115⟩,⟨(R u127 Z2834 127),(R Z6660 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z397,Z3882,Z397,Z397⟩,⟨(R u90 Z1268 90),Z5009,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2241,Z5869,Z2241,Z2241⟩,⟨(R u63 Z3025 63),(R Z6960 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z606,Z4196,Z606,Z606⟩,⟨Z1529,Z5183,Z1529,Z1529⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6104 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3225,(R Z7178 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z762 15),Z4546,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1906 102),Z5440,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2597 49),Z6412,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R Z7394 u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z141,Z141⟩,⟨(R u24 (R u22 Z1091 22) 24),Z4835,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2143,(R (R Z5766 u36 36) u100 100),Z2143,Z2143⟩,⟨Z2880,Z6703,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z441 65),Z4003,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 Z1369 92),Z5049,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2271,Z5968,Z2271,Z2271⟩,⟨(R Z3094 u28 28),(R Z7004 u70 70),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u79 Z659 79),Z4326,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5243,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2498,(R Z6156 u110 110),Z2498,Z2498⟩,⟨(R u127 Z3253 127),(R Z7220 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4582 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1989,(R (R Z5469 u36 36) u100 100),Z1989,Z1989⟩,⟨(R Z2668 u36 36),Z6528,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3495,(R Z7629 u110 110),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7807,(R u65 Z19 65)⟩,⟨Z964,Z4680,Z964,Z964⟩,⟨Z2050,(R (R Z5598 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u49 Z2707 49),Z6579,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3799,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z4904,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2176,(R (R Z5787 u36 36) u100 100),Z2176,Z2176⟩,⟨(R u113 Z2946 113),(R Z6896 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4084 u36 36) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u92 Z1439 92),Z5099,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2312,(R (R Z6034 u70 70) u82 82),Z2312,Z2312⟩,⟨(R u63 Z3139 63),Z7061,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4444,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R Z1737 u38 38),(R (R Z5269 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2533 113),(R Z6211 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),(R Z7263 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 Z1005 92),Z4740,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2083,(R (R Z5711 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2781,Z6623,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z335 79),Z3861,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1200 24),Z4953,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2210,Z5847,Z2210,Z2210⟩,⟨Z2997,(R (R Z6916 u70 70) u82 82),Z2997,Z2997⟩⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,⟨Z1500,(R (R Z5154 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2358,(R Z6083 u70 70),Z2358,Z2358⟩,⟨Z3195,Z7153,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z747 79),Z4508,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,Z5300,Z1817,Z1817⟩,⟨(R u49 Z2550 49),Z6268,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R Z7290 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z4783,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2130,Z5740,Z2130,Z2130⟩,⟨(R u127 Z2846 127),Z6672,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3914,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z5016 u36 36) u100 100),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2246,(R Z5886 u82 82),Z2246,Z2246⟩,⟨(R u127 Z3050 127),(R Z6982 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z613,Z4212,Z613,Z613⟩,⟨(R u90 Z1538 90),Z5191,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2454,Z6128,Z2454,Z2454⟩,⟨(R Z3229 u110 110),(R Z7186 u82 82),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z766 15),Z4552,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1953 102),(R (R Z5444 u36 36) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2622 113),Z6428,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3439,Z7439,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3747,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u22 Z1095 22),Z4855,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2147,(R (R Z5770 u36 36) u100 100),Z2147,Z2147⟩,⟨Z2899,(R (R Z6714 u70 70) u82 82),Z2899,Z2899⟩⟩,⟨⟨Z455,(R (R Z4010 u36 36) u100 100),Z455,Z455⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5058,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2278,Z5992,Z2278,Z2278⟩,⟨Z3105,(R Z7024 u70 70),Z3105,Z3105⟩⟩,⟨⟨Z678,Z4340,Z678,Z678⟩,⟨(R u92 Z1645 92),Z5247,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R Z2504 u110 110),Z6168,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3258 127),(R Z7238 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4624,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2003,Z5484,Z2003,Z2003⟩,⟨(R Z2672 u36 36),Z6540,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3542,(R Z7708 u110 110),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R Z7823 u110 110),(R u65 Z23 65)⟩,⟨Z970,Z4696,Z970,Z970⟩,⟨(R Z2054 u38 38),Z5605,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2724,(R Z6588 u110 110),Z2724,Z2724⟩⟩,⟨⟨(R u22 Z261 22),Z3823,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u24 Z1188 24),Z4916,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2183 u110 110),Z5824,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u113 Z2956 113),(R (R Z6902 u70 70) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4100,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,Z5127,Z1452,Z1452⟩,⟨Z2319,(R Z6043 u70 70),Z2319,Z2319⟩,⟨(R u127 Z3153 127),(R Z7078 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4464,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1762 u100 100),(R (R Z5273 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2537 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3297 127),(R (R Z7274 u82 82) u110 110),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z4753,Z1023,Z1023⟩,⟨Z2095,(R (R Z5715 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u102 Z2793 102),Z6632,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z353,Z3868,Z353,Z353⟩,⟨Z1235,Z4959,Z1235,Z1235⟩,⟨Z2218,Z5853,Z2218,Z2218⟩,⟨Z3003,(R Z6930 u70 70),Z3003,Z3003⟩⟩,⟨⟨(R Z586 u28 28),Z4164,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u22 Z1508 22),Z5167,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2367,(R Z6091 u70 70),Z2367,Z2367⟩,⟨Z3200,Z7162,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z753 79),Z4528,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1887,Z5309,Z1887,Z1887⟩,⟨(R u113 Z2570 113),Z6288,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3355,Z7359,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1083 22),Z4806,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2135,Z5747,Z2135,Z2135⟩,⟨(R u127 Z2852 127),Z6683,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3980,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R (R Z5020 u36 36) u100 100),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2254,Z5922,Z2254,Z2254⟩,⟨(R u127 Z3061 127),(R Z6986 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4240,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1550 u86 86),(R (R Z5212 u36 36) u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2468,Z6139,Z2468,Z2468⟩,⟨(R u63 Z3239 63),(R Z7193 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4566 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),Z5457,(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨(R u113 Z2633 113),Z6448,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,Z7459,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z179,Z3760,Z179,Z179⟩,⟨(R u24 Z1135 24),(R (R Z4862 u36 36) u100 100),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2151,(R (R Z5775 u36 36) u100 100),Z2151,Z2151⟩,⟨(R Z2908 u88 88),(R Z6731 u82 82),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z472,Z4028,Z472,Z472⟩,⟨(R u92 Z1425 92),(R (R Z5063 u36 36) u100 100),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R Z2289 u100 100),Z6000,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u92 Z3113 92),(R Z7030 u70 70),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z688,Z4354,Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5254,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6184 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),(R Z7242 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z888 u26 26),Z4636,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2016,Z5494,Z2016,Z2016⟩,⟨Z2684,Z6551,Z2684,Z2684⟩,⟨Z3561,Z7732,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7760,(R u1 Z4 1)⟩,⟨Z935,Z4652,Z935,Z935⟩,⟨Z2027,Z5502,Z2027,Z2027⟩,⟨Z2695,Z6563,Z2695,Z2695⟩⟩,⟨⟨(R Z191 u100 100),Z3765,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1174,(R (R Z4867 u36 36) u100 100),Z1174,Z1174⟩,⟨Z2156,(R (R Z5780 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u49 Z2920 49),(R Z6762 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z491 90),Z4040,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5071,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R Z2294 u100 100),(R Z6015 u110 110),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3124,(R Z7042 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z694,Z4364,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5261,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6195 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R Z7247 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7843 u110 110),(R u65 Z28 65)⟩,⟨(R u24 Z977 24),Z4716,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2065,(R (R Z5653 u36 36) u100 100),Z2065,Z2065⟩,⟨(R u113 Z2738 113),Z6607,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3843,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z4925,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨(R Z2188 u110 110),Z5833,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2976,(R (R Z6909 u70 70) u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z543 79),Z4122,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1482,Z5143,Z1482,Z1482⟩,⟨(R Z2345 u110 110),(R Z6067 u70 70),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3165 127),(R Z7124 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4476 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1788 u36 36),Z5289,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2543 49),(R Z6228 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R Z7281 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3694,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),Z4772,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2110,Z5731,Z2110,Z2110⟩,⟨(R u63 Z2815 63),Z6655,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z369 24),Z3879,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1260 u26 26),Z4965,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2237,Z5863,Z2237,Z2237⟩,⟨Z3012,(R Z6941 u70 70),Z3012,Z3012⟩⟩,⟨⟨(R u92 Z599 92),Z4184,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1516,Z5176,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6099 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3218,(R Z7173 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z759 15),Z4540,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1897,(R (R Z5433 u36 36) u100 100),Z1897,Z1897⟩,⟨Z2594,Z6344,Z2594,Z2594⟩,⟨Z3413,Z7380,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4826,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2140,(R (R Z5763 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u24 Z2872 24),(R Z6696 u110 110),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z426 1),Z4000,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,Z5041,Z1356,Z1356⟩,⟨(R Z2264 u36 36),Z5960,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3082,(R Z6991 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z648 79),Z4318,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5220,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2477,Z6151,Z2477,Z2477⟩,⟨(R u127 Z3250 127),(R Z7200 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4576 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1977,Z5463,Z1977,Z1977⟩,⟨Z2647,Z6512,Z2647,Z2647⟩,⟨Z3488,(R Z7484 u110 110),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,Z7786,(R u1 Z12 1)⟩,⟨Z949,Z4668,Z949,Z949⟩,⟨Z2038,Z5507,Z2038,Z2038⟩,⟨(R Z2699 u100 100),Z6571,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3793,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1180 u88 88),Z4886,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2170,(R (R Z5784 u36 36) u100 100),Z2170,Z2170⟩,⟨(R u49 Z2932 49),Z6843,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z501 90),Z4064,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5091,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2302,Z6028,Z2302,Z2302⟩,⟨(R u63 Z3128 63),(R (R Z7049 u82 82) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4430 u36 36) u100 100),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5265,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2530 113),(R Z6203 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),(R Z7255 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,Z4732,Z986,Z986⟩,⟨(R u102 Z2072 102),Z5662,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2753,(R Z6615 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z328 79),Z3854,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z4934,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2198,Z5843,Z2198,Z2198⟩,⟨(R Z2990 u26 26),(R (R (R Z6913 u70 70) u82 82) u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z4140,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,(R (R Z5151 u36 36) u100 100),Z1496,Z1496⟩,⟨Z2352,(R Z6076 u70 70),Z2352,Z2352⟩,⟨Z3183,Z7136,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z744 79),Z4500,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1813 u100 100),Z5295,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2547 49),Z6256,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3323,(R Z7286 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3701,Z88,Z88⟩,⟨Z1075,Z4780,Z1075,Z1075⟩,⟨Z2116,Z5735,Z2116,Z2116⟩,⟨(R u127 Z2837 127),Z6663,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3883,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1274,(R (R Z5013 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2242,Z5870,Z2242,Z2242⟩,⟨(R u63 Z3037 63),(R Z6966 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u92 Z607 92),Z4206,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1530,Z5186,Z1530,Z1530⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6108,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3226 u110 110),(R Z7181 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z763 15),Z4549,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,Z5441,Z1911,Z1911⟩,⟨(R u49 Z2598 49),Z6416,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,Z7395,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z158,Z3743,Z158,Z158⟩,⟨(R u24 (R u22 Z1092 22) 24),Z4841,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2144,(R (R Z5767 u36 36) u100 100),Z2144,Z2144⟩,⟨Z2886,Z6711,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z447 65),Z4004,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 Z1375 92),Z5050,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2272,Z5980,Z2272,Z2272⟩,⟨(R Z3095 u28 28),(R Z7007 u70 70),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u79 Z660 79),Z4328,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,Z5244,Z1606,Z1606⟩,⟨(R Z2501 u110 110),Z6159,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u127 Z3254 127),(R Z7222 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z810,(R (R Z4584 u36 36) u100 100),Z810,Z810⟩,⟨Z1990,(R (R Z5470 u36 36) u100 100),Z1990,Z1990⟩,⟨Z2669,Z6535,Z2669,Z2669⟩,⟨Z3496,(R Z7693 u110 110),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R Z7814 u110 110),(R u65 Z20 65)⟩,⟨Z966,Z4682,Z966,Z966⟩,⟨(R (R Z2051 u36 36) u38 38),Z5601,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2712 49),Z6580,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3808,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z4906,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2177,(R (R Z5788 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u113 Z2952 113),(R Z6898 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z507,Z4092,Z507,Z507⟩,⟨(R u92 Z1440 92),Z5100,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2314,(R (R Z6036 u70 70) u82 82),Z2314,Z2314⟩,⟨(R u63 Z3140 63),Z7065,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4448,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u102 Z1755 102),(R (R Z5270 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2534 113),(R Z6212 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),(R Z7267 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1006,(R (R Z4741 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2084,(R (R Z5712 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u102 Z2782 102),Z6624,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3863,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1201 24),Z4954,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2212,Z5848,Z2212,Z2212⟩,⟨(R u90 Z2998 90),(R Z6921 u70 70),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z567,(R (R Z4150 u36 36) u100 100),Z567,Z567⟩,⟨(R u22 Z1502 22),(R (R Z5155 u36 36) u100 100),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2360,(R Z6084 u70 70),Z2360,Z2360⟩,⟨Z3196,Z7156,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4514 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z5306,Z1871,Z1871⟩,⟨(R u49 Z2551 49),Z6272,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,(R Z7291 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z4800,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2131,Z5742,Z2131,Z2131⟩,⟨(R u127 Z2847 127),(R Z6675 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z3934 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z5017 u36 36) u100 100),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2248,Z5890,Z2248,Z2248⟩,⟨(R u127 Z3051 127),(R Z6983 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,(R (R Z4214 u36 36) u100 100),Z618,Z618⟩,⟨(R u90 Z1539 90),Z5209,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2465,Z6131,Z2465,Z2465⟩,⟨(R u63 Z3233 63),(R Z7187 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4560 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1956 102),Z5450,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2623 113),Z6432,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,(R Z7440 u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z172,Z3756,Z172,Z172⟩,⟨(R u22 Z1096 22),Z4856,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2148,(R (R Z5771 u36 36) u100 100),Z2148,Z2148⟩,⟨Z2902,(R Z6720 u70 70),Z2902,Z2902⟩⟩,⟨⟨Z459,(R (R Z4012 u36 36) u100 100),Z459,Z459⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5060,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2280,Z5995,Z2280,Z2280⟩,⟨(R u92 Z3106 92),(R (R Z7027 u70 70) u110 110),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z680,Z4344,Z680,Z680⟩,⟨(R Z1656 u88 88),(R (R Z5248 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2505,(R Z6172 u82 82),Z2505,Z2505⟩,⟨(R u127 Z3260 127),(R Z7239 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4628,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2004,Z5490,Z2004,Z2004⟩,⟨(R Z2673 u36 36),Z6544,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3551,Z7713,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z7826,(R u65 Z24 65)⟩,⟨(R u24 Z971 24),Z4704,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5607,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2727 113),Z6595,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3828,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1189 24),Z4917,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2184 u110 110),Z5825,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u113 Z2958 113),(R (R Z6904 u70 70) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4104,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,(R (R Z5128 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2338,(R Z6044 u70 70),Z2338,Z2338⟩,⟨(R u127 Z3154 127),Z7081,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4468,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,(R (R Z5274 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2538 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3298 127),(R Z7275 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1025 22),(R (R Z4758 u36 36) u100 100),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2096,(R (R Z5716 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u102 Z2796 102),Z6635,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z354,Z3873,Z354,Z354⟩,⟨Z1247,Z4960,Z1247,Z1247⟩,⟨Z2219,Z5855,Z2219,Z2219⟩,⟨(R u90 Z3004 90),(R Z6935 u70 70),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z587,Z4168,Z587,Z587⟩,⟨(R u22 Z1509 22),Z5168,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2369 u38 38),(R Z6092 u70 70),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3201,(R Z7163 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z754 79),Z4531,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1892 u38 38),Z5310,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2572 113),Z6292,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3357,Z7363,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1084 22),Z4809,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2136,Z5748,Z2136,Z2136⟩,⟨Z2855,Z6684,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z415 1),Z3981,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5032,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2255,Z5930,Z2255,Z2255⟩,⟨(R u127 Z3062 127),(R Z6987 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4242,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5214,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2469,Z6140,Z2469,Z2469⟩,⟨(R u63 Z3242 63),(R Z7195 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4568 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 (R Z1973 u70 70) 102),Z5459,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u113 Z2634 113),Z6495,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,Z7472,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z184,Z3761,Z184,Z184⟩,⟨(R u24 Z1136 24),(R (R Z4863 u36 36) u100 100),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2152,(R (R Z5776 u36 36) u100 100),Z2152,Z2152⟩,⟨(R Z2909 u88 88),(R Z6748 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z480 u26 26),Z4032,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u92 Z1426 92),Z5066,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2290 u100 100),Z6004,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3114,(R Z7034 u70 70),Z3114,Z3114⟩⟩,⟨⟨Z689,Z4355,Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5255,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6189 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,(R Z7243 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z917,Z4638,Z917,Z917⟩,⟨Z2019,Z5495,Z2019,Z2019⟩,⟨Z2686,Z6552,Z2686,Z2686⟩,⟨Z3572,Z7743,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,Z7762,(R u1 Z6 1)⟩,⟨Z940,Z4656,Z940,Z940⟩,⟨Z2028,Z5503,Z2028,Z2028⟩,⟨(R Z2696 u100 100),Z6564,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z192 u100 100),Z3771,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1176 u88 88),Z4877,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2164,(R (R Z5781 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u49 Z2921 49),Z6776,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z492,Z4044,Z492,Z492⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5072,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2295,(R Z6016 u110 110),Z2295,Z2295⟩,⟨(R u63 Z3125 63),(R Z7043 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z695,Z4366,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5262,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6196 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R Z7251 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R Z7845 u110 110),(R u65 Z30 65)⟩,⟨Z980,Z4720,Z980,Z980⟩,⟨Z2066,Z5655,Z2066,Z2066⟩,⟨(R u113 Z2739 113),Z6608,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3847,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z4926,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2189,Z5838,Z2189,Z2189⟩,⟨Z2977,(R (R Z6910 u70 70) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z544 79),Z4124,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1493,Z5144,Z1493,Z1493⟩,⟨Z2347,(R Z6068 u70 70),Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z7131,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4484,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),Z5290,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2544 49),(R Z6231 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,(R (R Z7283 u82 82) u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1071 u86 86),Z4773,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2112,Z5732,Z2112,Z2112⟩,⟨(R u63 Z2820 63),Z6656,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u24 Z372 24),Z3880,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1262 90),(R (R Z5002 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2238,Z5864,Z2238,Z2238⟩,⟨Z3018,(R Z6943 u70 70),Z3018,Z3018⟩⟩,⟨⟨Z602,Z4188,Z602,Z602⟩,⟨(R u22 Z1520 22),Z5177,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6100 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3221,(R Z7175 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z760 15),Z4542,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1899 102),Z5436,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2595 49),Z6348,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3417,(R Z7388 u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z4827,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2141,(R (R Z5764 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u24 Z2875 24),(R Z6697 u110 110),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4001,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1364 u28 28),Z5046,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2266 u36 36),(R Z5963 u82 82),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3085,(R Z6998 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z657 79),Z4320,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5221,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2478,Z6152,Z2478,Z2478⟩,⟨(R u127 Z3251 127),(R Z7216 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4578 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1978,(R (R Z5465 u36 36) u100 100),Z1978,Z1978⟩,⟨Z2656,Z6516,Z2656,Z2656⟩,⟨Z3489,(R Z7485 u110 110),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,Z7790,(R u1 Z15 1)⟩,⟨Z950,Z4672,Z950,Z950⟩,⟨Z2039,Z5508,Z2039,Z2039⟩,⟨Z2700,Z6572,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3794,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,Z4888,Z1181,Z1181⟩,⟨Z2171,(R (R Z5785 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u113 Z2940 113),Z6864,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z502 90),Z4076,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u92 Z1437 92),(R (R Z5092 u36 36) u100 100),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z2303,(R Z6031 u70 70),Z2303,Z2303⟩,⟨(R u63 Z3137 63),(R Z7050 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z4432 u36 36) u100 100),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5266,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2531 113),(R Z6204 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R Z7256 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨(R u24 Z989 24),Z4734,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2076,(R (R Z5709 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u22 Z2768 22),(R Z6616 u110 110),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3858,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z4935,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2203,Z5845,Z2203,Z2203⟩,⟨(R Z2991 u26 26),(R (R Z6914 u70 70) u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),Z4144,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,(R (R Z5152 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2354,(R Z6079 u70 70),Z2354,Z2354⟩,⟨Z3189,Z7140,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z745 79),Z4502,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1814 u100 100),Z5296,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2548 49),Z6260,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R (R Z7288 u82 82) u110 110),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z4781,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2121,Z5737,Z2121,Z2121⟩,⟨(R u127 Z2840 127),Z6667,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z401 u70 70),Z3885,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1287,(R (R Z5014 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2243,Z5874,Z2243,Z2243⟩,⟨(R u127 Z3045 127),(R Z6968 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u92 Z608 92),Z4208,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u90 Z1532 90),Z5187,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6120,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3227 u110 110),(R Z7183 u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z764 15),Z4550,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,Z5442,Z1923,Z1923⟩,⟨(R u49 Z2610 49),Z6420,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,Z7396,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3745,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u22 Z1093 22),(R (R Z4849 u36 36) u100 100),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2145,(R (R Z5768 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2896,Z6712,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z450 65),Z4006,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 Z1376 92),Z5052,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2274,Z5988,Z2274,Z2274⟩,⟨(R Z3096 u28 28),(R Z7017 u70 70),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z669,(R (R Z4330 u36 36) u100 100),Z669,Z669⟩,⟨(R Z1629 u28 28),Z5245,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2502 u110 110),Z6163,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u127 Z3255 127),(R Z7224 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4586 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1996,(R (R Z5471 u36 36) u100 100),Z1996,Z1996⟩,⟨(R Z2670 u36 36),Z6536,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3498,Z7700,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7818,(R u65 Z21 65)⟩,⟨Z967,Z4688,Z967,Z967⟩,⟨(R (R Z2052 u36 36) u38 38),Z5603,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2717 49),Z6584,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3811,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 (R u22 Z1186 22) 24),Z4910,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2178,Z5818,Z2178,Z2178⟩,⟨(R u113 Z2953 113),(R Z6899 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,⟨(R u92 Z1445 92),Z5101,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2317,(R Z6040 u70 70),Z2317,Z2317⟩,⟨(R u127 Z3151 127),Z7075,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4452,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u102 Z1756 102),(R (R Z5271 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2535 113),(R Z6215 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3295 127),(R Z7272 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1016 92),Z4748,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2089,(R (R Z5713 u36 36) u100 100),Z2089,Z2089⟩,⟨Z2790,Z6627,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z343 79),Z3864,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1202 24),Z4955,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2214,Z5849,Z2214,Z2214⟩,⟨(R u90 Z3001 90),(R Z6925 u70 70),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z576,(R (R Z4152 u36 36) u100 100),Z576,Z576⟩,⟨Z1503,(R (R Z5156 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2361,(R (R Z6087 u70 70) u110 110),Z2361,Z2361⟩,⟨Z3198,Z7158,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4516 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,Z5307,Z1885,Z1885⟩,⟨(R u113 Z2568 113),Z6276,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3351,(R Z7292 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u22 Z1081 22),Z4802,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2133,Z5743,Z2133,Z2133⟩,⟨(R u127 Z2849 127),(R Z6676 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3976,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u90 Z1324 90),(R (R Z5018 u36 36) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2249,Z5914,Z2249,Z2249⟩,⟨(R u127 Z3056 127),(R Z6984 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4216 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1542,Z5210,Z1542,Z1542⟩,⟨Z2466,Z6132,Z2466,Z2466⟩,⟨(R u63 Z3235 63),(R Z7191 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4562 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1962 102),Z5452,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2624 113),(R Z6436 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,Z7442,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z173,Z3758,Z173,Z173⟩,⟨Z1129,(R (R Z4860 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2149,(R (R Z5772 u36 36) u100 100),Z2149,Z2149⟩,⟨Z2906,(R Z6726 u70 70),Z2906,Z2906⟩⟩,⟨⟨Z460,Z4018,Z460,Z460⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5061,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2281,Z5996,Z2281,Z2281⟩,⟨Z3111,(R Z7028 u70 70),Z3111,Z3111⟩⟩,⟨⟨Z684,Z4348,Z684,Z684⟩,⟨Z1659,Z5251,Z1659,Z1659⟩,⟨(R u49 Z2509 49),(R Z6174 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R Z7240 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4632,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2009,Z5492,Z2009,Z2009⟩,⟨Z2678,Z6547,Z2678,Z2678⟩,⟨Z3553,(R Z7719 u110 110),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R Z7833 u110 110),(R u65 Z25 65)⟩,⟨Z973,Z4708,Z973,Z973⟩,⟨(R u102 Z2058 102),(R (R Z5613 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2731 113),Z6596,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨(R u24 Z1190 24),Z4919,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2185 u110 110),Z5826,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2961,(R (R Z6906 u70 70) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z525 15),Z4108,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1471,(R (R Z5138 u36 36) u100 100),Z1471,Z1471⟩,⟨(R Z2342 u110 110),(R Z6058 u70 70),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3162 127),Z7119,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4470,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1783,(R (R Z5275 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u113 Z2540 113),(R Z6223 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),(R Z7276 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1032 22),Z4761,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2104,Z5725,Z2104,Z2104⟩,⟨(R Z2801 u86 86),Z6636,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z364,Z3874,Z364,Z364⟩,⟨Z1248,Z4962,Z1248,Z1248⟩,⟨Z2225,Z5856,Z2225,Z2225⟩,⟨(R u90 Z3007 90),(R Z6936 u70 70),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z588 u28 28),Z4172,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1510,Z5170,Z1510,Z1510⟩,⟨(R Z2370 u38 38),(R Z6093 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3203,Z7164,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z755 79),Z4534,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1893 u38 38),Z5311,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2573 113),Z6312,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3359,Z7377,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3725,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1085 22),Z4810,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2137,Z5749,Z2137,Z2137⟩,⟨Z2859,Z6688,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z421 1),Z3982,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1333 90),Z5034,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2258,Z5934,Z2258,Z2258⟩,⟨(R u127 Z3063 127),(R (R Z6988 u70 70) u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4244,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5215,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2470,Z6144,Z2470,Z2470⟩,⟨(R u63 Z3247 63),(R Z7197 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4570 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),Z5460,(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R u113 Z2635 113),Z6496,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,Z7478,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z188,Z3762,Z188,Z188⟩,⟨Z1155,(R (R Z4864 u36 36) u100 100),Z1155,Z1155⟩,⟨Z2153,(R (R Z5777 u36 36) u100 100),Z2153,Z2153⟩,⟨(R Z2910 u88 88),(R Z6749 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z481,Z4034,Z481,Z481⟩,⟨(R u92 Z1427 92),Z5067,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2291,Z6008,Z2291,Z2291⟩,⟨(R u92 Z3115 92),(R Z7035 u70 70),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z690,Z4356,Z690,Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5256,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2520 49),(R Z6190 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3265 63),(R (R Z7244 u82 82) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z922,Z4640,Z922,Z922⟩,⟨Z2022,Z5497,Z2022,Z2022⟩,⟨Z2688,(R Z6555 u110 110),Z2688,Z2688⟩,⟨Z3575,Z7754,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R Z7765 u110 110),(R u1 Z8 1)⟩,⟨Z941,Z4660,Z941,Z941⟩,⟨Z2029,Z5504,Z2029,Z2029⟩,⟨(R Z2697 u100 100),Z6567,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z193 u100 100),Z3773,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1177 u88 88),Z4884,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2165,(R (R Z5782 u36 36) u100 100),Z2165,Z2165⟩,⟨(R u49 Z2929 49),Z6777,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u90 Z497 90),Z4052,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5089,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2300,Z6019,Z2300,Z2300⟩,⟨(R u63 Z3126 63),(R Z7046 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z696,Z4368,Z696,Z696⟩,⟨Z1712,Z5263,Z1712,Z1712⟩,⟨(R u113 Z2528 113),(R Z6199 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R Z7252 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z982 24),Z4722,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 Z2070 102),Z5656,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2744 113),Z6611,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3848,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 (R u22 Z1195 22) 24),(R (R Z4927 u36 36) u100 100),(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2191,Z5839,Z2191,Z2191⟩,⟨Z2986,(R (R Z6911 u70 70) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z545 79),Z4130,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1494,(R (R Z5149 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2349,(R Z6071 u70 70),Z2349,Z2349⟩,⟨Z3175,Z7132,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z742 79),Z4492,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,Z5291,Z1808,Z1808⟩,⟨(R u49 Z2545 49),(R Z6232 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,(R Z7284 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R (R Z4774 u36 36) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2113,Z5733,Z2113,Z2113⟩,⟨(R u63 Z2826 63),(R Z6659 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,⟨(R u90 Z1267 90),Z5008,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2240,Z5865,Z2240,Z2240⟩,⟨(R u63 Z3024 63),(R Z6944 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u92 Z605 92),Z4194,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u90 Z1527 90),Z5182,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3224 u110 110),(R Z7177 u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z761 15),Z4544,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1900 102),Z5439,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2596 49),Z6408,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3418,Z7389,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u22 Z1090 22) 24),(R (R Z4828 u36 36) u100 100),(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2142,(R (R Z5765 u36 36) u100 100),Z2142,Z2142⟩,⟨(R u24 Z2878 24),(R Z6700 u110 110),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z437 65),Z4002,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1366 u28 28),Z5047,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2269,(R Z5964 u82 82),Z2269,Z2269⟩,⟨Z3092,(R Z6999 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z658 79),Z4324,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5237 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2479,(R Z6155 u110 110),Z2479,Z2479⟩,⟨(R u127 Z3252 127),(R Z7217 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4580 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1983,(R (R Z5466 u36 36) u100 100),Z1983,Z1983⟩,⟨Z2665,(R Z6520 u110 110),Z2665,Z2665⟩,⟨Z3493,Z7486,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7793 u110 110),(R u1 Z18 1)⟩,⟨Z961,Z4676,Z961,Z961⟩,⟨Z2040,Z5587,Z2040,Z2040⟩,⟨(R u49 Z2706 49),Z6576,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3797,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z4898,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2172,(R (R Z5786 u36 36) u100 100),Z2172,Z2172⟩,⟨(R u113 Z2943 113),(R (R Z6884 u70 70) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z503,(R (R Z4081 u36 36) u100 100),Z503,Z503⟩,⟨(R u92 Z1438 92),Z5098,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2304,(R Z6032 u70 70),Z2304,Z2304⟩,⟨(R u63 Z3138 63),(R Z7051 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z720 u110 110),Z4440,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1736 u36 36),Z5267,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2532 113),(R Z6208 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R Z7258 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1004 92),Z4736,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R Z2081 u100 100),(R (R Z5710 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2774 u38 38),Z6619,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3860,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1199 24),Z4936,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2204,Z5846,Z2204,Z2204⟩,⟨Z2992,(R (R Z6915 u70 70) u82 82),Z2992,Z2992⟩⟩,⟨⟨Z562,Z4146,Z562,Z562⟩,⟨Z1499,(R (R Z5153 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2355,(R Z6080 u70 70),Z2355,Z2355⟩,⟨Z3194,Z7147,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z746 79),Z4504,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1815 u100 100),Z5297,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2549 49),Z6264,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R (R Z7289 u82 82) u110 110),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3704,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R u22 Z1078 22) 24),Z4782,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2122,Z5739,Z2122,Z2122⟩,⟨(R u127 Z2841 127),Z6668,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3886,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R Z5015 u36 36) u100 100),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2245,Z5882,Z2245,Z2245⟩,⟨(R u127 Z3049 127),(R Z6969 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u92 Z611 92),Z4210,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u90 Z1533 90),Z5189,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6125,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3228 u110 110),(R Z7185 u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z765 15),Z4551,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1951 102),Z5443,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2621 113),Z6424,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3437,Z7437,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3746,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u22 Z1094 22),Z4852,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2146,(R (R Z5769 u36 36) u100 100),Z2146,Z2146⟩,⟨Z2897,(R Z6713 u70 70),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z452 65),Z4008,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,Z5053,Z1393,Z1393⟩,⟨Z2275,Z5991,Z2275,Z2275⟩,⟨(R Z3097 u28 28),(R Z7020 u70 70),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z671,(R (R Z4332 u36 36) u100 100),Z671,Z671⟩,⟨(R u92 Z1644 92),Z5246,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2503 u110 110),Z6164,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3257 127),(R Z7225 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4588 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,(R (R Z5472 u36 36) u100 100),Z2001,Z2001⟩,⟨(R Z2671 u36 36),Z6539,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3536,Z7707,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z7822,(R u65 Z22 65)⟩,⟨Z969,Z4692,Z969,Z969⟩,⟨(R (R Z2053 u36 36) u38 38),Z5604,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2719 49),(R Z6587 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3814,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1187 24),(R (R Z4911 u36 36) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2182,Z5823,Z2182,Z2182⟩,⟨(R u113 Z2955 113),(R (R Z6901 u70 70) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4098,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,Z5116,Z1447,Z1447⟩,⟨Z2318,(R Z6042 u70 70),Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z7077,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4456,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1758,(R (R Z5272 u36 36) u100 100),Z1758,Z1758⟩,⟨(R u113 Z2536 113),(R Z6216 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3296 127),(R Z7273 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4751,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2090,(R (R Z5714 u36 36) u100 100),Z2090,Z2090⟩,⟨(R u102 Z2791 102),Z6628,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3866,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1207 24),(R (R Z4956 u36 36) u100 100),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2217,Z5852,Z2217,Z2217⟩,⟨Z3002,(R Z6929 u70 70),Z3002,Z3002⟩⟩,⟨⟨Z580,Z4160,Z580,Z580⟩,⟨Z1504,Z5166,Z1504,Z1504⟩,⟨Z2364,(R (R Z6088 u70 70) u110 110),Z2364,Z2364⟩,⟨Z3199,(R Z7159 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z751 79),Z4526,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1886,Z5308,Z1886,Z1886⟩,⟨(R u113 Z2569 113),(R Z6280 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3352,Z7350,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1082 22),(R (R Z4803 u36 36) u100 100),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2134,Z5746,Z2134,Z2134⟩,⟨(R u127 Z2850 127),Z6679,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z3978,Z406,Z406⟩,⟨(R u92 (R u90 Z1326 90) 92),(R (R Z5019 u36 36) u100 100),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2252,Z5918,Z2252,Z2252⟩,⟨(R u127 Z3057 127),(R Z6985 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4236,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1545 90),Z5211,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2467,Z6136,Z2467,Z2467⟩,⟨(R u63 Z3237 63),(R Z7192 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4564 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5454 u36 36) u100 100),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u113 Z2632 113),Z6444,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,Z7452,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z178,Z3759,Z178,Z178⟩,⟨(R u24 Z1130 24),(R (R Z4861 u36 36) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2150,(R (R Z5774 u36 36) u100 100),Z2150,Z2150⟩,⟨(R Z2907 u88 88),(R Z6729 u70 70),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z470,Z4024,Z470,Z470⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5062,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2287,Z5999,Z2287,Z2287⟩,⟨(R u92 Z3112 92),(R Z7029 u70 70),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z686,Z4352,Z686,Z686⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5253,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),(R Z6176 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3262 127),(R Z7241 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4634,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,Z5493,Z2015,Z2015⟩,⟨Z2680,Z6548,Z2680,Z2680⟩,⟨Z3560,Z7730,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,Z7836,(R u65 Z26 65)⟩,⟨Z974,Z4710,Z974,Z974⟩,⟨(R u102 Z2059 102),(R (R Z5614 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2732 113),Z6600,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3830,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u24 Z1191 24),Z4920,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2186,Z5827,Z2186,Z2186⟩,⟨Z2965,(R (R Z6907 u70 70) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z4116,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,Z5140,Z1478,Z1478⟩,⟨(R Z2343 u110 110),(R Z6063 u70 70),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3163 127),Z7120,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4472,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1786 u36 36),(R (R Z5276 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2541,(R Z6224 u82 82),Z2541,Z2541⟩,⟨(R u127 Z3300 127),(R Z7277 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1063,Z4769,Z1063,Z1063⟩,⟨Z2107,Z5726,Z2107,Z2107⟩,⟨Z2806,(R Z6640 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u24 Z365 24),Z3875,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1257 u26 26),Z4963,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2229,Z5858,Z2229,Z2229⟩,⟨(R u90 Z3010 90),(R Z6937 u70 70),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z590 u28 28),Z4176,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u22 Z1514 22),Z5173,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2401,(R Z6095 u70 70),Z2401,Z2401⟩,⟨Z3212,Z7166,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z757 79),Z4536,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1894 u38 38),Z5312,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2575 113),Z6316,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,Z7378,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3726,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1086 22),Z4811,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2138,(R (R Z5761 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u24 Z2866 24),(R Z6691 u110 110),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u1 Z423 1),Z3983,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5037,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2261,(R Z5955 u70 70),Z2261,Z2261⟩,⟨Z3071,(R Z6989 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),Z4250,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5218,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2475,Z6147,Z2475,Z2475⟩,⟨(R u127 Z3248 127),(R (R Z7198 u82 82) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z4572 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),Z5461,(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u113 Z2636 113),Z6500,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,(R Z7479 u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3763,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1167,(R (R Z4865 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2154,(R (R Z5778 u36 36) u100 100),Z2154,Z2154⟩,⟨(R Z2911 u88 88),(R Z6753 u82 82),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z483 u26 26),Z4036,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 Z1430 92),Z5069,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2292 u100 100),Z6011,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u92 Z3117 92),(R Z7036 u70 70),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z691,Z4360,Z691,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5258 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6191 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z7245 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z925,Z4644,Z925,Z925⟩,⟨Z2024,Z5499,Z2024,Z2024⟩,⟨Z2691,(R Z6556 u110 110),Z2691,Z2691⟩,⟨Z3578,Z7758,Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26922 ok26922)
