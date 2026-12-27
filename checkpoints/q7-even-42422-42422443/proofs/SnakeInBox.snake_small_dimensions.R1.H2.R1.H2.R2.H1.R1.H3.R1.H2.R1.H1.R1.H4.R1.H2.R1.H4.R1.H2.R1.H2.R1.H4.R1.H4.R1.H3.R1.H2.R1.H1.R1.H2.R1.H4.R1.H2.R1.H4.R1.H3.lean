import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s30742 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 1062952873400762428) (lf 57349)) (node (lf 11342749829) (lf 7084306408210998558736) (lf 11342749829) (lf 11342749829)) (node (lf 50033081294923) (lf 9298140893534214635566) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573168874) (lf 122609640030278) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5033271307) (lf 927848735286345744) (lf 5033271307) (lf 5033271307)) (node (lf 7315365925) (lf 6198808653873847435288) (lf 7315365925) (lf 7315365925)) (node (lf 7852433491) (lf 1135023662652096588) (lf 7852433491) (lf 7852433491)) (node (lf 9298276040563618513108) (lf 801717704183922700) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981046451145187332) (lf 819750800632234030) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16443220133) (lf 9298086838244058185752) (lf 16443220133) (lf 16443220133)) (node (lf 53332555817045) (lf 860278797688422412) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104127525053) (lf 846758098504220692) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730843) (lf 123158389325900) (lf 121508719730843) (lf 121508719730843)) (node (lf 7010609527555859234970) (lf 9297942731852075089960) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892515) (lf 122606687125542) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 828753597881057318) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3260771) (lf 129749620408388) (lf 1597575)) (node (lf 8486322021408760414342) (lf 8264925050528321617936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551710733) (lf 9150666024534118629430) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040714415) (lf 120959097700444) (lf 16040714415) (lf 16040714415))) (node (node (lf 5167620109) (lf 878301993096364056) (lf 5167620109) (lf 5167620109)) (node (lf 532527) (lf 7084306412609045069848) (lf 532527) (lf 532527)) (node (lf 64327672045589) (lf 7896161339924160348238) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440393785) (lf 846753702739410956) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10268893319) (lf 1008913530592428078) (lf 10268893319) (lf 10268893319)) (node (lf 101717107859607) (lf 9150593950447406153752) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556749) (lf 860277698713649172) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056415) (lf 6936723459416915230756) (lf 2056415) (lf 2056415))) (node (node (lf 86441664369572614215221262) (lf 1117009268907638868) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12953559227) (lf 9298023796645367906344) (lf 12953559227) (lf 12953559227)) (node (lf 7852564549) (lf 122606955577386) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 846770193132126250) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3309941) (lf 8707809069770579001418) (lf 10000375941)) (node (lf 12416524453) (lf 7822284257551779889168) (lf 12416524453) (lf 12416524453)) (node (lf 1071978770998050958) (lf 9298276008120105762874) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 7748299120674179547148) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 1116999920173121560) (lf 11745239183) (lf 11745239183)) (node (lf 7583834153) (lf 9150368770466037219352) (lf 7583834153) (lf 7583834153)) (node (lf 5839052823) (lf 9150566961834990714964) (lf 5839052823) (lf 5839052823)) (node (lf 8389615675) (lf 9002920912068589207564) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805780629) (lf 107214866579514) (lf 10805780629) (lf 10805780629)) (node (lf 66524816023593) (lf 9297996768450533867548) (lf 66524816023593) (lf 66524816023593)) (node (lf 9298167940976811344028) (lf 860278799299035172) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8657969249) (lf 9002812838871671652388) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830097) (lf 1117015863829921888) (lf 2214830097) (lf 2214830097)) (node (lf 1564859) (lf 8855419032465845207080) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 1099000916571226162) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375425) (lf 8707709977384637136946) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1253511) (lf 3539327) (lf 1253511) (lf 1253511)) (node (lf 499755) (lf 8265096187314162008080) (lf 499755) (lf 499755)) (node (lf 102158438002440724053245970) (lf 9298122889031309770816) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 8707601870102859120652) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82814444134824463330082835) (lf 1080953531236483100) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12416606373) (lf 8043645190834743672856) (lf 12416606373) (lf 12416606373)) (node (lf 1549304248956272724) (lf 9150666044325327929434) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 114852675792889672658419804) (lf 6789167512429386874900) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373275) (lf 981890282822516800) (lf 14698373275) (lf 14698373275)) (node (lf 12416524441) (lf 8043744272225569259548) (lf 12416524441) (lf 12416524441)) (node (lf 843877) (lf 1004418176631062564) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 1062939679261229092) (lf 3219847) (lf 3219847))) (node (node (lf 12953329809) (lf 7895891089861657165840) (lf 12953329809) (lf 12953329809)) (node (lf 581699) (lf 8265006131814288850990) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 1004423675799896124) (lf 16040943819) (lf 16040943819)) (node (lf 3260747) (lf 9002857885863061717048) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 90119) (lf 3539291) (lf 1098981670956613692) (lf 90119)) (node (lf 1368103) (lf 7895963147455695224848) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 9150666020136072118318) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 129757338239046) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 1008895936393117712) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 7084252369413516525592) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 1117010363385823308) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 6936804511016068513804) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537345173) (lf 878307492130979886) (lf 10537345173) (lf 10537345173)) (node (lf 1098981675520901284) (lf 8855392002071987912728) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 51133398294605) (lf 1004406080392364044) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445872513899808129212) (lf 8707709960891962720276) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572181645) (lf 138551552344140) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227823600260169882) (lf 9150404808059149271080) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 1004423674323501094) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 8707854085975643488294) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3211625) (lf 1062960569982206020) (lf 1335443)) (node (lf 31338833174565) (lf 6863008529720864587792) (lf 31338833174565) (lf 31338833174565)) (node (lf 59929625468941) (lf 9150449853951027707962) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194665) (lf 129749620686911) (lf 7584194665) (lf 7584194665))) (node (node (lf 702640716170477700) (lf 89620398833688) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154452497) (lf 8855193843688383250456) (lf 3154452497) (lf 3154452497)) (node (lf 134704470319253) (lf 8855401038958056620110) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528306077753) (lf 909804095509397516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 1116999921649516590) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 9298275989428408090648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890978005) (lf 1004396185324437524) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023615) (lf 6789167521225479897124) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 1008923977362178134) (lf 1564833) (lf 1564833)) (node (lf 16980091067) (lf 1116985074618302504) (lf 16980091067) (lf 16980091067)) (node (lf 15906676901) (lf 122606955855914) (lf 15906676901) (lf 15906676901)) (node (lf 3309875) (lf 9002857878166480322602) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 9003074068540780544074) (lf 2617368583)) (node (lf 3959775243) (lf 8855301925681393827856) (lf 3959775243) (lf 3959775243)) (node (lf 16175079631) (lf 1080969471202000960) (lf 16175079631) (lf 16175079631)) (node (lf 16846315699) (lf 9002677717688710758412) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 878301993364799516) (lf 13892968591) (lf 13892968591)) (node (lf 32439284424723) (lf 8264961083723387158552) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553951382) (lf 9298239993616737894484) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980598971) (lf 8707854071681992327180) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378259) (lf 1008913531397734458) (lf 1946378259) (lf 1946378259)) (node (lf 12953526455) (lf 9150449837458353291292) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 860285396368900132) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 9002839860469435924516) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346521) (lf 1117024662070427760) (lf 4362346521) (lf 4362346521)) (node (lf 4362575929) (lf 9150666016837537234984) (lf 4362575929) (lf 4362575929)) (node (lf 13282196226605860044840) (lf 1004413779926663224) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3522881) (lf 909824986230341682) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1187973) (lf 734172510832263184) (lf 1187973) (lf 1187973)) (node (lf 2885984269) (lf 8265105194513416765456) (lf 2885984269) (lf 2885984269)) (node (lf 118211795902611) (lf 9150593972437638709312) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549875) (lf 8707610877302113878028) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161191059) (lf 1135014318951071772) (lf 14161191059) (lf 14161191059)) (node (lf 12685041813) (lf 9298023787849274884120) (lf 12685041813) (lf 12685041813)) (node (lf 50033349713947) (lf 9298240000213807661152) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852565098911132447113276) (lf 8117333085738890510356) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 33537051025421) (lf 1080969474624847936) (lf 33537051025421) (lf 33537051025421)) (node (lf 136902151184553) (lf 8265123215508996046876) (lf 136902151184553) (lf 136902151184553)) (node (lf 942183) (lf 122606553202724) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 1098968476817080356) (lf 3326211) (lf 3326211))) (node (node (lf 303139) (lf 9297843639466133225488) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 1008901980485681198) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 1062972120223285308) (lf 1941613) (lf 1941613)) (node (lf 3359055) (lf 990893079265853496) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 8707773033276978577468) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 9297915697060171284496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053955576127045770) (lf 8265006136212335362102) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194347) (lf 122609103339594) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 1116999919636250640) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 8043483061248158040088) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241820741) (lf 1117012562409111628) (lf 6241820741) (lf 6241820741)) (node (lf 16712130743) (lf 828739304229896204) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 927848737299611694) (lf 10537312389) (lf 10537312389)) (node (lf 1098981675520786580) (lf 8265105198911463276568) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 51133398229021) (lf 1004413776973873164) (lf 51133398229021) (lf 51133398229021)) (node (lf 115457138689183988937637950) (lf 1098959680724041748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117288054694580748428) (lf 1008919579315667022) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311931) (lf 864783492532666408) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1062972118746890278) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 828755794488393770) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 1098993765584617540) (lf 2483134469)) (node (lf 57728185999399) (lf 8855256889685120040976) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285601103884) (lf 8855401027962940342330) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 140753663541484) (lf 134153237332072) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 85771571798148) (lf 954870333587488792) (lf 85771571798148) (lf 85771571798148)) (node (lf 7583686673) (lf 7084333434206809341976) (lf 7583686673) (lf 7583686673)) (node (lf 1098999269653364884) (lf 9150666037728258162766) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140754200477940) (lf 1098955282677530636) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 7896026202252887867526) (lf 107214598144054) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 8855193845887406506012) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 122605479165972) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105473) (lf 765702103586127908) (lf 2105473) (lf 2105473))) (node (node (lf 1564827) (lf 1117010368419266646) (lf 1564827) (lf 1564827)) (node (lf 139101174472861) (lf 8855364989270316662824) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274567) (lf 1004406082942500914) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 828760192534904882) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1171591) (lf 3506557) (lf 9003074078436385194076) (lf 1171591)) (node (lf 129204361715851) (lf 963849490866470928) (lf 129204361715851) (lf 129204361715851)) (node (lf 1843345) (lf 8855365002464456196160) (lf 1843345) (lf 1843345)) (node (lf 68727597867123) (lf 6789140486433576091660) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805715085) (lf 878307490923020316) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 837753098675372056) (lf 12550856883) (lf 12550856883)) (node (lf 5839167513) (lf 9150566962934502342742) (lf 5839167513) (lf 5839167513)) (node (lf 2072701) (lf 9003074034455920082956) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 1135014320964337722) (lf 10537361555) (lf 10537361555)) (node (lf 106115288719529) (lf 1008892084881031196) (lf 106115288719529) (lf 106115288719529)) (node (lf 778319) (lf 1004406082002976804) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 8117414159328276348964) (lf 17249018081) (lf 17249018081))) (node (node (lf 6510092321) (lf 5756068777307456864272) (lf 6510092321) (lf 6510092321)) (node (lf 141300197728417) (lf 7084387489496965791790) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315742763) (lf 1062954527768805432) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 9002956961756329164850) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253521) (lf 783715955024183312) (lf 1253521) (lf 1253521)) (node (lf 7315218445) (lf 8855419019271705673744) (lf 7315218445) (lf 7315218445)) (node (lf 8929206034056162730178) (lf 9298276011418640646208) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980582645) (lf 7748398199865981878284) (lf 16980582645) (lf 16980582645))) (node (node (lf 7748434236364146507923) (lf 878307491728326696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443138197) (lf 1008889885857775640) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825607806998102042) (lf 122606687084582) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067180221) (lf 6789203541226405904404) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85835946946058649289785356) (lf 1135012670153392192) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064487979) (lf 9298275991627431346204) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1099000915631702052) (lf 1892581) (lf 1892581)) (node (lf 3391763) (lf 1062939679261524004) (lf 3391763) (lf 3391763))) (node (node (lf 1351843) (lf 7822122127965194256400) (lf 1351843) (lf 1351843)) (node (lf 11953940561512599404548) (lf 9150512897748741242926) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584194637) (lf 122609640030276) (lf 7584194637) (lf 7584194637)) (node (lf 3539279) (lf 8707854095871248138296) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1062952873401057340) (lf 1597573)) (node (lf 127005875364007) (lf 783705505100316688) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710789) (lf 1008906378532192310) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 122609640210514) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 878287699444989976) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 9297861658262689251352) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704818709) (lf 1135030259721961548) (lf 5704818709) (lf 5704818709)) (node (lf 16577781943) (lf 846753700457709580) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 963877534318641198) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 8265123213309972791320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767837) (lf 1062926485121654796) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105567) (lf 9002956945263654748180) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615890572) (lf 963886881576763476) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362575901) (lf 8043645199630836695080) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 860290894329774122) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 828755796904312874) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3506545) (lf 1099008059235991620) (lf 4630814725)) (node (lf 7046897705) (lf 8855274904083629555728) (lf 7046897705) (lf 7046897705)) (node (lf 12322920488879339946054) (lf 9298140900131284402234) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679219) (lf 6272559594774731063308) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723147) (lf 1008895936929988632) (lf 5301723147) (lf 5301723147)) (node (lf 532497) (lf 7895990173451506008088) (lf 532497) (lf 532497)) (node (lf 5839151175) (lf 8855401042256591503444) (lf 5839151175) (lf 5839151175)) (node (lf 140754200477880) (lf 1062926485121712140) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3825410069) (lf 1080971125167358006) (lf 3825410069) (lf 3825410069)) (node (lf 31339772715033) (lf 8264925057125391384604) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218653) (lf 1004423673115541524) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067521) (lf 801730898189238308) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826959) (lf 1117012567442522202) (lf 1826959) (lf 1826959)) (node (lf 516155) (lf 9150539916047970631720) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 1004418177570586674) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 9002839868166017318962) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 1053937981793255562) (lf 7896134284241535614992) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 9150539929242110165056) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 7453223273088327909388) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422724115) (lf 963877533110681628) (lf 3422724115) (lf 3422724115)) (node (lf 16308986035) (lf 9150422813661565763608) (lf 16308986035) (lf 16308986035)) (node (lf 8120967253) (lf 9150666042126304673878) (lf 8120967253) (lf 8120967253)) (node (lf 68727329366109) (lf 7748371182666264117268) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 927848738507571264) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297241) (lf 9150512887853136592924) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827023) (lf 122606552924196) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 90164651655204) (lf 17248821441) (lf 17248821441))) (node (node (lf 15100813469) (lf 6862873421732043227152) (lf 15100813469) (lf 15100813469)) (node (lf 1153027620231151776) (lf 7600923345159537033262) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040960235) (lf 103358791147580) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 7748479288848530505784) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 878304191582781456) (lf 1138699) (lf 1138699)) (node (lf 499725) (lf 9298167898639304491024) (lf 499725) (lf 499725)) (node (lf 8929206034056095482002) (lf 981901273039798348) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461525) (lf 9002776796880513089548) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 83418980732527781374738436) (lf 1008913530189774888) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416491669) (lf 7822347312344609701912) (lf 12416491669) (lf 12416491669)) (node (lf 9224371956933029675162) (lf 14966128703) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653501) (lf 7748434233061047418900) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663780156267462668) (lf 116561319460940) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399583387) (lf 8043564134837543878696) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 1004400584578973734) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 6936741474914936373286) (lf 3326229) (lf 3326229))) (node (node (lf 1351717) (lf 9297861653864642740240) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511682) (lf 8265105211006091182126) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091621) (lf 129755190755396) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293523) (lf 909830483788464188) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 1098981670956597308) (lf 155653)) (node (lf 15369314469) (lf 756683907336044560) (lf 15369314469) (lf 15369314469)) (node (lf 58829174317131) (lf 8855446057362144362542) (lf 58829174317131) (lf 58829174317131)) (node (lf 138554371817700) (lf 122610311200838) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 2885804043) (lf 954870333050617872) (lf 2885804043) (lf 2885804043)) (node (lf 7315169293) (lf 6420169582758764707864) (lf 7315169293) (lf 7315169293)) (node (lf 5704933397) (lf 981902372551442508) (lf 5704933397) (lf 5704933397)) (node (lf 2023543) (lf 7748434228663000907788) (lf 2023543) (lf 2023543))) (node (node (lf 10268876947) (lf 878301994572759086) (lf 10268876947) (lf 10268876947)) (node (lf 16443220117) (lf 7896161310237346398232) (lf 16443220117) (lf 16443220117)) (node (lf 53332555817037) (lf 1004393985764278284) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445872513900345131228) (lf 7748479269057321205780) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914654638229) (lf 131954482479180) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029098) (lf 7084369471799921393704) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 122606687141926) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 8707691956389057855526) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3309923) (lf 134148203790404) (lf 1204363)) (node (lf 8486322024707295297670) (lf 8855220860888101011472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625468997) (lf 864793388137316410) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855513644349823500462) (lf 122610311299164) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81000833945388945089052676) (lf 878304192119652376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 385041) (lf 7822176175558769311768) (lf 385041) (lf 385041)) (node (lf 64327135043605) (lf 9150539936938691559502) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147497) (lf 8707709956493916209164) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282175639) (lf 1080959579020197934) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669479) (lf 9298167903037351002136) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995575837) (lf 1004392886789505044) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056383) (lf 747687702660694052) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 1135023667417153620) (lf 1319067) (lf 1319067)) (node (lf 106115557187741) (lf 963862685006004264) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564517) (lf 1004413778987139114) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 7453331375972059414570) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 9002956974950468698186) (lf 11074117765)) (node (lf 101166412513444) (lf 7896071233846752313360) (lf 101166412513444) (lf 101166412513444)) (node (lf 1843407) (lf 963875879145537600) (lf 1843407) (lf 1843407)) (node (lf 16846332147) (lf 8117234002149041668108) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 1135014318682636312) (lf 13892722831) (lf 13892722831)) (node (lf 7583637521) (lf 9297942723055982067736) (lf 7583637521) (lf 7583637521)) (node (lf 7986667543) (lf 8855446078252865290324) (lf 7986667543) (lf 7986667543)) (node (lf 8255332443) (lf 8117513225325939146764) (lf 8255332443) (lf 8255332443))) (node (node (lf 12416393365) (lf 954870335869190202) (lf 12416393365) (lf 12416393365)) (node (lf 66524816023577) (lf 864776895462899740) (lf 66524816023577) (lf 66524816023577)) (node (lf 1135030266232520860) (lf 1004393987374891044) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969217) (lf 6936804524210208047140) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346525) (lf 1117015865977405536) (lf 4362346525) (lf 4362346525)) (node (lf 1564855) (lf 8855446054063609479208) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820840) (lf 1004406083345154104) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408193) (lf 97861233049650) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1384583) (lf 95668450910254) (lf 1384583) (lf 1384583)) (node (lf 352269) (lf 8855391997673941401616) (lf 352269) (lf 352269)) (node (lf 102158438020455122562727954) (lf 8265123235300205346880) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905641320661) (lf 9002749775282748817420) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10134659219) (lf 1080971123422527516) (lf 10134659219) (lf 10134659219)) (node (lf 12416606357) (lf 8265006119719660945432) (lf 12416606357) (lf 12416606357)) (node (lf 1794139) (lf 9298239996915272777818) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 6936741465019331723284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8043618171440365453450) (lf 981891934036115520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622825) (lf 8265105201110486532124) (lf 16711622825) (lf 16711622825)) (node (lf 876645) (lf 990896932388569124) (lf 876645) (lf 876645)) (node (lf 3260675) (lf 909817289648947236) (lf 3260675) (lf 3260675))) (node (node (lf 15100813457) (lf 8264825971336519286800) (lf 15100813457) (lf 15100813457)) (node (lf 614467) (lf 8855301942174068244526) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 122608163815484) (lf 16040943787) (lf 16040943787)) (node (lf 3375437) (lf 909828284765208632) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 7748542341442337062972) (lf 155655)) (node (lf 30239321546759) (lf 8264898028930557345808) (lf 30239321546759) (lf 30239321546759)) (node (lf 99740291233316286277107722) (lf 9298239972726016966702) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 134155384815686) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 1008913528579162128) (lf 11476770955) (lf 11476770955)) (node (lf 3154468903) (lf 702645109854011416) (lf 3154468903) (lf 3154468903)) (node (lf 64327135158341) (lf 1135024762163740748) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 828739301813977100) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108525703317) (lf 95668450983982) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098981675520901268) (lf 9150539907251877609496) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 68725718605909) (lf 122604942295052) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 945837291111743508) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730837) (lf 954876383787122766) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548349) (lf 7084387486198430908456) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 105014501376038) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 1062940778773151782) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3260777) (lf 1098989367538040900) (lf 1597587)) (node (lf 57727112241189) (lf 7084369458605781860368) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285601153092) (lf 1008908577555447866) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13577380161132323242088) (lf 129755190755432) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 79174300680324) (lf 107212584878104) (lf 79174300680324) (lf 79174300680324)) (node (lf 7583686697) (lf 9150341748868272947224) (lf 7583686697) (lf 7583686697)) (node (lf 134705007206549) (lf 9150548944137946316878) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131065) (lf 945832893065232396) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282159239) (lf 1135002774548742190) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 6420223628153316507676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 1004400583371014164) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958111) (lf 6936741473815424745508) (lf 1958111) (lf 1958111))) (node (node (lf 1826977) (lf 1080981571400237142) (lf 1826977) (lf 1826977)) (node (lf 139100906021021) (lf 1134999473396219944) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547813) (lf 1062972119015325738) (lf 16443547813) (lf 16443547813)) (node (lf 3326259) (lf 8707854088174666743850) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764852231) (lf 3375485) (lf 9003002015344788996178) (lf 4764852231)) (node (lf 7181131819) (lf 9150449830861283524624) (lf 7181131819) (lf 7181131819)) (node (lf 15101190289) (lf 1135012667535753280) (lf 15101190289) (lf 15101190289)) (node (lf 16309182643) (lf 6125057699778824273932) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 837759151358033948) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 63225878470707) (lf 8855256894083166552088) (lf 63225878470707) (lf 63225878470707)) (node (lf 135254830145686) (lf 9298276022413756923988) (lf 135254830145686) (lf 135254830145686)) (node (lf 16846315739) (lf 9003001976861882023948) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 1080966176089964602) (lf 3959660571) (lf 3959660571)) (node (lf 12416639145) (lf 954848888547278876) (lf 12416639145) (lf 12416639145)) (node (lf 794719) (lf 1004400584444756004) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 846766894463025188) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830169) (lf 1135039058432458864) (lf 6509830169) (lf 6509830169)) (node (lf 96718788228421268288241696) (lf 9298239969427482083368) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860028456) (lf 1004418177973239864) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3547567) (lf 1098976173398474802) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 878287698908119056) (lf 1253509) (lf 1253509)) (node (lf 7315218469) (lf 8855401004873196158992) (lf 7315218469) (lf 7315218469)) (node (lf 133605361361107) (lf 9298167925027583557696) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662549) (lf 6789167508031340363788) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013723795) (lf 783718705078321192) (lf 12013723795) (lf 12013723795)) (node (lf 16443220147) (lf 954846689524023320) (lf 16443220147) (lf 16443220147)) (node (lf 104575551798932480008470554) (lf 9298276029010826690656) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792886373586534460) (lf 765693307493105684) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 1080971125838446656) (lf 33537050976269) (lf 33537050976269)) (node (lf 136902151184537) (lf 8855446047466539712540) (lf 136902151184537) (lf 136902151184537)) (node (lf 942187) (lf 1062954526426628132) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 7748542328248197529636) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 6198808649475800924176) (lf 319523) (lf 319523)) (node (lf 55531042086981) (lf 1080959575597350958) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389501035) (lf 1099000917242314812) (lf 8389501035) (lf 8389501035)) (node (lf 3408207) (lf 8707773031077955321912) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 8117513251714218213436) (lf 1138821)) (node (lf 100617059377319) (lf 6715398548333900709904) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 8855301946572114755638) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194343) (lf 1062972121162809418) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 1134996725959720976) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 8264843990133075312664) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852499029) (lf 1135026961187029068) (lf 7852499029) (lf 7852499029)) (node (lf 16577880279) (lf 8707691942095406694412) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295474325) (lf 954858789453594670) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 8855401009271242670104) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 1004418175020449804) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 7748542319452104507412) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939732) (lf 1080977173353726030) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094124061) (lf 7600923341861002149928) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 1098983323579875366) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 828755794622611498) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 1062970465587003460) (lf 4630618117)) (node (lf 3825541157) (lf 9150404794865009737744) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 9150548933142830039098) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 134155384815720) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 963859940656201752) (lf 1171471) (lf 1171471)) (node (lf 532521) (lf 783709903146827800) (lf 532521) (lf 532521)) (node (lf 134154714497172) (lf 9298276019115222040654) (lf 134154714497172) (lf 134154714497172)) (node (lf 1153058410315284664) (lf 909804095509413900) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1253401) (lf 954870335600754742) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 9150341751067296202780) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766813) (lf 122605479182356) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 8707628904894762926116) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 1135024766928781398) (lf 1826971) (lf 1826971)) (node (lf 16980091037) (lf 7896161319033439420456) (lf 16980091037) (lf 16980091037)) (node (lf 7047274535) (lf 122607492431922) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 828760192669122610) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3539325) (lf 1099008059235991656) (lf 1237127)) (node (lf 129205167022219) (lf 1008885487811264528) (lf 129205167022219) (lf 129205167022219)) (node (lf 1974417) (lf 7896161332227578953792) (lf 1974417) (lf 1974417)) (node (lf 68727329415253) (lf 6936714439023520940044) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1187981) (lf 107212853313564) (lf 1187981) (lf 1187981)) (node (lf 12282388627) (lf 7822257240352062128152) (lf 12282388627) (lf 12282388627)) (node (lf 8120967255) (lf 9298140915524447191126) (lf 8120967255) (lf 8120967255)) (node (lf 68727732084829) (lf 6567779561946705330196) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537361547) (lf 105564055633984) (lf 10537361547) (lf 10537361547)) (node (lf 106115288719513) (lf 1080949679992700956) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843423) (lf 105014366863396) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 846766896878944292) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805813401) (lf 6198790635077291409424) (lf 10805813401) (lf 10805813401)) (node (lf 869299194305118368) (lf 8264979110216524578862) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449960523) (lf 1062972119954849848) (lf 7449960523) (lf 7449960523)) (node (lf 3260741) (lf 846777889579302968) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384593) (lf 878297594512916496) (lf 1384593) (lf 1384593)) (node (lf 499749) (lf 9150566924451595370512) (lf 499749) (lf 499749)) (node (lf 8043744303020015894674) (lf 954876376337989708) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641205973) (lf 8117333081340843999244) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220629) (lf 107213658619944) (lf 1220629) (lf 1220629)) (node (lf 12685090981) (lf 1080947480969445400) (lf 12685090981) (lf 12685090981)) (node (lf 138003542139091) (lf 122606955520042) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067049149) (lf 6936777493816350752788) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127537679366701088780) (lf 1135014321366990912) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 94905178124558541550665754) (lf 6862972514117985091624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 860280998456541222) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 1098968476817358884) (lf 3178773) (lf 3178773))) (node (node (lf 1368227) (lf 8264843985735028801552) (lf 1368227) (lf 1368227)) (node (lf 11953940565910645915652) (lf 8265096203806836424750) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389501005) (lf 122610311200836) (lf 8389501005) (lf 8389501005)) (node (lf 3162451) (lf 1062950674377801784) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1098981670956892220) (lf 1138823)) (node (lf 6715398561535624495238) (lf 7600842263873569800208) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 42336231399437) (lf 9150539923744552026166) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 1062972121699680338) (lf 16040943791) (lf 16040943791))) (node (node (lf 1946296333) (lf 878294296514854936) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664227982) (lf 6420223625954293252120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433429) (lf 1117024657037197388) (lf 7852433429) (lf 7852433429)) (node (lf 16577650871) (lf 7453331359479384997900) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 981880387217866798) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 9150566928849641881624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057741) (lf 1062926485121916940) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105535) (lf 8707854076080038838292) (lf 2105535) (lf 2105535))) (node (node (lf 270363) (lf 981901280086278228) (lf 270363) (lf 270363)) (node (lf 8389140541) (lf 8265006128515753967656) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 1004406082405629994) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 8707691958588081111082) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3178869) (lf 1062960569982206022) (lf 1155205)) (node (lf 101716168335525) (lf 9150422809263519252496) (lf 101716168335525) (lf 101716168335525)) (node (lf 12322848423038629232654) (lf 8855446063959214129210) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986896979) (lf 6789068428839538032652) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301723143) (lf 1008913529116033048) (lf 5301723143) (lf 5301723143)) (node (lf 925761) (lf 8043564126041450856472) (lf 925761) (lf 925761)) (node (lf 7986667603) (lf 9150548947436481200212) (lf 7986667603) (lf 7986667603)) (node (lf 140754200461496) (lf 7748542315054057996300) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10330428900450345598996) (lf 1116999922186387510) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136297) (lf 8855220867485170778140) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053717661) (lf 122605479460884) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034801) (lf 801730898323456036) (lf 8658034801) (lf 8658034801))) (node (node (lf 8191210140627507527822) (lf 1135026965952036954) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 516151) (lf 8043744278822639026216) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 1004423675128807474) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 846774591044419634) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10268844167) (lf 3441023) (lf 10268844167) (lf 10268844167)) (node (lf 1053944578863022218) (lf 8265069165716397735952) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 8043744292016778559552) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272316500) (lf 7748371178268217606156) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5570207763) (lf 981891931620196380) (lf 5570207763) (lf 5570207763)) (node (lf 102816619585683) (lf 864774696439644184) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510256153) (lf 9298276023513268551766) (lf 6510256153) (lf 6510256153)) (node (lf 68727329366077) (lf 8707601874500905631764) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111123) (lf 954868685058244672) (lf 14698111123) (lf 14698111123)) (node (lf 12953526441) (lf 8043735265026314502172) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 909832139095752740) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 909817289648930852) (lf 3162371) (lf 3162371))) (node (node (lf 10805780625) (lf 7084234350616960499728) (lf 10805780625) (lf 10805780625)) (node (lf 1153027620231119008) (lf 7822284274044454305838) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846266603) (lf 122608163536956) (lf 16846266603) (lf 16846266603)) (node (lf 3211591) (lf 8117414170323392626744) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006739467) (lf 864780748316999696) (lf 1006739467) (lf 1006739467)) (node (lf 892989) (lf 9150666003643397701648) (lf 892989) (lf 892989)) (node (lf 1744981) (lf 1008922871206674508) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 6789203536828359393292) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981046451145187346) (lf 1080956280485314600) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16443187365) (lf 7896134288639582126104) (lf 16443187365) (lf 16443187365)) (node (lf 9224371956933029609626) (lf 1004384090159480844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527069) (lf 6936804515414115024916) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736230924) (lf 117653516156963) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001394393259) (lf 8264925063722461151272) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 860288695038050342) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 8707628905994274553894) (lf 3408153) (lf 3408153))) (node (node (lf 2751766533) (lf 6420223621556246741008) (lf 2751766533) (lf 2751766533)) (node (lf 12027736546106338197510) (lf 8265123225404600696878) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135039063399416036) (lf 129757338239044) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342675) (lf 945859281344299068) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 909830483788480572) (lf 286725)) (node (lf 15369281669) (lf 7600815242275805528080) (lf 15369281669) (lf 15369281669)) (node (lf 58829979639883) (lf 9150593962542034059310) (lf 58829979639883) (lf 58829979639883)) (node (lf 138554573168868) (lf 14966128710) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5033517067) (lf 963877532305375248) (lf 5033517067) (lf 5033517067)) (node (lf 7315365901) (lf 6715317487938654404632) (lf 7315365901) (lf 7315365901)) (node (lf 51132995625029) (lf 1008923970718318668) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 8707664920497642422284) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 837765199141748782) (lf 10537312403) (lf 10537312403)) (node (lf 16443023509) (lf 8043735262827291246616) (lf 16443023509) (lf 16443023509)) (node (lf 68725987057755) (lf 1004400582834143244) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 8117414150532183326740) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914654638221) (lf 136352529055820) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029082) (lf 8264961092519480180776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 1004413778718703654) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 846767996390572070) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3342691) (lf 945866977925742660) (lf 1335435)) (node (lf 1384489) (lf 9150368766067990708240) (lf 1384489) (lf 1384489)) (node (lf 51132458639373) (lf 8265006138411358617658) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 1062972122370768988) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720901) (lf 864780748853870616) (lf 86321394720901) (lf 86321394720901)) (node (lf 925743) (lf 7895963151853741735960) (lf 925743) (lf 925743)) (node (lf 134705007206611) (lf 8043744299713359953998) (lf 134705007206611) (lf 134705007206611)) (node (lf 70926621122665) (lf 9002857861673805905932) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429659287) (lf 1080971124630487086) (lf 14429659287) (lf 14429659287)) (node (lf 135801968418983) (lf 9150666008041444212760) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 860278798225293332) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 747687705076613156) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 981902379597906006) (lf 1319063) (lf 1319063)) (node (lf 139101174472891) (lf 1008898681950797864) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778560549) (lf 1004418177033715754) (lf 6778560549) (lf 6778560549)) (node (lf 3391789) (lf 846770195413827626) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 990902975675990090) (lf 11074183301)) (node (lf 1400875) (lf 8043645186436697161744) (lf 1400875) (lf 1400875)) (node (lf 1974479) (lf 981890277923455040) (lf 1974479) (lf 1974479)) (node (lf 16443662547) (lf 666609717644263436) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 878294296783290396) (lf 11745222795) (lf 11745222795)) (node (lf 7583834129) (lf 7084369463003828371480) (lf 7583834129) (lf 7583834129)) (node (lf 135254830145746) (lf 9150593983432754987092) (lf 135254830145746) (lf 135254830145746)) (node (lf 8255135803) (lf 8707809035685718540300) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416458905) (lf 963877535123947578) (lf 12416458905) (lf 12416458905)) (node (lf 66524279021593) (lf 8265006121918684200988) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135028616763703452) (lf 860280998322323492) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8657838145) (lf 828752498369429540) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830173) (lf 1135030264486920288) (lf 6509830173) (lf 6509830173)) (node (lf 1564847) (lf 9150593959243499175976) (lf 1564847) (lf 1564847)) (node (lf 13282160193960349040680) (lf 122607895085112) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440961) (lf 945853783786160178) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10268844165) (lf 107215269134371) (lf 10268844165) (lf 10268844165)) (node (lf 892971) (lf 9150539902853831098384) (lf 892971) (lf 892971)) (node (lf 120410953392339) (lf 8855419045659984740416) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114419) (lf 6936723446222775697420) (lf 16712114419) (lf 16712114419))) (node (node (lf 10403094675) (lf 1116982328255512604) (lf 10403094675) (lf 10403094675)) (node (lf 16443187379) (lf 8855301930079440338968) (lf 16443187379) (lf 16443187379)) (node (lf 51133398278219) (lf 9298276025712291807322) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 765693305077186580) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 1008911880586788928) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 9150548916650155622428) (lf 16711622809) (lf 16711622809)) (node (lf 942181) (lf 1004423674189283364) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 945846087204782116) (lf 3285391) (lf 3285391))) (node (node (lf 15101075617) (lf 8855121781696298680336) (lf 15101075617) (lf 15101075617)) (node (lf 680003) (lf 9150449847353957941294) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 1062952873400721468) (lf 16846250155) (lf 16846250155)) (node (lf 3391821) (lf 945857082321043512) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286727) (lf 3375457) (lf 8117477222917199183932) (lf 286727)) (node (lf 56628540153895) (lf 8855193839290336739344) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053962173398212802) (lf 9298276001523035996206) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960527) (lf 1004418179181199434) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624254603) (lf 1080953530431176720) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 7822122132363240767512) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 1008926169741606988) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 7453313345080875483148) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876933) (lf 107214061273134) (lf 10268876933) (lf 10268876933)) (node (lf 1098979476094877844) (lf 9298113859841822457880) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 51133398294557) (lf 122604942311436) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 990873288056537108) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 963883583041880142) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362575931) (lf 8264979106917989695528) (lf 4362575931) (lf 4362575931)) (node (lf 1597603) (lf 122606687420454) (lf 1597603) (lf 1597603)) (node (lf 3408159) (lf 6789203553321033809962) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 990907372917112900) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 7822239221555506102288) (lf 3825541159) (lf 3825541159)) (node (lf 12249052438445024641036) (lf 1116994970222952506) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194349) (lf 129749620686943) (lf 16175194349) (lf 16175194349))) (node (node (lf 85771571798154) (lf 927848735823216664) (lf 85771571798154) (lf 85771571798154)) (node (lf 4362461201) (lf 9297915701458217795608) (lf 4362461201) (lf 4362461201)) (node (lf 134155184283858) (lf 8855446074954330406990) (lf 134155184283858) (lf 134155184283858)) (node (lf 8658034793) (lf 990868890010025996) (lf 8658034793) (lf 8658034793))) (node (node (lf 14429642887) (lf 1135014320159031342) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 7084306414808068325404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977949) (lf 1004403881905946644) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958079) (lf 765702101170208804) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 1117010363385823267) (lf 1269911) (lf 1269911)) (node (lf 12953559197) (lf 7896134297435675148328) (lf 12953559197) (lf 12953559197)) (node (lf 134156258156708) (lf 1099000916034355242) (lf 134156258156708) (lf 134156258156708)) (node (lf 3359031) (lf 1062942977796407338) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3391869) (lf 9003074072938827055186) (lf 4764917767)) (node (lf 102816082649227) (lf 9298023783451228373008) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174932113) (lf 7896134310629814681664) (lf 16174932113) (lf 16174932113)) (node (lf 9224480056519836713138) (lf 6272631652368769122316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 878304192388087836) (lf 1187857) (lf 1187857)) (node (lf 11289920813158002606098) (lf 9150404799263056248856) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510272597) (lf 8265123247394833252438) (lf 6510272597) (lf 6510272597)) (node (lf 16846315707) (lf 1062926485121990668) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 1080971125435793466) (lf 6107144219) (lf 6107144219)) (node (lf 12416639129) (lf 963856087936237596) (lf 12416639129) (lf 12416639129)) (node (lf 778331) (lf 860288694903832612) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 846766894597242916) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346513) (lf 1135039060579942512) (lf 4362346513) (lf 4362346513)) (node (lf 106115557171361) (lf 8264961095818015064110) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925227) (lf 1004423675531460664) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 7748542335944778924082) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1384581) (lf 756694357259911184) (lf 1384581) (lf 1384581)) (node (lf 4093992973) (lf 9150548910053085855760) (lf 4093992973) (lf 4093992973)) (node (lf 120410819158163) (lf 9150666030031676768320) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028069) (lf 6936741460621285212172) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 878301994170105896) (lf 12013756563) (lf 12013756563)) (node (lf 12013838485) (lf 963853888912982040) (lf 12013838485) (lf 12013838485)) (node (lf 104576584825608357357961242) (lf 9298276037806919712880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 8707628896098669903892) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 1116998271643877440) (lf 51129237020685) (lf 51129237020685)) (node (lf 9150449853405433495704) (lf 9150593952646429409308) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 876579) (lf 1062972118612672548) (lf 876579) (lf 876579)) (node (lf 3326221) (lf 8707773020082839044132) (lf 3326221) (lf 3326221))) (node (node (lf 352291) (lf 6420169578360718196752) (lf 352291) (lf 352291)) (node (lf 11953940565911115702338) (lf 1116988373153185838) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 68727060930637) (lf 14965850180) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457359) (lf 9002920936257845018680) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 9002956967253887303740) (lf 1204357)) (node (lf 96218610196615) (lf 6862972500923845558288) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 9150449851752004452406) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 1099000918181838922) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 1135014318145765392) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 8855139800492854706200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820693) (lf 1080987063388209228) (lf 6241820693) (lf 6241820693)) (node (lf 16577880247) (lf 9002839847275296391180) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822122132367603810436) (lf 954870335063883822) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772796967) (lf 9150548914451132366872) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555767885) (lf 1004423672578670604) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105591) (lf 8117513229723985657876) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939724) (lf 1117005970372755534) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107771) (lf 7822284270745919422504) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 1099000915765919782) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 7453313361573549899818) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 1098999263142838340) (lf 2483200005)) (node (lf 7046766629) (lf 7084387473004291375120) (lf 7046766629) (lf 7046766629)) (node (lf 61028197556295) (lf 8855419042361449857082) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255348851) (lf 1099008066416705644) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154255887) (lf 963877532842246168) (lf 3154255887) (lf 3154255887)) (node (lf 335889) (lf 7600842268271616311320) (lf 335889) (lf 335889)) (node (lf 134155184283796) (lf 8043744303011894837332) (lf 134155184283796) (lf 134155184283796)) (node (lf 1153058410315284664) (lf 945832893065248780) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910037) (lf 963877534855512118) (lf 1677910037) (lf 1677910037)) (node (lf 35737953558553) (lf 9297915703657241051164) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218709) (lf 1004413777510744084) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067569) (lf 9002776810074652622884) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 1008926176385433690) (lf 1237135) (lf 1237135)) (node (lf 1135012671898730652) (lf 8265096200508301541416) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449927751) (lf 122607492448306) (lf 7449927751) (lf 7449927751)) (node (lf 3326265) (lf 7453313365971596410930) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 837765199679471754) (lf 1080943082922934288) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16175079569) (lf 8265096213702441074752) (lf 16175079569) (lf 16175079569)) (node (lf 68727597867093) (lf 738667309266403340) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1319057) (lf 927848736091652124) (lf 1319057) (lf 1319057)) (node (lf 16308953267) (lf 8043618169236979400728) (lf 16308953267) (lf 16308953267)) (node (lf 6510272537) (lf 8855446079352376918102) (lf 6510272537) (lf 6510272537)) (node (lf 68727732084797) (lf 6936714443421567451156) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550643867) (lf 107215269232704) (lf 12550643867) (lf 12550643867)) (node (lf 136902151184567) (lf 1116978477548535836) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827035) (lf 122606552907812) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 8707709969688055742500) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805813393) (lf 6420151563962208682000) (lf 10805813393) (lf 10805813393)) (node (lf 1153027620231151800) (lf 8855274920576303972398) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8255266891) (lf 1099000916973879352) (lf 8255266891) (lf 8255266891)) (node (lf 3293509) (lf 846777889713520696) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384601) (lf 878301992559493136) (lf 1384601) (lf 1384601)) (node (lf 303117) (lf 8855446040869469945872) (lf 303117) (lf 303117)) (node (lf 8929188018558074372242) (lf 963883575726948428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712114405) (lf 765688909446594572) (lf 16712114405) (lf 16712114405))) (node (node (lf 46731190542357) (lf 954870334661230632) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685090965) (lf 1116976278525280280) (lf 12685090965) (lf 12685090965)) (node (lf 9224371956933029675210) (lf 122609103093823) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 801722102096216084) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280084) (lf 113262784528460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558541550600218) (lf 7084333443002902364200) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 1004396186532397094) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 9003074047650059616292) (lf 3277077) (lf 3277077))) (node (node (lf 1400995) (lf 8855139796094808195088) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 8855392014166615818286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016824881924623630630988) (lf 12818645060) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195219) (lf 9003074058645175894072) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 9003074060844199149628) (lf 1204359)) (node (lf 8486322024707362447522) (lf 7822203192758487072784) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59929625469003) (lf 9150566945342316298294) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911055) (lf 1098993765584617535) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143965709) (lf 783715955561054232) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 6715371531134182948888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045637) (lf 1135039055815114828) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150697582724241866934) (lf 7748479264659274694668) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 981891932828155950) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730988573316399126) (lf 9298140881439586730008) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555702301) (lf 1062972117002059788) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056439) (lf 6272640672762163413028) (lf 2056439) (lf 2056439))) (node (node (lf 221207) (lf 1008922877850550356) (lf 221207) (lf 221207)) (node (lf 68723839311901) (lf 8855301938875533361192) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 105014769516586) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 9002839863767970807850) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1220741) (lf 3195253) (lf 990907372917112902) (lf 1220741)) (node (lf 11342766245) (lf 864770298393133072) (lf 11342766245) (lf 11342766245)) (node (lf 12322920488879339945998) (lf 9150593969139103825978) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332403) (lf 6936642381429482881036) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301985295) (lf 1080971123154092056) (lf 5301985295) (lf 5301985295)) (node (lf 925713) (lf 8264925054926368129048) (lf 925713) (lf 925713)) (node (lf 5839151127) (lf 9298122900026426048596) (lf 5839151127) (lf 5839151127)) (node (lf 2056315) (lf 8117477196528920117260) (lf 2056315) (lf 2056315))) (node (node (lf 10268893333) (lf 864793393975787578) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136281) (lf 9150404801462079504412) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520916) (lf 1062972117538930708) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658034785) (lf 7453286336677250744356) (lf 8658034785) (lf 8658034785))) (node (node (lf 1318945) (lf 1080987066810892384) (lf 1318945) (lf 1318945)) (node (lf 516143) (lf 8265105207707556298792) (lf 516143) (lf 516143)) (node (lf 135255904018598) (lf 122607492726834) (lf 135255904018598) (lf 135255904018598)) (node (lf 3522875) (lf 7748479285549995622450) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11342585991) (lf 3473791) (lf 11342585991) (lf 11342585991)) (node (lf 8633913991695749628042) (lf 8855364976076177129488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 8265105220901695832128) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936101522781798484) (lf 8117306059743079727116) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570256915) (lf 1008895937198424092) (lf 5570256915) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 7822284261949826400280) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120868889) (lf 8855446081551400173658) (lf 8120868889) (lf 8120868889)) (node (lf 68727329235005) (lf 6936723450620822208532) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 954870336271843392) (lf 12550627467) (lf 12550627467)) (node (lf 12953526425) (lf 8265096193911231774748) (lf 12953526425) (lf 12953526425)) (node (lf 12987084341976450695200) (lf 1004413778584485924) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3187075) (lf 945846087204765732) (lf 3187075) (lf 3187075))) (node (node (lf 12953329817) (lf 684626313297985552) (lf 12953329817) (lf 12953329817)) (node (lf 1597507) (lf 7896071250339426730030) (lf 1597507) (lf 1597507)) (node (lf 15906726091) (lf 1004413780195098684) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 846777891995222072) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1812045835) (lf 878307490117713936) (lf 1812045835) (lf 1812045835)) (node (lf 892941) (lf 9298239956233342550032) (lf 892941) (lf 892941)) (node (lf 6241820755) (lf 1080980466318344268) (lf 6241820755) (lf 6241820755)) (node (lf 16980549845) (lf 6936777489418304241676) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182981044251920580612) (lf 1080971124227833896) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443187349) (lf 8265069170114444247064) (lf 16443187349) (lf 16443187349)) (node (lf 9224371956382669815962) (lf 860277698176778252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527037) (lf 8707691946493453205524) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386186389) (lf 117660831105100) (lf 103914386186389) (lf 103914386186389)) (node (lf 102816351084699) (lf 8855220874082240544808) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 860290894061338662) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 9002812839971183280166) (lf 3424537) (lf 3424537))) (node (node (lf 6778331173) (lf 6715371526736136437776) (lf 6778331173) (lf 6778331173)) (node (lf 12027736550504384708614) (lf 8855419035764380090414) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135039063399416036) (lf 134155384815684) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277145) (lf 990895278289092668) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 1062952873400778812) (lf 548869)) (node (lf 1026913085091496068) (lf 7822176171160722800656) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99739700883462732043010058) (lf 9298167915131978907694) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 129755190755398) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 981891930814890000) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973654683660) (lf 6862891440528599253016) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 64327672045651) (lf 1080981565829988428) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 9002812825677532119052) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 864786796906020910) (lf 14295408787) (lf 14295408787)) (node (lf 846777896962130068) (lf 8265096191712208519192) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 53332555816989) (lf 1004403881369075724) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345000124) (lf 846758100785922068) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386137229) (lf 138546787221539) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150619963546) (lf 8855256902879259574312) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 1004418176765280294) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 8707709970787567370278) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3178857) (lf 990902974870536260) (lf 1597579)) (node (lf 2751782949) (lf 9297942718657935556624) (lf 2751782949) (lf 2751782949)) (node (lf 59928551661581) (lf 8855301948771138011194) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211049) (lf 1099000919389798492) (lf 7584211049) (lf 7584211049))) (node (node (lf 702640716170477700) (lf 878307490654584856) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362461225) (lf 8264898033328603856920) (lf 4362461225) (lf 4362461225)) (node (lf 121510330785941) (lf 8265105228598277226574) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131113) (lf 76970512121868) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282159251) (lf 1116988376039227438) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 9298239960631389061144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718491165) (lf 1004393986301149204) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023647) (lf 8707610890496253411364) (lf 2023647) (lf 2023647))) (node (node (lf 1319055) (lf 1008923975214694486) (lf 1319055) (lf 1319055)) (node (lf 12685107357) (lf 1080956277062467624) (lf 12685107357) (lf 12685107357)) (node (lf 16443613413) (lf 1004423674591936554) (lf 16443613413) (lf 16443613413)) (node (lf 3162419) (lf 8707709972986590625834) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3187075) (lf 8707854105766852788298) (lf 1105927)) (node (lf 3959808043) (lf 8265006115321614434320) (lf 3959808043) (lf 3959808043)) (node (lf 1695889) (lf 1008911876090331200) (lf 1695889) (lf 1695889)) (node (lf 16577880243) (lf 8707529812508821061644) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 8043600154838469885976) (lf 1466419) (lf 1466419)) (node (lf 122060220809366) (lf 9298167936022699835476) (lf 122060220809366) (lf 122060220809366)) (node (lf 16980599003) (lf 9002956940865608237068) (lf 16980599003) (lf 16980599003))) (node (node (lf 828750302635278484) (lf 1008908582051905594) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11511308769138242404392) (lf 8855301932278463594524) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1135030266232471708) (lf 1004396186398179364) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050873) (lf 8707691955289546227748) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214797329) (lf 1117024659922944112) (lf 2214797329) (lf 2214797329)) (node (lf 1581121) (lf 9298167911833444024360) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004648) (lf 122607895101496) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506497) (lf 1098976173398458418) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11342585989) (lf 878285499884830736) (lf 11342585989) (lf 11342585989)) (node (lf 4093992997) (lf 8043744265628499492880) (lf 4093992997) (lf 4093992997)) (node (lf 133605092925651) (lf 8855446067257749012544) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664576213) (lf 747674510937079820) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013707411) (lf 1116999920441557020) (lf 12013707411) (lf 12013707411)) (node (lf 12685041829) (lf 9150449835259330035736) (lf 12685041829) (lf 12685041829)) (node (lf 67626072694859) (lf 9150666047623862812768) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672121417788) (lf 7453250299084138692628) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15944730714125) (lf 1008913531800387648) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288604825) (lf 9298122869240100470812) (lf 106115288604825) (lf 106115288604825)) (node (lf 876647) (lf 105014367158308) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 1062939679261245476) (lf 3293443) (lf 3293443))) (node (node (lf 8265006124671490523280) (lf 9150269686876188377104) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1663171) (lf 9298023799943902789678) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 1062952873400983612) (lf 15772246187) (lf 15772246187)) (node (lf 3457357) (lf 1062950674377506872) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 909830485801779260) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 9150341744470226436112) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 981897982089117834) (lf 9150422830154240180278) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449731119) (lf 1004423676739420234) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 1080971122617221136) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 7895909108658213191704) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 1080983764853276748) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 8117396131735627300876) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295441557) (lf 927837191689322542) (lf 14295441557) (lf 14295441557)) (node (lf 1098981675118133396) (lf 8043744270026546003992) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 68725718605901) (lf 909804095509356556) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007727) (lf 1062930883168206868) (lf 1007727) (lf 1007727))) (node (node (lf 6936696433977169445004) (lf 981897981551394894) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738222026781) (lf 8855274917277769089064) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 1062954526560845862) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 6936804527508742930474) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1062964968028782660) (lf 1409392645)) (node (lf 7046766631) (lf 8264961079325340647440) (lf 7046766631) (lf 7046766631)) (node (lf 12249124504285601153036) (lf 8265105217603160948794) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17248952557) (lf 129757338239080) (lf 17248952557) (lf 17248952557))) (node (node (lf 85771370446980) (lf 954852741401444376) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583834159) (lf 6862972505321892069400) (lf 7583834159) (lf 7583834159)) (node (lf 120960574963860) (lf 9150593980134220103758) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121032761) (lf 1062926485121695756) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429905047) (lf 878307492667850806) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 8264898035527627112476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766869) (lf 1004406080929234964) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445859000902036996286) (lf 765702101304426532) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269903) (lf 1117010366271782998) (lf 1269903) (lf 1269903)) (node (lf 16980123837) (lf 8265069178910537269288) (lf 16980123837) (lf 16980123837)) (node (lf 1892455) (lf 1004403883919212594) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 6936804531906789441586) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 1062970465587101788) (lf 4765048839)) (node (lf 129205167055019) (lf 954842291477512208) (lf 129205167055019) (lf 129205167055019)) (node (lf 1974497) (lf 8265069192104676802624) (lf 1974497) (lf 1974497)) (node (lf 2007157) (lf 6567779557548658819084) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784716) (lf 864780749122306076) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11289920815357025861650) (lf 9297978751853001097240) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120885333) (lf 8855419057754612645974) (lf 8120885333) (lf 8120885333)) (node (lf 16846119099) (lf 1098955282677825548) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 1116999922454822970) (lf 6107389979) (lf 6107389979)) (node (lf 16711622839) (lf 981870486714155036) (lf 16711622839) (lf 16711622839)) (node (lf 778327) (lf 860290893927120932) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 7453331372673524531236) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830161) (lf 1135043458626453624) (lf 6509830161) (lf 6509830161)) (node (lf 141300197728441) (lf 8855256906177794457646) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315742795) (lf 122607895380024) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 9002920932959310135346) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11342651537) (lf 878294295977984016) (lf 11342651537) (lf 11342651537)) (node (lf 7315365931) (lf 8265123208911926280208) (lf 7315365931) (lf 7315365931)) (node (lf 133605361377491) (lf 9298239982621621616704) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028053) (lf 765688907164893196) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161436819) (lf 864783498371137576) (lf 14161436819) (lf 14161436819)) (node (lf 16443138213) (lf 981868287690899480) (lf 16443138213) (lf 16443138213)) (node (lf 104576584825608357357895706) (lf 122605479125012) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 9002776801278559600660) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51131384569877) (lf 1116999922857476160) (lf 51131384569877) (lf 51131384569877)) (node (lf 1531963) (lf 9150666010240467468316) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 1098983323445657636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 8707854084876131860516) (lf 3457297) (lf 3457297))) (node (node (lf 417827) (lf 7084252365015470014480) (lf 417827) (lf 417827)) (node (lf 11953868503918561476612) (lf 8265069182209072152622) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8389533805) (lf 122609103093828) (lf 8389533805) (lf 8389533805)) (node (lf 3490127) (lf 8117513249515194957880) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 8707854098070271393852) (lf 1335429)) (node (lf 127005338443943) (lf 7084333429808762830864) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132458688581) (lf 9298023804341949300790) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194287) (lf 1004423677276291154) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 734172511369134104) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 9150287705672744402968) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852433477) (lf 1117015860944044108) (lf 7852433477) (lf 7852433477)) (node (lf 16577781975) (lf 846753700323491852) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 963865988708352046) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 9298122867041077215256) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057749) (lf 122604942589964) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105583) (lf 8707809040083765051412) (lf 2105583) (lf 2105583))) (node (node (lf 8117414155484147122316) (lf 1135020368882270286) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860061) (lf 7896071247040891846696) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 1004400584847409194) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 8117396148228301717546) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 129749620686916) (lf 4630683653)) (node (lf 57728185999397) (lf 8264979093723850162192) (lf 57728185999397) (lf 57728185999397)) (node (lf 43435743043599) (lf 9150566947541339553850) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679251) (lf 6051198665889813790732) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 981891931351760920) (lf 5301739535) (lf 5301739535)) (node (lf 925737) (lf 7822203197156533583896) (lf 925737) (lf 925737)) (node (lf 1761367) (lf 8265105231896812109908) (lf 1761367) (lf 1761367)) (node (lf 136905708437688) (lf 990868890010042380) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214797333) (lf 1008913531129298998) (lf 2214797333) (lf 2214797333)) (node (lf 66524816023607) (lf 7084333436405832597532) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890928797) (lf 1004418175557320724) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067553) (lf 6789203550022498926628) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826967) (lf 1080983770423492698) (lf 1826967) (lf 1826967)) (node (lf 532543) (lf 8855392010868080934952) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 1004413779524010034) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 7748461271151486107698) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064422562) (lf 1116971880478769168) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131956429406352) (lf 8855392024062220468288) (lf 131956429406352) (lf 131956429406352)) (node (lf 112434676557187077582389332) (lf 738667309400621068) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1204243) (lf 954870333855924252) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 8855274908481676066840) (lf 12550824083) (lf 12550824083)) (node (lf 8120885273) (lf 9150593984532266614870) (lf 8120885273) (lf 8120885273)) (node (lf 70926889558077) (lf 738671707447132180) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698127515) (lf 927847087293972544) (lf 14698127515) (lf 14698127515)) (node (lf 136901614297257) (lf 1134992876326453276) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827031) (lf 105014366879780) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 9002857874867945439268) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329821) (lf 6715299469142098378768) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933595545760) (lf 864786791067549742) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181262891) (lf 122608163520572) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 7453331383668640809016) (lf 3342661) (lf 3342661)))) (node (node (node (lf 756688309946728580) (lf 837759150552727568) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 892965) (lf 9150593946049359642640) (lf 892965) (lf 892965)) (node (lf 8929206032956583854226) (lf 963886874261880908) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712114389) (lf 8707628891700623392780) (lf 16712114389) (lf 16712114389))) (node (node (lf 10182728842672787832836) (lf 963877533915988008) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16443220153) (lf 1134990677303197720) (lf 16443220153) (lf 16443220153)) (node (lf 8191345281055680184474) (lf 122609640030271) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653533) (lf 801722102230433812) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280076) (lf 116553870311459) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399648939) (lf 783718699239850024) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876163) (lf 860285396503117862) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 6789167522324991524902) (lf 3293461) (lf 3293461))) (node (node (lf 1466531) (lf 9150287701274697891856) (lf 1466531) (lf 1466531)) (node (lf 47834057990151) (lf 9150539919346505515054) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104396091627) (lf 14966128708) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277139) (lf 103358791188540) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 111055641034820) (lf 1335431)) (node (lf 8486285992611741450374) (lf 8043564121643404345360) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132458688525) (lf 8855446061760190873654) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 1099000918718709842) (lf 16040911023) (lf 16040911023))) (node (node (lf 5167521805) (lf 878297595049787416) (lf 5167521805) (lf 5167521805)) (node (lf 385065) (lf 6862945483724127797272) (lf 385065) (lf 385065)) (node (lf 51132995510293) (lf 1135043453861691468) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 8117414146134136815628) (lf 2039929) (lf 2039929))) (node (node (lf 10268893331) (lf 1008901984982138926) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957927) (lf 8855446045267516456984) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 1099000914021089292) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 6789149506826970382372) (lf 2056431) (lf 2056431))) (node (node (lf 221199) (lf 1080980471888609364) (lf 221199) (lf 221199)) (node (lf 8389107741) (lf 9150449844055423057960) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 122606955561002) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 846770192997908522) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3277173) (lf 945866979402203210) (lf 1351813)) (node (lf 12416524455) (lf 7600923328666862616592) (lf 12416524455) (lf 12416524455)) (node (lf 16040714443) (lf 9298167921729048674362) (lf 16040714443) (lf 16040714443)) (node (lf 7718199347) (lf 7453151215494289850380) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956875) (lf 1116982327987077144) (lf 9731956875) (lf 9731956875)) (node (lf 4362412049) (lf 8855220865286147522584) (lf 4362412049) (lf 4362412049)) (node (lf 7986667591) (lf 8265123246295321624660) (lf 7986667591) (lf 7986667591)) (node (lf 8389615707) (lf 8707773006888699510796) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393367) (lf 878307492936286266) (lf 12416393367) (lf 12416393367)) (node (lf 35737953443865) (lf 9150422815860589019164) (lf 35737953443865) (lf 35737953443865)) (node (lf 1008927827197329564) (lf 1099000914557960212) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658034753) (lf 7748434241857140441124) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830105) (lf 1080987068958376032) (lf 2214830105) (lf 2214830105)) (node (lf 1581247) (lf 9150548923247225389096) (lf 1581247) (lf 1581247)) (node (lf 66528037642281) (lf 1062972119552196658) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 846774593460338738) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187975) (lf 3506559) (lf 1187975) (lf 1187975)) (node (lf 352293) (lf 7896161305839299887120) (lf 352293) (lf 352293)) (node (lf 102157552558725185994768402) (lf 8855401031261475225664) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250566740) (lf 738667311682322444) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5570453523) (lf 1008913529384468508) (lf 5570453523) (lf 5570453523)) (node (lf 12685090995) (lf 7896071238244798824472) (lf 12685090995) (lf 12685090995)) (node (lf 8120967193) (lf 9150593986731289870426) (lf 8120967193) (lf 8120967193)) (node (lf 68726792364093) (lf 9002758786880050085908) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 963877535526600768) (lf 14698111115) (lf 14698111115)) (node (lf 16711688377) (lf 9298113862040845713436) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564941984) (lf 945860936114782244) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 90166933356580) (lf 3195139) (lf 3195139))) (node (node (lf 15100813465) (lf 7822104113566684741648) (lf 15100813465) (lf 15100813465)) (node (lf 565315) (lf 8043645202929371578414) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 1004418178241675324) (lf 15906726059) (lf 15906726059)) (node (lf 3162443) (lf 8707709980683172020280) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2885787659) (lf 107212048007184) (lf 2885787659) (lf 2885787659)) (node (lf 4093943821) (lf 9298275985030361579536) (lf 4093943821) (lf 4093943821)) (node (lf 5704933445) (lf 1117009263874179148) (lf 5704933445) (lf 5704933445)) (node (lf 16443547861) (lf 801717704049704972) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981046450943836164) (lf 1116999921246863400) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12684927125) (lf 9150512885654113337368) (lf 12684927125) (lf 12684927125)) (node (lf 1810525) (lf 1004392886252634124) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 846758098370002964) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186381) (lf 119859854393420) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001260109995) (lf 9150368779262130241576) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 105014501081126) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 6936804525309719674918) (lf 3490073) (lf 3490073))) (node (node (lf 10773348921001831055364) (lf 6862945479326081286160) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 9150566940944269787182) (lf 1663051) (lf 1663051)) (node (lf 131957302051044) (lf 122609103093830) (lf 131957302051044) (lf 131957302051044)) (node (lf 3359067) (lf 103361072889916) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p30742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154421c440787c6101a205c3e30815118e1f284629e2b126478a510b847a442a881c3c12205305611e8c14a1bb0efc86e43db83ca0f6a5c4c5531711439e0f990e6a1e707d487950df8782437a86cc35d21b142a61f390a8a15b192c85646cb87ce1b2a846c3df211906660ec8198a1370ee484d50a587ce429284bc3e1212d13e62aa84f8a0fb0f1483e50718a6641c214bc3c5052d0a761e2829c88831564220425583ea095212cc1f504b1095e0fa825689eb155427a441587ce1052207c3e7081d10361f3840c86530f0c194432d87860cb2197c3c3065d0e261e0838887070f041c1438187820e02110c1f3044108760f9821c844707cc111425b83ea096a832c08f20c911e61f4847888e70fa4239421b83e6086a265c557099513262ab84c8864f0f0c193432b87860caa835c3c120d50b760fb82dc84bb07d412e441187ce1042209c3e7082511de1f48476898b155c26244c78aae131a1eac3bf07a90f5e1df83d687a70efc1e9455f8aa6157a27ec55509f913de2aa84f689f7155427d435986b24452878c5a9215511c61f48470a1ab07d486a458d8b1a43c21d8c1d70761422e2ab908a82830f0c0a048459076196a3bec811108a1df214cc21b044216e414c478d8f1a0682897c03707e544b685f83f28f5f21143d747e78fce0b32892d1250cb544ae30b8630a253196c893c3f3224b1f54420512381b243b2890c1d707b1447e0ee83d8a23b1ddc420511b8bee17e42c742938e5e0a4c0dd5119818e031401643f387be0fca88bc0190aee02c288ac3c30d22048c19551138a6a157a888c2b5056e2922887c4810936125c785447587d211d2886c3c5018241f2885c1f1007e439c2b880b0a213070c1c7815f829605d205fc15f017e06ea883c1c5103205d43c4c7cb0f1144160a786c508b613b2881c6c907052e0e26c84cf17792c4626e84d9099e2c42309c6130c22163a562c3c302460c9a54ecac517062a8419b8a9c97070d0c19e8b82958b0d1419d83411589440602a803d00ed43fe20c84271d8143f63d387cc9e233c442419030a1db0f7c01b80fd217e0fca23ac64b08e90cfe19f90eca1c70fa42594b3fa1c62d241c68b3ea1f7077c0a3447581de11d287cd0f916da14545aa50f98a32148c64b50f795ce0e3456c50f592de0e3c4a750f387ce179c2c750f18afe008411050ef8aa6077c3a5855e870b0f041c24c15807e015403b4b8983be157a19fcc15067e0cd45c44c15973e0ce460a50ed959a2aac1998ae6a1d700640108076a1d34394873c055044111c62aa855708e143962dd85b90e5d0b360f782cca1c70e4c1cc8c28a1c30fa40748474a1bf1b241c250dd8e9a0f5a86dc5a9016143661df81dd075e0f5a1c3c3c1070d435e0aa8194a1ab179c04a825a85370f1414d50d3877e075c1e950d19cee39b41328ea29cef09ec1308e76a0c309e483050cf8b2e171a866c61f0c36163a1f7c3df07dd432e5b2809b14d9432654b809b13cd0f6e3ac83daa18f431c8648ead08323b22864d0c72192105c75750c9883a431e75f8ebd08463aa2862c71d0e261ae264ecc8f193a141464a50c38e6a1b92819c41f083640ca860c0330b3a0fd23eac80b0fa91dde4058776a17f1f5c3bcc7bf0ef142f61df875903ca0f5a85dc75903ca0f621d8c3b121731d341ec50b78e720f2a85ac54b0e821572859c1e107b11e9e42387a6a16317bc2f88c98a15f0aac1608a16a15b03bc23c431987760c62855c043016142a6046840ea14f152c2ae81730f07203c103c84f0f0502c60f88206815b02b400980b0843f07cc10f50a5811a1042851c3bf0ea60d541ed50a1877e0f6a84fc14d09dd1b2e046841289f31b2c23584f8a13b1f1c40ac8171029426e362814f06e506662a985370abd065e0cb81a30331426625180d901fd07fe2cc81fea12f16dc02783fca12b034c054509388b212b235dc6c90e5d1ade35d87150d6d42460f481fea11f0634058477582ca03fa3b2c7d30eca1dd407f484381a602aa418c843106106160c280d1014d050634d812f065504f60a0813d037542362d0803709460fd2247c48f01b603fa845c69b025e1322844c0ff210f1e64842c8330ee9420e0d08801109e1e32840c1a7034a0a6c392832ca0ff177c2c7802704b541f630b829aa0f7022c053507987ce179c04a84108fbf001400187de81cb039407181ba8fcf1e9c423883a8f3f1f9c3cf5077878a0a6283ac5590c4211023efc63905991f7640587dc8fb3211c3ef475d8eba1f623f3c847104d1e163c287b5906e1f9a3b5c76b0f691fde3b287f6800f001c00088298b620fea3b0c76110511f6e3b087da90931a9c2e347a190921e8214ac3c5052941ce423879e8edf204c302c8370edd04b6094812d0059180630285730c0104ae095812700590486090811f00590f661df83d8a0e31b1c0ab84f8a0df17cc836c09f085d41ae1d181d707b141a63db88571095019e02e80670059419e13b827504be39da832c1f3051a0952831cf7504fa398a830c27d04c63e9a7f5c4db09b2133458a4fe795ea325c26a8c889fc73f9c7f584271fc53f9e210841b1fcd417e2ca86a90cad41760f980210afe088a82dc71b0e2605541c25059924a25ac43e82b11211249682c8925055a223a82cc2af058a21ca78ac47f09223c5282bc3df09320fba82ac1d10795) (ReplayFast.packedGroup 6 0x78406091e516be111c83c4b5f89e61d643ab875323c62ea48f184f30eb2151c3ab860116be0d746654b5fa3c613cc3ac85470eae01c45af4ba98a8e18045998c9b056e2ea25afc60116be137c8bb4b5fa18e213c7f18b5f0d5e41125afc51b0a3a14545af44f383c203048f291e3077e0f64850838b075a0e8417b82f505e60d741a4835f21aa30d414d90e70ae215ec22984510bfa13cc2a38cc919962ccc63f84db15e92cce863916d18fa0adc599516d81422dba665c4df22ee431c54082b701422a52540c0a1150113ce25a84b30a8613cc2aa90e49993151c7c48cc9192d30d686a81f501821c9439586210c2e0a3c2f1861f22ce006c0118027012206ec22881310c0216b4262858f08ce11bc2a38ccb186a33247c4d0c701422cbc15b8b6a99932bc426e8c7a986b180461a8cc909be3e2428f916d22ef1364575516da18e17b442790469f130adc5404cc99992137c54c4cc989b2320463ec0a1218d30d661a8b2709b6332261acc3518fa2d4c8b68a94986b1b0435f8c3498fb07148bb880f107e147c39e86e50caa454463e4ccb8c02479c6658b6f19da326c0e28c3722a1332e2a38f891652136c6654f89a38630dc2f790e91f12413c7b781c504562cca8f3ccaf19ce33ac66f8b6d2292325a8f2d077052a1c5c30f90a106b60d2487351e3875e42e28f0c3c102aa06ea8efc155070d47765948505163546d608e91b4a2af0e341239156a3b7060c07251d98116475a8d3d1a707e1475e2ef8258a3ab052c362850706ea46b40bb51d3823a1a240d087b10631474601d80a6a36f18848db51cf852a06d419751cd8eb2157a8e5c5e504b547260e29176a38f1afc37351c5a35a05d28e1d1c116da149c64b51c18a3e146c5aa51bf8f6e426a8dec12f09951ece3d9885497e302dc05a8bf0a1d31cdc87451bba2320a6a27bc3e907ce13da8dcc465026146de064829aa36b1a2418c51b38f161fc28d8c11d0d12429a61bc6c10d7e30da8d5c35121421c5438b91aaa35f214c0bb51ad8f0e1eea8acc14b0d8245640bb481b8ec2206a8d5c213053606d419651a988ca422a889c0c92225469e2e391a58ec21f3a8c2c3c12309468e028802ca343014403b519f8f7e053435f81a1097a13b28cec0eb0059466e400880ea3331e1c3e35165a2ca0fca8cbc7572165450e3a59142a31f052c8c7519582a2054c016519382b206ea8c8c1250995463e1cb9170a173078485c518d90021faa8c5c6930e5d462620091878c1e10f28c2c6cd070a191e323872ea307075c8c0c75707b145fe2e3917d8ec21e5a8bdc717053545e60a5838f02ed45de28f87370ab945d63a6911ea2e7052c8b8c6c106e945be2ef8256a2db072c8a8516b907e1f0a8b4c75922c1459e14a829b0c36096a8b2c79d0fad458e362840109dd1b3e36784fca2c307741b390a0a2bf13f427d84650a8d4576091832aa29317b439a8527029a1afc20086e7229213ba8adc2070f19456637388538f12214a8abc14f0d8a0dd28aac1230659454e02a821ea2a31cdc28d85f321d343a42ae514f82ae13ea8a6c19f2297182421e51498f7e21428a3c1d3021606428a2c0c120ed450e29c81d8a28319e4381513f8182445284ed09d0ab944f600d825aa277048c0a35139829605da89bc1770f06157289ac78702ed1dee103877a83b307642af51338c0644aa898c14d0d7e116c27651158c2e41da889c62120ed44463fb87d2a20b20fc41250e98dce20fc40743db877e0f6a860c7d50f1d42de0eb90a080a3014402981ba8ecf1d9c3c750af83ba4282853c1a11045427e0539099803601da840c5a1225141fe35f8828a0af00dc89450558c2e0a5a819c7bd10313c4641f86ea85270f14149429983e60a6273bc1f321d12a760e290a690c3443c788485f84f239da42ec1f520fd216e2a9911290b30acc88840bf8aaa02fa42bc54d2209213e2109032909b109c860433f953a0cfa423c2c3215d20de1db90b69053153484f41a98352420240bc3e1105107fe0f481fe830b00ec0c2480b806e42622aec54b0ab90fe61f083f887fb0f841fe431b87760c6a107c1eb041d08460f5821088130f8c204431d87760c72167c1ef059d201e1db905487970edc1e543f187be0fc23e5c03720ad0fb61ef83ec87eb0f7c1fa446187ca11821fdc3e107f5117e1f2845e89d7153427544ef8a9a13ba21ec55108791e2e3e5878a8f931f2c3e447bd8f961ef23d9c7cb0f65068640b81a08f0f205c3c347ef902e1fba3dfc817100d1dfe40b877e801f1efc007479d8f7e1e723b6c7bf0ed91eae3df87aa8ecf202c3b347f990161fe241ac83710691fb641b87ec81c3213c070483f909e2132400c84f10011f9642787e48f73213c3dc47a5909e1e9240fc857103d1da642b87688fff215c3ff47e990ae1fa23dbc8570f6d1eb642b87ac906720cc41f47fd90661ff23c9c8470f251d6e423875a8fe7211c3f9471190ba1c4242ac8610e21209642c87109047217c388482190b61c4240fc8550e2115be410856e903b207c2b7481b903a15ba3c9c81b0add1e46412856e8f1f208c2b741a18f2206823c5c79303411dc63c781a08ed31e2c0d040e18ee20382007c769001d1d9e3b3800e8ec71d8c007475f8ebe003a3adc75b001d0dce1dc837286eb0ee41ba44f18a9a13c2276c54d09d910ee2a8843a8873)) (q (ReplayFast.packedGroup 6 0x1bc6a0872900de35042cd920b23f103be077864b05b91ca612f8d7284db31b419e8c1280df09b42cd8d73241235ec1e0871b07861ca41df8d8b00de349418282ed05fe364c3598d771afa1aa459f8371181e0424614833521ed01be9048d7b240a01bc18083c91af901be9028d8b241235ec38d87291b261acc2ca86a91afe48246bd83c509360f246be82e71aee18e4903865b10761e9c3ef833505420ae4512806f158135fe6c9826d0b3635cc9048d7b21e235fc6c780370946481c6bb82e704de35f2902c26d01a6362c136859b1ae648246bd871b0e520f141df82611afa0c046c986b30d52340652582a317c9166e1e083c5240909b69048d7b07821c6c39483c5077e340413683011b26166c6c586b30d5230a45f282471ae6482c13e8d8e8b37340413682ff1a4a00bc1808d9305ce35dc9048d7b241a481c2cd8d8f2416098c6b9520d8602364c17f849b1a4909b66808d7d050a09b4906520985e60bec17082f91afa364c6bb8d25241234046bf816b0c7203641ef84a310161dcc84287a70fa60b3c4268371241b363c9058d72a4130904904520b87820f148b7520985e635f4878827b1b1d481e31c80d9240e0b343d487a70eee20ec07e83430cb5481e19b833501fa447432d520581160952901c16d01fd480601a908781fa421c84851ff8e361ca435c51fd8b62433a8fdc63f01be11828fccd8f050634028fbc6390cb547d61b291f3821e051a8f8c3c3078a015410d51ef87721b0440f51ed8f5a1f028f5c1f503e60a5a8b0c75722c119263a786308c8f192432351e98d821b9a8f3c09d038205da33cc6670cf243328f2c5df0bf5461e05e91868adf1fdc2b751d5902a1efc2ae819b09dd47060ee83d282a71d1c33786b482a31d440ec405b82a60544032805b00590dce0a586c106e546e639b85050ab918160e0880d10261da43028167019d42c61b490b0a3530a6c8b3871720d546761cf824722e545de28f8176a2e31ee441248358c5620d4388516d8a3e413a8acc5a507e5435e1af90b18ea64282827c39722b1411e2828c90a08b1b04874502785ae0e1205fc0d3017d331e09684ca955b144c2868cc68efb07148ea40bf80e602fa279c33d02321a1c18d40bf83c203048f291e309e61c5438987170ea61d5c3ac829b0efa02fc1e983ad07422ab27c4c27d04ee397a78dc27d04ee3942579ce9304ea3d1a556d0d500aa07d4579825b0af616141108aad035a0cac1699176986b3dc413a8ecc95e70244556caf300e22ab461a8cc9a16233a42f98c94986b180461a8f890a862ea425284fc986b325415b8ba497532ea47f986ab20a52ea635386af1fe92ab63008cc8817f1df427987530eae030438b829b00aa1d6438c871303c247948f183bf079e0d741a4858d21ce15c42bd844700d217ec83c910b175206ec61a80bf031e2b4c17e8af3155a3c6c353827b04e63dc278dd04521ae13748588cc2817f2bcc05f8cc8986b07d4126919d070902fe05f85431f122d4464a8ba518560e4c85885bf20312ea60fa809123d2096a5afcc3d19d62db41cb91e69667135c26e8cb695e72f1415b8ce69533141454c4ad18d7e43a2556d06304ee09cc80e4a9f82a2063a543d0c7109e409c21390469503137c7f3477d818213cc38b87590eae1d4c38987150e6207848f291e3077e1df45af83ad07420f3c03890d50716030414d8055048a2ea45408af309fe2a1c3dd88150aba07140e58a972352134c5474a8795022ccc5688a8723522a7a543c19b038a2a1c8b88a98953f30d454f8aad18fb1b048a84c35856e2c4c2698b2496672a048d484df09aa336415b8bbe95e707d427a84fb07d211b40d68091005a0cac01e82eb09692a062a18a8109be2cca540c6011e362b445408af30be22c9a540cec9209e3fc411c8a8095a33c6c5684ba9a1aa180402a910b21ce15ec05f85431666137c78d8ba915a32a2c5688af7038a1b0457990e89753431c13a827d1edd2cce3008b3316aa327c28f8c7c96bf1df406084f30e2e0a6c02a87590eae1d4c38c87130e2a07848f291e3077e0f4c1ae834921ce15ec5af91b9186a2b4c8b68ba8986b150c61a51b9817e05840dd838501d604c4665c465098902fe86a825b0046024405f91b909f930d661a80c10536163430080551996435426f8b3318f930d6060829b21ce15ec2c6860100aa13fc61a8ccb21aa137c59991c1193d2d7e060829b21ce15ec5af84ff186a3c6e78d851b0a3e2a2a78dcaf70a3a2a62665c1f5049a47a41c282e305ca12d25afc0c10536439c2bd858d2216180402a81f5199609348b691e9070a0b9478d8b5f01e612d28f4c15922ef01a4016516d82aa2b4a78dc54302c206ec1c280eb05c60b940988f0588ca12ca5afc06916be041c0164ccb8c02096c0118091037604c4262846515a6150c86b827b04f23b225afcf051c860a1478d4ad38226063a3bec4f30eae478c3a980c10e2e0a6c3ac87190e261cc40f091e5077e2d7c1d690d306620d741a4910b21ce15ec61a84ff0a7a055c0c781bb01e60b8c08b83850efa332c8b68ad3072a2c9c15b8aac95a71364569516d8c02435e8228af3164e17c457b4af38be617bc57950459d4609d47aa4ccb964a0adc555477d839615743be813a98fb326c6168af5193e17bc3608395039643a261ac19521ae2ea60a9825a96bf) (ReplayFast.packedGroup 6 0x30a468286a70c960b7c32f80ff073e3422617ccfb006e345c2cb849907e61f5c3bc864b0e32154c0d581b30e4e155461786b905ee19c433b80ff1a12063c2a0816f1a2930be67d80370b2e12641f987cf0ec21f5c3bc8c2f242608e4683864b006e1c840d982f705ca03fc684838502de34541cf83930df63102617ccfb006e165c24c83f30fae1de432587210aa6155c0d986af1a0e0bdc17280fd01fe34241c284df09ae0e4c617464b8aae155406b80db01b2344c682864b08f1489e37d853ca447155c2aa9222a44b1914238522381d211ca106c2f905f60b8467d8d1f1a0a00dc251863901b20fcc3e687d70fa61e9c3bc820ca4430fa4856521f846a33fa90ec3130599486e01c803719fe0bfc67d52198aaa15642ee840ca42f154c2aa87010a79484e8fe8d0ca423105c2128d10a41f1cdc375463d8c7a1b04167520d83ba0dac85052098752437a54cca9115322a4a902c74f0d711aee3a486baa3ff46942e251f98b2e08c635782310b8d29b66a08a6ca2ff0dbc12d5165809e08426a9c081083e354a888c46121ef002c1fe4e3188b213fc718505d8d8e13d2718c4f509ca107c63c4e2b89ca31e2710c5df0c05381e2ef85fe9bf31c043014df58d4e1702209c5e70825374629e81570a8d30fe0ab84fc98731e64419859a8f430c7c110475f8f421d7a33dc67b0e09024e0498095070d1d9e88883f4841b20cc167880b072e1972105c1eb041608343b34b4181be18fc2314083987230fc2838b40809307ac0418049001d367627284629afb37443d44d6f8faa42326b5c6b30d522cfa6b1c4830e511dd63ba8d629acf008c00a80aa9ac7005401180a89abf0fcc88884609ab71aa432d4d57a2ca07fa6a9c4e50815353615182b917c534862d885c499fb0ac41628ab098371a7c1b64bf79ad6424210ec187015d01be01c8e06808f01bc10e804684bb15ec301421d847a47c2023c047043a16642cb8d52843b37d42d28d66808f01bc12e8047043a37d47158bf68ee31ebc3b84bf7a3f200e4848879b0faa0f0c1e28055044615c42be91ff07e611ec24b84911c62484c71047978af617ea391c761219d0876037804704ba087412e8047007247e484887970ec20f0c1e2917f00aa088c2b8857b036306c42e2421da416097c6ce41b18c4a17fa023c25d1aa6359c9048d7d008e06c43ae87cd242e348410e87231add08768f88d57044a1a9c8fe41b184ba354c9048d671afa011c6ab85b10362348401b92170fae1de410e8d63093e33f411285c517ee35bc60d8e2b1a99352616282b117b52fde3128d631a420f041e183c50b4e0154111857b0afa17ec37e8d4f02de483c07f421d84ba354c9048d671afa011c6ab85b107860f145fb8d6f0b4e1bec340857d0b0608742fd82250c4a17125fbc1b11a4209746a992091ace35f40238d5709461a9c5fb4cfd87860f1410e920d0afa04cc9084bf7878a0efc8fe8c59054e2fda0d8c25d1aa648246b38d7d008e355c0d88d631c56353487b8d6f0d5247e48fe41b19afa355c0d887231ade12741f987d31066306c6a682e305ea35246a786390dba197260dc3c3077e1aa48fe8c590666306a391c2fd1a9a355c8f88225240906c66ab85b123e238ac1128d4d23fa06c43548d4f060635ba023cd571ace16c4413882d0eba1f5490b8d212432358c0238d6f093a0fcc1f68033000e105c67e84331ab6177485240479aae0f0c1e2905d03e6169c17e83031a9a353c0d883f307e2121420b84251abe356c67e864501d2177404680410b1e00b40238df88363355c39181b107860f141df800100660ff467e84b700aa088c1e4857d1bf243846ad84fd1abe105c2728c44a433359c41687d5242e348441392191ade43de2d390f6a4331d746ab85b10e4606c41e183c5092e0fcc1f680010066001c02a8e2b07fa33f41118d4d096e15f46fc86a921c2356c27e8401198143de1e183c50df61a042be90f6a42f00dc1f9848d0946127c6af8d6f1ac6191490ac5a724271bec3404d7d9aae16c41ef83c3078a11ec6be822500aa38ac1118d4d0ae215ec9098827105a1d743ea83f307da00040198cfd1bf2356c20b8d63242a00dc690521587860f1402a82230afa41740f983c1007a041c01682dd1a9207bc0458d450bae1e4c31c84ab1add484e2d891fd0b8a1aa43128d6f0cfa17ea908c3c1078643b4907c0d701b20b746a44d7d88f635f49068d490266043c8918d20a41b0f0c1df833f06da3532904ce2b23fd481e25191229c5708fc8f84e07a2ca42426bec3c107860f1410d821d003a35f26e8c7d507e5097612e8dd11acd37e62bd85af214a10cc1fd4dd184ee38aa12ec25d1ba209dc6fc4dd1807209dc70391f1047e08946e881ff0f2e1d84902c6af23f947e611291f0a2ff0f0c1e285af21ef01541114d6b8f361f541f8425d8e5a1c6c1e283bf1aa635ac318862904ba356c20c8c4905422faa12ec25d04ca351212ec3c1078a179c04a825c8ba317443c94d939afe32145408aec9b1f35fc5768d8b89be32126bfc4b71fce134c26b8af09afb15f416e4d7b89be3332614c595185135de2cc917f03fd35ce26a8cde9a83135c26f8a6894db29b44f384d514ed34962a880bd0341275e4eb833713b530a631c859a981f18fc3c946cb8bba1b2a3efc23521211ca609c80fc8b371a9c24d865a80df))) (q (q (ReplayFast.packedGroup 6 0x1ef607b81330e32154c2ab87270d623f9a31ec4d71b15012631c87790b420f7c40580d90cba196c0df814d0c7a0b3c166851309da0e5c08c880310121ebc3de878b09e601248b94a9181ee1c642a985570e4e15543588a911ae63342548c5530aae155426b8d7a890f15cc12d42ab8946122c2438d3a81ef37dc07b8a9108f648bc70882ab0aae15548918d3b006e48cc1f490ad094a36f471180d9082e48fa919c8411c31448e91b8a9081ef2a4407b810f1c6637dc2d08a9108f6155c2aa8d3b24660fa485691231b7948ce2598a9084bb15c412e4a918aae15545488e1907d242b4911847308e248946de8d3b01ae18cc719911d1c4612846fb85a121d944762a98555246614f429f8df70da205942d0865d223a202a913c5530aaa489a91fc0fd247b42143e983eea4771bec2a98555095614f291cc41b07e948de08780f6a46b154c0d581b30aaa14fc90b818ea467128c6fb523184ea35a2917ca911c32484e2ab85550ab2103c20680230b0611e28eec2ff0e112c762a985550a852c3638c87270d712bde2aa855915c302542f3841495bf1bfc2a04a918556210625c8e04890f488c70c40f790821b4407b82ab0aa6155429e854308f605945488487095612946fb8d3b1c3200dc3e580db15bd2a462aa80f70aa62104368853d05562c7490c8e11152219dc2a98555159210045704ac98aa615645644a9185561c642a987270ab22a42420c8411c5e2c348ee884105561c8438c855315ee484c382866f1afd484e07b8af705561bfc24351dd908203dc15587210e32154c2aa853f0a7a2c745778aeb08b63864238864518370ecc3824b1d9c5e2c366fb8b01a4361064708470d8e1a157257ec0b901761d6a567c8330cad21062aa8559243238444208b1d1602100457b4841a432384407b86fb05561c642a987270ab22104548c6b115221004564cafd09a62bfa548c5530aaa2c6415587190e4e1ac456748418556121e38c85530e4e1ac46bf40f781ee388c2a9855515922a6454881ab0366121c17e8192890f03dc17b8a9081ef03dc69d8e331c46154c2aa8ac915322a4408982f52446378c70c86dd090e2c3207bce331c46154c2aa8ac91532059454881ab036603cc250819305be0bcc1d68dbd1ad2036431c80350b4603dc3b990850eee1e9c3cc8841059a424432d8313044a306a591c5570aaa4882582c42507e92b8658c8acf89a62c6a564ca911c461c8438c81ab03662b3c570870705fa064c5644ae18da20b7c37e82f505e636f47198d3b1ad2036431c84a10b4600d407e8ad5a23a1972567c7210e321c2417b8702958f044c0c94a919c461c645638acf0e421c1c1d98ad50aaa2b84548851d15dd2b86283850315152b562a9855515262c642888af0959f388c2a98acf15aa2c8c2878af095ab14142818af6959f388c2a9855516322c7428d8aee958f388c2a98555158e2b2454cca99159e2c6428f8b1c959f141c2898b229593154c2aa867d0cd211c470c847d160a2c1c2838a8c958f373c7118721036e1c640d581b30e4e15545638de307ae06540c9811305e2488c19583851c322b2438486cb1c2211f42728b04959315545648ae115aa0e4458e4ac7836e154c393855507660bac1d6832b15922c645638ae1163a0cdc28b8b1b0cee2c12564c5530aaa2b3c5918ae31592142c19b8b070cee2c82567c5050a022ba45678b0d066e19dc8ee51f38cfa1c8438c8cd387661c1a155cdf70ab2155c1558afb0aaa2c3c57684011573486c708464b8aae15542a98ccd0ab2329c64290a90c950aae55c81b703560aac8f94bbb883e05b45a64b679776155c2aa8b669573154c2ab855519a62ae47119213199a142464252139c46155c2aa85150a02320a55cccd3055637dc55c85550aa614fc29e8dcf0e32155c0d581892446062c68b8e191bc60f5c2458e330df638bc21383c91885334e6698df6a11f140c63b4cd399a638442ab921b18ed334e2aa8557196a15646508ca5880231da55ccab91a752d9e669850716cd2eee2ab85550a0a147c5b04adfa17e03e2155cadf08a6154c2ab85550ab20aac6538ccd190a1004708921b1bed0aae15592130ab21c642ab81ab0aaa2eec63a8ca50a06388c03a806b175a37dc90d8e110836345c84783d918b70afc6264bbb8aae0aac5dd921300ea0ad45d14bbba4261c642ab81ab0aaa01d40358df724363844200841b082e2eec68b8e23211e0f6415f8c5aa43f0624056521b8aaa156485492191a2e109c71752138ab2155c2aa8a5114b2299c2008e112152486468b8e2f084e37da56fc5530ab2115c03882aa9573128c2468e33244a3862155c5570e561c64155921316250aae2ab921b154a0b0c15582c113c22ae405f8adea4371cac38c921b242718c42ac855715f6155458792192425486e2ab872b03722c4c11f829b15720abc1ad8adea4272bb4325c4011c21083668b864b041a484c35782fd1a0d484e325922d041a487c68b8597242620b43ea921b07e548b623d847f2446344a90fcd17060a487a90dc039060a33fa106c64b1a2e165c68f84970d4e48ac8948039243633fc1068d08a457155c2aa86330c6e344c914c0e908f108362cb820d05da341c68282390c72484c32d8c2f906620aa325cd170b2e33ec01b849907e61f5c3e987cf0ef220cc3b08c2f1a3e1a9c90982391a0e) (ReplayFast.packedGroup 6 0x3dc019859709222c143e687d91c2a2c043ae83df0e4e1c6435885570aaa2a443578dd516822c742ba8e0b07d242b42c18dc103de1e4c2e78e3507f636540a1823f2202114c2ff43fb8aa6155484b83fb09a6135c202814316312d062a985570aaa12b470f84e5197e134c65a4acf8066165c2a985550ad216c47058b41093a12b45828cc1198a1f4c2828ace968300cc911847b224a2c12548c4250066165c1ef85570aaa2a4470a8491160a1f343ec8b0116820fa485692231b8207bc3c98c911593154c2ab8559080a32bc655850709aa2d640858ac8968315542568e1f09ca330258ec5570aaa48a2580c5570aaa15ac3198d532452387a548c0330b2e154c2aa849d160a1f4c419845d095a330466285050cbd117624e85970aae155407484790c66196a204c19501ee155c2aa8e270b2a102423d845d1be62a4470b83e9215a36ec31c86a722512a460ca9093081125ee066862508ad1026204845d806637ca204ce272446385c07b85951c1e02043b28df30916106c2ab85550ab231dc63c8c7307ea117420284090f991d960f481ef1aca0bb46dd448f8b62380a0cac0f7091e25ec54881950eca37ca204c7d907c62c042044765883600cc07b8597244a385c04083e30aae15542ac876518ee31e4639897707ea11743e68b018eb60fdc7014765a44a11fc70b419595221c840ca8597163a12443b2484d8aa61554286884c8ecb107c91280990eca2c0470d4b1d890a38c20cac41f244a02643908553035606cc2aa8df109ca38c464685170a32324c5a781950dfa37ec18282831aa92a4691280991c1a383c6f78425090a2a447098b018aa606ac0d9855518f231ec282850719022d2c37e819492f7489404c81ab0366155469c8d35032234dc272897b08fa2d6a4bdcd351a72489469b84e5083e1c8471885530aaa213628c8c8c891f123c42682791a5d213618082751a451f862728b408ecb10a401983f50f9a1f644bd448f81ee11ec254848f1c2e383c6f985970066106c1fa87cd0fe60bc46dd80df0c7e118425c8e02891f03dc23d84a9091e1d943f08e0d1bde165c019842507ea1f343f982f11b6e037c31f8461097237fa3f0c5d7109a37c427287e0909b175c20f859700660fd43e687d91aa60c1412f8d608ecb367c6d18da51b4e165c01984e524721f343f98b4105e2365a247c4a908f6123c3b2884d1be237bc6f984e50b9e1f866a987e10fee2d041788db2909b213414183051ac921361ef884d0f9a1f644bd8a9185060c146ae497b8b9e354c1418841860a35823b2c0f71c26389470d8dfb083613942cb803307ea1f343f98b4105e236fa247c4a908f603dc24783051aaa35946b08d5d0b2e00cc582863d89ca1f343f98b4105e2352a247c0f708f612a4018859904fe123c6eb8de11bbe37742728b050f9a1fcc5a082f11b61123e2d382ab8dfa388207bc2ab0c7a345c07b8d3b060a48c207bc8410eca18f407b85530aae06ac0d9855501e62a446fb82ab01ee123c2d28139160235a2420c63d1a2e25ec918448f8eca37dc31e8d170066123c23d82ab094a386406d83f30f9a1fcc420845e96030bec6e74a9183222d8426a8b6892f70aac4bd83051a7525ee31e8d17055605ac1808de28ecb18f468b848f055603dc5488e23095634ec09c8dcf0eca05ac17b8de28ecb123c1558a911c4612ac69d84a51c32036c6fb863d1a2e00cc23d897b08361d941f74a919bee18f468b8033091e11ec4bd841b07de1f5c3bc82ab0aae15542728e1907d242b42548dbd1a760364901497b8c7a345c7088af71b5248641388e2e8f9715542ac90a88c7b37dc247847b055615542ac8a911c4612ac2528d3b1c3200dc06d8b0102ca42a47088b1d0c7a3814325877301fd192e3ae87f308c2117c2b4840107f118f62478a911c462c0458e864b0ab215548548e110a7637dc15584ab1a7600dc2528e1901ee33e42ab85490f96320c645897b18ea1f34274863c963b123c5488e23055612949194b019522388c6fb848f055603dc0998553157238bc58e866f160235fc3de4b1d95222c747114ab98aa6155437d8542952337dc55c87cb0fae1e746b98a911ad200e465e4d7381ee2ae43e587d70ef213fc6fb848f08f6155c2aa8d3b095e00dc09c83e9215a373c6de80d91ae6378c0b780fe9ae70bdc1554cbd9bee169424782ab01ee04cc0db871903561c9c18182f105fa19dc8488dcf07ae0cac112833e95230c1415547cb9bee123c23d82ab07de1f2c5484ab99bee105c55c4b3395fa154c2ab8cbb09aa331257ec5530aae2b5626f8b32891f37dc15592251c3211fc2474a91807234ec1828d6887f7013c2db83fa891f0aac9128e190aa6155c2478841196d123e07b85530aae155426a8cb5091e32f4282853d1c4518f60e583e501b604d457e878b103246e2247c0f709aa155c26f8cbb0ce20aae2a985570aaa38cc31e8df72436168470884170836388c68b8a91055614fc29e816503121b4469d8037091e38641f490ad08e236f4319911c891f18dc56a848e952337dc31e921b1c22106c68b84171c46034c90f8df7152211ec71985a101ee33e42ab85490aaa34ec25990e3006e116485683f31b7a1f343eb87d30f4e20cc0244a8189be32aa3dec1330aa6155c54047638fee1d8a31ec63d0f792a065408c848c7b03dc2a985570c79)) (q (ReplayFast.packedGroup 6 0x2bc5ac86b324120f5c23d86d101162a4459f8c751bbe366c6ee86370cbe0f940f685d710761e4c2d88dda8db3020c2e881890e421c642a985550a7e150c2558b5a8ba3020c0ca80f70e321c9c67d83fb1a3a164c68683051a3e48ac36c86b10d4e18a42e846d9860a347c07b8d0d15da344c38c85570e4e1ac435384b9090232ea2e8c5b115da344c1f2855708f612e42e089ad104e1d743f985670f250fee1068d0a86e307b42c985d081071c8438c808306e247741fd420f8b660a2c18a820e87f70dc404183fb060a1b6471a8e270dbe31ca36cc7650db21b7465e47659c4a1b6c17f8de089cf13946e443fb86e2020c39587190c6203dc393830505f21acc0d5871921420fec3148e351ba61aa415d8c7087f7139c2a9855519c60fec67444e79c4a389c6e686290d5233b21fdc50319390dc6041819501ee1c8438c85570aaa156467d8b051a7a34e42c983711a7e1c0c36c90a91a6a0f8c2e7841d130e262464984e51a6e42b46958639103a20c41fd43718106065467d8d391a7a15642aa90a91a6a10743908719035606cc18082fb032634bc38483d70dbe312c1cc8b56810706540d581b309ce33ec02180830602064c69780af011609846944083832a139c2aa8cfb0d9634d41f190f1044a010c69c80f7160a16a438c87271a7e165404182e705e634ac69686b303de18e4354837107661804657860286e31aa42ca83e3160a154c05790f92386022c82f8d2912f620ea041c19509ce34fc67d80431a721c840d581b3032634bc057808b1a520e1c1b880831a55139e390871905fe1d9456f83050e0e139c17f80f70e321c9c90c8ddd1c2a1b7417c86b31b921aa464f44e78e321c9c17c86b305fe1c843838adf0eca16a40fc80f709ce180c2c185df163a2c0463a82611b592c062aa849d16021aa45a08dc309ca1b746494b018aa615546488b01022631fa56fc76505fe03dc390871903661c9c6f0830505da0be43838e27070a1acc6e686a9185a0e5464f476585fe16a407b87210e322b7c1f18c1d1a2a123c3b290f1060a0bb417c82250e0e389c6dd8dcd0c02180c2ca86390d5232be31285cd1036170a60ec30505fe1c8438c870715be105c273c5a90c06177c2734adfa4320bfc07b87210e32154c39385551c1e377418282f90e0e38543598dc90dba1aa4675885d8a0633921b8cd3f01ee1c8438c81ab03661c9c17382e1032634bc1c38d2d07ae35aa041c7210e32154c0d581b30aaa0e2c36e837103261c1c04144e785fe06cc390838701ee1c643938d9f1be6375c18282ed05f237f435987071b66371436e83710d5231020cac1952432139a42ac4a52449139e2738855032a2bdc1388d2890ab139c13a819515ee21541388d4690ab139c0ca8af710aa09c46cf485581ee0654273885d15be2bb457b8855183a11fc6d24c1d95ee0c146d685930066109c1f887d310662bdc2a985550d4e195c36d86d11b36062c2a1485584e2139a3c4c78910a92b7e5768adf0c6e18fc18282ed1b812b7e57b82711b49217607b8af715be09c46cf80331b4e10a42c9849107e21f4c419885d183a0c146d64c1d8db2195a42ec633163a3694182863710b92b7e07b86a715ee0c1442ec2711b59139e07b84e70b2e37ea273c0f7032a34f413a8d6d2426386c57b8dab10ba15542ac840d0b9a37ec01984e70f9a0fcc2458c1c89cf07b4273485d8b623822273c3e50f2618fc31b8dbf05e238d20cac27509ce06540198cae832b06542738aed01ee09f456f885d1c3618dc2408dfb0d4e16548944cbd85fe37a242ecadf0c9e06542738aed0aa6155442e82791aa2062c380854290bb1c840d98727008a0bfc2d480b105da0e14326885d04f2098c6cd485d8e5606e42ef825710ba085c14d4caf9aaa0bfc13c8dd695bf0654273827918ea2b7c1828d5098eb35c4639c2ff1bd530761828e3496b70bfc3824adf8316154c2aa84ab15bd2d662cc85970b2a35541828dfc9683387c3548dca9633177c12d4aed894e488a4bdc5d70f251f462d88d588beb106c1f844e7832a34d46998d31006603dc2cb841b07e21f4441887d70eda020404c85530aaa1564273853f0a7a48d40b286d11a7a028c2e7897b0be9139e698803301ee165c20d83f10f9a1d745828cef0aa6155c2a485550ab22c6434f86a70d461ab469f84a51a6e12e464183fd18ea32143de84e909ce012c026843515da208c03881a1039e294258ccd31006603dc2cb83f10f9e1d8458290cf15930adc2e043fb8c5217d20cac099035606cc0ca83fb1a7234d40c88ac8960b16c46994ac9883e34fc07b87190aa61c9c35886a715922c065aa8507192d2b262aa8c9095231a9c3578dd4908b46cc21e45678ad6159c88844098b6237b21fdc409032a03dc38c87270d620fec6f78dfd09261a9c5488d81108a36040db85530aae1c9c2aa8cc119a2337c4dc84ad09aa42b458d8db3065e050c60e83151b8921162d981eb0d4e124c2ca83e309ca37c49118b1d159218cc4224a919bfa1a9c249859507c6155c2aa8ded0b622a442728df107d242b49118b1d1b662b2431981ef108b1e4c4224a91836e154c2ab87270aaa33046688cdf137212b426a90ad163a2c6c2be814300ea0cac87343fb8e4e065438c86b1081203dc1fd86a715212b3e11581fe95232b3c54843fb81ee0fec2d88e0a87f7) (ReplayFast.packedGroup 6 0x36042cb80e70f3636142ab8555032a00bc2fa841b0ba21f4c41987e71b0e0fa485692251af220766148d948fcf12e463b47d19b02165c20485530aaa156406984570a7e18940b281890362174401b83f30fae1f3c3bc87610b821b6c57e885501f2036c6c3456f8ade11823cdcaf71aea1f2c1318d028ecb036431c87e718511ca601d8d0a8db71a9c6ca45d18ba2126424d8dfc8ba3120c23d9225093237c22cdc5ab0db50f9611e80b0830f154c0d581b30aaa0c0433e81931531039e3948d5901ce166c39487d11ab1039e0c3857f1c16039c2ab85550c6e18e43b240e78e5235640f48d8300aa382c2ca81870b0215fc2be857b08121e6c41881950362343401e8b1d0ba238046ff83e50f26175c6d0808b005a035c073881d1b6920c63948d591c1600d42ca8235187242423cdc827046a165420488488e53360c0c385710db708f41fac03f0161061e0c38db516461b6c7008dc707ea356404182ef1c161aa46f686370b2e00dc246912887eb061c6da83f51b421ca40d882e904ce376a1fac1871b6a1b6c6e382370b322c8c7008729032a06c46868ded007242443cd87d5106211fc1fa483195ee37fc20b8e0303121dde01d808b21291ca60c38db51646380436d8dc7006a08dc2cc90910f361ddc365c0db1ac5124e2469238830f360c02a84090e5606e40db8727058e124c6e3832b0442088c112823d1ab241dc2cc81871c161b2c06c803521221e543cd87770e52380431f881d04ea343240ecaf71bfe0f8c045881c8e53489423d8728903b1e9c0f78793059e17348bf46cb9b0608f46ac859b83620c0c1398dda830f360c11e864f061a0c2407981951a1a022c0c3807323a1124e6c184850d9620746ac82fb1c1616546c1863909261e9c41d859a903b1b2c3e8c5991bda126411a87de8f2345f484846cb9b0608fc0ca81b108e234322b4d0770445124e189831f1b6a0364166448f806e0fcc3e687a701b20b3427990ec881316c4249848f1c161024365856901061f4236dcd83047e01543d045698d4e15842b487908d971a9c2b0856920ad123e24986cb0b6216cc2b085690b5e155c2aa848f1c020fa485686590c8a2c142048479006e035c1f987cd1b0636d43d3921d0909123e24986cb0b6215842b485530812123c36d84ab160a036c01b90ed07e61f343eb87f30ef2118407f84d509ae0bdc33b867d19d60e7c6ed481b8cde150a36dc48f08b21b2c17e84ae891f102424986cb0b62158440d848f0db615842b4855301b600dc87683f316661f343eb87f30ef2118423180ff09aa19c4556481b8aa6155440d80db006e43b41f98b330fae1de407f81650ce2150240dc5530aaa06540d88d0d0f57062429f44938b6211ec2498e0b244a206c70044938b621204249849b1c02123c57681b08d9716c43d58e010d96206e23f84088d9716c46e386cb01061f4411b856108121f7e01c8d568f571b2c04187d1036216c46e386af0ac215a432c92231c16102423d8791807244a2365c5b11b8e1abc39387190d7206dc2ab81ab0aaa03cc09c814711821b2c06d80d90ecb38048568db48d9706dc0d580f3028e16c46e381390e4e1c6435c86af0aa62c842ab8b15099a158487684088c7b0a6c8ec4485847e439a106c1b10106065407b85550cb208346b08cff0d9648ec6ae8d551aca165c20b84850c7a0fb2391c08b04b1192e32586df8eba43da106c20d03620bf458645c3890a105c715420d836219641068df1041a1b6c0d881951a1637146f685550d9637bc07b923b1be613942ab85550d5e12e4668420d8b8603dc2cc81b10cb206542aa8039041a4244365879b0faa0fc41f9923b08fe385c20b8e0c8db70bf40d846598952488a2e1c23501ed11c60a180d3220106c6041819501ee33ec69185c31a7a11c42cc8d31007219643e787610b4e06c412f8d288cb315543658d3507e20fcc20b847b244e34e2238cd3f032a33ec2e18d3d01ee020c69185991a6200e436d857508e219641f9447188f6122c2388d368db7348c01c8d3f0db615543658d350b32155c36f83f107e6105c23d848b1a7234dc90b83e9215a0c3a36fc5550d9634d41f1859903d22c143e687cf0f261d842eb8d290363166458285df046a06c232cc7d70f3a1f7a2e8c5550ab2023420a45c3810609dc69140838db203dc04185d10b86196469e8d310b2e215469b8b050aaa15648548d350b9e0f942d582ef05f634ac69681ef0c7e037c3c887ab059a42ac18a823d1a4d1966698859710aa34dc1f285ab160a43c437d82ef044a18043018d2b0c4a17340f7863f103617122e1c6d90ba2170c32c8d3d048243c232cc5e90db215642e885551a7e42a469a85c301ee1c6439386b10d4e0bcc32c46db8aae155431b86391a6e488469545c381ee1b642e880830e321c9c3598d3f1a5a1aa42a985570aaa15648548d350b8634f432c818d015a34c420c80711fcd196669e8d3f0e421c642aa85591a5e1c1436d8cb319ca100464f45c39a7e34b43548595160a010c2a9855521e2089436f818d06162c8c69b86370cb214f4300847b0c4a196c61785c28cb3165458286d10cb220f43918d308dbf1c8438c8553035606cc2aa8543015e1c040458d2f07ae0e1c59f46d98ba2010c04181f901ee1c642a981ab03661c9c2aa8aed03121b6490c82ff15720bb417c853f0a86)))) (q (q (q (ReplayFast.packedGroup 6 0x22c04390768d5b1c9438f864d0c2510562f08414887702dc21d46598b660842325c2e305be064a31fc8b3116a163a31dc1c3039a07244e846278d3e363a30cc9af09aa27022fac5f50846106480645f59ffa10747fc459b838e072c53b456f9fd62c847f584d119ad159e30c858e89d307948e644e18116096a254c7170e3e1c0a248c7470d6111c63a9920c88bf0e140d68326880b075c1eb43f98cee1ada1f2c1c502e908de0e791b883ff07140bb41e9838645e20c3ce1515ee36b209ac6390599028e2ab85550a3a141c641407d8aa6155c2aa8b4d16c2140c5b1400d81b63672004c00d001206c432c8083032a061c2cb80e700fa34146898cff245a18fc06f84b90072357a03ec00d001206c432c80e7041a020c0c38597009a0f8420487cb026a07a401c80a30f9a1f5c3e787f30f3a1d840ff83e500fa08dc6e58dc91b5e374c2e78c0e80fb196420485530aae433c5c1807d0d5e12ac6e58dc91b5e1f846e643e5844a42420ffc23f08e104d61f08d4b1ac235b46ae81ef097218fc06f847f0b9e15ba07cc7f308c1028e2a9855507e611ec3d5847f0922385a006c00905e206c2004c1870b2e174401b83f30fae1e74004800d16460bbc05180db1ac207fc11b82e51b95028e2e8859721d9003600481870ba2165c87680d7001a036c06c8db880fb10242a98557219e01ee5d984d3176900362ab85550017191423c4009809a061c2e88597006e0fcc3e787610aae1554005864508f20054004813300aa165c2048077044a433c2e284df09ae0032004c1870ba2155c2cb803707e61f3c3b084090aa600242e084df09ae114c66a400981a6033402680e7030e174400588550aaa19142ab8479002a04dc09a81390b2e00dc1f987d70eda1f343ae86290c4e12a413a8009242601ec2d383e5006e35942749211014501ee6e982fb1ad900262a4800900fe01ec03e8081102e03e44228af719e503e62a4807d010233d4422400b830e17440738597006e0fcc3e787610272002c26b84b923fa372c17d80f88017159c099804d00aa061c2e880e70b2e00dc1f987cf0ec21f4c3fe87cd0eba10242a985570aaa15641fc800b199a13840068cd50b8a114c1128c85182a01dc20080130076103c68882751ab9003638c85530aae06ac2df8bbd047e01cc8508d41058a3172005c597006e0fcc3e78761026e1f343ae840907f20ff4025859b0016003426f85c10c121d042ae880d101e1fa441f843d0c4a03cc25787f307c2155c2aa85f501a61014641845f0836344a202c64f0aa6155c0d581b30aaa101420087930d861ef43378c8b0a86430c1c5818e8beb154c2ac84568b37165c20485530aae155457e8cb5196e17043a086090aba20343f48ca50879159e0c385d101ce165c01b83f30f9e1d843e987fd01e61c642ab87270aaa13fc2578afd166647f435c82fb0ace13848478cb48acf039c25c80f8830f17d407981b70aae06ac2aa859b1be22154912864508f237cc2b38d5505f6051c6e28139030d159e06b80151be617442cc80350c76166402680550ba204cc09c8dc5047e01dc0698d0b046a05b42b3459b8bea1744026859b1aaa192c13f8dd70d5a04e417b8dc48d5b166406d80350c75192e2fa804d0b3635543948d0b009a0154069864b026604e403b823f1b89192e01a859901b6174431dc235210d17d6073872b0e32155c2aa8195010606c41068d0b1aaa19646fd8df1097217d42558df30f9637bc27286310c52333a2facdfb0e561c642a985570bea18c43148cd51626136c65c45f58e32155c39381430d723714357823700ea2efa2b3c03521124242274ccff02da3592254c3fb1a3911761bb832a81f308d46b0404d81ce10242ab85550f3636146c085970fa211ec02683e9215a35e427483f30fae1f4c3bc876d106611740d88c291b2a21543228d8908f2105c00a84a901b200742fa8d03010205b405180f9019a159a2fac555009a155c1f490ad1af21f4423d80e71b02165c27483f30fa620cc3cd845d036230a46ca864508f2007406c84091b0a215425480151b12105c06990ed0acf165c09984d700ee08948d344a99b1211ec1f987d70ef21f343ae83fd001612a42b387751a05159e23d85530aae06ac0d9809902da064407c8b6316ce137c33790ca895336242ab81ab0366034c68181911775117657684a91b12365436d845c89d300dc01c80831a8501363e8847b1b02165c07384091b0e12e402687f50fee1f6c3e983fd00020fca026c0e71b0e12e43e8847b0f3636142b38d03032a036c230845f0c761b0c27480e70f3636142048d810b2e065401785f50f9a1d741fc843507fa012c02687cf0ec2106c67885530aae15643258457190e01cc15b8ba28c97154c2ab8c850812152431284530b82294435681cf214d159e07384b90fa211ec6c085970f36361420485530ab2034c2b3841908ae3644312864b0f9a209c1f985c1006e083436d456781ce034c25c87d108f636042cb879b1b0a33c41f084090aa6155c2a4855907da1f343e7875d0fb21d841fe83f90ace0034004804d009610d43c9840b0c761b0c274845714a2321431281cf0b82068435688228fa336042cb879b1b0a039c2ab85550fce340c3e88d890922105c1f687d3106620746c384b909ca32d240ec5570aaa0fa48569223244a35e440e81b08fcf) (ReplayFast.packedGroup 6 0x7443e388150aba13fc28a851b176e45045e54c1d983a3dc255ccab9173a0a845be4bab8bde17c45d54c3589be2792617c86d0c5230b679982631cc130761328f30981f02ac23ac0c508e92eee5db82b514c52d9e1d680ac96c709f41328e4c8dab1cfc0e486d4882b1c7c38b841496c32d8458f84d916112d8626f84dd1985123e0d7848f05292d6e5ad8a0d053e288a5adc2a3056a2df258ec9e505462afa58acc670542300a57ecd4d14920a845114ab985660a7c5f142cd859a216450649ad88023afa42fc7170e4a1ae241ac6870232429a311c0bf088e188a3d4c17f014d1b763d187dd212d1b5e7b88f270b663d9c7b0804f0cb21e8c83987dd104e425c26b90ce8dab13cc8f683ca8d4b1c5c39286750d691a8617b85ac891f0de4048916688eb022c14a445f83ae02b220ac5350e050df60f090a081a3063405640938e2e1c94358405380a60344049827b1ea6099413d827d0e2e0f542b9871f0e4a16ac38286b31fba3a847d284e1011609641478f85045a0df420a8203167e0cdc5c382d108bd10561018b9c86fb09ec13e8ea107aa0aec15e85ef01a62932049c0930b5609ec7a94093812616b2171c2e3031d0b3615c82b51739024e2b982f904fa09ec1328ea120363ffc7838fa509c20b841b78fbf082a18e406c900f059e1064049429182aa0e12102d13d052903460299019040a03447b882031fe60f2439287170d66414c7148e2d07aa1c7c382860704c23eb454c8f8b045a2e845cf8b9d0dae1b543508834840b16ac7b840d180a603441018f70825b030414a40d18e3e1c5c3828053203215dc2b98261040a2c147ba8f330116138412c8621052204b458e837d05ae0b3458a82b301a10b361308f33160a022c89080bf23a10346396872b173a216401d80d1234504b61308f33160a022c396871f0e561c5c15d82bd056e2bf48908155172241e45008ba117260e147b680a503aa1b7420081bb1ede2e6409684fd0a6211d2102c26104f215cc3528ecd1f5a0adc4d684e0812735bc3d440538ae60b34029862904f6099410285ab160a3d0c795808b0472096414782430125081602982cd04ca09ec31485730e3e1c5c39287050d6608145828f571e863cac04586a9047209645e4828f0485081610187250e2e1acc132827b0c520f541028239173a2f2419b83430d522e1c5548fa902462a64196420584ca09ec3148f8f15323dfc117885e80a71c5c16683d50ae6014c2d58f55160a3d1c130823907923ccc0458259051e090c5ce82bd01a62802029c717059a0f5439286b300a63d547a38f7504c208e41e486a91e662e7c6368243051e2d62029c20316b6098438f87170e0a0f540298b1504722ae454c8f9a80a71c5c38f870507aa15dc396872b05760af415282b7091e2bf45008b7502aa477c0ea80c1070a09340dd80eb040a014c0164b5b8e4a1c5c35983d5203a3f7c354823904062cfa5acc2bb054a2f9259fcbc905762e7a55cc22f04723e0a166c2cd157209ec1328b59160a2cfc7954b5984060b325a6ce9b08323a5a5a0cb411eb6108472a4b41884e106472c4ab9859a2ae42d58f55160a09847998b3f811600ec03980aa9603106c7514ad1811602aa55cc2cd040616b2556d0bb08ad270681c904908363b42166c2cd138218a4049822f04f609947908a991e55024e2b98ba7160a09ec1328f4b1e56106427080931e9d27061668f55160a0984799884381161ece069843f807602aa049c71f087e024c20842cd859a09ec16686290e3e1c5c2d5870504fa099442f822f0f6639947bc803f0116210a3d9ca990f66434242fcba70be62f2a3d9c71f0e561c5c55642cd8e3e1c5c2d587050ae60b3413c82610d4a0adc11782e1163a1ecc73484e11ef51ece38f872b0e2e2a64556885e8d4b1c5c35287b3135b0b8458e47b38e3e1c5c57e815515a11a962478bcb072a2e3a247c2bb15fa44845d0839517150b3617c85ab0b2215c4800901d1e1200dc25183f30f9a1f3c83987a70ec22ae41668f870b662c0415285c4859b400417c8f09006e16442d5901d09460fcc3e988330f9a1e9c6f38de50c0e08244e089ad1f8218e406c9081059e0b3432e86a50d0e123c36087b2963b1c7c38b8385034605541ec8b15056631bc1cf8b46962b2f2c1cd8b9c938315cc17089c095730be4784871f0e561c5c1178ab91f0d2c368ff83f0960b2c1413d82791cc12c16729827d1ea92c0632c804f200d2a662b9857115312bf615d82bd15be0f640f08a11073e27aa56fcba1073e2cb2568c2e107092ae602a88490f420c4c7e0813581b204d2556c84901a60d3460a44158e3e024c1c1838504b20584310841495330a3c10f801b04b1270638f8383070a0a3c0488258935f0a3c12b49ad8aea15c418f87a1003a0b724c3c597234d25ee2a791d2916b16546ad420f845e083a249c03709251f7e2cb87de91671414568486d9f1230d2426c1c522ed21268f88e768eeb0a8c3ba456f962215ba006c48900191aee2cb912e87830f0435d48318b6647e240ec3bd1a49205e05e9188900f053c8b147fd8a1a44c23fbc75721411fd6291884c86e70e5c1b947e78e96216a3edc745100d1b6607986d88fa31d3486c47bd8aaa41c23cec04d1b191e6e1ad83b48eeb0a7c436476d802e006430947298b420fca36dc69b23791b0e3438318810f)) (q (ReplayFast.packedGroup 6 0x169c23b8d3319be137c67d4d2f9a5e2d6a696c0530b4e11dc6998cdf0e2e34b469782b71a2d34ce38b872506be1aca696ccdf08ee014c38b8d2d1a5f0d6c67c4d2d89be32ca695c2751d9d34a6883855c9a4f0d4410982429a4b0d543594d239e6a098c7314d1b856a27d268cc2b514e9281615e8a049a2f0af45054d038396071c5054cb3856e32ca67fc4d5177d33ee5e482b514f533e61ea8cf3875e1802678ccf11ca2097c7354cf184ea098c7944cef94ea0a8c6014ce393ea0a8c59d4cdf80a611dc8f1860099a70a9415e8a24999f0a9415e8a12990b0af41528a2097331c0427446dd8dba1292535c3b10c0111de5cc8477059a29ac0388aa905662b92535c477059a114402985a70e2e1c943588a6b08ee2e641598b3f09be2f0a535c477059a2e6402984510b4e1c5c39286b118ce137c59f4477973201cc03a84770fcf279415c8ae488ef014c2d387170e4a1ac40398b9900a61c9463984770572321426e8a630c021f9c0d284d7099629aa642c0730572321223bcb9900e631cc0298725199e135c26e8c5f08ee315a667ca9918e5321e1a1833518412e6615d8c87059a014c2d387170e4a114435882b7173601c45cc4c878576321a23bc4770c01321e02985a70e2e1c94358807300ea0af44ed8629190e014c392860109ae13745218c1d08ef1f9c0d284ca825304a423b4c8780a6169c38b872500e6321c3588628990f0af415d8a4709be01d44ed4bc184260d2c1214bb782321b0a5cccb9f09be2a825cac2c70d852e1e0e283932271066e3a2819a96cf31b45728a9989be319a4d7c53919a51dbe3b7879186b60df23b7c76f054a0aec558476f95ca0a8455f4205935e3482029c57900a601cc10245218a421baa33fc67f0b5916de78887c283f33f8c7498e8b08323a32029c20500a616dc13b8275044a1dbc0fc886d0b223ae43ee87911a4126be413907309491f7601c80311d5d1dbe2b9876f04ee419c13a8b67054a1f741d089ae8fbb07e443682250b2239a42d98eb91d5e321c02780390f4641cc3ee87d5104e2e1c1fe47a986b60f6a3c4c35b04851dbe11281f90b2209dc833827515fa0a9415e82bb051e39a403a886d13b63ae47578c8700721e8c3ee86238faa0fcc26890968b6f16dc38b845f015916de029871704e609dc12f8afd0c4200ec05680ab01161ea47d340cf8ede033a252c5b722c9081610286230f120814029871f04e609dc833827516ce2ae454c8621091e39a483c82271d7e12945ce8ba7176210045e084fb09fe11445e18bb703a21d142ae880f107e2e540498ed10d562f225cac4ff0c9e1bfc9078bca894b09d413b90671572188483c8ebf044e1c7c15d8b93172210045cc84fd09f6089c2288b9b03f201c455085ad09b612945ca4cc383860e7441b46238ae615c43114ca5829a46bc8e3484d807602ba3c4c0d30409066e84e83ca82f305e40cd817a8cf7152c3c4884c862f1c7c38b867a840b014c1028317044e09dc8338275153239a2625c4ff09d12e1e1f984cf219d117e1d69120862f0b3438b831707aa0f6c85081bd03ae0e2c16683a1075e117c0c2827704ea0af44ff8a0b14221d048b6431796ce312c5ad8621059a181c1af834907420ebc16f831717622cc45e58bc9170e2e3c12f85510e66463c1dd868719490c5e303818504ee097c8338275057a32cc68d8d1915323a1450889ff13fa1cec7348317231e3296360917098b3052c360883498972d9c1d682cc96cf09cc13b82751d451a8628f91c90f0605ea22fcbcb171e2cc45e1827708bb1b0428f90e8840b0b345b382cd0e2e44840564185856e0af44f540538e2e014c3508185040a42840d2820308be2d8c12185730ae21c9402a828f135e11741114c2d99ce2c9426a8cd888bf1c5c22f4205830a01cc35081850406081260ec2bb057a2902102cafd0e2e1c94121828f183a081435c86af0daf31cc314c2bb057a292a102cf4704ca3ca2033c15900cd061635080530ae61c5c0c2862907b642841be81a703ba2d6c1028b5b194a0a2438b872510da1b5c11c8aa91786137c35c8bc8840b00fc60a807707420812314cab90c420a242c88c2d16c621b46528a990472312c2d98c59009e1964839882710da171415d8629172130b616687170e4a16ac35982e7198630b41948071067d30b639287170d662cfc38f872b109245740a08c2d05760adc55084d7172d330e39287170b561acc59f8c8b995e2ea4353827d1d21061635080530e2e322c01d90a106fa077484c8184845b08e41168f24997b30241518a7a9967283c15e8bc8993b327474982631f3532be74a827d1fe9329678d8f46993b09f41328e6a88bf42841be845e940f0af415b8a0695fb2bf415d82bd054a285a616cc2d05660d145724c2d95520d0c5ce405980b2088259fcb3f05660adc6364b6396c630b2645c0d30599321e02786588f5306340ec8456811302243d44c8589be29d2641c08d015531fe27083a320f531ce53d82b918d930be6398f608c5321b4617862920f231d67b08e6108363db2639c27d1ca9316672b827d1ecd1a8602982f30d41312e793827d1c951b5e43682bd056e30bc31489d315321b5a5adcb5b057a0a9415b89fa859b0b3442c82bb057a280255ccab905760a9415b8b7498732b9c63484db18b12ede38f8717173a2f0c5d387db0e8a) (ReplayFast.packedGroup 6 0x3e3c1328fde96cf09947954af3a0c24342550cf1b15e529ee2338a7b08ba185c0398b3e85230e9c1484a7b88ba0adc26f82bb08ce01cc550419d838a1574408880f0f5e081c18d819d03fd0a4616c82908c0b11ac16c864c8a97134c5cb4467817e11762a586170c421c5c5b3845d08ce31cc67d8cb114f62c9485083d5035202dc0e781d7071630845b783bb0232026c1d78ced0d4218148e4446788ba2d9c47e86170e2e1c9426f89e505722b9485081a50ab6134c5b08467162511765b38717057a2ec431489e721420f540e581d7071627dc1d083af1476117453f4bb1857a0aec5b3871709be276c85083d5037a075c4e8838b07420ebc4ec89e908bb17bc22e4b678c2e2ec46ad8b6706b631ca5b3cd5b0c2e327461a855b0c2e0ae45b34d5b9762356c1ad86289ab70af415d8c9d09be276a64ec35b1763185c66f8c9d09be2ec264ec61719be137c68d4bb193ca0ad45544a5d97620ad452e48a7914e0cf449748fd91fa01cc30b80530e2e36a46ad90cd1b7e370c64e8dcf057a24e419e88bc9b9f21d419e8866993b006401386171b721c5c85081d7014e0f5430d805307420ebc12d8d8b1939370e1ad8db89b7f272415e88909ab707d40f98295034e356c6decdbd111a0ae44b44dbd85760af443d4da98c2e1c940d48da9219a36e66dc896b0572223a6dcc2bb1b4b0af443e48fd8c2e014c6d28d41219a02fc478c8f112d60acc47e48f1856e0aec4784da580a6185c66f8dad219a137c6d24dad8c2e0b340298717002e07d40f9802503e20a540d383d9075a0ebc0538d8b0b5936ae43782bd11f936a60fa81f303ee473a6d2c8bd056e226a0c2c18519f1337e6598cfa9777337c15b82bd1421281e5038bba9b431bec3014d9d8a720ecc3844d8d8c5a1052356c3a90d5936062a888070d8a3602356c6110e3e0b646c644f18802053c362909b09e2116416386ac9b3711bc3de4d8d9b1a0e0c6cbc15d04b111ce29d84729b2b0b1c6b7446788ce13226c8c717074236346c7c1a307b13636308871f070a0e1c0fb82d904b2009c30946678e3e1c5c29d86670e05362e2ec85fc9b0f0b441c244158cfa10526c2c1f303ee0ca26bdc71f0e2e35ea60dc71f0e2e306a6c1d1ef0d820e5c42586e48ffb153c3fe86bf1b0320044124d7f86e60e5c0a591c49af71c1430ec5d90bfd159e30e85669af30b641c24b01a0222c048004d759e2e11fc7874d73874e0e121a5c67908290b561a5821305a935be38f872508ce19ac3264d6d88d619326b5c7251a790b5616a83289ad31c5c39283630cca1aca6b1c3e90989357e360814b214d06a61a891ab042606a26adc35b2141355e1ad83af07a9354e1a6915c9aa30b541954d4d86ca1ad26a3c7170e4a19946a1c34f0d6935060fa81f3025934f623384c495af185c30d8a2780a617fa4f6c467211511de69682a317c107a605081e880a711dc02986171a7a08944f6845315ad11de02984531a7a11dc029861700ea289a69ec4770e2e34d269dcd3b056a0a7c5124d3b96fe0a8c5074c5988022112094c4cb025213125d7c08f04b11df6050877c971b201c8c68816970b1afc0a686e510a7214c0ba45b78e660e6c0e485b7106f0e6c1a18836965f0ef45d78bc50aa21ccc593834907422cbc5c28c59171911de23b845300a5316605e81bf18b1340e0a5883496c71ecc2d645218e66195429046a589ba29020bcc0a1073e03d40bc45ada0ce2d8a23bc053089e16b402986171a0634b402986170b5a340c68c84771a760a8435284df144934ee02986170b5a340c68c84770d4a137c5254d2d948e349e1508a209a33275415089da9a0716b402984770c2e0ae41518ab117c21a9426f8be48d4b0d8c352432f86960cba5ccc533229d1dee3bd813a96ef1a1c8f745ad80a611dc30b85710e2e1c94101835b07aa428412181a500aa088c19582eb0c5a16b25b9d18320d60ec41c58aaf18fa2b0a0bcc5f30a4e05e442986ea88ef014c30b8477165727b45138ad785660a7c50b4a2793da27ec1508a0093db0ad415c82a316e90cbe1688140825f04bc197447780a6185c5b9844f164e2e640568477056a0a7c4ea8a19144227b4513851b0be6072c39b839f01423a8c82783a1142911de23b8b2b140627ac50585f3073e028456b4b2b85462ddc5bd8b2b013e17cc1cf8ad79d460e8456b4b99875e0c5a5b9c62d00a52c9e1d6918295af156c56b89d3140627fc6818c7c95af0a8c0e78b7318fa2dda23bcb8105462842029c71708ee34d4029467b9a322f0a029cd2d173211dc02985a90b4e1c5c6998b250cf60df405f835b152b2afc14f8aa88cf71c5c30389e5163a0ad4554835b1a4e0f541ed8acb07160e841d783ad163e0eec3438ad7164e2a5439e814b0d82026c33d4d2d88ee1c5c6968d3586ba42ba696cb9908ee1c5c696837d017e0d6c697c2b7054a2a6a696cb9908ee014c2f487171a360d6c1ea83db21420e2c1d083af075a06f415e89e313b227a422e89d09a370adc15e89d299f3346c5984cdf97960ad453e4b9980a6180423b8cdf21762e640294cdf99be11dc02987171a5e34b402985a708ee34cc66f85a90e2e188467c8a75195a346467381c70aa202dc5e1835b1a4e090c1ea8c1f04120e841d683bb023213cc61d8b6b0f62052c0d04cf980a611dc69a835b0e2e33e269acd2d00a6))) (q (q (ReplayFast.packedGroup 6 0x26bc4f746a5947a05941c980ad014239b43518d8d14811a8e05080f50a4638e473982ff0e0216b233cc679144a0ae45f2467985460a84525466b82f21c5c3358d571a7519ae47e834a8ccf05e41a583db08d6184485d80530e2e117c6c882f308ba180c05685ac88d70d6c5ad434b88d6478c235834b05460a7c38b84df1aae282a254c35b07a911ae1a5829f02f21c5c30384df08d61854254837d232e0d6c5978bc689531854151829f077a014c38b86070e4a29e4445888914b6282c39986130aa2117c1ad8d9113e6428451b81a5233a1b046a887b9145e1a1c412446b89be0d2c14f82d902f21c5c67787911785119e22f8ce30f222cc21a5c1790e2e0d2c8f183af07aa0d6c26f84a886971c5c1a581e107b20df416c817900a60d4416f84df123e248430984dd17e635bc26b8bf886970b640bc834b06620cf438b90a1034a014c1a8846709be2f32233c7251b0a354430984df12410d2e16c81790e2e0d2c23384df164e2ce2233c45f16750d2e1a580530c0e06fc1a886151b22137c5108c0717de2f345e987330d82154405b83bb1a050d2e38b846b08ce0d2a254ca21056a2dea233cb2708cd11ae0b2835108cf014c38b87251b220d2422e90a107aa36140d2832b1aa20b9c3b68613004e029c678435189be300a1a5cb3b16b6075c1a890a085b305e416c82a5056e1c5c1a58b7f0f222d621a5c34b02f2114416c445d8bc6095a1a5c179054a0aec1a584df17c10d2e16c82a5056e1c5c1be84df06b62dea16cc62516b62bf466984df0f5232120bcc61708ba119c0bc82d915ca2c7c15c845113c90b660bc846708ba0aec15e8ae308a2276a0bcc34b08a20d2c16c817908ce117430b805318ce185c67383430e7e07246a08617137e433423586791af60e2c1e587c70f0e187464a866709522dac27f852f014205dc0a68cdc88d7185c5b0434b8c2e05e42338c7305b211741a5846a818f006c06391668697185c6de8db900a60d2c30b866b05721374531466b8c2e193626e8c5688d7319c15c8a7485b311ac228846b00a6185c6c5817908ce1c5c63982d9057229f40e488370f8e1e1c1cd84dd14c6066405689f514aa149c05081770be60534764852914e10b6630b846702f231cc0298dbd1b724334235864d1492071c63787330e2e06645a38c490a4e02842f9904f184e135c16c8d6f18bd193630b817908ce315c26e8c7288d705e4233845d0c2e014c67389bf137a33a46338733219a0e6c1a181c907961f143d78b6109ae33544f68c1f0d0e04646ca831882f31934228864d1a8205e415d846708ba185c310805312ce313c8668ad708d619e43338d7b09522d141c584ff0a5e06fc6318c47029a10042f880a102ee1e14217446b8576119c22e846a8c9b05e415e82bb08ce117430b80531b7236f4523864d069718741a5464d88ce18a415d82bd0d49181638b819882f305e422e8467056e0aec2288073173511ae634829189ba31520bcc179057a0aec233845d0e2e291c0cc871f08ce0aec15e8179149a014c30b8dbd1b724334148846b14790a461ca8291146911ae15d82bd148229342f78621147e154402986171b7a36e486686290e760b3438f86070e4a148442582d5052228ac5bb8a3482f30aec15b846708ba014c2358d4102f21144310871f0e4a31a45a289671736313c635873b073e43342a885ef0cd60b54608833d0232193436086bf184a1814631464d8d0e0eec38f86070e4a207c410884b0f5e1b9c3618513058e35b4631417988ba119c15d846b08a231a45a28c6b18aa1cec32a8179188d11ae02986171b160af415d846708ba18843928629059a36e46de8a3f148e29344f7873b219a15442f7839f0d46307433582d514560cf408c864d08d60ed416c8d6f09ae290a235d01d08d6405a326c529148a452451e446b8d0e0eec38f86070e4a144c3698a45104211ac3d78b950c991a8e39d865502f228f2233c0bf08ce117430b86a3163e27941ed82b506b62aa2351c46708ba0af468d867b8f52278a233c61708ba119c33d8ce707b602fc1ad8cde8cf702fc15e846708ba185c53b87a91965119e38b845f017e119c22e86170e2e1a8c33d88fd875e42ea33dcd570cf51a8e233845d0c2e23f485d83db140a13a405684ff0d460d6c67c46a38c42185c23380531b16181c1ad82f505ee0e841798a5d1b5a2eec871886d0aa21ccc86684d70d4e1a8c6b58d83186128161ed835b09ba281a47ec6170c421c5c303867b16d632b46748a75035206fc2a88733016e0d6c60f83d507761a1c08c83a11abe30ea40cc27704ea391a3edc53509d1119e05f846689f319540bc4467857a117423384f90fb61ea444444f988ce06a439d82bd08ba188438b860706b60f6c85083d514b628bc0d181d707160ebc1d085510d0e27cc53c8a3723de17bc360884b0dc61b9c32a84ff0a26298427c8a6e8fb7119c15e845d00a643343d4888a88cf1cec15e82b708ba185c3108607140a345c2a890bb0716119c4fe83af07421a1c5dd89ff23de17bc4258c4b23d1119e1a483da88bb185c22e8a7b0fb6119c57282b300e62aa23edca7b11fa185c029872508ce137c6368b3f05aa321c3a28bb10c3a20643e487db07360e646768b6f0cd2306a5d8c1cb0aba326c26a851d0a06146c66c8b6f19c2366c6764b97972e09ec1308f9a972f) (ReplayFast.packedGroup 6 0x128c893865e942f2b6c26a8c42942b285455584d31549285626f8cfe940f13445de4a0585660adc62449bd8e4a26f40b849f384e20a1479549ed8906125482549e59e96106c7a7459d8b3a165c7b8459f8b32167c2d2903693af16e410f49d1845635da334c63721010c5e38f87170e0a0c5c3348612938f00a40fb910302c526f63388490914f229c81c8481205d229e23f84972099217601b84a321010cbe42e832e90b7141c63c46a183e2080401644158d42216a148cc390522229a197c415065d09a67518fa704d23d52350c3430d4102be00b8025015d0b8e30282e292db24dc4c888df130225244da86870a223602453c9bd15c518163028343114d22964b684df114926f626c8adc935f32ec26a8b0a82f72b54588817b160d23f68818d9721bd217620a81c903862a4a429c8530dcd216e59e8335152d119e8e49033231d056e0ad846685c70b8c460484f8a8612d2412c1cf104920de8638a87109e10a4212902882bb05747f64825813a147489b46a58d4a463a3edcfd31fbe10647eb47bb9a921eec62b47c5839206fc4f747bb855a2fd23dcca4114c60abc50e47a989be219a3c2c0f306191dbe3b789d706860cf4515476f9496279c19a8a328e871d0c3c282c50edd1d0e3a18a748f0b319c1568c028edb1db467e89db055e27523b7c2b117c11db657289e5055a2afa3a1ca21055e291a384c13314d91c0e00b802501511a8e2a88c588d432a2419b8a848c0b229c19b88a085c725bc19a893a82bb0554171838480cf057403343cb8e860f2a2f1c5e30c09199e4e3896d055e249a326c73f079518762838c448c0b470c67545e3a386327c8e1885c8bc303a408a459b8cfa1c1a2b3cc2d0b36159c58f459b89be135c66a456789a62c4a27cc5ed1165119e27e84fb08da151a22ecacb066e2b92136cc8704d910560e881c503962a221a5cd63198d0cbe57181bf168905e60e286a082e30cbc0bc81710e2e0d2c30b8d3505990d2e197817902e21c5c69a8b2a865f01c40b842d98bc609620f1c2771f4d05e603a817082e7134c521417182f205cc2cd81711a5e2a520b8c17902e6166c38b876f02e105ee2698b0282e705c40bc871705b2078c14f859b02e62ae45e481e107b2119c1d091e3071606fc5c78bcb0e660d2c2938ba682e705c40b9859b03c60a8416c87170f2231b40bd8605153105ee38b87910c9a31b20b9c59b03c60a8416c871702e21e44636817902e60a8454c417385421c5c3c88b47037e014c38f81730c3a312420a80a118de1ccc1cf85270be632941a58c65184e14a40b08ec909f6112c2f090a482e70a8438b8791168e06fc4b58969077a014c38f8c5701ea13e4637861d18920284291817b0e121c14295866918ca159c2a6814d18a205cc05e8781040e1e343ff811b0232201c62f8c13065e309a0bdc2a1168e315c6248523014203d40df838b075205ec22e8c270f02091c0a587b70d460dd433386c51dd214ac63244f989f23122369c3e90959199e02080af0a43008c08a43519dd63bbc3548ee08523137c148434ba33a052c36987bb04fa44d20f1c2d902f2014c38f87170b3630240f18b3b0c3a0d2c1d884df1b3a2c521a5c1790b360b645f581e31676302438b8c0b08be17cc5f181c9073620dc3e1883f0a422fd426f81991629078e16c81790b3630240b883511816199c0f187db0695078e38b84df162a078c42d46678b360b640bc8c0909ba2fd21a8c1bf05b205e42cd8c0902e21c5c399835103c62fac2f985270142413c5ea84f917ea199c5f1867b874242ea333c39f0e6606fc41b87c3107e471c2af852917f913e639984f886a30b640bc859b06a230222cdc45302e305e438b817109e2166c151829f13a6355c2cd817105460a944f2829f13a605e427889e9164e274433d81710b360a8c4f382a513ca014c0bc84f10cce2772335c51f233a1b4c3dd827d0f0e2e1a333c51f0e6617cc3698d9113b1166e0bc817109e2275415a8a9b0b361ea455e459b93aa13c402982b515360af455f859b0e2e355a2cdc1cf0e2e2b0c2cd8a8316e62aca2cdc09b0a3e47244078207170e364455744f19a320a8c15c8ab082e305e40b884f10cce34ec3d4805302e205e427886670cd60a8c16c8cbd0b3629fa369c39f0d5b4674352d06923d1166e53b87370b361c5c52b851b0be61574407883f0d4a27dc835918314760e2c8f446a594ae17cc53b851b0e6e166c050904f1b2228ea335c17905b205c42788667197a34ec51287a902f230140bc8c0d0e6e18540e38bf117da146c04f80cf819e1572278cafd08df19e423782a30542137c2278a4688df19e423784df1442113c57e446f95fa0ae4237844f17c111be26f867882e305e4029866b15fa19e435286d3057205c41ffc4df08ed05c648389090c2618545ec80b7038e1c7c38b866917ae027c0b889af166d05c648389090c261ab45e883b90cd22f5c30a8bd90aa21c7c3038393029636345ed80f502e21e043db87e90ffe1da4278843d02362f7c1ff8bdd0a5611bc27a46d38d4a05e4335867915fa014c50b86d309be34b2369c3430e7e072443888730c26185450d871f0e2e19a43568a1514320e341e587c70f821efc3db84f1143e14ac31687028d4b05e4335867915fa014c38f871705460a8443d887d0c26137c52386690d5a28d422e82470d4a)) (q (ReplayFast.packedGroup 6 0x5ce0b98a46854f211c1538bb0890f031424342a785520a9c5244bb194460afc5f14b9d875a434a5ccc0870155293e52984d9149d2e5601985970b662c325c4c4df13a52dde51b8f1f045e3d1251bc235146d2dd67a286a71e912b763c88adc96e72c6412b808f05352dbe119806f8b4a01ba50ec23314392d66060829a967f0714283855c967b0eec3438822965f048c02c40fba25a03ea594c38b04e62c12097c69b025d16ae2d580b0964b12e47e14b2189023f1a585c05720ed0386070878c84230a2c108477182321dc44d7436786ce470257ac14b072e05da56cc51319492a6e3a98a9a819b2bd456c8b25165e033257acad9167d2b9e2ab918a95b32b6457382b908a6279a56cc0bf019a279c15a8b0a8f070d2411040cd819a2b9c3c182b913cd2a5e28d90e88f071e0c2298b248f072cf4066c0cd017e279a066cb591642073c59482bd056a2c9455580cd152e460c1d1838b15b21b048a88af4819b2ca40b291c90f062ca454b851f019a43243ab8b8715b22dae1d084a896c3191c16e4b5996b2279c15e844f16492d6622a8b3f964a02fc59ec2bb15cd2ce62d385fe965f279c16282c315ce2c2e4f98aaa9613106c1f74b0787b61e6c1ec4af984da2c92074c03d01d12ade1dd81190f152a3662a8c5d09a22b8a519c1ad070922be2818401115715748cd84ee8f231e444ef88ab056a2a8a455ca8d161222ac585875306d242c40d388af11622be455b912b1466445410b89fb1c42169c35b4af98f220a8c4ef4aeb86be0f52455c8ab16122a363c882bd13bd22ae227879113be22ac54681c101362c1c575851d0e7a111457c80b7019d2c7e3ab83d4962b1b346bc4b138eae0df254ac34907a51e463c88b09054a02fc55b497786b60f4a3c8c757017e1e4455b829f154522ae1d681d707a60eb48c1835b15460adc58448a9835a063a3afc6710d6d18f645588a90059175e2c385790c05173e54c83088b4711fc24b8ec6891b161c2bc85fa87e316142bb85fa853b07d414e43578e9e0d5c35c42d385a60c9a1b8d195031d0dbe309863084231d7c10842ab9aea1264241902e839b07240e689e284e319c454a4041855637cc0208d65010600dc07b84090b2e0f7c1f982710f9a1f4c419836f1b1200247138b15116a373411d83f11c1e2bdc90c8da706e238921f8c0411aca106c20c8d1521e238921b7cdf30e5606e42aa85590412175c03c840f1c1e106c20c80851a2a389431e8da6855701046b280831be611ec24b848d0556389a138cdf301ee165c0208d65010600dc1f887d310661f341388e0f0b9e3454069836f1b4e02142d1436f8082359401f86d901ee06ac0d9907b03260c04179836e8b9f37cc07b859700823594041803707e21f341388e0f007e102436c83df0102175c6c48009047a389c58a90db1c4a173c3c984b512ed175e6f980411aca020c01b8b1307be07ac3ad804f1c05168e6f980411aca020c01b8b1301ee10242cb83df03da175c3ad8793162a380c713804f001101fe0f6807f0eb509c657b87cb2432369c68a82711c490dbe7138dcd162a22d2155d2251c2d08762a9855901a6115a020cb2f043a01042d3827305563782020c041043b097c6d34041808209d468a404181162c7c6f980411b760ddc58c8b2e808301047138b13162a2cbc25180350b462c641b78d7d059d010658f8d3904ea3454045804104392cbe13b8e24963f09cc6f04b1381b603645894b158c7218dc589cdbb1646385a588c6fb0dfa3a7a581c039006e3b4a56dc7570c6119ce0d290a08cc719cc331858e95af0c0c17b8146952700ec5494ad585de0e12565d1af0dc92af60f083d295631b948b5864c955f169c3014a9b86d607741eb4a998af2162c3404a958e8e3532367c1af09f905860b086ce8053005c01481148a43004c2904a93811a00b2074c0e900592a1e3a683d4950b173c2054a7b8ea22e220cdc1d1033529e61e186910e5d0c6e34187250636082414d4413812a104a538cd2304ea097c73c4a6f802e00940554a6d87d211a488c4a6386f6472a4eec61720fa277414b4a5d8296463c8d691e694b7052c8e2918e948b006c062822120f9170e7608ecb1d62170c76349dd818a096a321c1bf03822772320c6430c821cba088c10502224462345c68d0d16163a506c75306be42da4fdc74f22361a2c33086b28f7727ec5be8a0d055a2e723dcc7bb0f7127ee52282c5055e27ea522cb7505622802521c7510abd28fe8f5802d2232015414d4a37844e08cc7c0429d83e60a72005c4b5001612ba3cbca3705721e5a51bca410576298a3cbcc1d18ad10162b8879682030eb41ae84048013002407b40fb8202000c07d4a338fee20e60d3907c8c57100430487350bda143c35f862b10721efc3f784ef033e10f2517c0db01b23f122cec5a50b391f160e387c493e71d346ab42d58d2a0b524d7c33d176d1a4e3498d3c934f1b1c5cc48bf8a9a467a422c551108922e638086fb0621186601f90da850b26bc66242818502186445f4281850222e426b89a68503137c269863e84d309ac134426f935626dc22d899e84d709ac142826f05023932135c9f31ca609ac73649f3850627ca512c13f037528865e28bbd09ae2a9a430c861221e126423f8f18943f08ac3ef49d780aa275a288c5110a3a32fa50ec5a500722fda50dc5a1006e) (q (ReplayFast.packedGroup 6 0x15fc32582212146170a325c1d7004e161432590a107a61c5c1d187b48c97009c8d481af03ae161422f83ad0c961c5c82d87b584b60a5a38fc15703ae0ec485885c38b1215dc34080270b0a00641f383e90156180c2f8883712fe26244c2850b0caa414413e85c285270fac013801901520a4a363c6c713891c361f4867709591b8638983d88d8f141c4dd468786be42f22dac2b51b55122e01385850e3e1b2421ec25b20ed0a4e2da843d0aee161432986850bfe1d34010857f0916058c1d28435163e46043d0883882c700ac01080270b0a15fc4ee825b02c6088488a81a7037206d485083230525122e01385850d921bc412d848b23011a161f383e920b9194e2bb85850c05183604e83e707d214744128ebd1d863ab475b873d0e6e100425c847f139e26ec4d989a30d1e332a2dac43d07ce20dc15a88f2887b0f9c15e843d0aee16144f986028917069c88a443d906e260c3ab912a886b1d341d28d8f21bd10be4da8949072e2e12216c42d0a26147c4da442d91be141446d442b8856149428f899c8857235c28b88de87d70fac30b896a87d70fac4b3844f12d50fae43e8c3b12b225542c4857707ce0fa40e78c6309fe1ed44b18161127e0fac21689730e6e1b042ae880f040e20fc2178435085625bc21d88d10a62257434086550dc21064811443b813a2bd2215c96b1876256463184ff10fa073c21689730e6e1574407883f101a0fa41f387b512c6058449f80b70aa210ac4978c5107d20f9c0b0893f077204743b484cd0296257429888d088571a44215442f98c613fc43e8c3b12b2073c21689730e6e1574407883f101a0fa41f387b512c6058449f896b0aa247bc341842f12de10ec4af8689125e10ae3a7842b0d821b843278d4288771a0c6b1442f87d21a1c342892f2116257a216c3e90f6a258c2aa8c6309fe21f40e78c3b12b225544b580b7078a1d243de86c70a5e2344397895d013a10b44b7873d019d10b634784cd12bd0fae3da896318c613fc43e81cf187625644aa80b7004e00641f383e90e1a0fac216842f0e6e10f2217c87d187625644aa8c6309fe02dc0e7870d07d610bc2f4842d0f6a258c4b5802700320f9c1f4855d101e081c21d843d92e61ef429780a912ba11fc75d443b87d20f9c0b0893f09fe2bd44688c3f0e2644aa1f5cc3b12b221f405b8955039e318c27f870d0f6a258c4b5886507ce0fa404e88d1134e14c461f897312ba1af438987370aba203440787e9107e10ec21e85b50c1a0fac215c5e922550fae31283dd07ce0fa421586e107d6122c32a86530f26209c2e0903e8f6b318c27f887d039e30ec4ac8955016e100463285e920da1c363f187b50fd2204c386843c98cb30ec4ac89550802318c27f887d039e25ac05b83e718ca319c2ae880d101e1fa43ff87e5087a201c837870f127e027c4b988291d7e234413d83ab1d35319e398912a98cb009c00c80aa98c721f44aa896b004e00640558c3b12b20f9c63189630a06100404f8ebc98c70f9c1f4816102ae13dc27a893f11a206bc363911512e60914233496b9b4a25aa296c52d02ad3146610895e8da719bc3694c3b8c420f9c06484409873050c35b4c218d1e358a30ac3e70c2a1102484c3e9024b0494263415782ae13da303c87d05462422094c12911ad17d61f386070c1211044c545f187ce20dc4bc41298252055c4cd8155128606bc2bb80270b0a0f9c610899d0be225744bc825b0a060e3415085f5202e245488a85fe8be3460c4cf8129035e17c44418c2107ce115c1588c388be330844ce812902ae266c0aa8577004e16148cb899f12f217fc12d85f10a06405c1308faa9843308422a899f05763142610c883217625741628c21133d143e1f380b5016e30ea094c129133a143c628d0bb12b9143e4bc84f71336318c4d1850f18a1318e09491431339317e26f84d518be2684347899898970fa408c811b1895317e26a8c599ac62662094cc55116213dc2c48c59134213544cc868f0251316662a84df1161315e82d912098ab074c084819298a3268c2bb858512f2180c1cd85f3202d313e20d8978989724cc84589989877262c61cd07512290d561aa869106560694851457d8ae215f41b74c3583ae0eb40c94c07980e282a618c2b5056628f25a0cb4118e92e9e0ee875706a6428237bcba705762e42377c6f70dde1cba616c5a7169130967a9822f1e4130863aa81d8983f0bfc0a34ac586a62b1209ec13d032130760e285071a512dde28f81c521d128de51b8e5900663d6a51bc03100723aa2116ca37045a2dda423cc1d044e211a60ece67046a392a60dc5d90bb61cba5fbcbf71571301e15c8b9a980b0d748e04bfda172465c3004bf9834a06d48bd83d897ef0b340b88b5897eb0ae45c849f9873227e25f8c71521412d26866858f0bbe41da525ca4b0566283a52bc4d91691293e5278a5697df0d3c35b4beba41218025f1c69102a52f863a386b897bf159c15b8a1497bb17642ef914497b72a9c5e284dd17692d2655184df1771167e26f8b488b3b094430d91448b27167c2ce8f610b263d7a336c6610cda163a5ecc1a720ed288604391d0942b28545104bbf89b213345df4bd388fe3b125e6cedf06023b725e4c3010d6d2f1e42f8170976f2edc11782351e4d2ede7b882271f152ec60ad854296e7177c5b94a498b42481a423c22f1cbd) (ReplayFast.packedGroup 6 0x62c3f081e905ea15941c580f3046616142bf810f0aee162431f88d90b1a0ba40018f3904ea39fa001c5a1079618dc32d90811076000c07c45a587d23ee47d88e7b1f6e00cc334458d837e13fc1f384df135214a429a897d134a26cc0a686bf0e66214c5c285e90d5607e22b2c1c90fc200c40c5823309fe043c17a82e901e60f9c1f4908b18421594473889911920cf47d88e7b1f6a106c469456598420fa4845858d0aca39ec13a8f368acb00842bf82e3078e0e841d78163044615943558f411efa08a4037458d98420fa48458fb11f8e0b8c35583a1075e159646089cf129e06fc6bf41e985d207a2230c3e901363ad20f4c2f503d20f2c25c8f3b1f663f2c01c86ab0cd10f2e1f488ec846700ac00c83e9022a235c1748909133201c444182330972026c741423381363a020f4c3e9164a3f120e4c03121c607a418683310fc20e2c2bb80270b0a08cc4588c5f189626742b2893308c21eb43e081c902c60fac12c83af0b1907260e483cb089e267a2b2c3e921160d3c4cc849389ae2682230c319236a1a0c62c423386ba0d841f582b311e907a687187e1004e16140f488b108c20ea412d823288c30b7c2c4802b07ce0fa423083e707d2422c0918999028e068c0ef81d3133a150426984fd218a2682119c2df117216b20f4c7e1071613fc62f899d04660ebc8a183a90b6a0fac46b8943133625e484d91ad03d108ce2c4802b07ce0fa411989a109ae2664845846185ba05841d3854484670b7c35b40318fc20c0c17b82eb07d223c424984b90b4a3ce473f8ef51f6200c451786cb02721dcc3f984610aca08cc90045a591e22c0c2d28ef116de3b4a2d2c3e701b6169479b8e4f1e7a1b2c85f8b088b4b1694876813904ea39ea249c3e71f923f0c79d8ef71d023ecc58185a5092642fc36548f187d23f14476cf3f16de3eda3f0c3e90fc211fc24c88ed06060bac77c48ed8fc2125c23f83e910c20ba47e847e187d21f8443082e907d22c847e247e187d20c0c1758ef509063f123b3c0390b4a105c3b387e091a3043c259489b82aa0e0243cc3d705c521961f48839821e12ba409c1610a891ed623883ea8f530e3c1f547a182c609623cdc38b07920fac3a983d48f070b4419483270e3a28ca1abc69106ad1bce0b1890c8d9f182c30486c7921a30ec4ba46078e3a1c4c35a45038a062e321f5c3eb0c0d19ee414870b167d181e0b186068b8712ec27644c98212063a261c8230976130c84184ec885b10b436388e882c7058c05f84c88b6b14ac34244c982c60fae229807311e10a4e1d3916683ff0e9c12d416387d60a4c0b181ff0b6910f61d18c5683ff0c4c010857f03fe2c9c21e8221118a41f426481a711320d743fb443d8eae185c013858506b62dac21e87f6899304cc11290ea83ff07fc2e1867b03fe0eb45068133062600842bf83e92176434c890835b0e2a08845fc84c90f6a1b3c26f89c88d9f0b0c47b84d311fd170e0ff867b075a170c45e90d306b60b0c44d467b857a238a2dac16307d60a4c0ff85b507d219ec84581a906921b3c37988e31356283426b89c88de70b0c5ce88c48d9f0d2401385850c2e2c7c3fb83a1087b069c21e467b9192075c1d690d306b623b41619181127116d61f581630b6a232445085c3875a0d7486945b587d60d240d48163052607fc2da8899118a07743fb82c311c516d640983ea86470c8c110458d8c0616b211bc1d72161058e1f5829302c608da2a8c4df09aa2654610898c891707741a9812317e20caa092c3e90a9e15444568125131908de11b87570aee1614899423783fe05940138019014e13fc61d848b03520af42bb85850bfa026c0b283e707d2264c4e68939073e08dc4db81610b8625344df86c116ee09942334237877602dc2a881c1029a05dc3c082070ed2203c08c8237117a45a44df448b82ca009c00c80a7222e15dc2c285fd004e0f9c1f485ad04b6058433d845f82ca150a0b1c3eb052607fc0b2816313e616d20b1c0270b0a058c3fb8b1f034e0e9412d911482c727cc3a680270b0a0f9c1f4845f07b20e94379825b02c61b3c88a445f8c2e0f140d381ab091641f439783230b1907fe0ff888b0eb2113c3c1845f10d51e0e85d8783075e22523c1c0270032059405390bb0aee161436885fd0742170e3ac81e5004e1614583825b222e16b20ffc1ff111e1d5c2e18021004e16142bf8019014e1e844ee825b222a069c1ec90a10f521c043cd87828f530bcc2d647a183fe223c2e1855b004215fc1f383e902c20e848c08b1f034e41f43d487a1086a150a3d4cb1f06d220e444841ff8b8621ac0e284ff0e82157440782070f5222443a9886510f207fc1c58aea83ff0fa41f38161110e053427f81fe90cb13fc432487d8bde47a23d4c7a910f21d0427f85c310d607142ae880f040e21964328b868f531d0427f85c310d6071461d88810aba205430485510f520adc43781a9167a21d23d4c3e907ce058444386bf0f5222520ffc1ff10cb028443f47a98fa21ea22e1ca0d0b862242409c1d7075a2a52149c3eb0526204a41cc44f11161d5c88f87a89027204c274888b08e2219c26d870d1105204e44884e91116170e269888512121ea2149c3eb0b860a4a3f1c7e313861d044e447e38e761cf44df47b5938622ec26b89a88b87170c38fc3e90c97044c25745c387621c7c0ab81d70042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fc76b4081897211ec040827f1eb10206040803308360fbc3e687d9081615ac840827f1ed1038623d83e902ea12ac070827f1ec903860b58169038a13041cf83e901c209fc7ae40e18102153c1ee83e90066106c1f787cd0fa61f64419840b080e158c2b5856d07ee10dc32b875b1c3a03820bac16b07d209fc76c40dd838a11ec27f83e906760204157803308360fbc3e687d30fb21fcc419840b150a158c2b585d30baa03748748657202a2614337898881bb07142a7847b09fe12e425d84631bb2036c06e81751e021e04255881f20121cdc32b42af87d20aba271c3e707d226d40b0852f129226044e28397067612f420d82af9ff612e47fb40bd817a0abc4c8846198762484223888b088a0ac44df42af817a0534271815d0006170c230898d1876246430a8885089a0abc4d5461598760ab448c446180060574271814d017a170c26a877308c20c4425e8615115a1eb403888808f5b02744ba46159876111c439809d12190c461f483110cde12cc3f08c3b021e227a230c4d507d20a2423087ad062219bc25987e10c2a030c3f8c10f10cd18561e386150fd7111c82c47e1821e22b23d6c745038a053427f8d2909c60594079881b21c512f61f48e9909723a72230c0b50e8a0edc0e2814d0a9a11843b4880d167d118625e84c108c11dce4ca84471876224415689288b8707140b2816307d61dc426a8773118224a44ca844703ba0ef42e180b50f5a43742a147ad86620d4c4bd893a8ee72a6c44f88ad088e170c22282b111791dc60b18919131a111c44284450d970ac44d545c391222a6c4334311873a273c4618677021e0d9418841a18a9a06843c688231002170a05ec14d09c605940ae800309fe150c18c89c313522604277816307d6248454d88bb037e02f2277c40107320cee1f383e9200a12e48054319829a0fa40e28319067613bc2d2898489df07140a686cb07d613bc54d80bd13611b2e20081c5029a1d142ae880d0ffe1b2c3f484388d970fa44d885a58cde2342277c16307d62a6c494443989de13ac38784b908710cee2c4802b004215dc01385850afe006431f863d080202f444f81630e8a1574455880d0e1e1fa43ff8439097213aa05ec401077a205c30780bd0fd6211440084bd09d50c660e2814d0a9a0fa426a89b112fa19bc25980f30632058c1f5891906be205c05e8be30fe22adc49a4319838a05343a283991a51057600184ff07ce0fa48458d63098e308448486830e2a1c743928117035a06940da84fd08820f2c2b283190f621eb43e0815d118226e44ca86cb11ce06fc0a6881d1252058c66189cf0b4a26144e1840106751b2e61083e9098e06d41f38d630e4a11044ca81ad0e3a13f44dc890911821a0c08b856506321ec43f788150b1a270c4c288171252058c228844f078e1b5a2c6c4db0396317c29d91b9139d057600183e91212131c0d281ad02ba163426f84d911621b0c56988988d8713fc0b282e88b1b000c0ae83e91212131c0d281ad09fe22ec26e899d15a60ba20aecd630d060fa48458c2112121c5426381a50796045c2b283190f621efc3d783bb036a0f9c3928441035a1c7427e84ff0b1215dc2d2858d0cd21b0c34085450d9622c445b88c3115a201c32a840102ba228a365c3e9098e06d41f38d630e4a11040d6871d09fa1a0c26e899b1316268c2a686bf0e66113c4108609133d1b0e29b88db11aa23a42a686bf0e662084227860911c519a6484867b0cd214dc469467b8056008401380190c7919a626e89788b1b358c38a83e9098e0694341908b184224241e581170aca0c643d687c10f6206b41f3871d09fa06d4392858d07ce11040158021004e006431e897f12ea06fc0a6831d103a24322d2c53503d116366b1871507d2131c0d286832116308448483cb022e159418c87ad0f821ec43f787bf036a0f9c3928441035a1c7427e84ff0b4a22dc461858d115916961f3844107d213f40df831d0b4a19a466190bb07d519a64cb8817137516964968911123a1636200907e8acb0fa44848c212116228449d84df126e113c228893910ea0b14158816312050f2e1988878867720543df867a85d30ba41f484c7036a0f9c6b18725088206b438e84fd2116137c46f8937136a26440df814d077626bc19e854d0ee21eb405e87c112420c760b183990c990ba61f484c7036a0f9c6b18725088206b438e84fd022e1a0c4848c21211612dc0158021004e006445b88a1118222b444c88bb0c7a07140a6873d080215744578811101a1c3c3d787e90d860c7440b843906761b720f4c3e9098e06d41f38d630e4a11040d6871d09fa045c4848c21211600ac0108027003207a411988b71142230445683bb09b222ec227914308a222f444c863d10ce18240a68401038202dc422423387d2131c0da83e71ac61c9422081ad0e3a13f44848c210056006426e84db137226544e1914308a204544738985112203d404e84011c7d07a61f484c7035a0f9c6b1871d09fa06d44848c21211624cc4d088b113360eec62f854d133a450c22888d7110606fc0a6850f0ee107260b0894281f30f9c1f4910901f225140b089a481f3070c0a6817480630fa477c84b91ded000e3f0838b0b1215dc2c2857f07ce00c40e480f3031608cc0f482e905ea043c2b2863f11b216342d280031e823f3c7438fc708362872001c0310392) (ReplayFast.packedGroup 6 0x13264cc86e5136616242bb83e9099226c43408655202a11fc80144c993321eb42c485770b0a15fc3ec863f153613241f547d989b626a42968443134a25f4200898c899325f44cc87ad099214b44d28401131a30ec225844912491eb61f383e90f5913260e986e51ba21322372c53b0dca26623d6d00b08fe3fe2372c5850afe15dc2c491431352136c31f8109228626a426c89b107d219c4430468780620574001826f0d0e1f6437288d30a762622372c0310006057413786870fb21fa437288df01c2134c47346e5800600c40ae826f0d0e1f643f486e50da211ec08587ad21c619dc4c247e98056008401380191302135431e46e58fb2234c27f81d30a62042c4c0897f21c6063c39b86bf0c9e05543728941237e212a3ecc981099a25e23d0c4cf13851e063c0899d09aa22c23c0c4cd09a222ea365c9c5099a268a343c00302ba00c413783e707d20cec365868708f6133426884cf0a7a270c4e288bb02c22a6c3c089488d0f1b2c001803102ba09bc19d85d30f5a1f6426a87a113461a1c4d047a180060574018826f0676174c36587ad0fb213543f488c1139e042c0e9818f035a05540a387a1129d1fa6001803102ba09bc3dc85d28fb3270c4ce87b9822619dc87147ad89ae134c45d899d138a042c0e9818f035a05540a389490f430d743c0c39107d51b2e001803102ba09bc2e9853b0d96133c269899c8d970f9c001803102ba09bc2e989a70a7613fc2ea84cd09a2270c4da88bb08b62a6c1f586cb0f0210044c88c3b0fd51e061f383e91f9a409475d8499092e3c4c17885628d97114c03a867b91160afc47c45d5934226744cd84d511622a6c1f5843908a601d444182bf11e910e61f581d1133e42d440687e90ffe175433d898b229a10e233dcc3b088e1ee22eac401131630ec22389150562220a2e9c8df099a134c26a88d711ce038444c426f8ba6168c137914311ae226426788e708a2113c54d886b11c60b141f5426f8ba60f9c1f4826f11d2268c29689bb1312116c22783f10886265c20090251d76109c1f7426f8ba619ec26788d70a5a113c4cd897907e209bc22185d48cf7174c2d186cb0cf62614469877383be0d9408488a921f51d6e1f48109221d1b2e2e985a30b1215dc1f486cb11ce268434088c102122182365c33b0ba6168c1f383e90c2a22642a28a9b02c20fac1c888cc8d0f22c454d865787360faa30ac52d07d2113c22183f104de17544cd88b7136e17b408482aa8bab0fa4200898b1326116c2f68ec5083640ba137c3e707d20fbc2f6826f1d76109c81243ef87ce0fa41f745a387ce0fa426888d70a5a450c4cd844f12f2110c4d1899f07e2168c4c545d387ce0fa429b85350a52234c46d88e9089e110c47183f111aa168e2f6840107df410425c903a81c30fa433b88d081030d7485e403181020384267800300620cec4bc808101c2133c00184bd055e00cc19d83ef0fae1de42d184d709fe00ac0108027003214d4294863d131225fc399814d021e13b2018c5a30102038426b84cf000603740b580a10061170e2288882806325e40158021004e006429a863d1312043c1ce90e300620fac17290bc8b47020407084d309ae000c45d85a30676037404e807111150cee19d84bd08360aba2d1c4d3130113b635f90e307ee193c372885101fa1efc06d84ec81c302040ae85890aee16142bf80bd1352137c26c873d0c7e26644be89a9038a059427f83e707d2102c4d9854302c225146bf839706e61b04070440b880e01c444244078a5e26940a684ff013a2a7407981758cfa438a05ec40b089e26ac15882c502c62462040c15d0006020420389b1017a266429a852912fa26cc4d28175097626348a4856d889e26aa25dcc3b0896112448c84638d9622120bac39d08c502f605e84bb08c502f61f480bd02ea3fec7dd8eff09020bc480144bb873a26cc338897d09820274205c4511109101e0408003080e102c25d839907d515ae40989508ac70f9c1f49043083640c2271c47f090212e481144c187d2168c75584811d6112ee85e835f13420d7426888c08817101c04080030a6a102c0b183eb217a1d640f2835f1252460485989c905622242205c39d13120374228809d1129101e0408003067612f4157841b080e261433b840a87ef0fa41fb440b8a5214d41f484b301e6102c231c68707d5102e4bf814d13121afc27f81c30e7209f44294407855e05d4627833a87ef3c0425c8f0282eb0fa41fb408182ba000c1f4808102ea099c19d84bd055e106c4bc83f7817a11fc24b8fbd1e060bc480a426782ca0f9c1f483f71342267462f88b115360fac1c7826712850fde0b283e707d2133426889c311762a6c1f5838f04ce25220bac16509fe16242bb85850afe0f9c1f48999136226a426d863f15360fac0ba838f128a099e0b0853e82eb16142bf85770b12136c31f8a9b07d61d1405e8175134a053460e4175838a0f9c1f48161128a052c69440bd87d2120c24c8ffa8103057427f83e707d202f404089a9134a07140b0852f128a26cc36083730e6e0e5c6bf80e18f6e03cc42590e30c9e1b92040c0bd0006138c04084bd01bb009c2c283e901ba12e472d839904ce058c12c8e7081bb009c2c28e5704ce0e643d08e6e81030374040827f01c105a681284b9203d03861f383e91ec612e47b5408182d6038425c80810956)) (q (ReplayFast.packedGroup 6 0x6b438e84fd02ca03e408b85428637208c40a8b3e822f24240158021004e006431e8565037e358c39283e707d2131c0da8441035a1c7427e83bb184226144bf8975131215340a687330d7e113c228898310fe1b3c05b883481f324240158021004e006407c85350c7a118c4bc40f9921200ac0108027003218f461080ba81bf317c4ce40bb9302137c4c240b98186358c39283e707d2131c0da8441035a1c7427e85650776045c4848c212116000c27f83dd0176037c3f180f9063613240b281bf0a86117c4e189b9132a2cfc200880d146e1ffc05c445f82ca0f9c1f484fd058e137c4c889bf0c1248244b640f987d2131c0d683e71ac61c7427e89091842117a06fc0bb0186242461085890aee0fa406f853f07e203e444c88bd118614dc2f688b10d02229a07ccd630e2a0fa4263872507ce06d422081ad0e3a13f42b283bb0d0630842b680f908a216340cc88db11aa238c474886b0a9a100439a86090d7e02dc41187ef229516361f88d630e4a0f9c1f484c7036a11040d6871d09fa30842c485771336262c4cf89a30d02100431585ed0d4e41222b6c3f10b1215dc1f4847b09ba1a044e787ad139114fe48491430a6a226423188d681bf030c0b28003058e02ec18e84631ac60fa426381ad07ce1c7427e81170aca2424610908b09fe14fc06f89b708a2221c2aec2b1058a058c48e453f9ac61c941f383e9098e06d4220899308a213ae44082b1058a058c48840df837e0eec22880de88c70fa426381ad07ce358c38e84fd08f608cc2a2431d82ca358c39283e707d2131c0da8441035a1c7427e856507761a0c4848c2109fe00ac00c88c1116e22b445e873b0c12360445183850716452446185350dfe22c408a88608177113c05d40df87ce100451b814d0a9a0f7405c880510121fb43e4878b230e02dc43988911b9e0c7205dc0030186118c0b28d630e4a0f9c1f484c7036a11040d6871d09fa15941dd81171212308427f83dd0a7e11ec26481bf0176270c4dc8995080228dc05c88050ffe1fb440691870aba24a43a281628177045c1f384df136a26442008a37029a15340df83bb07ba02e4401880510121ebc3f6878b09e6461c05b82091242443444540b9829a07bc41484eb0e1e037c8fd88450ff602e405d800e899307bc1ee83e71176230445b88ad024a1cf40e2814d08022cfc51b880d0ffe1da427580b90176037c3b191fa88c70fa426381ad07ce358c38e84fd12123084227831b08bf11ec29e82331176102e26c88c08637358c39283e707d2131c0da8441035a1c7427e85650776045c3418909184213fc20588bb113222c446088b7115a049439e853b0802230c35f91d50f62208c307889f02c60cdc18d440b87d2131c16384ff0816137c46f899d0a762714225c1a5035a2b4c08983ad21c60fac32785f30b6d102e6b1872507ce0fa426381b5088206b438e84fd184213fc4e188e7137226542c6880d0ffe201c6b9894e81f3268429b88e68187030c05e89a88187030c4cc8003058e13fc2c485770b0a15fc26d84d90c7e26c41ac893501f223641c887b500ea23dc199819a87230e2c54d83eb073a26cc3388365061103e6061899909b226c42c2857f0aee162426d863f07ce0fa407c8177987e1c74506836500ea481403882cc81f3156c372853c818713fc2c485770b0a15fc061838b01f226cc0bb89b10e660e444d484df0c7e101c46c818b0a62438c4d2864f0d7e0eb403a83eb11ee07441a08ab0880f26a44d9873309fe0f9c1f481c508be05844a2897d02961b04412888508a643a42f689aa872326cc399838b09fe0f9c1f485370a5223644be89a50d7e053414188850382027456c8acb0bd2193c35584b305ea07e2141c97d1366113c4d59149089626320bbc0c307d219dc25982f50d6d03e61c584ff07d21bfc29d85350a5e12cc46c89a9134a03cc0e2814d1a521d141d783ea818703e40b1891907d6030c4d88003058e16242bb85850afe057431f84df1352113c228846282bb043c1ae830681f325f40ae88d9018626c439f80f913660e740e1800309fe0f9c1f48177134a0584294894518fa26a20bbc39d03861cfc163817719860cc43558b8501e60c1a0bbc14d073a070c1f387c70f861e1c41f8177238e0a0c4f2426b873a070c39f84ff09be0d0c4d48cc30a521f1c3e1897d134a1e1c3df883f029a05dc83f8421238d03e606189b102ba23642c485770b0a15fc29a89a912fa137c205863e8187057446c800309fe0f9c34f826b07d603e44d985350a5e26a44d2897d06321d144c68407110a030c4de844081f30b1c1ce83e90cee12cc18480f3066203e48cc8cc284d71a7c0ae88d9078e1d4c1c889b3099209ac0d1835f07ad132639b87350ada26a2135c15d11b21a7c1e383911366058c48c8003058e13fc013858504b20e7c1c0826b0d5a25121c8c4ff0a6a14bc4d489a506321dc20aec4ff0dca14dc29889b3134a1afc3dc8031936626a439b85890aee16142bf8390800713fc2c485770b0a15fc001815d00621a1c46c86e51366132429b85311352269439b86bf0fd20e464d884df0c7e074c085818f21c606b40aa864f028e01c44a2833106ba22141f581cf07222ac23f4c7b909931b944d984c90fd2283432b47e9933226cc2c4857707d226c434084d91352113c3ecc9ab07e225f43d6c5ed114d) (ReplayFast.packedGroup 6 0x14d429b85770b0a0f9c1f480c38186422c1718117017302e40fc411781f2234a061c5890aee16142bf863f11b209ac4d840bd80060fa418082ff096502ee00180c301760fa418088d08177030c09984b70a5214d423d84ff04de02ec157833b097a26244bf8033029a02041f58739021e48f427640bb896e09bc06181df017626241ce83eb0eb20d741eb40bb8aee161408e80b9889e17ea05ac0b5017202ec05e811712f20cec09285b51336170c221809d131610041ee412582ca0f9c1f489a30a8a0e5c0e44117817602e406ec5770b0a25e46fc811c817b02ec05c85770b0a235c8a180dd12f102ee05c84b7000602ec13780b9099e162405e84511122261408e809d242a130205ec003017602e406180bd022e11fc24b849907d2058c18284c1202a158c092416387ce0fa47898e4107ee106c092c31b1311045e1b2875e817b02e4061800301762a6c1f5816507d20abc18d838f017a19c443084e305f21e6c7f240bd87ce0fa42b540bb87d20bfc1808860817302e448480bc817302e461080bc81730f9c1f480b9133222c44d08d63098e1594625871d0e4a06b40da83bb08a213f422784411106266c4cf898b12f2071c28785f508021634422814d0a7d02e605c89b1118208cc227856d130902e62c4802b004215dc01385850afe00641f383e909ba18fc6b184c70aca113c341871d0e4a06b40da83bb117a114427e84410e76219c45b88ad024a18f420080b70c12452c3f687110d7e230c0f4853f058e0c7205ac99d016a26a461089091386137445d40b5933a000c3c084cf138602d41808a9b00ea01c433d83ea816b267426789c30f020fa461c886080070fa405c80bb022e047405a80030f02267426789c302c61bec38088610676099c08488de82c70f9c1f4854702ee14f2001c0b5017202ec1f481630966000c4e184d7021e22ea001c163016a02e408b811d0176000c16383110e0214ec29789b511be1184184899106be13bc1f5431187d2058c25980b9022e04741f886b71872114c1b190ea82c702e408b811d0df60fba06ec603023902d605c84d3099a045c08e80bb09fe15dc2c283e9016a17ec38080dd0ba614ec21d40dd822e02e408e85770b0a02d42fd870106761bec26a84d3017612dc27f83e904ce14bc25981630fe2027406e4163888e1f8418c810f116d02d605c84d509a6133408b8003058e13fc22284530772071405a89a1132a224405b809d019e0f7439b8401139e14bc4dc40b5804215fc1ac80b502c60fac238835521d6088c0cfc369048502d604e81c50e8a033c059819f016e02d4287882507160c421acc0210afe219c1ac8075044221bc1b2822c877302e408b811d08a6134c26683b9084e220c3dc886a884f045c05c811d099a134c26a83b9084e226403a8471118a0afc1f544278172134c2668117023a02ec27f83e9084e14ec380843b8f7a1752213c0b9022e0fbe329811c877b1ee43c043b98aee16144d088e70a76180a18dc38b073a2a6c1f541c1876e0ef40b18920834318243058991187624820b0c7410c120c6a08bc0bb0172153c00182c700560084013801907d2260426684d309aa25e44c2863d06b224c434485a5022e260c229807510fe23cc15f87b4822f26044c487370d9e045c3dc8542822f13fc1f383e902c214c44a088d31b06193c46840bb8172113c08b83f1023a10ec08b80b90186113c1f8811d1312000c163845110fe260c3678735077225fc35f81a10a9e13fc05d89790a6e234c0e0814d117e130a05dc1170172030c22783f1023a262400182c708a221fc4c186cf0e6a0ee44bf86bf0a9e13fc23d84cf0a8a02ec3ad83590ee624c41c58689220a430a1dcc1a10a9e0f9c1f481610a5214b44a0897911a60ee40a586c1099e07044c28359236224c20d0c0b7016a1b1a08ec3e9023a117c0b4842108c63aaa08ec3e903420fbc20d8ec509723ae208bc0b9018611442278003058e13fc8a185b50a6a110c08e8117013e170c4438881080205a426484270df60fba08bc0b907d20f74275898f022e262a275c0b907ba10044cd84cf098219c44dc411d8a9e260c43f897f11a625e44ba81c1029a133c05b898506b224c41dd811d0f16202442b8941058a0fac1d28a9a899305a41f383e908b6125c821446389723a9a0b4c3e707d205a222fc42708320f720d0c3e9205e12e4810411788b6130475586fb08322f4a061c44f09fe114422180c30236045c29b85350a520fc4155898911a6260c43f864312fe25d439a86bf029a1b3c05b81a108770edc1de86f285570aac275899285570aac443888f112a10042f683ee85570aac20083ef07ba027447185ed11d10f761f383e91d6612e475d42ab8aba26da08bc11b09a2153c27f83e707d225e44cf85a31106262c0e0809d016e182408b899b02c216d44a189a30772052c8ad843a822f05342008d0f1089030e228844300560084013801907ce0fa4433863d115a030c4588117228616d444c88b7013a116c2008eba822f22c401080190056009c31e88bd096e0fa446183f10c2a17b408a82aa8187008400c802b004e18f445e83e70a6e14d4294889911860fc445b809d0bda26b205dc985139e0fc44e485ed08860fbc20089948173030c6108909017203e405d8669130902ee0158021004e006405d863c81f3358c1f383e9098e))) (q (q (ReplayFast.packedGroup 6 0x237c18d8081004e114c61c8303130202a419d40c3816a000c01080b914f6267401588df01020fa434289b508b6143481684970ce2412a05ec003004202e453d80b50342267401588df01020f9c1f4842b06361cd41b280bb136a13dc27a81ad0c0e2b5c157847f202502ee05a8003004202e453d81c10056237c04083e908b61ff425f903c8173020401580210006009c00c83e707d202e405d81df0abe43bc228844f08861c4c05483f109ea0aac2f884cf130902ee01080b9016a02043d0899c8173000c43240b58102008400183e9099a134c05a8839134102d604084cd0056008405a80e111ad02d604084cd0ab6008400180b507160c6c54d83eb071e02e43a380bb128619c436487068173020401080e10d9502d605c800307d202d4256864f095e03cc0618507029a0f94103880f017a07140158027003242d44e68453112a111405489890c1a265a061c507038a1cdc5c240b58172141c05e81c5010213342ad86cb016a267c27c8978817b0204266802100060fa405d807511ea0d945f087d10d220fac49983331fde12e47f440bb80061b4a05cc081099a008400183e707d203841b2899b218a13d2040c02100060fa404088391331020601588d90042000c2c4857707ce0fa423d8081135213a40ef855f07d6290c39887130e96070c4d884f513661a044d2839d0a4a19544f68b84810311ec01588d90042000c1f480bd0a3200c4040902d092e412c182830305e20e448094081805611ec46c8519006202f4010800308fe120481a830506060bc41c88ffc8063000c1f480ba8057008400183e902ae00c40158151010226944cc89a90a0202e405dcf151e1a120c81640b982120082040c109000605440ab83e90102133478a89b508b63c2c24a902c8103000c018816502520ecc018800302a226740b281290716055c4cd86cb010202d639b85050006114c4418445039e22cc4c585e9016e17c404c80ce810300c44bc800302ae266c0a8899d0d96141421c8753020100ae0108031000600ac0618109010226742e184e9089e0fac162899e8103030c00185890aee0fa42678861138643bc340403180060fa408584ae8057008400185890aee0fa405e8999135243bc22789b30d021f62010c0030b1215dc2c2857f0102008431f89a90056054438f89b109ba2662015c003010200844d484e907d616142bf85770b1218fc1f383e911b200ac23d84ad095e1c344d8867d060a0bf418182f1068626cc1ce8fd31fae3ebc7ed8f430ece3f62015c081004223642c2857f0aee162431f8003005600641f48999022a03d478a8f0d08fa3c2a010c0030056006405c80b50e1a1e0408a84e90ea21144227844307d6157c31d83b70346069c27b802109a2046c46b899f1336220c4c585f50a1e25e40a686a2804300ac0108027003222dc45888ad006218f205ac0b5000613a41f580bb09ae113c22889c9058a224205dc00309d20fac2278451117a0b1443340b9800602e438f80bb1162133c46040bb89a2124a05cc00302a20ef2040c003017602e438680808173000c05d85890aee16142bf863f09be1c344d840b59176135c4e1408189a61354460403187ce0fa422d840102d2126478940038006009c3d940038b1215dc2c2857f0102156c05a80b901f2000c26984df0c7e00c446c811d1366043c0ba411d8da2101c1ce8c0507d500c6040800309a61a7c07c80b9016a156c27f853b0a6200c44d986bf1349000e07c80b9016a0204001811d136213544608075021e23fc87182fb00e2224409283eb163e0b0c4e441258102047407c89b109aa2304038889100ea0afc47f411d8172000c1f4867709660be435b40f99ac61c741f383e9098e06b427e8c210102047426f89b90e4a06d42208551121202d48458715034a0f2c05c855b00062b4c47380f90802150c33e84b305f20bb41eb8fd7070a43d208ecd630e4a0f9c1f484c7036a11046108909016a069438e81ad09fa02e4040855b118222dc456873d15a6226407c81c50d86053416388af070a1b1445140b9810202e406180bd1212037408bc4db0815037662f88b08187133426989a0817b266426c89b08173020461080b90177156c2c485770b0a15fc3c0899909b618fa05cc00300ea445a05ac08100060fa418082ff21c6218462f88b1121203744cc4081816a02044c080bb016a020405c83ef135102ee05a8081017226a400183e91302047437d84b3021e22ec26b82f90d6e270a05cc0b50102000c27f83e707d2358c2638c211212159438a871d0e4a06b40d281b5138622ec19e84fd088226d44c88981017210044e2853b11be0ba4163867d241212cc4a482ff05f23f5c1eb87a881731b4405a80811ac60f9c1f484c70e3a06b427e8909117630844e184ff1302112c2a140818a6e14d429480bb017a02e4484808111b226cc4d283eb073a0a0c442844f058a26aa05cc0bd017614a429a8537000616242bb85850afe0f9c1f4811709660be485e83eb0172030c61087510d6a18fc46c897d134a12ec348839d131a24d420083351fad030e29a80bb00060fa408b84b305f202f485e80b907d614dc2bb858507ce030a05cc5770b0a0f9c1f489b31312422c61082e30171045e05e80bb0a6a000c2bb858507ce0fa433b82fb217a045c4d989cf1312422c30280b8822f02f485e83eb0176) (ReplayFast.packedGroup 6 0xd8c184401f802e07dc0f8810902a1005e065801f004a005c064401f805211440fb81f50042440c057801f0236233a00fc029077e42f40f2835b003d032e2288028815f008405780d103ee07d4881815f127a046c080401f804200a42a980190512007c01281f5002e01dc8778443027e14ac06589c70375034685d80298052098412f8156805307dc0fa8021220600a4053c16303ee07d401091030032029c1518876805307d40f8802907263cac05780f4814f42e401040298052006405382a511c1029e00c91970542233a014c021004a005c053815d02be233c46e87d1005203420afc393020105761508018822f006415082a310f5008600c8021048e045c0fa85d702be3e9a010c15d0042058e00c82a11279057e0fa81f1022e006412382771e5505760ae81f703ea0e040aa80ae82bb040408bc15d004207dc0fa839b073e045c44d88ce82bb006401082a112e1055e00c81f103e607d4795828b1e4105461b08306804304940a88021232e006414f88fa82a30084097c1e112ed04961528018804305440f881f706120c1c0148a990226049485e8b1f025e15e4012858703ea005c2fe80a704d20e7c068802082a30d6c094412f8252224c1ad8b1f13960ac400c41298eea0062010c1f703ea0e7c1ca894700422372064c0a70201006600c81f303ea04b40644029941a00a2092c1f703e20d743e8815d0b9d00a60fb81f106be2a6c18383090cee00a2068c89709be2392064c0190192034422b81f303ea415208ec3b318a9046e1c683991195045e4b88395127903864b4838d1295032606486210539034600c8d4103e607d482a91eb01a21c0c0f885ad0af2161c2ff40d18e2e07640f881f50a72123453785ac8033006448380d10576248a068c0e11216034400c890703e207d415c85ad10e2175c3808455123e045c46380a10a3a39cc12f8e5c822f07c40fa80e10b5a03441d985d681c300943d940d181c207d408080d1022e097c0f1411783e207d45b38f54820307c40fa80f501f3394c1318f2a81eb097c13a8e6c81a315e42c380d10bfd038600c8907071a0e6c48280e11255034600c890703ee00942c380d1118e242c2eb8a6f11fa11542268905123e243c208874503a2269c48d814f0d8a22ba068c165015d006600c889d01a223ac07a892706b6137c1ed891e81eb07c40f980d1033e23aa068c019113a05444808119020203e448288630672034408d811d075e283449588c701ea0494079812f022d03d60a889010032227419c8a0d118e0ebc495811901f2241433b891301ea149408b411b86be034611280190202007c00b80d10252046c8cb80768253034408081f303ea097c1138f78823b07dc0f881f303ea3d0c7d78f8f023a3dfa068c0d105ee04a2068c019113a04041d783ad125603444634151869207dc0f9814b86520c9c38a8672803307dc0f98019158a240200cc47106ba054446380f9120a1f4449586c1124e07743fb89230e76040400c81f10af2161c0f985fd0bde1b8c42587b706e6052c79383151e8d052e080892703ba0d743fb89230e76006407c89050fa224ac36085ef0dc6212c3db814b02a307dc0f88109075a0c1a0a5c0f9120a231c12f918e825307c40f9822c823b092c12482cb059207f40fd820a80330064080c0f9120a0e541c9892b0762231a00cc019118e193c0fb81f1141a0eb4493830f0226244c32a83b11255006632781f703e200644958101075e0c241ad90b9003e005c03b411b91d6249c0f889230b7e3d4a080c0190fa224aa00cc0f9120a007c0f881f3002e040408e889d037e04a4079835f025e00643c388510236248c0cf8b1300ed04be27f851f09d2247a094c64f06be04960fb81f106190476238810082371cd443e41018c9e07dc0f889270caa244c068889d021e0d7418640d181a2149c48540d1837e249c39980f9120a1b040a581f703e20344475835b061a03cc42985f31215034649381f703e60344480812f09ae245a068c0f9120a249c080834503ee07c408c81170f0a0f341e781f10af2161c0fa84df123e157c227845101a217fc2d64117837e1dec00c4101868a06fc07c890503ee07c4184830f069203cc480801902321dea07cc1f703ea0e841c081a30dc20e0a070c1f703ea0ea488140df8dd61c2c37440dd941e28242698a0a81870e141c085e50e4502f61ad8b9c817718b4317864080f72e0c03d40b98d1a16f204ec1c50a3a027406740b5854e1eea054c6710a7902063a786b080631d3c359402b938243fc81584211d61009e2cb86bb0b624302010c3a3113500661cb815e80070f9c1f480030032422c6b184c71842242438a871d034a157c27a8021004e037425684af005619f418182fd085a00c41e58fdb07ae195a018c0210032242461088c309be273a015c3e90006008400c8909004e192c06e4027804200644848c21022d00861f48019098e06940018d630e2a157c4848c211176270c26e80df095a008433e89c48043000c1f480191212131c0d28d630e2a157c45d8c211386137406f84ad095e0bc4079864f07ce1c7427a81ad0da21ccc38f842d11be0c0c0df8385085d006601080b901c2000c01080b914f602d4015899d018627142158019137e068405e8735034602ec27b89b48033006401580b50006008405c8a7b133a030c4e2842b0062)) (q (ReplayFast.packedGroup 6 0x44fc529407d8016154c006811d004a04fc1198113075a311c0a9807d15e205141b082b31749064e0db85530e4e0cc419b832b1831054e0db85530aae06ac33b8c9715ae189a08ec02509fe06ac0d9811d158e08ca08ec7210e32166a012c4ff0366009408e8268829f13fc39087190366053c0a987070cfa009408ec11d0495054e0a7800b0aa6003409f83b3004a19f40a9810f030f01f45784153829e13fc1d980250cfa12c20a7c00b0aa600342aa8c8d09fe06dc0d581b30e4e15641198269022630d40c98191188e42a425882eb0cee0bdc64b832b18320cdc2738dca829b05340a78b51075630aa03ec1330aae154c39380811b25002e005807c814718745a1400b801604fc051824b001a155413481530cee1c9c040410b86b61fda051c00d0016155c2a986268017003427f81b30aaa01f4051807d09fe06cc8a3810b0aaa155c0388d67001505be12e822082a7411c64f4145836e06ac0a340a3823a091a03ec0a3027e01f40068025046609243938144814704fc00687270aaa05940f68507014600942698c91028b19bc040413f82a605bc0b28025021e00342a9813f192a08340b7816504660514012413f82de05940068555027e141c0c3416f82a605bc133811304d300342a98555048e323464c850b18f5099e0b78153021205bc125c00d09fe1c8438c85530aae0ecc38386711b25091e12385170a02324a123cc810a0a31e20b7c153001a00940b7810f151505be006855316a2135403e4153801a13fc0d581b3043a06440b7813f048e2d4c0a984d51515054e119800d027e009439382bb1686054c124c4d316a9054e1b58152848f13fc0d981ab043a06442aa800d02de141c6478233004a1c8415d81f3188905be27f81b3035608740c88233036200342a98c9516a205bc0b68d09075e0832119c00d0aa615541198c99191a144c5a8423383da2d5c2828b4e841b0aec62341ed8a0e147c649418789aa2bba0a2c72109fe07ca012c00d0aaa00940a2851910b505165a78501169500360a2800d030e107c119821d07f5051690c8144830f00346f78425043a3442006c72b0e3218c412385590aaa00342068def048e15642aa800d081a109468880f70b2e15642aa840d0812189427f845303da357411a80390b8a20b43ea83f304be127c24e820d030d091e1248453048d092620b841d1bf5091e20f83fb082e003427f81ed00763554568825f1b3d07b60d581b30db216a430180ad0766064a006c2330bbe17740068da31bfe07b436c825f1ab907b627f81ab036609240c982330362160c2ee800d0bbe368c12380f70b9a155c2aa84531ace11e470684891bde0f840f680270c6e385412f83011ab9092611985dd001a177c6d1824708a602b2123c2631a210036119841f07f600ec006415f8c6e18e46f88b231b65003620b82330bbe367c0f681b9222a15ec2c1858702be18942a985570aaa114c6b380ab08f2006c6f884e5001a37f4004828b17f6146c600400d87c603dc204857b0b9a165431b87930f1e209c3fc85c5001a089411a822f0106087c7914233828a08cc70984171bf508ce211841d1bdd05162aa8559215205146fd84291a15051621184251a3900962a98555004a2d745a8850916d100962a985550fea009463d413f814601f2064cbc104260b5410082030192058c0e4406180c201ac0a2813f232600b2113c0130036024403b81451449082e01d91a0840f0c0456a41fd8a36066a0fdc6750cca055a0fbcd6902b907d65ed8a571772136c555412982522bfc2698afa82531354540412588ca131a08bc12503ea04a400b88770742045a094c1f703f6006409481f510d22224014811713e6224a0fbc1f7022d07ee22781f5111907de1d6801683eb0a8c00c417b82f615bc14241f38e9a19f41d78706812b02542f3825883e30d3489d41e99512167c5a241e58e4a1c5c35941e3894e43820efc5cb0ac21722001c003169107660018c2c83a3000c33641cd800615f20e4c003237503a600180e8838f000c33141c580062a4a0e0c00306dd06b600183708343000c51f419f800646520ccc00313f505de001868a8223000c088417580060c5a0b4c0030d41019e001806680b7000c02d4163800643320afc0032235057600186128257000c095412180060482016c0030059055e001858e82a3334c65e41018202418a093c28f0b59046e13a82771d5d040613a82771da1038609a90fd0d7503462c585790b0e160414040cf8d1e4812065c1d10399032609382d2816b000c1448019223101262a68048815f073c06740a7878e1052014c7370cd50096291851080430cd436a401f893203ea00bc0190052007c00b8021004a161c15182a1076221ec08d8965089a254c2088957134e140c4b0401f803e07d400c8029048e07c479585790b0e17fc0f1402983ee07d40109103014d007e092801f002e07dc0fa802122060ec422980e0803f03440658101016a032405788ef0236259400f80291149046e0108749002e006401285870892254c2088957134e25845c685090332256a080c0d105520062068c0b501920e3443d40c983ee07d4010910310ee032449e80cb855a0062064c0af2306005a057c01700420ec405740b580420ec400b40af802e008400c828922861d0c05a801f00521db426f8666805300840fb81f10ce2) (ReplayFast.packedGroup 6 0x35840698039015a05940c481b10ba203ec00481330d6212cc0bd4025806a00bc25c800b008200940d8819515da344a012c00d006a00bc25c804d004a002407b86bb0fa620cc03d82751ae21a9c09f400981ee002c0208855001201bc6b0404d81ee00d401784bf0972003400580410106174435d87d70fa61f3c3bc88330ec2013403d809910aa002417d88311b95026600680830ba200dc36c80f70b2e1c6439386b10152387c5918dc101b203f40a780ff09ae02646ea40a9801a174401b85970aa615242aa85590d4e217461481450c6a18cc05484b319ee2ccc6518cc51982058407d40a9801a174401b85570aaa2c8c23c80d7029e03fc6d7809982d60bcc08e407b8016010468988551646347c6148d04809b003404185d101ee1aec3e787610db2165c20481b7035601ec0a380990462034c60a804c813300342e880350d761f3c3b0802f0972002c0208dcb009221543688a911436375203dc00d0106174407b80350d761f3c3b0802f0e421c6417d824121e20bcc3828049801a174401b85970812002c02085530aaa08742a1862502ca170426b80fa806b003407b859701ce012401a8d0d00de356410e80830c4a00dc1f987cf0ec220c40a28dc705f6382a024c0f701ce0264012806f00923562037ca1f0019012607b80e7001a165c0198099004a0fcc3e787611062371c3e98833032a0bec7058c2905c236d201ac00d001601040c9847f036500be01780350092154c2ab87190e4e03dc03787cb004a484c65b807b0d6212cc66b80f30d4e065468f407b81ee00340058041001212ac84b81b10eba1f3435d406f81ee003400580410aa6155c03788550012383484b875d0f9a11fc35d8cb7095606c2037c0f70e32154c2ab87270d6238543538cd6809300bc01a85530aae01ec06d817b0ade03dc068806f142a012411a8d5c809333d407b800d0aae155404186d9006e1aec05487cd0fae1f4c26f81390f4e20cc6688dc905f60b842598e151b6e1164024406f81ee0034112806f1aba020c12080a902723722068c5570aa601ec06d80d10e3215542ac9219081a15cc2c1810f00e6070422b410f8ab215542ab855300f6036c206857b081e006c57b80f70e5606e450a9077043e08bc3ce40db80f600bc01a8133001a002c020855701ee02a40d8819515da050c08786af01b601d40c9847f177e0534004410f9b921f2c68340db8aae043c65d40a9801a165c20485d10d7643b436f87cc80f71c6439386b90aae0d8c1af807b01b62ecc62982c1057e32e42298a5e805f1c642a985570e4e1564653802f01522bec26d8ca10cee1ad4040836306be32a45d682c1189900be2ab85590aa6329c0db81ab195600bc26c807100ea328452c8bad021e051c1ae8c5a806b154c2ab8437006a04a40af8d9283872d9426f8a8e830f336c26f8b1682bf00340058041036e154c2ab81ab0aaa057c66b807100ea29a45de8187028e2bb40878109196e150423f87d11b960d0462e41878aa6155c1ae82bf18b9057e0db85570356322426c807100ea31dc5288ba3021e051c1ae82bf18850096006800b0082064c23f85d110aa0092094c437006a155c03d8c7701b7003400580410e321c9c0c9847f0ba2215469b82fd0d7101ee38c872700f502a60058041036e154c0d587270aaa036a01ac00d001601040db85530aae06ac39385550836100401a8cd101522c3c06dd1f504e214f2054c5570aaa154c66687190e4e136c65a807b8cee1ac201ac5570aaa154c666800b0e7a137c0578b0f00e2299a017c5530aae156401a8ca6801b003438c87270d6200ba01ac5570ab204a2017c00d032637f40af80f708121654353865b107a1d840a285c7005e089431285530aae2f7a017c00d1bfa1654353815f0326196c41e8761028a18942a9855900e2115a006c00b008206dc2a981ab0aaa00bc6858035001a051c25587aa806b01ec006c2fb1aaa002c02082fd1a6200d42e888551be2036c07b800908121664115800d212248043ca84d705ca1fcc8fd8db280f737140178d0b0f9637bc00580410aa6155c2aa855900f605ec2558d31027203dc3578aff163610046c9407b801601042a985550cee02a2017c07b0cee01ec017800b008212ac69881b70e4e03dc00484090412070c6e2832d0d5e04e40068acd1aaa0c540c341c385f6355413f82f71bad00be005804110aa37c403d84ab1a62036c017847b036e06ac099814701fa0bec8428d550f3203dc567800880f7065407981b70aa6155c0d580f70012070c0bd814700ea0bec03d822b1aa9070e07b840900121c64393869f0d72003417d8d54827f04fc42e41b390aa38020c9c00b008217440c98dfd1a7e11fc5768e1e832717440058041092e12046988aed1be1061e1778db282a72c540ab408587c607ac042821080fb278c4f084d313cd01ee2a9855700fa01ec5df8bc4829f04e4876414d845221020a2c4091be904fe31b86391ac22c8c6a5411d9bd647dc6d8407d8aa6155c03d8bb8804b0654689400d806a2742005c00d09fe1c840db8553035606cc3938555027e002c646814f1646009408e838b00fa48248f981f30cfa05346158b51188e051419881930656325c60c91f5066a2bc20a2c5530e4e051464b80310aa60d940c341458386154c2aa8c8d0d8a19343e087b722ae0dd45f482450572)))) (q (q (q (ReplayFast.packedGroup 6 0x3d4c0308b0501f2394c0198f4d0b6203ec15e809f02c103ee7a98f4d0b6200cc2ef80fb01422794212907908263d44222814d0c023d5c299852f092e27c207dc98714061abc11f8f4280c300e407c8b05044a017414683c504723d0c07d8b191e9a394c01985970bbe005c03091011daa12641f987cf0ec204fc3538f570b4e02ec2ff403984ee09cc01c82751d46097c4218fa681eb04c40174021804228c201cc0f5108600e20a6c5a71b4102ee2d380bb0c0504f65fa8a02807309cc13a8ea1007206e205dc5f90e9202ec37681aa8073053411a862501ea09d413984451d323a5c83c85b1007204f474d81611d4a105c58841b984e609d475080f50bbe09d413986030b4e3a9409e8e9681af1bd406b414d829a210c07a414d84ea09cc74b827304ea3a8407a85df0bfe169c752813d807209d41398e990d4e125c09e813e81eb09cc07a805d029a05ee30b80870f65053602e814d17ba289c8a2414d84e603d402e91130c02115c8a180ac828b300c033c4df157d01760a28067160a01740bd80d306b605320dbcad11e6506ce7aa826515a23caa0bdc14500ce2c1401d805d02d6034c595862515a205ec130827b1e6505ee7a9817b1e5505ae57e80731571059e11f915282c3165c586406780ce058207cc0f904c209e4726406797fa019a0b0c16104f205140b5816704c239348eb808f077e01741ad80fa82d7058413c8261028a017457e844f0c4a2cac1128075047e13c40d991d91e623c74796816b1e5d06ce57e86251656089472f8e4b1caa395c0b5c597009e3484413875d20e6425c32c84d5054211da0b0c16102d605140b091d91e563d4c02e8b2b15fa18940bd41b18d4e19e20bdc225047e3d2c7908f4d0b2e0a2c1024161828a0174729816106b605141318f2b23ae023c6a780fb00b905860b08625028a394c1318f2b012a3d4c02e817b1655065651e82a1143105ee112823f1e9627945ca8f2082c301742358afc828b051402e835b02c105ae5fe8167815a460c5354161828a01740b080d3029905861df827504ee09cc07a8ea323ae023c5fe80fa829b00ec5ad91812306077484f414580ba0534037822504be09cc01d80d3047e01d457e84f10c4a2b447d28f791f423e7c2cc8d21007205120a6c27504e63a842cc806f044a09d4139805d00e608fc03a8e991d2e2bf473284f10b6200e431285c5028b209c416875d0c4501be0a68b2a80bb017455e806780e6053202ec15f00c601b40b3806f00ba05147a9824300ce2c140b08b1f07aa2a1c3a991e502a2169c3548f5682c301bc0b3815f00da018c1218067160a177c02e8f53028a058457e416782be018c036827504ee01bc02e81450486019c7508ea302ce177c58f83d5150e1d4c2fe81510b4e1aa475240678e46022c2bd806704a9059e57e806f04ea09dc02e81451d423a8c2ef8161832a053a037c16100e601bc02e8161028a3d4c121806302ce1abc58f83d50ea605420b3cafd00ba01bc6a7816702c101be02e80f502c201cc037816100e62bf412f805d048601547d28d9902cf05140bd814f8d5e19e202ec14f00e601720a7c14f00bb0984139805d1a8a057c0b3816b048601540bdc74f218a0d5c026822282d705141e48167163e3404130827300ba1abc798416784f20984139805d1c9a2bf4037d0d301590176037845300de2af402e85df04ae475c00d8ab902ce180436487470bfe15c4029824301a2088a0b3c06f157a01748ec85df04f205141e4827302d6059c2ff416b97ca0a94636406f80ba177c12b91d70122482c00b815f02d606540b8817b0e921b242fc824300de06ae0268156832b005c0c9d2050d6e169c0bb417b82d62c7c02e85df23b209e40a283c904e6340472f86a9155e398a0b5c05d0bbe476413c8273028a2bf41ea8a870ea617f40a881678b4e397c3548e6280bb01740b0c14f02bd0176594805d02cd019e00b802d0446056416d80c280bb022c12a80170076017403381610185059e594808b087d058616b802c82bf2cac58f8b5a828b0514139826104f609e47948f4723b239420a7cabd029b114c55c41459e86097c13b82751f1e3f7c8ec8e8881d703ac098414381de0c32053c0a703d104d6136845d15f1048e35488b5047220f43b081de821f080c301410d8786048c01741038206043405a407f83b60304017404b8b4200cc31c83e101b2128c8468a49021e1f343e981bf2102059c3d38833026a0b3c32e81190d821ccc37386a5107e01fc025878c827f165c2d88ac923f904f68d29158825300fc2d5411d85f6407417c8f0920320c7c7e083130ec9043e251880b217e1ca207fc6911a49002600491a081fb002410540618012018207dc009044d02ee00480ba81ef002409e40e78012306a072c0090ddd036e0048b6081af002432040d1801229e2054c009078102660048646810700248ed407b80124782037c009230901460048050809b0024872404980122122020c00901c900d6004872e805f00240dd40258e9219c45f0871d0d1a0664382400d801a00945da84d51765009626d8a06801b2a8c55284cd154d002e1bb82d10ad1002601a802f001a002c02080f7004a002442a8aed032606c435d87cf0ec2002c02085570aaa034c02480ad1ace11ca004c025009a003407b8597006a00bc25c800b00821c642a985570e4e) (ReplayFast.packedGroup 6 0xe1c04d82a3057a0512025c001048a012c0e080a3014e026c15182bd18162cec5ea84671805026e04d82a513aa0cf450940a784a6054a051c169204e0952030c0610159026e4fa8a3914ea29f40148a2280c304bc019c0a900e600cc0b5817500c202b404ac095032900ce003801500ea01cc05480010402005c06491b7008a2bcc0e08033089e05d483e8617225602cc05a86490e621c4c83c815b17621dbc05388370572026c62380a3015d00ce0548007002a01cc0228af30382005c06480750002080c09a80d70066217c35b80b90cca43cc0ec805c80670f2401982bd0175035e0d9871d17c102ee5a3839f072631bc61386c90365017602e82b9057a3122054c007002a01d403980bb01524154278814102c2000400b844f032a035c09c81e90cf200941fc86b70326151c18285dd03da098c71e40d782c2005c130827900c239d4012814e8153001c00a807500c601cc05d80010406005c90585df01ca475c12b8baf01221e0c58a815302ba03e40878017162a05740548697089e03ac06b40e58402005c30b81c913ba0b5c072414180e602b207cc5df23ae2dcc04892090c050396100801720aa41f40e48b73035e0564904825c817700041008007002e00540b58099808e0a6c0e481af00ab0a5c0258b7305ae4822023c61f01f1011623a91d0802b09040004007836e001c0f9801516b6460c5954015841a00540f98007036e000400b804521a60704166912b089e1d3c023803f182a01540e981ac808f0424176833f02820372022c001036e30541a6910a802b00040f98007041a06dc2d490db004e00440098015008a065c05d90d3059a4454023809916321c740b781551b0d02ee86d80110b52084402380bb0599011e10480470c2e44540728e2081c31c4c1c240db982e0cf45744027802e06bc0d38111031d001e10681b7000207cc0038b5b02be2cac0138af315b606fc00d82d8804f436c00881ba800f07cc10681b70002001c0138b1f0c2e460456d81a70b52436c83b80130bbe0b8458c84350c05009e0008185004e470460a404b8b524792013c00101762bcc0138bbb0e9a0f640d1874d05f60b841a492090e0a179412d8013003602c42b88220804f036c00082f905f60b841af8cdf004e09f40508f09200237946f3901d1f82401c0b6804a804f3a847518e971c7a3a9473e8e990bd60f7c251865103de009a06dc001073e2eec8ba8c148177436c008801305c20d7c1a48171044210143a6843507b22c645ec400783e608340db8001002e0b34070821f15e6070489581e50e9e11140039079017609f410e9019149604a40ed40bb9d423a8c11c81d08133185c1048047002e17dc3a480bb061602640ab85bb043202a406d40e183e606dc166820d043e44ac3a4800701c107460e8813c843f00040f98618843b0ae415a809b165908462dd832283cb1d24318805302e2057433081e482eb005c3a481750c61018601982b905462f9c1cf8b368067018401941db8d5240720e0c1db04f609e474941618382098413c8e6a82b305640b0420d836e000402181f3215615c42b98053015a021c16690d305c20832043c0ad00a6460c0558087165508365ad82cd069210f411084e11615082e1328f9f08323e8a102c20505761f9a102c9db057a2b9209ac135057a1dba0f9c23d000107b67728ee9082e3b9a0f4c34307fd06560ca82b905462f5a0f1ca050ded076e744827d1fbd0256579809503b32c040e8c27d1699070674482631f1d04767e98fd7082e3f6a070c00122160c4c11e803f21b604a417c82e1023a09f47508ea51d2e38f473e84a301c106fe11d81bb8692086a0dccf971f22105c7ca41b788a2114c000823d221604a403886db17de2f7a0d9c6710e8e1c120d5c05302e505ee7fa8ff109423bf20b9c1711ad2058a0b0c24f02a7005c1018152803b00740d0414d8db6037606e82b9056a2e6c2a58b9e81bb292c06e82b302e5001e00382b3056a00ca07dc2b9052101861cd89f880bb295415d8a3c806727bc1cf8a4c8003000402e817b006500e6886803b15a24152019c06104f60984000803b007201740698033036d03e6392871700a605c42ec8d8b03a21aca030c00100ba05ec01c800101a600ec02e81b30067034c01d8601015a2b448a1911308ad000602e8001018200e458280f90bbe114c22885ff0c0215c402985a7053601cc03890e70db62f7c3488490800f2b7c1cc839b166900161e28060800300e401982791cbe2c1407c85df00ba0a2472a8e570b2e00047258847094a41cc413813f1a421a9c3128b391cc5000601c8b0501f2177c01982791cbe395472b8005000218942ff84570b4e42ec73182cd0d4e08fc35b8628800b165c21984450bfe169c73184970d4e04fc413882d0eba1f5400383f2800300e401982791cbe395c2d88e550b2e0f7c58280f90bbe01741e2801701f641e405d8e591cc6125c353813f104e20b43ae87d507da0fcc35d8417000a00040038e371cba0ff420184b709721e4c72d863303c503ee01c803304f2397c72a85971cae2c1407c85df01f6348441588330bfe18042d386d11cc6125c353865e81f72ab442c40d783ce00ba030c5a703b2035c2fe4033807201847908c2500ba394c7a982891e9a129436e87a320e61f544138f4b0b2e00cc8fe84cf07e5018601c8f4b0072)) (q (ReplayFast.packedGroup 6 0x16002804100bb0a2400c823d03560a5a022d1450e2e0df2020c041000a0a2400c800105fe080c100835b02e601740ee80450392047c0a3405d80820d6c1ed80bf000a0a2400c820302e6011414d81a72162428438a81b50996021a022c23d0009010602080050512006400082ff040605cc1798301019201741d9823d05362d6402281a7036a051c35b86d7026a322a02ec2890032000400282f301920c04101817304020b9c17f8041047a01cc03a91b7091e072414d8061036a03c404180a90d6e1b5c09a8caf0caa1e5c2368ae103f20172054c18d1441020e35b8289003207248db813515a202a43cb846d15c2020a030c06105720aec53e40a982f609f474a8e3b09423a3a053c0a71dd6098c72240a786a21aa41318e488147390c1318ee881373e5c1318e8e8133299426f8a60812b126424d8495206901e671d82631dc101060028289003200fc11e8241013100a634c869502ad009e1448019078a09341bc8121005d001603c8029000a01d40138041011f2a8400083f90d6e0c0c02781390f22126402a404180f2090c00280270b5a0a341228127154221b403a806d042e00a41ed81a900e60a2400c83c5000202f41d783a10d5e033409c804f06060104080847b0cfe041c0d0825102ae18cc09182bd011b27dc51d8a7708ce29fa020c5ad00020e842f08521022a298c12d804101c6160c1e88035098e1a72013c07900da00a40398027046e2f1c51040878ace0af403ec70900f901e61ad8029810e01e40028aa1005201cc0008075040a1adc09c8303009d021e1b1802880f301cc01480790076217c5cc407980e600ec11f8c0e805301cc00286d7005221b403c80858d5e2a82041c83700b901e60398005005221b436b80010d4e0bdc0804061949a0af46374055823630ba027c8191c6e09f476d400b861a002c025c2dd00462c62002c00506c6000430086fd0d6d00e61e2828d002a2c640178023026100ce146828900320f1412683a7001600b40f380410619001601c807300c601d40198243042e084c0028cf30001011e79882631cbd010e02186af0d5634ac7b9402181d2050a002c17105120064102813519e2177c14680050041010e5ba82751d221a9c74a402184121b5c010804309e61ec43bf811902e2000426e8797008e0c3400580ef0965011e07981130f8a04ea021ca2b057a304a01cc171047e0a5c5b9800106ee08fc2478bea806701cc0368289003200a41b18047173100a60368073004f05c45cc402180020e2c15c82bb00410096041818302fa03d200ac37901222c62007c33d15c5001e38d872d0c61000600380150002003c037802515e600fc058857300a6095c12c8adb01222d6c55e81e105c203841ec40258002003c30c40078002001c0078025078a009c01f80b100a60a6c0d781a707a60d7400440278002001c0078025059a415483e8617035e023c01f8619034202c489585730e26409c4ee402581820a6c02983f4802b003c0038001008642ac00a80d3010e2d6a00bcb8f16fa2cc45e18029179500560298573002e11d414d81c9052e096c06082d720f6021c21e82cc801f003c0008201040600cc00a90d3000e01cc0128027012a001c00a807500e600cc869800104060804007802709e22bf4012844f0c5a015418282ef01f2058409c8e3d04c63b8a013c01702e6005c02581050391009600a8073001e00cc869827b04f2009c57e802503823b34357867910be1922012c033002a434c039802715fa113c03a84f10002080400b8063033e013c1e4847709be19e401286b7218a081c01c404f80660054869800700e6009c57e862d04f20004100801700c6067c007820302c23a445b985df01f20dfc103819303623a5201cc061014d009e13c827b000e00540078033044a0a2401381c11cd23b3475c8eaf094a1e7c4184027802e009c14d907d008d003e04d8001040200cc00a90d300e601d4007803909e2013c055819515a202343ed820b02723c22027c007002a01d4039803321a600e42788afd001e026c0008201044a320c8ec844f00aa193c177804f03d204e47808bcd1de63c1c7718eff027e1e7c107404f9df63f747bf8fd31fae3e3c7d78fd50b6600dc06c804f0109015602a86b70cf101560f48fe10d4e3f72007c01500ea01cc04d8001040200cc869826104f6003c01c84f115a23bb409c8b9680730004100800700e6303a007c033002a434c00380730002080400b8063033e00e457e862523b201d42788c8304c2026c112805505de030c055819500f2028c37d8061001e0f24053ca35072a2932007cf991eee3e347ca8f911dc23e4c2d981eb01b20f8c01b8597009e003c41785c4814707b409c81b880ab00040038015040200cc00b8063033e00e48ec807500e6434c2788afd04c2113c35b867903d23e743538f988073080400b803908ea06ac02a81a08137026c0198105021206240008305002a434c003801700e6018c0e2816908ea2bf42788195023a113c35b81e90cf1026e019811304c20414000810903120c1400a90d3000e005c0398063038a05a423a808b15fa06540dc83c9089e1adc148406185720a8c5e8839517cd012e00b829b0392069c54f40338066018409783672176001c1ad89f309522c7c1e987150e261c5c3a98063034606940d3832d053605442de804b02c2) (ReplayFast.packedGroup 6 0x44340d38008805f0ed41bb8d52801f003c15982b5149900968c880dc804730c409e402188a6005600182cd00e2000c16680c105120064011801505362fdc0298d4702c500560118003059a030400a802503aa078c00283c500020864017832100420a2400c80690d6e04ac2ce81fa8043000c1668021004500be03d802f21aa060441b402380060b340608025000a0a2400c802300660a6c30f861b03f6024a019c003000a009416680230d3e078c873910b0b5e21b42239079168209dc3ee82351aed00960458015004a000c16680c105260002012c08b00060b3400a80a5051200640ea83c5018200040bf802f025601642bd81fe802b000c0f182cd000a000400a8777004a1d1c060844700be41e441b86ff01261adc35882110535009600182cd000a1ddc011802188a21b6c5ef401580060b342288003000a005400083b506f20f1416680d500a20dec12681e305120064223806920f20082011cbf706da0cfc8858aa0804320dc5d8802c802b00041da824d1099004e4e982bd1551001600080150bbe000c1e2802507521be437883af1632006c00282cd1c0e26f4009857100422dca002c28900320f1430b85f9000a2772009c00107522c6400990db0046006c86a80150de21c0427d83b30dfa1be41e289bd16e600d40268221064a084434d8695061a11e42568520804b000c0008601004a02fc1d08757163234d40099098804b09743008001002a000c0128033074e074c58c80c5021a2912019c025026600742ef86030b4e16a42c886010c2e00042f4824500060f141c583b5015a0ddc1bd862f006a1a0c227803305660ad452689ef147a291c050851f0e6e211c0bc820901e60c34198834d033a28aa019c00f180e00041c58033057227ac50180a103fa05e4198878480671cdc000838b172228045968527104a08748e4814902f2203c3d287e5107e0a1c21880df09464802012c01d000218042f48003071600941d3844f006300c415982b5146a276c5268a3d148e1b040e58a968063003c000838b180e00c415c80cb140631f44ff4031972228045c5851b039e4112012c01d0bbe180c2d385a90c02185c0008003078a0ed40568377049a0dec3178035002201dc2278445007a0c34108802505660ad442389ef014228f2012c00f180e00c4000838b057200944e98a0301a207f419a89fc8063003c6038737172228045968b93016e0272012c2b91712292a010cb2f00fd00762298600801f2e8415c8a108017282c15e8bc2800b00d402680290441000e0028003222a069c08580050016000c88a80c50049002e03a8005000641541098217090a0174005911500ae03140d3913f05120064000800f0e921c0437e83b3033202b40108cf10ede0ae42af84ad0521003e002800320aa084c10b848500ba17a40059115018a069c0d780b3227e0a2400c8001076a04440078001076a0e2c227806d07f2033c055819119e213fc00e82b900822a3200ec01d0062032c01c804309b600ca021c9e9208a278a007c48500020ed42f4838b089e01b4055819119e213fc3b782b90152003c0e7873721d202bc360809f184500e64ec8335145100c65268a47146a1b04030400b800a000c88a80c50016009602e8b628017001430b800320aa084c10b848500ba445406281af0512006403681a105ae0e2400590c5020e02e200eca4113be0cd4516400b87120c342d385db0d9a055a001c00b13e6001430b83c500161d2489585f9051200642ef801d13ba085c832800300021bc45738215006a00a403a80390766026200ec0010752002a008c0110039002e0028617004a2b6c3ab80830b521e240128005035200043ab80830ae212143fb81d7034a06f414480190c2e2b6c2ef8193051a169c2d4806d00e631fc03185e9089e4584122838b0742002c58c80f30a42010c066808d006204940258d9316da33ac61e852714b5012e26a81c3030e119c61940318bc600c464b8b6d19d6297461e403180622dc464f8ce50efa3102018cc3721d1009603a8024805729dc53f88b314e500960008025047a123c17f800520fa06d414480190c2e00fc0e482e701e20c04059910d236e00c4120844f15a2021c536846d15c2012c25a84ff1b2601f40fc802b05721aac0208c68810f00040028025047a44341448019089e090406480310169012e0438024801715d42d3800a804b0094002806d00e62b4402a886d088a41e489587150c2e19242278075044a0a2400c8bc1016a11ec33f87df1682364c349834b004609440e4821702ad010650b809f015e1cdc57484d518c100ce2688a68804b009403680050c2e113c03a806300e600045e080410486085c71085750b4e0c34019804a8153036c6384041800201b40128015000a185c2278289003208fc16f82f720fa2dcc0e481b5074e03c4020846d109d01061b18331000a113c03a807300810096054800500020f14121821300c60a3403a821700da185c2278073060600cc1da8025019e044c05cc44f00ea01cc05ac04101f61dba054c2f500010266227845303cd00c630b828900320f14324874f0b52177c0bb803506f6277411d83010061003e608800f18d1021e1018e2081073884895404180020e2c14882b9149e010404189e309ba29da041c5150335018603081cb13b501865238a3d22a22932020c09913bd))) (q (q (ReplayFast.packedGroup 5 0x7a010c023004100de30881c7012500be0178d3a806b0fe4006403380521abc678403196e600be01486a714e100a6023825f04ea39d2011c67909be13c2010c4770572349a00fc00300dd003e667800e803700041c582a517562e045bd88b316f1006600b82a516fd005658e82bd054a2752008c0a700f1003e51882a3179d002e300800300020e2c152800f001633245d48b5e801f2acc5618a831576452455a400b8396137c5f68c0d09f22ffa004cc0300ce3022002cd2f1551000e00180050002002430b844f20aa44fc88a8011034e06d4007801500161fdc10884cb04ba439c8518ba7142a0ad403e40158e9200543788048801f00140049115018a06d40d3913f20aa00043d985ad05e6307c60a400b801600140049115034e003c08181f0801f0014004800b000617a489f844f222a06bc007400b80060014004905504ba439a004c00b003600140058009000a002c00c8001052e180400f910b182a0b9c245401fa0ee031400c843f0b5900668a2812d03c201140b8861f21461212005c00500060a2400c83c5059a03048a2812d00be1c9438b81710c3e186c0058298801300240b8401b875e000200ac617051200641e285f70e9217e437880290069003e007801b00020e2c0118015074e0b4419783890d7a454200dcc0705660ad4523401580020e2c018400b869e07ec35940098512006486b81a7052a41dc2dc861b03f634ca002c009001611c40ee8171000a0d4c24590a10e2a4554146810d012203b403581a0800b0024005847102e2000c000806b002a0eb40024015a21602c41d08487053500160058071001211c40b88a210006001456d8cdf10da0d74042400b800600240028001002a007c0b88011017e05c456d8cdf00ee00ec01f886d0692002a00ac001002a0eb400440118036004200ac001000600240108014804f211c13e8bb68043442c01f80bf0742031c03b4015804200240028015004b0d7c0474015802a0084002886d0012000c000817115b6337c012810105ee002e1ed8aa10472002a012c00900060014010801502e22b6c66f86a710d9008600a80ac803f1d4c1aa82eb01fd004e1af8bc88017004c26f800a802b02fc004c00500060a2400c8001002a44ac38a874f0eaa1d240048021051a007c01781d3021a016c0124021a2561d543a7871500064434012401f8012000c00a800522561d543a78715051a442c01280090266210c00a800522561d241448019078a000403280d5004e01542c983b502ca016c07b818b009e00dc00f40098006001400a912b0e9e210c004875500420532004c617078a00041b6833f1542442c01f848f0536) (ReplayFast.packedGroup 4 0x1d3c0028003000209742278009165618648a98d3506be08b406780348013018c1b183570011004600c8601000a000c0008017164e0e84056916f002218640198d3a8023000c0008017074245bc300862f003242840d281a3037a001459380ad1a6a0f1c1df825d089e18942f4838b00c6004400e823d05fe0b9c08783270b06176c2ee80e70d3a457c2a1802b0bc60a8c04d80a302722b0200ec2250006090c0148cf10446077c189882f0ed60d1a008c06300da000c0008017074245bc300862f003242840d381a50346001459380ad1a6a0f1c1df825d089e045c019823d05fe0c04173810f00220c9c2c185db0bba039c34e809722be131c016854308d2007404a8adc803b001400184df09ba2fcc1518a60802f18042278016803700ec04480fc8033000c300825d02ce00041798171089e001417b801706b62c9c1d08d3b015a00c200bc00500062cac03a8020801711bc27840098d6e088c1808242800b000c000845302d60ebc001816b03c2435c001816b003a017c038807301a611442238005000600041d683a1003204a417f80090006005c0fa800b1e0a2f7a00cc00310da2a8411c86af00310016001800105e62f7c36d821b004e0eb41d082f705ea001400b81f5009e04dc782801a80130adc14f8008803b000400e8073075e)) (q (ReplayFast.packedGroup 3 0x45c007864900a607da007c00f0006002c0b58075001200040098024801f002c001816b046e005a005c009000a000c0b8800b16b62b6c595400b80ea05c400480050006003c56d800a801f000c0b58011000a054403a80150012000400c801d047a0c04173814b001e0cf4645401d8012021443640198002000c0b583ad002f0014056401180060d6c0b54009800a045c001800100121bf40088b5b0bf217dc00b800300020024002801116560e948b783b1015a186437e802e8023000400483af0022000400486fd000a045c0018afd0bf217dc00bc1770101004603a800100120ebc002800300162bf2004c6010022) (q (ReplayFast.packedGroup 1 0x400281170012002c0078b5b1656001c3a78adb08e2113c0e6872500a600dc0ae89d710be024c32282f3079a131400d80270019003e0058009000a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30742 : (runProg 6 (evenMask 217) (s30742,get4 s30742 0) p30742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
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
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5894 := (m.poolC false [20] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h68 h86 h88 h90 h100 h102 h104 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u104 (R u100 (R u68 Z1851 68) 100) 104)
  have u98 := (R u104 (R u100 (R u68 Z1857 68) 100) 104)
  have u116 := (R u104 (R u100 (R u68 Z1863 68) 100) 104)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30742 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R Z7695 u98 98),(R u1 Z3 1)⟩,⟨(R u90 Z904 90),Z4773,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1873,Z5502,Z1873,Z1873⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6580 u99 99),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z201 1),Z4020,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1094 22),Z4904,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u44 Z2139 44),(R Z5801 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3012,(R Z6962 u99 99),Z3012,Z3012⟩⟩,⟨⟨(R Z485 u26 26),Z4318,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1332 90),Z5035,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2349,Z6038,Z2349,Z2349⟩,⟨Z3223,(R Z7119 u99 99),Z3223,Z3223⟩⟩,⟨⟨Z707,(R Z4608 u102 102),Z707,Z707⟩,⟨Z1494,Z5221,Z1494,Z1494⟩,⟨(R u113 Z2533 113),(R Z6256 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,(R Z7340 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3771,(R (R Z7739 u98 98) u99 99),(R u65 Z27 65)⟩,⟨Z967,Z4809,Z967,Z967⟩,⟨Z1934,Z5650,Z1934,Z1934⟩,⟨(R u127 Z2852 127),(R Z6690 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u22 Z267 22),Z4072,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z4926,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2155,Z5817,Z2155,Z2155⟩,⟨Z3075,(R Z6989 u116 116),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z543 79),Z4356,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1375,Z5052,Z1375,Z1375⟩,⟨Z2365,Z6102,Z2365,Z2365⟩,⟨(R u127 Z3255 127),Z7177,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4668,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u90 Z1527 90),Z5267,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2549 49),(R Z6316 u99 99),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,(R Z7435 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,Z7806,(R u65 Z66 65)⟩,⟨(R u68 Z1010 68),Z4852,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2029 u99 99),Z5707,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u113 Z2940 113),Z6895,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4116,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1200 24),Z4964,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u44 Z2198 44),Z5845,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3128 63),Z7015,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u68 Z602 68),(R Z4480 u102 102),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1412,Z5137,Z1412,Z1412⟩,⟨Z2397,Z6170,Z2397,Z2397⟩,⟨(R u63 Z3272 63),Z7226,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4714,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5304,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2668 u36 36),Z6448,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3614,Z7586,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z176 68) 100),Z3886,(R u100 (R u68 Z176 68) 100),(R u100 (R u68 Z176 68) 100)⟩,⟨(R u24 (R u22 Z1078 22) 24),Z4885,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2107,Z5742,Z2107,Z2107⟩,⟨Z2992,Z6915,Z2992,Z2992⟩⟩,⟨⟨Z429,Z4178,Z429,Z429⟩,⟨(R u90 Z1316 90),Z5007,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5866,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3198,Z7070,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z660 79),Z4534,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1434 90),Z5178,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2509 49),Z6212,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z7255 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z792 79),Z4745,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5460,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),Z6520,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3666,Z7642,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R Z7704 u99 99),(R u1 Z8 1)⟩,⟨Z917,Z4778,Z917,Z917⟩,⟨Z1894,Z5506,Z1894,Z1894⟩,⟨(R u63 Z2814 63),(R Z6596 u99 99),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4034,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,Z4910,Z1129,Z1129⟩,⟨Z2143,(R Z5805 u102 102),Z2143,Z2143⟩,⟨(R u63 Z3037 63),Z6971,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4328,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1336 90),Z5039,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2353,Z6060,Z2353,Z2353⟩,⟨Z3227,Z7126,Z3227,Z3227⟩⟩,⟨⟨Z715,(R Z4620 u102 102),Z715,Z715⟩,⟨Z1499,Z5245,Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z6280,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,Z7393,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R Z7746 u98 98),(R u65 Z31 65)⟩,⟨Z972,Z4826,Z972,Z972⟩,⟨Z1944,Z5661,Z1944,Z1944⟩,⟨(R u24 Z2872 24),(R Z6701 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4086 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1188 24),Z4934,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2172,Z5825,Z2172,Z2172⟩,⟨Z3086,(R Z6993 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),Z4364,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1389,Z5056,Z1389,Z1389⟩,⟨Z2375,Z6112,Z2375,Z2375⟩,⟨(R u127 Z3259 127),Z7190,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4680,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u90 Z1533 90),(R Z5283 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2574 113),(R Z6340 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3560,Z7443,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,Z7817,(R u1 Z100 1)⟩,⟨(R u22 Z1031 22),Z4856,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u104 Z2064 104),(R Z5722 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2956 113),Z6900,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4140,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1247,Z4987,Z1247,Z1247⟩,⟨(R Z2238 u108 108),Z5851,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3154 127),Z7032,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4500,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1421 90),Z5146,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2401,Z6182,Z2401,Z2401⟩,⟨(R u127 Z3292 127),Z7237,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4724,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u24 Z1617 24),Z5310,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2672 u36 36),Z6464,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3619,(R Z7597 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z3978,(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨(R u22 Z1082 22),Z4890,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2113,Z5748,Z2113,Z2113⟩,⟨(R u90 Z2998 90),Z6930,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4188,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1320 90),Z5011,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2313,Z5870,Z2313,Z2313⟩,⟨Z3202,Z7078,Z3202,Z3202⟩⟩,⟨⟨Z679,Z4542,Z679,Z679⟩,⟨Z1438,Z5183,Z1438,Z1438⟩,⟨(R u49 Z2515 49),(R Z6224 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R Z7264 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4750,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5477 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2753,Z6528,Z2753,Z2753⟩,⟨Z3680,(R Z7656 u99 99),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,Z7710,(R u65 Z19 65)⟩,⟨Z940,Z4783,Z940,Z940⟩,⟨(R Z1920 u102 102),Z5604,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6620 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4044,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1171,Z4916,Z1171,Z1171⟩,⟨(R u44 Z2147 44),(R Z5809 u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3051 127),(R Z6979 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4340,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1340 90),Z5043,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2357,Z6072,Z2357,Z2357⟩,⟨(R u63 Z3247 63),(R Z7136 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z719,Z4636,Z719,Z719⟩,⟨Z1504,(R Z5259 u102 102),Z1504,Z1504⟩,⟨Z2541,Z6288,Z2541,Z2541⟩,⟨Z3465,(R Z7424 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R Z7758 u98 98),(R u1 Z41 1)⟩,⟨Z979,Z4835,Z979,Z979⟩,⟨(R Z1950 u40 40),Z5695,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6706 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4096,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 Z1192 24),Z4955,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2185 u108 108),Z5835,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7000 u98 98),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z562,(R Z4436 u102 102),Z562,Z562⟩,⟨Z1394,Z5070,Z1394,Z1394⟩,⟨Z2381,(R Z6132 u98 98),Z2381,Z2381⟩,⟨Z3264,(R Z7199 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z749 79),Z4688,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1542,Z5289,Z1542,Z1542⟩,⟨(R u49 Z2597 49),Z6408,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,(R Z7568 u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,Z7851,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1065,(R Z4870 u102 102),Z1065,Z1065⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5729,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2966,Z6905,Z2966,Z2966⟩⟩,⟨⟨(R u68 Z390 68),Z4148,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u90 Z1262 90),(R Z4993 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2246 44),Z5855,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3177,Z7036,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),Z4512,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1425,(R Z5161 u102 102),Z1425,Z1425⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6192,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),Z7244,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4733,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1648,Z5443,Z1648,Z1648⟩,⟨(R u49 Z2707 49),Z6486,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,Z7622,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),Z3990,(R u100 (R u68 Z185 68) 100),(R u100 (R u68 Z185 68) 100)⟩,⟨(R u22 Z1086 22),Z4895,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2130,Z5752,Z2130,Z2130⟩,⟨(R u90 Z3004 90),Z6940,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z455,Z4212,Z455,Z455⟩,⟨(R u90 Z1324 90),(R Z5025 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2321,Z5890,Z2321,Z2321⟩,⟨Z3212,Z7095,Z3212,Z3212⟩⟩,⟨⟨Z692,Z4550,Z692,Z692⟩,⟨Z1452,Z5192,Z1452,Z1452⟩,⟨(R u113 Z2525 113),Z6232,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3403,(R Z7290 u116 116),Z3403,Z3403⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4761,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1735 u36 36),Z5486,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u22 Z2769 22),(R Z6548 u98 98),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3688,Z7683,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R Z7730 u116 116),(R u65 Z23 65)⟩,⟨Z961,(R Z4804 u102 102),Z961,Z961⟩,⟨Z1930,(R Z5621 u102 102),Z1930,Z1930⟩,⟨(R u127 Z2846 127),(R Z6664 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z4052,Z247,Z247⟩,⟨(R Z1179 u88 88),Z4920,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2151 44),(R Z5813 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3062 127),(R Z6983 u99 99),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4348,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1364,Z5047,Z1364,Z1364⟩,⟨Z2361,Z6093,Z2361,Z2361⟩,⟨(R u127 Z3251 127),Z7162,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z723,Z4652,Z723,Z723⟩,⟨(R u22 Z1514 22),Z5263,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2545 49),Z6306,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,(R Z7431 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R Z7768 u98 98),(R u1 Z45 1)⟩,⟨(R u24 Z988 24),Z4846,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1998 u40 40),Z5701,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2921 49),Z6886,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4106,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 (R u22 Z1196 22) 24),Z4960,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨(R u44 Z2191 44),Z5840,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7007 u99 99),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u44 Z581 44),Z4460,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1402,Z5098,Z1402,Z1402⟩,⟨Z2390,Z6156,Z2390,Z2390⟩,⟨(R u63 Z3268 63),(R Z7217 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4704,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5296,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z6428,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,Z7577,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1072 u86 86),Z4877,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,Z5736,Z2083,Z2083⟩,⟨(R Z2987 u26 26),Z6909,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4168,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1268 90),Z5000,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2254 44),Z5860,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3194,Z7047,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),Z4524,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1430,Z5170,Z1430,Z1430⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6200 u99 99),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),(R (R Z7248 u98 98) u99 99),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4739,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1656 u88 88),Z5456,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2727 113),(R Z6497 u99 99),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3642,Z7637,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,Z4004,Z194,Z194⟩,⟨(R u24 (R u22 Z1090 22) 24),Z4900,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2135,(R Z5797 u102 102),Z2135,Z2135⟩,⟨Z3008,Z6945,Z3008,Z3008⟩⟩,⟨⟨Z481,Z4240,Z481,Z481⟩,⟨(R u90 Z1328 90),Z5029,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2344,(R Z5942 u116 116),Z2344,Z2344⟩,⟨Z3218,Z7101,Z3218,Z3218⟩⟩,⟨⟨Z696,(R Z4596 u102 102),Z696,Z696⟩,⟨Z1481,Z5217,Z1481,Z1481⟩,⟨(R u113 Z2529 113),Z6244,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3420,Z7296,Z3420,Z3420⟩⟩,⟨⟨Z864,Z4767,Z864,Z864⟩,⟨(R Z1786 u36 36),Z5495,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2790,(R Z6562 u98 98),Z2790,Z2790⟩,⟨Z3704,(R Z7689 u98 98),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R Z7696 u98 98),(R u1 Z5 1)⟩,⟨(R u90 Z905 90),(R Z4775 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1874,Z5503,Z1874,Z1874⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6588 u99 99),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z206 1),Z4024,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1095 22),Z4906,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u44 Z2140 44),(R Z5802 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3018,Z6965,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z488 90),Z4320,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1333 90),Z5036,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2350,Z6040,Z2350,Z2350⟩,⟨Z3224,Z7122,Z3224,Z3224⟩⟩,⟨⟨Z709,(R Z4612 u102 102),Z709,Z709⟩,⟨Z1495,Z5236,Z1495,Z1495⟩,⟨(R u113 Z2534 113),(R Z6260 u99 99),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,Z7341,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3773,(R (R Z7740 u98 98) u99 99),(R u65 Z28 65)⟩,⟨Z969,Z4810,Z969,Z969⟩,⟨Z1941,(R Z5654 u102 102),Z1941,Z1941⟩,⟨Z2855,(R Z6692 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z269,Z4076,Z269,Z269⟩,⟨(R u24 (R u22 Z1185 22) 24),Z4930,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2156,Z5821,Z2156,Z2156⟩,⟨(R u44 Z3079 44),Z6990,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z544 79),Z4358,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1376,Z5053,Z1376,Z1376⟩,⟨Z2366,Z6104,Z2366,Z2366⟩,⟨(R u127 Z3256 127),(R Z7178 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4672,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1529,(R Z5279 u102 102),Z1529,Z1529⟩,⟨(R u49 Z2550 49),Z6320,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,Z7436,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,Z7807,(R u65 Z67 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z4853,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5719 u102 102),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u113 Z2943 113),Z6897,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4120,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1201 24),Z4965,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u44 Z2199 44),Z5847,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u63 Z3136 63),Z7023,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u68 Z605 68),Z4488,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1413,(R Z5139 u102 102),Z1413,Z1413⟩,⟨(R Z2398 u102 102),Z6172,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3273 63),Z7227,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4716,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5307,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2669,Z6452,Z2669,Z2669⟩,⟨Z3615,(R (R Z7588 u98 98) u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),Z3915,(R u100 (R u68 Z177 68) 100),(R u100 (R u68 Z177 68) 100)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z4886,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2108,Z5743,Z2108,Z2108⟩,⟨Z2994,Z6916,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z434 65),Z4180,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1317 90),Z5008,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2295,Z5867,Z2295,Z2295⟩,⟨Z3199,Z7071,Z3199,Z3199⟩⟩,⟨⟨Z669,Z4536,Z669,Z669⟩,⟨(R u90 Z1435 90),Z5179,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2510 49),Z6218,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3323,(R Z7257 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z793 79),Z4747,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5461,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6524 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3671,(R Z7644 u98 98),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,Z7706,(R u1 Z9 1)⟩,⟨Z925,Z4780,Z925,Z925⟩,⟨Z1896,Z5507,Z1896,Z1896⟩,⟨(R u63 Z2815 63),(R Z6600 u99 99),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4036,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1130 24),(R Z4912 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2144,(R Z5806 u102 102),Z2144,Z2144⟩,⟨(R u127 Z3045 127),(R Z6972 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z498,(R Z4334 u102 102),Z498,Z498⟩,⟨(R u90 Z1337 90),Z5040,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2354,(R Z6064 u98 98),Z2354,Z2354⟩,⟨(R u63 Z3232 63),(R Z7131 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z716,Z4624,Z716,Z716⟩,⟨Z1500,Z5247,Z1500,Z1500⟩,⟨(R u113 Z2538 113),(R Z6282 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,(R Z7395 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3797,(R Z7747 u98 98),(R u65 Z32 65)⟩,⟨Z974,Z4827,Z974,Z974⟩,⟨(R Z1945 u40 40),(R Z5676 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2880 u40 40),(R Z6702 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4088 u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1189 24),Z4935,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2181,Z5826,Z2181,Z2181⟩,⟨(R u44 Z3087 44),(R Z6995 u98 98),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4366,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1390,Z5058,Z1390,Z1390⟩,⟨Z2377,Z6120,Z2377,Z2377⟩,⟨(R u127 Z3260 127),Z7191,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4684,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1536,(R Z5284 u102 102),Z1536,Z1536⟩,⟨(R u113 Z2576 113),Z6344,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3561,Z7484,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,Z7839,(R u1 Z101 1)⟩,⟨(R u22 Z1032 22),Z4857,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u104 Z2065 104),(R Z5724 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2958 113),Z6901,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,Z4142,Z349,Z349⟩,⟨Z1248,Z4988,Z1248,Z1248⟩,⟨(R (R Z2240 u99 99) u108 108),Z5852,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u127 Z3162 127),Z7033,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4502,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1422 90),(R Z5158 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6184,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7238 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4726,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1629,Z5311,Z1629,Z1629⟩,⟨(R Z2673 u36 36),Z6472,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3620,(R Z7604 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),Z3980,(R u100 (R u68 Z182 68) 100),(R u100 (R u68 Z182 68) 100)⟩,⟨(R u22 Z1083 22),Z4891,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2115,Z5749,Z2115,Z2115⟩,⟨(R u90 Z3001 90),Z6934,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4194,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1321 90),(R Z5022 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2317,Z5871,Z2317,Z2317⟩,⟨Z3203,(R Z7079 u116 116),Z3203,Z3203⟩⟩,⟨⟨Z688,Z4544,Z688,Z688⟩,⟨Z1439,Z5187,Z1439,Z1439⟩,⟨(R u49 Z2518 49),Z6226,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,Z7266,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4751,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1729,(R Z5478 u102 102),Z1729,Z1729⟩,⟨(R u22 Z2762 22),Z6532,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3682,Z7665,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,Z7719,(R u65 Z20 65)⟩,⟨Z948,Z4800,Z948,Z948⟩,⟨(R Z1922 u102 102),Z5605,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2837 127),Z6624,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4046,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1174,Z4917,Z1174,Z1174⟩,⟨(R u44 Z2148 44),(R Z5810 u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3056 127),Z6980,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4342,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1341,Z5044,Z1341,Z1341⟩,⟨Z2358,Z6080,Z2358,Z2358⟩,⟨(R u127 Z3248 127),Z7146,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z720,Z4640,Z720,Z720⟩,⟨(R u22 Z1508 22),Z5260,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2542 49),Z6290,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,(R Z7425 u99 99),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R Z7764 u98 98),(R u1 Z42 1)⟩,⟨(R u24 Z981 24),Z4836,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1977,Z5696,Z1977,Z1977⟩,⟨Z2912,(R Z6708 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z300,Z4098,Z300,Z300⟩,⟨(R u24 (R u22 Z1193 22) 24),(R Z4957 u102 102),(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨(R (R Z2186 u98 98) u108 108),Z5837,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R Z3119 u116 116),(R Z7001 u99 99),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z565,Z4444,Z565,Z565⟩,⟨Z1399,Z5071,Z1399,Z1399⟩,⟨Z2384,(R Z6136 u99 99),Z2384,Z2384⟩,⟨(R u63 Z3265 63),Z7200,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4692,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u90 Z1545 90),Z5292,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2598 49),(R Z6412 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3579,(R Z7569 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R Z7852 u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1069,(R Z4872 u102 102),Z1069,Z1069⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5732,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2971,Z6906,Z2971,Z2971⟩⟩,⟨⟨(R u104 (R u68 Z392 68) 104),(R Z4156 u102 102),(R u104 (R u68 Z392 68) 104),(R u104 (R u68 Z392 68) 104)⟩,⟨(R u90 Z1264 90),Z4995,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2248 44),Z5856,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3183,Z7040,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z646 79),(R Z4518 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1426,(R Z5162 u102 102),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6194 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7245 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z785 79),Z4734,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1653 u88 88),Z5450,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2712 49),Z6488,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3637,(R Z7633 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),Z3992,(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4896,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2131,(R Z5789 u102 102),Z2131,Z2131⟩,⟨Z3005,Z6942,Z3005,Z3005⟩⟩,⟨⟨Z459,(R Z4220 u102 102),Z459,Z459⟩,⟨(R u90 Z1325 90),(R Z5026 u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2327,Z5894,Z2327,Z2327⟩,⟨Z3213,Z7096,Z3213,Z3213⟩⟩,⟨⟨Z693,Z4552,Z693,Z693⟩,⟨Z1470,Z5210,Z1470,Z1470⟩,⟨(R u113 Z2526 113),Z6234,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3412,(R Z7291 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4764,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1736 u36 36),Z5490,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u22 Z2773 22),(R Z6556 u98 98),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3697,(R Z7685 u116 116),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R Z7731 u116 116),(R u65 Z24 65)⟩,⟨Z964,Z4805,Z964,Z964⟩,⟨Z1931,Z5636,Z1931,Z1931⟩,⟨(R u127 Z2847 127),Z6668,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4056,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1180 u88 88),Z4922,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2152 44),(R Z5814 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3063 127),Z6984,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4350,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1366,Z5049,Z1366,Z1366⟩,⟨Z2362,Z6095,Z2362,Z2362⟩,⟨(R u127 Z3252 127),Z7168,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4656,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1515 22),Z5264,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2546 49),Z6308,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,Z7432,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3842,(R Z7774 u99 99),(R u68 (R u65 Z62 65) 68)⟩,⟨Z998,Z4847,Z998,Z998⟩,⟨(R Z1999 u40 40),Z5702,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2926 49),Z6889,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4108,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z4961,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨(R u44 Z2192 44),Z5841,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7010,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z586 u4 4),Z4464,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1403,Z5099,Z1403,Z1403⟩,⟨Z2393,(R Z6160 u116 116),Z2393,Z2393⟩,⟨(R u63 Z3269 63),(R Z7218 u99 99),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4708,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5298,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),Z6436,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3595,(R Z7578 u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3883,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1074 u86 86),Z4879,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2084,Z5738,Z2084,Z2084⟩,⟨(R Z2989 u26 26),Z6911,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),Z4172,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1273,(R Z5003 u102 102),Z1273,Z1273⟩,⟨(R u44 Z2255 44),Z5862,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3195,Z7051,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z657 79),Z4526,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1431 90),Z5173,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2454,Z6202,Z2454,Z2454⟩,⟨Z3317,(R Z7249 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z789 79),Z4740,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1657 u88 88),Z5457,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2731 113),(R Z6500 u99 99),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3644,Z7639,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4006,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z4901,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2136,(R Z5798 u102 102),Z2136,Z2136⟩,⟨(R u90 Z3009 90),Z6959,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z482 u26 26),Z4242,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1329 90),Z5030,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2345,Z6032,Z2345,Z2345⟩,⟨Z3220,Z7107,Z3220,Z3220⟩⟩,⟨⟨Z697,(R Z4597 u102 102),Z697,Z697⟩,⟨Z1482,Z5218,Z1482,Z1482⟩,⟨(R u113 Z2530 113),Z6246,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3433,Z7305,Z3433,Z3433⟩⟩,⟨⟨(R u22 Z876 22),Z4769,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R Z1788 u36 36),Z5499,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2800 u102 102),(R Z6564 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3706,(R Z7691 u98 98),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R Z7697 u99 99),(R u1 Z6 1)⟩,⟨(R u90 Z910 90),Z4776,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1885,Z5504,Z1885,Z1885⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6592 u99 99) u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z213 1),Z4028,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1096 22),Z4908,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2141,(R Z5803 u102 102),Z2141,Z2141⟩,⟨(R u63 Z3024 63),Z6969,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4322,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1334 90),Z5037,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2351,Z6052,Z2351,Z2351⟩,⟨Z3225,Z7124,Z3225,Z3225⟩⟩,⟨⟨Z711,(R Z4616 u102 102),Z711,Z711⟩,⟨Z1496,Z5243,Z1496,Z1496⟩,⟨(R u113 Z2535 113),Z6264,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3455,(R Z7350 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3774,(R Z7742 u98 98),(R u65 Z29 65)⟩,⟨Z970,Z4811,Z970,Z970⟩,⟨Z1942,Z5659,Z1942,Z1942⟩,⟨Z2859,Z6696,Z2859,Z2859⟩⟩,⟨⟨Z284,Z4078,Z284,Z284⟩,⟨(R u24 (R u22 Z1186 22) 24),Z4931,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2168,Z5823,Z2168,Z2168⟩,⟨Z3082,Z6991,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z545 79),Z4360,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1382,Z5054,Z1382,Z1382⟩,⟨Z2367,Z6106,Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R Z7185 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4676,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1530,(R Z5281 u102 102),Z1530,Z1530⟩,⟨(R u49 Z2551 49),Z6328,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3528,(R Z7441 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R Z7812 u116 116),(R u65 Z69 65)⟩,⟨Z1023,Z4854,Z1023,Z1023⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5720 u102 102),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u113 Z2946 113),(R Z6898 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4124,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1202 24),Z4980,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5848,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u63 Z3140 63),Z7025,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u68 Z608 68),Z4492,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1414,Z5144,Z1414,Z1414⟩,⟨(R Z2399 u102 102),Z6174,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3274 63),(R Z7235 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4720,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5308,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2670 u36 36),(R Z6456 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3616,(R Z7591 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3930,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z4887,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2110,Z5744,Z2110,Z2110⟩,⟨(R u90 Z2995 90),Z6921,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4182,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1318 90),Z5009,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2300,Z5868,Z2300,Z2300⟩,⟨Z3200,(R Z7072 u98 98),Z3200,Z3200⟩⟩,⟨⟨Z671,Z4538,Z671,Z671⟩,⟨(R u90 Z1436 90),Z5181,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2511 49),Z6220,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R Z7259 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z794 79),Z4748,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5462,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),Z6525,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3672,(R Z7646 u98 98),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3758,Z7708,(R u1 Z10 1)⟩,⟨Z926,Z4781,Z926,Z926⟩,⟨(R Z1918 u102 102),Z5508,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2820 63),Z6608,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4038,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z4914,Z1167,Z1167⟩,⟨Z2145,(R Z5807 u102 102),Z2145,Z2145⟩,⟨(R u127 Z3049 127),Z6974,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4336 u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1338 90),Z5041,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2355,(R Z6068 u99 99),Z2355,Z2355⟩,⟨(R u63 Z3234 63),(R Z7133 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,Z4628,Z717,Z717⟩,⟨(R u22 Z1502 22),Z5254,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2539 113),(R Z6284 u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3462,Z7411,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z7755 u98 98),(R u65 Z34 65)⟩,⟨(R u24 Z975 24),Z4831,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1946 u40 40),(R Z5678 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 Z2888 104),(R Z6703 u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4092,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1190 24),Z4936,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R Z2183 u98 98) u108 108),Z5832,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u44 Z3088 44),(R Z6997 u98 98),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4368,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1392,Z5062,Z1392,Z1392⟩,⟨Z2378,Z6124,Z2378,Z2378⟩,⟨(R u127 Z3261 127),(R Z7192 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4685,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u90 Z1538 90),Z5286,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6348,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3572,(R Z7486 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,Z7842,(R u1 Z103 1)⟩,⟨Z1063,Z4858,Z1063,Z1063⟩,⟨(R u104 Z2066 104),Z5726,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2961,Z6902,Z2961,Z2961⟩⟩,⟨⟨Z353,Z4144,Z353,Z353⟩,⟨(R Z1259 u26 26),Z4989,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2243 44),Z5853,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3163 127),(R Z7034 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4504,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1423 90),(R Z5159 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6186,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7239 u99 99),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4728,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1644,Z5439,Z1644,Z1644⟩,⟨Z2700,Z6480,Z2700,Z2700⟩,⟨Z3632,Z7606,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),Z3982,(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨(R u22 Z1084 22),Z4892,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2116,Z5750,Z2116,Z2116⟩,⟨Z3002,Z6935,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z449 65),Z4204,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1322 90),(R Z5023 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2318,Z5872,Z2318,Z2318⟩,⟨Z3208,Z7080,Z3208,Z3208⟩⟩,⟨⟨Z689,Z4546,Z689,Z689⟩,⟨Z1445,Z5188,Z1445,Z1445⟩,⟨(R u49 Z2520 49),Z6228,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3380,Z7270,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4753,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1733 u36 36),(R Z5479 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2767,(R (R Z6536 u98 98) u99 99),Z2767,Z2767⟩,⟨Z3684,Z7666,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7722,(R u65 Z21 65)⟩,⟨Z949,Z4801,Z949,Z949⟩,⟨Z1923,Z5606,Z1923,Z1923⟩,⟨(R u127 Z2840 127),Z6628,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4048,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),Z4918,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2149 44),(R Z5811 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3057 127),Z6981,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z507,Z4344,Z507,Z507⟩,⟨Z1343,Z5045,Z1343,Z1343⟩,⟨Z2359,Z6088,Z2359,Z2359⟩,⟨(R u127 Z3249 127),Z7159,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z721,Z4644,Z721,Z721⟩,⟨(R u22 Z1509 22),Z5261,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2543 49),Z6292,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,Z7426,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R Z7765 u98 98),(R u1 Z43 1)⟩,⟨(R u24 Z983 24),Z4838,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1989,Z5699,Z1989,Z1989⟩,⟨(R u49 Z2917 49),Z6712,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4100,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z4958,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨(R (R Z2188 u98 98) u108 108),Z5838,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R Z3120 u108 108),(R Z7003 u99 99),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u44 Z569 44),Z4448,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1400,Z5072,Z1400,Z1400⟩,⟨Z2386,Z6140,Z2386,Z2386⟩,⟨(R u63 Z3266 63),Z7201,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4696,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1550 u86 86),Z5294,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2606 49),(R Z6416 u99 99),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3587,Z7570,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1070 u86 86),(R Z4873 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2076 104),Z5734,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2977,(R Z6907 u98 98),Z2977,Z2977⟩⟩,⟨⟨(R u104 (R u68 Z397 68) 104),Z4160,(R u104 (R u68 Z397 68) 104),(R u104 (R u68 Z397 68) 104)⟩,⟨(R u90 Z1265 90),Z4997,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2249 44),Z5857,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3184,Z7042,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z647 79),(R Z4520 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1427,(R Z5163 u102 102),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6196 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),Z7246,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4736,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1654 u88 88),Z5451,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2717 49),Z6492,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3639,(R Z7634 u99 99),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z187 68) 100),Z4000,(R u100 (R u68 Z187 68) 100),(R u100 (R u68 Z187 68) 100)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4898,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2133,(R Z5790 u102 102),Z2133,Z2133⟩,⟨(R u90 Z3006 90),(R Z6943 u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z472,Z4228,Z472,Z472⟩,⟨(R u90 Z1326 90),(R Z5027 u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2342,Z5922,Z2342,Z2342⟩,⟨Z3214,(R Z7097 u98 98),Z3214,Z3214⟩⟩,⟨⟨Z694,(R Z4592 u102 102),Z694,Z694⟩,⟨Z1471,Z5211,Z1471,Z1471⟩,⟨(R u113 Z2527 113),Z6236,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,Z7292,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4765,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1737,Z5491,Z1737,Z1737⟩,⟨Z2774,(R (R Z6558 u98 98) u116 116),Z2774,Z2774⟩,⟨Z3699,Z7687,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,Z7732,(R u65 Z25 65)⟩,⟨Z965,Z4806,Z965,Z965⟩,⟨Z1932,Z5645,Z1932,Z1932⟩,⟨(R u127 Z2849 127),Z6669,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z262,Z4062,Z262,Z262⟩,⟨Z1181,Z4924,Z1181,Z1181⟩,⟨Z2153,(R Z5815 u102 102),Z2153,Z2153⟩,⟨Z3068,Z6986,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),Z4352,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1367,Z5050,Z1367,Z1367⟩,⟨Z2363,Z6096,Z2363,Z2363⟩,⟨(R u127 Z3253 127),Z7173,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4660,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1516,Z5265,Z1516,Z1516⟩,⟨(R u49 Z2547 49),(R Z6310 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,Z7433,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3843,(R Z7783 u99 99),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z4850 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2001 u40 40),Z5703,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2930 49),Z6890,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4112,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z4962,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨(R u44 Z2193 44),Z5842,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3124,Z7012,Z3124,Z3124⟩⟩,⟨⟨(R u68 Z593 68),Z4470,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1404,Z5125,Z1404,Z1404⟩,⟨(R Z2395 u102 102),Z6164,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3270 63),Z7219,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z758,Z4710,Z758,Z758⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5299,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6440 u116 116),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3596,Z7582,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3884,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1075,Z4880,Z1075,Z1075⟩,⟨Z2096,Z5739,Z2096,Z2096⟩,⟨(R Z2990 u26 26),Z6913,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z424 1),Z4174,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1287,Z5005,Z1287,Z1287⟩,⟨(R u44 Z2258 44),Z5863,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3196,Z7057,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),Z4528,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1432 90),Z5174,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2478 u40 40),Z6204,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3318,(R Z7251 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z790 79),(R Z4742 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1659,Z5458,Z1659,Z1659⟩,⟨(R u113 Z2732 113),Z6504,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3649,(R Z7640 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4008,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z4902,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨(R u44 Z2137 44),(R Z5799 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u90 Z3010 90),Z6960,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z483 u26 26),Z4244,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1330 90),Z5032,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2347,Z6034,Z2347,Z2347⟩,⟨Z3221,Z7116,Z3221,Z3221⟩⟩,⟨⟨Z703,(R Z4600 u102 102),Z703,Z703⟩,⟨Z1490,Z5219,Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z6250,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,Z7331,Z3434,Z3434⟩⟩,⟨⟨(R u22 Z877 22),Z4771,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R Z1789 u36 36),Z5500,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2801 u86 86),(R Z6568 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3729,(R Z7693 u98 98),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R Z7703 u99 99),(R u1 Z7 1)⟩,⟨(R Z913 u86 86),Z4777,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1893,Z5505,Z1893,Z1893⟩,⟨Z2806,(R Z6594 u99 99),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z221 65),Z4032,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1101 22),Z4909,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2142,(R Z5804 u102 102),Z2142,Z2142⟩,⟨(R u63 Z3025 63),Z6970,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4326,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1335 90),Z5038,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2352,Z6056,Z2352,Z2352⟩,⟨Z3226,(R Z7125 u116 116),Z3226,Z3226⟩⟩,⟨⟨Z714,(R Z4617 u102 102),Z714,Z714⟩,⟨Z1497,Z5244,Z1497,Z1497⟩,⟨(R u113 Z2536 113),Z6272,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,Z7351,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,(R Z7744 u98 98),(R u65 Z30 65)⟩,⟨(R u24 Z971 24),Z4812,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1943,Z5660,Z1943,Z1943⟩,⟨(R u24 Z2866 24),Z6700,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R Z294 u86 86),Z4080,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 Z1187 24),Z4933,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2169,Z5824,Z2169,Z2169⟩,⟨(R u44 Z3085 44),(R (R Z6992 u98 98) u99 99),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4362,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1388,Z5055,Z1388,Z1388⟩,⟨Z2368,Z6108,Z2368,Z2368⟩,⟨(R u127 Z3258 127),Z7186,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4678,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u90 Z1532 90),(R Z5282 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2572 113),Z6336,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3553,Z7442,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z7813,Z88⟩,⟨(R u22 Z1025 22),Z4855,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5721 u102 102),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u113 Z2953 113),Z6899,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4130,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,Z4986,Z1235,Z1235⟩,⟨(R (R Z2237 u99 99) u108 108),Z5849,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u127 Z3153 127),Z7026,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4498,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1416 u26 26),Z5145,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2400 u102 102),Z6176,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3291 127),Z7236,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4722,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1606,Z5309,Z1606,Z1606⟩,⟨(R Z2671 u36 36),(R Z6460 u99 99),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3618,(R Z7596 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3976,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u22 Z1081 22),Z4889,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2112,Z5747,Z2112,Z2112⟩,⟨Z2997,(R Z6929 u116 116),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z440 65),Z4184,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1319 90),Z5010,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2312,Z5869,Z2312,Z2312⟩,⟨Z3201,Z7074,Z3201,Z3201⟩⟩,⟨⟨Z676,Z4540,Z676,Z676⟩,⟨Z1437,Z5182,Z1437,Z1437⟩,⟨(R u49 Z2514 49),(R Z6222 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R Z7263 u99 99),Z3325,Z3325⟩⟩,⟨⟨Z810,Z4749,Z810,Z810⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),Z6527,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3675,(R Z7650 u98 98),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R Z7709 u116 116),(R u1 Z18 1)⟩,⟨Z939,Z4782,Z939,Z939⟩,⟨(R Z1919 u102 102),Z5596,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2826 63),Z6616,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4040,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,Z4915,Z1168,Z1168⟩,⟨Z2146,(R Z5808 u102 102),Z2146,Z2146⟩,⟨(R u127 Z3050 127),Z6978,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z501 90),Z4338,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1339 90),Z5042,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2356,Z6069,Z2356,Z2356⟩,⟨(R u63 Z3238 63),(R Z7135 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z718,Z4632,Z718,Z718⟩,⟨Z1503,Z5255,Z1503,Z1503⟩,⟨(R u113 Z2540 113),Z6286,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,Z7423,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R Z7757 u98 98),(R u1 Z40 1)⟩,⟨(R u24 Z977 24),Z4834,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1948 u40 40),Z5694,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u104 Z2899 104),(R Z6704 u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4094,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1191 24),Z4954,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R (R Z2184 u98 98) u108 108),Z5833,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u44 Z3091 44),(R Z6999 u98 98),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4428,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1393,Z5069,Z1393,Z1393⟩,⟨Z2380,Z6128,Z2380,Z2380⟩,⟨(R u127 Z3263 127),(R Z7193 u99 99),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4686,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u90 Z1539 90),Z5288,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2594,Z6404,Z2594,Z2594⟩,⟨Z3575,Z7567,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R Z7849 u116 116),(R u1 Z104 1)⟩,⟨Z1064,(R Z4869 u102 102),Z1064,Z1064⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5728,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2965,Z6904,Z2965,Z2965⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z4146,(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨(R Z1260 u26 26),Z4990,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2245 44),Z5854,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3166 127),(R Z7035 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4508,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1424 90),(R Z5160 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6190,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),Z7240,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4732,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1645,Z5440,Z1645,Z1645⟩,⟨(R u49 Z2706 49),(R Z6484 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3633,Z7611,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3984,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u22 Z1085 22),Z4894,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2121,Z5751,Z2121,Z2121⟩,⟨Z3003,(R Z6937 u99 99),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z452 65),Z4210,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1323 90),(R Z5024 u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2319,Z5882,Z2319,Z2319⟩,⟨Z3211,Z7081,Z3211,Z3211⟩⟩,⟨⟨Z690,Z4548,Z690,Z690⟩,⟨Z1447,Z5190,Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z6230,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,Z7288,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4757,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1734 u36 36),Z5484,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u22 Z2768 22),(R Z6540 u98 98),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3686,Z7674,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7728,(R u65 Z22 65)⟩,⟨Z950,Z4802,Z950,Z950⟩,⟨Z1929,Z5607,Z1929,Z1929⟩,⟨(R u127 Z2841 127),Z6660,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z244,Z4050,Z244,Z244⟩,⟨(R Z1177 u88 88),Z4919,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2150 44),(R Z5812 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3061 127),(R Z6982 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,Z4346,Z512,Z512⟩,⟨Z1356,Z5046,Z1356,Z1356⟩,⟨Z2360,(R Z6092 u116 116),Z2360,Z2360⟩,⟨(R u127 Z3250 127),Z7161,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z722,Z4648,Z722,Z722⟩,⟨Z1510,Z5262,Z1510,Z1510⟩,⟨(R u49 Z2544 49),Z6300,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,Z7430,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R (R Z7766 u98 98) u116 116),(R u1 Z44 1)⟩,⟨Z985,Z4845,Z985,Z985⟩,⟨Z1990,Z5700,Z1990,Z1990⟩,⟨(R u49 Z2920 49),Z6884,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4104,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z4959,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2189,Z5839,Z2189,Z2189⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7005 u99 99),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u44 Z578 44),Z4456,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1401,Z5091,Z1401,Z1401⟩,⟨Z2387,Z6148,Z2387,Z2387⟩,⟨(R u63 Z3267 63),Z7215,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4700,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5295,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z6420,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,Z7572,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),(R Z4874 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5735,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2986,(R Z6908 u99 99),Z2986,Z2986⟩⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,⟨(R u90 Z1267 90),Z4999,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2252 44),Z5858,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3190,(R Z7044 u99 99),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z648 79),Z4522,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1429,(R Z5164 u102 102),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6198 u99 99),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),Z7247,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4738,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1655,(R Z5455 u102 102),Z1655,Z1655⟩,⟨(R u49 Z2719 49),(R Z6496 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,Z7635,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),Z4002,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z4899,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2134,(R Z5796 u102 102),Z2134,Z2134⟩,⟨(R u90 Z3007 90),Z6944,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z480 u26 26),Z4232,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1327 90),(R Z5028 u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2343,Z5930,Z2343,Z2343⟩,⟨Z3217,(R Z7098 u99 99),Z3217,Z3217⟩⟩,⟨⟨Z695,(R Z4593 u102 102),Z695,Z695⟩,⟨Z1478,(R Z5213 u102 102),Z1478,Z1478⟩,⟨(R u113 Z2528 113),Z6242,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,Z7295,Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4766,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1783,Z5492,Z1783,Z1783⟩,⟨Z2781,(R (R Z6560 u98 98) u116 116),Z2781,Z2781⟩,⟨Z3703,(R (R Z7688 u98 98) u99 99),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,(R (R Z7733 u98 98) u99 99),(R u65 Z26 65)⟩,⟨Z966,Z4808,Z966,Z966⟩,⟨Z1933,Z5647,Z1933,Z1933⟩,⟨(R u127 Z2850 127),Z6672,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4064,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z4925,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2154,(R Z5816 u102 102),Z2154,Z2154⟩,⟨Z3071,Z6988,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z539 79),Z4354,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1369,Z5051,Z1369,Z1369⟩,⟨Z2364,Z6100,Z2364,Z2364⟩,⟨(R u127 Z3254 127),Z7176,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4664,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u22 Z1520 22),Z5266,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2548 49),(R Z6312 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3498,(R Z7434 u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3847,(R Z7805 u116 116),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),Z4851,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 Z2006 104),Z5704,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2932 49),Z6893,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4114,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1199 24),Z4963,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u44 Z2197 44),Z5843,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3127 63),Z7014,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u68 Z599 68),Z4472,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1411,Z5136,Z1411,Z1411⟩,⟨(R Z2396 u102 102),Z6168,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3271 63),Z7221,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4712,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5301,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2665,Z6444,Z2665,Z2665⟩,⟨Z3613,(R Z7585 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),Z3885,(R u100 (R u68 Z174 68) 100),(R u100 (R u68 Z174 68) 100)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z4883,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2105,Z5740,Z2105,Z2105⟩,⟨(R Z2991 u26 26),(R Z6914 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4176,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1315 90),Z5006,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2261 44),Z5864,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3197,Z7067,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),Z4532,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1433 90),Z5177,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2503 u108 108),Z6210,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3319,(R (R Z7254 u98 98) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z791 79),Z4744,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5459,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2733 113),Z6512,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3661,Z7641,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4016 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1093 22),Z4903,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u44 Z2138 44),(R Z5800 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u90 Z3011 90),(R Z6961 u98 98),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4248,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1331 90),Z5034,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2348,Z6036,Z2348,Z2348⟩,⟨Z3222,(R Z7118 u98 98),Z3222,Z3222⟩⟩,⟨⟨Z705,(R Z4604 u102 102),Z705,Z705⟩,⟨Z1491,Z5220,Z1491,Z1491⟩,⟨(R u113 Z2532 113),(R Z6254 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,Z7332,Z3437,Z3437⟩⟩,⟨⟨(R Z888 u26 26),Z4772,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1871,Z5501,Z1871,Z1871⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6572 u99 99),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3733,(R (R Z7694 u98 98) u116 116),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30742 ok30742)
